import OMAReductions.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from yizhizhangxiu/mo-510489 (d463e05d) & alonamaloh/schoenflies-lean (05a43d29); see mo-510489.R3. -/
-- === MOD: Mo510489.BishopCrescentDiskModels ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489 (Plane interval)
theorem exists_disk_models_of_tent_bounds (F W q Q : ℝ≥0) (hq : 0 < q) :
    ∃ L K : ℝ≥0, 0 < L ∧ 0 < K ∧ ∀ f w : ℝ → ℝ,
      LipschitzOnWith F f interval → LipschitzOnWith W w interval →
      (∀ s ∈ interval, (q:ℝ) * tentWidth s ≤ w s ∧ w s ≤ (Q:ℝ) * tentWidth s) →
      ∃ e : Plane ≃ₜ Plane, LipschitzWith L e ∧ LipschitzWith K e.symm ∧
        e '' ball 0 1 = graphBand (Ioo 0 1) f w := by
  obtain ⟨d,A,B,hA,hB,hd,hb,htri⟩ := exists_disk_model_tentTriangle
  obtain ⟨L,K,hL,hK,h⟩ := exists_ambient_bilipschitz_graphBand F W q Q hq
  refine ⟨L*A,B*K,mul_pos hL hA,mul_pos hB hK,?_⟩
  intro f w hf hw hwidth
  obtain ⟨e,he,hi,_,him⟩ := h f w hf hw hwidth
  refine ⟨d.trans e,he.comp hd,hb.comp hi,?_⟩
  change (e ∘ d) '' ball 0 1 = _
  rw [image_comp,htri,him _ Ioo_subset_Icc_self]
theorem exists_disk_models_of_circular_top {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : ℝ≥0) :
    ∃ L K : ℝ≥0, 0 < L ∧ 0 < K ∧ ∀ f : ℝ → ℝ, LipschitzOnWith F f interval →
      f 0 = 0 → f 1 = 0 → (∀ s ∈ interval, f s ≤ circularCapHeight b s) →
      ∃ e : Plane ≃ₜ Plane, LipschitzWith L e ∧ LipschitzWith K e.symm ∧
        e '' ball 0 1 = graphBand (Ioo 0 1) f (circularCapHeight a - f) := by
  let H : ℝ≥0 := ⟨(2*a)⁻¹,by positivity⟩
  have hq : 0 < (b-a) / (2*(2*b+1)^2) := by positivity [sub_pos.mpr hab,ha.trans hab]
  let q : ℝ≥0 := ⟨_,hq.le⟩
  obtain ⟨L,K,hL,hK,h⟩ := exists_disk_models_of_tent_bounds F (H+F) q (H+F)
    (show 0 < q from hq)
  refine ⟨L,K,hL,hK,?_⟩
  intro f hf h₀ h₁ hcap
  have hw : LipschitzOnWith (H+F) (circularCapHeight a - f) interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have htop := (circularCapHeight_lipschitz ha).dist_le_mul s hs t ht
    have hlo := hf.dist_le_mul s hs t ht
    simp only [Real.dist_eq] at htop hlo ⊢
    change |(circularCapHeight a s - f s) - (circularCapHeight a t - f t)| ≤ _
    rw [show (circularCapHeight a s - f s) - (circularCapHeight a t - f t) =
      (circularCapHeight a s - circularCapHeight a t) - (f s - f t) by ring,NNReal.coe_add,add_mul]
    exact (abs_sub ..).trans (add_le_add htop hlo)
  apply h f _ hf hw
  intro s hs
  refine ⟨(circularCapHeight_sub_lower ha hab hs).trans ?_,width_le_tentWidth hw ?_ ?_ hs⟩
  · exact sub_le_sub_left (hcap s hs) _
  · simp [circularCapHeight,h₀,Real.sqrt_sq ha.le]
  · simp [circularCapHeight,h₁,Real.sqrt_sq ha.le]
end Mo510489
end

-- === MOD: Mo510489.BishopMobiusConjugation ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489
private noncomputable def conjugateAt (f : ℂ → ℂ) (p z : ℂ) : ℂ :=
  (f (z⁻¹ + p) - f p)⁻¹
private theorem conjugateAt_lipschitz (f : ℂ ≃ₜ ℂ) (p : ℂ) {L K : ℝ≥0}
    (hf : LipschitzWith L f) (hi : LipschitzWith K f.symm) :
    LipschitzWith (L*K^2) (conjugateAt f p) := by
  let g (z : ℂ) := f (z+p) - f p
  have hg (z t : ℂ) : dist (g z) (g t) ≤ (L:ℝ)*dist z t := by
    simpa only [g,dist_sub_right,dist_add_right] using hf.dist_le_mul (z+p) (t+p)
  have hc (z : ℂ) : ‖z‖ ≤ (K:ℝ)*‖g z‖ := by
    have h := hi.dist_le_mul (f (z+p)) (f p)
    simpa only [Homeomorph.symm_apply_apply,dist_eq_norm,add_sub_cancel_right,g] using h
  have hn {z : ℂ} (hz : z ≠ 0) : g z ≠ 0 := by
    intro he
    have h := congrArg f.symm (sub_eq_zero.mp he)
    simp at h
    exact hz h
  have hratio {z : ℂ} (hz : z ≠ 0) : ‖z‖ / ‖g z‖ ≤ K :=
    (div_le_iff₀ (norm_pos_iff.mpr (hn hz))).mpr (hc z)
  have hLK : (1:ℝ) ≤ (L:ℝ)*K := by
    have h := hg 1 0
    have h₀ : g 0 = 0 := by simp [g]
    rw [h₀,dist_zero_right,dist_zero_right,norm_one,mul_one] at h
    have h' := (hc 1).trans (mul_le_mul_of_nonneg_left h K.coe_nonneg)
    simpa only [norm_one,mul_comm (K:ℝ)] using h'
  have hKL : (K:ℝ) ≤ (L:ℝ)*K^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hLK K.coe_nonneg]
  have hzero (z : ℂ) : ‖conjugateAt f p z‖ ≤ (L:ℝ)*K^2*‖z‖ := by
    by_cases hz : z = 0
    · simp [hz,conjugateAt]
    have hr := hratio (inv_ne_zero hz)
    rw [norm_inv] at hr
    change ‖(g z⁻¹)⁻¹‖ ≤ _
    rw [norm_inv]
    calc
      _ = (‖z‖⁻¹ / ‖g z⁻¹‖) * ‖z‖ := by field_simp [norm_ne_zero_iff.mpr hz]
      _ ≤ (K:ℝ) * ‖z‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hKL (norm_nonneg _)
  have h₀ : conjugateAt f p 0 = 0 := by simp [conjugateAt]
  apply LipschitzWith.of_dist_le_mul
  intro z t
  push_cast
  by_cases hz : z = 0
  · simpa only [hz,h₀,dist_zero_left] using hzero t
  by_cases ht : t = 0
  · simpa only [ht,h₀,dist_zero_right] using hzero z
  have hx := inv_ne_zero hz
  have hy := inv_ne_zero ht
  have hnx := norm_pos_iff.mpr (hn hx)
  have hny := norm_pos_iff.mpr (hn hy)
  have hd : dist z⁻¹ t⁻¹ = dist z t * (‖z⁻¹‖ * ‖t⁻¹‖) := by
    rw [dist_inv_inv₀ hz ht,norm_inv,norm_inv]
    ring
  change dist (g z⁻¹)⁻¹ (g t⁻¹)⁻¹ ≤ _
  rw [dist_inv_inv₀ (hn hx) (hn hy)]
  calc
    _ ≤ (L:ℝ)*dist z⁻¹ t⁻¹ / (‖g z⁻¹‖ * ‖g t⁻¹‖) :=
      div_le_div_of_nonneg_right (hg _ _) (by positivity)
    _ = (L:ℝ)*dist z t * ((‖z⁻¹‖/‖g z⁻¹‖)*(‖t⁻¹‖/‖g t⁻¹‖)) := by rw [hd]; ring
    _ ≤ (L:ℝ)*dist z t * ((K:ℝ)*K) := by
      gcongr
      · exact hratio hx
      · exact hratio hy
    _ = _ := by ring
private theorem conjugateAt_inverse (f : ℂ ≃ₜ ℂ) (p z : ℂ) :
    conjugateAt f.symm (f p) (conjugateAt f p z) = z := by
  simp [conjugateAt]
public noncomputable def poleInversion (p z : Plane) : Plane :=
  let e := Complex.orthonormalBasisOneI.repr
  e ((e.symm z - e.symm p)⁻¹)
theorem exists_bilipschitz_pole_conjugate (F : Plane ≃ₜ Plane) (p : Plane) {L K : ℝ≥0}
    (hF : LipschitzWith L F) (hI : LipschitzWith K F.symm) :
    ∃ H : Plane ≃ₜ Plane, LipschitzWith (L*K^2) H ∧ LipschitzWith (K*L^2) H.symm ∧
      ∀ z, H (poleInversion p z) = poleInversion (F p) (F z) := by
  let e := Complex.orthonormalBasisOneI.repr
  let f := e.toHomeomorph.trans (F.trans e.symm.toHomeomorph)
  have hf : LipschitzWith L f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e.symm (F (e x))) (e.symm (F (e y))) ≤ _
    rw [e.symm.isometry.dist_eq]
    simpa only [e.isometry.dist_eq] using hF.dist_le_mul (e x) (e y)
  have hi : LipschitzWith K f.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e.symm (F.symm (e x))) (e.symm (F.symm (e y))) ≤ _
    rw [e.symm.isometry.dist_eq]
    simpa only [e.isometry.dist_eq] using hI.dist_le_mul (e x) (e y)
  let a := e.symm p
  let h : ℂ ≃ₜ ℂ := {
    toFun := conjugateAt f a
    invFun := conjugateAt f.symm (f a)
    left_inv := conjugateAt_inverse f a
    right_inv := fun z => by simpa using conjugateAt_inverse f.symm (f a) z
    continuous_toFun := (conjugateAt_lipschitz f a hf hi).continuous
    continuous_invFun := (conjugateAt_lipschitz f.symm (f a) hi hf).continuous }
  let H := e.symm.toHomeomorph.trans (h.trans e.toHomeomorph)
  refine ⟨H,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e (conjugateAt f a (e.symm x))) (e (conjugateAt f a (e.symm y))) ≤ _
    rw [e.isometry.dist_eq]
    simpa only [e.symm.isometry.dist_eq] using (conjugateAt_lipschitz f a hf hi).dist_le_mul (e.symm x) (e.symm y)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (e (conjugateAt f.symm (f a) (e.symm x))) (e (conjugateAt f.symm (f a) (e.symm y))) ≤ _
    rw [e.isometry.dist_eq]
    simpa only [e.symm.isometry.dist_eq] using (conjugateAt_lipschitz f.symm (f a) hi hf).dist_le_mul (e.symm x) (e.symm y)
  · intro z
    change e (conjugateAt f a (e.symm (e ((e.symm z - e.symm p)⁻¹)))) = _
    simp only [e.symm_apply_apply,conjugateAt,inv_inv,a,sub_add_cancel]
    change e ((e.symm (F (e (e.symm z))) - e.symm (F (e (e.symm p))))⁻¹) = _
    simp only [e.apply_symm_apply,poleInversion,e]
end Mo510489
end

-- === MOD: Mo510489.BishopInvertedDisk ===
section
namespace Mo510489
open Set Metric
open scoped NNReal ComplexConjugate
open OMA.S_mo_510489
private theorem invertedDisk_algebra (p w : ℂ) :
    let d := ‖p‖^2 - 1
    ‖d • w + conj p‖^2 - 1 = d * (‖p*w+1‖^2 - ‖w‖^2) := by
  dsimp only
  simp only [Complex.sq_norm, Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.conj_re,Complex.conj_im,
    Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im]
  ring
private theorem inv_mem_disk_iff {p w : ℂ} (hp : 1 < ‖p‖) (hw : w ≠ 0) :
    ‖w⁻¹ + p‖ < 1 ↔ ‖(‖p‖^2-1) • w + conj p‖ < 1 := by
  have hd : 0 < ‖p‖^2 - 1 := by nlinarith
  have he : ‖w⁻¹+p‖ * ‖w‖ = ‖p*w+1‖ := by
    rw [← norm_mul,add_mul,inv_mul_cancel₀ hw,add_comm]
  have hnorm : ‖w⁻¹+p‖ < 1 ↔ ‖p*w+1‖ < ‖w‖ := by
    calc
      _ ↔ ‖w⁻¹+p‖ * ‖w‖ < 1 * ‖w‖ := (mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hw)).symm
      _ ↔ _ := by rw [he,one_mul]
  rw [hnorm]
  have h := invertedDisk_algebra p w
  dsimp only at h
  have hs : ‖p*w+1‖ < ‖w‖ ↔ ‖p*w+1‖^2 - ‖w‖^2 < 0 := by
    rw [sub_neg]; exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).symm
  have hs' : ‖(‖p‖^2-1) • w + conj p‖ < 1 ↔ ‖(‖p‖^2-1) • w + conj p‖^2 - 1 < 0 := by
    rw [sub_neg]
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg ((‖p‖^2-1) • w + conj p)) zero_le_one).symm
  rw [hs,hs',h]
  constructor
  · exact mul_neg_of_pos_of_neg hd
  · intro hneg
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hd.le hn)) hneg
private theorem complex_inverted_disk {p : ℂ} (hp : 1 < ‖p‖) :
    let d := ‖p‖^2-1
    (fun z : ℂ => (z-p)⁻¹) '' ball 0 1 = ball ((-d⁻¹) • conj p) d⁻¹ := by
  let d := ‖p‖^2-1
  have hd : 0 < d := by dsimp [d]; nlinarith
  have hc (w : ℂ) : w ∈ ball ((-d⁻¹) • conj p) d⁻¹ ↔ ‖d • w + conj p‖ < 1 := by
    rw [mem_ball,dist_eq_norm]
    have he : d • (w - (-d⁻¹) • conj p) = d • w + conj p := by
      rw [smul_sub,smul_smul,mul_neg,mul_inv_cancel₀ hd.ne',neg_one_smul,sub_neg_eq_add]
    rw [← he,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    change ‖w - (-d⁻¹) • conj p‖ < d⁻¹ ↔ _
    rw [← one_div,lt_div_iff₀ hd,mul_comm]
  ext w
  change (∃ z ∈ ball (0:ℂ) 1, (z-p)⁻¹ = w) ↔ w ∈ ball ((-d⁻¹) • conj p) d⁻¹
  rw [hc]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hne : z-p ≠ 0 := sub_ne_zero.mpr (fun h => by
      subst z
      exact (lt_asymm hp (mem_ball_zero_iff.mp hz)))
    apply (inv_mem_disk_iff hp (inv_ne_zero hne)).mp
    simpa using mem_ball_zero_iff.mp hz
  · intro h
    have hw : w ≠ 0 := by
      rintro rfl
      exact (not_lt_of_gt hp) (by simpa only [smul_zero,zero_add,Complex.norm_conj] using h)
    exact ⟨w⁻¹+p,mem_ball_zero_iff.mpr ((inv_mem_disk_iff hp hw).mpr h),by simp⟩
theorem poleInversion_unitDisk {p : Plane} (hp : 1 < ‖p‖) :
    let e := Complex.orthonormalBasisOneI.repr
    let d := ‖p‖^2 - 1
    poleInversion p '' ball 0 1 = ball (e ((-d⁻¹) • conj (e.symm p))) d⁻¹ := by
  let e := Complex.orthonormalBasisOneI.repr
  have hp' : 1 < ‖e.symm p‖ := by simpa only [e.symm.norm_map] using hp
  have hh := congrArg (fun S : Set ℂ => e '' S) (complex_inverted_disk hp')
  have heb (v : ℂ) (r : ℝ) : e '' ball v r = ball (e v) r := e.toIsometryEquiv.image_ball v r
  rw [e.symm.norm_map,heb] at hh
  change poleInversion p '' ball 0 1 = ball (e ((-(‖p‖^2-1)⁻¹) • conj (e.symm p))) (‖p‖^2-1)⁻¹
  rw [← hh,Set.image_image]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨e.symm y,mem_ball_zero_iff.mpr (by simpa only [e.symm.norm_map] using mem_ball_zero_iff.mp hy),rfl⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨e u,mem_ball_zero_iff.mpr (by simpa only [e.norm_map] using mem_ball_zero_iff.mp hu),?_⟩
    change e ((e.symm (e u)-e.symm p)⁻¹) = _
    rw [e.symm_apply_apply]
theorem pole_notMem_closure_of_bounded_inversion {U : Set Plane} (hU : IsOpen U) (p : Plane)
    (hb : Bornology.IsBounded (poleInversion p '' U)) : p ∉ closure U := by
  intro hp
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  let m := |M| + 1
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨z,hz,hne,hd⟩ : ∃ z ∈ U, z ≠ p ∧ dist z p < m⁻¹ := by
    by_cases hu : p ∈ U
    · obtain ⟨z,⟨hball,hz⟩,hne⟩ := (accPt_iff_nhds.mp (hU.preperfect p hu))
        _ (ball_mem_nhds p (inv_pos.mpr hm))
      exact ⟨z,hz,hne,hball⟩
    · obtain ⟨z,hz,hball⟩ := Metric.mem_closure_iff.mp hp m⁻¹ (inv_pos.mpr hm)
      exact ⟨z,hz,fun he => hu (he ▸ hz),by simpa only [dist_comm p] using hball⟩
  have hdm := hM _ (mem_image_of_mem _ hz)
  have hval : ‖poleInversion p z‖ = (dist z p)⁻¹ := by
    let e := Complex.orthonormalBasisOneI.repr
    change ‖e ((e.symm z-e.symm p)⁻¹)‖ = _
    rw [e.norm_map,norm_inv,← dist_eq_norm,e.symm.isometry.dist_eq]
  rw [hval] at hdm
  have hd₀ := dist_pos.mpr hne
  have hgt : m < (dist z p)⁻¹ := by
    rw [← one_div,lt_div_iff₀ hd₀,mul_comm]
    exact (lt_div_iff₀ hm).mp (by simpa only [one_div] using hd)
  linarith [le_abs_self M]
theorem exists_disk_similarity (c : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ S : Plane ≃ₜ Plane, LipschitzWith ⟨r,hr.le⟩ S ∧ LipschitzWith ⟨r⁻¹,(inv_pos.mpr hr).le⟩ S.symm ∧
      S '' ball 0 1 = ball c r := by
  let S := (Homeomorph.smulOfNeZero (α := Plane) r hr.ne').trans (Homeomorph.addLeft c)
  refine ⟨S,?_,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (c+r • x) (c+r • y) ≤ r * dist x y
    rw [dist_add_left]
    exact (dist_smul_le ..).trans (by rw [Real.norm_eq_abs,abs_of_pos hr])
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (r⁻¹ • (-c+x)) (r⁻¹ • (-c+y)) ≤ r⁻¹ * dist x y
    exact (dist_smul_le ..).trans (by rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),dist_add_left])
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change dist (c+r • x) c < r
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr
    · intro hz
      refine ⟨r⁻¹ • (z-c),?_,?_⟩
      · apply mem_ball_zero_iff.mpr
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul,div_lt_one hr,← dist_eq_norm]
        exact hz
      · change c + r • (r⁻¹ • (z-c)) = z
        rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
theorem diskModel_of_bounded_poleInversion (F : Plane ≃ₜ Plane) (p : Plane) {L K : ℝ≥0}
    (hL : 0 < L) (hK : 0 < K) (hF : LipschitzWith L F) (hI : LipschitzWith K F.symm)
    (hb : Bornology.IsBounded (poleInversion (F p) '' (F '' ball 0 1))) :
    ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
      LipschitzWith k H.symm ∧ l*k = (L*K)^3 ∧
      H '' ball 0 1 = poleInversion (F p) '' (F '' ball 0 1) := by
  have hn := pole_notMem_closure_of_bounded_inversion (F.isOpenMap _ isOpen_ball) (F p) hb
  have hp : 1 < ‖p‖ := by
    by_contra! h
    apply hn
    rw [← F.image_closure]
    exact mem_image_of_mem F (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr h)
  let d := ‖p‖^2-1
  have hd : 0 < d := by dsimp [d]; nlinarith
  let r : ℝ≥0 := ⟨d⁻¹,(inv_pos.mpr hd).le⟩
  have hr : 0 < r := by exact_mod_cast inv_pos.mpr hd
  let e := Complex.orthonormalBasisOneI.repr
  let c := e ((-d⁻¹) • conj (e.symm p))
  obtain ⟨S,hS,hJ,hB⟩ := exists_disk_similarity c (inv_pos.mpr hd)
  obtain ⟨G,hG,hN,hpG⟩ := exists_bilipschitz_pole_conjugate F p hF hI
  refine ⟨S.trans G, (L*K^2)*r, r⁻¹*(K*L^2),by positivity,by positivity,?_,?_,?_,?_⟩
  · exact hG.comp hS
  · exact hJ.comp hN
  · calc
      _ = (r*r⁻¹) * (L*K)^3 := by ring
      _ = _ := by rw [mul_inv_cancel₀ hr.ne',one_mul]
  · have hB' : S '' ball 0 1 = poleInversion p '' ball 0 1 :=
      hB.trans (poleInversion_unitDisk hp).symm
    rw [show (S.trans G : Plane → Plane) = G ∘ S from rfl, Set.image_comp G S,hB',image_image,image_image]
    exact image_congr (fun z _ => hpG z)
end Mo510489
end

-- === MOD: Mo510489.BishopMobiusDiskModels ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489 (Plane interval)
private noncomputable abbrev coord := Complex.orthonormalBasisOneI.repr
public noncomputable def fractionalLinearPlane (a b c d : ℂ) (z : Plane) : Plane :=
  coord ((a * coord.symm z + b) / (c * coord.symm z + d))
private theorem exists_complex_similarity (u v : ℂ) (hv : v ≠ 0) :
    ∃ S : Plane ≃ₜ Plane, LipschitzWith ‖v‖₊ S ∧ LipschitzWith ‖v‖₊⁻¹ S.symm ∧
      ∀ x, S x = coord (u + v * coord.symm x) := by
  let h := (Homeomorph.mulLeft₀ v hv).trans (Homeomorph.addLeft u)
  let S := coord.symm.toHomeomorph.trans (h.trans coord.toHomeomorph)
  refine ⟨S,?_,?_,fun _ => rfl⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (coord (u+v*coord.symm x)) (coord (u+v*coord.symm y)) ≤ ‖v‖ * dist x y
    rw [coord.isometry.dist_eq,dist_add_left,dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm,coord.symm.isometry.dist_eq]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (coord (v⁻¹*(-u+coord.symm x))) (coord (v⁻¹*(-u+coord.symm y))) ≤ ‖v‖⁻¹ * dist x y
    rw [coord.isometry.dist_eq,dist_eq_norm,← mul_sub,norm_mul,norm_inv,← dist_eq_norm,dist_add_left,coord.symm.isometry.dist_eq]
private theorem postcompose_disk_similarity (E S : Plane ≃ₜ Plane) {L K R : ℝ≥0}
    (hL : 0 < L) (hK : 0 < K) (hR : 0 < R) (hf : LipschitzWith L E) (hi : LipschitzWith K E.symm)
    (hS : LipschitzWith R S) (hJ : LipschitzWith R⁻¹ S.symm) :
    ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
      LipschitzWith k H.symm ∧ l*k = L*K ∧ H '' ball 0 1 = S '' (E '' ball 0 1) := by
  refine ⟨E.trans S,R*L,K*R⁻¹,mul_pos hR hL,mul_pos hK (inv_pos.mpr hR),hS.comp hf,hi.comp hJ,?_,?_⟩
  · calc
      _ = (R*R⁻¹)*(L*K) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hR.ne',one_mul]
  · exact image_comp S E _
private theorem fractionalLinear_split {a b c d z : ℂ} (hc : c ≠ 0) (hz : z ≠ -d/c) :
    (a*z+b)/(c*z+d) = a/c + ((b*c-a*d)/c^2)*(z - (-d/c))⁻¹ := by
  have hcd : c*z+d ≠ 0 := by
    intro he
    apply hz
    apply (eq_div_iff hc).mpr
    linear_combination he
  have hdiff : z - (-d/c) = (c*z+d)/c := by field_simp; ring
  rw [hdiff, inv_div]
  generalize hden : c*z+d = den
  have hn : den ≠ 0 := hden ▸ hcd
  field_simp [hc, hn]
  rw [← hden]
  ring
theorem diskModel_of_bounded_fractionalLinear (E : Plane ≃ₜ Plane) {L K : ℝ≥0}
    (hL : 0 < L) (hK : 0 < K) (hE : LipschitzWith L E) (hJ : LipschitzWith K E.symm)
    (a b c d : ℂ) (hdet : a*d-b*c ≠ 0)
    (hb : Bornology.IsBounded (fractionalLinearPlane a b c d '' (E '' ball 0 1))) :
    ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
      LipschitzWith k H.symm ∧ l*k ≤ max (L*K) ((L*K)^3) ∧
      H '' ball 0 1 = fractionalLinearPlane a b c d '' (E '' ball 0 1) := by
  let V := E '' ball (0:Plane) 1
  let M := fractionalLinearPlane a b c d
  by_cases hc : c = 0
  · subst c
    have hv : a/d ≠ 0 := by
      apply div_ne_zero
      · rintro rfl
        simp at hdet
      · rintro rfl
        simp at hdet
    obtain ⟨S,hS,hI,hseq⟩ := exists_complex_similarity (b/d) (a/d) hv
    obtain ⟨H,l,k,hl,hk,hH,hJ',hprod,himg⟩ := postcompose_disk_similarity E S hL hK
      (nnnorm_pos.mpr hv) hE hJ hS hI
    refine ⟨H,l,k,hl,hk,hH,hJ',hprod.le.trans (le_max_left ..),himg.trans (image_congr ?_)⟩
    intro z _
    rw [hseq,fractionalLinearPlane,zero_mul,zero_add,add_div]
    congr 1
    ring
  · let q := coord (-d/c)
    let v := (b*c-a*d)/c^2
    have hv : v ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hdet))) (pow_ne_zero _ hc)
    obtain ⟨S,hS,hI,hseq⟩ := exists_complex_similarity (a/c) v hv
    have heq {z : Plane} (hz : z ≠ q) : S (poleInversion q z) = M z := by
      have hz' : coord.symm z ≠ -d/c := fun h => hz (coord.symm.injective (by simpa [q] using h))
      rw [hseq]
      change coord (a/c+v*(coord.symm (coord ((coord.symm z - coord.symm q)⁻¹)))) = _
      rw [coord.symm_apply_apply]
      change coord (a/c+v*(coord.symm z - coord.symm (coord (-d/c)))⁻¹) = _
      rw [coord.symm_apply_apply]
      exact congrArg coord (fractionalLinear_split hc hz').symm
    have hbound : Bornology.IsBounded (poleInversion q '' V) := by
      apply (hI.isBounded_image (hb.union (Bornology.isBounded_singleton (x := S 0)))).subset
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨S (poleInversion q z),?_,S.symm_apply_apply _⟩
      by_cases he : z = q
      · right
        simp [he,poleInversion]
      · left
        rw [heq he]
        exact mem_image_of_mem M hz
    have hp := pole_notMem_closure_of_bounded_inversion (E.isOpenMap _ isOpen_ball) q hbound
    have hset : S '' (poleInversion q '' V) = M '' V := by
      rw [image_image]
      exact image_congr (fun z hz => heq (fun he => hp (he ▸ subset_closure hz)))
    have hbound' : Bornology.IsBounded (poleInversion (E (E.symm q)) '' (E '' ball 0 1)) := by
      simpa only [E.apply_symm_apply] using hbound
    obtain ⟨H,l,k,hl,hk,hH,hN,hprod,himg⟩ :=
      diskModel_of_bounded_poleInversion E (E.symm q) hL hK hE hJ hbound'
    rw [E.apply_symm_apply] at himg
    obtain ⟨H',l',k',hl',hk',hH',hN',hprod',himg'⟩ := postcompose_disk_similarity H S hl hk
      (nnnorm_pos.mpr hv) hH hN hS hI
    refine ⟨H',l',k',hl',hk',hH',hN',(hprod'.trans hprod).le.trans (le_max_right ..),?_⟩
    rw [himg',himg]
    exact hset
theorem exists_disk_models_of_mobius_circular_top {a b : ℝ} (ha : 0 < a) (hab : a < b) (F : ℝ≥0) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ f : ℝ → ℝ, LipschitzOnWith F f interval →
      f 0 = 0 → f 1 = 0 → (∀ s ∈ interval, f s ≤ circularCapHeight b s) →
      ∀ α β γ δ : ℂ, α*δ-β*γ ≠ 0 →
        let V := graphBand (Ioo 0 1) f (circularCapHeight a - f)
        Bornology.IsBounded (fractionalLinearPlane α β γ δ '' V) →
        ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
          LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = fractionalLinearPlane α β γ δ '' V := by
  obtain ⟨L,K,hL,hK,hmodels⟩ := exists_disk_models_of_circular_top ha hab F
  refine ⟨max (L*K) ((L*K)^3),(mul_pos hL hK).trans_le (le_max_left ..),?_⟩
  intro f hf h₀ h₁ hcap α β γ δ hdet
  dsimp only
  intro hb
  obtain ⟨E,hE,hJ,hset⟩ := hmodels f hf h₀ h₁ hcap
  rw [← hset] at hb ⊢
  exact diskModel_of_bounded_fractionalLinear E hL hK hE hJ α β γ δ hdet hb
end Mo510489
end

-- === MOD: Mo510489.BishopRootLens ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489
private noncomputable abbrev coords := Complex.orthonormalBasisOneI.repr
public noncomputable def rootLensArc (c : ℝ) (upper : Bool) (t : ℝ) : Plane :=
  coords ⟨t, if upper then circularCapHeight c t else -circularCapHeight c t⟩
public noncomputable def rootLens (c : ℝ) : Set Plane :=
  graphBand (Ioo 0 1) (-circularCapHeight c) (circularCapHeight c - (-circularCapHeight c))
private theorem cap_nonneg {c t : ℝ} (hc : 0 < c) (ht : t ∈ interval) : 0 ≤ circularCapHeight c t := by
  unfold circularCapHeight
  have hp := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  nlinarith [Real.sq_sqrt (show 0 ≤ c^2+t*(1-t) by positivity),Real.sqrt_nonneg (c^2+t*(1-t))]
private theorem cap_pos {c t : ℝ} (hc : 0 < c) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < circularCapHeight c t := by
  unfold circularCapHeight
  have hp := mul_pos ht.1 (sub_pos.mpr ht.2)
  nlinarith [Real.sq_sqrt (show 0 ≤ c^2+t*(1-t) by positivity),Real.sqrt_nonneg (c^2+t*(1-t))]
private theorem cap_in_refDisk {c t v : ℝ} (hc : 0 < c) (ht : t ∈ Ioo (0:ℝ) 1)
    (hv : |v| ≤ circularCapHeight c t) :
    ‖(⟨t,v⟩ : ℂ) - (1/2:ℂ)‖ < 1/2 := by
  have htop := circularCapHeight_circle ⟨ht.1.le,ht.2.le⟩ c
  have hpos := cap_pos hc ht
  have hs : v^2 ≤ (circularCapHeight c t)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg v) hpos.le).mpr hv
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,show ((1/2:ℂ)).re = 1/2 by norm_num,
    show ((1/2:ℂ)).im = 0 by norm_num,sub_zero]
  nlinarith [mul_pos hc hpos]
theorem rootLensArc_start_end {c : ℝ} (hc : 0 < c) (u : Bool) :
    rootLensArc c u 0 = 0 ∧ rootLensArc c u 1 = coords 1 := by
  cases u <;> simp [rootLensArc,circularCapHeight,Real.sqrt_sq hc.le,show (⟨0,0⟩ : ℂ) = 0 from rfl,show (⟨1,0⟩ : ℂ) = 1 from rfl]
theorem rootLensArc_cont {c : ℝ} (hc : 0 < c) (u : Bool) :
    ContinuousOn (rootLensArc c u) interval := by
  have hf := (circularCapHeight_lipschitz hc).continuousOn
  cases u
  · exact coords.continuous.comp_continuousOn (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk hf.neg))
  · exact coords.continuous.comp_continuousOn (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk hf))
theorem rootLensArc_injective (c : ℝ) (u : Bool) : Function.Injective (rootLensArc c u) := by
  intro t s he
  exact congrArg Complex.re (coords.injective he)
theorem rootLensArc_interior_mem {c : ℝ} (hc : 0 < c) (u : Bool) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    rootLensArc c u t ∈ ball (coords (1/2)) (1/2) := by
  rw [mem_ball,rootLensArc,coords.isometry.dist_eq,dist_eq_norm]
  apply cap_in_refDisk hc ht
  cases u <;> simp [abs_of_pos (cap_pos hc ht)]
theorem rootLensArc_interiors_disjoint {c : ℝ} (hc : 0 < c) :
    Disjoint (cutInterior (rootLensArc c true)) (cutInterior (rootLensArc c false)) := by
  apply disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,he⟩
  have h := coords.injective he
  have hst : s=t := congrArg Complex.re h
  have hval : -circularCapHeight c s = circularCapHeight c t := congrArg Complex.im h
  subst s
  linarith [cap_pos hc ht]
theorem rootLens_subset_refDisk {c : ℝ} (hc : 0 < c) : rootLens c ⊆ ball (coords (1/2)) (1/2) := by
  rintro _ ⟨s,hs,a,ha,rfl⟩
  rw [mem_ball,graphFiber,coords.isometry.dist_eq,dist_eq_norm]
  apply cap_in_refDisk hc hs
  change |-circularCapHeight c s + a*(circularCapHeight c s - -circularCapHeight c s)| ≤ _
  apply abs_le.mpr
  have hp := cap_pos hc hs
  constructor <;> nlinarith [mul_pos ha.1 hp, mul_pos (sub_pos.mpr ha.2) hp]
theorem rootLens_mobius_diskModels {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ α β γ δ : ℂ, α*δ-β*γ ≠ 0 →
      Bornology.IsBounded (fractionalLinearPlane α β γ δ '' rootLens c) →
      ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
        LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = fractionalLinearPlane α β γ δ '' rootLens c := by
  let L : ℝ≥0 := ⟨(2*c)⁻¹,by positivity⟩
  obtain ⟨D,hD,h⟩ := exists_disk_models_of_mobius_circular_top hc (show c<c+1 by linarith) L
  have hneg : LipschitzOnWith L (-circularCapHeight c) interval := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simpa [L] using (circularCapHeight_lipschitz hc).dist_le_mul s hs t ht
  refine ⟨D,hD,h _ hneg ?_ ?_ ?_⟩
  · simp [circularCapHeight,Real.sqrt_sq hc.le]
  · simp [circularCapHeight,Real.sqrt_sq hc.le]
  · intro s hs
    exact (neg_nonpos.mpr (cap_nonneg hc hs)).trans (cap_nonneg (by linarith) hs)
public noncomputable def rootClosedLens (c : ℝ) : Set Plane :=
  graphBand interval (-circularCapHeight c) (circularCapHeight c - (-circularCapHeight c))
theorem rootLens_subset_closedLens (c : ℝ) : rootLens c ⊆ rootClosedLens c := by
  rintro z ⟨s,hs,a,ha,rfl⟩
  exact ⟨s,⟨hs.1.le,hs.2.le⟩,a,⟨ha.1.le,ha.2.le⟩,rfl⟩
theorem isCompact_rootClosedLens (c : ℝ) : IsCompact (rootClosedLens c) := by
  let v (p : ℝ × ℝ) := graphFiber (-circularCapHeight c) (circularCapHeight c - (-circularCapHeight c)) p.1 p.2
  have hf : Continuous (circularCapHeight c) := by unfold circularCapHeight; fun_prop
  have hv : Continuous v := coords.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_fst.prodMk ((hf.comp continuous_fst).neg.add
      (continuous_snd.mul ((hf.comp continuous_fst).sub (hf.comp continuous_fst).neg)))))
  have he : v '' (interval ×ˢ interval) = rootClosedLens c := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.1,hp.1,p.2,hp.2,rfl⟩
    · rintro ⟨s,hs,a,ha,rfl⟩
      exact ⟨(s,a),⟨hs,ha⟩,rfl⟩
  exact he ▸ (isCompact_Icc.prod isCompact_Icc).image hv
theorem rootLensArc_mem_closedLens {c t : ℝ} (u : Bool) (ht : t ∈ interval) :
    rootLensArc c u t ∈ rootClosedLens c := by
  cases u
  · refine ⟨t,ht,0,⟨le_rfl,zero_le_one⟩,?_⟩
    simp [graphFiber,rootLensArc]
  · refine ⟨t,ht,1,⟨zero_le_one,le_rfl⟩,?_⟩
    simp [graphFiber,rootLensArc]
theorem rootClosedLens_cases {c : ℝ} (hc : 0 < c) {z : Plane} (hz : z ∈ rootClosedLens c) :
    z ∈ rootLens c ∨ ∃ u : Bool, ∃ t ∈ interval, rootLensArc c u t = z := by
  obtain ⟨s,hs,a,ha,rfl⟩ := hz
  have htip (t : ℝ) (h : t = 0 ∨ t = 1) : circularCapHeight c t = 0 := by
    rcases h with rfl|rfl <;> simp [circularCapHeight,Real.sqrt_sq hc.le]
  by_cases hs' : s ∈ Ioo (0:ℝ) 1
  · by_cases ha' : a ∈ Ioo (0:ℝ) 1
    · exact Or.inl ⟨s,hs',a,ha',rfl⟩
    · have he : a = 0 ∨ a = 1 := by
        by_contra! h
        exact ha' ⟨lt_of_le_of_ne ha.1 h.1.symm,lt_of_le_of_ne ha.2 h.2⟩
      rcases he with rfl|rfl
      · exact Or.inr ⟨false,s,hs,by simp [graphFiber,rootLensArc]⟩
      · exact Or.inr ⟨true,s,hs,by simp [graphFiber,rootLensArc]⟩
  · have he : s = 0 ∨ s = 1 := by
      by_contra! h
      exact hs' ⟨lt_of_le_of_ne hs.1 h.1.symm,lt_of_le_of_ne hs.2 h.2⟩
    exact Or.inr ⟨true,s,hs,by simp [graphFiber,rootLensArc,htip s he]⟩
theorem rootLensArc_mem_closedDisk {c : ℝ} (hc : 0 < c) (u : Bool) {t : ℝ} (ht : t ∈ interval) :
    rootLensArc c u t ∈ closedBall (coords (1/2)) (1/2) := by
  rcases eq_or_lt_of_le ht.1 with h|h
  · rw [← h,(rootLensArc_start_end hc u).1,mem_closedBall,dist_zero_left,coords.norm_map]
    norm_num
  rcases eq_or_lt_of_le ht.2 with h'|h'
  · rw [h',(rootLensArc_start_end hc u).2,mem_closedBall,coords.isometry.dist_eq,dist_eq_norm]
    norm_num
  exact ball_subset_closedBall (rootLensArc_interior_mem hc u ⟨h,h'⟩)
theorem rootClosedLens_subset_closedDisk {c : ℝ} (hc : 0 < c) :
    rootClosedLens c ⊆ closedBall (coords (1/2)) (1/2) := by
  intro z hz
  rcases rootClosedLens_cases hc hz with hm|⟨u,t,ht,rfl⟩
  · exact ball_subset_closedBall (rootLens_subset_refDisk hc hm)
  · exact rootLensArc_mem_closedDisk hc u ht
theorem rootLensArc_notMem_rootLens {c : ℝ} (hc : 0 < c) (u : Bool) (t : ℝ) :
    rootLensArc c u t ∉ rootLens c := by
  rintro ⟨s,hs,a,ha,he⟩
  have h := coords.injective he
  have hst : s=t := congrArg Complex.re h
  subst t
  have hp := cap_pos hc hs
  have hv := congrArg Complex.im h
  change -circularCapHeight c s + a*(circularCapHeight c s - -circularCapHeight c s) =
    (if u then circularCapHeight c s else -circularCapHeight c s) at hv
  cases u <;> simp only [Bool.false_eq_true,↓reduceIte] at hv <;>
    nlinarith [mul_pos ha.1 hp,mul_pos (sub_pos.mpr ha.2) hp]
end Mo510489
end

-- === MOD: Mo510489.BishopRootLensAngle ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal InnerProductSpace ComplexConjugate
open OMA.S_mo_510489
private noncomputable abbrev e := Complex.orthonormalBasisOneI.repr
private theorem cap_deriv_zero {c : ℝ} (hc : 0 < c) :
    HasDerivAt (circularCapHeight c) (1/(2*c)) 0 := by
  have hi := hasDerivAt_id (0:ℝ)
  have hg : HasDerivAt (fun t : ℝ => c^2 + t*(1-t)) 1 0 := by
    simpa using (hi.mul (hi.const_sub 1)).const_add (c^2)
  have hs := (hg.sqrt (by simp [hc.ne'])).sub_const c
  rw [zero_mul,add_zero,Real.sqrt_sq hc.le] at hs
  exact hs
private noncomputable def tangentFactor (c : ℝ) (u : Bool) : ℂ :=
  ⟨1, if u then 1/(2*c) else -(1/(2*c))⟩
private theorem root_deriv {c : ℝ} (hc : 0 < c) (u : Bool) :
    HasDerivAt (fun s => e.symm (rootLensArc c u s)) (tangentFactor c u) 0 := by
  have h := cap_deriv_zero hc
  have h' : HasDerivAt (fun s : ℝ => if u then circularCapHeight c s else -circularCapHeight c s)
      (if u then 1/(2*c) else -(1/(2*c))) 0 := by
    cases u <;> first | exact h | exact h.neg
  have pair := HasDerivAt.prodMk (hasDerivAt_id (0:ℝ)) h'
  have hh := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 pair
  simp only [rootLensArc,LinearIsometryEquiv.symm_apply_apply]
  exact hh
private theorem tangent_sine {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) (u : Bool) :
    Real.sin α * ‖tangentFactor (Real.tan α/2) u‖ = 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hr : 1/(2*(Real.tan α/2)) = Real.cos α/Real.sin α := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  have hf : ‖tangentFactor (Real.tan α/2) u‖^2 = 1 + (Real.cos α/Real.sin α)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    cases u <;> simp [tangentFactor,hr] <;> ring
  apply (sq_eq_sq₀ (mul_nonneg hs.le (norm_nonneg _)) zero_le_one).mp
  rw [mul_pow,hf]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq α]
theorem rootLensChart_radial_angle {X A : ℂ} (hax : A ≠ X) (t : ℝ) {α : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (u : Bool) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (A*t-2*Complex.I*(A-X)) (A*Complex.I) t Complex.I
    ∃ v : Plane, v ≠ 0 ∧ HasDerivAt (M ∘ rootLensArc c u) v 0 ∧
      |⟪v,e A-e X⟫_ℝ| = Real.sin α * ‖v‖ * ‖A-X‖ := by
  let c := Real.tan α/2
  have hc : 0 < c := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num)
  let z := fun s => e.symm (rootLensArc c u s)
  let d := tangentFactor c u
  let V := (-2*(A-X))*d
  have hd : d ≠ 0 := by
    intro hh
    have he := congrArg Complex.re hh
    norm_num [d,tangentFactor] at he
  have hV : V ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hax)) hd
  have hz : HasDerivAt z d 0 := root_deriv hc u
  have hz₀ : z 0 = 0 := by simp only [z,(rootLensArc_start_end hc u).1,map_zero]
  let N := A*t-2*Complex.I*(A-X)
  let B := A*Complex.I
  have hdv := ((hz.const_mul N).add_const B).div ((hz.const_mul (t:ℂ)).add_const Complex.I)
    (by rw [hz₀,mul_zero,zero_add]; exact Complex.I_ne_zero)
  have heq : (N*d*((t:ℂ)*z 0+Complex.I) - (N*z 0+B)*((t:ℂ)*d)) / ((t:ℂ)*z 0+Complex.I)^2 = V := by
    rw [hz₀,mul_zero,mul_zero,zero_add,zero_add,Complex.I_sq,div_neg,div_one]
    dsimp [N,B,V]
    linear_combination 2*(A-X)*d*Complex.I_sq
  have hder : HasDerivAt (fun s => (N*z s+B)/((t:ℂ)*z s+Complex.I)) V 0 := by
    rw [← heq]
    exact hdv
  refine ⟨e V,fun h => hV (e.injective (h.trans e.map_zero.symm)),?_,?_⟩
  · exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hder
  · rw [real_inner_comm,← e.map_sub,e.inner_map_map,e.norm_map,Complex.inner]
    have hfac := tangent_sine hα hαπ u
    have hre : d.re = 1 := rfl
    have hreal : (V * conj (A-X)).re = -2 * ‖A-X‖^2 := by
      change ((-2*(A-X)*d) * conj (A-X)).re = _
      rw [show (-2*(A-X)*d)*conj (A-X) = (-2*d)*((A-X)*conj (A-X)) by ring,
        Complex.mul_conj,← Complex.sq_norm]
      simp [Complex.mul_re,-Complex.ofReal_pow,hre]
    rw [hreal,abs_mul,show |(-2:ℝ)|=2 by norm_num,abs_of_nonneg (sq_nonneg _)]
    have hn : ‖V‖ = 2*‖A-X‖*‖d‖ := by simp [V]
    change Real.sin α * ‖d‖ = 1 at hfac
    rw [hn]
    linear_combination -2 * ‖A-X‖^2 * hfac
end Mo510489
end

-- === MOD: Mo510489.BishopRootLensChart ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489
private noncomputable abbrev refCenter := (1/2 : ℂ)
private theorem disk_power (z : ℂ) : ‖z-refCenter‖^2 = ‖z‖^2 - z.re + 1/4 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    show refCenter.re = 1/2 by norm_num [refCenter],show refCenter.im = 0 by norm_num [refCenter],sub_zero]
  ring
private theorem denominator_power (t : ℝ) (z : ℂ) :
    ‖(t:ℂ)*z+Complex.I‖^2 - ‖(t:ℂ)*z+Complex.I-2*Complex.I*z‖^2 =
      4*(z.re-‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num]
  ring
private theorem chart_den_ne (t : ℝ) {z : ℂ} (hz : z ∈ closedBall refCenter (1/2)) :
    (t:ℂ)*z+Complex.I ≠ 0 := by
  have hnorm : ‖z-refCenter‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hp := disk_power z
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hnorm
  intro he
  by_cases ht : t = 0
  · simp [ht] at he
  · have hre : t*z.re = 0 := by simpa [Complex.mul_re] using congrArg Complex.re he
    have hzre := (mul_eq_zero.mp hre).resolve_left ht
    have hz' : z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    simp [hz'] at he
private noncomputable def chartValue (x a : ℂ) (t : ℝ) (z : ℂ) :=
  a - (2*Complex.I*(a-x))*z / ((t:ℂ)*z+Complex.I)
private theorem chart_det (x a : ℂ) (t : ℝ) (ha : a ≠ x) :
    (a*t - 2*Complex.I*(a-x))*Complex.I - (a*Complex.I)*t ≠ 0 := by
  have he : (a*t - 2*Complex.I*(a-x))*Complex.I - (a*Complex.I)*t = 2*(a-x) := by
    linear_combination -2*(a-x)*Complex.I_sq
  rw [he]
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr ha)
private theorem chart_frac (x a : ℂ) (t : ℝ) {z : ℂ} (hden : (t:ℂ)*z+Complex.I ≠ 0) :
    ((a*t-2*Complex.I*(a-x))*z+a*Complex.I)/((t:ℂ)*z+Complex.I) = chartValue x a t z := by
  unfold chartValue
  field_simp
  ring
private theorem chart_inside {x a : ℂ} (ha : a ≠ x) (t : ℝ) {z : ℂ}
    (hz : z ∈ ball refCenter (1/2)) : chartValue x a t z ∈ ball x ‖a-x‖ := by
  let D := (t:ℂ)*z+Complex.I
  have hd : D ≠ 0 := chart_den_ne t (ball_subset_closedBall hz)
  have hval : chartValue x a t z - x = (a-x)*((D - 2*Complex.I*z)/D) := by
    unfold chartValue
    change a - 2*Complex.I*(a-x)*z / D - x = _
    field_simp
    ring
  have hp := denominator_power t z
  have hz' : ‖z-refCenter‖ < 1/2 := by simpa only [mem_ball,dist_eq_norm] using hz
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hz'
  have hlt : ‖D-2*Complex.I*z‖ < ‖D‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖D‖^2 - ‖D-2*Complex.I*z‖^2 = _ at hp
    linarith [disk_power z]
  rw [mem_ball,dist_eq_norm,hval,norm_mul,norm_div]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr ha))
    ((div_lt_one (norm_pos_iff.mpr hd)).mpr hlt)
private theorem frac_injective {α β γ δ z w : ℂ} (hdet : α*δ-β*γ ≠ 0)
    (hz : γ*z+δ ≠ 0) (hw : γ*w+δ ≠ 0)
    (he : (α*z+β)/(γ*z+δ) = (α*w+β)/(γ*w+δ)) : z=w := by
  have h := (div_eq_div_iff hz hw).mp he
  have hp : (α*δ-β*γ)*(z-w) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hdet)
theorem exists_rootLens_chart_of_contacts_explicit {P : Set Plane} {x a b : Plane}
    (ha : a ∈ medialContacts P x) (hb : b ∈ medialContacts P x) (hab : a ≠ b) :
    ∃ α β γ δ : ℂ, α*δ-β*γ ≠ 0 ∧
      let M := fractionalLinearPlane α β γ δ
      ContinuousOn M (closedBall (e (1/2)) (1/2)) ∧ InjOn M (closedBall (e (1/2)) (1/2)) ∧
      M 0 = a ∧ M (e 1) = b ∧ MapsTo M (ball (e (1/2)) (1/2)) (ball x (clearance P x)) ∧
      ∃ t : ℝ, α = e.symm a*t-2*Complex.I*(e.symm a-e.symm x) ∧ β = e.symm a*Complex.I ∧ γ = t ∧ δ = Complex.I := by
  let X := e.symm x
  let A := e.symm a
  let B := e.symm b
  have hA : ‖A-X‖ = clearance P x := by rw [← dist_eq_norm,e.symm.isometry.dist_eq]; exact ha.2
  have hB : ‖B-X‖ = clearance P x := by rw [← dist_eq_norm,e.symm.isometry.dist_eq]; exact hb.2
  have hax : A ≠ X := by
    intro he
    have hh : ‖B-X‖ = 0 := by rw [hB,← hA,he,sub_self,norm_zero]
    have hb' := sub_eq_zero.mp (norm_eq_zero.mp hh)
    exact hab (e.symm.injective (he.trans hb'.symm))
  have hba : B ≠ A := fun h => hab (e.symm.injective h.symm)
  let t := (bishopMobius X A B).re
  have ht : (t:ℂ) = bishopMobius X A B := Complex.ext rfl (by
    simp only [Complex.ofReal_im]
    exact ((bishopMobius_im_eq_zero_iff hba).mpr (hB.trans hA.symm)).symm)
  let α := A*t-2*Complex.I*(A-X)
  let β := A*Complex.I
  let M := fractionalLinearPlane α β t Complex.I
  refine ⟨α,β,t,Complex.I,chart_det X A t hax,?_,?_,?_,?_,?_,t,rfl,rfl,rfl,rfl⟩
  · have hh : ContinuousOn (fun z : ℂ => (α*z+β)/((t:ℂ)*z+Complex.I)) (closedBall refCenter (1/2)) :=
      (continuous_const.mul continuous_id |>.add continuous_const).continuousOn.div
      (continuous_const.mul continuous_id |>.add continuous_const).continuousOn
      (fun _ hz => chart_den_ne t hz)
    apply e.continuous.comp_continuousOn
    exact hh.comp e.symm.continuous.continuousOn (fun z hz => by
      change dist (e.symm z) refCenter ≤ _
      rw [← e.isometry.dist_eq (e.symm z) refCenter,e.apply_symm_apply]
      exact hz)
  · intro z hz w hw he
    apply e.symm.injective
    apply frac_injective (chart_det X A t hax) _ _ (e.injective he)
    · apply chart_den_ne
      change dist (e.symm z) refCenter ≤ _
      rw [← e.isometry.dist_eq (e.symm z) refCenter,e.apply_symm_apply]
      exact hz
    · apply chart_den_ne
      change dist (e.symm w) refCenter ≤ _
      rw [← e.isometry.dist_eq (e.symm w) refCenter,e.apply_symm_apply]
      exact hw
  · change e ((α*e.symm 0+β)/((t:ℂ)*e.symm 0+Complex.I)) = a
    rw [map_zero,mul_zero,mul_zero,zero_add,zero_add]
    change e (A*Complex.I/Complex.I) = a
    rw [mul_div_cancel_right₀ _ Complex.I_ne_zero,e.apply_symm_apply]
  · change e ((α*e.symm (e 1)+β)/((t:ℂ)*e.symm (e 1)+Complex.I)) = b
    rw [e.symm_apply_apply]
    have hn : (t:ℂ)*1+Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
    rw [chart_frac X A t hn]
    have h := bishopMobiusInverse_bishopMobius hax hba
    dsimp [chartValue]
    rw [mul_one,mul_one,ht]
    change e (bishopMobiusInverse X A (bishopMobius X A B)) = b
    rw [h,e.apply_symm_apply]
  · intro z hz
    have hz' : e.symm z ∈ ball refCenter (1/2) := by
      rw [mem_ball,← e.isometry.dist_eq (e.symm z) refCenter,e.apply_symm_apply]
      exact hz
    have hh := chart_inside hax t hz'
    change dist (e ((α*e.symm z+β)/((t:ℂ)*e.symm z+Complex.I))) x < _
    rw [chart_frac X A t (chart_den_ne t (ball_subset_closedBall hz')),← e.apply_symm_apply x,e.isometry.dist_eq]
    simpa only [mem_ball,hA,e.apply_symm_apply] using hh
theorem exists_rootLens_chart_of_contacts {P : Set Plane} {x a b : Plane}
    (ha : a ∈ medialContacts P x) (hb : b ∈ medialContacts P x) (hab : a ≠ b) :
    ∃ α β γ δ : ℂ, α*δ-β*γ ≠ 0 ∧
      let M := fractionalLinearPlane α β γ δ
      ContinuousOn M (closedBall (e (1/2)) (1/2)) ∧ InjOn M (closedBall (e (1/2)) (1/2)) ∧
      M 0 = a ∧ M (e 1) = b ∧ MapsTo M (ball (e (1/2)) (1/2)) (ball x (clearance P x)) := by
  obtain ⟨α,β,γ,δ,hdet,hcont,hinj,h₀,h₁,hmap,_⟩ := exists_rootLens_chart_of_contacts_explicit ha hb hab
  exact ⟨α,β,γ,δ,hdet,hcont,hinj,h₀,h₁,hmap⟩
end Mo510489
end

-- === MOD: Mo510489.BishopActualRootLens ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489
public noncomputable def rootLensCuts (M : Plane → Plane) (c : ℝ) : Set Curve :=
  Set.range (fun u : Bool => M ∘ rootLensArc c u)
private theorem rootLens_transported_crosscuts {P : Set Plane} {M : Plane → Plane}
    {c : ℝ} (hc : 0 < c) (hcont : ContinuousOn M (closedBall (e (1/2)) (1/2)))
    (hinj : InjOn M (closedBall (e (1/2)) (1/2))) (h₀ : M 0 ∈ frontier P) (h₁ : M (e 1) ∈ frontier P)
    (hmap : MapsTo M (ball (e (1/2)) (1/2)) P) :
    (∀ u : Bool, IsCrosscut P (M ∘ rootLensArc c u)) ∧
      Disjoint (cutInterior (M ∘ rootLensArc c true)) (cutInterior (M ∘ rootLensArc c false)) := by
  constructor
  · intro u
    have hm : MapsTo (rootLensArc c u) interval (closedBall (e (1/2)) (1/2)) :=
      fun _ ht => rootLensArc_mem_closedDisk hc u ht
    refine ⟨hcont.comp (rootLensArc_cont hc u) hm, hinj.comp (rootLensArc_injective c u).injOn hm,
      ?_,?_,fun t ht => hmap (rootLensArc_interior_mem hc u ht)⟩
    · simpa only [Function.comp_apply,(rootLensArc_start_end hc u).1] using h₀
    · simpa only [Function.comp_apply,(rootLensArc_start_end hc u).2] using h₁
  · apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,he⟩
    have hh := hinj (rootLensArc_mem_closedDisk hc false ⟨hs.1.le,hs.2.le⟩)
      (rootLensArc_mem_closedDisk hc true ⟨ht.1.le,ht.2.le⟩) he
    exact disjoint_left.mp (rootLensArc_interiors_disjoint hc) ⟨t,ht,rfl⟩ ⟨s,hs,hh⟩
private theorem rootLens_is_component {P : Set Plane} (ho : IsOpen P) {M : Plane → Plane}
    {c : ℝ} (hc : 0 < c) (hcont : ContinuousOn M (closedBall (e (1/2)) (1/2)))
    (hinj : InjOn M (closedBall (e (1/2)) (1/2))) (h₀ : M 0 ∈ frontier P) (h₁ : M (e 1) ∈ frontier P)
    (hmap : MapsTo M (ball (e (1/2)) (1/2)) P)
    (hopen : IsOpen (M '' rootLens c)) (hconn : IsPreconnected (M '' rootLens c))
    {z : Plane} (hz : z ∈ M '' rootLens c) :
    connectedComponentIn (remainder P (rootLensCuts M c)) z = M '' rootLens c := by
  let W := M '' rootLens c
  let R := remainder P (rootLensCuts M c)
  have hWR : W ⊆ R := by
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨hmap (rootLens_subset_refDisk hc hp),?_⟩
    intro hcut
    obtain ⟨γ,hγ⟩ := mem_iUnion.mp hcut
    obtain ⟨hγ,hmem⟩ := mem_iUnion.mp hγ
    obtain ⟨u,rfl⟩ := hγ
    obtain ⟨t,ht,he⟩ := hmem
    have hh := hinj (rootLensArc_mem_closedDisk hc u ⟨ht.1.le,ht.2.le⟩)
      (ball_subset_closedBall (rootLens_subset_refDisk hc hp)) he
    exact rootLensArc_notMem_rootLens hc u t (hh.symm ▸ hp)
  have hK : IsClosed (M '' rootClosedLens c) :=
    ((isCompact_rootClosedLens c).image_of_continuousOn (hcont.mono (rootClosedLens_subset_closedDisk hc))).isClosed
  have hcl : closure W ⊆ M '' rootClosedLens c :=
    hK.closure_subset_iff.mpr (image_mono (rootLens_subset_closedLens c))
  have hrel : closure W ∩ R ⊆ W := by
    rintro p ⟨hp,hR⟩
    obtain ⟨s,hs,rfl⟩ := hcl hp
    rcases rootClosedLens_cases hc hs with h|⟨u,t,ht,rfl⟩
    · exact mem_image_of_mem M h
    · exfalso
      by_cases h₀' : t = 0
      · exact h₀.2 (ho.interior_eq.symm ▸ (by simpa only [h₀',(rootLensArc_start_end hc u).1] using hR.1))
      by_cases h₁' : t = 1
      · exact h₁.2 (ho.interior_eq.symm ▸ (by simpa only [h₁',(rootLensArc_start_end hc u).2] using hR.1))
      apply hR.2
      apply mem_iUnion.mpr
      refine ⟨M ∘ rootLensArc c u,mem_iUnion.mpr ⟨mem_range_self u,?_⟩⟩
      exact ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm h₀'),lt_of_le_of_ne ht.2 h₁'⟩,rfl⟩
  have hzR := hWR hz
  apply Set.Subset.antisymm _ (hconn.subset_connectedComponentIn hz hWR)
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
    ⟨z,mem_connectedComponentIn hzR,hz⟩
  exact fun _ h => hrel ⟨h.1,connectedComponentIn_subset R z h.2⟩
public def IsRootLensComponentFor (P : Set Plane) (c : ℝ) (x a b : Plane) (D : ℝ≥0) (M : Plane → Plane) : Prop :=
        let W := M '' rootLens c
        (∀ u : Bool, IsCrosscut P (M ∘ rootLensArc c u) ∧
           (M ∘ rootLensArc c u) 0 = a ∧ (M ∘ rootLensArc c u) 1 = b) ∧
        Disjoint (cutInterior (M ∘ rootLensArc c true)) (cutInterior (M ∘ rootLensArc c false)) ∧
        W ⊆ ball x (clearance P x) ∧ W.Nonempty ∧
        (∀ z ∈ W, connectedComponentIn (remainder P (rootLensCuts M c)) z = W) ∧
        ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
          LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = W
public def IsRootLensComponent (P : Set Plane) (c : ℝ) (x a b : Plane) (D : ℝ≥0) : Prop :=
  ∃ α β γ δ : ℂ, α*δ-β*γ ≠ 0 ∧ IsRootLensComponentFor P c x a b D (fractionalLinearPlane α β γ δ)
theorem rootLens_component_at_contacts_explicit {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ P : Set Plane, JordanPolygon P → ∀ x a b : Plane,
      a ∈ medialContacts P x → b ∈ medialContacts P x → a ≠ b → ∃ t : ℝ, IsRootLensComponentFor P c x a b D
        (fractionalLinearPlane (e.symm a*t-2*Complex.I*(e.symm a-e.symm x)) (e.symm a*Complex.I) t Complex.I) := by
  obtain ⟨D,hD,hmodels⟩ := rootLens_mobius_diskModels hc
  refine ⟨D,hD,?_⟩
  intro P hp x a b ha hb hab
  obtain ⟨α,β,γ,δ,_,hcont,hinj,h₀,h₁,hmap,t,rfl,rfl,rfl,rfl⟩ := exists_rootLens_chart_of_contacts_explicit ha hb hab
  let M := fractionalLinearPlane (e.symm a*t-2*Complex.I*(e.symm a-e.symm x)) (e.symm a*Complex.I) t Complex.I
  have h₀' : M 0 ∈ frontier P := by
    dsimp only [M]
    rw [h₀]
    exact ha.1
  have h₁' : M (e 1) ∈ frontier P := by
    dsimp only [M]
    rw [h₁]
    exact hb.1
  have hmapP := hmap.mono_right (ball_clearance_subset P x)
  have hcuts := rootLens_transported_crosscuts hc hcont hinj h₀' h₁' hmapP
  have hW : M '' rootLens c ⊆ ball x (clearance P x) := by
    rintro _ ⟨p,hp,rfl⟩
    exact hmap (rootLens_subset_refDisk hc hp)
  have hax : e.symm a ≠ e.symm x := by
    intro he
    have h₁ := mem_sphere.mp ha.2
    have h₂ := mem_sphere.mp hb.2
    have hax := e.symm.injective he
    rw [hax,dist_self] at h₁
    exact hab (hax.trans (dist_eq_zero.mp (h₂.trans h₁.symm)).symm)
  have hdet : (e.symm a*t-2*Complex.I*(e.symm a-e.symm x))*Complex.I - (e.symm a*Complex.I)*t ≠ 0 := by
    intro he
    apply sub_ne_zero.mpr hax
    linear_combination he/2 + (e.symm a-e.symm x)*Complex.I_sq
  obtain ⟨H,l,k,hl,hk,hH,hI,hbound,hE⟩ := hmodels _ _ _ _ hdet (isBounded_ball.subset hW)
  refine ⟨t,?_,hcuts.2,hW,?_,?_,H,l,k,hl,hk,hH,hI,hbound,hE⟩
  · intro u
    exact ⟨hcuts.1 u, by simpa only [Function.comp_apply,(rootLensArc_start_end hc u).1] using h₀,
      by simpa only [Function.comp_apply,(rootLensArc_start_end hc u).2] using h₁⟩
  · rw [← hE]
    exact (nonempty_ball.mpr (by norm_num)).image H
  · apply rootLens_is_component hp.1 hc hcont hinj h₀' h₁' hmapP
    · rw [← hE]; exact H.isOpenMap _ isOpen_ball
    · rw [← hE]
      exact (convex_ball (0:Plane) 1).isPreconnected.image _ H.continuous.continuousOn
theorem rootLens_component_at_contacts {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ P : Set Plane, JordanPolygon P → ∀ x a b : Plane,
      a ∈ medialContacts P x → b ∈ medialContacts P x → a ≠ b → IsRootLensComponent P c x a b D := by
  obtain ⟨D,hD,h⟩ := rootLens_component_at_contacts_explicit hc
  refine ⟨D,hD,?_⟩
  intro P hp x a b ha hb hab
  obtain ⟨t,ht⟩ := h P hp x a b ha hb hab
  have hax : e.symm a ≠ e.symm x := by
    intro he
    have h₁ := mem_sphere.mp ha.2
    have h₂ := mem_sphere.mp hb.2
    have hax := e.symm.injective he
    rw [hax,dist_self] at h₁
    exact hab (hax.trans (dist_eq_zero.mp (h₂.trans h₁.symm)).symm)
  refine ⟨_,_,_,_,?_,ht⟩
  intro he
  apply sub_ne_zero.mpr hax
  linear_combination he/2 + (e.symm a-e.symm x)*Complex.I_sq
theorem JordanPolygon.exists_rootLens_component {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ P : Set Plane, JordanPolygon P → P ≠ univ →
      ∃ x ∈ medialAxis P, ∃ a b : Plane, a ≠ b ∧ medialContacts P x = {a,b} ∧
      ∃ α β γ δ : ℂ, α*δ-β*γ ≠ 0 ∧
        let M := fractionalLinearPlane α β γ δ
        let W := M '' rootLens c
        (∀ u : Bool, IsCrosscut P (M ∘ rootLensArc c u) ∧
           (M ∘ rootLensArc c u) 0 = a ∧ (M ∘ rootLensArc c u) 1 = b) ∧
        Disjoint (cutInterior (M ∘ rootLensArc c true)) (cutInterior (M ∘ rootLensArc c false)) ∧
        W ⊆ ball x (clearance P x) ∧ W.Nonempty ∧
        (∀ z ∈ W, connectedComponentIn (remainder P (rootLensCuts M c)) z = W) ∧
        ∃ (H : Plane ≃ₜ Plane) (l k : ℝ≥0), 0 < l ∧ 0 < k ∧ LipschitzWith l H ∧
          LipschitzWith k H.symm ∧ l*k ≤ D ∧ H '' ball 0 1 = W := by
  obtain ⟨D,hD,h⟩ := rootLens_component_at_contacts hc
  refine ⟨D,hD,?_⟩
  intro P hp hproper
  obtain ⟨x,hx,a,b,hab,hpair⟩ := hp.exists_two_contact_root hproper
  exact ⟨x,hx,a,b,hab,hpair,h P hp x a b (hpair ▸ (by simp)) (hpair ▸ (by simp)) hab⟩
theorem RegularMedialStoppingTree.rootLens_component {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ {P : Set Plane} {hp : JordanPolygon P} {hne : P ≠ univ} {lo hi : ℝ}
      (T : RegularMedialStoppingTree hp hne lo hi α) (a b : Plane),
      a ≠ b → medialContacts P T.root.val = {a,b} →
      IsRootLensComponent P (Real.tan α / 2) T.root.val a b D := by
  obtain ⟨D,hD,h⟩ := rootLens_component_at_contacts (show 0 < Real.tan α / 2 from
    div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num))
  refine ⟨D,hD,?_⟩
  intro P hp hne lo hi T a b hab hpair
  exact h P hp T.root.val a b (hpair ▸ (by simp)) (hpair ▸ (by simp)) hab
theorem RegularMedialStoppingTree.rootLens_component_with_angle {α : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ {P : Set Plane} {hp : JordanPolygon P} {hne : P ≠ univ} {lo hi : ℝ}
      (T : RegularMedialStoppingTree hp hne lo hi α) (a b : Plane),
      a ≠ b → medialContacts P T.root.val = {a,b} → ∃ t : ℝ,
      let x := T.root.val
      let A := e.symm a
      let X := e.symm x
      let c := Real.tan α/2
      let M := fractionalLinearPlane (A*t-2*Complex.I*(A-X)) (A*Complex.I) t Complex.I
      IsRootLensComponentFor P c x a b D M ∧
        ∀ u : Bool, ∃ v : Plane, v ≠ 0 ∧ HasDerivAt (M ∘ rootLensArc c u) v 0 ∧
          |inner ℝ v (a-x)| = Real.sin α * ‖v‖ * clearance P x := by
  obtain ⟨D,hD,h⟩ := rootLens_component_at_contacts_explicit (show 0 < Real.tan α / 2 from
    div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num))
  refine ⟨D,hD,?_⟩
  intro P hp hne lo hi T a b hab hpair
  have ha : a ∈ medialContacts P T.root.val := hpair ▸ (by simp)
  have hb : b ∈ medialContacts P T.root.val := hpair ▸ (by simp)
  obtain ⟨t,ht⟩ := h P hp T.root.val a b ha hb hab
  have hR : ‖e.symm a - e.symm T.root.val‖ = clearance P T.root.val := by
    rw [← dist_eq_norm,e.symm.isometry.dist_eq]; exact ha.2
  have hax : e.symm a ≠ e.symm T.root.val :=
    sub_ne_zero.mp (norm_ne_zero_iff.mp (hR.trans_gt (clearance_pos hp.1 hne T.root.property.1)).ne')
  refine ⟨t,ht,?_⟩
  intro u
  obtain ⟨v,hv,hd,hangle⟩ := rootLensChart_radial_angle hax t hα hαπ u
  exact ⟨v,hv,hd,by simpa only [e.apply_symm_apply,hR] using hangle⟩
end Mo510489
end

-- === MOD: Mo510489.BishopGraphGluing ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489 (interval)
private theorem nonincreasing_of_locally_strict_drop {g : ℝ → ℝ} {E : Set ℝ}
    (hc : E.Countable) (hg : ContinuousOn g interval)
    (hlocal : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ E →
      ∃ d > 0, ∀ s ∈ interval, s < t → t - s < d → g t < g s) :
    AntitoneOn g interval := by
  intro x hx y hy hxy
  by_contra! h
  have hlt : x < y := lt_of_le_of_ne hxy (fun he => h.ne (congrArg g he))
  have hsub : Icc x y ⊆ interval := Icc_subset_Icc hx.1 hy.2
  apply h.not_ge
  apply (Cardinal.Real.Ioo_countable_iff).mp
  apply (hc.image g).mono
  intro v hv
  obtain ⟨u,hu,hgu⟩ := intermediate_value_Icc hxy (hg.mono hsub)
    (show v ∈ Icc (g x) (g y) from ⟨hv.1.le,hv.2.le⟩)
  let U := Icc x y ∩ g ⁻¹' {v}
  have hU : IsCompact U := isCompact_Icc.of_isClosed_subset
    ((hg.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    inter_subset_left
  obtain ⟨t,ht,hmin⟩ := hU.exists_isLeast ⟨u,hu,hgu⟩
  have hxt : x < t := lt_of_le_of_ne ht.1.1 (fun he => hv.1.ne (he ▸ ht.2))
  have hty : t < y := lt_of_le_of_ne ht.1.2 (fun he => hv.2.ne' (he ▸ ht.2))
  refine ⟨t,?_,ht.2⟩
  by_contra htE
  obtain ⟨d,hd,H⟩ := hlocal t ⟨hx.1.trans_lt hxt,hty.trans_le hy.2⟩ htE
  let s := max x (t - d/2)
  have hxs : x ≤ s := le_max_left _ _
  have hst : s < t := max_lt hxt (by linarith)
  have hnear : t-s < d := by
    have hle : t-d/2 ≤ s := le_max_right _ _
    linarith
  have hsI := hsub ⟨hxs,hst.le.trans ht.1.2⟩
  have hgt : v < g s := (show g t = v from ht.2) ▸ H s hsI hst hnear
  obtain ⟨w,hw,hew⟩ := intermediate_value_Icc hxs
    (hg.mono (Icc_subset_Icc hx.1 hsI.2)) (show v ∈ Icc (g x) (g s) from ⟨hv.1.le,hgt.le⟩)
  exact (hw.2.trans_lt hst).not_ge (hmin (show w ∈ U from ⟨⟨hw.1,hw.2.trans (hst.le.trans ht.1.2)⟩,hew⟩))
private theorem upper_growth_of_backward_slope {K : ℝ≥0} {E : Set ℝ} (hE : E.Countable)
    {f : ℝ → ℝ} (hf : ContinuousOn f interval)
    (hh : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ E → ∃ d > 0,
      ∀ s ∈ interval, s < t → t-s < d → f t-f s ≤ (K:ℝ)*(t-s))
    {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) (hxy : x ≤ y) :
    f y-f x ≤ (K:ℝ)*(y-x) := by
  by_contra! he
  have hdist : 0 < y-x := by
    apply sub_pos.mpr (lt_of_le_of_ne hxy _)
    rintro rfl
    simp at he
  have hratio := (lt_div_iff₀ hdist).mpr he
  obtain ⟨k,hK,hk⟩ := exists_between hratio
  let g := fun s : ℝ => f s-k*s
  have hg : ContinuousOn g interval := hf.sub ((continuous_const.mul continuous_id).continuousOn)
  have H := nonincreasing_of_locally_strict_drop (g := g) hE hg (by
    intro t ht hte
    obtain ⟨d,hd,H⟩ := hh t ht hte
    refine ⟨d,hd,?_⟩
    intro s hs hst hd'
    have hle := H s hs hst hd'
    have hmul := mul_lt_mul_of_pos_right hK (sub_pos.mpr hst)
    dsimp only [g]
    linarith)
  exact not_le_of_gt (by dsimp only [g]; linarith [(lt_div_iff₀ hdist).mp hk]) (H hx hy hxy)
theorem LipschitzOnWith_of_countable_exceptional_slopes {K : ℝ≥0} {f : ℝ → ℝ}
    {E : Set ℝ} (hE : E.Countable) (hf : ContinuousOn f interval)
    (hloc : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ E → ∃ d > 0,
      ∀ s ∈ interval, s < t → t-s < d → |f t-f s| ≤ (K:ℝ)*(t-s)) :
    LipschitzOnWith K f interval := by
  have habs {x y : ℝ} (hx : x ∈ interval) (hy : y ∈ interval) (hxy : x ≤ y) :
      |f y-f x| ≤ (K:ℝ)*(y-x) := by
    apply abs_le.mpr
    refine ⟨?_,upper_growth_of_backward_slope (K := K) hE hf (fun t ht he => ?_) hx hy hxy⟩
    · have h := upper_growth_of_backward_slope (K := K) hE (f := -f) hf.neg (fun t ht he => by
        obtain ⟨d,hd,H⟩ := hloc t ht he
        refine ⟨d,hd,?_⟩
        intro s hs hst hd'
        exact (abs_le.mp (H s hs hst hd')).1 |> fun h => by
          change -f t - -f s ≤ _
          linarith) hx hy hxy
      change -f y - -f x ≤ _ at h
      linarith
    · obtain ⟨d,hd,H⟩ := hloc t ht he
      exact ⟨d,hd,fun s hs hst hd' => (abs_le.mp (H s hs hst hd')).2⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total x y with h|h
  · rw [dist_comm (f x) (f y),dist_comm x y,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact habs hx hy h
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact habs hy hx h
theorem LipschitzOnWith_of_upper_support_graphs {K : ℝ≥0} {f : ℝ → ℝ} {E : Set ℝ}
    (hE : E.Countable) (hf : ContinuousOn f interval)
    (hsupport : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ E → ∃ d > 0, ∃ g : ℝ → ℝ, g t = f t ∧
      LipschitzOnWith K g (Icc (t-d) (t+d)) ∧
      ∀ s ∈ interval, |s-t| < d → f s ≤ g s) :
    LipschitzOnWith K f interval := by
  have hlocal (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hte : t ∉ E) :
      ∃ d > 0, ∀ s ∈ interval, |s-t| < d → f s-f t ≤ (K:ℝ)*|s-t| := by
    obtain ⟨d,hd,g,he,hg,hcmp⟩ := hsupport t ht hte
    refine ⟨d,hd,fun s hs hsd => ?_⟩
    have hnear : s ∈ Icc (t-d) (t+d) := by
      obtain ⟨hl,hr⟩ := abs_lt.mp hsd
      exact ⟨by linarith,by linarith⟩
    have hcenter : t ∈ Icc (t-d) (t+d) := ⟨by linarith,by linarith⟩
    have h := hg.dist_le_mul s hnear t hcenter
    rw [Real.dist_eq,Real.dist_eq,he] at h
    exact (sub_le_sub_right (hcmp s hs hsd) _).trans ((le_abs_self _).trans h)
  let R := fun t : ℝ => 1-t
  have hR : MapsTo R interval interval := fun t ht => ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩
  have hRo : MapsTo R (Ioo (0:ℝ) 1) (Ioo 0 1) := fun t ht =>
    ⟨sub_pos.mpr ht.2,by linarith [ht.1]⟩
  have hback : Function.Injective R := fun x y h => by dsimp only [R] at h; linarith
  have h₁ : ∀ x ∈ interval, ∀ y ∈ interval, x ≤ y → f x-f y ≤ (K:ℝ)*(y-x) := by
    intro x hx y hy hxy
    have h := upper_growth_of_backward_slope (K := K) hE (f := -f) hf.neg (by
      intro t ht hte
      obtain ⟨d,hd,H⟩ := hlocal t ht hte
      refine ⟨d,hd,fun s hs hst hn => ?_⟩
      have he : |s-t| = t-s := by rw [abs_of_nonpos (sub_nonpos.mpr hst.le)]; ring
      have hh := H s hs (he.symm ▸ hn)
      rw [he] at hh
      change -f t - -f s ≤ _
      linarith) hx hy hxy
    change -f y - -f x ≤ _ at h
    linarith
  have h₂ : ∀ x ∈ interval, ∀ y ∈ interval, x ≤ y → f y-f x ≤ (K:ℝ)*(y-x) := by
    intro x hx y hy hxy
    have hRh : ContinuousOn (fun t => -f (R t)) interval :=
      (hf.comp (continuous_const.sub continuous_id).continuousOn hR).neg
    have hRord : R y ≤ R x := by dsimp only [R]; linarith
    have h := upper_growth_of_backward_slope (K := K) (hE.preimage hback) hRh (by
      intro t ht hte
      obtain ⟨d,hd,H⟩ := hlocal (R t) (hRo ht) hte
      refine ⟨d,hd,fun s hs hst hn => ?_⟩
      have he : |R s-R t| = t-s := by
        rw [show R s-R t = t-s by dsimp only [R]; ring,abs_of_pos (sub_pos.mpr hst)]
      have hh := H (R s) (hR hs) (he.symm ▸ hn)
      rw [he] at hh
      linarith) (hR hy) (hR hx) hRord
    have hRR (t : ℝ) : R (R t) = t := by dsimp only [R]; ring
    change -f (R (R x)) - -f (R (R y)) ≤ (K:ℝ)*(R x-R y) at h
    rw [hRR,hRR,show R x-R y = y-x by dsimp only [R]; ring] at h
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rcases le_total x y with h|h
  · rw [dist_comm (f x) (f y),dist_comm x y,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith [h₁ x hx y hy h],h₂ x hx y hy h⟩
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by linarith [h₁ y hy x hx h],h₂ y hy x hx h⟩
end Mo510489
end

-- === MOD: Mo510489.BishopCrescentReduction ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
public def RegularMedialStoppingTree.positiveCuts (T : RegularMedialStoppingTree hp hproper lo hi α) : Set Curve :=
  ⋃ c ∈ activeStopCenters P T.child T.root.val, T.cuts c
theorem RegularMedialStoppingTree.positiveCuts_spec (T : RegularMedialStoppingTree hp hproper lo hi α)
    {γ : Curve} (h : γ ∈ T.positiveCuts) : IsCrosscut P γ ∧
      Nonempty (NormalizedCut P γ (Real.pi^2/(2*α)) (Real.sin α)) := by
  obtain ⟨c,_,hc⟩ := mem_iUnion₂.mp h
  have H := (T.cuts_spec c).1.2.2.1 γ hc
  exact ⟨H.1,H.2.1⟩
theorem RegularMedialStoppingTree.countable_positiveCuts (T : RegularMedialStoppingTree hp hproper lo hi α) :
    T.positiveCuts.Countable := by
  have hc := countable_iUnion fun n => (T.level_spec (n+1)).1.countable
  have hcenters : (activeStopCenters P T.child T.root.val).Countable := by
    apply (hc.preimage (f := (Subtype.val : ↥(medialAxis P \ {T.root.val}) → Plane)) Subtype.val_injective).mono
    rintro x ⟨n,hn⟩
    exact mem_iUnion.mpr ⟨n,hn⟩
  exact hcenters.biUnion fun c _ => (T.cuts_spec c).1.1.countable
theorem RegularMedialStoppingTree.isOpen_positive_remainder (T : RegularMedialStoppingTree hp hproper lo hi α) :
    IsOpen (remainder P T.positiveCuts) :=
  isOpen_remainder_of_locallyFinite hp.1 (fun _ h => (T.positiveCuts_spec h).1) T.locally_finite
theorem RegularMedialStoppingTree.disjoint_positive_of_ancestor
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (H : ∀ c ∈ activeStopCenters P T.child T.root.val, ∀ d ∈ activeStopCenters P T.child T.root.val,
      c ≠ d → d.val ∉ connectedComponentIn (medialAxis P \ {c.val}) T.root.val →
      ∀ γ ∈ T.cuts c, ∀ η ∈ T.cuts d, Disjoint (cutInterior γ) (cutInterior η)) :
    T.positiveCuts.Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
  intro γ hγ η hη hne
  obtain ⟨x,hx,hγ⟩ := mem_iUnion₂.mp hγ
  obtain ⟨y,hy,hη⟩ := mem_iUnion₂.mp hη
  by_cases he : x = y
  · subst y
    exact (T.cuts_spec x).1.2.2.2 hγ hη hne
  by_cases h₁ : y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val
  · by_cases h₂ : x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val
    · exact disjoint_cuts_of_directed_medialStopFamilies hp T.root.property x.property y.property hproper
        (fun h => he (Subtype.ext h)) h₁ h₂ (T.cuts_spec x) (T.cuts_spec y) γ hγ η hη
    · exact (H y hy x hx (Ne.symm he) h₂ η hη γ hγ).symm
  · exact H x hx y hy he h₁ γ hγ η hη
theorem RegularMedialStoppingTree.locallyFinite_add_root (T : RegularMedialStoppingTree hp hproper lo hi α)
    (R : Set Curve) (hR : R.Finite) :
    LocallyFinite (fun γ : ↥(R ∪ T.positiveCuts) => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) := by
  let f (c : ↥(R ∪ T.positiveCuts)) := (Subtype.val : P → Plane) ⁻¹' cutInterior c.val
  let j : R ⊕ ↥T.positiveCuts → ↥(R ∪ T.positiveCuts) :=
    Sum.elim (fun c => ⟨c.val,Or.inl c.property⟩) (fun c => ⟨c.val,Or.inr c.property⟩)
  have hj : Function.Surjective j := by
    rintro ⟨γ,hγ⟩
    rcases hγ with h|h
    · exact ⟨Sum.inl ⟨γ,h⟩,rfl⟩
    · exact ⟨Sum.inr ⟨γ,h⟩,rfl⟩
  let := hR.to_subtype
  apply LocallyFinite.of_comp_surjective (f := f) hj
  exact locallyFinite_sum.mpr ⟨locallyFinite_of_finite _,T.locally_finite⟩
public def HasCircularCrescentChart (a b : ℝ) (F : ℝ≥0) (W : Set Plane) : Prop :=
  ∃ (f : ℝ → ℝ) (u v w z : ℂ), LipschitzOnWith F f interval ∧ f 0 = 0 ∧ f 1 = 0 ∧
    (∀ s ∈ interval, f s ≤ circularCapHeight b s) ∧ u*z-v*w ≠ 0 ∧
    fractionalLinearPlane u v w z '' graphBand (Ioo 0 1) f (circularCapHeight a-f) = W
theorem crosscutDecomposition_of_stopping_crescents {a b lo hi α : ℝ} (ha : 0 < a) (hab : a < b)
    (F : ℝ≥0) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hpoly : ∀ (P : Set Plane) (hp : JordanPolygon P), ∃ (hproper : P ≠ univ)
      (T : RegularMedialStoppingTree hp hproper lo hi α) (R : Set Curve), R.Finite ∧
      (∀ γ ∈ R, IsCrosscut P γ ∧ Nonempty (NormalizedCut P γ (Real.pi^2/(2*α)) (Real.sin α))) ∧
      (R ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
      ∀ w ∈ remainder P (R ∪ T.positiveCuts),
        HasCircularCrescentChart a b F (connectedComponentIn (remainder P (R ∪ T.positiveCuts)) w)) :
    CrosscutDecomposition := by
  obtain ⟨D,_,hmodel⟩ := exists_disk_models_of_mobius_circular_top ha hab F
  apply crosscutDecomposition_of_polygon_disk_models (D := max 1 D) (le_max_left ..)
    (M := Real.pi^2/(2*α)) (κ := Real.sin α) (by positivity)
    (Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos]))
  intro P hp
  obtain ⟨_,T,R,hfin,hR,hdis,hcomp⟩ := hpoly P hp
  refine ⟨R ∪ T.positiveCuts,fun γ h => h.elim (hR γ) (fun h => T.positiveCuts_spec h),
    fun _ hγ _ hη hne => hdis hγ hη hne,T.locallyFinite_add_root R hfin,?_⟩
  intro w hw
  obtain ⟨f,i,j,k,l,hf,h₀,h₁,hgap,hdet,he⟩ := hcomp w hw
  have hbound := hp.2.1.subset (fun z hz => (connectedComponentIn_subset _ _ hz).1 :
    connectedComponentIn (remainder P (R ∪ T.positiveCuts)) w ⊆ P)
  rw [← he] at hbound
  obtain ⟨e,L,K,hL,hK,hlip,hback,hD,him⟩ := hmodel f hf h₀ h₁ hgap i j k l hdet hbound
  exact ⟨e,L,K,hL,hK,hlip,hback,hD.trans (le_max_right ..),him.trans he⟩
theorem IsRootLensComponentFor.component_after_addition {P : Set Plane} {c : ℝ} {x a b : Plane}
    {D : ℝ≥0} {M : Plane → Plane} (H : IsRootLensComponentFor P c x a b D M) {A : Set Curve}
    (havoid : ∀ γ ∈ A, Disjoint (M '' rootLens c) (cutInterior γ)) :
    ∀ z ∈ M '' rootLens c,
      connectedComponentIn (remainder P (rootLensCuts M c ∪ A)) z = M '' rootLens c := by
  obtain ⟨_,_,_,_,hcomponent,F,L,K,_,_,_,_,_,hF⟩ := H
  let W := M '' rootLens c
  have hmono : remainder P (rootLensCuts M c ∪ A) ⊆ remainder P (rootLensCuts M c) := by
    intro p hp
    exact ⟨hp.1,fun h => hp.2 (by
      obtain ⟨γ,hγ,hp⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨γ,Or.inl hγ,hp⟩)⟩
  intro z hz
  have hW : W ⊆ remainder P (rootLensCuts M c ∪ A) := by
    intro p hp
    have hpc : p ∈ connectedComponentIn (remainder P (rootLensCuts M c)) z := by
      rw [hcomponent z hz]
      exact hp
    have hR := connectedComponentIn_subset _ _ hpc
    refine ⟨hR.1,?_⟩
    intro h
    obtain ⟨γ,hγ,hp'⟩ := mem_iUnion₂.mp h
    rcases hγ with hγ|hγ
    · exact hR.2 (mem_iUnion₂.mpr ⟨γ,hγ,hp'⟩)
    · exact disjoint_left.mp (havoid γ hγ) hp hp'
  apply Subset.antisymm
  · rw [← hcomponent z hz]
    exact connectedComponentIn_mono z hmono
  · have hconn : IsPreconnected W := by
      change IsPreconnected (M '' rootLens c)
      rw [← hF]
      exact (convex_ball (0:Plane) 1).isPreconnected.image _ F.continuous.continuousOn
    exact hconn.subset_connectedComponentIn hz hW
theorem circularCrescentChart_of_local_upper_support {a b : ℝ} {F : ℝ≥0}
    {W : Set Plane} {f : ℝ → ℝ} {E : Set ℝ} (hE : E.Countable)
    (hf : ContinuousOn f interval) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    (hcap : ∀ s ∈ interval, f s ≤ circularCapHeight b s)
    (hsupport : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ E → ∃ d > 0, ∃ g : ℝ → ℝ, g t = f t ∧
      LipschitzOnWith F g (Icc (t-d) (t+d)) ∧
      ∀ s ∈ interval, |s-t| < d → f s ≤ g s)
    {u v w z : ℂ} (hdet : u*z-v*w ≠ 0)
    (hW : fractionalLinearPlane u v w z '' graphBand (Ioo 0 1) f (circularCapHeight a-f) = W) :
    HasCircularCrescentChart a b F W :=
  ⟨f,u,v,w,z,LipschitzOnWith_of_upper_support_graphs hE hf hsupport,h₀,h₁,hcap,hdet,hW⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopCutNesting ===
section
namespace Mo510489
open Set
open OMA.S_mo_510489
theorem crosscut_outward_component_nested {P : Set Plane} (ho : IsOpen P)
    {σ τ : Curve} (hσ : IsCrosscut P σ)
    {x y w : Plane} (hw : w ∈ connectedComponentIn (P \ cutInterior σ) x)
    (hacc : w ∈ closure (connectedComponentIn (P \ cutInterior τ) y))
    (havoid : Disjoint (cutInterior σ) (connectedComponentIn (P \ cutInterior τ) y)) :
    connectedComponentIn (P \ cutInterior τ) y ⊆ connectedComponentIn (P \ cutInterior σ) x := by
  let X := P \ cutInterior σ
  let Y := P \ cutInterior τ
  have hX : IsOpen X := by
    have he : X = remainder P {σ} := by
      ext z
      simp [X,remainder,cutInterior]
    rw [he]
    apply isOpen_remainder_of_locallyFinite ho
    · intro γ hγ
      simpa [mem_singleton_iff.mp hγ] using hσ
    · let := (finite_singleton σ).to_subtype
      exact locallyFinite_of_finite _
  have hxo : IsOpen (connectedComponentIn X x) := hX.connectedComponentIn
  obtain ⟨v,hvX,hvY⟩ := (mem_closure_iff_nhds.mp hacc) _ (hxo.mem_nhds hw)
  have hYX : connectedComponentIn Y y ⊆ X := by
    intro z hz
    exact ⟨(connectedComponentIn_subset Y y hz).1,fun h => disjoint_left.mp havoid h hz⟩
  have h := isPreconnected_connectedComponentIn.subset_connectedComponentIn hvY hYX
  rwa [← connectedComponentIn_eq hvX] at h
theorem crosscut_outward_component_nested_of_parent_root_side {P : Set Plane} (ho : IsOpen P)
    {σ τ : Curve} (hσ : IsCrosscut P σ) {x y r w : Plane}
    (hw : w ∈ connectedComponentIn (P \ cutInterior σ) x)
    (hacc : w ∈ closure (connectedComponentIn (P \ cutInterior τ) y))
    (hr : r ∉ connectedComponentIn (P \ cutInterior τ) y)
    (hparent : cutInterior σ ⊆ connectedComponentIn (P \ cutInterior τ) r) :
    connectedComponentIn (P \ cutInterior τ) y ⊆ connectedComponentIn (P \ cutInterior σ) x := by
  apply crosscut_outward_component_nested ho hσ hw hacc
  apply disjoint_left.mpr
  intro z hz hzy
  have hzr := hparent hz
  apply hr
  have hrc : r ∈ connectedComponentIn (P \ cutInterior τ) r :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨z,hzr⟩)
  rwa [connectedComponentIn_eq hzy,← connectedComponentIn_eq hzr]
theorem disjoint_crosscuts_of_nested_outward_components {P : Set Plane}
    (σ : ℕ → Curve) (tip : ℕ → Plane)
    (hnest : ∀ n, connectedComponentIn (P \ cutInterior (σ (n+1))) (tip (n+1)) ⊆
      connectedComponentIn (P \ cutInterior (σ n)) (tip n))
    (hnext : ∀ n, cutInterior (σ (n+1)) ⊆ connectedComponentIn (P \ cutInterior (σ n)) (tip n)) :
    Pairwise (fun i j => Disjoint (cutInterior (σ i)) (cutInterior (σ j))) := by
  let W n := connectedComponentIn (P \ cutInterior (σ n)) (tip n)
  have hanti : Antitone W := antitone_nat_of_succ_le hnest
  have H {i j : ℕ} (hij : i < j) : Disjoint (cutInterior (σ i)) (cutInterior (σ j)) := by
    cases j with
    | zero => exact (Nat.not_lt_zero _ hij).elim
    | succ j =>
      apply disjoint_left.mpr
      intro z hz hzz
      have hz' := hanti (Nat.le_of_lt_succ hij) (hnext j hzz)
      exact (connectedComponentIn_subset _ _ hz').2 hz
  intro i j hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact H h
  · exact (H h).symm
end Mo510489
end

-- === MOD: Mo510489.BishopStopSidePropagation ===
section
namespace Mo510489
open Set Metric
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 1000000 in
theorem OutwardMedialStep.trans_stopSide {r x y z : Plane}
    (hp : JordanPolygon P) (hr : r ∈ medialAxis P) (hx : x ∈ medialAxis P)
    (hxy : OutwardMedialStep P r x y) (hyz : OutwardMedialStep P r y z) :
    OutwardMedialStep P r x z := by
  have hxroot := hxy.parent_on_root_side hp hr hx
  have hz := hyz.child_on_parent_side hp hxy.1.1 hxroot
  refine ⟨connectedComponentIn_subset _ _ hz,?_⟩
  intro hzr
  apply hxy.2
  rw [connectedComponentIn_eq hzr, ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hxy.1
set_option maxHeartbeats 1000000 in
theorem incomparable_stays_incomparable_of_outward_step {r x p y : Plane}
    (hp : JordanPolygon P) (hr : r ∈ medialAxis P) (hx : x ∈ medialAxis P)
    (hpM : p ∈ medialAxis P)
    (hxp : x ∈ connectedComponentIn (medialAxis P \ {p}) r)
    (hpx : p ∈ connectedComponentIn (medialAxis P \ {x}) r)
    (hy : OutwardMedialStep P r p y) :
    y ∈ connectedComponentIn (medialAxis P \ {x}) r ∧
      x ∈ connectedComponentIn (medialAxis P \ {y}) r := by
  have h₁ := hy.child_on_parent_side hp hpM hxp
  have hdiff : x ∉ connectedComponentIn (medialAxis P \ {p}) y := by
    intro h
    apply hy.2
    rw [connectedComponentIn_eq hxp, ← connectedComponentIn_eq h]
    exact mem_connectedComponentIn hy.1
  have h₂ := hp.opposite_branch_in_ancestor_component hpM hy.1
    (connectedComponentIn_subset _ _ hxp) hdiff
  rw [← connectedComponentIn_eq hpx] at h₁
  rw [← connectedComponentIn_eq (hy.parent_on_root_side hp hr hpM)] at h₂
  exact ⟨h₁,h₂⟩
public abbrev RegularMedialStoppingTree.StopNode (T : RegularMedialStoppingTree hp hproper lo hi α) :=
  ↥(medialAxis P \ {T.root.val})
public structure StopSideCertificate (T : RegularMedialStoppingTree hp hproper lo hi α) where
  side : T.StopNode → Set Plane
  self : ∀ x ∈ activeStopCenters P T.child T.root.val, ∀ γ ∈ T.cuts x,
    Disjoint (cutInterior γ) (side x)
  next : ∀ x ∈ activeStopCenters P T.child T.root.val,
    ∀ y ∈ activeStopCenters P T.child T.root.val, y.val ∈ T.child x.val →
    ∀ γ ∈ T.cuts y, cutInterior γ ⊆ side x
  nested : ∀ x ∈ activeStopCenters P T.child T.root.val,
    ∀ y ∈ activeStopCenters P T.child T.root.val, y.val ∈ T.child x.val →
    side y ⊆ side x
set_option maxHeartbeats 1000000 in
theorem RegularMedialStoppingTree.positive_level_mem_punctured
    (T : RegularMedialStoppingTree hp hproper lo hi α) {n : ℕ} {z : Plane}
    (hz : z ∈ medialStopLevel T.child T.root.val (n+1)) : z ∈ medialAxis P \ {T.root.val} := by
  obtain ⟨p,hp₀,hz⟩ := mem_iUnion₂.mp hz
  let x : medialAxis P := ⟨p,(T.level_spec n).2.1 hp₀⟩
  have h := ((T.child_spec x).2.1 z hz).1
  exact ⟨h.1.1,h.child_ne_root T.root.property⟩
set_option maxHeartbeats 1000000 in
theorem StopSideCertificate.later_level_cases
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T)
    {n : ℕ} {x : T.StopNode} (hx : x.val ∈ medialStopLevel T.child T.root.val (n+1)) :
    ∀ k : ℕ, ∀ y : T.StopNode,
      y.val ∈ medialStopLevel T.child T.root.val (n+k+1) →
      x = y ∨
      ((∀ γ ∈ T.cuts y, cutInterior γ ⊆ S.side x) ∧ S.side y ⊆ S.side x) ∨
      (y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val ∧
       x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val) := by
  have hxa : x ∈ activeStopCenters P T.child T.root.val := ⟨n,hx⟩
  intro k
  induction k with
  | zero =>
    intro y hy
    have hy' : y.val ∈ medialStopLevel T.child T.root.val (n+1) := by simpa using hy
    by_cases he : x = y
    · exact Or.inl he
    · have hne : x.val ≠ y.val := fun h => he (Subtype.ext h)
      have hanti := (T.level_spec (n+1)).2.2
      exact Or.inr (Or.inr ⟨hanti x.val hx y.val hy' hne,
        hanti y.val hy' x.val hx hne.symm⟩)
  | succ k ih =>
    intro y hy
    have hy' : y.val ∈ medialStopLevel T.child T.root.val ((n+k+1)+1) := by
      rw [show (n+k+1)+1 = n+(k+1)+1 by omega]
      exact hy
    obtain ⟨p,hp₀,hpy⟩ := mem_iUnion₂.mp hy'
    let v : T.StopNode := ⟨p,T.positive_level_mem_punctured hp₀⟩
    have hva : v ∈ activeStopCenters P T.child T.root.val := ⟨n+k,hp₀⟩
    have hya : y ∈ activeStopCenters P T.child T.root.val := ⟨n+k+1,hy'⟩
    have hstep := ((T.child_spec ⟨v.val,v.property.1⟩).2.1 y.val hpy).1
    rcases ih v hp₀ with he | hdesc | hinc
    · refine Or.inr (Or.inl ⟨?_,?_⟩)
      · rw [he]
        exact S.next v hva y hya hpy
      · rw [he]
        exact S.nested v hva y hya hpy
    · exact Or.inr (Or.inl ⟨fun γ hγ => (S.next v hva y hya hpy γ hγ).trans hdesc.2,
        (S.nested v hva y hya hpy).trans hdesc.2⟩)
    · exact Or.inr (Or.inr (incomparable_stays_incomparable_of_outward_step hp
        T.root.property x.property.1 v.property.1 hinc.2 hinc.1 hstep))
set_option maxHeartbeats 1000000 in
theorem StopSideCertificate.pairwise_positive
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T) :
    T.positiveCuts.Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
  have ordered (x y : T.StopNode) (n m : ℕ)
      (hx : x.val ∈ medialStopLevel T.child T.root.val (n+1))
      (hy : y.val ∈ medialStopLevel T.child T.root.val (m+1)) (hnm : n ≤ m)
      (γ η : Curve) (hγ : γ ∈ T.cuts x) (hη : η ∈ T.cuts y) (hne : γ ≠ η) :
      Disjoint (cutInterior γ) (cutInterior η) := by
    let k := m-n
    have he : n+k = m := by dsimp [k]; omega
    have hy' : y.val ∈ medialStopLevel T.child T.root.val (n+k+1) := by rwa [he]
    rcases S.later_level_cases hx k y hy' with h | h | h
    · subst y
      exact (T.cuts_spec x).1.2.2.2 hγ hη hne
    · exact (S.self x ⟨n,hx⟩ γ hγ).mono_right (h.1 η hη)
    · have hxy : x.val ≠ y.val := by
        intro hxy
        exact (connectedComponentIn_subset _ _ h.1).2 (mem_singleton_iff.mpr hxy.symm)
      exact disjoint_cuts_of_directed_medialStopFamilies hp T.root.property x.property y.property
        hproper hxy h.1 h.2 (T.cuts_spec x) (T.cuts_spec y) γ hγ η hη
  intro γ hγ η hη hne
  obtain ⟨x,hx,hγ⟩ := mem_iUnion₂.mp hγ
  obtain ⟨y,hy,hη⟩ := mem_iUnion₂.mp hη
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  rcases le_total n m with h|h
  · exact ordered x y n m hn hm h γ η hγ hη hne
  · exact (ordered y x m n hm hn h η γ hη hγ hne.symm).symm
set_option maxHeartbeats 1000000 in
theorem StopSideCertificate.avoid_all_levels
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T)
    (K : Set Plane)
    (hfirst : ∀ x : T.StopNode, x.val ∈ medialStopLevel T.child T.root.val 1 →
      Disjoint K (S.side x) ∧ ∀ γ ∈ T.cuts x, Disjoint K (cutInterior γ)) :
    ∀ n : ℕ, ∀ x : T.StopNode, x.val ∈ medialStopLevel T.child T.root.val (n+1) →
      Disjoint K (S.side x) ∧ ∀ γ ∈ T.cuts x, Disjoint K (cutInterior γ) := by
  intro n
  induction n with
  | zero => exact hfirst
  | succ n ih =>
    intro y hy
    obtain ⟨p,hp₀,hpy⟩ := mem_iUnion₂.mp hy
    let x : T.StopNode := ⟨p,T.positive_level_mem_punctured hp₀⟩
    have hx : x ∈ activeStopCenters P T.child T.root.val := ⟨n,hp₀⟩
    have hya : y ∈ activeStopCenters P T.child T.root.val := ⟨n+1,hy⟩
    have H := ih x hp₀
    exact ⟨H.1.mono_right (S.nested x hx y hya hpy),
      fun γ hγ => H.1.mono_right (S.next x hx y hya hpy γ hγ)⟩
set_option maxHeartbeats 1000000 in
theorem StopSideCertificate.avoid_positiveCuts
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T)
    (K : Set Plane)
    (hfirst : ∀ x : T.StopNode, x.val ∈ medialStopLevel T.child T.root.val 1 →
      Disjoint K (S.side x) ∧ ∀ γ ∈ T.cuts x, Disjoint K (cutInterior γ)) :
    ∀ γ ∈ T.positiveCuts, Disjoint K (cutInterior γ) := by
  intro γ hγ
  obtain ⟨x,hx,hγ⟩ := mem_iUnion₂.mp hγ
  obtain ⟨n,hn⟩ := hx
  exact (S.avoid_all_levels K hfirst n x hn).2 γ hγ
set_option maxHeartbeats 1000000 in
theorem StopSideCertificate.rootLens_after_all_stops
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T)
    {c : ℝ} {a b : Plane} {D : ℝ≥0} {M : Plane → Plane}
    (H : IsRootLensComponentFor P c T.root.val a b D M)
    (hfirst : ∀ x : T.StopNode, x.val ∈ medialStopLevel T.child T.root.val 1 →
      Disjoint (M '' rootLens c ∪ cutUnion (rootLensCuts M c)) (S.side x) ∧
      ∀ γ ∈ T.cuts x, Disjoint (M '' rootLens c ∪ cutUnion (rootLensCuts M c)) (cutInterior γ)) :
    (rootLensCuts M c ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
    ∀ z ∈ M '' rootLens c,
      connectedComponentIn (remainder P (rootLensCuts M c ∪ T.positiveCuts)) z = M '' rootLens c := by
  let K := M '' rootLens c ∪ cutUnion (rootLensCuts M c)
  have hav := S.avoid_positiveCuts K hfirst
  have hR : ∀ γ ∈ rootLensCuts M c, ∀ η ∈ T.positiveCuts,
      Disjoint (cutInterior γ) (cutInterior η) := by
    intro γ hγ η hη
    apply (hav η hη).mono_left
    intro w hw
    exact Or.inr (mem_iUnion₂.mpr ⟨γ,hγ,hw⟩)
  have hroot : (rootLensCuts M c).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
    intro γ hγ η hη hne
    obtain ⟨u,rfl⟩ := hγ
    obtain ⟨v,rfl⟩ := hη
    cases u <;> cases v
    · exact (hne rfl).elim
    · exact H.2.1.symm
    · exact H.2.1
    · exact (hne rfl).elim
  refine ⟨?_,H.component_after_addition (fun γ hγ => (hav γ hγ).mono_left (fun _ h => Or.inl h))⟩
  intro γ hγ η hη hne
  rcases hγ with hγ|hγ <;> rcases hη with hη|hη
  · exact hroot hγ hη hne
  · exact hR γ hγ η hη
  · exact (hR η hη γ hγ).symm
  · exact S.pairwise_positive hγ hη hne
end
end Mo510489
end

-- === MOD: Mo510489.BishopSideBridge ===
section
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000 in
theorem JordanPolygon.exterior_child_reaches_nearArc {P : Set Plane}
    (hp : JordanPolygon P) {x y w : Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ)
    (hw : w ∈ ball y (clearance P y) \ ball x (clearance P x))
    {K : Set Plane} (hK : K ⊆ ball x (clearance P x)) :
    ∃ v ∈ medialNearArc hp hx hy hproper,
      v ∈ connectedComponentIn (P \ K) w := by
  have hwP := ball_clearance_subset P y hw.1
  let := (simplyConnected_of_registered hp.2.2.1).simplyConnectedSpace
  let a : P := ⟨w,hwP⟩
  let b : P := ⟨x,hx.1⟩
  let γ : Path a b := PathConnectedSpace.somePath a b
  let f (t : ℝ) : Plane := (γ (projIcc 0 1 zero_le_one t)).val
  have hf : Continuous f := continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)
  have h₀ : f 0 = w := by
    dsimp only [f]
    rw [show projIcc (0:ℝ) 1 zero_le_one 0 = 0 from projIcc_left _, γ.source]
  have h₁ : f 1 = x := by
    dsimp only [f]
    rw [show projIcc (0:ℝ) 1 zero_le_one 1 = 1 from projIcc_right _, γ.target]
  have hP : MapsTo f (Icc 0 1) P := fun t _ => (γ (projIcc 0 1 zero_le_one t)).property
  obtain ⟨t,ht,htS,htC,hbefore⟩ := first_supportCircle_hit_in_spokeComponent hp.1
    (clearance_pos hp.1 hproper hx.1) hf hP (by rw [h₀]; exact le_of_not_gt hw.2) h₁
  have hwC := hp.outer_medialDisk_subset_spokeComponent hx hy hproper hw
  rw [h₀,← connectedComponentIn_eq hwC] at htC
  refine ⟨f t,(hp.mem_medialNearArc_iff_spokeComponent hx hy hproper htS).mpr htC,?_⟩
  have hseg : f '' Icc 0 t ⊆ P \ K := by
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨hP ⟨hs.1,hs.2.trans ht.2⟩,?_⟩
    intro h
    have hlt := mem_ball.mp (hK h)
    rcases lt_or_eq_of_le hs.2 with hst|hst
    · exact (hbefore s ⟨hs.1,hst⟩).not_ge hlt.le
    · rw [hst,mem_sphere.mp htS.1] at hlt
      exact (lt_irrefl _ hlt)
  have h := (isPreconnected_Icc.image f hf.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem f (left_mem_Icc.mpr ht.1)) hseg
    (mem_image_of_mem f (right_mem_Icc.mpr ht.1))
  rwa [h₀] at h
set_option maxHeartbeats 1000000 in
theorem isOpen_glued_side {X : Type*} [TopologicalSpace X]
    {P D E : Set X} (hP : IsOpen P) (hD : IsOpen D) (hE : IsOpen E)
    {F : X → ℝ} (hF : Continuous F)
    (hseam : ∀ w ∈ P ∩ frontier D, w ∈ E → 0 < F w) :
    IsOpen ((P ∩ D ∩ {w | 0 < F w}) ∪ ((P \ D) ∩ E)) := by
  let A : Set X := {w | 0 < F w}
  have hA : IsOpen A := isOpen_lt continuous_const hF
  have he : ((P ∩ D ∩ A) ∪ ((P \ D) ∩ E)) =
      ((P ∩ D ∩ A) ∪ ((P \ closure D) ∩ E)) ∪ (P ∩ E ∩ A) := by
    ext w
    constructor
    · rintro (h|h)
      · exact Or.inl (Or.inl h)
      · by_cases hc : w ∈ closure D
        · have hfront : w ∈ frontier D := by
            rw [frontier, hD.interior_eq]
            exact ⟨hc,h.1.2⟩
          exact Or.inr ⟨⟨h.1.1,h.2⟩,hseam w ⟨h.1.1,hfront⟩ h.2⟩
        · exact Or.inl (Or.inr ⟨⟨h.1.1,hc⟩,h.2⟩)
    · rintro ((h|h)|h)
      · exact Or.inl h
      · exact Or.inr ⟨⟨h.1.1,fun hd => h.1.2 (subset_closure hd)⟩,h.2⟩
      · by_cases hd : w ∈ D
        · exact Or.inl ⟨⟨h.1.1,hd⟩,h.2⟩
        · exact Or.inr ⟨⟨h.1.1,hd⟩,h.1.2⟩
  change IsOpen ((P ∩ D ∩ A) ∪ ((P \ D) ∩ E))
  rw [he]
  exact (((hP.inter hD).inter hA).union ((hP.sdiff isClosed_closure).inter hE)).union
    ((hP.inter hE).inter hA)
set_option maxHeartbeats 1000000 in
theorem disjoint_open_of_disjoint_closure_side {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hB : IsOpen B) (h : Disjoint A B) : Disjoint (closure A) B := by
  apply disjoint_left.mpr
  intro z hz hzB
  obtain ⟨w,hwB,hwA⟩ := (mem_closure_iff_nhds.mp hz) B (hB.mem_nhds hzB)
  exact disjoint_left.mp h hwA hwB
set_option maxHeartbeats 1000000 in
theorem root_lens_sector_excludes_outgoing {s c u v : ℝ}
    (hs : 0 < s) (hc : 0 < c)
    (hcap : c*v < s*u) (hlens : s*|u| ≤ c*v) : False := by
  have h := mul_le_mul_of_nonneg_left (le_abs_self u) hs.le
  linarith
set_option maxHeartbeats 1000000 in
theorem reference_lens_strict_polynomial {c : ℝ} (hc : 0 < c)
    {z : Plane} (hz : z ∈ rootLens c) :
    let w := Complex.orthonormalBasisOneI.repr.symm z
    2*c*|w.im| < w.re*(1-w.re)-w.im^2 := by
  obtain ⟨s,hs,t,ht,rfl⟩ := hz
  let H := circularCapHeight c s
  have hp : 0 < H := by
    dsimp [H,circularCapHeight]
    have hu := mul_pos hs.1 (sub_pos.mpr hs.2)
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2+s*(1-s) by positivity),
      Real.sqrt_nonneg (c^2+s*(1-s))]
  have he := circularCapHeight_circle ⟨hs.1.le,hs.2.le⟩ c
  change (s-1/2)^2+(H+c)^2=c^2+1/4 at he
  let v := -H+t*(H- -H)
  have hv : |v| < H := by
    apply abs_lt.mpr
    dsimp [v]
    constructor <;> nlinarith [mul_pos ht.1 hp,mul_pos (sub_pos.mpr ht.2) hp]
  have hsq : v^2 < H^2 := by
    simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg v) hp.le).mpr hv
  have hmul := mul_lt_mul_of_pos_left hv (show 0 < 2*c by positivity)
  simp only [graphFiber, LinearIsometryEquiv.symm_apply_apply, Pi.neg_apply, Pi.sub_apply]
  change 2*c*|v| < s*(1-s)-v^2
  nlinarith only [he,hsq,hmul]
set_option maxHeartbeats 1000000 in
theorem orientedTopBarrier_pos_ratio {a b α : ℝ} {w : ℂ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hw : w ≠ (b:ℂ))
    (h : 0 < orientedTopBarrier a b α w) :
    Real.cos α * ((w-(a:ℂ))/((b:ℂ)-w)).im <
      Real.sin α * ((w-(a:ℂ))/((b:ℂ)-w)).re := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hd : 0 < Complex.normSq ((b:ℂ)-w) := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)) 2
  have H := mul_pos hs h
  unfold orientedTopBarrier at H
  rw [Complex.div_re,Complex.div_im]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_sub]
  field_simp [hd.ne']
  field_simp [hs.ne'] at H
  nlinarith only [H]
set_option maxHeartbeats 1000000 in
theorem closure_root_facing_avoids_outward {X : Type*} [TopologicalSpace X]
    {U A W : Set X} {r : X} (hA : IsPreconnected A) (hr : r ∈ A)
    (hAU : A ⊆ U) (hW : IsOpen W)
    (hdis : Disjoint (connectedComponentIn U r) W) :
    Disjoint (closure A) W :=
  disjoint_open_of_disjoint_closure_side hW
    (hdis.mono_left (hA.subset_connectedComponentIn hr hAU))
set_option maxHeartbeats 1000000 in
theorem fractional_endpoint_ratio {A B C D a b z : ℂ}
    (h0 : B = a*D) (h1 : A+B = b*(C+D))
    (hz : C*z+D ≠ 0) (hzd : z ≠ 1) (hk : A-b*C ≠ 0) :
    (((A*z+B)/(C*z+D))-a)/(b-((A*z+B)/(C*z+D))) =
      ((A-a*C)/(A-b*C))*(z/(1-z)) := by
  have hLn : A*z+B-a*(C*z+D) = (A-a*C)*z := by
    rw [h0]
    ring
  have hRn : b*(C*z+D)-(A*z+B) = (A-b*C)*(1-z) := by
    linear_combination -h1
  have hL : (A*z+B)/(C*z+D)-a = (A-a*C)*z/(C*z+D) := by
    calc
      _ = (A*z+B-a*(C*z+D))/(C*z+D) := by
        rw [sub_div, mul_div_cancel_right₀ _ hz]
      _ = _ := by rw [hLn]
  have hR : b-(A*z+B)/(C*z+D) = (A-b*C)*(1-z)/(C*z+D) := by
    calc
      _ = (b*(C*z+D)-(A*z+B))/(C*z+D) := by
        rw [sub_div, mul_div_cancel_right₀ _ hz]
      _ = _ := by rw [hRn]
  rw [hL,hR]
  have hz' : 1-z ≠ 0 := sub_ne_zero.mpr hzd.symm
  field_simp [hz,hz',hk] <;> ring
set_option maxHeartbeats 1000000 in
theorem reference_lens_arc_polynomial {c : ℝ} (hc : 0 < c)
    (u : Bool) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let w := Complex.orthonormalBasisOneI.repr.symm (rootLensArc c u t)
    2*c*|w.im| = w.re*(1-w.re)-w.im^2 := by
  let H := circularCapHeight c t
  have hp : 0 < H := by
    dsimp [H,circularCapHeight]
    have hu := mul_pos ht.1 (sub_pos.mpr ht.2)
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2+t*(1-t) by positivity),
      Real.sqrt_nonneg (c^2+t*(1-t))]
  have he := circularCapHeight_circle ⟨ht.1.le,ht.2.le⟩ c
  change (t-1/2)^2+(H+c)^2=c^2+1/4 at he
  cases u
  · simp only [rootLensArc, LinearIsometryEquiv.symm_apply_apply]
    change 2*c*|-H| = t*(1-t)-(-H)^2
    rw [abs_neg,abs_of_pos hp]
    nlinarith only [he]
  · simp only [rootLensArc, LinearIsometryEquiv.symm_apply_apply]
    change 2*c*|H| = t*(1-t)-H^2
    rw [abs_of_pos hp]
    nlinarith only [he]
set_option maxHeartbeats 1000000 in
theorem crosscut_nested_of_common_root_witness {P : Set Plane} (ho : IsOpen P)
    {σ τ : Curve} (hσ : IsCrosscut P σ) {x y r w : Plane}
    (hnext : cutInterior τ ⊆ connectedComponentIn (P \ cutInterior σ) x)
    (hr : r ∈ connectedComponentIn (P \ cutInterior σ) r)
    (hparentSides : Disjoint (connectedComponentIn (P \ cutInterior σ) r)
      (connectedComponentIn (P \ cutInterior σ) x))
    (hchildSides : Disjoint (connectedComponentIn (P \ cutInterior τ) r)
      (connectedComponentIn (P \ cutInterior τ) y))
    (hopen : IsOpen (connectedComponentIn (P \ cutInterior τ) y))
    (hfront : cutInterior σ ⊆ closure (connectedComponentIn (P \ cutInterior σ) r))
    (hw : w ∈ cutInterior τ)
    (hacc : w ∈ closure (connectedComponentIn (P \ cutInterior τ) y)) :
    connectedComponentIn (P \ cutInterior τ) y ⊆
      connectedComponentIn (P \ cutInterior σ) x := by
  have hV : connectedComponentIn (P \ cutInterior σ) r ⊆ P \ cutInterior τ := by
    intro z hz
    exact ⟨(connectedComponentIn_subset _ _ hz).1,
      fun h => disjoint_left.mp hparentSides hz (hnext h)⟩
  have hdis := closure_root_facing_avoids_outward isPreconnected_connectedComponentIn
    hr hV hopen hchildSides
  exact crosscut_outward_component_nested ho hσ (hnext hw) hacc (hdis.mono_left hfront)
set_option maxHeartbeats 1000000 in
public def physicalTopBarrier (x s : ℂ) (a b α : ℝ) (z : ℂ) : ℝ :=
  let d := z-s
  let n := -I*((z-x)+(s-x))
  let v := n*conj d
  (-Complex.normSq n + (a+b)*v.re - a*b*Complex.normSq d -
    (b-a)*(Real.cos α/Real.sin α)*v.im)
set_option maxHeartbeats 1000000 in
theorem continuous_physicalTopBarrier (x s : ℂ) (a b α : ℝ) :
    Continuous (physicalTopBarrier x s a b α) := by
  unfold physicalTopBarrier
  dsimp only
  fun_prop
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootRatioExplicit ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
private noncomputable abbrev e₂ := Complex.orthonormalBasisOneI.repr
set_option maxHeartbeats 1000000 in
public def rootExplicitComplex (X A : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  ((A*t-2*I*(A-X))*z+A*I)/((t:ℂ)*z+I)
set_option maxHeartbeats 1000000 in
private theorem real_add_I_ne_zero₂ (t : ℝ) : (t:ℂ)+I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi
set_option maxHeartbeats 1000000 in
theorem rootExplicit_den_ne (t : ℝ) {z : ℂ} (hz : z ∈ closedBall (1/2:ℂ) (1/2)) :
    (t:ℂ)*z+I ≠ 0 := by
  have hnorm : ‖z-(1/2:ℂ)‖ ≤ 1/2 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hpower : ‖z-(1/2:ℂ)‖^2 = ‖z‖^2-z.re+1/4 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      show ((1/2:ℂ)).re = 1/2 by norm_num,show ((1/2:ℂ)).im = 0 by norm_num,sub_zero]
    ring
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hnorm
  intro he
  by_cases ht : t = 0
  · simp [ht] at he
  · have hre : t*z.re = 0 := by simpa [Complex.mul_re] using congrArg Complex.re he
    have hzre := (mul_eq_zero.mp hre).resolve_left ht
    have hz' : z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    simp [hz'] at he
set_option maxHeartbeats 1000000 in
theorem rootExplicit_eq_sub {X A : ℂ} {t : ℝ} {z : ℂ} (hd : (t:ℂ)*z+I ≠ 0) :
    rootExplicitComplex X A t z = A-2*I*(A-X)*z/((t:ℂ)*z+I) := by
  unfold rootExplicitComplex
  field_simp [hd] <;> ring
set_option maxHeartbeats 1000000 in
theorem rootExplicit_one (X A : ℂ) (t : ℝ) :
    rootExplicitComplex X A t 1 = bishopMobiusInverse X A (t:ℂ) := by
  rw [rootExplicit_eq_sub (by simpa using real_add_I_ne_zero₂ t)]
  simp [bishopMobiusInverse]
set_option maxHeartbeats 1000000 in
theorem bishopMobius_endpointRatio_public {X q A B z : ℂ} (hq : q ≠ X)
    (ha : A ≠ q) (hb : B ≠ q) (hz : z ≠ q) (hB : B ≠ z) :
    (bishopMobius X q z-bishopMobius X q A)/(bishopMobius X q B-bishopMobius X q z) =
      ((z-A)/(B-z))*((B-q)/(A-q)) := by
  have hsub {s t : ℂ} (hs : s ≠ q) (ht : t ≠ q) :
      bishopMobius X q s - bishopMobius X q t =
        (2*I*(q-X))*(s-t)/((s-q)*(t-q)) := by
    rw [bishopMobius_eq_inv hs,bishopMobius_eq_inv ht]
    field_simp [sub_ne_zero.mpr hs,sub_ne_zero.mpr ht] <;> ring
  rw [hsub hz ha,hsub hb hz]
  field_simp [I_ne_zero,sub_ne_zero.mpr hq,sub_ne_zero.mpr ha,sub_ne_zero.mpr hb,
    sub_ne_zero.mpr hz,sub_ne_zero.mpr hB] <;> ring
set_option maxHeartbeats 1000000 in
theorem rootExplicit_ratio {X A B S z : ℂ} {t r : ℝ}
    (hAX : A ≠ X) (hSX : S ≠ X) (hAS : A ≠ S) (hBS : B ≠ S)
    (hB : B = bishopMobiusInverse X A (t:ℂ))
    (hS : S = bishopMobiusInverse X A (r:ℂ))
    (hd : (t:ℂ)*z+I ≠ 0) (hz1 : z ≠ 1)
    (hzS : rootExplicitComplex X A t z ≠ S)
    (hzB : B ≠ rootExplicitComplex X A t z) :
    let w := bishopMobius X S (rootExplicitComplex X A t z)
    (w-bishopMobius X S A)/(bishopMobius X S B-w) = I*((r-t:ℝ):ℂ)*(z/(1-z)) := by
  dsimp only
  rw [bishopMobius_endpointRatio_public hSX hAS hBS hzS hzB]
  let K := 2*I*(A-X)
  let d := (t:ℂ)*z+I
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (sub_ne_zero.mpr hAX)
  have ht := real_add_I_ne_zero₂ t
  have hr := real_add_I_ne_zero₂ r
  have hz : 1-z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hM : rootExplicitComplex X A t z = A-K*z/d := rootExplicit_eq_sub hd
  have hB' : B = A-K/((t:ℂ)+I) := hB
  have hS' : S = A-K/((r:ℂ)+I) := hS
  rw [hM,hB',hS']
  have h₁ : A-K*z/d-A = -K*z/d := by
    have hd' : d ≠ 0 := hd
    field_simp [hd'] <;> ring
  have h₂ : A-K/((t:ℂ)+I)-(A-K*z/d) = -K*I*(1-z)/(((t:ℂ)+I)*d) := by
    dsimp [d]
    field_simp [hd,ht] <;> ring
  have h₃ : A-K/((t:ℂ)+I)-(A-K/((r:ℂ)+I)) =
      K*((t-r:ℝ):ℂ)/(((t:ℂ)+I)*((r:ℂ)+I)) := by
    push_cast
    field_simp [ht,hr] <;> ring
  have h₄ : A-(A-K/((r:ℂ)+I)) = K/((r:ℂ)+I) := by abel
  rw [h₁,h₂,h₃,h₄]
  have hd' : d ≠ 0 := hd
  have hleft : (-K*z/d)/(-K*I*(1-z)/(((t:ℂ)+I)*d)) =
      ((t:ℂ)+I)*z/(I*(1-z)) := by
    field_simp [hd',ht,hK,hz,I_ne_zero] <;> ring
  have hright : (K*((t-r:ℝ):ℂ)/(((t:ℂ)+I)*((r:ℂ)+I)))/(K/((r:ℂ)+I)) =
      ((t-r:ℝ):ℂ)/((t:ℂ)+I) := by
    field_simp [ht,hr,hK] <;> ring
  rw [hleft,hright]
  push_cast
  have hrot : ((t:ℂ)-(r:ℂ))/I = I*((r:ℂ)-(t:ℂ)) := by
    apply (div_eq_iff I_ne_zero).2
    calc
      _ = (-1:ℂ)*((r:ℂ)-(t:ℂ)) := by ring
      _ = _ := by rw [← Complex.I_sq]; ring
  calc
    _ = (((t:ℂ)-(r:ℂ))/I)*(z/(1-z)) := by
      field_simp [ht,hz,I_ne_zero] <;> ring
    _ = _ := by rw [hrot]
set_option maxHeartbeats 1000000 in
theorem branchRatio_re {a b : ℝ} {w : ℂ} :
    ((w-(a:ℂ))/((b:ℂ)-w)).re =
      ((w.re-a)*(b-w.re)-w.im^2)/normSq ((b:ℂ)-w) := by
  rw [Complex.div_re]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_sub]
  ring
set_option maxHeartbeats 1000000 in
theorem branchRatio_im {a b : ℝ} {w : ℂ} :
    ((w-(a:ℂ))/((b:ℂ)-w)).im = (b-a)*w.im/normSq ((b:ℂ)-w) := by
  rw [Complex.div_im]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,zero_sub]
  ring
set_option maxHeartbeats 1000000 in
theorem rootReference_ratio_sector {α : ℝ} {z : ℂ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hz : z ≠ 1)
    (h : Real.tan α*|z.im| ≤ z.re*(1-z.re)-z.im^2) :
    Real.sin α*|(z/(1-z)).im| ≤ Real.cos α*(z/(1-z)).re := by
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hd := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz.symm)
  have hr : (z/(1-z)).re = (z.re*(1-z.re)-z.im^2)/normSq (1-z) := by
    simpa using (branchRatio_re (a := 0) (b := 1) (w := z))
  have hi : (z/(1-z)).im = z.im/normSq (1-z) := by
    simpa using (branchRatio_im (a := 0) (b := 1) (w := z))
  rw [Real.tan_eq_sin_div_cos] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le
  have h'' : Real.sin α*|z.im| ≤ Real.cos α*(z.re*(1-z.re)-z.im^2) := by
    calc
      _ = Real.cos α*(Real.sin α/Real.cos α*|z.im|) := by field_simp [hc.ne']
      _ ≤ _ := h'
  rw [hr,hi,abs_div,abs_of_nonneg hd.le,← mul_div_assoc,← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right hd).mpr h''
set_option maxHeartbeats 1000000 in
theorem rootRatio_rotate_sector {s c k : ℝ} {ρ : ℂ}
    (h : s*|ρ.im| ≤ c*|ρ.re|) :
    s*|(I*(k:ℂ)*ρ).re| ≤ c*|(I*(k:ℂ)*ρ).im| := by
  have hre : (I*(k:ℂ)*ρ).re = -(k*ρ.im) := by simp [Complex.mul_re,Complex.mul_im]
  have him : (I*(k:ℂ)*ρ).im = k*ρ.re := by simp [Complex.mul_re,Complex.mul_im]
  rw [hre,him,abs_neg,abs_mul,abs_mul]
  calc
    _ = |k| * (s*|ρ.im|) := by ring
    _ ≤ |k| * (c*|ρ.re|) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring
set_option maxHeartbeats 1000000 in
theorem ratio_sector_inv {s c : ℝ} {ρ : ℂ}
    (h : s*|ρ.re| ≤ c*|ρ.im|) : s*|(ρ⁻¹).re| ≤ c*|(ρ⁻¹).im| := by
  by_cases hρ : ρ = 0
  · simp [hρ]
  have hd := Complex.normSq_pos.mpr hρ
  have hre : (ρ⁻¹).re = ρ.re/normSq ρ := by
    rw [← one_div,Complex.div_re]
    simp
  have him : (ρ⁻¹).im = -ρ.im/normSq ρ := by
    rw [← one_div,Complex.div_im]
    simp [neg_div] <;> ring
  rw [hre,him,abs_div,abs_div,abs_neg,abs_of_nonneg hd.le,← mul_div_assoc,← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right hd).mpr h
set_option maxHeartbeats 1000000 in
theorem rootExplicit_sector_of_ratio {α a b k : ℝ} {z w : ℂ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hab : a < b)
    (hz : z ≠ 1) (hw : 0 < w.im)
    (href : Real.tan α*|z.im| ≤ z.re*(1-z.re)-z.im^2)
    (hratio : ((w-(a:ℂ))/((b:ℂ)-w)) = I*(k:ℂ)*(z/(1-z)) ∨
      ((w-(a:ℂ))/((b:ℂ)-w)) = (I*(k:ℂ)*(z/(1-z)))⁻¹) :
    orientedTopBarrier a b α w ≤ 0 := by
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have href' := rootReference_ratio_sector hα hαπ hz href
  have href'' := href'.trans (mul_le_mul_of_nonneg_left (le_abs_self ((z/(1-z)).re)) hc.le)
  have hrot := rootRatio_rotate_sector (k := k) href''
  let η := (w-(a:ℂ))/((b:ℂ)-w)
  have hη : Real.sin α*|η.re| ≤ Real.cos α*|η.im| := by
    rcases hratio with h|h
    · simpa only [η,h] using hrot
    · simpa only [η,h] using ratio_sector_inv hrot
  have hwb : w ≠ (b:ℂ) := fun h => hw.ne' (by rw [h,Complex.ofReal_im])
  have him : 0 < η.im := by
    dsimp only [η]
    rw [branchRatio_im]
    exact div_pos (mul_pos (sub_pos.mpr hab) hw) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hwb.symm))
  rw [abs_of_pos him] at hη
  by_contra! hpos
  have hbad := orientedTopBarrier_pos_ratio hα hαπ hwb hpos
  exact root_lens_sector_excludes_outgoing hs hc hbad hη
set_option maxHeartbeats 1000000 in
theorem rootExplicit_mem_ball {X A : ℂ} (hAX : A ≠ X) (t : ℝ) {z : ℂ}
    (hz : z ∈ ball (1/2:ℂ) (1/2)) :
    rootExplicitComplex X A t z ∈ ball X ‖A-X‖ := by
  let d := (t:ℂ)*z+I
  have hd : d ≠ 0 := rootExplicit_den_ne t (ball_subset_closedBall hz)
  have hval : rootExplicitComplex X A t z-X = (A-X)*((d-2*I*z)/d) := by
    rw [rootExplicit_eq_sub hd]
    change A-2*I*(A-X)*z/d-X = _
    field_simp [hd] <;> ring
  have hp : ‖d‖^2-‖d-2*I*z‖^2 = 4*(z.re-‖z‖^2) := by
    dsimp [d]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num]
    ring
  have hpower : ‖z-(1/2:ℂ)‖^2 = ‖z‖^2-z.re+1/4 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      show ((1/2:ℂ)).re = 1/2 by norm_num,show ((1/2:ℂ)).im = 0 by norm_num,sub_zero]
    ring
  have hn : ‖z-(1/2:ℂ)‖ < 1/2 := by simpa only [mem_ball,dist_eq_norm] using hz
  have hsq := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hn
  have hlt : ‖d-2*I*z‖ < ‖d‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [hp,hpower,hsq]
  rw [mem_ball,dist_eq_norm,hval,norm_mul,norm_div]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr hAX))
    ((div_lt_one (norm_pos_iff.mpr hd)).mpr hlt)
set_option maxHeartbeats 1000000 in
theorem rootExplicit_actual_sector {X A B S z : ℂ} {t α a b : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hab : a < b)
    (hAX : A ≠ X) (hAS : A ≠ S) (hBS : B ≠ S)
    (hBn : ‖B-X‖ = ‖A-X‖) (hSn : ‖S-X‖ = ‖A-X‖)
    (hB : rootExplicitComplex X A t 1 = B)
    (hz : z ∈ ball (1/2:ℂ) (1/2))
    (href : Real.tan α*|z.im| ≤ z.re*(1-z.re)-z.im^2)
    (horder : (bishopMobius X S A = (a:ℂ) ∧ bishopMobius X S B = (b:ℂ)) ∨
      (bishopMobius X S A = (b:ℂ) ∧ bishopMobius X S B = (a:ℂ))) :
    orientedTopBarrier a b α (bishopMobius X S (rootExplicitComplex X A t z)) ≤ 0 := by
  let Z := rootExplicitComplex X A t z
  have hZX : ‖Z-X‖ < ‖A-X‖ := by
    simpa only [mem_ball,dist_eq_norm,Z] using rootExplicit_mem_ball hAX t hz
  have hSX : S ≠ X := by
    intro h
    rw [h,sub_self,norm_zero] at hSn
    exact hAX (sub_eq_zero.mp (norm_eq_zero.mp hSn.symm))
  have hZS : Z ≠ S := fun h => hZX.ne (h ▸ hSn)
  have hBZ : B ≠ Z := fun h => hZX.ne (h ▸ hBn)
  have him : 0 < (bishopMobius X S Z).im :=
    (bishopMobius_im_pos_iff hZS).mpr (hSn.symm ▸ hZX)
  have hz1 : z ≠ 1 := by
    intro he
    rw [he,mem_ball,dist_eq_norm,show (1:ℂ)-1/2=1/2 by ring] at hz
    norm_num at hz
  let r := (bishopMobius X A S).re
  have hr : (r:ℂ) = bishopMobius X A S := Complex.ext rfl (by
    rw [Complex.ofReal_im]
    exact ((bishopMobius_im_eq_zero_iff hAS.symm).mpr hSn).symm)
  have hS : S = bishopMobiusInverse X A (r:ℂ) := by
    rw [hr,bishopMobiusInverse_bishopMobius hAX hAS.symm]
  have hratio := rootExplicit_ratio hAX hSX hAS hBS (hB.symm.trans (rootExplicit_one X A t))
    hS (rootExplicit_den_ne t (ball_subset_closedBall hz)) hz1 hZS hBZ
  change (bishopMobius X S Z-bishopMobius X S A)/(bishopMobius X S B-bishopMobius X S Z) = _ at hratio
  apply rootExplicit_sector_of_ratio hα hαπ hab hz1 him href (k := r-t)
  rcases horder with h|h
  · exact Or.inl (by rwa [h.1,h.2] at hratio)
  · apply Or.inr
    rw [h.1,h.2] at hratio
    rw [← hratio]
    rw [inv_div]
    rw [show (bishopMobius X S Z-(a:ℂ)) = -((a:ℂ)-bishopMobius X S Z) by ring,
      show ((b:ℂ)-bishopMobius X S Z) = -(bishopMobius X S Z-(b:ℂ)) by ring,neg_div_neg_eq]
set_option maxHeartbeats 1000000 in
theorem rootLens_actual_protected_barrier {P : Set Plane} {x A B s : Plane}
    {α a b t : ℝ} {D : ℝ≥0}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hab : a < b)
    (hA : A ∈ medialContacts P x) (hB : B ∈ medialContacts P x)
    (hR : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hAS : A ≠ s) (hBS : B ≠ s)
    (horder : (bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm A) = (a:ℂ) ∧
        bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm B) = (b:ℂ)) ∨
      (bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm A) = (b:ℂ) ∧
        bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm B) = (a:ℂ))) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₂.symm A*t-2*I*(e₂.symm A-e₂.symm x)) (e₂.symm A*I) t I
    IsRootLensComponentFor P c x A B D M →
      ∀ w ∈ M '' rootLens c ∪ cutUnion (rootLensCuts M c),
        w ∈ ball x (clearance P x) ∧
          orientedTopBarrier a b α (bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm w)) ≤ 0 := by
  intro c M H w hw
  have hc : 0 < c := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num)
  have hA' : ‖e₂.symm A-e₂.symm x‖ = clearance P x := by
    rw [← dist_eq_norm,e₂.symm.isometry.dist_eq]; exact mem_sphere.mp hA.2
  have hB' : ‖e₂.symm B-e₂.symm x‖ = clearance P x := by
    rw [← dist_eq_norm,e₂.symm.isometry.dist_eq]; exact mem_sphere.mp hB.2
  have hs' : ‖e₂.symm s-e₂.symm x‖ = clearance P x := by
    rw [← dist_eq_norm,e₂.symm.isometry.dist_eq]; exact mem_sphere.mp hs
  have hAX : e₂.symm A ≠ e₂.symm x := sub_ne_zero.mp
    (norm_ne_zero_iff.mp (hA'.trans_gt hR).ne')
  have hM (u : Plane) : e₂.symm (M u) = rootExplicitComplex (e₂.symm x) (e₂.symm A) t (e₂.symm u) := by
    simp only [M,fractionalLinearPlane,e₂.symm_apply_apply,rootExplicitComplex]
  have hEnd : rootExplicitComplex (e₂.symm x) (e₂.symm A) t 1 = e₂.symm B := by
    have h := (H.1 true).2.2
    simp only [Function.comp_apply,(rootLensArc_start_end hc true).2] at h
    have he := hM (e₂ 1)
    rw [h,e₂.symm_apply_apply] at he
    exact he.symm
  have aux (u : Plane) (hu : u ∈ ball (e₂ (1/2)) (1/2))
      (hineq : Real.tan α*|(e₂.symm u).im| ≤ (e₂.symm u).re*(1-(e₂.symm u).re)-(e₂.symm u).im^2) :
      M u ∈ ball x (clearance P x) ∧
        orientedTopBarrier a b α (bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm (M u))) ≤ 0 := by
    have huz : e₂.symm u ∈ ball (1/2:ℂ) (1/2) := by
      rw [mem_ball,← e₂.isometry.dist_eq,e₂.apply_symm_apply]; exact hu
    constructor
    · rw [mem_ball,← e₂.symm.isometry.dist_eq,dist_eq_norm,hM,← hA']
      exact (by simpa only [mem_ball,dist_eq_norm] using rootExplicit_mem_ball hAX t huz)
    · rw [hM]
      exact rootExplicit_actual_sector hα hαπ hab hAX (fun h => hAS (e₂.symm.injective h))
        (fun h => hBS (e₂.symm.injective h)) (hB'.trans hA'.symm) (hs'.trans hA'.symm) hEnd huz hineq horder
  rcases hw with ⟨u,hu,rfl⟩ | hw
  · apply aux u (rootLens_subset_refDisk hc hu)
    have h := reference_lens_strict_polynomial hc hu
    dsimp only at h
    have he : 2*c = Real.tan α := by dsimp [c]; ring
    rw [he] at h
    exact h.le
  · obtain ⟨γ,hγ,hwγ⟩ := mem_iUnion₂.mp hw
    obtain ⟨v,rfl⟩ := hγ
    obtain ⟨u,hu,rfl⟩ := hwγ
    apply aux _ (rootLensArc_interior_mem hc v hu)
    have h := reference_lens_arc_polynomial hc v hu
    dsimp only at h
    have he : 2*c = Real.tan α := by dsimp [c]; ring
    rw [he] at h
    exact h.le
end
end Mo510489
end

-- === MOD: Mo510489.BishopSignedSideGlue ===
section
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000 in
theorem physicalTopBarrier_eq_mul {x s z : ℂ} (a b α : ℝ) (hz : z ≠ s) :
    physicalTopBarrier x s a b α z = normSq (z-s)*orientedTopBarrier a b α (bishopMobius x s z) := by
  let d := z-s
  let n := -I*((z-x)+(s-x))
  have hd : normSq d ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)).ne'
  have hJ : bishopMobius x s z = n/d := by
    simp only [bishopMobius,n,d,div_eq_mul_inv,mul_assoc]
  have hre : normSq d*(n/d).re = (n*conj d).re := by
    simp only [Complex.div_re,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    field_simp [hd] <;> ring
  have him : normSq d*(n/d).im = (n*conj d).im := by
    simp only [Complex.div_im,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    field_simp [hd] <;> ring
  have hn : normSq d*normSq (n/d) = normSq n := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_div]
    have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
    field_simp [hdn] <;> ring
  rw [hJ]
  unfold physicalTopBarrier orientedTopBarrier
  change -normSq n+(a+b)*(n*conj d).re-a*b*normSq d-
    (b-a)*(Real.cos α/Real.sin α)*(n*conj d).im = _
  rw [← hre,← him,← hn,Complex.normSq_apply (n/d)]
  ring
set_option maxHeartbeats 1000000 in
theorem physicalTopBarrier_pole_neg {x s : ℂ} (hs : s ≠ x) (a b α : ℝ) :
    physicalTopBarrier x s a b α s < 0 := by
  have hn : -I*((s-x)+(s-x)) ≠ 0 := by
    apply mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    rw [show (s-x)+(s-x) = 2*(s-x) by ring]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs)
  simpa [physicalTopBarrier] using neg_neg_of_pos (Complex.normSq_pos.mpr hn)
set_option maxHeartbeats 1000000 in
theorem orientedTopBarrier_zero_iff_arc {a b α : ℝ} {w : ℂ}
    (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2) (hw : 0 < w.im) :
    orientedTopBarrier a b α w = 0 ↔ w ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1 := by
  constructor
  · intro h
    apply (mem_halfPlaneBentArc_image_iff hab hα hαπ).mpr
    refine ⟨hw,?_⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
    have hwb : w ≠ (b:ℂ) := fun he => hw.ne' (by rw [he,Complex.ofReal_im])
    have hd := Complex.normSq_pos.mpr (sub_ne_zero.mpr hwb.symm)
    rw [branchRatio_im,branchRatio_re,← mul_div_assoc,← mul_div_assoc]
    apply congrArg (fun u : ℝ => u / normSq ((b:ℂ)-w))
    unfold orientedTopBarrier at h
    field_simp [hs.ne'] at h
    nlinarith only [h]
  · rintro ⟨t,ht,rfl⟩
    exact orientedTopBarrier_on_arc hab hα hαπ t
set_option maxHeartbeats 1000000 in
theorem slit_open₂ {P : Set Plane} (hp : JordanPolygon P) (x : Plane) :
    IsOpen (P \ medialSpokes P x) := by
  obtain ⟨k,v,_,_,hF,_,_⟩ := hp.exists_indexed_frontier
  have hfin := (medialContacts_finite_of_indexed_frontier hp.1 hF x).1
  have hc : IsClosed (medialSpokes P x) := by
    apply (hfin.isCompact_biUnion fun b _ => ?_).isClosed
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (lipschitzWith_lineMap (𝕜 := ℝ) x b).continuous
  exact hp.1.sdiff hc
set_option maxHeartbeats 1000000 in
theorem outside_disk_mem_slit₂ {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    {x w : Plane} (hw : w ∈ P \ ball x (clearance P x)) : w ∈ P \ medialSpokes P x := by
  refine ⟨hw.1,fun h => hw.2 ?_⟩
  exact ball_clearance_subset_of_mem_medialSpokes hp.1 h
    (mem_ball_self (clearance_pos hp.1 hproper hw.1))
set_option maxHeartbeats 1000000 in
theorem isOpen_sdiff_component₂ {U : Set Plane} (hU : IsOpen U) (y : Plane) :
    IsOpen (U \ connectedComponentIn U y) := by
  have he : U \ connectedComponentIn U y =
      ⋃ z ∈ U \ connectedComponentIn U y, connectedComponentIn U z := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion₂.mpr ⟨z,hz,mem_connectedComponentIn hz.1⟩
    · intro hz
      obtain ⟨v,hv,hvz⟩ := mem_iUnion₂.mp hz
      refine ⟨connectedComponentIn_subset _ _ hvz,fun hz' => hv.2 ?_⟩
      rw [connectedComponentIn_eq hz',← connectedComponentIn_eq hvz]
      exact mem_connectedComponentIn hv.1
  rw [he]
  exact isOpen_biUnion fun _ _ => hU.connectedComponentIn
set_option maxHeartbeats 1000000 in
public def signedOutwardGlue (P D E : Set Plane) (G : Plane → ℝ) : Set Plane :=
    (P ∩ D ∩ {w | 0 < G w}) ∪ ((P \ D) ∩ E)
set_option maxHeartbeats 1000000 in
public def signedOtherGlue (P D U E : Set Plane) (G : Plane → ℝ) : Set Plane :=
    (P ∩ D ∩ {w | G w < 0}) ∪ ((P \ D) ∩ (U \ E))
set_option maxHeartbeats 1000000 in
theorem signedGlue_open_partition {P D U K : Set Plane} (hP : IsOpen P) (hD : IsOpen D)
    (hU : IsOpen U) (hDU : P \ D ⊆ U) (y : Plane) {G : Plane → ℝ} (hG : Continuous G)
    (hzero : ∀ w ∈ P ∩ D, G w = 0 ↔ w ∈ K) (hK : K ⊆ D)
    (hseam : ∀ w ∈ P ∩ frontier D,
      (w ∈ connectedComponentIn U y → 0 < G w) ∧
      (w ∉ connectedComponentIn U y → G w < 0)) :
    let E := connectedComponentIn U y
    let W := signedOutwardGlue P D E G
    let V := signedOtherGlue P D U E G
    IsOpen W ∧ IsOpen V ∧ Disjoint W V ∧ W ∪ V = P \ K := by
  intro E W V
  have hE : IsOpen E := hU.connectedComponentIn
  have hE' : IsOpen (U \ E) := isOpen_sdiff_component₂ hU y
  have hW : IsOpen W := isOpen_glued_side hP hD hE hG (fun w hw he => (hseam w hw).1 he)
  have hV : IsOpen V := by
    change IsOpen ((P ∩ D ∩ {w | G w < 0}) ∪ ((P \ D) ∩ (U \ E)))
    have h := isOpen_glued_side hP hD hE' hG.neg (fun w hw he => neg_pos.mpr ((hseam w hw).2 he.2))
    simpa only [Pi.neg_apply,neg_pos] using h
  refine ⟨hW,hV,?_,?_⟩
  · apply disjoint_left.mpr
    intro w hw hv
    rcases hw with hw|hw <;> rcases hv with hv|hv
    · have hpos : 0 < G w := hw.2
      have hneg : G w < 0 := hv.2
      exact (not_lt_of_ge hpos.le) hneg
    · exact hv.1.2 hw.1.2
    · exact hw.1.2 hv.1.2
    · exact hv.2.2 hw.2
  · ext w
    constructor
    · rintro (hw|hw)
      · rcases hw with hw|hw
        · exact ⟨hw.1.1,fun h => hw.2.ne' ((hzero w hw.1).mpr h)⟩
        · exact ⟨hw.1.1,fun h => hw.1.2 (hK h)⟩
      · rcases hw with hw|hw
        · exact ⟨hw.1.1,fun h => hw.2.ne ((hzero w hw.1).mpr h)⟩
        · exact ⟨hw.1.1,fun h => hw.1.2 (hK h)⟩
    · intro hw
      by_cases hd : w ∈ D
      · have hn : G w ≠ 0 := fun h => hw.2 ((hzero w ⟨hw.1,hd⟩).mp h)
        rcases lt_or_gt_of_ne hn with h|h
        · exact Or.inr (Or.inl ⟨⟨hw.1,hd⟩,h⟩)
        · exact Or.inl (Or.inl ⟨⟨hw.1,hd⟩,h⟩)
      · by_cases he : w ∈ E
        · exact Or.inl (Or.inr ⟨⟨hw.1,hd⟩,he⟩)
        · exact Or.inr (Or.inr ⟨⟨hw.1,hd⟩,hDU ⟨hw.1,hd⟩,he⟩)
set_option maxHeartbeats 1000000 in
theorem preconnected_subset_of_open_partition₂ {A W V R : Set Plane}
    (hA : IsPreconnected A) (hW : IsOpen W) (hV : IsOpen V) (hdis : Disjoint W V)
    (hpart : W ∪ V = R) (hAR : A ⊆ R) (hmeet : (A ∩ W).Nonempty) : A ⊆ W := by
  have hcl := disjoint_open_of_disjoint_closure_side hV hdis
  apply hA.subset_of_closure_inter_subset hW hmeet
  intro z hz
  have hzR := hAR hz.2
  rw [← hpart] at hzR
  exact hzR.elim id (fun h => (disjoint_left.mp hcl hz.1 h).elim)
set_option maxHeartbeats 1000000 in
theorem preconnected_of_accessible_anchor₂ {W N : Set Plane} (hN : IsPreconnected N)
    (hne : N.Nonempty) (hNW : N ⊆ W)
    (hacc : ∀ w ∈ W, ∃ C : Set Plane, IsPreconnected C ∧ C ⊆ W ∧ w ∈ C ∧ (C ∩ N).Nonempty) :
    IsPreconnected W := by
  obtain ⟨p,hp⟩ := hne
  have he : W = connectedComponentIn W p := by
    apply subset_antisymm _ (connectedComponentIn_subset _ _)
    intro w hw
    obtain ⟨C,hC,hCW,hwC,v,hvC,hvN⟩ := hacc w hw
    have hv := hN.subset_connectedComponentIn hp hNW hvN
    have hw' := hC.subset_connectedComponentIn hvC hCW hwC
    rwa [← connectedComponentIn_eq hv] at hw'
  rw [he]
  exact isPreconnected_connectedComponentIn
set_option maxHeartbeats 1000000 in
theorem component_eq_of_open_partition₂ {W V R : Set Plane} (hW : IsOpen W) (hV : IsOpen V)
    (hdis : Disjoint W V) (hpart : W ∪ V = R) (hconn : IsPreconnected W) {p : Plane} (hp : p ∈ W) :
    connectedComponentIn R p = W := by
  have hWR : W ⊆ R := fun _ hw => hpart ▸ Or.inl hw
  have hpR := hWR hp
  apply subset_antisymm _ (hconn.subset_connectedComponentIn hp hWR)
  exact preconnected_subset_of_open_partition₂ isPreconnected_connectedComponentIn hW hV hdis hpart
    (connectedComponentIn_subset _ _) ⟨p,mem_connectedComponentIn hpR,hp⟩
public structure OpenCutSide₂ (P : Set Plane) (σ : Curve) where
  outward : Set Plane
  other : Set Plane
  outward_open : IsOpen outward
  other_open : IsOpen other
  separated : Disjoint outward other
  partition : outward ∪ other = P \ cutInterior σ
  outward_connected : IsPreconnected outward
  accumulates : cutInterior σ ⊆ closure outward
set_option maxHeartbeats 1000000 in
theorem OpenCutSide₂.self_disjoint {P : Set Plane} {σ : Curve} (S : OpenCutSide₂ P σ) :
    Disjoint (cutInterior σ) S.outward := by
  apply disjoint_left.mpr
  intro w hw hW
  have h : w ∈ P \ cutInterior σ := S.partition ▸ Or.inl hW
  exact h.2 hw
set_option maxHeartbeats 1000000 in
theorem OpenCutSide₂.nested_of_bridge {P : Set Plane} {σ τ : Curve}
    (A : OpenCutSide₂ P σ) (B : OpenCutSide₂ P τ) (hσ : IsCrosscut P σ)
    (hnext : cutInterior τ ⊆ A.outward) {C : Set Plane}
    (hC : IsPreconnected C) (hCR : C ⊆ P \ cutInterior τ)
    (hp : (C ∩ cutInterior σ).Nonempty) (hq : (C ∩ B.other).Nonempty)
    (hτne : (cutInterior τ).Nonempty) : B.outward ⊆ A.outward := by
  have hCother := preconnected_subset_of_open_partition₂ hC B.other_open B.outward_open B.separated.symm
    (union_comm _ _ |>.trans B.partition) hCR hq
  obtain ⟨p,hpC,hpσ⟩ := hp
  have hσR : cutInterior σ ⊆ P \ cutInterior τ := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := hz
    exact ⟨hσ.2.2.2.2 ht,fun hh => disjoint_left.mp A.self_disjoint (mem_image_of_mem _ ht) (hnext hh)⟩
  have hσconn : IsPreconnected (cutInterior σ) :=
    isPreconnected_Ioo.image _ (hσ.1.mono Ioo_subset_Icc_self)
  have hσother := preconnected_subset_of_open_partition₂ hσconn B.other_open B.outward_open B.separated.symm
    (union_comm _ _ |>.trans B.partition) hσR ⟨p,hpσ,hCother hpC⟩
  have hBR : B.outward ⊆ P \ cutInterior σ := by
    intro z hz
    have h : z ∈ P \ cutInterior τ := B.partition ▸ Or.inl hz
    exact ⟨h.1,fun hh => disjoint_left.mp B.separated hz (hσother hh)⟩
  obtain ⟨w,hw⟩ := hτne
  obtain ⟨v,hvA,hvB⟩ := (mem_closure_iff_nhds.mp (B.accumulates hw)) _
    (A.outward_open.mem_nhds (hnext hw))
  exact preconnected_subset_of_open_partition₂ B.outward_connected A.outward_open A.other_open A.separated
    A.partition hBR ⟨v,hvB,hvA⟩
set_option maxHeartbeats 1000000 in
theorem JordanPolygon.exterior_spoke_access₂ {P : Set Plane} (hp : JordanPolygon P)
    {x y w : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hproper : P ≠ univ) (hw : w ∈ P \ ball x (clearance P x))
    (hE : w ∈ connectedComponentIn (P \ medialSpokes P x) y) :
    ∃ C : Set Plane, IsPreconnected C ∧
      C ⊆ (P \ ball x (clearance P x)) ∩ connectedComponentIn (P \ medialSpokes P x) y ∧
      w ∈ C ∧ (C ∩ medialNearArc hp hx hy hproper).Nonempty := by
  let := (simplyConnected_of_registered hp.2.2.1).simplyConnectedSpace
  let p : P := ⟨w,hw.1⟩
  let q : P := ⟨x,hx.1⟩
  let γ : Path p q := PathConnectedSpace.somePath p q
  let f (t : ℝ) : Plane := (γ (projIcc 0 1 zero_le_one t)).val
  have hf : Continuous f := continuous_subtype_val.comp (γ.continuous.comp continuous_projIcc)
  have h₀ : f 0 = w := by
    dsimp only [f]
    rw [show projIcc (0:ℝ) 1 zero_le_one 0 = 0 from projIcc_left _,γ.source]
  have h₁ : f 1 = x := by
    dsimp only [f]
    rw [show projIcc (0:ℝ) 1 zero_le_one 1 = 1 from projIcc_right _,γ.target]
  have hP : MapsTo f (Icc 0 1) P := fun t _ => (γ (projIcc 0 1 zero_le_one t)).property
  obtain ⟨t,ht,htS,htE,hbefore⟩ := first_supportCircle_hit_in_spokeComponent hp.1
    (clearance_pos hp.1 hproper hx.1) hf hP (by rw [h₀]; exact le_of_not_gt hw.2) h₁
  let C := f '' Icc 0 t
  have hconn : IsPreconnected C := isPreconnected_Icc.image _ hf.continuousOn
  have hwC : w ∈ C := ⟨0,left_mem_Icc.mpr ht.1,h₀⟩
  have htC : f t ∈ C := mem_image_of_mem _ (right_mem_Icc.mpr ht.1)
  have hCD : C ⊆ P \ ball x (clearance P x) := by
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨hP ⟨hs.1,hs.2.trans ht.2⟩,?_⟩
    rcases lt_or_eq_of_le hs.2 with h|rfl
    · exact fun hb => (hbefore s ⟨hs.1,h⟩).not_ge (mem_ball.mp hb).le
    · exact fun hb => (mem_ball.mp hb).ne (mem_sphere.mp htS.1)
  have hCU : C ⊆ P \ medialSpokes P x := fun _ hz => outside_disk_mem_slit₂ hp hproper (hCD hz)
  have hCE : C ⊆ connectedComponentIn (P \ medialSpokes P x) y := by
    rw [connectedComponentIn_eq hE]
    exact hconn.subset_connectedComponentIn hwC hCU
  exact ⟨C,hconn,(fun _ hz => ⟨hCD hz,hCE hz⟩),hwC,
    ⟨f t,htC,(hp.mem_medialNearArc_iff_spokeComponent hx hy hproper htS).mpr (hCE htC)⟩⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopActualSignedSide ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1500000 in
public def signedSupportChart (x s : Plane) (w : Plane) : ℂ :=
  bishopMobius (e₂.symm x) (e₂.symm s) (e₂.symm w)
set_option maxHeartbeats 1500000 in
public def signedSupportPolynomial (x s : Plane) (a b α : ℝ) (w : Plane) : ℝ :=
  physicalTopBarrier (e₂.symm x) (e₂.symm s) a b α (e₂.symm w)
set_option maxHeartbeats 1500000 in
public def actualSignedOutward (P : Set Plane) (x y s : Plane) (a b α : ℝ) : Set Plane :=
  signedOutwardGlue P (ball x (clearance P x))
    (connectedComponentIn (P \ medialSpokes P x) y) (signedSupportPolynomial x s a b α)
set_option maxHeartbeats 1500000 in
public def actualSignedOther (P : Set Plane) (x y s : Plane) (a b α : ℝ) : Set Plane :=
  signedOtherGlue P (ball x (clearance P x)) (P \ medialSpokes P x)
    (connectedComponentIn (P \ medialSpokes P x) y) (signedSupportPolynomial x s a b α)
public structure SignedGapChart₂ {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (α : ℝ) (σ : Curve) where
  pole : Plane
  pole_mem : pole ∈ sphere x (clearance P x) ∩ P
  pole_off : pole ∉ medialNearArc hp hx hy hproper
  a : ℝ
  b : ℝ
  ab : a < b
  gap_image : signedSupportChart x pole '' medialNearArc hp hx hy hproper = Complex.ofReal '' Ioo a b
  contact_image : signedSupportChart x pole '' medialContacts P x = {(a:ℂ),(b:ℂ)}
  cut_eq : cutInterior σ = cutInterior (planeBentCrosscut (e₂.symm x) (e₂.symm pole) a b α)
set_option maxHeartbeats 1500000 in
theorem nearArc_component_data₂ {P : Set Plane} (hp : JordanPolygon P)
    {x y : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) :
    let N := medialNearArc hp hx hy hproper
    N.Nonempty ∧ IsPreconnected N ∧ N ⊆ sphere x (clearance P x) \ medialContacts P x := by
  obtain ⟨z,_,he⟩ := medialNearArc_spec hp hx hy hproper
  obtain ⟨⟨v,hv,hN⟩,_⟩ := overlapNearArc_spec hp.1 hproper hx z
  dsimp only
  rw [← he,hN]
  exact ⟨⟨v,mem_connectedComponentIn hv⟩,isPreconnected_connectedComponentIn,connectedComponentIn_subset _ _⟩
set_option maxHeartbeats 1500000 in
theorem chart_norm_radius₂ {P : Set Plane} {x s : Plane} (hs : s ∈ sphere x (clearance P x)) :
    ‖e₂.symm s-e₂.symm x‖ = clearance P x := by
  rw [← dist_eq_norm,e₂.symm.isometry.dist_eq]
  exact mem_sphere.mp hs
set_option maxHeartbeats 1500000 in
theorem chart_pole_ne_center₂ {P : Set Plane} {x s : Plane}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x)) : e₂.symm s ≠ e₂.symm x := by
  exact sub_ne_zero.mp (norm_ne_zero_iff.mp ((chart_norm_radius₂ hs).trans_gt hr).ne')
set_option maxHeartbeats 1500000 in
theorem chart_ball_im₂ {P : Set Plane} {x s w : Plane} (hs : s ∈ sphere x (clearance P x))
    (hw : w ∈ ball x (clearance P x)) : 0 < (signedSupportChart x s w).im := by
  have hn : e₂.symm w ≠ e₂.symm s := fun he => (mem_ball.mp hw).ne
    ((e₂.symm.injective he).symm ▸ mem_sphere.mp hs)
  apply (bishopMobius_im_pos_iff hn).mpr
  rw [chart_norm_radius₂ hs,← dist_eq_norm,e₂.symm.isometry.dist_eq]
  exact mem_ball.mp hw
set_option maxHeartbeats 1500000 in
theorem chart_inverse₂ {P : Set Plane} {x s : Plane} (hr : 0 < clearance P x)
    (hs : s ∈ sphere x (clearance P x)) {w : Plane} (hw : w ≠ s) :
    e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) (signedSupportChart x s w)) = w := by
  rw [signedSupportChart,bishopMobiusInverse_bishopMobius (chart_pole_ne_center₂ hr hs)
    (fun h => hw (e₂.symm.injective h)),e₂.apply_symm_apply]
set_option maxHeartbeats 1500000 in
theorem chart_inj_off₂ {P : Set Plane} {x s u v : Plane} (hr : 0 < clearance P x)
    (hs : s ∈ sphere x (clearance P x)) (hu : u ≠ s) (hv : v ≠ s)
    (he : signedSupportChart x s u = signedSupportChart x s v) : u = v := by
  have h := congrArg (fun w => e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) w)) he
  rwa [chart_inverse₂ hr hs hu,chart_inverse₂ hr hs hv] at h
set_option maxHeartbeats 1500000 in
theorem chart_ball_polynomial₂ {P : Set Plane} {x s w : Plane} {a b α : ℝ}
    (hs : s ∈ sphere x (clearance P x)) (hw : w ∈ ball x (clearance P x)) :
    signedSupportPolynomial x s a b α w = normSq (e₂.symm w-e₂.symm s)*
      orientedTopBarrier a b α (signedSupportChart x s w) := by
  apply physicalTopBarrier_eq_mul
  intro he
  exact (mem_ball.mp hw).ne ((e₂.symm.injective he).symm ▸ mem_sphere.mp hs)
set_option maxHeartbeats 1500000 in
theorem SignedGapChart₂.seam {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ}
    {x y : Plane} {hx : x ∈ medialAxis P} {hy : y ∈ medialAxis P \ {x}}
    {α : ℝ} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ)
    {w : Plane} (hw : w ∈ sphere x (clearance P x) ∩ P) :
    (w ∈ connectedComponentIn (P \ medialSpokes P x) y → 0 < signedSupportPolynomial x L.pole L.a L.b α w) ∧
    (w ∉ connectedComponentIn (P \ medialSpokes P x) y → signedSupportPolynomial x L.pole L.a L.b α w < 0) := by
  let s := L.pole
  let J := signedSupportChart x s
  let G := signedSupportPolynomial x s L.a L.b α
  let N := medialNearArc hp hx hy hproper
  have hr := clearance_pos hp.1 hproper hx.1
  have hwfree : w ∈ sphere x (clearance P x) \ medialContacts P x :=
    (sphere_inter_eq_sdiff_medialContacts hp.1 hr) ▸ hw
  have hN := hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hwfree
  have hsfree : s ∉ medialContacts P x := fun h =>
    disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) h.1 L.pole_mem.2
  by_cases he : w = s
  · subst w
    have hneg := physicalTopBarrier_pole_neg (chart_pole_ne_center₂ hr L.pole_mem.1) L.a L.b α
    exact ⟨fun h => (L.pole_off (hN.mpr h)).elim,fun _ => hneg⟩
  have hJzero : (J w).im = 0 := by
    apply (bishopMobius_im_eq_zero_iff (fun h => he (e₂.symm.injective h))).mpr
    rw [chart_norm_radius₂ L.pole_mem.1,← dist_eq_norm,e₂.symm.isometry.dist_eq]
    exact mem_sphere.mp hw.1
  have hreal : J w = ((J w).re:ℂ) := Complex.ext rfl (by rw [hJzero,Complex.ofReal_im])
  have hNiff : w ∈ N ↔ (J w).re ∈ Ioo L.a L.b := by
    constructor
    · intro h
      have hm : J w ∈ Complex.ofReal '' Ioo L.a L.b := L.gap_image ▸ mem_image_of_mem J h
      obtain ⟨v,hv,hvw⟩ := hm
      have he : v = (J w).re := by simpa only [Complex.ofReal_re] using congrArg Complex.re hvw
      exact he ▸ hv
    · intro h
      have hm : J w ∈ J '' N := L.gap_image.symm ▸ ⟨(J w).re,h,hreal.symm⟩
      obtain ⟨v,hv,hvw⟩ := hm
      have hvne : v ≠ s := fun h => L.pole_off (by simpa only [h] using hv)
      have hvw' := chart_inj_off₂ hr L.pole_mem.1 hvne he hvw
      exact (show w ∈ N by simpa only [hvw'] using hv)
  have hneA : (J w).re ≠ L.a := by
    intro h
    have hm : J w ∈ J '' medialContacts P x := L.contact_image.symm ▸
      (show J w ∈ ({(L.a:ℂ),(L.b:ℂ)} : Set ℂ) from Or.inl (hreal.trans (congrArg Complex.ofReal h)))
    obtain ⟨v,hv,hvw⟩ := hm
    exact hwfree.2 ((chart_inj_off₂ hr L.pole_mem.1 (fun h => hsfree (by simpa only [h] using hv)) he hvw) ▸ hv)
  have hneB : (J w).re ≠ L.b := by
    intro h
    have hm : J w ∈ J '' medialContacts P x := L.contact_image.symm ▸
      (show J w ∈ ({(L.a:ℂ),(L.b:ℂ)} : Set ℂ) from Or.inr (hreal.trans (congrArg Complex.ofReal h)))
    obtain ⟨v,hv,hvw⟩ := hm
    exact hwfree.2 ((chart_inj_off₂ hr L.pole_mem.1 (fun h => hsfree (by simpa only [h] using hv)) he hvw) ▸ hv)
  have hden := Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun h => he (e₂.symm.injective h)))
  have hG : G w = normSq (e₂.symm w-e₂.symm s)*(((J w).re-L.a)*(L.b-(J w).re)) := by
    have hmul : G w = normSq (e₂.symm w-e₂.symm s) * orientedTopBarrier L.a L.b α (J w) :=
      physicalTopBarrier_eq_mul L.a L.b α (fun h => he (e₂.symm.injective h))
    rw [hmul]
    simp [orientedTopBarrier, hJzero]
  constructor
  · intro h
    have hi := hNiff.mp (hN.mpr h)
    rw [show signedSupportPolynomial x L.pole L.a L.b α w = G w from rfl,hG]
    exact mul_pos hden (mul_pos (sub_pos.mpr hi.1) (sub_pos.mpr hi.2))
  · intro h
    have hnot : (J w).re ∉ Ioo L.a L.b := fun hi => h (hN.mp (hNiff.mpr hi))
    have hmul : ((J w).re-L.a)*(L.b-(J w).re) < 0 := by
      by_cases hl : (J w).re < L.a
      · exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sub_pos.mpr (hl.trans L.ab))
      · have hr' : L.b < (J w).re := by
          by_contra! hu
          exact hnot ⟨lt_of_le_of_ne (le_of_not_gt hl) hneA.symm,lt_of_le_of_ne hu hneB⟩
        exact mul_neg_of_pos_of_neg (sub_pos.mpr (L.ab.trans hr')) (sub_neg.mpr hr')
    rw [show signedSupportPolynomial x L.pole L.a L.b α w = G w from rfl,hG]
    exact mul_neg_of_pos_of_neg hden hmul
set_option maxHeartbeats 1500000 in
theorem SignedGapChart₂.cut_zero {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ}
    {x y : Plane} {hx : x ∈ medialAxis P} {hy : y ∈ medialAxis P \ {x}}
    {α : ℝ} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ)
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    cutInterior σ ⊆ ball x (clearance P x) ∧
    ∀ w ∈ ball x (clearance P x), signedSupportPolynomial x L.pole L.a L.b α w = 0 ↔ w ∈ cutInterior σ := by
  let s := L.pole
  let J := signedSupportChart x s
  have hr := clearance_pos hp.1 hproper hx.1
  have hSX := chart_pole_ne_center₂ hr L.pole_mem.1
  have hnon {u : ℂ} (hu : 0 < u.im) : u ≠ -I := by
    intro h
    rw [h,Complex.neg_im,Complex.I_im] at hu
    linarith
  have hinv {u : ℂ} (hu : 0 < u.im) :
      e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) u) ∈ ball x (clearance P x) := by
    let z := bishopMobiusInverse (e₂.symm x) (e₂.symm s) u
    have hi : 0 < (bishopMobius (e₂.symm x) (e₂.symm s) z).im := by
      change 0 < (bishopMobius (e₂.symm x) (e₂.symm s)
        (bishopMobiusInverse (e₂.symm x) (e₂.symm s) u)).im
      rw [bishopMobius_bishopMobiusInverse hSX (hnon hu)]
      exact hu
    have hnorm := (bishopMobius_im_pos_iff (bishopMobiusInverse_ne_pole hSX (hnon hu))).mp hi
    rw [chart_norm_radius₂ L.pole_mem.1,← dist_eq_norm] at hnorm
    apply mem_ball.mpr
    change dist (e₂ z) x < clearance P x
    rw [← e₂.symm.isometry.dist_eq (e₂ z) x,e₂.symm_apply_apply]
    exact hnorm
  constructor
  · rw [L.cut_eq]
    rintro _ ⟨t,ht,rfl⟩
    exact hinv (halfPlaneBentArc_im_pos L.ab hα hαπ ht)
  · intro w hw
    have him := chart_ball_im₂ L.pole_mem.1 hw
    have hwne : w ≠ s := fun h => (mem_ball.mp hw).ne (h.symm ▸ mem_sphere.mp L.pole_mem.1)
    have hd := (Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun h => hwne (e₂.symm.injective h)))).ne'
    rw [chart_ball_polynomial₂ L.pole_mem.1 hw]
    rw [mul_eq_zero, or_iff_right hd]
    rw [orientedTopBarrier_zero_iff_arc L.ab hα hαπ him,L.cut_eq]
    constructor
    · rintro ⟨t,ht,he⟩
      refine ⟨t,ht,?_⟩
      change e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) (halfPlaneBentArc L.a L.b α t)) = w
      rw [he]
      exact chart_inverse₂ hr L.pole_mem.1 hwne
    · rintro ⟨t,ht,he⟩
      refine ⟨t,ht,?_⟩
      rw [← he]
      change _ = bishopMobius (e₂.symm x) (e₂.symm s)
        (e₂.symm (e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) (halfPlaneBentArc L.a L.b α t))))
      rw [e₂.symm_apply_apply,bishopMobius_bishopMobiusInverse hSX (hnon (halfPlaneBentArc_im_pos L.ab hα hαπ ht))]
set_option maxHeartbeats 1500000 in
theorem vertical_barrier_decreases₂ {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {u v v' : ℝ} (hv' : 0 ≤ v') (hvv : v' < v) :
    orientedTopBarrier a b α ⟨u,v⟩ < orientedTopBarrier a b α ⟨u,v'⟩ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hsq := (sq_lt_sq₀ hv' (hv'.trans hvv.le)).mpr hvv
  have hmul := mul_pos (mul_pos (sub_pos.mpr hab) (div_pos hc hs)) (sub_pos.mpr hvv)
  unfold orientedTopBarrier
  change (u-a)*(b-u)-v^2-(b-a)*(Real.cos α/Real.sin α)*v <
    (u-a)*(b-u)-v'^2-(b-a)*(Real.cos α/Real.sin α)*v'
  nlinarith only [hsq,hmul]
set_option maxHeartbeats 1500000 in
theorem cap_real_between₂ {a b α : ℝ} {w : ℂ} (hab : a < b) (hα : 0 < α)
    (hαπ : α < Real.pi/2) (hw : 0 < w.im) (h : 0 ≤ orientedTopBarrier a b α w) :
    w.re ∈ Ioo a b := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (show α ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [Real.pi_pos],hαπ⟩)
  have hp := mul_pos (mul_pos (sub_pos.mpr hab) (div_pos hc hs)) hw
  unfold orientedTopBarrier at h
  have hprod : 0 < (w.re-a)*(b-w.re) := by nlinarith only [h,hp,sq_nonneg w.im]
  rcases mul_pos_iff.mp hprod with h|h
  · exact ⟨sub_pos.mp h.1,sub_pos.mp h.2⟩
  · linarith [h.1,h.2]
set_option maxHeartbeats 1500000 in
theorem SignedGapChart₂.nearArc_subset_outward {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) :
    medialNearArc hp hx hy hproper ⊆ actualSignedOutward P x y L.pole L.a L.b α := by
  intro w hw
  have hf := (nearArc_component_data₂ hp hx hy hproper).2.2 hw
  have hSP : w ∈ sphere x (clearance P x) ∩ P :=
    (sphere_inter_eq_sdiff_medialContacts hp.1 (clearance_pos hp.1 hproper hx.1)).symm ▸ hf
  exact Or.inr ⟨⟨hSP.2,fun hb => (mem_ball.mp hb).ne (mem_sphere.mp hSP.1)⟩,
    (hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hf).mp hw⟩
set_option maxHeartbeats 1500000 in
theorem SignedGapChart₂.vertical_access {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {w : Plane} (hw : w ∈ ball x (clearance P x))
    (hF : 0 ≤ orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w)) :
    ∃ f : ℝ → Plane, ContinuousOn f (Icc 0 1) ∧ f 1 = w ∧
      f 0 ∈ medialNearArc hp hx hy hproper ∧
      MapsTo f (Ico 0 1) (actualSignedOutward P x y L.pole L.a L.b α) := by
  let s := L.pole
  let u := signedSupportChart x s w
  let q (t : ℝ) : ℂ := (u.re:ℂ) + ((t*u.im:ℝ):ℂ)*I
  let f (t : ℝ) := e₂ (bishopMobiusInverse (e₂.symm x) (e₂.symm s) (q t))
  have hr := clearance_pos hp.1 hproper hx.1
  have hsx := chart_pole_ne_center₂ hr L.pole_mem.1
  have hui : 0 < u.im := chart_ball_im₂ L.pole_mem.1 hw
  have huab := cap_real_between₂ L.ab hα hαπ hui hF
  have hqr (t : ℝ) : (q t).re = u.re := by
    simp only [q,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring
  have hqi (t : ℝ) : (q t).im = t*u.im := by
    simp only [q,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring
  have hq1 : q 1 = u := Complex.ext (hqr 1) (by rw [hqi,one_mul])
  have hq0 : q 0 = (u.re:ℂ) := Complex.ext (by rw [hqr,Complex.ofReal_re]) (by rw [hqi,zero_mul,Complex.ofReal_im])
  have hqn {t : ℝ} (ht : 0 ≤ t) : q t ≠ -I := by
    intro he
    have h := mul_nonneg ht hui.le
    rw [← hqi,he,Complex.neg_im,Complex.I_im] at h
    norm_num at h
  have hqc : Continuous q := by dsimp only [q]; fun_prop
  have hfc : ContinuousOn f (Icc 0 1) := by
    apply e₂.continuous.comp_continuousOn
    unfold bishopMobiusInverse
    apply continuousOn_const.sub
    apply continuousOn_const.div ((hqc.add continuous_const).continuousOn)
    intro t ht he
    exact hqn ht.1 (eq_neg_of_add_eq_zero_left he)
  have hJ {t : ℝ} (ht : 0 ≤ t) : signedSupportChart x s (f t) = q t := by
    unfold signedSupportChart f
    rw [e₂.symm_apply_apply,bishopMobius_bishopMobiusInverse hsx (hqn ht)]
  have hfs {t : ℝ} (ht : 0 ≤ t) : f t ≠ s := by
    intro he
    apply bishopMobiusInverse_ne_pole hsx (hqn ht)
    exact e₂.injective (he.trans (e₂.apply_symm_apply s).symm)
  have hfw : f 1 = w := by
    have hws : w ≠ s := by
      intro he
      exact (mem_ball.mp hw).ne (by rw [he]; exact mem_sphere.mp L.pole_mem.1)
    dsimp only [f]
    rw [hq1]
    exact chart_inverse₂ hr L.pole_mem.1 hws
  have h0N : f 0 ∈ medialNearArc hp hx hy hproper := by
    have hmem : q 0 ∈ signedSupportChart x s '' medialNearArc hp hx hy hproper := by
      rw [L.gap_image,hq0]
      exact ⟨u.re,huab,rfl⟩
    obtain ⟨v,hv,he⟩ := hmem
    have hvs : v ≠ s := fun he' => L.pole_off (by simpa only [he'] using hv)
    have hEq := chart_inj_off₂ hr L.pole_mem.1 hvs (hfs (le_refl 0)) (he.trans (hJ (le_refl 0)).symm)
    simpa only [hEq] using hv
  refine ⟨f,hfc,hfw,h0N,?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he|htp
  · rw [← he]
    exact L.nearArc_subset_outward h0N
  have hti : 0 < (q t).im := by rw [hqi]; exact mul_pos htp hui
  have hb : f t ∈ ball x (clearance P x) := by
    have him : 0 < (signedSupportChart x s (f t)).im := by rw [hJ ht.1]; exact hti
    have h := (bishopMobius_im_pos_iff (fun he => hfs ht.1 (e₂.symm.injective he))).mp him
    rw [chart_norm_radius₂ L.pole_mem.1,← dist_eq_norm,e₂.symm.isometry.dist_eq] at h
    exact mem_ball.mpr h
  have hlt : t*u.im < u.im := by nlinarith only [mul_pos (sub_pos.mpr ht.2) hui]
  have hbar := vertical_barrier_decreases₂ (u := u.re) L.ab hα hαπ (mul_nonneg ht.1 hui.le) hlt
  have heU : (⟨u.re,u.im⟩ : ℂ) = u := Complex.ext rfl rfl
  have heQ : (⟨u.re,t*u.im⟩ : ℂ) = q t := Complex.ext (hqr t).symm (hqi t).symm
  rw [heU,heQ] at hbar
  exact Or.inl ⟨⟨ball_clearance_subset P x hb,hb⟩,by
    change 0 < signedSupportPolynomial x L.pole L.a L.b α (f t)
    rw [chart_ball_polynomial₂ L.pole_mem.1 hb,hJ ht.1]
    exact mul_pos (Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun he => hfs ht.1 (e₂.symm.injective he)))) (hF.trans_lt hbar)⟩
set_option maxHeartbeats 1500000 in
public noncomputable def SignedGapChart₂.toOpenCutSide {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    OpenCutSide₂ P σ := by
  let D := ball x (clearance P x)
  let W := actualSignedOutward P x y L.pole L.a L.b α
  let V := actualSignedOther P x y L.pole L.a L.b α
  let G := signedSupportPolynomial x L.pole L.a L.b α
  let N := medialNearArc hp hx hy hproper
  have hr := clearance_pos hp.1 hproper hx.1
  have hG : Continuous G := (continuous_physicalTopBarrier _ _ _ _ _).comp e₂.symm.continuous
  have hz := L.cut_zero hα hαπ
  have hfront : frontier D = sphere x (clearance P x) := by
    change frontier (ball x (clearance P x)) = _
    rw [frontier,isOpen_ball.interior_eq,closure_ball _ hr.ne']
    ext v
    simp only [mem_sdiff,mem_closedBall,mem_ball,mem_sphere]
    exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),fun h => ⟨h.le,fun hl => hl.ne h⟩⟩
  have hpart : IsOpen W ∧ IsOpen V ∧ Disjoint W V ∧ W ∪ V = P \ cutInterior σ :=
    signedGlue_open_partition hp.1 isOpen_ball (slit_open₂ hp x)
      (fun _ h => outside_disk_mem_slit₂ hp hproper h) y hG
      (fun w hw => hz.2 w hw.2) hz.1
      (fun w hw => L.seam ⟨hfront ▸ hw.2,hw.1⟩)
  have hN := nearArc_component_data₂ hp hx hy hproper
  have hNW : N ⊆ W := L.nearArc_subset_outward
  have hconn : IsPreconnected W := by
    apply preconnected_of_accessible_anchor₂ hN.2.1 hN.1 hNW
    intro w hw
    rcases hw with hw'|hw'
    · have hF : 0 < orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w) := by
        have h := hw'.2
        change 0 < G w at h
        rw [show G w = _ from chart_ball_polynomial₂ L.pole_mem.1 hw'.1.2] at h
        exact pos_of_mul_pos_right h (Complex.normSq_nonneg _)
      obtain ⟨f,hf,hf1,hf0,hmap⟩ := L.vertical_access hα hαπ hw'.1.2 hF.le
      refine ⟨f '' Icc 0 1,isPreconnected_Icc.image _ hf,?_,⟨1,by norm_num,hf1⟩,
        ⟨f 0,mem_image_of_mem _ (by norm_num),hf0⟩⟩
      rintro _ ⟨t,ht,rfl⟩
      rcases lt_or_eq_of_le ht.2 with ht'|rfl
      · exact hmap ⟨ht.1,ht'⟩
      · rw [hf1]; exact Or.inl hw'
    · obtain ⟨C,hC,hsub,hwC,hCN⟩ := hp.exterior_spoke_access₂ hx hy hproper hw'.1 hw'.2
      exact ⟨C,hC,fun _ h => Or.inr (hsub h),hwC,hCN⟩
  refine ⟨W,V,hpart.1,hpart.2.1,hpart.2.2.1,hpart.2.2.2,hconn,?_⟩
  intro w hw
  have hb := hz.1 hw
  have hF : orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w) = 0 := by
    have h := (hz.2 w hb).mpr hw
    rw [chart_ball_polynomial₂ L.pole_mem.1 hb,mul_eq_zero] at h
    rcases h with h|h
    · have hs : w ≠ L.pole := by
        intro he
        exact (mem_ball.mp hb).ne (by rw [he]; exact mem_sphere.mp L.pole_mem.1)
      exact ((Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun he => hs (e₂.symm.injective he)))).ne' h).elim
    · exact h
  obtain ⟨f,hf,hf1,_,hmap⟩ := L.vertical_access hα hαπ hb hF.ge
  have hfcl : ContinuousOn f (closure (Ioo (0:ℝ) 1)) := by rw [closure_Ioo zero_ne_one]; exact hf
  have hmem : w ∈ f '' closure (Ioo (0:ℝ) 1) := ⟨1,by rw [closure_Ioo zero_ne_one]; norm_num,hf1⟩
  have himg : f '' Ioo (0:ℝ) 1 ⊆ W := by
    rintro _ ⟨t,ht,rfl⟩
    exact hmap ⟨ht.1.le,ht.2⟩
  exact closure_mono himg (hfcl.image_closure hmem)
end
end Mo510489
end

-- === MOD: Mo510489.BishopSignedLocalStep ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1000000 in
theorem SignedGapChart₂.child_cut_subset_outward {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ τ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ)
    (hτ : cutInterior τ ⊆ ball y (clearance P y))
    (hF : ∀ w ∈ cutInterior τ, w ∈ ball x (clearance P x) →
      0 < orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w)) :
    cutInterior τ ⊆ actualSignedOutward P x y L.pole L.a L.b α := by
  intro w hw
  have hP := ball_clearance_subset P y (hτ hw)
  by_cases hb : w ∈ ball x (clearance P x)
  · have hs : w ≠ L.pole := by
      intro he
      exact (mem_ball.mp hb).ne (by rw [he]; exact mem_sphere.mp L.pole_mem.1)
    refine Or.inl ⟨⟨hP,hb⟩,?_⟩
    change 0 < signedSupportPolynomial x L.pole L.a L.b α w
    rw [chart_ball_polynomial₂ L.pole_mem.1 hb]
    exact mul_pos (Complex.normSq_pos.mpr (sub_ne_zero.mpr
      (fun he => hs (Complex.orthonormalBasisOneI.repr.symm.injective he)))) (hF w hw hb)
  · exact Or.inr ⟨⟨hP,hb⟩,hp.outer_medialDisk_subset_spokeComponent hx hy hproper ⟨hτ hw,hb⟩⟩
set_option maxHeartbeats 1000000 in
theorem SignedGapChart₂.protected_disjoint {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) {K : Set Plane}
    (hK : ∀ w ∈ K, w ∈ ball x (clearance P x) ∧
      orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w) ≤ 0) :
    Disjoint K (actualSignedOutward P x y L.pole L.a L.b α) := by
  apply disjoint_left.mpr
  intro w hw hW
  obtain ⟨hb,hF⟩ := hK w hw
  rcases hW with h|h
  · have hg := h.2
    change 0 < signedSupportPolynomial x L.pole L.a L.b α w at hg
    rw [chart_ball_polynomial₂ L.pole_mem.1 hb] at hg
    exact hg.not_ge (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hF)
  · exact h.1.2 hb
set_option maxHeartbeats 1000000 in
theorem SignedGapChart₂.parent_pole_other {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y z s : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P} {hz : z ∈ medialAxis P \ {y}}
    {α : ℝ} {τ : Curve} (L : SignedGapChart₂ hp hproper hy hz α τ)
    (hxy : x ≠ y) (hs : s ∈ sphere x (clearance P x) ∩ P)
    (hsy : s ∉ closedBall y (clearance P y))
    (hdiff : Disjoint (connectedComponentIn (P \ medialSpokes P y) x)
      (connectedComponentIn (P \ medialSpokes P y) z))
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    s ∈ (L.toOpenCutSide hα hαπ).other := by
  let B := L.toOpenCutSide hα hαπ
  have hns : s ∉ B.outward := by
    intro hW
    have hnb : IsOpen (B.outward \ closedBall y (clearance P y)) :=
      B.outward_open.sdiff isClosed_closedBall
    have hscl : s ∈ closure (ball x (clearance P x)) := by
      rw [closure_ball _ (clearance_pos hp.1 hproper hx.1).ne']
      exact mem_closedBall.mpr (mem_sphere.mp hs.1).le
    obtain ⟨p,hpn,hpb⟩ := (mem_closure_iff_nhds.mp hscl) _ (hnb.mem_nhds ⟨hW,hsy⟩)
    have hpout : p ∉ ball y (clearance P y) := fun h => hpn.2 (ball_subset_closedBall h)
    have hpE := hp.outer_medialDisk_subset_spokeComponent hy ⟨hx,hxy⟩ hproper ⟨hpb,hpout⟩
    have hpW := hpn.1
    change p ∈ actualSignedOutward P y z L.pole L.a L.b α at hpW
    rcases hpW with h|h
    · exact hpout h.1.2
    · exact disjoint_left.mp hdiff hpE h.2
  have hsτ : s ∉ cutInterior τ := fun h => hsy (ball_subset_closedBall ((L.cut_zero hα hαπ).1 h))
  have hmem : s ∈ B.outward ∪ B.other := B.partition.symm ▸ ⟨hs.2,hsτ⟩
  exact hmem.resolve_left hns
set_option maxHeartbeats 1000000 in
theorem signedLocal_nested_of_pole_access {P : Set Plane} {σ τ : Curve}
    (A : OpenCutSide₂ P σ) (B : OpenCutSide₂ P τ) (hσ : IsCrosscut P σ)
    (hnext : cutInterior τ ⊆ A.outward) {s : Plane} (hs : s ∈ B.other)
    {C : Set Plane} (hC : IsPreconnected C) (hCP : C ⊆ P \ A.outward)
    (hCs : s ∈ C) (hCσ : (C ∩ cutInterior σ).Nonempty)
    (hτne : (cutInterior τ).Nonempty) : B.outward ⊆ A.outward := by
  exact A.nested_of_bridge B hσ hnext hC (fun _ h => ⟨(hCP h).1,fun ht => (hCP h).2 (hnext ht)⟩)
    hCσ ⟨s,hCs,hs⟩ hτne
set_option maxHeartbeats 1000000 in
public def signedPoleRay (X S u : ℂ) (t : ℝ) : ℂ :=
  S - (2*I*(S-X))*((1-t:ℝ):ℂ) /
    ((u+I)*((1-t:ℝ):ℂ)+I*(t:ℂ))
set_option maxHeartbeats 1000000 in
theorem signedPoleRay_den_ne {u : ℂ} (hu : 0 < u.im) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (u+I)*((1-t:ℝ):ℂ)+I*(t:ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [Complex.mul_im,Complex.add_im] at hi
  nlinarith only [hi,mul_nonneg hu.le (sub_nonneg.mpr ht.2)]
set_option maxHeartbeats 1000000 in
theorem signedPoleRay_continuousOn (X S : ℂ) {u : ℂ} (hu : 0 < u.im) :
    ContinuousOn (signedPoleRay X S u) (Icc 0 1) := by
  unfold signedPoleRay
  apply continuousOn_const.sub
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    exact signedPoleRay_den_ne hu ht
set_option maxHeartbeats 1000000 in
theorem signedPoleRay_zero (X S u : ℂ) :
    signedPoleRay X S u 0 = bishopMobiusInverse X S u := by
  simp [signedPoleRay,bishopMobiusInverse]
set_option maxHeartbeats 1000000 in
theorem signedPoleRay_one (X S u : ℂ) : signedPoleRay X S u 1 = S := by
  simp [signedPoleRay]
set_option maxHeartbeats 1000000 in
theorem signedPoleRay_eq_inverse (X S : ℂ) {u : ℂ} (hu : 0 < u.im)
    {t : ℝ} (ht : t ∈ Ico 0 1) :
    signedPoleRay X S u t = bishopMobiusInverse X S (u+I*((t/(1-t):ℝ):ℂ)) := by
  have hn : (1-t:ℝ) ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hnc : ((1-t:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hd := signedPoleRay_den_ne hu ⟨ht.1,ht.2.le⟩
  have hi : (u+I*((t/(1-t):ℝ):ℂ)).im = u.im+t/(1-t) := by
    simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
  have hD : u+I*((t/(1-t):ℝ):ℂ)+I ≠ 0 := by
    intro he
    have h := congrArg Complex.im he
    simp only [Complex.add_im,hi,Complex.I_im,Complex.zero_im] at h
    linarith [div_nonneg ht.1 (sub_nonneg.mpr ht.2.le)]
  unfold signedPoleRay bishopMobiusInverse
  push_cast at hnc hd hD ⊢
  field_simp [hnc,hd,hD,show (1:ℂ)-(t:ℂ) ≠ 0 by exact_mod_cast hn] <;> ring
end
end Mo510489
end

-- === MOD: Mo510489.BishopPoleAccessComplete ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
private noncomputable abbrev e₃ := Complex.orthonormalBasisOneI.repr
set_option maxHeartbeats 1000000 in
theorem signedPhysicalPoleAccess {P : Set Plane} {x s w : Plane} {a b α : ℝ}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hw : w ∈ ball x (clearance P x)) (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hF : orientedTopBarrier a b α (signedSupportChart x s w) ≤ 0) :
    ∃ C : Set Plane, IsPreconnected C ∧ w ∈ C ∧ s ∈ C ∧
      C ⊆ {p | p = s ∨ (p ∈ ball x (clearance P x) ∧
        orientedTopBarrier a b α (signedSupportChart x s p) ≤ 0)} := by
  let u := signedSupportChart x s w
  let f : ℝ → Plane := fun t => e₃ (signedPoleRay (e₃.symm x) (e₃.symm s) u t)
  have hui : 0 < u.im := chart_ball_im₂ hs hw
  have hsx := chart_pole_ne_center₂ hr hs
  have hws : w ≠ s := by
    intro he
    exact (mem_ball.mp hw).ne (he.symm ▸ mem_sphere.mp hs)
  have hf : ContinuousOn f (Icc 0 1) :=
    e₃.continuous.comp_continuousOn (signedPoleRay_continuousOn _ _ hui)
  have hf0 : f 0 = w := by
    dsimp only [f]
    rw [signedPoleRay_zero]
    exact chart_inverse₂ hr hs hws
  have hf1 : f 1 = s := by
    change e₃ (signedPoleRay (e₃.symm x) (e₃.symm s) u 1) = s
    rw [signedPoleRay_one,e₃.apply_symm_apply]
  refine ⟨f '' Icc 0 1,isPreconnected_Icc.image _ hf,
    ⟨0,by norm_num,hf0⟩,⟨1,by norm_num,hf1⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rcases lt_or_eq_of_le ht.2 with ht1|rfl
  · right
    let v := u + I*((t/(1-t):ℝ):ℂ)
    have hd : 0 ≤ t/(1-t) := div_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have hvr : v.re = u.re := by
      simp only [v,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
    have hvi : v.im = u.im+t/(1-t) := by
      simp only [v,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
    have hvpos : 0 < v.im := by rw [hvi]; linarith
    have hvne : v ≠ -I := by
      intro he
      rw [he,Complex.neg_im,Complex.I_im] at hvpos
      linarith
    have hfv : f t = e₃ (bishopMobiusInverse (e₃.symm x) (e₃.symm s) v) := by
      dsimp only [f,v]
      rw [signedPoleRay_eq_inverse _ _ hui ⟨ht.1,ht1⟩]
    have hJ : signedSupportChart x s (f t) = v := by
      rw [hfv,signedSupportChart,e₃.symm_apply_apply,bishopMobius_bishopMobiusInverse hsx hvne]
    have hball : f t ∈ ball x (clearance P x) := by
      have hnorm := (bishopMobius_im_pos_iff (bishopMobiusInverse_ne_pole hsx hvne)).mp
        (show 0 < (bishopMobius (e₃.symm x) (e₃.symm s)
          (bishopMobiusInverse (e₃.symm x) (e₃.symm s) v)).im by
          rw [bishopMobius_bishopMobiusInverse hsx hvne]
          exact hvpos)
      rw [chart_norm_radius₂ hs,← dist_eq_norm] at hnorm
      apply mem_ball.mpr
      rw [hfv,← e₃.symm.isometry.dist_eq (e₃ (bishopMobiusInverse (e₃.symm x) (e₃.symm s) v)) x,
        e₃.symm_apply_apply]
      exact hnorm
    refine ⟨hball,?_⟩
    rw [hJ]
    have hle : u.im ≤ v.im := by rw [hvi]; linarith
    rcases lt_or_eq_of_le hle with hlt|he
    · have h := vertical_barrier_decreases₂ (u := u.re) hab hα hαπ hui.le hlt
      rw [show (⟨u.re,u.im⟩:ℂ) = u from Complex.ext rfl rfl,
        show (⟨u.re,v.im⟩:ℂ) = v from Complex.ext hvr.symm rfl] at h
      exact h.le.trans hF
    · have hEq : v = u := Complex.ext hvr he.symm
      rw [hEq]; exact hF
  · exact Or.inl hf1
set_option maxHeartbeats 1000000 in
theorem SignedGapChart₂.pole_access {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {α : ℝ} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {w : Plane} (hw : w ∈ cutInterior σ) :
    ∃ C : Set Plane, IsPreconnected C ∧ w ∈ C ∧ L.pole ∈ C ∧
      C ⊆ P \ (L.toOpenCutSide hα hαπ).outward := by
  have hb := (L.cut_zero hα hαπ).1 hw
  have hg := ((L.cut_zero hα hαπ).2 w hb).mpr hw
  rw [chart_ball_polynomial₂ L.pole_mem.1 hb] at hg
  have hn : e₃.symm w - e₃.symm L.pole ≠ 0 := by
    intro he
    have he' := e₃.symm.injective (sub_eq_zero.mp he)
    exact (mem_ball.mp hb).ne (he'.symm ▸ mem_sphere.mp L.pole_mem.1)
  have hz : orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w) = 0 :=
    (mul_eq_zero.mp hg).resolve_left (Complex.normSq_pos.mpr hn).ne'
  obtain ⟨C,hC,hwC,hsC,hsub⟩ := signedPhysicalPoleAccess
    (clearance_pos hp.1 hproper hx.1) L.pole_mem.1 hb L.ab hα hαπ hz.le
  refine ⟨C,hC,hwC,hsC,?_⟩
  intro p hpC
  rcases hsub hpC with rfl|⟨hpB,hF⟩
  · refine ⟨L.pole_mem.2,?_⟩
    intro hW
    change L.pole ∈ actualSignedOutward P x y L.pole L.a L.b α at hW
    rcases hW with h|h
    · exact (mem_ball.mp h.1.2).ne (mem_sphere.mp L.pole_mem.1)
    · have hfree := (sphere_inter_eq_sdiff_medialContacts hp.1
          (clearance_pos hp.1 hproper hx.1)) ▸ L.pole_mem
      exact L.pole_off ((hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hfree).mpr h.2)
  · refine ⟨ball_clearance_subset P x hpB,?_⟩
    exact fun hW => disjoint_left.mp (L.protected_disjoint (K := {p})
      (fun q hq => by have he : q = p := hq; subst q; exact ⟨hpB,hF⟩)) rfl hW
set_option maxHeartbeats 1000000 in
theorem JordanPolygon.spokeComponents_disjoint_of_medial₂ {P : Set Plane}
    (hp : JordanPolygon P) (hproper : P ≠ univ) {x y z : Plane}
    (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hz : z ∈ medialAxis P \ {x})
    (hd : z ∉ connectedComponentIn (medialAxis P \ {x}) y) :
    Disjoint (connectedComponentIn (P \ medialSpokes P x) y)
      (connectedComponentIn (P \ medialSpokes P x) z) := by
  apply disjoint_left.mpr
  intro p hpY hpZ
  have he := (connectedComponentIn_eq hpY).trans (connectedComponentIn_eq hpZ).symm
  apply hd
  apply (medialNearArc_eq_iff_puncturedMedialComponent hp hx hy hz hproper).mp
  ext v
  by_cases hv : v ∈ sphere x (clearance P x) \ medialContacts P x
  · rw [hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hv,
      hp.mem_medialNearArc_iff_spokeComponent hx hz hproper hv,he]
  · exact iff_of_false (fun h => hv ((nearArc_component_data₂ hp hx hy hproper).2.2 h))
      (fun h => hv ((nearArc_component_data₂ hp hx hz hproper).2.2 h))
set_option maxHeartbeats 1000000 in
theorem SignedGapChart₂.parent_pole_other_of_steps {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {r x y z s : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P} {hz : z ∈ medialAxis P \ {y}} {α : ℝ} {τ : Curve}
    (L : SignedGapChart₂ hp hproper hy hz α τ) (hr : r ∈ medialAxis P)
    (hxy : OutwardMedialStep P r x y) (hyz : OutwardMedialStep P r y z)
    (hs : s ∈ sphere x (clearance P x) ∩ P)
    (hsafe : s ∉ closedBall y (clearance P y)) (hα : 0 < α) (hαπ : α < Real.pi/2) :
    s ∈ (L.toOpenCutSide hα hαπ).other := by
  have hxr := OutwardMedialStep.parent_on_root_side hp hr hx hxy
  have hdiff : z ∉ connectedComponentIn (medialAxis P \ {y}) x := by
    have he : connectedComponentIn (medialAxis P \ {y}) x =
        connectedComponentIn (medialAxis P \ {y}) r := by
      first | exact connectedComponentIn_eq hxr | exact (connectedComponentIn_eq hxr).symm
    rw [he]
    exact hyz.2
  have hxyne : x ≠ y := Ne.symm hxy.1.2
  exact L.parent_pole_other (hx := hx) hxyne hs hsafe
    (hp.spokeComponents_disjoint_of_medial₂ hproper hy ⟨hx,hxyne⟩ hz hdiff) hα hαπ
set_option maxHeartbeats 1000000 in
theorem OpenCutSide₂.protected_of_pole_access {P : Set Plane} {τ : Curve}
    (B : OpenCutSide₂ P τ) {K : Set Plane} {s : Plane} (hs : s ∈ B.other)
    (haccess : ∀ w ∈ K, ∃ C : Set Plane, IsPreconnected C ∧ w ∈ C ∧ s ∈ C ∧
      C ⊆ P \ cutInterior τ) :
    Disjoint K B.outward ∧ Disjoint K (cutInterior τ) := by
  have hK : K ⊆ B.other := by
    intro w hw
    obtain ⟨C,hC,hwC,hsC,hsub⟩ := haccess w hw
    exact preconnected_subset_of_open_partition₂ hC B.other_open B.outward_open
      B.separated.symm ((union_comm _ _).trans B.partition) hsub ⟨s,hsC,hs⟩ hwC
  refine ⟨B.separated.symm.mono_left hK,?_⟩
  apply disjoint_left.mpr
  intro w hw hτ
  have hp : w ∈ P \ cutInterior τ := B.partition ▸ Or.inr (hK hw)
  exact hp.2 hτ
end
end Mo510489
end

-- === MOD: Mo510489.BishopExactGapExtraction ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 1500000 in
theorem eq_pair_of_two_mem₃ {X : Type*} {C : Set X} {p q a b : X}
    (hC : C = {p,q}) (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b) : C = {a,b} := by
  rw [hC,mem_insert_iff,mem_singleton_iff] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (hne (ha.trans hb.symm)).elim
  · rw [hC,ha,hb]
  · ext z
    simp [hC,ha,hb,or_comm]
  · exact (hne (ha.trans hb.symm)).elim
set_option maxHeartbeats 1500000 in
theorem rotatedGap_exact_images₃ {P : Set Plane} (hp : JordanPolygon P) (hproper : P ≠ univ)
    {x y s : Plane} (hx : x ∈ medialAxis P) (hy : y ∈ medialAxis P \ {x})
    (hs : s ∈ sphere x (clearance P x) ∩ P)
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hpair : ∃ A B : Plane, medialContacts P x = {A,B})
    {m : ℂ} (hm : m ∈ sphere (e₃.symm x) (clearance P x))
    {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    let f := supportCircleRotation (e₃.symm x) m
    let g := fun t => (bishopMobius (e₃.symm x) (e₃.symm s) (f t)).re
    e₃.symm '' medialNearArc hp hx hy hproper = f '' Ioo (-δ) δ →
    f (-δ) ∈ e₃.symm '' medialContacts P x → f δ ∈ e₃.symm '' medialContacts P x →
    g (-δ) < g δ ∧
    signedSupportChart x s '' medialNearArc hp hx hy hproper = Complex.ofReal '' Ioo (g (-δ)) (g δ) ∧
    signedSupportChart x s '' medialContacts P x = {(g (-δ):ℂ),(g δ:ℂ)} := by
  intro f g hN hL hU
  let N := medialNearArc hp hx hy hproper
  let J := signedSupportChart x s
  have hr := clearance_pos hp.1 hproper hx.1
  have hspan : -δ < δ := by linarith [hδ.1]
  have hf : Continuous f := by
    change Continuous (fun t => supportCircleRotation _ _ t)
    simp only [supportCircleRotation_apply]
    fun_prop
  have hmiss : e₃.symm s ∉ f '' Icc (-δ) δ := by
    intro h
    have h' : e₃.symm s ∈ closure (e₃.symm '' N) := by
      rw [show e₃.symm '' N = f '' Ioo (-δ) δ from hN]
      apply image_closure_subset_closure_image hf
      rwa [closure_Ioo hspan.ne]
    have hh := image_closure_subset_closure_image e₃.continuous (mem_image_of_mem e₃ h')
    have he : (e₃ : ℂ → Plane) ∘ (e₃.symm : Plane → ℂ) = id :=
      funext fun w => e₃.apply_symm_apply w
    rw [e₃.apply_symm_apply,← image_comp,he,image_id] at hh
    exact hsN hh
  have hR : ‖m-e₃.symm x‖ = clearance P x := by
    rw [← dist_eq_norm]; exact mem_sphere.mp hm
  have hsR := chart_norm_radius₂ hs.1
  have hmono := bishopMobius_re_strictMonoOn_rotated_gap (hR ▸ hr) (hsR.trans hR.symm) hmiss
  have hgc : ContinuousOn g (Icc (-δ) δ) := by
    intro t ht
    exact (Complex.continuous_re.continuousAt.comp
      ((hasDerivAt_bishopMobius (fun h => hmiss ⟨t,ht,h⟩)).continuousAt.comp hf.continuousAt)).continuousWithinAt
  have hab := hmono (left_mem_Icc.mpr hspan.le) (right_mem_Icc.mpr hspan.le) hspan
  have himage : g '' Ioo (-δ) δ = Ioo (g (-δ)) (g δ) :=
    hgc.image_Ioo_of_strictMonoOn hspan.le hmono
  have hreal {w : Plane} (hw : w ∈ sphere x (clearance P x)) (hne : w ≠ s) : J w = ((J w).re:ℂ) := by
    have hi : (J w).im = 0 := by
      change (bishopMobius (e₃.symm x) (e₃.symm s) (e₃.symm w)).im = 0
      apply (bishopMobius_im_eq_zero_iff (fun h => hne (e₃.symm.injective h))).mpr
      rw [hsR,← dist_eq_norm,e₃.symm.isometry.dist_eq]
      exact mem_sphere.mp hw
    exact Complex.ext (by simp only [Complex.ofReal_re]) (by simpa only [Complex.ofReal_im] using hi)
  have hgap : J '' N = Complex.ofReal '' Ioo (g (-δ)) (g δ) := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨t,ht,he⟩ := hN ▸ mem_image_of_mem e₃.symm hw
      have hwS := ((nearArc_component_data₂ hp hx hy hproper).2.2 hw).1
      have hwn : w ≠ s := fun he' => hsN (subset_closure (he' ▸ hw))
      have hgr : g t = (J w).re := by simp only [g,he,J,signedSupportChart]
      refine ⟨g t, himage ▸ mem_image_of_mem g ht,?_⟩
      rw [hgr]; exact (hreal hwS hwn).symm
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨t,ht,he⟩ := himage.symm ▸ hv
      obtain ⟨w,hw,hwf⟩ := hN.symm ▸ mem_image_of_mem f ht
      have hwS := ((nearArc_component_data₂ hp hx hy hproper).2.2 hw).1
      have hwn : w ≠ s := fun he' => hsN (subset_closure (he' ▸ hw))
      refine ⟨w,hw,?_⟩
      rw [hreal hwS hwn]
      apply congrArg Complex.ofReal
      change (bishopMobius (e₃.symm x) (e₃.symm s) (e₃.symm w)).re = v
      rw [hwf]; exact he
  obtain ⟨A,hA,hAf⟩ := hL
  obtain ⟨B,hB,hBf⟩ := hU
  have hAs : A ≠ s := by
    intro h
    exact hmiss ⟨-δ,left_mem_Icc.mpr hspan.le,hAf.symm.trans (congrArg e₃.symm h)⟩
  have hBs : B ≠ s := by
    intro h
    exact hmiss ⟨δ,right_mem_Icc.mpr hspan.le,hBf.symm.trans (congrArg e₃.symm h)⟩
  have hJA : J A = (g (-δ):ℂ) := by
    rw [hreal hA.2 hAs]
    change ((bishopMobius (e₃.symm x) (e₃.symm s) (e₃.symm A)).re:ℂ) = _
    rw [hAf]
  have hJB : J B = (g δ:ℂ) := by
    rw [hreal hB.2 hBs]
    change ((bishopMobius (e₃.symm x) (e₃.symm s) (e₃.symm B)).re:ℂ) = _
    rw [hBf]
  have hAB : A ≠ B := by
    intro he
    have hh := hJA.symm.trans ((congrArg J he).trans hJB)
    exact hab.ne (Complex.ofReal_injective hh)
  obtain ⟨p,q,hpq⟩ := hpair
  have hc := eq_pair_of_two_mem₃ hpq hA hB hAB
  refine ⟨hab,hgap,?_⟩
  change J '' medialContacts P x = _
  rw [hc,image_insert_eq,image_singleton,hJA,hJB]
set_option maxHeartbeats 1500000 in
theorem RegularMedialStoppingTree.active_pair₃ {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    ∃ A B : Plane, A ≠ B ∧ medialContacts P x.val = {A,B} := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨p,hp₀,hpx⟩ := mem_iUnion₂.mp hn
  exact ((T.child_spec ⟨p,(T.level_spec n).2.1 hp₀⟩).2.1 x.val hpx).2.2.1
set_option maxHeartbeats 1500000 in
theorem RegularMedialStoppingTree.exists_signedChart₃ {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val)
    (y : ↥(medialAxis P \ {x.val})) (hout : OutwardMedialStep P T.root.val x.val y.val)
    {σ : Curve} (hσ : σ ∈ T.cuts x) :
    ∃ L : SignedGapChart₂ hp hproper x.property.1 y.property α σ,
      L.pole = T.pole ⟨x.val,x.property.1⟩ (medialBranchOf y) := by
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  let s := T.pole X (medialBranchOf y)
  have hs := T.pole_spec X (medialBranchOf y)
  have hsN := hs.notMem_closed_nearArc hp X.property hproper y
  obtain ⟨m,hm,δ,hδ,hN,hL,hU,hcut⟩ := T.active_top_cut hα hαπ hx y hout
  obtain ⟨A,B,_,hpair⟩ := T.active_pair₃ hx
  obtain ⟨hab,hgap,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property y.property hs.1 hsN
    ⟨A,B,hpair⟩ hm hδ hN hL hU
  exact ⟨⟨s,hs.1,fun h => hsN (subset_closure h),_,_,hab,hgap,hcontacts,hcut σ hσ⟩,rfl⟩
set_option maxHeartbeats 1500000 in
theorem ordered_real_pair_eq₃ {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (h : ({(a:ℂ),(b:ℂ)} : Set ℂ) = {(c:ℂ),(d:ℂ)}) : a = c ∧ b = d := by
  have ha : (a:ℂ) ∈ ({(c:ℂ),(d:ℂ)} : Set ℂ) := by rw [← h]; simp
  have hb : (b:ℂ) ∈ ({(c:ℂ),(d:ℂ)} : Set ℂ) := by rw [← h]; simp
  simp only [mem_insert_iff,mem_singleton_iff] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · have ha' : a = c := Complex.ofReal_injective ha
    have hb' : b = c := Complex.ofReal_injective hb
    exfalso
    linarith only [hab,ha',hb']
  · exact ⟨Complex.ofReal_injective ha,Complex.ofReal_injective hb⟩
  · have ha' : a = d := Complex.ofReal_injective ha
    have hb' : b = c := Complex.ofReal_injective hb
    exfalso
    linarith only [hab,hcd,ha',hb']
  · have ha' : a = d := Complex.ofReal_injective ha
    have hb' : b = d := Complex.ofReal_injective hb
    exfalso
    linarith only [hab,ha',hb']
set_option maxHeartbeats 1500000 in
theorem JordanPolygon.outward_branch_unique₃ {P : Set Plane} (hp : JordanPolygon P)
    (hproper : P ≠ univ) {x r y z : Plane} (hx : x ∈ medialAxis P)
    (hr : r ∈ medialAxis P \ {x}) (hy : OutwardMedialStep P r x y)
    (hz : OutwardMedialStep P r x z) (hpair : ∃ A B : Plane, medialContacts P x = {A,B}) :
    z ∈ connectedComponentIn (medialAxis P \ {x}) y := by
  obtain ⟨s,hsN⟩ := (nearArc_component_data₂ hp hx hr hproper).1
  have hs := (sphere_inter_eq_sdiff_medialContacts hp.1
    (clearance_pos hp.1 hproper hx.1)).symm ▸ (nearArc_component_data₂ hp hx hr hproper).2.2 hsN
  have hsy := fun h => disjoint_left.mp (hp.nearArc_disjoint_closure_other hx hr hy.1 hproper hy.2) hsN h
  have hsz := fun h => disjoint_left.mp (hp.nearArc_disjoint_closure_other hx hr hz.1 hproper hz.2) hsN h
  obtain ⟨m,hm,δ,hδ,hNy,hLy,hUy,_,_⟩ := exists_medialNearArc_rotation hp hx hy.1 hproper
  obtain ⟨n,hn,ε,hε,hNz,hLz,hUz,_,_⟩ := exists_medialNearArc_rotation hp hx hz.1 hproper
  obtain ⟨hab,hgapY,hcontactsY⟩ := rotatedGap_exact_images₃ hp hproper hx hy.1 hs hsy hpair hm hδ hNy hLy hUy
  obtain ⟨hcd,hgapZ,hcontactsZ⟩ := rotatedGap_exact_images₃ hp hproper hx hz.1 hs hsz hpair hn hε hNz hLz hUz
  obtain ⟨heA,heB⟩ := ordered_real_pair_eq₃ hab hcd (hcontactsY.symm.trans hcontactsZ)
  have he : signedSupportChart x s '' medialNearArc hp hx hy.1 hproper =
      signedSupportChart x s '' medialNearArc hp hx hz.1 hproper := by
    rw [hgapY,hgapZ,heA,heB]
  apply (medialNearArc_eq_iff_puncturedMedialComponent hp hx hy.1 hz.1 hproper).mp
  ext w
  constructor
  · intro hw
    obtain ⟨v,hv,hvw⟩ := he ▸ mem_image_of_mem (signedSupportChart x s) hw
    have hvw' := chart_inj_off₂ (clearance_pos hp.1 hproper hx.1) hs.1
      (fun h => hsz (subset_closure (by simpa only [h] using hv))) (fun h => hsy (subset_closure (by simpa only [h] using hw))) hvw
    exact hvw' ▸ hv
  · intro hw
    obtain ⟨v,hv,hvw⟩ := he.symm ▸ mem_image_of_mem (signedSupportChart x s) hw
    have hvw' := chart_inj_off₂ (clearance_pos hp.1 hproper hx.1) hs.1
      (fun h => hsy (subset_closure (by simpa only [h] using hv))) (fun h => hsz (subset_closure (by simpa only [h] using hw))) hvw
    exact hvw' ▸ hv
end
end Mo510489
end

-- === MOD: Mo510489.BishopActualStopCertificate ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
public structure ActiveSignedNode₃ (T : RegularMedialStoppingTree hp hproper lo hi α) (x : T.StopNode) where
  z : ↥(medialAxis P \ {x.val})
  outward : OutwardMedialStep P T.root.val x.val z.val
  σ : Curve
  σmem : σ ∈ T.cuts x
  chart : SignedGapChart₂ hp hproper x.property.1 z.property α σ
  pole_eq : chart.pole = T.pole ⟨x.val,x.property.1⟩ (medialBranchOf z)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.activeSignedNode_exists₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) : Nonempty (ActiveSignedNode₃ T x) := by
  obtain ⟨A,B,_,hpair⟩ := T.active_pair₃ hx
  obtain ⟨z,hz⟩ := hp.exists_outward_at_two_contacts
    ⟨T.root.property,Ne.symm x.property.2⟩ x.property.1 hproper hpair
  obtain ⟨σ,hσ,_⟩ := T.unique_cut_at_active hx
  obtain ⟨L,hL⟩ := T.exists_signedChart₃ hα hαπ hx z hz hσ
  exact ⟨⟨z,hz,σ,hσ,L,hL⟩⟩
set_option maxHeartbeats 2000000 in
public noncomputable def RegularMedialStoppingTree.activeSignedNode₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) : ActiveSignedNode₃ T x :=
  Classical.choice (T.activeSignedNode_exists₃ hα hαπ hx)
set_option maxHeartbeats 2000000 in
theorem ActiveSignedNode₃.edge_geometry {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x)
    (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) :
    (A.chart.pole ∉ closedBall y.val (clearance P y.val)) ∧
    (∀ τ ∈ T.cuts y, cutInterior τ ⊆ (A.chart.toOpenCutSide hα hαπ).outward) := by
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hstep := ((T.child_spec X).2.1 y.val hxy).1
  let Y : ↥(medialAxis P \ {x.val}) := ⟨y.val,hstep.1⟩
  obtain ⟨p,q,_,hpq⟩ := T.active_pair₃ hx
  have hbranch := hp.outward_branch_unique₃ hproper x.property.1
    ⟨T.root.property,Ne.symm x.property.2⟩ A.outward hstep ⟨p,q,hpq⟩
  have hBeq : medialBranchOf A.z = medialBranchOf Y := by
    apply Subtype.ext
    change connectedComponentIn (medialAxis P \ {x.val}) A.z.val =
      connectedComponentIn (medialAxis P \ {x.val}) y.val
    first | exact connectedComponentIn_eq hbranch | exact (connectedComponentIn_eq hbranch).symm
  let s := T.pole X (medialBranchOf Y)
  have hsEq : A.chart.pole = s := by rw [A.pole_eq,hBeq]
  have hs := T.pole_spec X (medialBranchOf Y)
  have hsafe : A.chart.pole ∉ closedBall y.val (clearance P y.val) := by
    rw [hsEq]
    exact hs.2 Y (mem_connectedComponentIn Y.property)
  obtain ⟨m,hm,δ,hδ,hN,hL,hU,hcut⟩ := T.active_top_cut hα hαπ hx Y hstep
  obtain ⟨hab,_,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property Y.property hs.1
    (hs.notMem_closed_nearArc hp X.property hproper Y) ⟨p,q,hpq⟩ hm hδ hN hL hU
  have he := A.chart.contact_image
  rw [hsEq] at he
  obtain ⟨ha,hb⟩ := ordered_real_pair_eq₃ A.chart.ab hab (he.symm.trans hcontacts)
  refine ⟨hsafe,?_⟩
  intro τ hτ
  have hτball := ((T.cuts_spec y).1.2.2.1 τ hτ).2.2.2.2
  have hsp : connectedComponentIn (P \ medialSpokes P x.val) y.val =
      connectedComponentIn (P \ medialSpokes P x.val) A.z.val := by
    have hsub : medialAxis P \ {x.val} ⊆ P \ medialSpokes P x.val := by
      intro w hw
      refine ⟨hw.1.1,fun h => hw.2 ?_⟩
      exact (medialAxis_ball_maximal hp.1 hproper hw.1
        (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x.val)).1.symm
    have hmem : y.val ∈ connectedComponentIn (P \ medialSpokes P x.val) A.z.val :=
      connectedComponentIn_mono A.z.val hsub hbranch
    first | exact connectedComponentIn_eq hmem | exact (connectedComponentIn_eq hmem).symm
  intro w hw
  by_cases hwB : w ∈ ball x.val (clearance P x.val)
  · have hvis := chart_ball_im₂ hs.1.1 hwB
    have hf := T.child_visible_below_top hlo hhi hα hαπ hgap X Y hxy m hm δ hδ hN τ hτ w hw hvis
    have hf' : 0 < orientedTopBarrier A.chart.a A.chart.b α
        (signedSupportChart x.val A.chart.pole w) := by
      rw [hsEq,ha,hb]
      exact hf
    change w ∈ actualSignedOutward P x.val A.z.val A.chart.pole A.chart.a A.chart.b α
    refine Or.inl ⟨⟨ball_clearance_subset P x.val hwB,hwB⟩,?_⟩
    change 0 < signedSupportPolynomial x.val A.chart.pole A.chart.a A.chart.b α w
    rw [chart_ball_polynomial₂ A.chart.pole_mem.1 hwB]
    have hn : e₃.symm w-e₃.symm A.chart.pole ≠ 0 := by
      intro h
      have h' := e₃.symm.injective (sub_eq_zero.mp h)
      exact (mem_ball.mp hwB).ne (h'.symm ▸ mem_sphere.mp A.chart.pole_mem.1)
    exact mul_pos (Complex.normSq_pos.mpr hn) hf'
  · change w ∈ actualSignedOutward P x.val A.z.val A.chart.pole A.chart.a A.chart.b α
    refine Or.inr ⟨⟨ball_clearance_subset P y.val (hτball hw),hwB⟩,?_⟩
    rw [← hsp]
    exact hp.outer_medialDisk_subset_spokeComponent X.property Y.property hproper ⟨hτball hw,hwB⟩
set_option maxHeartbeats 2000000 in
theorem ActiveSignedNode₃.edge_nested {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x) (B : ActiveSignedNode₃ T y)
    (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) :
    (B.chart.toOpenCutSide hα hαπ).outward ⊆ (A.chart.toOpenCutSide hα hαπ).outward := by
  obtain ⟨hsafe,hnext⟩ := A.edge_geometry hx hxy hlo hhi hα hαπ hgap
  have hstep := ((T.child_spec ⟨x.val,x.property.1⟩).2.1 y.val hxy).1
  have hs := B.chart.parent_pole_other_of_steps (hx := x.property.1) T.root.property hstep B.outward
    A.chart.pole_mem hsafe hα hαπ
  have hσ := ((T.cuts_spec x).1.2.2.1 A.σ A.σmem).1
  have hw : A.σ (1/2) ∈ cutInterior A.σ := mem_image_of_mem _ (by norm_num)
  obtain ⟨C,hC,hwC,hsC,hCP⟩ := A.chart.pole_access hα hαπ hw
  have hτne : (cutInterior B.σ).Nonempty :=
    ⟨B.σ (1/2),mem_image_of_mem B.σ (by norm_num)⟩
  have hCσ : (C ∩ cutInterior A.σ).Nonempty := ⟨A.σ (1/2),hwC,hw⟩
  exact signedLocal_nested_of_pole_access (A.chart.toOpenCutSide hα hαπ)
    (B.chart.toOpenCutSide hα hαπ) hσ (hnext B.σ B.σmem) hs hC hCP hsC hCσ hτne
set_option maxHeartbeats 2000000 in
public noncomputable def RegularMedialStoppingTree.actualSide₃
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (x : T.StopNode) : Set Plane := by
  classical
  exact if h : x ∈ activeStopCenters P T.child T.root.val then
    ((T.activeSignedNode₃ hα hαπ h).chart.toOpenCutSide hα hαπ).outward else ∅
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.actualSide_active₃
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    T.actualSide₃ hα hαπ x = ((T.activeSignedNode₃ hα hαπ hx).chart.toOpenCutSide hα hαπ).outward := by
  simp only [RegularMedialStoppingTree.actualSide₃,dif_pos hx]
set_option maxHeartbeats 2000000 in
public noncomputable def RegularMedialStoppingTree.actualStopSideCertificate₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) : StopSideCertificate T := by
  refine ⟨T.actualSide₃ hα hαπ,?_,?_,?_⟩
  · intro x hx σ hσ
    rw [T.actualSide_active₃ hα hαπ hx]
    let A := T.activeSignedNode₃ hα hαπ hx
    obtain ⟨τ,_,huniq⟩ := T.unique_cut_at_active hx
    have he := (huniq σ hσ).trans (huniq A.σ A.σmem).symm
    rw [he]
    exact (A.chart.toOpenCutSide hα hαπ).self_disjoint
  · intro x hx y hy hxy σ hσ
    rw [T.actualSide_active₃ hα hαπ hx]
    exact ((T.activeSignedNode₃ hα hαπ hx).edge_geometry hx hxy hlo hhi hα hαπ hgap).2 σ hσ
  · intro x hx y hy hxy
    rw [T.actualSide_active₃ hα hαπ hx,T.actualSide_active₃ hα hαπ hy]
    exact (T.activeSignedNode₃ hα hαπ hx).edge_nested (T.activeSignedNode₃ hα hαπ hy)
      hx hxy hlo hhi hα hαπ hgap
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.pairwise_positive_all_levels₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) :
    T.positiveCuts.Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) :=
  (T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap).pairwise_positive
end
end Mo510489
end

-- === MOD: Mo510489.BishopActualRootProtection ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem medialStopLevel_one₃ (child : Plane → Set Plane) (r : Plane) :
    medialStopLevel child r 1 = child r := by
  ext x
  simp [medialStopLevel]
set_option maxHeartbeats 2000000 in
theorem root_contact_order₃ {x s A B : Plane} {a b : ℝ}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hAs : A ≠ s) (hBs : B ≠ s) (hAB : A ≠ B)
    (hpair : medialContacts P x = {A,B})
    (him : signedSupportChart x s '' medialContacts P x = {(a:ℂ),(b:ℂ)}) :
    (signedSupportChart x s A = (a:ℂ) ∧ signedSupportChart x s B = (b:ℂ)) ∨
    (signedSupportChart x s A = (b:ℂ) ∧ signedSupportChart x s B = (a:ℂ)) := by
  let J := signedSupportChart x s
  have hA : J A ∈ ({(a:ℂ),(b:ℂ)} : Set ℂ) := him ▸ mem_image_of_mem J (hpair ▸ (by simp))
  have hB : J B ∈ ({(a:ℂ),(b:ℂ)} : Set ℂ) := him ▸ mem_image_of_mem J (hpair ▸ (by simp))
  have hn : J A ≠ J B := fun he => hAB (chart_inj_off₂ hr hs hAs hBs he)
  simp only [mem_insert_iff,mem_singleton_iff] at hA hB
  rcases hA with ha|ha <;> rcases hB with hb|hb
  · exact (hn (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hn (ha.trans hb.symm)).elim
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.first_root_protection₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {A B : Plane} (hAB : A ≠ B)
    (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₃.symm A*t-2*I*(e₃.symm A-e₃.symm T.root.val)) (e₃.symm A*I) t I))
    (y : T.StopNode) (hy : y.val ∈ medialStopLevel T.child T.root.val 1) :
    let M := fractionalLinearPlane (e₃.symm A*t-2*I*(e₃.symm A-e₃.symm T.root.val)) (e₃.symm A*I) t I
    let K := M '' rootLens (Real.tan α/2) ∪ cutUnion (rootLensCuts M (Real.tan α/2))
    Disjoint K (T.actualSide₃ hα hαπ y) ∧ ∀ τ ∈ T.cuts y, Disjoint K (cutInterior τ) := by
  intro M K
  let X := T.root
  have hyc : y.val ∈ T.child X.val := by rwa [medialStopLevel_one₃] at hy
  have hstep := ((T.child_spec X).2.1 y.val hyc).1
  let Y : ↥(medialAxis P \ {X.val}) := ⟨y.val,hstep.1⟩
  let s := T.pole X (medialBranchOf Y)
  have hs := T.pole_spec X (medialBranchOf Y)
  have hsafe := hs.2 Y (mem_connectedComponentIn Y.property)
  obtain ⟨m,hm,δ,hδ,hN,hL,hU,_,_⟩ := exists_medialNearArc_rotation hp X.property Y.property hproper
  obtain ⟨hab,_,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property Y.property hs.1
    (hs.notMem_closed_nearArc hp X.property hproper Y) ⟨A,B,hpair⟩ hm hδ hN hL hU
  let f := supportCircleRotation (e₃.symm X.val) m
  let a := (bishopMobius (e₃.symm X.val) (e₃.symm s) (f (-δ))).re
  let b := (bishopMobius (e₃.symm X.val) (e₃.symm s) (f δ)).re
  have hA : A ∈ medialContacts P X.val := by
    change A ∈ medialContacts P T.root.val
    rw [hpair]; simp
  have hB : B ∈ medialContacts P X.val := by
    change B ∈ medialContacts P T.root.val
    rw [hpair]; simp
  have hAs : A ≠ s := by
    intro he
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hA.1 (he.symm ▸ hs.1.2)
  have hBs : B ≠ s := by
    intro he
    exact disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hB.1 (he.symm ▸ hs.1.2)
  have hr := clearance_pos hp.1 hproper X.property.1
  have horder := root_contact_order₃ hr hs.1.1 hAs hBs hAB hpair hcontacts
  have hK : ∀ w ∈ K, w ∈ ball X.val (clearance P X.val) ∧
      orientedTopBarrier a b α (signedSupportChart X.val s w) ≤ 0 :=
    rootLens_actual_protected_barrier hα hαπ hab hA hB hr hs.1.1 hAs hBs horder H
  have hya : y ∈ activeStopCenters P T.child T.root.val := ⟨0,hy⟩
  let N := T.activeSignedNode₃ hα hαπ hya
  let Cside := N.chart.toOpenCutSide hα hαπ
  have hsp := N.chart.parent_pole_other_of_steps (hx := X.property) T.root.property hstep N.outward hs.1 hsafe hα hαπ
  have hτball := ((T.cuts_spec y).1.2.2.1 N.σ N.σmem).2.2.2.2
  have hchildF : ∀ w ∈ cutInterior N.σ, w ∈ ball X.val (clearance P X.val) →
      0 < orientedTopBarrier a b α (signedSupportChart X.val s w) := by
    intro w hw hb
    exact T.child_visible_below_top hlo hhi hα hαπ hgap X Y hyc m hm δ hδ hN N.σ N.σmem w hw
      (chart_ball_im₂ hs.1.1 hb)
  have hprotect : Disjoint K Cside.outward ∧ Disjoint K (cutInterior N.σ) :=
    Cside.protected_of_pole_access (K := K) hsp (by
      intro w hw
      obtain ⟨hwb,hFw⟩ := hK w hw
      obtain ⟨C,hC,hwC,hsC,hsub⟩ := signedPhysicalPoleAccess hr hs.1.1 hwb hab hα hαπ hFw
      refine ⟨C,hC,hwC,hsC,?_⟩
      intro v hv
      rcases hsub hv with rfl|⟨hvb,hFv⟩
      · exact ⟨hs.1.2,fun h => hsafe (ball_subset_closedBall (hτball h))⟩
      · exact ⟨ball_clearance_subset P X.val hvb,fun h => (hchildF v h hvb).not_ge hFv⟩)
  refine ⟨?_,?_⟩
  · rw [T.actualSide_active₃ hα hαπ hya]
    exact hprotect.1
  · intro τ hτ
    obtain ⟨σ,_,huniq⟩ := T.unique_cut_at_active hya
    rw [(huniq τ hτ).trans (huniq N.σ N.σmem).symm]
    exact hprotect.2
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.rootLens_all_levels₃
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {A B : Plane} (hAB : A ≠ B)
    (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₃.symm A*t-2*I*(e₃.symm A-e₃.symm T.root.val)) (e₃.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₃.symm A*t-2*I*(e₃.symm A-e₃.symm T.root.val)) (e₃.symm A*I) t I
    (rootLensCuts M c ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
    ∀ z ∈ M '' rootLens c,
      connectedComponentIn (remainder P (rootLensCuts M c ∪ T.positiveCuts)) z = M '' rootLens c := by
  intro c M
  exact (T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap).rootLens_after_all_stops H
    (fun y hy => T.first_root_protection₃ hlo hhi hα hαπ hgap hAB hpair H y hy)
set_option maxHeartbeats 2000000 in
theorem exists_compatible_rootLens₃ {α : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi : ℝ}
      (T : RegularMedialStoppingTree hp hproper lo hi α)
      (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hgap : hi ≤ Real.sin α),
      ∃ A B : Plane, A ≠ B ∧ medialContacts P T.root.val = {A,B} ∧ ∃ t : ℝ,
      let c := Real.tan α/2
      let M := fractionalLinearPlane (e₃.symm A*t-2*I*(e₃.symm A-e₃.symm T.root.val)) (e₃.symm A*I) t I
      IsRootLensComponentFor P c T.root.val A B D M ∧
      (rootLensCuts M c ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
      ∀ z ∈ M '' rootLens c,
        connectedComponentIn (remainder P (rootLensCuts M c ∪ T.positiveCuts)) z = M '' rootLens c := by
  obtain ⟨D,hD,hroot⟩ := RegularMedialStoppingTree.rootLens_component_with_angle hα hαπ
  refine ⟨D,hD,?_⟩
  intro P hp hproper lo hi T hlo hhi hgap
  obtain ⟨A,B,hAB,hpair⟩ := T.root_pair
  obtain ⟨t,H,_⟩ := hroot T A B hAB hpair
  exact ⟨A,B,hAB,hpair,t,H,T.rootLens_all_levels₃ hlo hhi hα hαπ hgap hAB hpair H⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopRootNormalization ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
private noncomputable abbrev e₄ := Complex.orthonormalBasisOneI.repr
set_option maxHeartbeats 2000000 in
private theorem root_real_ne_negI₄ (r : ℝ) : (r:ℂ) ≠ -I := by
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi
set_option maxHeartbeats 2000000 in
private theorem root_ratio_reverse₄ (A B w : ℂ) :
    ((w-B)/(A-w)) = ((w-A)/(B-w))⁻¹ := by
  rw [inv_div]
  rw [show w-B = -(B-w) by ring, show A-w = -(w-A) by ring, neg_div_neg_eq]
set_option maxHeartbeats 2000000 in
private theorem root_ratio_coords_inv₄ (ρ : ℂ) :
    (ρ⁻¹).re = ρ.re / normSq ρ ∧ (ρ⁻¹).im = -ρ.im / normSq ρ := by
  constructor
  · rw [← one_div,Complex.div_re]; simp
  · rw [← one_div,Complex.div_im]; simp [neg_div] <;> ring
set_option maxHeartbeats 2000000 in
theorem rootReference_rotated_ray₄ {α : ℝ} (hα : 0 < α) (hαπ : α < Real.pi/2)
    (u : Bool) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    let z := e₄.symm (rootLensArc (Real.tan α/2) u s)
    let k : ℝ := if u then -1 else 1
    let ρ := I*(k:ℂ)*(z/(1-z))
    0 < ρ.re ∧ Real.cos α * |ρ.im| = Real.sin α * ρ.re := by
  intro z k ρ
  have hzre : z.re = s := by
    simp [z, rootLensArc, Complex.orthonormalBasisOneI]
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hαπ⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  let c := Real.tan α/2
  have hzim : z.im = (if u then circularCapHeight c s else -circularCapHeight c s) := by
    simp [z, rootLensArc, Complex.orthonormalBasisOneI, c]
  have hcap : 0 < c := div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα hαπ) (by norm_num)
  have hH : 0 < circularCapHeight c s := by
    unfold circularCapHeight
    have hprod := mul_pos hs.1 (sub_pos.mpr hs.2)
    nlinarith [Real.sq_sqrt (show 0 ≤ c^2+s*(1-s) by positivity), Real.sqrt_nonneg (c^2+s*(1-s))]
  have hz1 : z ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    rw [hzre] at hh
    exact hs.2.ne (by simpa using hh)
  have hd := Complex.normSq_pos.mpr (sub_ne_zero.mpr hz1.symm)
  have hpoly := reference_lens_arc_polynomial hcap u hs
  change 2*c * |z.im| = z.re*(1-z.re)-z.im^2 at hpoly
  have hpoly' : Real.sin α * |z.im| = Real.cos α * (z.re*(1-z.re)-z.im^2) := by
    rw [show 2*c = Real.tan α by dsimp [c]; ring,Real.tan_eq_sin_div_cos] at hpoly
    calc
      _ = Real.cos α * (Real.sin α / Real.cos α * |z.im|) := by field_simp [hc.ne']
      _ = _ := by rw [hpoly]
  have hr : (z/(1-z)).re = (z.re*(1-z.re)-z.im^2)/normSq (1-z) := by
    simpa using (branchRatio_re (a := 0) (b := 1) (w := z))
  have hi : (z/(1-z)).im = z.im/normSq (1-z) := by
    simpa using (branchRatio_im (a := 0) (b := 1) (w := z))
  have hri : ρ.re = |z.im| /normSq (1-z) := by
    change (I*(k:ℂ)*(z/(1-z))).re = _
    rw [show (I*(k:ℂ)*(z/(1-z))).re = -(k*(z/(1-z)).im) by simp [Complex.mul_re,Complex.mul_im],hi]
    cases u
    · have hz2 : z.im = -circularCapHeight c s := by simpa using hzim
      rw [hz2]
      change -(1*((-circularCapHeight c s)/normSq (1-z))) = |-circularCapHeight c s| /normSq (1-z)
      rw [abs_neg,abs_of_pos hH] <;> ring
    · have hz2 : z.im = circularCapHeight c s := by simpa using hzim
      rw [hz2]
      change -(-1*(circularCapHeight c s/normSq (1-z))) = |circularCapHeight c s| /normSq (1-z)
      rw [abs_of_pos hH] <;> ring
  have hzabs : 0 < |z.im| := by
    cases u
    · have hz2 : z.im = -circularCapHeight c s := by simpa using hzim
      rw [hz2]
      simpa [abs_of_pos hH] using hH
    · have hz2 : z.im = circularCapHeight c s := by simpa using hzim
      rw [hz2]
      rwa [abs_of_pos hH]
  have hp : 0 < (z/(1-z)).re := by
    rw [hr]
    have hp' : 0 < Real.cos α * (z.re*(1-z.re)-z.im^2) := by
      rw [← hpoly']; exact mul_pos hsin hzabs
    exact div_pos (pos_of_mul_pos_right hp' hc.le) hd
  have hρim : |ρ.im| = (z/(1-z)).re := by
    change |(I*(k:ℂ)*(z/(1-z))).im| = _
    rw [show (I*(k:ℂ)*(z/(1-z))).im = k*(z/(1-z)).re by simp [Complex.mul_re,Complex.mul_im],abs_mul,abs_of_pos hp]
    have hk : |k| = 1 := by cases u <;> norm_num [k]
    rw [hk,one_mul]
  refine ⟨?_,?_⟩
  · rw [hri]; exact div_pos hzabs hd
  ·
    rw [hρim,hri,hr,← mul_div_assoc,← mul_div_assoc,← hpoly']
set_option maxHeartbeats 2000000 in
private theorem root_cap_graph_unique₄ {a b α : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {w v : ℂ}
    (hw : w ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1)
    (hv : v ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1) (he : w.re = v.re) : w = v := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hαπ⟩
  have eqn (z : ℂ) (hz : z ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1) :
      0 < z.im ∧ Real.cos α*(b-a)*z.im = Real.sin α*((z.re-a)*(b-z.re)-z.im^2) := by
    obtain ⟨hi,hline⟩ := (mem_halfPlaneBentArc_image_iff hab hα hαπ).mp hz
    have hne : (b:ℂ)-z ≠ 0 := by
      intro h
      have h' := congrArg Complex.im (sub_eq_zero.mp h)
      simp at h'
      linarith
    rw [branchRatio_re,branchRatio_im,← mul_div_assoc,← mul_div_assoc] at hline
    have hm := congrArg (fun q : ℝ => q * normSq ((b:ℂ)-z)) hline
    exact ⟨hi,by simpa only [div_mul_cancel₀ _ (Complex.normSq_pos.mpr hne).ne',mul_assoc] using hm⟩
  obtain ⟨hwi,hw'⟩ := eqn w hw
  obtain ⟨hvi,hv'⟩ := eqn v hv
  rw [he] at hw'
  apply Complex.ext he
  have hprod : (w.im-v.im)*(Real.sin α*(w.im+v.im)+Real.cos α*(b-a)) = 0 := by
    linear_combination hw' - hv'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by positivity))
set_option maxHeartbeats 2000000 in
private theorem root_cap_re_between₄ {a b α : ℝ} (hab : a < b)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {w : ℂ}
    (hw : w ∈ halfPlaneBentArc a b α '' Ioo (0:ℝ) 1) : a < w.re ∧ w.re < b := by
  obtain ⟨hi,hline⟩ := (mem_halfPlaneBentArc_image_iff hab hα hαπ).mp hw
  have hs := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hαπ⟩
  have hn : (b:ℂ)-w ≠ 0 := by
    intro h
    have hh := congrArg Complex.im (sub_eq_zero.mp h)
    simp at hh
    linarith
  rw [branchRatio_re,branchRatio_im,← mul_div_assoc,← mul_div_assoc] at hline
  have hm := congrArg (fun q : ℝ => q * normSq ((b:ℂ)-w)) hline
  have hh : Real.cos α*(b-a)*w.im = Real.sin α*((w.re-a)*(b-w.re)-w.im^2) := by
    simpa only [div_mul_cancel₀ _ (Complex.normSq_pos.mpr hn).ne',mul_assoc] using hm
  have hp : 0 < (w.re-a)*(b-w.re) := by
    have h' : 0 < Real.sin α*((w.re-a)*(b-w.re)-w.im^2) := by rw [← hh]; positivity
    have h'' := pos_of_mul_pos_right h' hs.le
    nlinarith [sq_nonneg w.im]
  rcases mul_pos_iff.mp hp with h|h
  · exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · linarith [h.1,h.2]
set_option maxHeartbeats 2000000 in
theorem root_cap_image_eq₄ {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {f : ℝ → ℂ} (hf : ContinuousOn f interval)
    (hend : (f 0 = (a:ℂ) ∧ f 1 = (b:ℂ)) ∨ (f 0 = (b:ℂ) ∧ f 1 = (a:ℂ)))
    (hsub : f '' Ioo (0:ℝ) 1 ⊆ halfPlaneBentArc a b α '' Ioo 0 1) :
    f '' Ioo (0:ℝ) 1 = halfPlaneBentArc a b α '' Ioo 0 1 := by
  apply Subset.antisymm hsub
  intro w hw
  have hbet := root_cap_re_between₄ hab hα hαπ hw
  have hcont := Complex.continuous_re.comp_continuousOn hf
  have honto : ∃ t ∈ interval, (f t).re = w.re := by
    rcases hend with h|h
    · exact intermediate_value_Icc zero_le_one hcont
        (show w.re ∈ Icc (f 0).re (f 1).re by simpa only [h.1,h.2,Complex.ofReal_re,Set.mem_Icc] using And.intro hbet.1.le hbet.2.le)
    · exact intermediate_value_Icc' zero_le_one hcont
        (show w.re ∈ Icc (f 1).re (f 0).re by simpa only [h.1,h.2,Complex.ofReal_re,Set.mem_Icc] using And.intro hbet.1.le hbet.2.le)
  obtain ⟨t,ht,he⟩ := honto
  have ht' : t ∈ Ioo (0:ℝ) 1 := by
    constructor
    · refine lt_of_le_of_ne ht.1 ?_
      intro h; subst t
      rcases hend with h|h
      · rw [h.1,Complex.ofReal_re] at he; linarith [hbet.1]
      · rw [h.1,Complex.ofReal_re] at he; linarith [hbet.2]
    · refine lt_of_le_of_ne ht.2 ?_
      intro h; subst t
      rcases hend with h|h
      · rw [h.2,Complex.ofReal_re] at he; linarith [hbet.2]
      · rw [h.2,Complex.ofReal_re] at he; linarith [hbet.1]
  exact ⟨t,ht',root_cap_graph_unique₄ hab hα hαπ (hsub ⟨t,ht',rfl⟩) hw he⟩
set_option maxHeartbeats 2000000 in
private theorem root_sorted_ray₄ {a b α : ℝ} (hab : a < b) (hα : 0 < α) (hαπ : α < Real.pi/2)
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
    · rw [h,(root_ratio_coords_inv₄ ρ).1,(root_ratio_coords_inv₄ ρ).2,abs_div,abs_neg,
        abs_of_nonneg (Complex.normSq_nonneg ρ),← mul_div_assoc,← mul_div_assoc,hline]
  rw [abs_of_pos hi] at hη
  exact (mem_halfPlaneBentArc_image_iff hab hα hαπ).mpr ⟨hw,hη⟩
set_option maxHeartbeats 2000000 in
theorem rootLens_edge_bent_image₄ {P : Set Plane} {x A B : Plane} {α t : ℝ} {D : ℝ≥0}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hR : 0 < clearance P x)
    (hA : A ∈ medialContacts P x) (hB : B ∈ medialContacts P x) (hAB : A ≠ B)
    (H : IsRootLensComponentFor P (Real.tan α/2) x A B D
      (fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I))
    (u : Bool) :
    let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I
    ∃ (q z w : ℂ) (a b : ℝ), q ≠ e₄.symm x ∧ z ≠ q ∧ w ≠ q ∧ a < b ∧
      bishopMobius (e₄.symm x) q z = (a:ℂ) ∧ bishopMobius (e₄.symm x) q w = (b:ℂ) ∧
      e₄ z ∈ frontier P ∧ e₄ w ∈ frontier P ∧ ‖q-e₄.symm x‖ = clearance P x ∧
      cutInterior (M ∘ rootLensArc (Real.tan α/2) u) =
        cutInterior (planeBentCrosscut (e₄.symm x) q a b α) := by
  intro M
  let X := e₄.symm x
  let A' := e₄.symm A
  let B' := e₄.symm B
  let c := Real.tan α/2
  let k : ℝ := if u then -1 else 1
  let r := t+k
  let q := bishopMobiusInverse X A' (r:ℂ)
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
  have hAq : A' ≠ q := (bishopMobiusInverse_ne_pole hAX (root_real_ne_negI₄ r)).symm
  have hJq : bishopMobius X A' q = (r:ℂ) := bishopMobius_bishopMobiusInverse hAX (root_real_ne_negI₄ r)
  have hqn : ‖q-X‖ = clearance P x := by
    have hh : (bishopMobius X A' q).im = 0 := by rw [hJq,Complex.ofReal_im]
    exact ((bishopMobius_im_eq_zero_iff hAq.symm).mp hh).trans hAn
  have hqX : q ≠ X := by intro h; rw [h,sub_self,norm_zero] at hqn; linarith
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
  have hBq : B' ≠ q := by
    intro h
    have he := bishopMobius_bishopMobiusInverse hAX (root_real_ne_negI₄ t)
    rw [← hBi,h,hJq] at he
    have hh := congrArg Complex.re he
    change r = t at hh
    cases u <;> norm_num [r,k] at hh <;> linarith
  have hJAim : (J A').im = 0 := (bishopMobius_im_eq_zero_iff hAq).mpr (hAn.trans hqn.symm)
  have hJBim : (J B').im = 0 := (bishopMobius_im_eq_zero_iff hBq).mpr (hBn.trans hqn.symm)
  let l := (J A').re
  let m := (J B').re
  have hJA : J A' = (l:ℂ) := Complex.ext rfl (by rw [hJAim,Complex.ofReal_im])
  have hJB : J B' = (m:ℂ) := Complex.ext rfl (by rw [hJBim,Complex.ofReal_im])
  have hlm : l ≠ m := by
    intro h
    have hh : J A' = J B' := by rw [hJA,hJB,h]
    have he := congrArg (bishopMobiusInverse X q) hh
    change bishopMobiusInverse X q (bishopMobius X q A') = bishopMobiusInverse X q (bishopMobius X q B') at he
    rw [bishopMobiusInverse_bishopMobius hqX hAq,bishopMobiusInverse_bishopMobius hqX hBq] at he
    exact hAB (e₄.symm.injective he)
  let a := min l m
  let b := max l m
  have hab : a < b := by
    rcases lt_or_gt_of_ne hlm with h|h
    · simpa [a,b,min_eq_left h.le,max_eq_right h.le] using h
    · simpa [a,b,min_eq_right h.le,max_eq_left h.le] using h
  have horder : (J A' = (a:ℂ) ∧ J B' = (b:ℂ)) ∨ (J A' = (b:ℂ) ∧ J B' = (a:ℂ)) := by
    rcases lt_or_gt_of_ne hlm with h|h
    · exact Or.inl ⟨by simpa [a,min_eq_left h.le] using hJA,by simpa [b,max_eq_right h.le] using hJB⟩
    · exact Or.inr ⟨by simpa [b,max_eq_left h.le] using hJA,by simpa [a,min_eq_right h.le] using hJB⟩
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
    have hratio := rootExplicit_ratio hAX hqX hAq hBq hBi (show q = bishopMobiusInverse X A' (r:ℂ) from rfl)
      (rootExplicit_den_ne t (ball_subset_closedBall hz)) hz1 (by rwa [← hg]) (by rwa [← hg])
    change (J (rootExplicitComplex X A' t z)-J A')/(J B'-J (rootExplicitComplex X A' t z)) = _ at hratio
    rw [← hg,show r-t = k by dsimp [r]; ring] at hratio
    let ρ := I*(k:ℂ)*(z/(1-z))
    have hρ := rootReference_rotated_ray₄ hα hαπ u hs
    change 0 < ρ.re ∧ Real.cos α * |ρ.im| = Real.sin α*ρ.re at hρ
    apply root_sorted_ray₄ hab hα hαπ him hρ.1 hρ.2
    change (J (g s)-(a:ℂ))/((b:ℂ)-J (g s)) = ρ ∨ _
    rcases horder with h|h
    · exact Or.inl (by rwa [h.1,h.2] at hratio)
    · apply Or.inr
      have he : (J (g s)-(b:ℂ))/((a:ℂ)-J (g s)) = ρ := by
        simpa only [h.1,h.2,ρ] using hratio
      rw [← he]
      exact root_ratio_reverse₄ (b:ℂ) (a:ℂ) (J (g s))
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
  rcases horder with h|h
  · refine ⟨q,A',B',a,b,hqX,hAq,hBq,hab,h.1,h.2,?_,?_,hqn,himage⟩
    · have hAA : e₄ A' = A := by dsimp only [A']; exact e₄.apply_symm_apply A
      rw [hAA]
      exact hA.1
    · have hBB : e₄ B' = B := by dsimp only [B']; exact e₄.apply_symm_apply B
      rw [hBB]
      exact hB.1
  · refine ⟨q,B',A',a,b,hqX,hBq,hAq,hab,h.2,h.1,?_,?_,hqn,himage⟩
    · have hBB : e₄ B' = B := by dsimp only [B']; exact e₄.apply_symm_apply B
      rw [hBB]
      exact hB.1
    · have hAA : e₄ A' = A := by dsimp only [A']; exact e₄.apply_symm_apply A
      rw [hAA]
      exact hA.1
set_option maxHeartbeats 2000000 in
theorem exists_normalized_rootLens_edge₄ {P : Set Plane} {x A B : Plane} {α t : ℝ} {D : ℝ≥0}
    (hα : 0 < α) (hαπ : α < Real.pi/2) (hR : 0 < clearance P x)
    (hA : A ∈ medialContacts P x) (hB : B ∈ medialContacts P x) (hAB : A ≠ B)
    (H : IsRootLensComponentFor P (Real.tan α/2) x A B D
      (fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I)) (u : Bool) :
    let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm x)) (e₄.symm A*I) t I
    ∃ σ : Curve, IsCrosscut P σ ∧ Nonempty (NormalizedCut P σ (Real.pi^2/(2*α)) (Real.sin α)) ∧
      cutInterior σ = cutInterior (M ∘ rootLensArc (Real.tan α/2) u) := by
  intro M
  obtain ⟨q,z,w,a,b,hq,hz,hw,hab,ha,hb,hzF,hwF,hn,he⟩ := rootLens_edge_bent_image₄ hα hαπ hR hA hB hAB H u
  have hD : ball (e₄ (e₄.symm x)) ‖q-e₄.symm x‖ ⊆ P := by
    rw [e₄.apply_symm_apply,hn]; exact ball_clearance_subset P x
  obtain ⟨σ,hσ,hnorm,him⟩ := exists_normalized_planeBentCrosscut hq hz hw hab hα hαπ ha hb hzF hwF hD
  exact ⟨σ,hσ,hnorm,him.trans he.symm⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopNormalizedRootFamily ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
theorem rootReplacement_remainder_eq₄ {P : Set Plane} {c : ℝ} {M : Plane → Plane}
    {σ : Bool → Curve} {A : Set Curve}
    (hσ : ∀ u, cutInterior (σ u) = cutInterior (M ∘ rootLensArc c u)) :
    remainder P (range σ ∪ A) = remainder P (rootLensCuts M c ∪ A) := by
  have hU : cutUnion (range σ ∪ A) = cutUnion (rootLensCuts M c ∪ A) := by
    ext w
    constructor
    · intro hw
      obtain ⟨γ,hγ,hwγ⟩ := mem_iUnion₂.mp hw
      rcases hγ with hγ|hγ
      · obtain ⟨u,rfl⟩ := hγ
        exact mem_iUnion₂.mpr ⟨M ∘ rootLensArc c u,Or.inl (mem_range_self u),by rwa [← hσ u]⟩
      · exact mem_iUnion₂.mpr ⟨γ,Or.inr hγ,hwγ⟩
    · intro hw
      obtain ⟨γ,hγ,hwγ⟩ := mem_iUnion₂.mp hw
      rcases hγ with hγ|hγ
      · obtain ⟨u,rfl⟩ := hγ
        exact mem_iUnion₂.mpr ⟨σ u,Or.inl (mem_range_self u),by rwa [hσ u]⟩
      · exact mem_iUnion₂.mpr ⟨γ,Or.inr hγ,hwγ⟩
  change P \ cutUnion (range σ ∪ A) = P \ cutUnion (rootLensCuts M c ∪ A)
  rw [hU]
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.normalized_root_family₄
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {A B : Plane} (hAB : A ≠ B)
    (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm T.root.val)) (e₄.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm T.root.val)) (e₄.symm A*I) t I
    ∃ σ : Bool → Curve,
      (∀ u, IsCrosscut P (σ u) ∧ Nonempty (NormalizedCut P (σ u) (Real.pi^2/(2*α)) (Real.sin α)) ∧
        cutInterior (σ u) = cutInterior (M ∘ rootLensArc c u)) ∧
      (range σ).Finite ∧
      (∀ γ ∈ range σ ∪ T.positiveCuts, IsCrosscut P γ ∧
        Nonempty (NormalizedCut P γ (Real.pi^2/(2*α)) (Real.sin α))) ∧
      (range σ ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
      LocallyFinite (fun γ : ↥(range σ ∪ T.positiveCuts) => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) ∧
      remainder P (range σ ∪ T.positiveCuts) = remainder P (rootLensCuts M c ∪ T.positiveCuts) ∧
      (∀ z ∈ M '' rootLens c,
        connectedComponentIn (remainder P (range σ ∪ T.positiveCuts)) z = M '' rootLens c) ∧
      ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0), 0 < L ∧ 0 < J ∧ LipschitzWith L F ∧
        LipschitzWith J F.symm ∧ L*J ≤ D ∧ F '' ball 0 1 = M '' rootLens c := by
  intro c M
  classical
  have hA : A ∈ medialContacts P T.root.val := by rw [hpair]; simp
  have hB : B ∈ medialContacts P T.root.val := by rw [hpair]; simp
  have hr := clearance_pos hp.1 hproper T.root.property.1
  have hex (u : Bool) := exists_normalized_rootLens_edge₄ hα hαπ hr hA hB hAB H u
  choose σ hσ hnorm him using hex
  have hfin : (range σ).Finite := finite_range _
  let S := T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap
  let K := M '' rootLens c ∪ cutUnion (rootLensCuts M c)
  have hav : ∀ γ ∈ T.positiveCuts, Disjoint K (cutInterior γ) :=
    S.avoid_positiveCuts K (fun y hy => T.first_root_protection₃ hlo hhi hα hαπ hgap hAB hpair H y hy)
  have hR : ∀ γ ∈ range σ, ∀ η ∈ T.positiveCuts, Disjoint (cutInterior γ) (cutInterior η) := by
    rintro γ ⟨u,rfl⟩ η hη
    rw [him u]
    apply (hav η hη).mono_left
    intro w hw
    exact Or.inr (mem_iUnion₂.mpr ⟨M ∘ rootLensArc c u,mem_range_self u,hw⟩)
  have hroot : (range σ).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
    intro γ hγ η hη hne
    obtain ⟨u,rfl⟩ := hγ
    obtain ⟨v,rfl⟩ := hη
    rw [him u,him v]
    cases u <;> cases v
    · exact (hne rfl).elim
    · exact H.2.1.symm
    · exact H.2.1
    · exact (hne rfl).elim
  have hdis : (range σ ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) := by
    intro γ hγ η hη hne
    rcases hγ with hγ|hγ <;> rcases hη with hη|hη
    · exact hroot hγ hη hne
    · exact hR γ hγ η hη
    · exact (hR η hη γ hγ).symm
    · exact S.pairwise_positive hγ hη hne
  have he := rootReplacement_remainder_eq₄ (P := P) (A := T.positiveCuts) (M := M) (c := c) him
  have hcomp := (T.rootLens_all_levels₃ hlo hhi hα hαπ hgap hAB hpair H).2
  refine ⟨σ,fun u => ⟨hσ u,hnorm u,him u⟩,hfin,?_,hdis,T.locallyFinite_add_root (range σ) hfin,he,?_,?_⟩
  · intro γ hγ
    rcases hγ with hγ|hγ
    · obtain ⟨u,rfl⟩ := hγ
      exact ⟨hσ u,hnorm u⟩
    · exact T.positiveCuts_spec hγ
  · intro z hz
    rw [he]
    exact hcomp z hz
  · exact H.2.2.2.2.2
set_option maxHeartbeats 2000000 in
theorem exists_normalized_compatible_root_family₄ {α : ℝ}
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    ∃ D : ℝ≥0, 0 < D ∧ ∀ {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi : ℝ}
      (T : RegularMedialStoppingTree hp hproper lo hi α)
      (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hgap : hi ≤ Real.sin α),
      ∃ A B : Plane, A ≠ B ∧ medialContacts P T.root.val = {A,B} ∧ ∃ t : ℝ,
      let c := Real.tan α/2
      let M := fractionalLinearPlane (e₄.symm A*t-2*I*(e₄.symm A-e₄.symm T.root.val)) (e₄.symm A*I) t I
      IsRootLensComponentFor P c T.root.val A B D M ∧ ∃ σ : Bool → Curve,
        (∀ u, IsCrosscut P (σ u) ∧ Nonempty (NormalizedCut P (σ u) (Real.pi^2/(2*α)) (Real.sin α)) ∧
          cutInterior (σ u) = cutInterior (M ∘ rootLensArc c u)) ∧
        (range σ).Finite ∧
        (∀ γ ∈ range σ ∪ T.positiveCuts, IsCrosscut P γ ∧
          Nonempty (NormalizedCut P γ (Real.pi^2/(2*α)) (Real.sin α))) ∧
        (range σ ∪ T.positiveCuts).Pairwise (fun γ η => Disjoint (cutInterior γ) (cutInterior η)) ∧
        LocallyFinite (fun γ : ↥(range σ ∪ T.positiveCuts) => (Subtype.val : P → Plane) ⁻¹' cutInterior γ.val) ∧
        remainder P (range σ ∪ T.positiveCuts) = remainder P (rootLensCuts M c ∪ T.positiveCuts) ∧
        (∀ z ∈ M '' rootLens c,
          connectedComponentIn (remainder P (range σ ∪ T.positiveCuts)) z = M '' rootLens c) ∧
        ∃ (F : Plane ≃ₜ Plane) (L J : ℝ≥0), 0 < L ∧ 0 < J ∧ LipschitzWith L F ∧
          LipschitzWith J F.symm ∧ L*J ≤ D ∧ F '' ball 0 1 = M '' rootLens c := by
  obtain ⟨D,hD,hroot⟩ := exists_compatible_rootLens₃ hα hαπ
  refine ⟨D,hD,?_⟩
  intro P hp hproper lo hi T hlo hhi hgap
  obtain ⟨A,B,hAB,hpair,t,H,_,_⟩ := hroot T hlo hhi hgap
  exact ⟨A,B,hAB,hpair,t,H,T.normalized_root_family₄ hlo hhi hα hαπ hgap hAB hpair H⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopUniformChildCap ===
section
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
theorem visible_descendant_uniform_cap₅ {P : Set OMA.S_mo_510489.Plane}
    (hp : JordanPolygon P) {x y s : OMA.S_mo_510489.Plane} (hx : x ∈ medialAxis P)
    (hy : y ∈ medialAxis P \ {x}) (hproper : P ≠ univ) (hs : s ∈ sphere x (clearance P x))
    (hsN : s ∉ closure (medialNearArc hp hx hy hproper))
    (hsafe : s ∉ closedBall y (clearance P y)) {α ε η : ℝ}
    (hε : 0 < ε) (hεα : ε < α) (hη : 0 < η) (hηε : η < ε) (hαπ : α < Real.pi/2) :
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
        0 < orientedTopBarrier a b (α-η) (M (τ t)) := by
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
    obtain ⟨l,u,β,hlu,hβ,hβgap,hβα,hc,hr'⟩ := upward_chord_cap_crossing_angle hr hδ hε hεα hαπ
      hε' (show γ = α-δ from rfl) hrad hA hB hC (hsphere t ht) hvis
    obtain ⟨hal,hub,hvisArc⟩ := visible_descendant_circle_in_top_interval hp hx hy hproper
      hs hsN hsafe hβ hβα hαπ m hm θ hθ hgap τ l u hlu hτ hball
      (hc.symm ▸ hr'.symm ▸ hsphere') t ht hvis
    obtain ⟨j,hj,he⟩ := hvisArc
    change halfPlaneBentArc l u β j = M (τ t) at he
    rw [← he]
    exact orientedTopBarrier_pos_of_smaller_arc hal hlu hub hβ
      (show β < α-η by linarith) (show α-η < Real.pi/2 by linarith) hj
  · obtain ⟨_,⟨j,hj,rfl⟩,he⟩ := hcap ht
    exfalso
    apply hvis.not_ge
    change c + exp ((φ:ℂ)*I)*conj (halfPlaneBentArc (-h) h γ j) = M (τ t) at he
    rw [← he]
    exact downward_chord_cap_below hh hcos hγ hγπ hA hB hj
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.child_visible_below_uniform_cap₅
    {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo)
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
        ∀ w ∈ cutInterior τ, 0 < (M w).im → 0 < orientedTopBarrier a b (α-η) (M w) := by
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
  have hηε : η < ε := by
    apply hηlo.trans_lt
    exact Real.arcsin_lt_arcsin (by linarith) (T.threshold_bounds x).1 (by linarith [hθ₁,Real.sin_le_one α])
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
    have H := visible_descendant_uniform_cap₅ hp x.property y.property hproper hs
      (hQ.notMem_closed_nearArc hp x.property hproper y)
      (hQ.2 y (mem_connectedComponentIn y.property)) hε hεα hη hηε hαπ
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

-- === MOD: Mo510489.BishopProtectedCrescent ===
section
namespace Mo510489
open Set Metric Complex
open OMA.S_mo_510489
noncomputable section
private noncomputable abbrev e₅ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
public def topGuard₅ (P : Set Plane) (x s : Plane) (a b β : ℝ) : Set Plane :=
  {w | w ∈ ball x (clearance P x) ∧ orientedTopBarrier a b β (signedSupportChart x s w) ≤ 0}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.branch_uniform_guard₅
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo)
    (hηα : η < α) (X : medialAxis P) (y : T.StopNode)
    (hyc : y.val ∈ T.child X.val) (hya : y ∈ activeStopCenters P T.child T.root.val) :
    let hstep := ((T.child_spec X).2.1 y.val hyc).1
    let Y : ↥(medialAxis P \ {X.val}) := ⟨y.val,hstep.1⟩
    let s := T.pole X (medialBranchOf Y)
    ∀ m ∈ sphere (e₅.symm X.val) (clearance P X.val), ∀ θ ∈ Ioo 0 Real.pi,
      let f := supportCircleRotation (e₅.symm X.val) m
      let a := (bishopMobius (e₅.symm X.val) (e₅.symm s) (f (-θ))).re
      let b := (bishopMobius (e₅.symm X.val) (e₅.symm s) (f θ)).re
      e₅.symm '' medialNearArc hp X.property Y.property hproper = f '' Ioo (-θ) θ →
      a < b →
      Disjoint (topGuard₅ P X.val s a b (α-η)) (T.actualSide₃ hα hαπ y) ∧
      ∀ τ ∈ T.cuts y, Disjoint (topGuard₅ P X.val s a b (α-η)) (cutInterior τ) := by
  intro hstep Y s m hm θ hθ f a b hnear hab
  let K := topGuard₅ P X.val s a b (α-η)
  let N := T.activeSignedNode₃ hα hαπ hya
  let Cside := N.chart.toOpenCutSide hα hαπ
  have hs := T.pole_spec X (medialBranchOf Y)
  have hsafe := hs.2 Y (mem_connectedComponentIn Y.property)
  have hr := clearance_pos hp.1 hproper X.property.1
  have hsp := N.chart.parent_pole_other_of_steps (hx := X.property) T.root.property hstep N.outward hs.1 hsafe hα hαπ
  have hτball := ((T.cuts_spec y).1.2.2.1 N.σ N.σmem).2.2.2.2
  have hchildF : ∀ w ∈ cutInterior N.σ, w ∈ ball X.val (clearance P X.val) →
      0 < orientedTopBarrier a b (α-η) (signedSupportChart X.val s w) := by
    intro w hw hb
    exact T.child_visible_below_uniform_cap₅ hlo hhi hα hαπ hgap hη hηlo X Y hyc m hm θ hθ hnear N.σ N.σmem w hw
      (chart_ball_im₂ hs.1.1 hb)
  have hprotect : Disjoint K Cside.outward ∧ Disjoint K (cutInterior N.σ) :=
    Cside.protected_of_pole_access (K := K) hsp (by
      intro w hw
      obtain ⟨hwb,hFw⟩ := hw
      obtain ⟨C,hC,hwC,hsC,hsub⟩ := signedPhysicalPoleAccess hr hs.1.1 hwb hab
        (show 0 < α-η by linarith) (show α-η < Real.pi/2 by linarith) hFw
      refine ⟨C,hC,hwC,hsC,?_⟩
      intro v hv
      rcases hsub hv with rfl|⟨hvb,hFv⟩
      · exact ⟨hs.1.2,fun h => hsafe (ball_subset_closedBall (hτball h))⟩
      · exact ⟨ball_clearance_subset P X.val hvb,fun h => (hchildF v h hvb).not_ge hFv⟩)
  refine ⟨?_,?_⟩
  · rw [T.actualSide_active₃ hα hαπ hya]
    exact hprotect.1
  · intro τ hτ
    obtain ⟨σ,_,huniq⟩ := T.unique_cut_at_active hya
    rw [(huniq τ hτ).trans (huniq N.σ N.σmem).symm]
    exact hprotect.2
set_option maxHeartbeats 2000000 in
theorem ActiveSignedNode₃.uniform_guard₅ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x)
    (hx : x ∈ activeStopCenters P T.child T.root.val)
    (hya : y ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α) :
    let K := topGuard₅ P x.val A.chart.pole A.chart.a A.chart.b (α-η)
    Disjoint K (T.actualSide₃ hα hαπ y) ∧ ∀ τ ∈ T.cuts y, Disjoint K (cutInterior τ) := by
  intro K
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hstep := ((T.child_spec X).2.1 y.val hxy).1
  let Y : ↥(medialAxis P \ {x.val}) := ⟨y.val,hstep.1⟩
  obtain ⟨p,q,_,hpq⟩ := T.active_pair₃ hx
  have hbranch := hp.outward_branch_unique₃ hproper x.property.1
    ⟨T.root.property,Ne.symm x.property.2⟩ A.outward hstep ⟨p,q,hpq⟩
  have hBeq : medialBranchOf A.z = medialBranchOf Y := by
    apply Subtype.ext
    change connectedComponentIn (medialAxis P \ {x.val}) A.z.val =
      connectedComponentIn (medialAxis P \ {x.val}) y.val
    first | exact connectedComponentIn_eq hbranch | exact (connectedComponentIn_eq hbranch).symm
  let s := T.pole X (medialBranchOf Y)
  have hsEq : A.chart.pole = s := by rw [A.pole_eq,hBeq]
  have hs := T.pole_spec X (medialBranchOf Y)
  obtain ⟨m,hm,δ,hδ,hN,hL,hU,hcut⟩ := T.active_top_cut hα hαπ hx Y hstep
  obtain ⟨hab,_,hcontacts⟩ := rotatedGap_exact_images₃ hp hproper X.property Y.property hs.1
    (hs.notMem_closed_nearArc hp X.property hproper Y) ⟨p,q,hpq⟩ hm hδ hN hL hU
  have he := A.chart.contact_image
  rw [hsEq] at he
  obtain ⟨ha,hb⟩ := ordered_real_pair_eq₃ A.chart.ab hab (he.symm.trans hcontacts)
  dsimp only [K]
  rw [hsEq,ha,hb]
  exact T.branch_uniform_guard₅ hlo hhi hα hαπ hgap hη hηlo hηα X y hxy hya m hm δ hδ hN hab
end
end Mo510489
end

-- === MOD: Mo510489.BishopStopShell ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {σ : Curve} {ι : Type*} {τ : ι → Curve}
set_option maxHeartbeats 1000000 in
public def OpenCutSide₂.shell₅ (A : OpenCutSide₂ P σ) (B : ∀ i, OpenCutSide₂ P (τ i)) : Set Plane :=
  A.outward \ ⋃ i, ((B i).outward ∪ cutInterior (τ i))
set_option maxHeartbeats 1000000 in
theorem OpenCutSide₂.shell_eq_inter₅ (A : OpenCutSide₂ P σ) (B : ∀ i, OpenCutSide₂ P (τ i)) :
    A.shell₅ B = A.outward ∩ ⋂ i, (B i).other := by
  ext w
  simp only [OpenCutSide₂.shell₅,mem_sdiff,mem_iUnion,mem_union,mem_inter_iff,mem_iInter]
  constructor
  · rintro ⟨hw,hn⟩
    have hwP : w ∈ P \ cutInterior σ := A.partition ▸ Or.inl hw
    refine ⟨hw,fun i => ?_⟩
    have hnc : w ∉ cutInterior (τ i) := fun h => hn ⟨i,Or.inr h⟩
    have hpart : w ∈ (B i).outward ∪ (B i).other := by rw [(B i).partition]; exact ⟨hwP.1,hnc⟩
    exact hpart.elim (fun h => (hn ⟨i,Or.inl h⟩).elim) id
  · rintro ⟨hw,hall⟩
    refine ⟨hw,?_⟩
    rintro ⟨i,hi⟩
    have hv := hall i
    have hp : w ∈ P \ cutInterior (τ i) := (B i).partition ▸ Or.inr hv
    exact hi.elim (fun h => disjoint_left.mp (B i).separated h hv) hp.2
set_option maxHeartbeats 1000000 in
theorem OpenCutSide₂.component_subset_shell₅ (A : OpenCutSide₂ P σ)
    (B : ∀ i, OpenCutSide₂ P (τ i)) {R : Set Plane} {p : Plane}
    (hR : R ⊆ P \ cutInterior σ) (hRi : ∀ i, R ⊆ P \ cutInterior (τ i))
    (hpR : p ∈ R) (hpS : p ∈ A.shell₅ B) : connectedComponentIn R p ⊆ A.shell₅ B := by
  rw [A.shell_eq_inter₅ B] at hpS ⊢
  let C := connectedComponentIn R p
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hpC : p ∈ C := mem_connectedComponentIn hpR
  have hCR : C ⊆ R := connectedComponentIn_subset _ _
  have hA := preconnected_subset_of_open_partition₂ hC A.outward_open A.other_open
    A.separated A.partition (hCR.trans hR) ⟨p,hpC,hpS.1⟩
  intro w hw
  refine ⟨hA hw,mem_iInter.mpr fun i => ?_⟩
  exact preconnected_subset_of_open_partition₂ hC (B i).other_open (B i).outward_open
    (B i).separated.symm ((union_comm _ _).trans (B i).partition) (hCR.trans (hRi i))
      ⟨p,hpC,mem_iInter.mp hpS.2 i⟩ hw
set_option maxHeartbeats 1000000 in
theorem OpenCutSide₂.component_eq_restricted_shell₅ (A : OpenCutSide₂ P σ)
    (B : ∀ i, OpenCutSide₂ P (τ i)) {R : Set Plane} {p : Plane}
    (hR : R ⊆ P \ cutInterior σ) (hRi : ∀ i, R ⊆ P \ cutInterior (τ i))
    (hpR : p ∈ R) (hpS : p ∈ A.shell₅ B) :
    connectedComponentIn R p = connectedComponentIn (R ∩ A.shell₅ B) p := by
  apply subset_antisymm _ (connectedComponentIn_mono p inter_subset_left)
  have hsub := A.component_subset_shell₅ B hR hRi hpR hpS
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hpR) (fun _ hw => ⟨connectedComponentIn_subset _ _ hw,hsub hw⟩)
set_option maxHeartbeats 1000000 in
theorem OpenCutSide₂.component_eq_shell₅ (A : OpenCutSide₂ P σ)
    (B : ∀ i, OpenCutSide₂ P (τ i)) {R : Set Plane} {p : Plane}
    (hR : R ⊆ P \ cutInterior σ) (hRi : ∀ i, R ⊆ P \ cutInterior (τ i))
    (hSR : A.shell₅ B ⊆ R) (hS : IsPreconnected (A.shell₅ B)) (hpS : p ∈ A.shell₅ B) :
    connectedComponentIn R p = A.shell₅ B :=
  subset_antisymm (A.component_subset_shell₅ B hR hRi (hSR hpS) hpS)
    (hS.subset_connectedComponentIn hpS hSR)
variable {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 1000000 in
theorem medialStopLevel_from_member₅ (child : Plane → Set Plane) {r x : Plane} {n : ℕ}
    (hx : x ∈ medialStopLevel child r n) : ∀ k,
    medialStopLevel child x k ⊆ medialStopLevel child r (n+k) := by
  intro k
  induction k with
  | zero =>
    intro z hz
    have he : z = x := by simpa [medialStopLevel] using hz
    simpa [he] using hx
  | succ k ih =>
    intro z hz
    obtain ⟨v,hv,hzv⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨v,ih hv,hzv⟩
set_option maxHeartbeats 1000000 in
theorem RegularMedialStoppingTree.child_active₅
    (T : RegularMedialStoppingTree hp hproper lo hi α) {x y : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val) :
    y ∈ activeStopCenters P T.child T.root.val := by
  obtain ⟨n,hn⟩ := hx
  exact ⟨n+1,mem_iUnion₂.mpr ⟨x.val,hn,hxy⟩⟩
set_option maxHeartbeats 1000000 in
theorem StopSideCertificate.avoid_descendants₅
    {T : RegularMedialStoppingTree hp hproper lo hi α} (S : StopSideCertificate T)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) {K : Set Plane}
    (hfirst : ∀ y : T.StopNode, y.val ∈ T.child x.val →
      Disjoint K (S.side y) ∧ ∀ τ ∈ T.cuts y, Disjoint K (cutInterior τ)) :
    ∀ k : ℕ, ∀ y : T.StopNode, y.val ∈ medialStopLevel T.child x.val (k+1) →
      Disjoint K (S.side y) ∧ ∀ τ ∈ T.cuts y, Disjoint K (cutInterior τ) := by
  obtain ⟨n,hn⟩ := hx
  have hlevel (k : ℕ) {z : Plane} (hz : z ∈ medialStopLevel T.child x.val (k+1)) :
      z ∈ medialStopLevel T.child T.root.val (n+k+1+1) := by
    have h := medialStopLevel_from_member₅ T.child hn (k+1) hz
    rwa [show n+1+(k+1) = n+k+1+1 by omega] at h
  intro k
  induction k with
  | zero =>
    intro y hy
    exact hfirst y (by simpa only [Nat.zero_add, medialStopLevel_one₃] using hy)
  | succ k ih =>
    intro y hy
    obtain ⟨v,hv,hvy⟩ := mem_iUnion₂.mp hy
    have hv' := hlevel k hv
    let z : T.StopNode := ⟨v,T.positive_level_mem_punctured hv'⟩
    have hza : z ∈ activeStopCenters P T.child T.root.val := ⟨n+k+1,hv'⟩
    have hya := T.child_active₅ hza (show y.val ∈ T.child z.val from hvy)
    obtain ⟨hside,_⟩ := ih z hv
    exact ⟨hside.mono_right (S.nested z hza y hya hvy),
      fun τ hτ => hside.mono_right (S.next z hza y hya hvy τ hτ)⟩
set_option maxHeartbeats 1000000 in
theorem RegularMedialStoppingTree.uniform_guard_descendants₅
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let K := topGuard₅ P x.val A.chart.pole A.chart.a A.chart.b (α-η)
    ∀ k : ℕ, ∀ y : T.StopNode, y.val ∈ medialStopLevel T.child x.val (k+1) →
      Disjoint K (T.actualSide₃ hα hαπ y) ∧ ∀ τ ∈ T.cuts y, Disjoint K (cutInterior τ) := by
  intro A K
  let S := T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap
  apply S.avoid_descendants₅ hx
  intro y hxy
  exact A.uniform_guard₅ hx (T.child_active₅ hx hxy) hxy hlo hhi hα hαπ hgap hη hηlo hηα
end
end Mo510489
end

-- === MOD: Mo510489.BishopQuantitativeShell ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
public def capAngleParameter₅ (θ : ℝ) : ℝ := (Real.cos θ / Real.sin θ)/2
set_option maxHeartbeats 2000000 in
theorem capAngleParameter_pos₅ {θ : ℝ} (hθ : 0 < θ) (hθπ : θ < Real.pi/2) :
    0 < capAngleParameter₅ θ := by
  unfold capAngleParameter₅
  exact div_pos (div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθπ⟩)
    (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos]))) (by norm_num)
set_option maxHeartbeats 2000000 in
theorem capAngleParameter_lt₅ {θ β : ℝ} (hβ : 0 < β) (hβα : β < θ) (hθπ : θ < Real.pi/2) :
    capAngleParameter₅ θ < capAngleParameter₅ β := by
  have hθ := hβ.trans hβα
  have hsθ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hsβ := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith [Real.pi_pos])
  have hcot : Real.cos θ/Real.sin θ < Real.cos β/Real.sin β := by
    apply (div_lt_div_iff₀ hsθ hsβ).mpr
    have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hβα) (show θ-β < Real.pi by linarith [Real.pi_pos])
    rw [Real.sin_sub] at h
    linarith
  unfold capAngleParameter₅
  linarith
set_option maxHeartbeats 2000000 in
theorem normalized_barrier_eq₅ (a b θ u v : ℝ) :
    orientedTopBarrier a b θ ⟨a+(b-a)*u,(b-a)*v⟩ =
      (b-a)^2*(u*(1-u)-v^2-2*capAngleParameter₅ θ*v) := by
  unfold orientedTopBarrier capAngleParameter₅
  change (a+(b-a)*u-a)*(b-(a+(b-a)*u))-((b-a)*v)^2-(b-a)*(Real.cos θ/Real.sin θ)*((b-a)*v) = _
  ring
set_option maxHeartbeats 2000000 in
theorem capHeight_nonneg₅ {c u : ℝ} (hc : 0 < c) (hu : u ∈ interval) : 0 ≤ circularCapHeight c u := by
  have h : c^2 ≤ c^2+u*(1-u) := le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq hc.le] at hh
  exact sub_nonneg.mpr hh
set_option maxHeartbeats 2000000 in
theorem capHeight_sign₅ {c u v : ℝ} (hc : 0 < c) (hu : u ∈ interval) (hv : 0 ≤ v) :
    (0 < u*(1-u)-v^2-2*c*v ↔ v < circularCapHeight c u) ∧
    (u*(1-u)-v^2-2*c*v ≤ 0 ↔ circularCapHeight c u ≤ v) := by
  let H := circularCapHeight c u
  have hH : 0 ≤ H := capHeight_nonneg₅ hc hu
  have he : u*(1-u) = H^2+2*c*H := by
    have h := circularCapHeight_circle hu c
    change (u-1/2)^2+(H+c)^2=c^2+1/4 at h
    nlinarith
  have hf : u*(1-u)-v^2-2*c*v = (H-v)*(H+v+2*c) := by rw [he]; ring
  have hpos : 0 < H+v+2*c := by linarith
  change (0 < u*(1-u)-v^2-2*c*v ↔ v < H) ∧ (u*(1-u)-v^2-2*c*v ≤ 0 ↔ H ≤ v)
  rw [hf]
  constructor
  · constructor
    · intro h; by_contra! hn; exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hpos.le)) h
    · intro h; exact mul_pos (sub_pos.mpr h) hpos
  · constructor
    · intro h; by_contra! hn; exact h.not_gt (mul_pos (sub_pos.mpr hn) hpos)
    · intro h; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hpos.le
set_option maxHeartbeats 2000000 in
theorem fixed_cap_width₅ {θ η : ℝ} (hη : 0 < η) (hηθ : η < θ) (hθπ : θ < Real.pi/2) :
    let c := capAngleParameter₅ θ
    let d := capAngleParameter₅ (θ-η)
    let q := (d-c)/(2*(2*d+1)^2)
    0 < q ∧ ∀ u ∈ interval, q*tentWidth u ≤ circularCapHeight c u-circularCapHeight d u := by
  intro c d q
  have hc : 0 < c := capAngleParameter_pos₅ (by linarith) hθπ
  have hcd : c < d := capAngleParameter_lt₅ (by linarith) (by linarith) hθπ
  have hd := hc.trans hcd
  refine ⟨?_,fun u hu => circularCapHeight_sub_lower hc hcd hu⟩
  dsimp only [q]
  exact div_pos (sub_pos.mpr hcd) (by positivity)
set_option maxHeartbeats 2000000 in
public def RegularMedialStoppingTree.shell₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) : Set Plane :=
  let A := T.activeSignedNode₃ hα hαπ hx
  (A.chart.toOpenCutSide hα hαπ).shell₅ (fun y : {y : T.StopNode // y.val ∈ T.child x.val} =>
    (T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)).chart.toOpenCutSide hα hαπ)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.guard_mem_shell₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    ∀ w ∈ topGuard₅ P x.val A.chart.pole A.chart.a A.chart.b (α-η),
      0 < orientedTopBarrier A.chart.a A.chart.b α (signedSupportChart x.val A.chart.pole w) →
      w ∈ T.shell₅ hα hαπ hx := by
  intro A w hw hF
  change w ∈ (A.chart.toOpenCutSide hα hαπ).outward \ ⋃ y : {y : T.StopNode // y.val ∈ T.child x.val},
    ((T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)).chart.toOpenCutSide hα hαπ).outward ∪
      cutInterior (T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)).σ
  refine ⟨?_,?_⟩
  · change w ∈ actualSignedOutward P x.val A.z.val A.chart.pole A.chart.a A.chart.b α
    refine Or.inl ⟨⟨ball_clearance_subset P x.val hw.1,hw.1⟩,?_⟩
    change 0 < signedSupportPolynomial x.val A.chart.pole A.chart.a A.chart.b α w
    rw [chart_ball_polynomial₂ A.chart.pole_mem.1 hw.1]
    have hn : e₅.symm w-e₅.symm A.chart.pole ≠ 0 := by
      intro h
      have h' := e₅.symm.injective (sub_eq_zero.mp h)
      exact (mem_ball.mp hw.1).ne (h'.symm ▸ mem_sphere.mp A.chart.pole_mem.1)
    exact mul_pos (Complex.normSq_pos.mpr hn) hF
  · intro h
    obtain ⟨y,hy⟩ := mem_iUnion.mp h
    have hya := T.child_active₅ hx y.property
    let B := T.activeSignedNode₃ hα hαπ hya
    have H := A.uniform_guard₅ hx hya y.property hlo hhi hα hαπ hgap hη hηlo hηα
    change w ∈ (B.chart.toOpenCutSide hα hαπ).outward ∪ cutInterior B.σ at hy
    rcases hy with hy|hy
    · apply disjoint_left.mp H.1 hw
      rw [T.actualSide_active₃ hα hαπ hya]
      exact hy
    · exact disjoint_left.mp (H.2 B.σ B.σmem) hw hy
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.two_cap_band_in_shell₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hgap : hi ≤ Real.sin α) {η : ℝ} (hη : 0 < η) (hηlo : η ≤ Real.arcsin lo) (hηα : η < α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let a := A.chart.a
    let b := A.chart.b
    ∀ u ∈ Ioo (0:ℝ) 1, ∀ v : ℝ,
      circularCapHeight (capAngleParameter₅ (α-η)) u < v →
      v < circularCapHeight (capAngleParameter₅ α) u →
      ∃ w ∈ T.shell₅ hα hαπ hx,
        signedSupportChart x.val A.chart.pole w = ⟨a+(b-a)*u,(b-a)*v⟩ := by
  intro A a b u hu v hv₁ hv₂
  have hc := capAngleParameter_pos₅ hα hαπ
  have hd := capAngleParameter_pos₅ (show 0 < α-η by linarith) (show α-η < Real.pi/2 by linarith)
  have hu' : u ∈ interval := ⟨hu.1.le,hu.2.le⟩
  have hv : 0 < v := (capHeight_nonneg₅ hd hu').trans_lt hv₁
  let z : ℂ := ⟨a+(b-a)*u,(b-a)*v⟩
  have hab : a < b := A.chart.ab
  have hz : 0 < z.im := mul_pos (sub_pos.mpr hab) hv
  have hr := clearance_pos hp.1 hproper x.property.1.1
  have hq := chart_pole_ne_center₂ hr A.chart.pole_mem.1
  have him := bishopMobius_image_ball hq
  have hzmem : z ∈ bishopMobius (e₅.symm x.val) (e₅.symm A.chart.pole) ''
    ball (e₅.symm x.val) ‖e₅.symm A.chart.pole-e₅.symm x.val‖ := by rw [him]; exact hz
  obtain ⟨w,hw,he⟩ := hzmem
  have hwb : e₅ w ∈ ball x.val (clearance P x.val) := by
    have h := mem_ball.mp hw
    rw [chart_norm_radius₂ A.chart.pole_mem.1] at h
    apply mem_ball.mpr
    calc
      dist (e₅ w) x.val = dist (e₅ w) (e₅ (e₅.symm x.val)) := by rw [e₅.apply_symm_apply]
      _ = dist w (e₅.symm x.val) := e₅.isometry.dist_eq _ _
      _ < clearance P x.val := h
  have hJ : signedSupportChart x.val A.chart.pole (e₅ w) = z := by
    unfold signedSupportChart
    rw [e₅.symm_apply_apply]
    exact he
  have hgap₁ := (capHeight_sign₅ hd hu' hv.le).2.mpr hv₁.le
  have hgap₂ := (capHeight_sign₅ hc hu' hv.le).1.mpr hv₂
  refine ⟨e₅ w,T.guard_mem_shell₅ hlo hhi hα hαπ hgap hη hηlo hηα hx _ ⟨hwb,?_⟩ ?_,hJ⟩
  · rw [hJ]
    dsimp only [z]
    rw [normalized_barrier_eq₅]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (b-a)) hgap₁
  · rw [hJ]
    dsimp only [z]
    rw [normalized_barrier_eq₅]
    exact mul_pos (pow_pos (sub_pos.mpr hab) 2) hgap₂
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.component_subset_actual_shell₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) {R : Set Plane}
    (hR : ∀ γ ∈ T.positiveCuts, R ⊆ P \ cutInterior γ)
    {p : Plane} (hpR : p ∈ R) (hpS : p ∈ T.shell₅ hα hαπ hx) :
    connectedComponentIn R p ⊆ T.shell₅ hα hαπ hx := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let B (y : {y : T.StopNode // y.val ∈ T.child x.val}) := T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)
  exact (A.chart.toOpenCutSide hα hαπ).component_subset_shell₅
    (fun y => (B y).chart.toOpenCutSide hα hαπ)
    (hR A.σ (mem_iUnion₂.mpr ⟨x,hx,A.σmem⟩))
    (fun y => hR (B y).σ (mem_iUnion₂.mpr ⟨y.val,T.child_active₅ hx y.property,(B y).σmem⟩)) hpR hpS
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.component_eq_remainder_shell₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) (Rroot : Set Curve)
    {p : Plane} (hpR : p ∈ remainder P (Rroot ∪ T.positiveCuts))
    (hpS : p ∈ T.shell₅ hα hαπ hx) :
    connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts)) p =
      connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts) ∩ T.shell₅ hα hαπ hx) p := by
  let R := remainder P (Rroot ∪ T.positiveCuts)
  have hR (γ : Curve) (hγ : γ ∈ T.positiveCuts) : R ⊆ P \ cutInterior γ := by
    intro w hw
    exact ⟨hw.1,fun h => hw.2 (mem_iUnion₂.mpr ⟨γ,Or.inr hγ,h⟩)⟩
  have hsub := T.component_subset_actual_shell₅ hα hαπ hx hR hpR hpS
  apply subset_antisymm _ (connectedComponentIn_mono p inter_subset_left)
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hpR) (fun _ hw => ⟨connectedComponentIn_subset _ _ hw,hsub hw⟩)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_eq_actual_sides₅ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) :
    T.shell₅ hα hαπ hx = T.actualSide₃ hα hαπ x \ ⋃ y : {y : T.StopNode // y.val ∈ T.child x.val},
      (T.actualSide₃ hα hαπ y.val ∪ cutUnion (T.cuts y.val)) := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let I := {y : T.StopNode // y.val ∈ T.child x.val}
  let B (y : I) := T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)
  have hcuts (y : I) : cutUnion (T.cuts y.val) = cutInterior (B y).σ := by
    obtain ⟨σ,_,huniq⟩ := T.unique_cut_at_active (T.child_active₅ hx y.property)
    ext w
    constructor
    · intro hw
      obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hw
      rwa [(huniq τ hτ).trans (huniq (B y).σ (B y).σmem).symm] at hwτ
    · intro hw
      exact mem_iUnion₂.mpr ⟨(B y).σ,(B y).σmem,hw⟩
  rw [T.actualSide_active₃ hα hαπ hx]
  change (A.chart.toOpenCutSide hα hαπ).outward \ ⋃ y : I,
    ((B y).chart.toOpenCutSide hα hαπ).outward ∪ cutInterior (B y).σ = _
  have he (y : I) : T.actualSide₃ hα hαπ y.val ∪ cutUnion (T.cuts y.val) =
      ((B y).chart.toOpenCutSide hα hαπ).outward ∪ cutInterior (B y).σ := by
    rw [T.actualSide_active₃ hα hαπ (T.child_active₅ hx y.property),hcuts y]
  simp only [he]
  rfl
end
end Mo510489
end

-- === MOD: Mo510489.BishopFarArcSignContinuation ===
section
namespace Mo510489
open Set Metric Complex
open scoped ComplexConjugate
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
private theorem farArc_signedHeight_continuous_aux₅ {Ω : Type*}
    [TopologicalSpace Ω] (S : Set Ω) (x q : ℂ)
    (y w : Ω → ℂ) (r : Ω → ℝ)
    (hy : Continuous y) (hw : Continuous w) (hr : Continuous r)
    (hpower : ∀ p ∈ S, 0 < diskPolePower q (y p) (r p))
    (havoid : ∀ p ∈ S, w p ≠ q) :
    ContinuousOn (fun p : Ω =>
      (bishopMobius x q (w p) - bishopDiskCenter x q (y p) (r p)).im) S := by
  have hyq : Continuous (fun p : Ω => y p - q) := hy.sub continuous_const
  have hnorm : Continuous (fun p : Ω => ‖y p - q‖) := continuous_norm.comp hyq
  have hΔ : Continuous (fun p : Ω => diskPolePower q (y p) (r p)) := by
    unfold diskPolePower
    exact (hnorm.pow 2).sub (hr.pow 2)
  have hconj : Continuous (fun p : Ω => conj (y p - q)) :=
    Complex.continuous_conj.comp hyq
  have hc : ContinuousOn (fun p : Ω => bishopDiskCenter x q (y p) (r p)) S := by
    unfold bishopDiskCenter
    exact continuousOn_const.sub (continuousOn_const.mul (hconj.continuousOn.div
      ((Complex.continuous_ofReal.comp hΔ).continuousOn)
      (fun p hp => Complex.ofReal_ne_zero.mpr (ne_of_gt (hpower p hp)))))
  have hJ : ContinuousOn (fun p : Ω => bishopMobius x q (w p)) S := by
    intro p hp
    exact ((hasDerivAt_bishopMobius (x := x) (havoid p hp)).continuousAt.comp
      hw.continuousAt).continuousWithinAt
  exact Complex.continuous_im.comp_continuousOn (hJ.sub hc)
set_option maxHeartbeats 2000000 in
private theorem farArc_sign_closedGraph_aux₅ {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] [CompactSpace Z]
    (G : Set (X × Z)) (f : X × Z → ℝ)
    (hG : IsClosed G) (hf : ContinuousOn f G)
    (hconn : IsPreconnected (univ : Set X))
    (hne : ∀ t : X, ∃ w : Z, (t,w) ∈ G)
    (hside : ∀ t : X,
      (∀ w : Z, (t,w) ∈ G → f (t,w) < 0) ∨
      (∀ w : Z, (t,w) ∈ G → 0 < f (t,w)))
    (hseed : ∃ t : X, ∃ w : Z, (t,w) ∈ G ∧ f (t,w) < 0) :
    ∀ t : X, ∀ w : Z, (t,w) ∈ G → f (t,w) < 0 := by
  let L : Set X := Prod.fst '' (G ∩ f ⁻¹' Iic 0)
  let U : Set X := Prod.fst '' (G ∩ f ⁻¹' Ici 0)
  have hL : IsClosed L := isClosedMap_fst_of_compactSpace _
    (hf.preimage_isClosed_of_isClosed hG isClosed_Iic)
  have hU : IsClosed U := isClosedMap_fst_of_compactSpace _
    (hf.preimage_isClosed_of_isClosed hG isClosed_Ici)
  have hLn (t : X) (h : t ∈ L) : ∀ w : Z, (t,w) ∈ G → f (t,w) < 0 := by
    obtain ⟨⟨t',w⟩,⟨hw,hg⟩,he⟩ := h
    change t' = t at he
    subst t'
    change f (t,w) ≤ 0 at hg
    rcases hside t with h|h
    · exact h
    · exact (not_lt_of_ge hg (h w hw)).elim
  have hUp (t : X) (h : t ∈ U) : ∀ w : Z, (t,w) ∈ G → 0 < f (t,w) := by
    obtain ⟨⟨t',w⟩,⟨hw,hg⟩,he⟩ := h
    change t' = t at he
    subst t'
    change 0 ≤ f (t,w) at hg
    rcases hside t with h|h
    · exact (not_lt_of_ge hg (h w hw)).elim
    · exact h
  have hcover : (univ : Set X) ⊆ L ∪ U := by
    intro t _
    obtain ⟨w,hw⟩ := hne t
    rcases le_total (f (t,w)) 0 with h|h
    · exact Or.inl ⟨(t,w),⟨hw,h⟩,rfl⟩
    · exact Or.inr ⟨(t,w),⟨hw,h⟩,rfl⟩
  obtain ⟨t₀,w₀,hw₀,hneg⟩ := hseed
  have ht₀ : t₀ ∈ L := ⟨(t₀,w₀),⟨hw₀,hneg.le⟩,rfl⟩
  intro t w hw
  by_contra! h
  have htU : t ∈ U := ⟨(t,w),⟨hw,h⟩,rfl⟩
  obtain ⟨v,_,hvL,hvU⟩ := isPreconnected_closed_iff.mp hconn L U hL hU hcover
    ⟨t₀,mem_univ _,ht₀⟩ ⟨t,mem_univ _,htU⟩
  obtain ⟨p,hpF⟩ := hne v
  exact (hLn v hvL p hpF).not_ge (hUp v hvU p hpF).le
set_option maxHeartbeats 2000000 in
theorem farArc_sign_continuation₅ {P : Set Plane} (hp : JordanPolygon P)
    {x q : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x))
    (T : Set ↥(medialAxis P \ {x})) (hT : IsPreconnected T)
    (hsafe : ∀ t : T, q ∉ closedBall t.val.val (clearance P t.val.val))
    (hsmall : ∀ t : T, rootFarArcSineMax hp hx hproper (Complex.orthonormalBasisOneI.repr.symm q) t.val < 1) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let g (t : T) (w : Plane) := (bishopMobius (e x) (e q) (e w) -
      bishopDiskCenter (e x) (e q) (e t.val.val) (clearance P t.val.val)).im
    (∃ t : T, ∃ w ∈ rootMedialFarArc hp hx hproper t.val, g t w < 0) →
    ∀ t : T, ∀ w ∈ rootMedialFarArc hp hx hproper t.val, g t w < 0 := by
  intro e g hseed
  let Z := closure P
  let X := ↥(medialAxis P \ {x})
  let G : Set (T × Z) := {p | p.2.val ∈ rootMedialFarArc hp hx hproper p.1.val}
  let f (p : T × Z) := g p.1 p.2.val
  have hG : IsClosed G := by
    change IsClosed ((fun p : T × Z => (p.1.val,p.2.val)) ⁻¹'
      {p : X × Plane | p.2 ∈ rootMedialFarArc hp hx hproper p.1})
    exact (isClosed_graph_rootMedialFarArc hp hx hproper).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hGsub (t : T) {w : Plane} (hw : w ∈ rootMedialFarArc hp hx hproper t.val) : w ∈ Z := by
    have hr := clearance_pos hp.1 hproper t.val.property.1.1
    apply closure_mono (ball_clearance_subset P t.val.val)
    rw [closure_ball _ hr.ne']
    exact sphere_subset_closedBall hw.1
  have hz : Continuous (fun p : T × Z => e p.2.val) :=
    e.continuous.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun p : T × Z => p.1.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have hy : Continuous (fun p : T × Z => e p.1.val.val) := e.continuous.comp ht
  have hr : Continuous (fun p : T × Z => clearance P p.1.val.val) :=
    (continuous_infDist_pt Pᶜ).comp ht
  have hpower (t : T) : 0 < diskPolePower (e q) (e t.val.val) (clearance P t.val.val) := by
    have hY := clearance_pos hp.1 hproper t.val.property.1.1
    have hh := lt_of_not_ge (fun h => hsafe t (mem_closedBall.mpr h))
    rw [← e.isometry.dist_eq,dist_comm (e q),dist_eq_norm] at hh
    exact sub_pos.mpr ((sq_lt_sq₀ hY.le (norm_nonneg _)).mpr hh)
  have havoid (p : T × Z) (hpG : p ∈ G) : e p.2.val ≠ e q := by
    intro h
    have heq : p.2.val = q := e.injective h
    apply hsafe p.1
    rw [← heq]
    exact sphere_subset_closedBall hpG.1
  have hf : ContinuousOn f G := by
    change ContinuousOn (fun p : T × Z =>
      (bishopMobius (e x) (e q) (e p.2.val) -
        bishopDiskCenter (e x) (e q) (e p.1.val.val)
          (clearance P p.1.val.val)).im) G
    exact farArc_signedHeight_continuous_aux₅ G (e x) (e q)
      (fun p : T × Z => e p.1.val.val) (fun p : T × Z => e p.2.val)
      (fun p : T × Z => clearance P p.1.val.val) hy hz hr
      (fun p _ => hpower p.1) havoid
  let := isCompact_iff_compactSpace.mp hp.2.1.isCompact_closure
  have hne (t : T) : ∃ w : Z, (t,w) ∈ G := by
    obtain ⟨w,hw⟩ := (medialFarArc_compact_nonempty hp t.val.property.1
      ⟨hx,fun h => t.val.property.2 h.symm⟩ hproper).2
    have hw' : w ∈ rootMedialFarArc hp hx hproper t.val := hw
    exact ⟨⟨w,hGsub t hw'⟩,hw'⟩
  have hside (t : T) :
      (∀ w : Z, (t,w) ∈ G → f (t,w) < 0) ∨
      (∀ w : Z, (t,w) ∈ G → 0 < f (t,w)) := by
    rcases farArc_upper_or_lower hp hx hproper hq t.val (hsafe t) (hsmall t) with h|h
    · left
      intro w hw
      exact h w.val hw
    · right
      intro w hw
      exact h w.val hw
  have hseed' : ∃ t : T, ∃ w : Z, (t,w) ∈ G ∧ f (t,w) < 0 := by
    obtain ⟨t₀,w₀,hw₀,hneg⟩ := hseed
    exact ⟨t₀,⟨w₀,hGsub t₀ hw₀⟩,hw₀,hneg⟩
  have hconn : IsPreconnected (univ : Set T) :=
    (isPreconnected_iff_preconnectedSpace.mp hT).isPreconnected_univ
  have hneg : ∀ t : T, ∀ w : Z, (t,w) ∈ G → f (t,w) < 0 :=
    farArc_sign_closedGraph_aux₅ G f hG hf hconn hne hside hseed'
  intro t w hw
  exact hneg t ⟨w,hGsub t hw⟩ hw
end
end Mo510489
end

-- === MOD: Mo510489.BishopFarArcActualDirection ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489 (Plane Curve)
noncomputable section
private noncomputable abbrev e₆ := Complex.orthonormalBasisOneI.repr
set_option maxHeartbeats 2000000 in
theorem diskCenter_im_gt_half₆ {a C : ℂ} {R : ℝ} (ha : a.im = 0) (hR : 0 < R)
    (hin : a + I ∈ ball C R) (hout : a ∉ ball C R) : 1/2 < C.im := by
  have h₁ := (sq_lt_sq₀ dist_nonneg hR.le).mpr (mem_ball.mp hin)
  have hout' : R ≤ dist a C := le_of_not_gt (fun h => hout (mem_ball.mpr h))
  have h₂ := (sq_le_sq₀ hR.le dist_nonneg).mpr hout'
  rw [dist_eq_norm,Complex.sq_norm] at h₁ h₂
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.I_re,Complex.I_im,ha,add_zero,zero_add] at h₁ h₂
  nlinarith only [h₁,h₂]
set_option maxHeartbeats 2000000 in
theorem frontier_chart_im_nonpos₆ {P : Set Plane} (hp : JordanPolygon P)
    {x q w : Plane} (hq : q ∈ sphere x (clearance P x)) (hw : w ∈ frontier P) :
    (signedSupportChart x q w).im ≤ 0 := by
  have hwP : w ∉ P := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hw h
  have hd : clearance P x ≤ dist w x := le_of_not_gt (fun h => hwP (ball_clearance_subset P x (mem_ball.mpr h)))
  have hd' : ‖e₆.symm q - e₆.symm x‖ ≤ ‖e₆.symm w - e₆.symm x‖ := by
    rw [chart_norm_radius₂ hq,← dist_eq_norm,e₆.symm.isometry.dist_eq]
    exact hd
  unfold signedSupportChart
  rw [bishopMobius_im]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hd')) (sq_nonneg _)
set_option maxHeartbeats 2000000 in
theorem farArc_seed_of_near_disks₆ {P : Set Plane} (hp : JordanPolygon P)
    {x q : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x) ∩ P) (S : Set ↥(medialAxis P \ {x}))
    (hsafe : ∀ t : S, q ∉ closedBall t.val.val (clearance P t.val.val))
    (hnear : ∀ v ∈ ball x (clearance P x), ∃ t : S, v ∈ ball t.val.val (clearance P t.val.val)) :
    ∃ t : S, ∃ w ∈ rootMedialFarArc hp hx hproper t.val,
      (signedSupportChart x q w - bishopDiskCenter (e₆.symm x) (e₆.symm q)
        (e₆.symm t.val.val) (clearance P t.val.val)).im < 0 := by
  obtain ⟨A,hA⟩ := medialContacts_nonempty hproper hx.1
  have hAP : A ∉ P := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hA.1 h
  have hAq : A ≠ q := fun h => hAP (h.symm ▸ hq.2)
  have ha : (signedSupportChart x q A).im = 0 := by
    unfold signedSupportChart
    apply (bishopMobius_im_eq_zero_iff (e₆.symm.injective.ne hAq)).mpr
    rw [chart_norm_radius₂ hq.1,chart_norm_radius₂ hA.2]
  let a := signedSupportChart x q A
  have hapos : 0 < (a + I).im := by simp only [Complex.add_im,Complex.I_im]; change 0 < (signedSupportChart x q A).im + 1; rw [ha]; norm_num
  have hqx := chart_pole_ne_center₂ (clearance_pos hp.1 hproper hx.1) hq.1
  obtain ⟨v,hv,hJv⟩ : a + I ∈ bishopMobius (e₆.symm x) (e₆.symm q) '' ball (e₆.symm x) ‖e₆.symm q-e₆.symm x‖ :=
    (bishopMobius_image_ball hqx).symm ▸ hapos
  have hvx : e₆ v ∈ ball x (clearance P x) := by
    have hh := mem_ball.mp hv
    rw [chart_norm_radius₂ hq.1] at hh
    apply mem_ball.mpr
    calc
      dist (e₆ v) x = dist (e₆ v) (e₆ (e₆.symm x)) := by rw [e₆.apply_symm_apply]
      _ = dist v (e₆.symm x) := e₆.isometry.dist_eq _ _
      _ < clearance P x := hh
  obtain ⟨t,ht⟩ := hnear (e₆ v) hvx
  let z := t.val
  let C := bishopDiskCenter (e₆.symm x) (e₆.symm q) (e₆.symm z.val) (clearance P z.val)
  let R := bishopDiskRadius (e₆.symm x) (e₆.symm q) (e₆.symm z.val) (clearance P z.val)
  obtain ⟨hR,hD,_⟩ := normalized_closed_disk_bound hp hx hproper hq.1 z (hsafe t) le_rfl
  have hD' : signedSupportChart x q '' ball z.val (clearance P z.val) = ball C R := by
    change (bishopMobius (e₆.symm x) (e₆.symm q) ∘ e₆.symm) '' ball z.val (clearance P z.val) = _
    rw [image_comp]
    exact hD
  have hvin : a + I ∈ ball C R := by
    rw [← hD']
    refine ⟨e₆ v,ht,?_⟩
    unfold signedSupportChart
    rw [e₆.symm_apply_apply]
    exact hJv
  have haout : a ∉ ball C R := by
    rw [← hD']
    rintro ⟨w,hw,he⟩
    have hwq : w ≠ q := fun h => hsafe t (h ▸ ball_subset_closedBall hw)
    have hew := chart_inj_off₂ (clearance_pos hp.1 hproper hx.1) hq.1 hwq hAq he
    exact hAP (hew ▸ ball_clearance_subset P z.val hw)
  have hC := diskCenter_im_gt_half₆ ha hR hvin haout
  obtain ⟨B,hB⟩ := medialContacts_nonempty hproper z.property.1.1
  refine ⟨t,B,contact_mem_rootMedialFarArc hp hx hproper z hB,?_⟩
  change (signedSupportChart x q B - C).im < 0
  rw [Complex.sub_im]
  linarith [frontier_chart_im_nonpos₆ hp hq.1 hB.1]
set_option maxHeartbeats 2000000 in
theorem farArc_negative_of_near_disks₆ {P : Set Plane} (hp : JordanPolygon P)
    {x q : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x) ∩ P) (S : Set ↥(medialAxis P \ {x})) (hS : IsPreconnected S)
    (hsafe : ∀ t : S, q ∉ closedBall t.val.val (clearance P t.val.val))
    (hsmall : ∀ t : S, rootFarArcSineMax hp hx hproper (e₆.symm q) t.val < 1)
    (hnear : ∀ v ∈ ball x (clearance P x), ∃ t : S, v ∈ ball t.val.val (clearance P t.val.val)) :
    ∀ t : S, ∀ w ∈ rootMedialFarArc hp hx hproper t.val,
      (signedSupportChart x q w - bishopDiskCenter (e₆.symm x) (e₆.symm q)
        (e₆.symm t.val.val) (clearance P t.val.val)).im < 0 := by
  exact farArc_sign_continuation₅ hp hx hproper hq.1 S hS hsafe hsmall
    (farArc_seed_of_near_disks₆ hp hx hproper hq S hsafe hnear)
set_option maxHeartbeats 2000000 in
theorem farArc_negative_on_path₆ {P : Set Plane} (hp : JordanPolygon P)
    {x q : Plane} (hx : x ∈ medialAxis P) (hproper : P ≠ univ)
    (hq : q ∈ sphere x (clearance P x) ∩ P) {N : ℝ} (hN : 0 < N)
    {g : Curve} {K : ℝ≥0} (h₀ : g 0 = x) (hM : MapsTo g (Icc 0 N) (medialAxis P))
    (hLip : LipschitzOnWith K g (Icc 0 N)) (hInj : InjOn g (Icc 0 N))
    (hsafe : ∀ z : ↥(medialAxis P \ {x}), z.val ∈ g '' Ioc 0 N → q ∉ closedBall z.val (clearance P z.val))
    (hsmall : ∀ z : ↥(medialAxis P \ {x}), z.val ∈ g '' Ioc 0 N →
      rootFarArcSineMax hp hx hproper (e₆.symm q) z < 1) :
    ∀ z : ↥(medialAxis P \ {x}), z.val ∈ g '' Ioc 0 N → ∀ w ∈ rootMedialFarArc hp hx hproper z,
      (signedSupportChart x q w - bishopDiskCenter (e₆.symm x) (e₆.symm q)
        (e₆.symm z.val) (clearance P z.val)).im < 0 := by
  let I := Ioc (0:ℝ) N
  have hmem (t : I) : g t.val ∈ medialAxis P \ {x} := by
    have ht : t.val ∈ Icc 0 N := ⟨t.property.1.le,t.property.2⟩
    exact ⟨hM ht,fun h => t.property.1.ne (hInj ht ⟨le_rfl,hN.le⟩ (h.trans h₀.symm)).symm⟩
  let f (t : I) : ↥(medialAxis P \ {x}) := ⟨g t.val,hmem t⟩
  have hg : Continuous (fun t : I => g t.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hLip.continuousOn.mono (fun _ ht => ⟨ht.1.le,ht.2⟩))
  have hf : Continuous f := hg.subtype_mk hmem
  let S := range f
  have hS : IsPreconnected S := by
    let := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ioc : IsPreconnected I)
    exact isPreconnected_range hf
  have himg (t : S) : t.val.val ∈ g '' Ioc 0 N := by
    obtain ⟨s,hs⟩ := t.property
    exact ⟨s.val,s.property,congrArg Subtype.val hs⟩
  have hnear : ∀ v ∈ ball x (clearance P x), ∃ t : S, v ∈ ball t.val.val (clearance P t.val.val) := by
    intro v hv
    let d := clearance P x - dist v x
    have hd : 0 < d := sub_pos.mpr (mem_ball.mp hv)
    let t := min N (d / (4*((K:ℝ)+1)))
    have ht : t ∈ I := ⟨lt_min hN (div_pos hd (by positivity)),min_le_left _ _⟩
    let s : I := ⟨t,ht⟩
    have ht' : t ∈ Icc 0 N := ⟨ht.1.le,ht.2⟩
    have hdist := hLip.dist_le_mul t ht' 0 ⟨le_rfl,hN.le⟩
    rw [h₀,Real.dist_eq,sub_zero,abs_of_pos ht.1] at hdist
    have htbound : t ≤ d / (4*((K:ℝ)+1)) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < 4*((K:ℝ)+1) by positivity)).mp htbound
    have hdn : 0 ≤ dist (g t) x := dist_nonneg
    have hclose : 2 * dist (g t) x < d := by
      nlinarith only [hdist,hmul,ht.1,hd,hdn]
    have hr : clearance P x ≤ clearance P (g t) + dist x (g t) := infDist_le_infDist_add_dist
    refine ⟨⟨f s,mem_range_self s⟩,?_⟩
    change v ∈ ball (g t) (clearance P (g t))
    apply mem_ball.mpr
    have htri := dist_triangle v x (g t)
    rw [dist_comm x (g t)] at hr htri
    dsimp only [d] at hclose
    linarith only [hr,htri,hclose]
  intro z hz w hw
  obtain ⟨t,ht,he⟩ := hz
  let s : I := ⟨t,ht⟩
  have hzS : z ∈ S := ⟨s,Subtype.ext he⟩
  exact farArc_negative_of_near_disks₆ hp hx hproper hq S hS
    (fun t => hsafe t.val (himg t)) (fun t => hsmall t.val (himg t)) hnear ⟨z,hzS⟩ w hw
set_option maxHeartbeats 2000000 in
theorem medial_path_same_branch₆ {P : Set Plane} {x : Plane} {z : ↥(medialAxis P \ {x})}
    {N : ℝ} {g : Curve} (h₀ : g 0 = x) (h₁ : g N = z.val)
    (hM : MapsTo g (Icc 0 N) (medialAxis P)) (hg : ContinuousOn g (Icc 0 N))
    (hi : InjOn g (Icc 0 N)) {v : ↥(medialAxis P \ {x})} (hv : v.val ∈ g '' Ioc 0 N) :
    v.val ∈ (medialBranchOf z).val := by
  obtain ⟨s,hs,he⟩ := hv
  apply (isPreconnected_Icc.image g (hg.mono (Icc_subset_Icc_left hs.1.le))).subset_connectedComponentIn
    ⟨N,⟨hs.2,le_rfl⟩,h₁⟩ _ ⟨s,⟨le_rfl,hs.2⟩,he⟩
  rintro _ ⟨t,ht,rfl⟩
  have ht' : t ∈ Icc 0 N := ⟨hs.1.le.trans ht.1,ht.2⟩
  exact ⟨hM ht',fun hh => (hs.1.trans_le ht.1).ne (hi ⟨le_rfl,hs.1.le.trans hs.2⟩ ht' (h₀.trans hh.symm))⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.exists_uncut_medial_path₆ {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (x : medialAxis P) (z : ↥(medialAxis P \ {x.val}))
    (hu : z.val ∈ uncutMedialSubtree P x.val (T.child x.val)) :
    ∃ N : ℝ, 0 < N ∧ ∃ (g : Curve) (K : ℝ≥0), g 0 = x.val ∧ g N = z.val ∧
      MapsTo g (Icc 0 N) (uncutMedialSubtree P x.val (T.child x.val)) ∧
      LipschitzOnWith K g (Icc 0 N) ∧ InjOn g (Icc 0 N) := by
  classical
  obtain ⟨n,hn,g,K,h₀,h₁,hM,hLip,hInj,_⟩ := hp.exists_simple_quadratic_medial_path x.property z.property.1 (Ne.symm z.property.2)
  obtain ⟨E,hE,_,hV,_⟩ := hp.exists_medialAxis_tree {x.val,z.val}
  let r : E.Vertex := ⟨x.val,hV _ (by simp) x.property⟩
  let v : E.Vertex := ⟨z.val,hV _ (by simp) z.property.1⟩
  obtain ⟨p,hp'⟩ := hE.connected.exists_isPath r v
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have htrace := hp.medial_path_image_eq_walkImage hE (r := r) (z := v) x.property hp' hN.le hLip.continuousOn hInj hM h₀ h₁
  have hsub : g '' Icc 0 (n:ℝ) ⊆ medialAxis P \ T.child x.val := by
    intro w hw
    refine ⟨hM.image_subset hw,?_⟩
    intro hc
    have hne : x.val ≠ w := Ne.symm ((T.child_spec x).2.1 w hc).1.1.2
    have hsep := E.walkImage_point_separates subset_closure hE
      (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) x.property hp' (htrace ▸ hw) hne
    exact hsep (connectedComponentIn_mono x.val (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hc)) hu)
  refine ⟨n,hN,g,K,h₀,h₁,?_,hLip,hInj⟩
  intro t ht
  exact (isPreconnected_Icc.image g hLip.continuousOn).subset_connectedComponentIn
    ⟨0,⟨le_rfl,hN.le⟩,h₀⟩ hsub (mem_image_of_mem g ht)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.uncut_farArc_lower₆ {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hhi : hi ≤ 1/2) (x : medialAxis P) (z : ↥(medialAxis P \ {x.val}))
    (hout : OutwardMedialStep P T.root.val x.val z.val)
    (hu : z.val ∈ uncutMedialSubtree P x.val (T.child x.val)) :
    let q := T.pole x (medialBranchOf z)
    ∀ w ∈ rootMedialFarArc hp x.property hproper z,
      (signedSupportChart x.val q w - bishopDiskCenter (e₆.symm x.val) (e₆.symm q)
        (e₆.symm z.val) (clearance P z.val)).im < 0 := by
  intro q
  obtain ⟨N,hN,g,K,h₀,h₁,hU,hLip,hInj⟩ := T.exists_uncut_medial_path₆ x z hu
  have hM : MapsTo g (Icc 0 N) (medialAxis P) := fun t ht => (connectedComponentIn_subset _ _ (hU ht)).1
  have hbranch (v : ↥(medialAxis P \ {x.val})) (hv : v.val ∈ g '' Ioc 0 N) : v.val ∈ (medialBranchOf z).val :=
    medial_path_same_branch₆ h₀ h₁ hM hLip.continuousOn hInj hv
  have hs := T.pole_spec x (medialBranchOf z)
  have hsafe (v : ↥(medialAxis P \ {x.val})) (hv : v.val ∈ g '' Ioc 0 N) := hs.2 v (hbranch v hv)
  have hsmall (v : ↥(medialAxis P \ {x.val})) (hv : v.val ∈ g '' Ioc 0 N) :
      rootFarArcSineMax hp x.property hproper (e₆.symm q) v < 1 := by
    have hvo : OutwardMedialStep P T.root.val x.val v.val := by
      refine ⟨v.property,?_⟩
      intro h
      apply hout.2
      rw [connectedComponentIn_eq h,← connectedComponentIn_eq (hbranch v hv)]
      exact mem_connectedComponentIn z.property
    have hbv : v.val ∈ (medialBranchOf z).val := hbranch v hv
    obtain ⟨t,ht,he⟩ := hv
    have hvU : v.val ∈ uncutMedialSubtree P x.val (T.child x.val) := he ▸ hU ⟨ht.1.le,ht.2⟩
    have hc := (T.controlled_uncut_branch hhi x (medialBranchOf z) v hbv hvo hvU).1
    exact hc.trans ((T.threshold_bounds x).2.trans_le (hhi.trans (by norm_num)))
  exact farArc_negative_on_path₆ hp x.property hproper hs.1 hN h₀ hM hLip hInj hsafe hsmall z ⟨N,⟨hN,le_rfl⟩,h₁⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.child_farArc_lower₆ {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hhi : hi ≤ 1/2) (x : medialAxis P) (z : ↥(medialAxis P \ {x.val}))
    (hz : z.val ∈ T.child x.val) :
    let q := T.pole x (medialBranchOf z)
    ∀ w ∈ rootMedialFarArc hp x.property hproper z,
      (signedSupportChart x.val q w - bishopDiskCenter (e₆.symm x.val) (e₆.symm q)
        (e₆.symm z.val) (clearance P z.val)).im < 0 := by
  intro q
  obtain ⟨n,hn,g,K,h₀,h₁,hM,hLip,hInj,_⟩ := hp.exists_simple_quadratic_medial_path x.property z.property.1 (Ne.symm z.property.2)
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hs := T.pole_spec x (medialBranchOf z)
  have hsafe (v : ↥(medialAxis P \ {x.val})) (hv : v.val ∈ g '' Ioc 0 (n:ℝ)) :=
    hs.2 v (medial_path_same_branch₆ h₀ h₁ hM hLip.continuousOn hInj hv)
  have hsmall (v : ↥(medialAxis P \ {x.val})) (hv : v.val ∈ g '' Ioc 0 (n:ℝ)) :
      rootFarArcSineMax hp x.property hproper (e₆.symm q) v < 1 := by
    obtain ⟨t,ht,he⟩ := hv
    rcases lt_or_eq_of_le ht.2 with hlt|heq
    · obtain ⟨v',hv',_,hangle,_⟩ := T.controlled_prefix_to_child hhi x z hz hN.le h₀ h₁ hLip.continuousOn hInj hM ⟨ht.1,hlt⟩
      have hvv : v' = v := Subtype.ext (hv'.trans he)
      rw [hvv] at hangle
      exact hangle.trans ((T.threshold_bounds x).2.trans_le (hhi.trans (by norm_num)))
    · have hvz : v = z := Subtype.ext (he.symm.trans (heq ▸ h₁))
      subst v
      have he' := (T.controlled_child_endpoint hhi x z hz).1
      rw [he']
      exact (T.threshold_bounds x).2.trans_le (hhi.trans (by norm_num))
  exact farArc_negative_on_path₆ hp x.property hproper hs.1 hN h₀ hM hLip hInj hsafe hsmall z ⟨n,⟨hN,le_rfl⟩,h₁⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopShellNonincidentCuts ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem ActiveSignedNode₃.pole_in_root_nearArc₆ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x : T.StopNode} (A : ActiveSignedNode₃ T x)
    (hx : x ∈ activeStopCenters P T.child T.root.val) :
    A.chart.pole ∈ medialNearArc hp x.property.1
      (show T.root.val ∈ medialAxis P \ {x.val} from ⟨T.root.property,Ne.symm x.property.2⟩) hproper := by
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hs := A.chart.pole_mem
  have hP : A.chart.pole ∈ (⋃ x ∈ medialAxis P, ball x (clearance P x) : Set Plane) :=
    hp.iUnion_medialDisks.symm ▸ hs.2
  obtain ⟨c,hc,hball⟩ := mem_iUnion₂.mp hP
  have hcx : c ≠ x.val := by
    rintro rfl
    exact (mem_ball.mp hball).ne (mem_sphere.mp hs.1)
  let v : ↥(medialAxis P \ {x.val}) := ⟨c,hc,hcx⟩
  have hroot : c ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val := by
    by_contra h
    have hout : OutwardMedialStep P T.root.val x.val c := ⟨v.property,h⟩
    obtain ⟨a,b,_,hab⟩ := T.active_pair₃ hx
    have hbranch := hp.outward_branch_unique₃ hproper x.property.1
      ⟨T.root.property,Ne.symm x.property.2⟩ A.outward hout ⟨a,b,hab⟩
    have hsafe := (T.pole_spec X (medialBranchOf A.z)).2 v hbranch
    apply hsafe
    rw [← A.pole_eq]
    exact ball_subset_closedBall hball
  have hnear := mem_medialNearArc_of_mem_closedBall hp x.property.1 v.property hproper hs.2 hs.1 (ball_subset_closedBall hball)
  have he := (medialNearArc_eq_iff_puncturedMedialComponent hp x.property.1
    (show T.root.val ∈ medialAxis P \ {x.val} from ⟨T.root.property,Ne.symm x.property.2⟩)
    v.property hproper).mpr hroot
  rwa [← he] at hnear
set_option maxHeartbeats 2000000 in
theorem SignedGapChart₂.bounded_gap₆ {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ) :
    (L.a,L.b) ∈ boundedContactGaps (diskPoleCoordinate x L.pole '' medialContacts P x) := by
  have he : diskPoleCoordinate x L.pole '' medialContacts P x = {L.a,L.b} := by
    change (Complex.re ∘ signedSupportChart x L.pole) '' medialContacts P x = _
    simp only [image_comp,L.contact_image,image_insert_eq,image_singleton,Complex.ofReal_re]
  rw [he]
  refine ⟨by simp,by simp,L.ab,?_⟩
  intro r hr
  simp only [mem_insert_iff,mem_singleton_iff] at hr
  rcases hr with rfl|rfl
  · exact fun h => (lt_irrefl _ h.1)
  · exact fun h => (lt_irrefl _ h.2)
set_option maxHeartbeats 2000000 in
theorem SignedGapChart₂.inner_outward_subset_gapCap₆ {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {w : Plane}
    (hw : w ∈ (L.toOpenCutSide hα hαπ).outward) (hb : w ∈ ball x (clearance P x)) :
    w ∈ stopGapCap x L.pole (L.a,L.b) := by
  change w ∈ actualSignedOutward P x y L.pole L.a L.b α at hw
  have hG : 0 < signedSupportPolynomial x L.pole L.a L.b α w := by
    rcases hw with h|h
    · exact h.2
    · exact (h.1.2 hb).elim
  rw [chart_ball_polynomial₂ L.pole_mem.1 hb] at hG
  have hF : 0 < orientedTopBarrier L.a L.b α (signedSupportChart x L.pole w) := by
    by_contra! hn
    exact hG.not_ge (mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hn)
  let J := signedSupportChart x L.pole w
  have hJ : 0 < J.im := chart_ball_im₂ L.pole_mem.1 hb
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hαπ⟩
  have hterm : 0 ≤ (L.b-L.a)*(Real.cos α/Real.sin α)*J.im :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr L.ab.le) (div_nonneg hc.le hs.le)) hJ.le
  have hineq : 0 < (J.re-L.a)*(L.b-J.re)-J.im^2 := by
    change 0 < orientedTopBarrier L.a L.b α J at hF
    unfold orientedTopBarrier at hF
    linarith only [hF,hterm]
  change J ∈ ball (((L.a+L.b)/2 : ℝ) : ℂ) ((L.b-L.a)/2) ∧ 0 < J.im
  refine ⟨?_,hJ⟩
  rw [mem_ball,dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) (by linarith [L.ab] : 0 ≤ (L.b-L.a)/2)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  nlinarith only [hineq]
set_option maxHeartbeats 2000000 in
theorem ActiveSignedNode₃.incomparable_cut_disjoint_side₆ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x)
    (hx : x ∈ activeStopCenters P T.child T.root.val)
    (hxy : y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val)
    (hyx : x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {τ : Curve} (hτ : τ ∈ T.cuts y) :
    Disjoint (A.chart.toOpenCutSide hα hαπ).outward (cutInterior τ) := by
  have hy' := connectedComponentIn_subset _ _ hxy
  have hx' := connectedComponentIn_subset _ _ hyx
  have hdiff : y.val ∉ connectedComponentIn (medialAxis P \ {x.val}) A.z.val := by
    intro h
    apply A.outward.2
    rw [connectedComponentIn_eq hxy,← connectedComponentIn_eq h]
    exact mem_connectedComponentIn A.z.property
  apply disjoint_left.mpr
  intro w hw hwt
  by_cases hb : w ∈ ball x.val (clearance P x.val)
  · have hcap := A.chart.inner_outward_subset_gapCap₆ hα hαπ hw hb
    have hq := A.pole_in_root_nearArc₆ hx
    have hq' : A.chart.pole ∈ medialNearArc hp x.property.1 hy' hproper :=
      ((medialNearArc_eq_iff_puncturedMedialComponent hp x.property.1
        (show T.root.val ∈ medialAxis P \ {x.val} from ⟨T.root.property,Ne.symm x.property.2⟩) hy' hproper).mpr hxy) ▸ hq
    obtain ⟨_,s,hs,f,hF,hf⟩ := T.cuts_spec y
    rw [hF] at hτ
    obtain ⟨j,rfl⟩ := hτ
    have hs' : s ∈ medialNearArc hp y.property.1 hx' hproper :=
      ((medialNearArc_eq_iff_puncturedMedialComponent hp y.property.1
        (show T.root.val ∈ medialAxis P \ {y.val} from ⟨T.root.property,Ne.symm y.property.2⟩) hx' hproper).mpr hyx) ▸ hs
    exact disjoint_left.mp (disjoint_stopGapCaps_of_mutual_nearArcs hp x.property.1 y.property.1
      (Ne.symm hy'.2) hproper hq' hs' A.chart.bounded_gap₆ j.property) hcap ((hf j).1 hwt)
  · have hτB := ((T.cuts_spec y).1.2.2.1 τ hτ).2.2.2.2 hwt
    have hwY := hp.outer_medialDisk_subset_spokeComponent x.property.1 hy' hproper ⟨hτB,hb⟩
    change w ∈ actualSignedOutward P x.val A.z.val A.chart.pole A.chart.a A.chart.b α at hw
    rcases hw with h|h
    · exact hb h.1.2
    · exact disjoint_left.mp (hp.spokeComponents_disjoint_of_medial₂ hproper x.property.1 A.z.property hy' hdiff) h.2 hwY
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.incomparable_sides_disjoint₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x y : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val)
    (hy : y ∈ activeStopCenters P T.child T.root.val)
    (hxy : y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val)
    (hyx : x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val) :
    Disjoint (T.actualSide₃ hα hαπ x) (T.actualSide₃ hα hαπ y) := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let B := T.activeSignedNode₃ hα hαπ hy
  let U := A.chart.toOpenCutSide hα hαπ
  let V := B.chart.toOpenCutSide hα hαπ
  rw [T.actualSide_active₃ hα hαπ hx,T.actualSide_active₃ hα hαπ hy]
  change Disjoint U.outward V.outward
  have hUV : Disjoint U.outward (cutInterior B.σ) := A.incomparable_cut_disjoint_side₆ hx hxy hyx hα hαπ B.σmem
  have hVU : Disjoint V.outward (cutInterior A.σ) := B.incomparable_cut_disjoint_side₆ hy hyx hxy hα hαπ A.σmem
  have hcuts : Disjoint (cutInterior A.σ) (cutInterior B.σ) :=
    disjoint_cuts_of_directed_medialStopFamilies hp T.root.property x.property y.property hproper
      (Ne.symm (connectedComponentIn_subset _ _ hxy).2) hxy hyx (T.cuts_spec x) (T.cuts_spec y) A.σ A.σmem B.σ B.σmem
  have hsub : V.outward ⊆ P \ cutInterior A.σ := by
    intro w hw
    have hP : w ∈ P \ cutInterior B.σ := V.partition ▸ Or.inl hw
    exact ⟨hP.1,fun h => disjoint_left.mp hVU hw h⟩
  apply disjoint_left.mpr
  intro w hwU hwV
  have hnest := preconnected_subset_of_open_partition₂ V.outward_connected U.outward_open U.other_open
    U.separated U.partition hsub ⟨w,hwV,hwU⟩
  have hpB : B.σ (1/2) ∈ cutInterior B.σ := mem_image_of_mem _ (by norm_num)
  have hcl := closure_mono hnest (V.accumulates hpB)
  have hBcut := ((T.cuts_spec y).1.2.2.1 B.σ B.σmem).1
  have hpP : B.σ (1/2) ∈ P := hBcut.2.2.2.2 (by norm_num)
  have hpart : B.σ (1/2) ∈ U.outward ∪ U.other := U.partition.symm ▸
    ⟨hpP,fun h => disjoint_left.mp hcuts h hpB⟩
  have hpV : B.σ (1/2) ∈ U.other := hpart.elim (fun h => (disjoint_left.mp hUV h hpB).elim) id
  exact disjoint_left.mp (disjoint_open_of_disjoint_closure_side U.other_open U.separated) hcl hpV
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_open₆ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) : IsOpen (T.shell₅ hα hαπ hx) := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let J := {y : T.StopNode // y.val ∈ T.child x.val}
  let B (y : J) := T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)
  have hinj : Function.Injective (fun y : J => y.val.val) := fun u v h => Subtype.ext (Subtype.ext h)
  let : Finite ↥(T.child x.val) := ((T.child_spec ⟨x.val,x.property.1⟩).1).to_subtype
  let : Finite J := Finite.of_injective (fun y : J => (⟨y.val.val,y.property⟩ : T.child x.val))
    (fun u v h => hinj (by simpa using congrArg Subtype.val h))
  change IsOpen ((A.chart.toOpenCutSide hα hαπ).shell₅ (fun y : J => (B y).chart.toOpenCutSide hα hαπ))
  rw [OpenCutSide₂.shell_eq_inter₅]
  exact (A.chart.toOpenCutSide hα hαπ).outward_open.inter
    (isOpen_iInter_of_finite (fun y => ((B y).chart.toOpenCutSide hα hαπ).other_open))
set_option maxHeartbeats 2000000 in
theorem StopSideCertificate.later_level_first_child₆ {T : RegularMedialStoppingTree hp hproper lo hi α}
    (S : StopSideCertificate T) {n : ℕ} {x : T.StopNode}
    (hx : x.val ∈ medialStopLevel T.child T.root.val (n+1)) :
    ∀ k : ℕ, ∀ y : T.StopNode, y.val ∈ medialStopLevel T.child T.root.val (n+k+1) →
      x = y ∨
      (∃ z : T.StopNode, z.val ∈ T.child x.val ∧
        (∀ γ ∈ T.cuts y, cutInterior γ ⊆ S.side z ∪ cutUnion (T.cuts z)) ∧ S.side y ⊆ S.side z) ∨
      (y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val ∧
       x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val) := by
  have hxa : x ∈ activeStopCenters P T.child T.root.val := ⟨n,hx⟩
  intro k
  induction k with
  | zero =>
    intro y hy
    have hy' : y.val ∈ medialStopLevel T.child T.root.val (n+1) := by simpa using hy
    by_cases he : x = y
    · exact Or.inl he
    · have hne : x.val ≠ y.val := fun h => he (Subtype.ext h)
      have hanti := (T.level_spec (n+1)).2.2
      exact Or.inr (Or.inr ⟨hanti x.val hx y.val hy' hne,hanti y.val hy' x.val hx hne.symm⟩)
  | succ k ih =>
    intro y hy
    have hy' : y.val ∈ medialStopLevel T.child T.root.val ((n+k+1)+1) := by
      rw [show (n+k+1)+1 = n+(k+1)+1 by omega]
      exact hy
    obtain ⟨p,hp₀,hpy⟩ := mem_iUnion₂.mp hy'
    let v : T.StopNode := ⟨p,T.positive_level_mem_punctured hp₀⟩
    have hva : v ∈ activeStopCenters P T.child T.root.val := ⟨n+k,hp₀⟩
    have hya : y ∈ activeStopCenters P T.child T.root.val := ⟨n+k+1,hy'⟩
    have hstep := ((T.child_spec ⟨v.val,v.property.1⟩).2.1 y.val hpy).1
    rcases ih v hp₀ with he | ⟨z,hz,hcut,hside⟩ | hinc
    · refine Or.inr (Or.inl ⟨y,?_,?_,subset_rfl⟩)
      · rw [he]; exact hpy
      · intro γ hγ w hw
        exact Or.inr (mem_iUnion₂.mpr ⟨γ,hγ,hw⟩)
    · exact Or.inr (Or.inl ⟨z,hz,fun γ hγ w hw => Or.inl (hside (S.next v hva y hya hpy γ hγ hw)),
        (S.nested v hva y hya hpy).trans hside⟩)
    · exact Or.inr (Or.inr (incomparable_stays_incomparable_of_outward_step hp
        T.root.property x.property.1 v.property.1 hinc.2 hinc.1 hstep))
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_avoids_positiveCuts₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    ∀ γ ∈ T.positiveCuts, Disjoint (T.shell₅ hα hαπ hx) (cutInterior γ) := by
  let S := T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap
  let A := T.activeSignedNode₃ hα hαπ hx
  have hshell := T.shell_eq_actual_sides₅ hα hαπ hx
  have hsub : T.shell₅ hα hαπ hx ⊆ S.side x := by rw [hshell]; exact sdiff_subset
  have hchild (z : T.StopNode) (hz : z.val ∈ T.child x.val) :
      Disjoint (T.shell₅ hα hαπ hx) (S.side z ∪ cutUnion (T.cuts z)) := by
    rw [hshell]
    apply disjoint_left.mpr
    intro w hw hwz
    exact hw.2 (mem_iUnion.mpr ⟨⟨z,hz⟩,hwz⟩)
  intro γ hγ
  obtain ⟨y,hy,hγy⟩ := mem_iUnion₂.mp hγ
  have hxmem := hx
  obtain ⟨n,hn⟩ := hx
  have hymem := hy
  obtain ⟨m,hm⟩ := hy
  have hself (he : x = y) : Disjoint (T.shell₅ hα hαπ hxmem) (cutInterior γ) := by
    have hγx : γ ∈ T.cuts x := he.symm ▸ hγy
    exact (S.self x hxmem γ hγx).symm.mono_left hsub
  have hinc (hxy : y.val ∈ connectedComponentIn (medialAxis P \ {x.val}) T.root.val)
      (hyx : x.val ∈ connectedComponentIn (medialAxis P \ {y.val}) T.root.val) :
      Disjoint (T.shell₅ hα hαπ hxmem) (cutInterior γ) := by
    apply (A.incomparable_cut_disjoint_side₆ hxmem hxy hyx hα hαπ hγy).mono_left
    intro w hw
    have hh := hsub hw
    change w ∈ T.actualSide₃ hα hαπ x at hh
    rw [T.actualSide_active₃ hα hαπ hxmem] at hh
    exact hh
  rcases le_total n m with hnm|hmn
  · let k := m-n
    have he : n+k = m := by dsimp [k]; omega
    have hm' : y.val ∈ medialStopLevel T.child T.root.val (n+k+1) := by rwa [he]
    rcases S.later_level_first_child₆ hn k y hm' with h|⟨z,hz,hcut,_⟩|h
    · exact hself h
    · exact (hchild z hz).mono_right (hcut γ hγy)
    · exact hinc h.1 h.2
  · let k := n-m
    have he : m+k = n := by dsimp [k]; omega
    have hn' : x.val ∈ medialStopLevel T.child T.root.val (m+k+1) := by rwa [he]
    rcases S.later_level_cases hm k x hn' with h|h|h
    · exact hself h.symm
    · exact (S.self y hymem γ hγy).symm.mono_left (hsub.trans h.2)
    · exact hinc h.2 h.1
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_subset_remainder₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) (Rroot : Set Curve)
    (hroot : Disjoint (T.actualSide₃ hα hαπ x) (cutUnion Rroot)) :
    T.shell₅ hα hαπ hx ⊆ remainder P (Rroot ∪ T.positiveCuts) := by
  have hsub : T.shell₅ hα hαπ hx ⊆ T.actualSide₃ hα hαπ x := by
    rw [T.shell_eq_actual_sides₅ hα hαπ hx]; exact sdiff_subset
  intro w hw
  have hs := hsub hw
  rw [T.actualSide_active₃ hα hαπ hx] at hs
  have hP : w ∈ P \ cutInterior (T.activeSignedNode₃ hα hαπ hx).σ :=
    ((T.activeSignedNode₃ hα hαπ hx).chart.toOpenCutSide hα hαπ).partition ▸ Or.inl hs
  refine ⟨hP.1,?_⟩
  intro h
  obtain ⟨γ,hγ,hwγ⟩ := mem_iUnion₂.mp h
  rcases hγ with hγ|hγ
  · exact disjoint_left.mp hroot (hsub hw) (mem_iUnion₂.mpr ⟨γ,hγ,hwγ⟩)
  · exact disjoint_left.mp (T.shell_avoids_positiveCuts₆ hlo hhi hα hαπ hgap hx γ hγ) hw hwγ
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.component_eq_shell_component₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) (Rroot : Set Curve)
    (hroot : Disjoint (T.actualSide₃ hα hαπ x) (cutUnion Rroot)) {w : Plane} (hw : w ∈ T.shell₅ hα hαπ hx) :
    connectedComponentIn (remainder P (Rroot ∪ T.positiveCuts)) w =
      connectedComponentIn (T.shell₅ hα hαπ hx) w := by
  have hsub := T.shell_subset_remainder₆ hlo hhi hα hαπ hgap hx Rroot hroot
  rw [T.component_eq_remainder_shell₅ hα hαπ hx Rroot (hsub hw) hw,inter_eq_right.mpr hsub]
end
end Mo510489
end

-- === MOD: Mo510489.BishopFiniteShellDescent ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem JordanPolygon.compact_bridge₆ (hp : JordanPolygon P) {p q : Plane}
    (hpP : p ∈ P) (hqP : q ∈ P) :
    ∃ K : Set Plane, IsCompact K ∧ IsPreconnected K ∧ K ⊆ P ∧ p ∈ K ∧ q ∈ K := by
  let := (simplyConnected_of_registered hp.2.2.1).simplyConnectedSpace
  let a : P := ⟨p,hpP⟩
  let b : P := ⟨q,hqP⟩
  let γ : Path a b := PathConnectedSpace.somePath a b
  let f (t : unitInterval) : Plane := (γ t).val
  have hf : Continuous f := continuous_subtype_val.comp γ.continuous
  refine ⟨range f,isCompact_range hf,isPreconnected_range hf,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩; exact (γ t).property
  · exact ⟨0,congrArg Subtype.val γ.source⟩
  · exact ⟨1,congrArg Subtype.val γ.target⟩
set_option maxHeartbeats 2000000 in
theorem OpenCutSide₂.cut_meets_bridge₆ {σ : Curve} (A : OpenCutSide₂ P σ)
    {K : Set Plane} (hK : IsPreconnected K) (hKP : K ⊆ P) {p q : Plane}
    (hpK : p ∈ K) (hqK : q ∈ K) (hpW : p ∈ A.outward) (hqW : q ∉ A.outward) :
    (K ∩ cutInterior σ).Nonempty := by
  by_contra h
  have hsub : K ⊆ P \ cutInterior σ := fun w hw => ⟨hKP hw,fun hcut => h ⟨w,hw,hcut⟩⟩
  exact hqW (preconnected_subset_of_open_partition₂ hK A.outward_open A.other_open A.separated
    A.partition hsub ⟨p,hpK,hpW⟩ hqK)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.finite_sides_containing₆
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {p q : Plane} (hpP : p ∈ P) (hqP : q ∈ P)
    (hanchor : ∀ x ∈ activeStopCenters P T.child T.root.val, q ∉ T.actualSide₃ hα hαπ x) :
    {x : T.StopNode | x ∈ activeStopCenters P T.child T.root.val ∧ p ∈ T.actualSide₃ hα hαπ x}.Finite := by
  obtain ⟨K,hK,hconn,hKP,hpK,hqK⟩ := hp.compact_bridge₆ hpP hqP
  obtain ⟨v,hv,hmin⟩ := hK.exists_isMinOn ⟨p,hpK⟩ (continuous_infDist_pt Pᶜ).continuousOn
  let d := clearance P v / 2
  have hd : 0 < d := half_pos (clearance_pos hp.1 hproper (hKP hv))
  have hfin := T.finite_above d hd
  have hinj : InjOn (Subtype.val : T.StopNode → Plane)
      (Subtype.val ⁻¹' ((⋃ n, medialStopLevel T.child T.root.val n) ∩ {z | d ≤ clearance P z})) :=
    Subtype.val_injective.injOn.mono (subset_univ _)
  apply (hfin.preimage hinj).subset
  intro x hx
  change x ∈ activeStopCenters P T.child T.root.val ∧ p ∈ T.actualSide₃ hα hαπ x at hx
  let A := T.activeSignedNode₃ hα hαπ hx.1
  have hpW := hx.2
  have hqW := hanchor x hx.1
  rw [T.actualSide_active₃ hα hαπ hx.1] at hpW hqW
  obtain ⟨w,hwK,hwcut⟩ := (A.chart.toOpenCutSide hα hαπ).cut_meets_bridge₆ hconn hKP hpK hqK hpW hqW
  have hwB := ((T.cuts_spec x).1.2.2.1 A.σ A.σmem).2.2.2.2 hwcut
  have hfloor : d ≤ clearance P x.val := by
    have hle := clearance_le_twice_of_mem_closedBall (ball_subset_closedBall hwB)
    have hm : clearance P v ≤ clearance P w := hmin hwK
    dsimp only [d]
    linarith only [hle,hm]
  obtain ⟨n,hn⟩ := hx.1
  exact ⟨mem_iUnion.mpr ⟨n+1,hn⟩,hfloor⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.exists_shell_of_finite_sides₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {p : Plane} (hpavoid : ∀ γ ∈ T.positiveCuts, p ∉ cutInterior γ)
    (hfin : {x : T.StopNode | x ∈ activeStopCenters P T.child T.root.val ∧ p ∈ T.actualSide₃ hα hαπ x}.Finite)
    (hne : ∃ x ∈ activeStopCenters P T.child T.root.val, p ∈ T.actualSide₃ hα hαπ x) :
    ∃ x : T.StopNode, ∃ hx : x ∈ activeStopCenters P T.child T.root.val, p ∈ T.shell₅ hα hαπ hx := by
  classical
  let S := T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap
  let F : Set T.StopNode := {x | x ∈ activeStopCenters P T.child T.root.val ∧ p ∈ T.actualSide₃ hα hαπ x}
  let f : Finset T.StopNode := hfin.toFinset
  let lower (x : T.StopNode) : Finset T.StopNode := f.filter (fun y => S.side y ⊆ S.side x)
  have hmF (x : T.StopNode) : x ∈ f ↔ x ∈ F := hfin.mem_toFinset
  have hFne : F.Nonempty := by obtain ⟨x,hx,hp⟩ := hne; exact ⟨x,hx,hp⟩
  obtain ⟨x,hx,hmin⟩ := Set.exists_min_image F (fun x => (lower x).card) hfin hFne
  have hxa : x ∈ activeStopCenters P T.child T.root.val := hx.1
  refine ⟨x,hxa,?_⟩
  rw [T.shell_eq_actual_sides₅ hα hαπ hxa]
  refine ⟨hx.2,?_⟩
  intro h
  obtain ⟨y,hy⟩ := mem_iUnion.mp h
  let z := y.val
  have hza := T.child_active₅ hxa y.property
  rcases hy with hz|hz
  · have hzF : z ∈ F := ⟨hza,hz⟩
    have hnest := S.nested x hxa z hza y.property
    have hsub : lower z ⊆ lower x := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht'.1,ht'.2.trans hnest⟩
    have hnot : x ∉ lower z := by
      intro hmem
      obtain ⟨τ,hτ,_⟩ := T.unique_cut_at_active hza
      have hw : τ (1/2) ∈ cutInterior τ := mem_image_of_mem _ (by norm_num)
      have hxw := S.next x hxa z hza y.property τ hτ hw
      exact disjoint_left.mp (S.self z hza τ hτ) hw ((Finset.mem_filter.mp hmem).2 hxw)
    have hxx : x ∈ lower x := Finset.mem_filter.mpr ⟨(hmF x).mpr hx,subset_rfl⟩
    have hins : insert x (lower z) ⊆ lower x := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hxx
      · exact hsub ht
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hnot] at hcard
    exact (Nat.not_succ_le_self _) (hcard.trans (hmin z hzF))
  · obtain ⟨τ,hτ,hw⟩ := mem_iUnion₂.mp hz
    exact hpavoid τ (mem_iUnion₂.mpr ⟨z,hza,hτ⟩) hw
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.root_guard_all_active₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I
    ∀ x ∈ activeStopCenters P T.child T.root.val,
      Disjoint (M '' rootLens c ∪ cutUnion (rootLensCuts M c)) (T.actualSide₃ hα hαπ x) := by
  intro c M x hx
  obtain ⟨n,hn⟩ := hx
  exact ((T.actualStopSideCertificate₃ hlo hhi hα hαπ hgap).avoid_all_levels
    (M '' rootLens c ∪ cutUnion (rootLensCuts M c))
    (fun y hy => T.first_root_protection₃ hlo hhi hα hαπ hgap hAB hpair H y hy) n x hn).1
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.actual_shell_subset_full_remainder₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I
    ∀ x : T.StopNode, ∀ hx : x ∈ activeStopCenters P T.child T.root.val,
      T.shell₅ hα hαπ hx ⊆ remainder P (rootLensCuts M c ∪ T.positiveCuts) := by
  intro c M x hx
  have hG := T.root_guard_all_active₆ hlo hhi hα hαπ hgap hAB hpair H x hx
  exact T.shell_subset_remainder₆ hlo hhi hα hαπ hgap hx (rootLensCuts M c)
    (hG.symm.mono_right (fun _ hw => Or.inr hw))
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.positive_remainder_covered₆
    (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α)
    {A B : Plane} (hAB : A ≠ B) (hpair : medialContacts P T.root.val = {A,B}) {D : ℝ≥0} {t : ℝ}
    (H : IsRootLensComponentFor P (Real.tan α/2) T.root.val A B D
      (fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I)) :
    let c := Real.tan α/2
    let M := fractionalLinearPlane (e₆.symm A*t-2*I*(e₆.symm A-e₆.symm T.root.val)) (e₆.symm A*I) t I
    ∀ p ∈ remainder P (rootLensCuts M c ∪ T.positiveCuts),
      (∃ x ∈ activeStopCenters P T.child T.root.val, p ∈ T.actualSide₃ hα hαπ x) →
      ∃ x : T.StopNode, ∃ hx : x ∈ activeStopCenters P T.child T.root.val, p ∈ T.shell₅ hα hαπ hx := by
  intro c M p hpR hne
  obtain ⟨q,hq⟩ := H.2.2.2.1
  have hqP : q ∈ P := ball_clearance_subset P T.root.val (H.2.2.1 hq)
  have hanchor (x : T.StopNode) (hx : x ∈ activeStopCenters P T.child T.root.val) :
      q ∉ T.actualSide₃ hα hαπ x := fun hw => disjoint_left.mp
    (T.root_guard_all_active₆ hlo hhi hα hαπ hgap hAB hpair H x hx) (Or.inl hq) hw
  have hfin := T.finite_sides_containing₆ hα hαπ hpR.1 hqP hanchor
  exact T.exists_shell_of_finite_sides₆ hlo hhi hα hαπ hgap
    (fun γ hγ hw => hpR.2 (mem_iUnion₂.mpr ⟨γ,Or.inr hγ,hw⟩)) hfin hne
end
end Mo510489
end

-- === MOD: Mo510489.BishopSubtreeCover ===
section
namespace Mo510489
open Set Metric
open OMA.S_mo_510489 (Plane)
noncomputable section
theorem RegularMedialStoppingTree.exists_last_center_before {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (z : medialAxis P) :
    ∃ n, ∃ c ∈ medialStopLevel T.child T.root.val n,
      z.val ∈ uncutMedialSubtree P c (T.child c) ∧ (z.val = c ∨ OutwardMedialStep P T.root.val c z.val) := by
  classical
  obtain ⟨E,htree,hmed,hV,hleaf,hquad⟩ := hp.exists_medialAxis_tree_with_quadratic {T.root.val,z.val}
  let r : E.Vertex := ⟨T.root.val,hV _ (by simp) T.root.property⟩
  let v : E.Vertex := ⟨z.val,hV _ (by simp) z.property⟩
  obtain ⟨p,hpath⟩ := htree.connected.exists_isPath r v
  let H {u v' : E.Vertex} (h : E.graph.Adj u v') := E.quadraticStepOfAdj hquad h
  let g := EmbeddedArcGraph.walkParameter H p
  let N : ℝ := p.length
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hzero : (0:ℝ) ∈ Icc 0 N := ⟨le_rfl,hN⟩
  have hg₀ : g 0 = T.root.val := EmbeddedArcGraph.walkParameter_zero H p
  have hgend : g N = z.val := EmbeddedArcGraph.walkParameter_end H p
  obtain ⟨_,hlip⟩ := EmbeddedArcGraph.walkParameter_lipschitz H p
  have hinj := EmbeddedArcGraph.walkParameter_injective H hpath
  have haxis : MapsTo g (Icc 0 N) (medialAxis P) := fun t ht =>
    medialAxisTree_path_image_subset hmed hleaf (u := r) (v := v) T.root.property.1 z.property.1 hpath
      (EmbeddedArcGraph.walkParameter_mem_walkImage H p ht)
  let f := fun t => clearance P (g t)
  have hf : ContinuousOn f (Icc 0 N) := (continuous_infDist_pt Pᶜ).comp_continuousOn hlip.continuousOn
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,hzero⟩ hf
  have hd : 0 < f u := clearance_pos hp.1 hproper (haxis hu).1
  let S := {t ∈ Icc 0 N | g t ∈ ⋃ n, medialStopLevel T.child T.root.val n}
  have hs : S.Finite := by
    apply (finite_image_iff (hinj.mono fun t (ht : t ∈ S) => ht.1)).mp
    apply (T.finite_above (f u) hd).subset
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨ht.2,hmin ht.1⟩
  have h₀ : (0:ℝ) ∈ S := ⟨hzero,mem_iUnion.mpr ⟨0,by rw [hg₀]; exact rfl⟩⟩
  obtain ⟨t,ht,hmax⟩ := hs.isCompact.exists_isGreatest ⟨0,h₀⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp ht.2
  refine ⟨n,g t,hn,?_,?_⟩
  · have hsub : g '' Icc t N ⊆ medialAxis P \ T.child (g t) := by
      rintro _ ⟨s,hs,rfl⟩
      have hsI : s ∈ Icc 0 N := ⟨ht.1.1.trans hs.1,hs.2⟩
      refine ⟨haxis hsI,?_⟩
      intro hchild
      have hg : g s ∈ medialStopLevel T.child T.root.val (n+1) := mem_iUnion₂.mpr ⟨g t,hn,hchild⟩
      have hst : s = t := le_antisymm (hmax ⟨hsI,mem_iUnion.mpr ⟨n+1,hg⟩⟩) hs.1
      exact ((T.child_spec ⟨g t,haxis ht.1⟩).2.1 (g s) hchild).1.1.2 (congrArg g hst)
    apply (isPreconnected_Icc.image g (hlip.continuousOn.mono (Icc_subset_Icc ht.1.1 le_rfl)))
      |>.subset_connectedComponentIn (mem_image_of_mem g ⟨le_rfl,ht.1.2⟩) hsub
    exact ⟨N,⟨ht.1.2,le_rfl⟩,hgend⟩
  · rcases eq_or_lt_of_le ht.1.2 with he|hlt
    · exact Or.inl (he ▸ hgend.symm)
    refine Or.inr ⟨⟨z.property,fun he => hlt.ne' (hinj ⟨hN,le_rfl⟩ ht.1 (hgend.trans he))⟩,?_⟩
    rcases eq_or_lt_of_le ht.1.1 with he|hpos
    · rw [← he,hg₀,connectedComponentIn_eq_empty]
      exact fun h => h
      exact fun h => h.2 rfl
    · rw [← hgend]
      exact E.walkParameter_earlier_separates_later subset_closure htree
        (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) H hpath hpos hlt le_rfl
theorem RegularMedialStoppingTree.cover_by_subtree_disks {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α) (w : P) :
    ∃ n, ∃ c ∈ medialStopLevel T.child T.root.val n, ∃ z : medialAxis P,
      z.val ∈ uncutMedialSubtree P c (T.child c) ∧ (z.val = c ∨ OutwardMedialStep P T.root.val c z.val) ∧
      w.val ∈ ball z.val (clearance P z.val) := by
  obtain ⟨w,hw⟩ := w
  rw [← hp.iUnion_medialDisks] at hw
  obtain ⟨z,hz,hw⟩ := mem_iUnion₂.mp hw
  obtain ⟨n,c,hc,hu,hs⟩ := T.exists_last_center_before ⟨z,hz⟩
  exact ⟨n,c,hc,⟨z,hz⟩,hu,hs,hw⟩
theorem JordanPolygon.closed_medial_disks_cover_closure {P : Set Plane} (hp : JordanPolygon P)
    {w : Plane} (hw : w ∈ closure P) :
    ∃ c ∈ closure (medialAxis P), w ∈ closedBall c (clearance P c) := by
  let M := closure (medialAxis P)
  have hcompact : IsCompact M :=
    (hp.2.1.subset (show medialAxis P ⊆ P from fun _ h => h.1)).isCompact_closure
  let := isCompact_iff_compactSpace.mp hcompact
  let D := {p : M × Plane | dist p.2 p.1.val ≤ clearance P p.1.val}
  have hD : IsClosed D := isClosed_le (continuous_snd.dist (continuous_subtype_val.comp continuous_fst))
    ((continuous_infDist_pt Pᶜ).comp (continuous_subtype_val.comp continuous_fst))
  have hc := isClosedMap_snd_of_compactSpace D hD
  have hsub : P ⊆ Prod.snd '' D := by
    intro z hz
    have hUnion : z ∈ ⋃ c ∈ medialAxis P, ball c (clearance P c) := hp.iUnion_medialDisks.symm ▸ hz
    obtain ⟨c,hc,hz⟩ := mem_iUnion₂.mp hUnion
    exact ⟨(⟨c,subset_closure hc⟩,z),(mem_ball.mp hz).le,rfl⟩
  obtain ⟨⟨c,z⟩,hcz,rfl⟩ := closure_minimal hsub hc hw
  exact ⟨c.val,c.property,hcz⟩
theorem RegularMedialStoppingTree.boundary_contacts_of_subtrees {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α) :
    ∃ V : Set Plane, V.Finite ∧ ∀ w ∈ frontier P, w ∉ V →
      ∃ n, ∃ c ∈ medialStopLevel T.child T.root.val n, ∃ z : medialAxis P,
        w ∈ medialContacts P z.val ∧ z.val ∈ uncutMedialSubtree P c (T.child c) ∧
        (z.val = c ∨ OutwardMedialStep P T.root.val c z.val) := by
  obtain ⟨_,v,_,hV⟩ := hp.exists_medialAxis_boundary_vertex_cover
  obtain ⟨_,_,_,_,hF,hne,_⟩ := hp.exists_indexed_frontier
  refine ⟨range v,finite_range _,?_⟩
  intro w hw hnot
  obtain ⟨z,hz,hwz⟩ := hp.closed_medial_disks_cover_closure (frontier_subset_closure hw)
  have hP : z ∈ P := by
    by_contra hzP
    have hd : clearance P z = 0 := infDist_zero_of_mem hzP
    have he : w = z := dist_le_zero.mp (hd ▸ mem_closedBall.mp hwz)
    exact hnot (he ▸ hV ⟨hz,hzP⟩)
  have hM := medialAxis_mem_of_mem_closure_of_indexed_frontier hp.1 hproper hF hne hP hz
  have hwP : w ∉ P := disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hw
  have hs : w ∈ sphere z (clearance P z) := mem_sphere.mpr (le_antisymm
    (mem_closedBall.mp hwz) ((infDist_le_dist_of_mem hwP).trans_eq (dist_comm z w)))
  obtain ⟨n,c,hc,hu,ho⟩ := T.exists_last_center_before ⟨z,hM⟩
  exact ⟨n,c,hc,⟨z,hM⟩,⟨hw,hs⟩,hu,ho⟩
theorem RegularMedialStoppingTree.controlled_boundary_contact_cover {P : Set Plane} {hp : JordanPolygon P}
    {hproper : P ≠ univ} {lo hi α : ℝ} (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hhi : hi ≤ 1/2) :
    ∃ E : Set Plane, E.Countable ∧ ∀ w ∈ frontier P, w ∉ E →
      ∃ n, ∃ x : medialAxis P, x.val ∈ medialStopLevel T.child T.root.val n ∧
      ∃ z : ↥(medialAxis P \ {x.val}), w ∈ medialContacts P z.val ∧
        w ∈ rootMedialFarArc hp x.property hproper z ∧
        ControlledMedialDisk hp x.property hproper (T.pole x (medialBranchOf z)) (T.threshold x).toNNReal z := by
  obtain ⟨V,hV,hcov⟩ := T.boundary_contacts_of_subtrees
  obtain ⟨_,_,_,_,hF,_,_⟩ := hp.exists_indexed_frontier
  let stops := ⋃ n, ⋃ c ∈ medialStopLevel T.child T.root.val n, medialContacts P c
  have hs : stops.Countable := countable_iUnion fun n =>
    ((T.level_spec n).1.biUnion fun c _ => (medialContacts_finite_of_indexed_frontier hp.1 hF c).1).countable
  refine ⟨V ∪ stops,hV.countable.union hs,?_⟩
  intro w hw hnot
  obtain ⟨n,c,hc,z,hcontact,hunc,he | hout⟩ := hcov w hw (fun h => hnot (Or.inl h))
  · exact (hnot (Or.inr (mem_iUnion.mpr ⟨n,mem_iUnion₂.mpr ⟨c,hc,he ▸ hcontact⟩⟩))).elim
  · let x : medialAxis P := ⟨c,(T.level_spec n).2.1 hc⟩
    let y : ↥(medialAxis P \ {c}) := ⟨z.val,hout.1⟩
    have hgraph := T.controlled_uncut_branch hhi x (medialBranchOf y) y
      (mem_connectedComponentIn y.property) hout hunc
    exact ⟨n,x,hc,y,hcontact,contact_mem_rootMedialFarArc hp x.property hproper y hcontact,hgraph.2⟩
end
end Mo510489
end

-- === MOD: Mo510489.BishopShellBoundaryOwnership ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
private noncomputable abbrev e₇ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem component_mem_of_closure₇ {S : Set Plane} {x z : Plane}
    (hx : x ∈ S) (hz : z ∈ S) (h : z ∈ closure (connectedComponentIn S x)) :
    z ∈ connectedComponentIn S x := by
  have hc : IsPreconnected (insert z (connectedComponentIn S x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert ..) (insert_subset h subset_closure)
  exact hc.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
    (insert_subset hz (connectedComponentIn_subset _ _)) (mem_insert ..)
set_option maxHeartbeats 2000000 in
theorem frontier_closedBall_contact₇ (ho : IsOpen P) {x w : Plane}
    (hw : w ∈ frontier P) (hb : w ∈ closedBall x (clearance P x)) :
    w ∈ medialContacts P x := by
  have hn : w ∉ P := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr ho) hw h
  exact ⟨hw,mem_sphere.mpr (le_antisymm (mem_closedBall.mp hb)
    ((infDist_le_dist_of_mem hn).trans_eq (dist_comm x w)))⟩
set_option maxHeartbeats 2000000 in
theorem JordanPolygon.closed_disks_cover_closure_restricted₇ (hp : JordanPolygon P)
    {S : Set Plane} (hS : S ⊆ medialAxis P) {w : Plane}
    (hw : w ∈ closure (⋃ z ∈ S, ball z (clearance P z))) :
    ∃ z ∈ closure S, w ∈ closedBall z (clearance P z) := by
  let M := closure S
  have hcompact : IsCompact M :=
    (hp.2.1.subset (hS.trans (fun _ h => h.1))).isCompact_closure
  let := isCompact_iff_compactSpace.mp hcompact
  let D := {p : M × Plane | dist p.2 p.1.val ≤ clearance P p.1.val}
  have hD : IsClosed D := isClosed_le (continuous_snd.dist (continuous_subtype_val.comp continuous_fst))
    ((continuous_infDist_pt Pᶜ).comp (continuous_subtype_val.comp continuous_fst))
  have hc := isClosedMap_snd_of_compactSpace D hD
  have hsub : (⋃ z ∈ S, ball z (clearance P z)) ⊆ Prod.snd '' D := by
    intro v hv
    obtain ⟨z,hz,hv⟩ := mem_iUnion₂.mp hv
    exact ⟨(⟨z,subset_closure hz⟩,v),(mem_ball.mp hv).le,rfl⟩
  obtain ⟨⟨z,v⟩,hz,rfl⟩ := closure_minimal hsub hc hw
  exact ⟨z.val,z.property,hz⟩
set_option maxHeartbeats 2000000 in
theorem SignedGapChart₂.outer_disk_outward_iff₇ {x y z : Plane}
    {hx : x ∈ medialAxis P} {hy : y ∈ medialAxis P \ {x}} {σ : Curve}
    (L : SignedGapChart₂ hp hproper hx hy α σ) (hα : 0 < α) (hαπ : α < Real.pi/2)
    (hz : z ∈ medialAxis P \ {x}) {w : Plane}
    (hw : w ∈ ball z (clearance P z)) (hout : w ∉ ball x (clearance P x)) :
    w ∈ (L.toOpenCutSide hα hαπ).outward ↔ z ∈ connectedComponentIn (medialAxis P \ {x}) y := by
  have hwZ := hp.outer_medialDisk_subset_spokeComponent hx hz hproper ⟨hw,hout⟩
  have hsub : medialAxis P \ {x} ⊆ P \ medialSpokes P x := by
    intro v hv
    refine ⟨hv.1.1,fun h => hv.2 ?_⟩
    exact (medialAxis_ball_maximal hp.1 hproper hv.1
      (ball_clearance_subset_of_mem_medialSpokes hp.1 h) (ball_clearance_subset P x)).1.symm
  constructor
  · intro hW
    change w ∈ actualSignedOutward P x y L.pole L.a L.b α at hW
    rcases hW with h|h
    · exact (hout h.1.2).elim
    · by_contra hn
      exact disjoint_left.mp (hp.spokeComponents_disjoint_of_medial₂ hproper hx hy hz hn) h.2 hwZ
  · intro hb
    have he := connectedComponentIn_eq (connectedComponentIn_mono y hsub hb)
    change w ∈ actualSignedOutward P x y L.pole L.a L.b α
    exact Or.inr ⟨⟨ball_clearance_subset P z hw,hout⟩,he.symm ▸ hwZ⟩
set_option maxHeartbeats 2000000 in
theorem JordanPolygon.mem_uncut_of_parent_sides₇ (hp : JordanPolygon P)
    {x z : Plane} (hx : x ∈ medialAxis P) (hz : z ∈ medialAxis P) (hne : x ≠ z)
    (C : Set Plane) (hside : ∀ c ∈ C, z ∈ connectedComponentIn (medialAxis P \ {c}) x)
    (hxC : x ∉ C) : z ∈ uncutMedialSubtree P x C := by
  classical
  obtain ⟨n,hn,g,K,h₀,h₁,hM,hLip,hInj,_⟩ := hp.exists_simple_quadratic_medial_path hx hz hne
  obtain ⟨E,hE,_,hV,_⟩ := hp.exists_medialAxis_tree {x,z}
  let r : E.Vertex := ⟨x,hV _ (by simp) hx⟩
  let v : E.Vertex := ⟨z,hV _ (by simp) hz⟩
  obtain ⟨p,hp'⟩ := hE.connected.exists_isPath r v
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have htrace := hp.medial_path_image_eq_walkImage hE (r := r) (z := v) hx hp' hN hLip.continuousOn hInj hM h₀ h₁
  have hsub : g '' Icc 0 (n:ℝ) ⊆ medialAxis P \ C := by
    intro w hw
    refine ⟨hM.image_subset hw,?_⟩
    intro hc
    have hn' : x ≠ w := fun he => hxC (he.symm ▸ hc)
    exact E.walkImage_point_separates subset_closure hE
      (fun _ h => hp.no_sphereHomeomorph_subset_closure_medialAxis h) hx hp' (htrace ▸ hw) hn' (hside w hc)
  exact (isPreconnected_Icc.image g hLip.continuousOn).subset_connectedComponentIn
    ⟨0,⟨le_rfl,hN⟩,h₀⟩ hsub ⟨n,⟨hN,le_rfl⟩,h₁⟩
set_option maxHeartbeats 2000000 in
public def ActiveSignedNode₃.uncutBranch₇ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x : T.StopNode} (A : ActiveSignedNode₃ T x) : Set Plane :=
  uncutMedialSubtree P x.val (T.child x.val) ∩ connectedComponentIn (medialAxis P \ {x.val}) A.z.val
set_option maxHeartbeats 2000000 in
public def RegularMedialStoppingTree.shellDiskExterior₇ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (x : T.StopNode) : Set Plane :=
  (closedBall x.val (clearance P x.val))ᶜ ∩ ⋂ y : T.child x.val, (closedBall y.val (clearance P y.val))ᶜ
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shellDiskExterior_open₇ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (x : T.StopNode) : IsOpen (T.shellDiskExterior₇ x) := by
  let : Finite ↥(T.child x.val) := ((T.child_spec ⟨x.val,x.property.1⟩).1).to_subtype
  exact isClosed_closedBall.isOpen_compl.inter (isOpen_iInter_of_finite fun _ => isClosed_closedBall.isOpen_compl)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_disk_cover₇ (T : RegularMedialStoppingTree hp hproper lo hi α)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) {w : Plane}
    (hw : w ∈ T.shellDiskExterior₇ x) :
    w ∈ T.shell₅ hα hαπ hx ↔ ∃ z ∈ (T.activeSignedNode₃ hα hαπ hx).uncutBranch₇,
      w ∈ ball z (clearance P z) := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hxout : w ∉ ball x.val (clearance P x.val) := fun h => hw.1 (ball_subset_closedBall h)
  have hyout (y : T.StopNode) (hy : y.val ∈ T.child x.val) : w ∉ ball y.val (clearance P y.val) :=
    fun h => (mem_iInter.mp hw.2 ⟨y.val,hy⟩) (ball_subset_closedBall h)
  have hnot (z : Plane) (hz : w ∈ ball z (clearance P z)) : z ≠ x.val := by
    intro he; exact hxout (he ▸ hz)
  have hznot (z : Plane) (hz : w ∈ ball z (clearance P z)) (y : T.StopNode) (hy : y.val ∈ T.child x.val) : z ≠ y.val := by
    intro he; exact hyout y hy (he ▸ hz)
  have htest (z : Plane) (hz : z ∈ medialAxis P) (hzw : w ∈ ball z (clearance P z)) :
      w ∈ T.actualSide₃ hα hαπ x ↔ z ∈ connectedComponentIn (medialAxis P \ {x.val}) A.z.val := by
    rw [T.actualSide_active₃ hα hαπ hx]
    exact A.chart.outer_disk_outward_iff₇ hα hαπ ⟨hz,hnot z hzw⟩ hzw hxout
  have hchildtest (z : Plane) (hz : z ∈ medialAxis P) (hzw : w ∈ ball z (clearance P z))
      (y : T.StopNode) (hy : y.val ∈ T.child x.val) :
      w ∉ T.actualSide₃ hα hαπ y ↔ z ∈ connectedComponentIn (medialAxis P \ {y.val}) x.val := by
    let hya := T.child_active₅ hx hy
    let B := T.activeSignedNode₃ hα hαπ hya
    have hstep := ((T.child_spec X).2.1 y.val hy).1
    have hxr := hstep.parent_on_root_side hp T.root.property x.property.1
    have ht : w ∈ T.actualSide₃ hα hαπ y ↔ z ∈ connectedComponentIn (medialAxis P \ {y.val}) B.z.val := by
      rw [T.actualSide_active₃ hα hαπ hya]
      exact B.chart.outer_disk_outward_iff₇ hα hαπ ⟨hz,hznot z hzw y hy⟩ hzw (hyout y hy)
    constructor
    · intro hn
      by_contra hc
      have ho : OutwardMedialStep P T.root.val y.val z := ⟨⟨hz,hznot z hzw y hy⟩,fun h => hc (connectedComponentIn_eq hxr ▸ h)⟩
      obtain ⟨a,b,_,hab⟩ := T.active_pair₃ hya
      exact hn (ht.mpr (hp.outward_branch_unique₃ hproper y.property.1
        ⟨T.root.property,Ne.symm y.property.2⟩ B.outward ho ⟨a,b,hab⟩))
    · intro hc hW
      have hzB := ht.mp hW
      apply B.outward.2
      rw [connectedComponentIn_eq hxr,connectedComponentIn_eq hc,← connectedComponentIn_eq hzB]
      exact mem_connectedComponentIn B.z.property
  rw [T.shell_eq_actual_sides₅ hα hαπ hx]
  constructor
  · rintro ⟨hW,havoid⟩
    have hwP : w ∈ P := by
      have hwA := hW
      rw [T.actualSide_active₃ hα hαπ hx] at hwA
      exact (((A.chart.toOpenCutSide hα hαπ).partition ▸ Or.inl hwA) : w ∈ P \ cutInterior A.σ).1
    have hUnion : w ∈ ⋃ z ∈ medialAxis P, ball z (clearance P z) := hp.iUnion_medialDisks.symm ▸ hwP
    obtain ⟨z,hz,hzw⟩ := mem_iUnion₂.mp hUnion
    have hc (c : Plane) (hcy : c ∈ T.child x.val) : z ∈ connectedComponentIn (medialAxis P \ {c}) x.val := by
      obtain ⟨n,hn⟩ := hx
      have hlevel : c ∈ medialStopLevel T.child T.root.val ((n+1)+1) := mem_iUnion₂.mpr ⟨x.val,hn,hcy⟩
      let y : T.StopNode := ⟨c,T.positive_level_mem_punctured hlevel⟩
      exact (hchildtest z hz hzw y hcy).mp (fun h => havoid (mem_iUnion.mpr ⟨⟨y,hcy⟩,Or.inl h⟩))
    have hxC : x.val ∉ T.child x.val := fun h => ((T.child_spec X).2.1 x.val h).1.1.2 rfl
    exact ⟨z,⟨hp.mem_uncut_of_parent_sides₇ x.property.1 hz (Ne.symm (hnot z hzw)) _ hc hxC,(htest z hz hzw).mp hW⟩,hzw⟩
  · rintro ⟨z,⟨hu,hb⟩,hzw⟩
    have hz := (connectedComponentIn_subset _ _ hb).1
    refine ⟨(htest z hz hzw).mpr hb,?_⟩
    intro h
    obtain ⟨y,hy⟩ := mem_iUnion.mp h
    have hparent := connectedComponentIn_mono x.val (sdiff_subset_sdiff_right (singleton_subset_iff.mpr y.property)) hu
    rcases hy with hW|hcut
    · exact ((hchildtest z hz hzw y.val y.property).mpr hparent) hW
    · obtain ⟨τ,hτ,hwτ⟩ := mem_iUnion₂.mp hcut
      exact hyout y.val y.property (((T.cuts_spec y.val).1.2.2.1 τ hτ).2.2.2.2 hwτ)
set_option maxHeartbeats 2000000 in
theorem OpenCutSide₂.closure_shell_mem₇ {σ : Curve} {ι : Type*} {τ : ι → Curve}
    (A : OpenCutSide₂ P σ) (B : ∀ i, OpenCutSide₂ P (τ i)) {w : Plane}
    (hw : w ∈ closure (A.shell₅ B)) (hwP : w ∈ P) (hσ : w ∉ cutInterior σ)
    (hτ : ∀ i, w ∉ cutInterior (τ i)) : w ∈ A.shell₅ B := by
  have hwA : w ∈ closure A.outward := closure_mono (show A.shell₅ B ⊆ A.outward from sdiff_subset) hw
  have hpart : w ∈ A.outward ∪ A.other := A.partition.symm ▸ ⟨hwP,hσ⟩
  have hA : w ∈ A.outward := hpart.elim id (fun h => (disjoint_left.mp
    (disjoint_open_of_disjoint_closure_side A.other_open A.separated) hwA h).elim)
  rw [A.shell_eq_inter₅ B]
  refine ⟨hA,mem_iInter.mpr fun i => ?_⟩
  have hsub : A.shell₅ B ⊆ (B i).other := by
    rw [A.shell_eq_inter₅ B]
    exact fun _ hv => mem_iInter.mp hv.2 i
  have hwB := closure_mono hsub hw
  have hpartB : w ∈ (B i).outward ∪ (B i).other := (B i).partition.symm ▸ ⟨hwP,hτ i⟩
  exact hpartB.elim (fun h => (disjoint_left.mp
    (disjoint_open_of_disjoint_closure_side (B i).outward_open (B i).separated.symm) hwB h).elim) id
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.frontier_shell_in_incident₇
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) {w : Plane}
    (hw : w ∈ frontier (T.shell₅ hα hαπ hx)) :
    w ∈ frontier P ∨ w ∈ cutUnion (T.cuts x) ∨
      ∃ y : T.StopNode, y.val ∈ T.child x.val ∧ w ∈ cutUnion (T.cuts y) := by
  classical
  let A := T.activeSignedNode₃ hα hαπ hx
  let J := {y : T.StopNode // y.val ∈ T.child x.val}
  let B (y : J) := T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)
  let U := A.chart.toOpenCutSide hα hαπ
  let V (y : J) := (B y).chart.toOpenCutSide hα hαπ
  have hcl : w ∈ closure (U.shell₅ V) := frontier_subset_closure hw
  have hsub : U.shell₅ V ⊆ P := by
    intro v hv
    have hvP : v ∈ P \ cutInterior A.σ := U.partition ▸ Or.inl hv.1
    exact hvP.1
  have hwclP := closure_mono hsub hcl
  by_cases hP : w ∈ frontier P
  · exact Or.inl hP
  have hwP : w ∈ P := by
    by_contra hn
    exact hP (by rw [frontier,hp.1.interior_eq]; exact ⟨hwclP,hn⟩)
  by_cases hA : w ∈ cutInterior A.σ
  · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨A.σ,A.σmem,hA⟩))
  by_cases hB : ∃ y : J, w ∈ cutInterior (B y).σ
  · obtain ⟨y,hy⟩ := hB
    exact Or.inr (Or.inr ⟨y.val,y.property,mem_iUnion₂.mpr ⟨(B y).σ,(B y).σmem,hy⟩⟩)
  have hmem := U.closure_shell_mem₇ V hcl hwP hA (fun i h => hB ⟨i,h⟩)
  have hno : w ∉ T.shell₅ hα hαπ hx := by
    rw [frontier,(T.shell_open₆ hα hαπ hx).interior_eq] at hw
    exact hw.2
  exact (hno hmem).elim
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_boundary_contact₇
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) {w : Plane}
    (hwQ : w ∈ closure (T.shell₅ hα hαπ hx)) (hwF : w ∈ frontier P)
    (hwleaf : w ∉ closure (medialAxis P)) (hwx : w ∉ medialContacts P x.val)
    (hwy : ∀ y ∈ T.child x.val, w ∉ medialContacts P y) :
    ∃ z ∈ (T.activeSignedNode₃ hα hαπ hx).uncutBranch₇,
      w ∈ medialContacts P z ∧
      ball z (clearance P z) ∩ T.shellDiskExterior₇ x ⊆ T.shell₅ hα hαπ hx := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let S := A.uncutBranch₇
  let U := T.shellDiskExterior₇ x
  have hS : S ⊆ medialAxis P := fun _ hz => (connectedComponentIn_subset _ _ hz.2).1
  have hwU : w ∈ U := by
    refine ⟨fun h => hwx (frontier_closedBall_contact₇ hp.1 hwF h),mem_iInter.mpr fun y h => ?_⟩
    exact hwy y.val y.property (frontier_closedBall_contact₇ hp.1 hwF h)
  have hU := T.shellDiskExterior_open₇ x
  have hwcl : w ∈ closure (⋃ z ∈ S, ball z (clearance P z)) := by
    apply mem_closure_iff_nhds.mpr
    intro N hN
    obtain ⟨v,hv,hvQ⟩ := mem_closure_iff_nhds.mp hwQ (N ∩ U) (inter_mem hN (hU.mem_nhds hwU))
    obtain ⟨z,hz,hvB⟩ := (T.shell_disk_cover₇ hα hαπ hx hv.2).mp hvQ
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
  have hzx : z ≠ x.val := fun h => hwx (h ▸ hcontact)
  have hzchild : z ∉ T.child x.val := fun h => hwy z h hcontact
  have hxchild : x.val ∉ T.child x.val := fun h => ((T.child_spec ⟨x.val,x.property.1⟩).2.1 x.val h).1.1.2 rfl
  have hu : z ∈ uncutMedialSubtree P x.val (T.child x.val) :=
    component_mem_of_closure₇ ⟨x.property.1,hxchild⟩ ⟨hzM,hzchild⟩ (closure_mono inter_subset_left hz)
  have hb : z ∈ connectedComponentIn (medialAxis P \ {x.val}) A.z.val :=
    component_mem_of_closure₇ A.z.property ⟨hzM,hzx⟩ (closure_mono inter_subset_right hz)
  refine ⟨z,⟨hu,hb⟩,hcontact,?_⟩
  intro v hv
  exact (T.shell_disk_cover₇ hα hαπ hx hv.2).mpr ⟨z,⟨hu,hb⟩,hv.1⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_boundary_finite_exceptions₇
    (T : RegularMedialStoppingTree hp hproper lo hi α) (x : T.StopNode) :
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ frontier P, w ∉ E →
      w ∉ closure (medialAxis P) ∧ w ∉ medialContacts P x.val ∧
        ∀ y ∈ T.child x.val, w ∉ medialContacts P y := by
  obtain ⟨_,v,_,hV⟩ := hp.exists_medialAxis_boundary_vertex_cover
  obtain ⟨_,_,_,_,hF,_,_⟩ := hp.exists_indexed_frontier
  let E := range v ∪ medialContacts P x.val ∪ ⋃ y ∈ T.child x.val, medialContacts P y
  have hE : E.Finite := ((finite_range v).union (medialContacts_finite_of_indexed_frontier hp.1 hF x.val).1).union
    (((T.child_spec ⟨x.val,x.property.1⟩).1).biUnion fun y _ => (medialContacts_finite_of_indexed_frontier hp.1 hF y).1)
  refine ⟨E,hE,fun w hw hn => ⟨?_,?_,?_⟩⟩
  · intro h
    exact hn (Or.inl (Or.inl (hV ⟨h,fun hP => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hw hP⟩)))
  · exact fun h => hn (Or.inl (Or.inr h))
  · exact fun y hy h => hn (Or.inr (mem_iUnion₂.mpr ⟨y,hy,h⟩))
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_boundary_controlled₇
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ closure (T.shell₅ hα hαπ hx), w ∈ frontier P → w ∉ E →
      ∃ z : ↥(medialAxis P \ {x.val}), z.val ∈ A.uncutBranch₇ ∧
        w ∈ medialContacts P z.val ∧
        w ∈ rootMedialFarArc hp x.property.1 hproper z ∧
        ControlledMedialDisk hp x.property.1 hproper A.chart.pole (T.threshold ⟨x.val,x.property.1⟩).toNNReal z ∧
        (signedSupportChart x.val A.chart.pole w - bishopDiskCenter (e₇.symm x.val) (e₇.symm A.chart.pole)
          (e₇.symm z.val) (clearance P z.val)).im < 0 ∧
        ball z.val (clearance P z.val) ∩ T.shellDiskExterior₇ x ⊆ T.shell₅ hα hαπ hx := by
  intro A
  obtain ⟨E,hE,hExc⟩ := T.shell_boundary_finite_exceptions₇ x
  refine ⟨E,hE,?_⟩
  intro w hwQ hwF hwn
  obtain ⟨hwl,hwx,hwy⟩ := hExc w hwF hwn
  obtain ⟨z,hz,hcontact,hlocal⟩ := T.shell_boundary_contact₇ hα hαπ hx hwQ hwF hwl hwx hwy
  let Z : ↥(medialAxis P \ {x.val}) := ⟨z,connectedComponentIn_subset _ _ hz.2⟩
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have ho : OutwardMedialStep P T.root.val x.val z := by
    refine ⟨Z.property,?_⟩
    intro h
    apply A.outward.2
    rw [connectedComponentIn_eq h,← connectedComponentIn_eq hz.2]
    exact mem_connectedComponentIn A.z.property
  have hbranch : medialBranchOf Z = medialBranchOf A.z := Subtype.ext (connectedComponentIn_eq hz.2).symm
  have hpole : A.chart.pole = T.pole X (medialBranchOf Z) := by rw [A.pole_eq,hbranch]
  have hctl := (T.controlled_uncut_branch hhi X (medialBranchOf Z) Z (mem_connectedComponentIn Z.property) ho hz.1).2
  have hfar := contact_mem_rootMedialFarArc hp X.property hproper Z hcontact
  have hneg := T.uncut_farArc_lower₆ hhi X Z ho hz.1 w hfar
  refine ⟨Z,hz,hcontact,hfar,?_,?_,hlocal⟩
  · rw [hpole]; exact hctl
  · rw [hpole]; exact hneg
end
end Mo510489
end

-- === MOD: Mo510489.BishopBoundaryGraphCriterion ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
public def SteepUp₇ (K : ℝ≥0) (d : ℂ) : Prop := (K:ℝ)*|d.re| < d.im
set_option maxHeartbeats 2000000 in
public def BackwardExterior₇ (K : ℝ≥0) (Q C E : Set ℂ) : Prop :=
  ∀ w ∈ frontier Q, w ∈ C → w ∉ E → ∀ d : ℂ, SteepUp₇ K d →
    ∃ δ > 0, ∀ s ∈ Ioo (0:ℝ) δ, w-(s:ℂ)*d ∉ Q
set_option maxHeartbeats 2000000 in
theorem no_exit_steep_segment₇ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hlocal : BackwardExterior₇ K Q C E)
    {a d : ℂ} (ha : a ∈ Q) (hd : SteepUp₇ K d)
    (hC : ∀ t ∈ Icc (0:ℝ) 1, a+(t:ℂ)*d ∈ C)
    (havoid : ∀ t ∈ Icc (0:ℝ) 1, a+(t:ℂ)*d ∉ E) : a+d ∈ Q := by
  by_contra hend
  let g (t : ℝ) := a+(t:ℂ)*d
  have hg : Continuous g := by dsimp [g]; fun_prop
  let S := Icc (0:ℝ) 1 ∩ g ⁻¹' Qᶜ
  have hS : IsCompact S := isCompact_Icc.inter_right (hQ.isClosed_compl.preimage hg)
  have hne : S.Nonempty := ⟨1,⟨by norm_num,le_rfl⟩,by simpa [g] using hend⟩
  obtain ⟨t,ht,hmin⟩ := hS.exists_isLeast hne
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht.1.1 ?_
    intro h
    have hn : g t ∉ Q := ht.2
    rw [← h] at hn
    exact hn (by simpa [g] using ha)
  have hbefore : g '' Ioo (0:ℝ) t ⊆ Q := by
    rintro _ ⟨s,hs,rfl⟩
    by_contra hn
    exact hs.2.not_ge (hmin ⟨⟨hs.1.le,hs.2.le.trans ht.1.2⟩,hn⟩)
  have htcl : t ∈ closure (Ioo (0:ℝ) t) := by
    rw [closure_Ioo htpos.ne]; exact ⟨htpos.le,le_rfl⟩
  have hwcl : g t ∈ closure Q := closure_mono hbefore
    (image_closure_subset_closure_image hg (mem_image_of_mem g htcl))
  have hwF : g t ∈ frontier Q := by
    rw [frontier,hQ.interior_eq]; exact ⟨hwcl,ht.2⟩
  obtain ⟨δ,hδ,hback⟩ := hlocal (g t) hwF (hC t ht.1) (havoid t ht.1) d hd
  let s := min (t/2) (δ/2)
  have hs : 0 < s := lt_min (half_pos htpos) (half_pos hδ)
  have hst : s < t := (min_le_left _ _).trans_lt (by linarith)
  have hsd : s < δ := (min_le_right _ _).trans_lt (by linarith)
  have hmem := hbefore (mem_image_of_mem g (show t-s ∈ Ioo (0:ℝ) t from ⟨sub_pos.mpr hst,by linarith⟩))
  have he : g (t-s) = g t-(s:ℂ)*d := by dsimp [g]; push_cast; ring
  exact hback s ⟨hs,hsd⟩ (he ▸ hmem)
set_option maxHeartbeats 2000000 in
theorem steep_cone_subset_closure₇ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hC : IsOpen C) (hc : Convex ℝ C) (hsub : Q ⊆ C)
    (hE : E.Finite) (hlocal : BackwardExterior₇ K Q C E)
    {a b : ℂ} (ha : a ∈ Q) (hb : b ∈ C) (hd : SteepUp₇ K (b-a)) : b ∈ closure Q := by
  classical
  by_contra hn
  let d := b-a
  have hdi : 0 < d.im := lt_of_le_of_lt (mul_nonneg K.coe_nonneg (abs_nonneg _)) hd
  let fa (s : ℝ) := a+(s:ℂ)
  let fb (s : ℝ) := b+(s:ℂ)
  have hfa : Continuous fa := by dsimp [fa]; fun_prop
  have hfb : Continuous fb := by dsimp [fb]; fun_prop
  let U := fa ⁻¹' Q ∩ fb ⁻¹' (C \ closure Q)
  have hU : IsOpen U := (hQ.preimage hfa).inter ((hC.sdiff isClosed_closure).preimage hfb)
  have h0 : (0:ℝ) ∈ U := by simpa [U,fa,fb] using And.intro ha (And.intro hb hn)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let L (w : ℂ) := d.im*w.re-d.re*w.im
  let bad := (fun w : ℂ => (L w-L a)/d.im) '' E
  have hbad : bad.Finite := hE.image _
  obtain ⟨s,hs,hnot⟩ := (Ioo_infinite (show -δ < δ by linarith)).exists_notMem_finset hbad.toFinset
  have hsU : s ∈ U := hball (by rw [mem_ball,Real.dist_eq,sub_zero]; exact abs_lt.mpr hs)
  have ha' : fa s ∈ Q := hsU.1
  have hb' : fb s ∈ C \ closure Q := hsU.2
  have he : fa s+d = fb s := by dsimp [fa,fb,d]; ring
  have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : fa s+(t:ℂ)*d ∈ C := by
    have hh := hc.segment_subset (hsub ha') hb'.1 (lineMap_mem_segment ℝ (fa s) (fb s) ht)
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
  have hmem := no_exit_steep_segment₇ hQ hlocal ha' hd hseg hmiss
  exact hb'.2 (subset_closure (he ▸ hmem))
set_option maxHeartbeats 2000000 in
theorem steep_cone_subset₇ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hreg : interior (closure Q) = Q)
    (hC : IsOpen C) (hc : Convex ℝ C) (hsub : Q ⊆ C)
    (hE : E.Finite) (hlocal : BackwardExterior₇ K Q C E)
    {a b : ℂ} (ha : a ∈ Q) (hb : b ∈ C) (hd : SteepUp₇ K (b-a)) : b ∈ Q := by
  let V := {w : ℂ | w ∈ C ∧ SteepUp₇ K (w-a)}
  have hdir : IsOpen {w : ℂ | SteepUp₇ K (w-a)} := by
    change IsOpen {w : ℂ | (K:ℝ)*|(w-a).re| < (w-a).im}
    exact isOpen_lt (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const)).abs)
      (Complex.continuous_im.comp (continuous_id.sub continuous_const))
  have hV : IsOpen V := hC.inter hdir
  have hVC : V ⊆ closure Q := fun w hw => steep_cone_subset_closure₇ hQ hC hc hsub hE hlocal ha hw.1 hw.2
  rw [← hreg]
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hV.mem_nhds (show b ∈ V from ⟨hb,hd⟩)) hVC)
set_option maxHeartbeats 2000000 in
theorem graph_of_steep_cones₇ {Q : Set ℂ} (K : ℝ≥0) (H : ℝ → ℝ)
    (hQ : IsOpen Q)
    (hsub : ∀ z ∈ Q, z.re ∈ Ioo (0:ℝ) 1 ∧ z.im < H z.re)
    (hne : ∀ u ∈ Ioo (0:ℝ) 1, ∃ v : ℝ, (⟨u,v⟩:ℂ) ∈ Q)
    (hbounded : ∀ u ∈ Ioo (0:ℝ) 1, BddBelow {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q})
    (hcone : ∀ a ∈ Q, ∀ b : ℂ, b.re ∈ Ioo (0:ℝ) 1 → b.im < H b.re →
      SteepUp₇ K (b-a) → b ∈ Q) :
    ∃ f : ℝ → ℝ, LipschitzOnWith K f (Ioo 0 1) ∧
      Q = {z : ℂ | z.re ∈ Ioo (0:ℝ) 1 ∧ f z.re < z.im ∧ z.im < H z.re} := by
  let S (u : ℝ) := {v : ℝ | (⟨u,v⟩:ℂ) ∈ Q}
  let f (u : ℝ) := sInf (S u)
  have hSn (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : (S u).Nonempty := hne u hu
  have hfmin (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) {v : ℝ} (hv : v ∈ S u) : f u ≤ v :=
    csInf_le (hbounded u hu) hv
  have hnear (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) {v : ℝ} (hv : f u < v) : ∃ s ∈ S u, s < v := by
    by_contra hn
    have hle : v ≤ f u := le_csInf (hSn u hu) (fun s hs => le_of_not_gt (fun h => hn ⟨s,hs,h⟩))
    exact hv.not_ge hle
  have hbelow (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : f u < H u := by
    obtain ⟨v,hv⟩ := hSn u hu
    exact (hfmin u hu hv).trans_lt (hsub (⟨u,v⟩:ℂ) hv).2
  have hstrict (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) {v : ℝ} (hv : v ∈ S u) : f u < v := by
    let g (t : ℝ) := (u:ℂ)+(t:ℂ)*I
    have hg : Continuous g := by dsimp [g]; fun_prop
    have he (t : ℝ) : g t = (⟨u,t⟩:ℂ) := by apply Complex.ext <;> simp [g,Complex.mul_re,Complex.mul_im]
    have hopen : IsOpen (S u) := by
      have hh : S u = g ⁻¹' Q := by ext t; simp only [S,mem_setOf_eq,mem_preimage,he]
      rw [hh]; exact hQ.preimage hg
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen v hv
    have hs : v-ε/2 ∈ S u := hball (by rw [mem_ball,Real.dist_eq,show v-ε/2-v = -(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]; linarith)
    exact (hfmin u hu hs).trans_lt (by linarith)
  have hmem (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (v : ℝ) (hv : f u < v) (hvH : v < H u) : (⟨u,v⟩:ℂ) ∈ Q := by
    obtain ⟨s,hs,hsv⟩ := hnear u hu hv
    apply hcone (⟨u,s⟩:ℂ) hs (⟨u,v⟩:ℂ) hu hvH
    unfold SteepUp₇
    simp only [Complex.sub_re,Complex.sub_im,sub_self,abs_zero,mul_zero]
    exact sub_pos.mpr hsv
  have hslope (u v : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) : f v-f u ≤ (K:ℝ)*|v-u| := by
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

-- === MOD: Mo510489.BishopShellRegularity ===
section
namespace Mo510489
open Set Metric Complex Filter
open OMA.S_mo_510489
noncomputable section
private noncomputable abbrev e₈ := Complex.orthonormalBasisOneI.repr
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem JordanPolygon.regular_open₈ (hp : JordanPolygon P) : interior (closure P) = P := by
  obtain ⟨F,hF⟩ := hp.exists_planeHomeomorph_image_ball
  rw [← hF,← F.image_closure,← F.image_interior,closure_ball _ (by norm_num : (1:ℝ) ≠ 0),interior_closedBall]
  all_goals norm_num
set_option maxHeartbeats 2000000 in
theorem SignedGapChart₂.other_accumulates₈ {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ)
    (hα : 0 < α) (hαπ : α < Real.pi/2) :
    cutInterior σ ⊆ closure (L.toOpenCutSide hα hαπ).other := by
  intro w hw
  let s := L.pole
  let u := signedSupportChart x s w
  have hr := clearance_pos hp.1 hproper hx.1
  have hs := chart_pole_ne_center₂ hr L.pole_mem.1
  have hb := (L.cut_zero hα hαπ).1 hw
  have hui : 0 < u.im := chart_ball_im₂ L.pole_mem.1 hb
  have hws : w ≠ s := fun h => (mem_ball.mp hb).ne (h.symm ▸ mem_sphere.mp L.pole_mem.1)
  have hz := (L.cut_zero hα hαπ).2 w hb |>.mpr hw
  rw [chart_ball_polynomial₂ L.pole_mem.1 hb] at hz
  have hzero : orientedTopBarrier L.a L.b α u = 0 :=
    (mul_eq_zero.mp hz).resolve_left (Complex.normSq_pos.mpr (sub_ne_zero.mpr (e₈.symm.injective.ne hws))).ne'
  let q (t : ℝ) := u+(t:ℂ)*I
  let f (t : ℝ) := e₈ (bishopMobiusInverse (e₈.symm x) (e₈.symm s) (q t))
  have hqr (t : ℝ) : (q t).re = u.re := by simp [q,Complex.mul_re]
  have hqi (t : ℝ) : (q t).im = u.im+t := by simp [q,Complex.mul_im]
  have hqn (t : ℝ) (ht : 0 ≤ t) : q t ≠ -I := by
    intro he
    have hh := hqi t
    rw [he,Complex.neg_im,Complex.I_im] at hh
    linarith
  have hqc : Continuous q := by dsimp [q]; fun_prop
  have hfc : ContinuousOn f (Icc 0 1) := by
    apply e₈.continuous.comp_continuousOn
    unfold bishopMobiusInverse
    apply continuousOn_const.sub
    apply continuousOn_const.div ((hqc.add continuous_const).continuousOn)
    intro t ht he
    exact hqn t ht.1 (eq_neg_of_add_eq_zero_left he)
  have hJ (t : ℝ) (ht : 0 ≤ t) : signedSupportChart x s (f t) = q t := by
    unfold signedSupportChart f
    rw [e₈.symm_apply_apply,bishopMobius_bishopMobiusInverse hs (hqn t ht)]
  have hf0 : f 0 = w := by
    have hq0 : q 0 = u := by simp [q]
    dsimp only [f]
    rw [hq0]
    exact chart_inverse₂ hr L.pole_mem.1 hws
  have hmap : f '' Ioo (0:ℝ) 1 ⊆ (L.toOpenCutSide hα hαπ).other := by
    rintro _ ⟨t,ht,rfl⟩
    have hfs : f t ≠ s := by
      intro he
      apply bishopMobiusInverse_ne_pole hs (hqn t ht.1.le)
      exact e₈.injective (he.trans (e₈.apply_symm_apply s).symm)
    have hti : 0 < (q t).im := by rw [hqi]; linarith [ht.1]
    have hball : f t ∈ ball x (clearance P x) := by
      have him : 0 < (signedSupportChart x s (f t)).im := by rw [hJ t ht.1.le]; exact hti
      have h := (bishopMobius_im_pos_iff (e₈.symm.injective.ne hfs)).mp him
      rw [chart_norm_radius₂ L.pole_mem.1,← dist_eq_norm,e₈.symm.isometry.dist_eq] at h
      exact mem_ball.mpr h
    have hdec := vertical_barrier_decreases₂ (u := u.re) L.ab hα hαπ hui.le
      (show u.im < u.im+t by linarith [ht.1])
    have heU : (⟨u.re,u.im⟩:ℂ) = u := Complex.ext rfl rfl
    have heQ : (⟨u.re,u.im+t⟩:ℂ) = q t := Complex.ext (hqr t).symm (hqi t).symm
    rw [heQ,heU,hzero] at hdec
    change f t ∈ actualSignedOther P x y s L.a L.b α
    refine Or.inl ⟨⟨ball_clearance_subset P x hball,hball⟩,?_⟩
    dsimp only [s]
    simp only [Set.mem_setOf_eq]
    rw [chart_ball_polynomial₂ L.pole_mem.1 hball,hJ t ht.1.le]
    exact mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr (sub_ne_zero.mpr (e₈.symm.injective.ne hfs))) hdec
  have hfcl : ContinuousOn f (closure (Ioo (0:ℝ) 1)) := by
    rw [closure_Ioo zero_ne_one]; exact hfc
  have hm : w ∈ f '' closure (Ioo (0:ℝ) 1) := ⟨0,by rw [closure_Ioo zero_ne_one]; norm_num,hf0⟩
  exact closure_mono hmap (hfcl.image_closure hm)
set_option maxHeartbeats 2000000 in
theorem OpenCutSide₂.shell_regular₈ {σ : Curve} {ι : Type*} {τ : ι → Curve}
    (A : OpenCutSide₂ P σ) (B : ∀ i, OpenCutSide₂ P (τ i))
    (hP : interior (closure P) = P) (hQ : IsOpen (A.shell₅ B))
    (hother : cutInterior σ ⊆ closure A.other) : interior (closure (A.shell₅ B)) = A.shell₅ B := by
  let Q := A.shell₅ B
  have hQA : Q ⊆ A.outward := sdiff_subset
  have hQP : Q ⊆ P := fun w hw => (show w ∈ P \ cutInterior σ from A.partition ▸ Or.inl (hQA hw)).1
  have hQB (i : ι) : Q ⊆ (B i).other := by
    intro w hw
    have hh : w ∈ A.outward ∩ ⋂ j, (B j).other := A.shell_eq_inter₅ B ▸ hw
    exact mem_iInter.mp hh.2 i
  apply Subset.antisymm
  · intro w hw
    have hwP : w ∈ P := hP ▸ interior_mono (closure_mono hQP) hw
    have hwcl : w ∈ closure Q := interior_subset hw
    have hmiss (O : Set Plane) (hO : IsOpen O) (hd : Disjoint Q O) : w ∉ closure O := by
      intro ho
      have hd' := disjoint_open_of_disjoint_closure_side hO hd
      have hd'' : Disjoint O (interior (closure Q)) := hd'.symm.mono_right interior_subset
      exact disjoint_left.mp (disjoint_open_of_disjoint_closure_side isOpen_interior hd'') ho hw
    apply A.closure_shell_mem₇ B hwcl hwP
    · exact fun h => hmiss A.other A.other_open (A.separated.mono_left hQA) (hother h)
    · intro i h
      exact hmiss (B i).outward (B i).outward_open ((B i).separated.symm.mono_left (hQB i)) ((B i).accumulates h)
  · calc Q = interior Q := hQ.interior_eq.symm
      _ ⊆ interior (closure Q) := interior_mono subset_closure
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_regular_open₈
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    interior (closure (T.shell₅ hα hαπ hx)) = T.shell₅ hα hαπ hx := by
  let A := T.activeSignedNode₃ hα hαπ hx
  let J := {y : T.StopNode // y.val ∈ T.child x.val}
  let B (y : J) := (T.activeSignedNode₃ hα hαπ (T.child_active₅ hx y.property)).chart.toOpenCutSide hα hαπ
  change interior (closure ((A.chart.toOpenCutSide hα hαπ).shell₅ B)) = _
  exact (A.chart.toOpenCutSide hα hαπ).shell_regular₈ B hp.regular_open₈
    (T.shell_open₆ hα hαπ hx) (A.chart.other_accumulates₈ hα hαπ)
end
end Mo510489
end

-- === MOD: Mo510489.BishopShellForwardSupport ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
theorem lower_disk_forward₈ {C w d : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : w ∈ sphere C R) (hneg : (w-C).im < 0)
    (hstrip : |(w-C).re| ≤ R/2) (hd : |d.re| < d.im) :
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, w+(t:ℂ)*d ∈ ball C R := by
  let p := w-C
  have hp : p.re^2+p.im^2 = R^2 := by
    have h := congrArg (fun x : ℝ => x^2) (mem_sphere.mp hw)
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply] at h
    simpa [p,pow_two] using h
  have hmag : R/2 ≤ -p.im := by
    by_contra! hn
    have hx := (sq_le_sq₀ (abs_nonneg p.re) (half_pos hR).le).mpr hstrip
    rw [sq_abs] at hx
    have hy := (sq_lt_sq₀ (neg_pos.mpr hneg).le (half_pos hR).le).mpr hn
    nlinarith only [hp,hx,hy,sq_pos_of_pos hR]
  have hdi : 0 < d.im := (abs_nonneg _).trans_lt hd
  let D := p.re*d.re+p.im*d.im
  have hdprod : p.re*d.re ≤ (R/2)*|d.re| := calc
    _ ≤ |p.re*d.re| := le_abs_self _
    _ = |p.re| * |d.re| := abs_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_right hstrip (abs_nonneg _)
  have hdot : D < 0 := by
    dsimp [D]
    nlinarith only [hdprod,mul_le_mul_of_nonneg_right hmag hdi.le,
      mul_lt_mul_of_pos_left hd (half_pos hR)]
  have hdne : d ≠ 0 := fun h => by rw [h,Complex.zero_im] at hdi; exact hdi.false
  have hnorm : 0 < normSq d := Complex.normSq_pos.mpr hdne
  let δ := -D/normSq d
  refine ⟨δ,div_pos (neg_pos.mpr hdot) hnorm,?_⟩
  intro t ht
  have hstep : t*normSq d < -D := (lt_div_iff₀ hnorm).mp ht.2
  have he : normSq (w+(t:ℂ)*d-C) = R^2+2*t*D+t^2*normSq d := by
    have hp' : w-C=p := rfl
    rw [show w+(t:ℂ)*d-C=p+(t:ℂ)*d by linear_combination hp']
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,D]
    nlinarith only [hp]
  have hsq : normSq (w+(t:ℂ)*d-C) < R^2 := by
    rw [he]
    nlinarith only [mul_lt_mul_of_pos_left hstep ht.1,mul_neg_of_pos_of_neg ht.1 hdot]
  rw [mem_ball,dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hR.le).mp
  rwa [Complex.sq_norm]
set_option maxHeartbeats 2000000 in
theorem chart_forward_from_disk₈ {P U Q D : Set Plane} {x s w : Plane} {C d : ℂ} {R : ℝ}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x)) (hws : w ≠ s)
    (hU : IsOpen U) (hwU : w ∈ U) (hD : s ∉ D)
    (himage : signedSupportChart x s '' D = ball C R) (hlocal : D ∩ U ⊆ Q)
    (hR : 0 < R) (hball : signedSupportChart x s w ∈ sphere C R)
    (hneg : (signedSupportChart x s w-C).im < 0)
    (hstrip : |(signedSupportChart x s w-C).re| ≤ R/2) (hd : |d.re| < d.im) :
    ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, signedSupportChart x s w+(t:ℂ)*d ∈ signedSupportChart x s '' Q := by
  let u := signedSupportChart x s w
  let g (t : ℝ) := u+(t:ℂ)*d
  let f (t : ℝ) := e₈ (bishopMobiusInverse (e₈.symm x) (e₈.symm s) (g t))
  have hu : u ≠ -I := by
    intro he
    have hh := chart_inverse₂ hr hs hws
    change e₈ (bishopMobiusInverse (e₈.symm x) (e₈.symm s) u) = w at hh
    rw [he] at hh
    have hzero : bishopMobiusInverse (e₈.symm x) (e₈.symm s) (-I) = e₈.symm s := by
      simp [bishopMobiusInverse]
    rw [hzero,e₈.apply_symm_apply] at hh
    exact hws hh.symm
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hg0 : g 0 = u := by simp [g]
  have hf0 : f 0 = w := by
    dsimp only [f]; rw [hg0]; exact chart_inverse₂ hr hs hws
  have hn : g 0+I ≠ 0 := by rw [hg0]; exact fun h => hu (eq_neg_of_add_eq_zero_left h)
  have hf : ContinuousAt f 0 := by
    apply e₈.continuous.continuousAt.comp
    unfold bishopMobiusInverse
    exact continuousAt_const.sub (continuousAt_const.div ((hg.add continuous_const).continuousAt) hn)
  have hnh : f ⁻¹' U ∈ 𝓝 (0:ℝ) := hf.preimage_mem_nhds (hU.mem_nhds (hf0.symm ▸ hwU))
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hnh
  obtain ⟨δ,hδ,hδD⟩ := lower_disk_forward₈ hR hball hneg hstrip hd
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro t ht
  have htD := hδD t ⟨ht.1,ht.2.trans_le (min_le_right ..)⟩
  obtain ⟨v,hv,he⟩ := himage.symm ▸ htD
  have hvs : v ≠ s := fun h => hD (h ▸ hv)
  have hfV : f t = v := by
    change signedSupportChart x s v = g t at he
    dsimp only [f]; rw [← he]; exact chart_inverse₂ hr hs hvs
  have htU : t ∈ f ⁻¹' U := hεU (by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_left ..))
  have hvU : v ∈ U := hfV ▸ htU
  exact ⟨v,hlocal ⟨hv,hvU⟩,he⟩
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_polygon_forward₈
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hlo : 0 < lo) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    ∃ E : Set Plane, E.Finite ∧ ∀ w ∈ closure (T.shell₅ hα hαπ hx), w ∈ frontier P → w ∉ E →
      ∀ d : ℂ, |d.re| < d.im → ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, J w+(t:ℂ)*d ∈ J '' T.shell₅ hα hαπ hx := by
  intro A J
  obtain ⟨E,hE,hctl⟩ := T.shell_boundary_controlled₇ hhi hα hαπ hx
  obtain ⟨F,hF,hExc⟩ := T.shell_boundary_finite_exceptions₇ x
  refine ⟨E∪F,hE.union hF,?_⟩
  intro w hw hwF hwEF d hd
  obtain ⟨_,hwx,hwy⟩ := hExc w hwF (fun h => hwEF (Or.inr h))
  obtain ⟨z,hz,_,hfar,hctrl,hneg,hlocal⟩ := hctl w hw hwF (fun h => hwEF (Or.inl h))
  let U := T.shellDiskExterior₇ x
  let C := bishopDiskCenter (e₈.symm x.val) (e₈.symm A.chart.pole) (e₈.symm z.val) (clearance P z.val)
  let R := bishopDiskRadius (e₈.symm x.val) (e₈.symm A.chart.pole) (e₈.symm z.val) (clearance P z.val)
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  have hθ : 0 ≤ T.threshold X := (hlo.trans (T.threshold_bounds X).1).le
  have hκ : ((T.threshold X).toNNReal:ℝ) ≤ 1/2 := by
    rw [Real.coe_toNNReal _ hθ]; exact (T.threshold_bounds X).2.le.trans hhi
  have hwU : w ∈ U := by
    refine ⟨fun h => hwx (frontier_closedBall_contact₇ hp.1 hwF h),mem_iInter.mpr fun y h => ?_⟩
    exact hwy y.val y.property (frontier_closedBall_contact₇ hp.1 hwF h)
  have hsafe : A.chart.pole ∉ closedBall z.val (clearance P z.val) := by
    rw [A.pole_eq]
    exact (T.pole_spec X (medialBranchOf A.z)).2 z hz.2
  have hws : w ≠ A.chart.pole := fun h => disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hp.1) hwF (h.symm ▸ A.chart.pole_mem.2)
  have hctrl' : 0 < R ∧ J '' ball z.val (clearance P z.val) = ball C R ∧
      (∀ v ∈ rootMedialFarArc hp x.property.1 hproper z,
        J v ∈ sphere C R ∧ |(J v-C).re| < (T.threshold X).toNNReal*R) ∧
      MedialFarArcGraph hp x.property.1 hproper A.chart.pole (T.threshold X).toNNReal z := hctrl
  obtain ⟨hR,himage,hbound,_⟩ := hctrl'
  have hstrip : |(J w-C).re| ≤ R/2 := (hbound w hfar).2.le.trans (by
    linarith only [mul_le_mul_of_nonneg_right hκ hR.le])
  exact chart_forward_from_disk₈ (clearance_pos hp.1 hproper x.property.1.1) A.chart.pole_mem.1 hws
    (T.shellDiskExterior_open₇ x) hwU (fun h => hsafe (ball_subset_closedBall h))
    himage hlocal hR (hbound w hfar).1 hneg hstrip hd
end
end Mo510489
end

-- === MOD: Mo510489.BishopChildCutSlope ===
section
namespace Mo510489
open Set Metric Complex
open scoped NNReal
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
theorem upper_circle_chord_bound₈ {C u v : ℂ} {R c : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hu : u ∈ sphere C R) (hv : v ∈ sphere C R)
    (huY : R*c ≤ (u-C).im) (hvY : R*c ≤ (v-C).im) :
    |(u-v).im| ≤ (1/c)*|(u-v).re| := by
  let X := (u-C).re
  let Y := (u-C).im
  let X' := (v-C).re
  let Y' := (v-C).im
  have hsq (w : ℂ) (hw : w ∈ sphere C R) : (w-C).re^2+(w-C).im^2 = R^2 := by
    have h := congrArg (fun t : ℝ => t^2) (mem_sphere.mp hw)
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply] at h
    simpa [pow_two] using h
  have hX : |X| ≤ R := (Complex.abs_re_le_norm (u-C)).trans_eq (by rw [← dist_eq_norm]; exact mem_sphere.mp hu)
  have hX' : |X'| ≤ R := (Complex.abs_re_le_norm (v-C)).trans_eq (by rw [← dist_eq_norm]; exact mem_sphere.mp hv)
  have he : (Y-Y')*(Y+Y') = -((X-X')*(X+X')) := by
    have h1 := hsq u hu
    have h2 := hsq v hv
    dsimp [X,Y,X',Y']
    simp only [Complex.sub_re,Complex.sub_im] at h1 h2 ⊢
    nlinarith only [h1,h2]
  have ha := congrArg abs he
  simp only [abs_mul,abs_neg] at ha
  have hY : R*c ≤ Y := huY
  have hY' : R*c ≤ Y' := hvY
  have hsum : 2*R*c ≤ Y+Y' := calc
    2*R*c = R*c + R*c := by ring
    _ ≤ Y+Y' := add_le_add hY hY'
  have hXsum : |X+X'| ≤ 2*R := calc
    _ ≤ |X| + |X'| := abs_add_le X X'
    _ ≤ R+R := add_le_add hX hX'
    _ = 2*R := by ring
  have hsumpos : 0 ≤ Y+Y' := (mul_nonneg (mul_nonneg (by norm_num) hR.le) hc.le).trans hsum
  rw [abs_of_nonneg hsumpos] at ha
  have hle : |Y-Y'| *(2*R*c) ≤ |X-X'| *(2*R) := calc
    _ ≤ |Y-Y'| *(Y+Y') := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |X-X'| *|X+X'| := ha
    _ ≤ |X-X'| *(2*R) := mul_le_mul_of_nonneg_left hXsum (abs_nonneg _)
  have hle' : |Y-Y'| *c ≤ |X-X'| := by
    apply le_of_mul_le_mul_right _ (show 0 < 2*R by positivity)
    calc
      _ = |Y-Y'| *(2*R*c) := by ring
      _ ≤ |X-X'| *(2*R) := hle
  have hfin : |Y-Y'| ≤ (1/c)*|X-X'| := by
    rw [one_div,mul_comm (c⁻¹),← div_eq_mul_inv]
    exact (le_div_iff₀ hc).mpr hle'
  simpa [X,Y,X',Y',Complex.sub_re,Complex.sub_im] using hfin
set_option maxHeartbeats 2000000 in
theorem rotated_cap_chord_bound₈ {m : ℂ} {h φ γ α : ℝ}
    (hh : 0 < h) (hγ : 0 < γ) (hangle : |φ|+γ ≤ α) (hαπ : α < Real.pi/2)
    {s t : ℝ} (hs : s ∈ interval) (ht : t ∈ interval) :
    let g (u : ℝ) := m+exp ((φ:ℂ)*I)*halfPlaneBentArc (-h) h γ u
    |(g s-g t).im| ≤ (1/Real.cos α)*|(g s-g t).re| := by
  intro g
  have hα : 0 < α := lt_of_lt_of_le (by linarith [abs_nonneg φ]) hangle
  have hγπ : γ < Real.pi/2 := lt_of_le_of_lt (by linarith [abs_nonneg φ]) hαπ
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hαπ⟩
  let R := arcRadius (-h) h γ
  let C := m+exp ((φ:ℂ)*I)*halfPlaneArcCenter (-h) h γ
  have hR : 0 < R := arcRadius_pos (by linarith) hγ hγπ
  have hrep (u : ℝ) : g u-C = (R:ℂ)*I*exp (((φ-γ*(2*u-1):ℝ):ℂ)*I) := by
    have he : (((φ-γ*(2*u-1):ℝ):ℂ)*I) = (φ:ℂ)*I+((-(γ*(2*u-1)):ℝ):ℂ)*I := by push_cast; ring
    dsimp only [g,C,R]
    rw [halfPlaneBentArc_eq_exp,he,Complex.exp_add]
    ring
  have hbd (u : ℝ) (hu : u ∈ interval) : g u ∈ sphere C R ∧ R*Real.cos α ≤ (g u-C).im := by
    have hθ : |φ-γ*(2*u-1)| ≤ α := calc
      _ ≤ |φ|+|γ*(2*u-1)| := abs_sub _ _
      _ ≤ |φ|+γ := by
        have hunit : |2*u-1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
        have hmul : γ * |2*u-1| ≤ γ := calc
          _ ≤ γ * 1 := mul_le_mul_of_nonneg_left hunit hγ.le
          _ = γ := mul_one γ
        rw [abs_mul,abs_of_pos hγ]
        linarith [hmul]
      _ ≤ α := hangle
    have hcos' := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (φ-γ*(2*u-1))) (show α ≤ Real.pi by linarith [Real.pi_pos]) hθ
    rw [Real.cos_abs] at hcos'
    constructor
    · rw [mem_sphere,dist_eq_norm,hrep,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,Complex.norm_I,Complex.norm_exp_ofReal_mul_I,mul_one,mul_one]
    · let θ : ℝ := φ-γ*(2*u-1)
      have hE : (exp ((θ:ℂ)*I)).re = Real.cos θ :=
        Complex.exp_ofReal_mul_I_re θ
      have hRIre : ((R:ℂ)*I).re = 0 := by simp [Complex.mul_re]
      have hRIim : ((R:ℂ)*I).im = R := by simp [Complex.mul_im]
      have him : (g u-C).im = R * Real.cos θ := by
        rw [hrep]
        change (((R:ℂ)*I)*exp ((θ:ℂ)*I)).im = R * Real.cos θ
        rw [Complex.mul_im,hRIre,hRIim,hE,zero_mul,zero_add]
      rw [him]
      exact mul_le_mul_of_nonneg_left hcos' hR.le
  exact upper_circle_chord_bound₈ hR hcos (hbd s hs).1 (hbd t ht).1 (hbd s hs).2 (hbd t ht).2
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem ActiveSignedNode₃.child_cut_chord_bound₈ {T : RegularMedialStoppingTree hp hproper lo hi α}
    {x y : T.StopNode} (A : ActiveSignedNode₃ T x)
    (hx : x ∈ activeStopCenters P T.child T.root.val) (hxy : y.val ∈ T.child x.val)
    (hlo : 0 < lo) (hhi : hi ≤ 1/2) (hα : 0 < α) (hαπ : α < Real.pi/2) (hgap : hi ≤ Real.sin α) (hsmall : 2*α < Real.pi/2)
    {τ : Curve} (hτ : τ ∈ T.cuts y) {p q : Plane} (hpτ : p ∈ cutInterior τ) (hqτ : q ∈ cutInterior τ) :
    let J := signedSupportChart x.val A.chart.pole
    |(J p-J q).im| ≤ (1/Real.cos (2*α))*|(J p-J q).re| := by
  intro J
  let X : medialAxis P := ⟨x.val,x.property.1⟩
  obtain ⟨hout,_,⟨a,b,_,hpair⟩,_⟩ := (T.child_spec X).2.1 y.val hxy
  let Y : ↥(medialAxis P \ {x.val}) := ⟨y.val,hout.1⟩
  obtain ⟨z,hz⟩ := hp.exists_outward_at_two_contacts
    ⟨T.root.property,Ne.symm y.property.2⟩ y.property.1 hproper hpair
  obtain ⟨u,v,_,huv⟩ := T.active_pair₃ hx
  have hbranch := hp.outward_branch_unique₃ hproper x.property.1
    ⟨T.root.property,Ne.symm x.property.2⟩ A.outward hout ⟨u,v,huv⟩
  have hBeq : medialBranchOf A.z = medialBranchOf Y := by
    apply Subtype.ext
    change connectedComponentIn (medialAxis P \ {x.val}) A.z.val =
      connectedComponentIn (medialAxis P \ {x.val}) y.val
    first | exact connectedComponentIn_eq hbranch | exact (connectedComponentIn_eq hbranch).symm
  have hsEq : A.chart.pole = T.pole X (medialBranchOf Y) := by rw [A.pole_eq,hBeq]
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
  change |(signedSupportChart x.val A.chart.pole p-signedSupportChart x.val A.chart.pole q).im| ≤
    (1/Real.cos (2*α))*|(signedSupportChart x.val A.chart.pole p-signedSupportChart x.val A.chart.pole q).re|
  rw [hsEq]
  unfold signedSupportChart
  rw [hpEq,hqEq]
  exact rotated_cap_chord_bound₈ (α := 2*α) hh (by linarith [abs_nonneg φ]) (by linarith) hsmall (mem_Icc_of_Ioo hs) (mem_Icc_of_Ioo ht)
end
end Mo510489
end

-- === MOD: Mo510489.BishopShellChartRegularity ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped Topology
open OMA.S_mo_510489
noncomputable section
variable {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
set_option maxHeartbeats 2000000 in
theorem signedSupportChart_continuousAt₈ {x s w : Plane} (hw : w ≠ s) :
    ContinuousAt (signedSupportChart x s) w := by
  exact (hasDerivAt_bishopMobius (e₈.symm.injective.ne hw)).continuousAt.comp e₈.symm.continuous.continuousAt
set_option maxHeartbeats 2000000 in
theorem signedSupportChart_ne_inversePole₈ {P : Set Plane} {x s w : Plane}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x)) (hw : w ≠ s) :
    signedSupportChart x s w ≠ -I := by
  intro h
  have he := chart_inverse₂ hr hs hw
  rw [h] at he
  have hzero : bishopMobiusInverse (e₈.symm x) (e₈.symm s) (-I) = e₈.symm s := by simp [bishopMobiusInverse]
  rw [hzero,e₈.apply_symm_apply] at he
  exact hw he.symm
set_option maxHeartbeats 2000000 in
theorem signedSupportChart_regular_image₈ {P Q : Set Plane} {x s : Plane}
    (hr : 0 < clearance P x) (hs : s ∈ sphere x (clearance P x))
    (hQ : IsOpen Q) (hreg : interior (closure Q) = Q)
    (hcompact : IsCompact (closure Q)) (havoid : s ∉ closure Q) :
    let J := signedSupportChart x s
    IsOpen (J '' Q) ∧ closure (J '' Q) = J '' closure Q ∧
      interior (closure (J '' Q)) = J '' Q ∧ Bornology.IsBounded (J '' Q) := by
  intro J
  let K (v : ℂ) := e₈ (bishopMobiusInverse (e₈.symm x) (e₈.symm s) v)
  have hnon {w : Plane} (hw : w ∈ closure Q) : w ≠ s := fun h => havoid (h ▸ hw)
  have hJ : ContinuousOn J (closure Q) := fun w hw => (signedSupportChart_continuousAt₈ (hnon hw)).continuousWithinAt
  have hK (v : ℂ) (hv : v ≠ -I) : ContinuousAt K v := by
    apply e₈.continuous.continuousAt.comp
    unfold bishopMobiusInverse
    exact continuousAt_const.sub (continuousAt_const.div ((continuous_id.add continuous_const).continuousAt)
      (fun h => hv (eq_neg_of_add_eq_zero_left h)))
  have hJK (v : ℂ) (hv : v ≠ -I) : J (K v) = v := by
    dsimp only [J,K,signedSupportChart]
    rw [e₈.symm_apply_apply,bishopMobius_bishopMobiusInverse (chart_pole_ne_center₂ hr hs) hv]
  have hopen : IsOpen (J '' Q) := by
    rw [isOpen_iff_mem_nhds]
    rintro v ⟨w,hw,rfl⟩
    have hwne := hnon (subset_closure hw)
    have hvne := signedSupportChart_ne_inversePole₈ hr hs hwne
    have hKw : K (J w) = w := chart_inverse₂ hr hs hwne
    have hN : K ⁻¹' Q ∩ ({-I}:Set ℂ)ᶜ ∈ 𝓝 (J w) := inter_mem
      ((hK _ hvne).preimage_mem_nhds (hQ.mem_nhds (hKw.symm ▸ hw)))
      (isClosed_singleton.isOpen_compl.mem_nhds (show J w ∈ ({-I}:Set ℂ)ᶜ from hvne))
    exact Filter.mem_of_superset hN (fun v hv => ⟨K v,hv.1,hJK v hv.2⟩)
  have hcl : closure (J '' Q) = J '' closure Q := by
    apply Subset.antisymm
    · exact (hcompact.image_of_continuousOn hJ).isClosed.closure_subset_iff.mpr (image_mono subset_closure)
    · exact hJ.image_closure
  refine ⟨hopen,hcl,?_,(hcompact.image_of_continuousOn hJ).isBounded.subset (image_mono subset_closure)⟩
  apply Subset.antisymm
  · intro v hv
    have hvcl : v ∈ J '' closure Q := hcl ▸ interior_subset hv
    obtain ⟨w,hw,rfl⟩ := hvcl
    have hN : J ⁻¹' interior (closure (J '' Q)) ∩ ({s}:Set Plane)ᶜ ∈ 𝓝 w := inter_mem
      ((signedSupportChart_continuousAt₈ (hnon hw)).preimage_mem_nhds (isOpen_interior.mem_nhds hv))
      (isClosed_singleton.isOpen_compl.mem_nhds (show w ∈ ({s}:Set Plane)ᶜ from hnon hw))
    have hNsub : J ⁻¹' interior (closure (J '' Q)) ∩ ({s}:Set Plane)ᶜ ⊆ closure Q := by
      intro u hu
      have hmem : J u ∈ J '' closure Q := hcl ▸ interior_subset hu.1
      obtain ⟨p,hp,he⟩ := hmem
      exact (chart_inj_off₂ hr hs (hnon hp) hu.2 he) ▸ hp
    have hwQ : w ∈ Q := hreg ▸ mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hN hNsub)
    exact mem_image_of_mem J hwQ
  · calc J '' Q = interior (J '' Q) := hopen.interior_eq.symm
      _ ⊆ interior (closure (J '' Q)) := interior_mono subset_closure
set_option maxHeartbeats 2000000 in
theorem SignedGapChart₂.pole_mem_other₈ {x y : Plane} {hx : x ∈ medialAxis P}
    {hy : y ∈ medialAxis P \ {x}} {σ : Curve} (L : SignedGapChart₂ hp hproper hx hy α σ)
    (hα : 0 < α) (hαπ : α < Real.pi/2) : L.pole ∈ (L.toOpenCutSide hα hαπ).other := by
  have hr := clearance_pos hp.1 hproper hx.1
  have hout : L.pole ∈ P \ ball x (clearance P x) := ⟨L.pole_mem.2,fun h => (mem_ball.mp h).ne (mem_sphere.mp L.pole_mem.1)⟩
  have hfree : L.pole ∈ sphere x (clearance P x) \ medialContacts P x :=
    (sphere_inter_eq_sdiff_medialContacts hp.1 hr) ▸ L.pole_mem
  have hn : L.pole ∉ connectedComponentIn (P \ medialSpokes P x) y :=
    fun h => L.pole_off ((hp.mem_medialNearArc_iff_spokeComponent hx hy hproper hfree).mpr h)
  exact Or.inr ⟨hout,outside_disk_mem_slit₂ hp hproper hout,hn⟩
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_chart_regular_bounded₈
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hα : 0 < α) (hαπ : α < Real.pi/2)
    {x : T.StopNode} (hx : x ∈ activeStopCenters P T.child T.root.val) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let Q := T.shell₅ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    IsOpen (J '' Q) ∧ closure (J '' Q) = J '' closure Q ∧
      interior (closure (J '' Q)) = J '' Q ∧ Bornology.IsBounded (J '' Q) := by
  intro A Q J
  let B := A.chart.toOpenCutSide hα hαπ
  have hQB : Q ⊆ B.outward := sdiff_subset
  have hQP : Q ⊆ P := fun w h => (show w ∈ P \ cutInterior A.σ from B.partition ▸ Or.inl (hQB h)).1
  have hcompact : IsCompact (closure Q) := hp.2.1.isCompact_closure.of_isClosed_subset isClosed_closure (closure_mono hQP)
  have havoid : A.chart.pole ∉ closure Q := fun h => disjoint_left.mp
    (disjoint_open_of_disjoint_closure_side B.other_open (B.separated.mono_left hQB)) h
    (A.chart.pole_mem_other₈ hα hαπ)
  exact signedSupportChart_regular_image₈ (clearance_pos hp.1 hproper x.property.1.1) A.chart.pole_mem.1
    (T.shell_open₆ hα hαπ hx) (T.shell_regular_open₈ hα hαπ hx) hcompact havoid
end
end Mo510489
end

-- === MOD: Mo510489.BishopForwardGraphCriterion ===
section
namespace Mo510489
open Set Metric Complex Filter
open scoped NNReal Topology
open OMA.S_mo_510489
noncomputable section
set_option maxHeartbeats 2000000 in
public def ForwardInterior₈ (K : ℝ≥0) (Q C E : Set ℂ) : Prop :=
  ∀ w ∈ frontier Q, w ∈ C → w ∉ E → ∀ d : ℂ, SteepUp₇ K d →
    ∃ δ > 0, ∀ s ∈ Ioo (0:ℝ) δ, w+(s:ℂ)*d ∈ Q
set_option maxHeartbeats 2000000 in
theorem no_exit_steep_segment_forward₈ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hlocal : ForwardInterior₈ K Q C E)
    {a d : ℂ} (ha : a ∈ Q) (hd : SteepUp₇ K d)
    (hC : ∀ t ∈ Icc (0:ℝ) 1, a+(t:ℂ)*d ∈ C)
    (havoid : ∀ t ∈ Icc (0:ℝ) 1, a+(t:ℂ)*d ∉ E) : a+d ∈ closure Q := by
  by_contra hend
  let g (t : ℝ) := a+(t:ℂ)*d
  have hg : Continuous g := by dsimp [g]; fun_prop
  let S := Icc (0:ℝ) 1 ∩ g ⁻¹' (closure Q)ᶜ
  have hSsub : S ⊆ Icc (0:ℝ) 1 := inter_subset_left
  have hclsub := isClosed_Icc.closure_subset_iff.mpr hSsub
  have hSc : IsCompact (closure S) := isCompact_Icc.of_isClosed_subset isClosed_closure hclsub
  have hSne : S.Nonempty := ⟨1,⟨by norm_num,le_rfl⟩,by simpa [g] using hend⟩
  obtain ⟨t,ht,hmin⟩ := hSc.exists_isLeast (hSne.mono subset_closure)
  have htI : t ∈ Icc (0:ℝ) 1 := hclsub ht
  have hzero : (0:ℝ) ∉ closure S := by
    intro h
    have hN : g ⁻¹' Q ∈ 𝓝 (0:ℝ) := (hQ.preimage hg).mem_nhds (by simpa [g] using ha)
    obtain ⟨v,hv,hvS⟩ := mem_closure_iff_nhds.mp h _ hN
    exact hvS.2 (subset_closure hv)
  have htpos : 0 < t := lt_of_le_of_ne htI.1 (fun h => hzero (h.symm ▸ ht))
  have hbefore : g '' Ioo (0:ℝ) t ⊆ closure Q := by
    rintro _ ⟨s,hs,rfl⟩
    by_contra hn
    exact hs.2.not_ge (hmin (subset_closure (show s ∈ S from ⟨⟨hs.1.le,hs.2.le.trans htI.2⟩,hn⟩)))
  have htcl : t ∈ closure (Ioo (0:ℝ) t) := by rw [closure_Ioo htpos.ne]; exact ⟨htpos.le,le_rfl⟩
  have hgtcl : g t ∈ closure Q := by
    have h := closure_mono hbefore (image_closure_subset_closure_image hg (mem_image_of_mem g htcl))
    simpa only [closure_closure] using h
  have hforward : ∃ δ > 0, ∀ s ∈ Ioo (0:ℝ) δ, g (t+s) ∈ Q := by
    by_cases hgt : g t ∈ Q
    · obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp (hQ.preimage hg) t hgt
      refine ⟨δ,hδ,fun s hs => hball ?_⟩
      rw [mem_ball,Real.dist_eq,show t+s-t=s by ring,abs_of_pos hs.1]; exact hs.2
    · have hF : g t ∈ frontier Q := by rw [frontier,hQ.interior_eq]; exact ⟨hgtcl,hgt⟩
      obtain ⟨δ,hδ,hf⟩ := hlocal (g t) hF (hC t htI) (havoid t htI) d hd
      refine ⟨δ,hδ,fun s hs => ?_⟩
      have he : g (t+s) = g t+(s:ℂ)*d := by dsimp [g]; push_cast; ring
      rw [he]; exact hf s hs
  obtain ⟨δ,hδ,hf⟩ := hforward
  obtain ⟨s,hs,hS⟩ := mem_closure_iff_nhds.mp ht (ball t δ) (ball_mem_nhds _ hδ)
  have hts : t ≤ s := hmin (subset_closure hS)
  rcases eq_or_lt_of_le hts with he|hlt
  · exact hS.2 (he ▸ hgtcl)
  · have hsδ : s-t < δ := by rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hlt)] at hs; exact hs
    have hmem := hf (s-t) ⟨sub_pos.mpr hlt,hsδ⟩
    rw [show t+(s-t)=s by ring] at hmem
    exact hS.2 (subset_closure hmem)
set_option maxHeartbeats 2000000 in
theorem steep_cone_subset_closure_forward₈ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hC : IsOpen C) (hc : Convex ℝ C) (hsub : Q ⊆ C)
    (hE : E.Finite) (hlocal : ForwardInterior₈ K Q C E)
    {a b : ℂ} (ha : a ∈ Q) (hb : b ∈ C) (hd : SteepUp₇ K (b-a)) : b ∈ closure Q := by
  classical
  by_contra hn
  let d := b-a
  have hdi : 0 < d.im := lt_of_le_of_lt (mul_nonneg K.coe_nonneg (abs_nonneg _)) hd
  let fa (s : ℝ) := a+(s:ℂ)
  let fb (s : ℝ) := b+(s:ℂ)
  have hfa : Continuous fa := by dsimp [fa]; fun_prop
  have hfb : Continuous fb := by dsimp [fb]; fun_prop
  let U := fa ⁻¹' Q ∩ fb ⁻¹' (C \ closure Q)
  have hU : IsOpen U := (hQ.preimage hfa).inter ((hC.sdiff isClosed_closure).preimage hfb)
  have h0 : (0:ℝ) ∈ U := by simpa [U,fa,fb] using And.intro ha (And.intro hb hn)
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  let L (w : ℂ) := d.im*w.re-d.re*w.im
  let bad := (fun w : ℂ => (L w-L a)/d.im) '' E
  have hbad : bad.Finite := hE.image _
  obtain ⟨s,hs,hnot⟩ := (Ioo_infinite (show -δ < δ by linarith)).exists_notMem_finset hbad.toFinset
  have hsU : s ∈ U := hball (by rw [mem_ball,Real.dist_eq,sub_zero]; exact abs_lt.mpr hs)
  have ha' : fa s ∈ Q := hsU.1
  have hb' : fb s ∈ C \ closure Q := hsU.2
  have he : fa s+d = fb s := by dsimp [fa,fb,d]; ring
  have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : fa s+(t:ℂ)*d ∈ C := by
    have hh := hc.segment_subset (hsub ha') hb'.1 (lineMap_mem_segment ℝ (fa s) (fb s) ht)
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
theorem steep_cone_subset_forward₈ {Q C E : Set ℂ} {K : ℝ≥0}
    (hQ : IsOpen Q) (hreg : interior (closure Q) = Q)
    (hC : IsOpen C) (hc : Convex ℝ C) (hsub : Q ⊆ C)
    (hE : E.Finite) (hlocal : ForwardInterior₈ K Q C E)
    {a b : ℂ} (ha : a ∈ Q) (hb : b ∈ C) (hd : SteepUp₇ K (b-a)) : b ∈ Q := by
  let V := {w : ℂ | w ∈ C ∧ SteepUp₇ K (w-a)}
  have hdir : IsOpen {w : ℂ | SteepUp₇ K (w-a)} := by
    change IsOpen {w : ℂ | (K:ℝ)*|(w-a).re| < (w-a).im}
    exact isOpen_lt (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const)).abs)
      (Complex.continuous_im.comp (continuous_id.sub continuous_const))
  have hV : IsOpen V := hC.inter hdir
  have hVC : V ⊆ closure Q := fun w hw => steep_cone_subset_closure_forward₈ hQ hC hc hsub hE hlocal ha hw.1 hw.2
  rw [← hreg]
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hV.mem_nhds (show b ∈ V from ⟨hb,hd⟩)) hVC)
set_option maxHeartbeats 2000000 in
theorem RegularMedialStoppingTree.shell_chart_forward_off_incident₈
    {P : Set Plane} {hp : JordanPolygon P} {hproper : P ≠ univ} {lo hi α : ℝ}
    (T : RegularMedialStoppingTree hp hproper lo hi α) (hlo : 0 < lo) (hhi : hi ≤ 1/2)
    (hα : 0 < α) (hαπ : α < Real.pi/2) {x : T.StopNode}
    (hx : x ∈ activeStopCenters P T.child T.root.val) (K : ℝ≥0) (hK : 1 ≤ K) :
    let A := T.activeSignedNode₃ hα hαπ hx
    let J := signedSupportChart x.val A.chart.pole
    let Q := J '' T.shell₅ hα hαπ hx
    ∃ E : Set ℂ, E.Finite ∧ ∀ v ∈ frontier Q, v ∉ E →
      v ∉ J '' cutUnion (T.cuts x) →
      (∀ y : T.StopNode, y.val ∈ T.child x.val → v ∉ J '' cutUnion (T.cuts y)) →
      ∀ d : ℂ, SteepUp₇ K d → ∃ δ > 0, ∀ t ∈ Ioo (0:ℝ) δ, v+(t:ℂ)*d ∈ Q := by
  intro A J Q
  obtain ⟨hQ,hcl,_,_⟩ := T.shell_chart_regular_bounded₈ hα hαπ hx
  obtain ⟨E,hE,hfor⟩ := T.shell_polygon_forward₈ hlo hhi hα hαπ hx
  refine ⟨J '' E,hE.image J,?_⟩
  intro v hv hvE hvA hvB d hd
  have hvcl : v ∈ J '' closure (T.shell₅ hα hαπ hx) := hcl ▸ frontier_subset_closure hv
  obtain ⟨w,hw,he⟩ := hvcl
  have hwQ : w ∉ T.shell₅ hα hαπ hx := by
    intro h
    have hmem : v ∈ Q := ⟨w,h,he⟩
    exact (fun hq => hv.2 (hQ.interior_eq ▸ hq)) hmem
  have hwF : w ∈ frontier (T.shell₅ hα hαπ hx) := by
    rw [frontier,(T.shell_open₆ hα hαπ hx).interior_eq]; exact ⟨hw,hwQ⟩
  have hwP : w ∈ frontier P := by
    rcases T.frontier_shell_in_incident₇ hα hαπ hx hwF with h|h|⟨y,hy,h⟩
    · exact h
    · exact (hvA ⟨w,h,he⟩).elim
    · exact (hvB y hy ⟨w,h,he⟩).elim
  have hwE : w ∉ E := fun h => hvE ⟨w,h,he⟩
  have hd' : |d.re| < d.im := by
    have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
    exact (show |d.re| ≤ (K:ℝ)*|d.re| by simpa using mul_le_mul_of_nonneg_right hk (abs_nonneg d.re)).trans_lt hd
  obtain ⟨δ,hδ,hmem⟩ := hfor w hw hwP hwE d hd'
  exact ⟨δ,hδ,fun t ht => he ▸ hmem t ht⟩
end
end Mo510489
end

namespace Mo510489.SM
open scoped Classical NNReal
public def m12 : Prop := ∀ {Q C E : Set ℂ} {K : NNReal}, IsOpen Q → Mo510489.ForwardInterior₈ K Q C E → ∀ {a d : ℂ}, a ∈ Q → Mo510489.SteepUp₇ K d → (∀ t ∈ Set.Icc (0 : ℝ) 1, a + ↑t * d ∈ C) → (∀ t ∈ Set.Icc (0 : ℝ) 1, a + ↑t * d ∉ E) → a + d ∈ closure Q
end Mo510489.SM

namespace OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := Mo510489.SM.m12
def H2 : Prop := Mo510489.SM.m1 → Mo510489.SM.m2 → Mo510489.SM.m3 → Mo510489.SM.m4 → Mo510489.SM.m5 → Mo510489.SM.m6 → Mo510489.SM.m7 → Mo510489.SM.m8 → Mo510489.SM.m9 → Mo510489.SM.m10 → Mo510489.SM.m11 → Mo510489.SM.m12 → ∃ C : ℝ, 1 ≤ C ∧ ∀ U : Set OMA.S_mo_510489.Plane, IsOpen U → OMA.S_mo_510489.IsSimplyConnected U → ∃ cuts : Set OMA.S_mo_510489.Curve, cuts.Countable ∧ (∀ γ ∈ cuts, OMA.S_mo_510489.IsCrosscut U γ) ∧ (∀ γ ∈ cuts, ∀ η ∈ cuts, γ ≠ η → Disjoint (γ '' Set.Ioo 0 1) (η '' Set.Ioo 0 1)) ∧ IsOpen (OMA.S_mo_510489.remainder U cuts) ∧ OMA.S_mo_510489.ComponentsQuasiconvex (OMA.S_mo_510489.remainder U cuts) C
theorem main : H1 → H2 → OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hk
end OMA.R_mo_510489_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
