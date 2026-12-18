import OMAStatements.S_mo_514288
import Mathlib

-- Problem: Minkowski's existence theorem for polytopes with mixed causal facet normals (mo-514288)
-- Source: https://mathoverflow.net/questions/514288
-- Prior literature: Jose Diogo Simao and Sebastian Steinhaus, Phys. Rev. D 104 (2021), 126001, Appendix D, Theorem 4 and Corollary 3
-- Uses: #2781783
-- Credit: @laurilehtinen

namespace OMA.P_mo_514288

open MeasureTheory Set Filter Metric
open scoped BigOperators RealInnerProductSpace Topology Pointwise

abbrev Space := OMA.S_mo_514288.Space
abbrev Plane := OMA.S_mo_514288.Plane

lemma space_inner (x y : Space) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

lemma space_norm_sq (x : Space) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  have h := real_inner_self_eq_norm_sq x
  rw [space_inner] at h
  linarith

lemma plane_inner (x y : Plane) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma plane_norm_sq (x : Plane) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq x
  rw [plane_inner] at h
  linarith

noncomputable def etaFun (x : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then -x 0 else x i)

lemma etaFun_apply_0 (x : Space) : etaFun x 0 = -x 0 := rfl
lemma etaFun_apply_1 (x : Space) : etaFun x 1 = x 1 := rfl
lemma etaFun_apply_2 (x : Space) : etaFun x 2 = x 2 := rfl

lemma etaFun_invol (x : Space) : etaFun (etaFun x) = x := by
  ext i
  fin_cases i <;> simp [etaFun]

lemma etaFun_inner (x y : Space) :
    inner ℝ (etaFun x) y = OMA.S_mo_514288.lorentz x y := by
  rw [space_inner, OMA.S_mo_514288.lorentz]
  simp [etaFun_apply_0, etaFun_apply_1, etaFun_apply_2]

noncomputable def eta : Space ≃ₗᵢ[ℝ] Space where
  toFun := etaFun
  invFun := etaFun
  left_inv := etaFun_invol
  right_inv := etaFun_invol
  map_add' x y := by
    ext i
    fin_cases i <;> (simp [etaFun]; try ring)
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [etaFun]
  norm_map' x := by
    change ‖etaFun x‖ = ‖x‖
    have h1 : ‖etaFun x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [space_norm_sq, space_norm_sq]
      simp [etaFun_apply_0, etaFun_apply_1, etaFun_apply_2]
    nlinarith [norm_nonneg (etaFun x), norm_nonneg x]

lemma inner_eta (x y : Space) :
    inner ℝ (eta x) y = OMA.S_mo_514288.lorentz x y :=
  etaFun_inner x y

lemma one_le_norm_of_lorentz_unit {v : Space}
    (hv : OMA.S_mo_514288.lorentz v v = 1 ∨ OMA.S_mo_514288.lorentz v v = -1) :
    1 ≤ ‖v‖ := by
  have hsq : 1 ≤ ‖v‖ ^ 2 := by
    rw [space_norm_sq]
    rcases hv with h | h <;> rw [OMA.S_mo_514288.lorentz] at h <;> nlinarith
  nlinarith [norm_nonneg v]

lemma norm_pos_of_lorentz_unit {v : Space}
    (hv : OMA.S_mo_514288.lorentz v v = 1 ∨ OMA.S_mo_514288.lorentz v v = -1) :
    0 < ‖v‖ :=
  lt_of_lt_of_le zero_lt_one (one_le_norm_of_lorentz_unit hv)

noncomputable def cross (a b : Space) : Space :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma cross_apply_0 (a b : Space) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
lemma cross_apply_1 (a b : Space) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
lemma cross_apply_2 (a b : Space) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

lemma inner_self_cross (a b : Space) : inner ℝ a (cross a b) = 0 := by
  rw [space_inner, cross_apply_0, cross_apply_1, cross_apply_2]
  ring

lemma inner_right_cross (a b : Space) : inner ℝ b (cross a b) = 0 := by
  rw [space_inner, cross_apply_0, cross_apply_1, cross_apply_2]
  ring

lemma norm_cross_sq (a b : Space) :
    ‖cross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
  rw [space_norm_sq, space_norm_sq, space_norm_sq, space_inner,
    cross_apply_0, cross_apply_1, cross_apply_2]
  ring

noncomputable def frameV0 (u : Space) : Space :=
  let w : Space := if |u 0| ≤ 1 / 2 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  let w' : Space := w - (inner ℝ u w) • u
  ‖w'‖⁻¹ • w'

noncomputable def frameV1 (u : Space) : Space :=
  cross u (frameV0 u)

lemma frameW'_norm_pos {u : Space} (hu : ‖u‖ = 1) :
    let w : Space := if |u 0| ≤ 1 / 2 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
    0 < ‖w - (inner ℝ u w) • u‖ := by
  intro w
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := space_norm_sq u
    rw [hu] at this
    linarith
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    split_ifs <;> simp
  have hiu : (inner ℝ u w) ^ 2 ≤ 3 / 4 := by
    dsimp [w]
    split_ifs with h0
    · have h1 : inner ℝ u (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = u 0 := by
        rw [space_inner]
        simp
      rw [h1]
      have habs := abs_le.mp h0
      nlinarith
    · have h1 : inner ℝ u (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = u 1 := by
        rw [space_inner]
        simp
      rw [h1]
      push Not at h0
      have hsq : (1 / 2 : ℝ) ^ 2 < u 0 ^ 2 := by
        rw [← sq_abs (u 0)]
        nlinarith
      nlinarith [sq_nonneg (u 2)]
  have hsq : ‖w - (inner ℝ u w) • u‖ ^ 2 = 1 - (inner ℝ u w) ^ 2 := by
    have hcomm : inner ℝ w u = inner ℝ u w := real_inner_comm _ _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hw_norm, hu,
      inner_smul_right, hcomm]
    have hab : |inner ℝ u w| ^ 2 = (inner ℝ u w) ^ 2 := sq_abs _
    nlinarith
  have hpos : 0 < ‖w - (inner ℝ u w) • u‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (w - (inner ℝ u w) • u)]

lemma frameV0_norm {u : Space} (hu : ‖u‖ = 1) : ‖frameV0 u‖ = 1 := by
  dsimp [frameV0]
  have hpos := frameW'_norm_pos hu
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']

lemma inner_u_frameV0 {u : Space} (hu : ‖u‖ = 1) : inner ℝ u (frameV0 u) = 0 := by
  dsimp [frameV0]
  rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

lemma frameV1_norm {u : Space} (hu : ‖u‖ = 1) : ‖frameV1 u‖ = 1 := by
  have hsq : ‖frameV1 u‖ ^ 2 = 1 := by
    rw [frameV1, norm_cross_sq, hu, frameV0_norm hu, inner_u_frameV0 hu]
    ring
  nlinarith [norm_nonneg (frameV1 u)]

lemma inner_u_frameV1 (u : Space) : inner ℝ u (frameV1 u) = 0 :=
  inner_self_cross u (frameV0 u)

lemma inner_frameV0_frameV1 (u : Space) : inner ℝ (frameV0 u) (frameV1 u) = 0 :=
  inner_right_cross u (frameV0 u)

noncomputable def orthoEquiv (e0 e1 e2 : Space)
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h2 : ‖e2‖ = 1)
    (h01 : inner ℝ e0 e1 = 0) (h02 : inner ℝ e0 e2 = 0) (h12 : inner ℝ e1 e2 = 0) :
    Space ≃ₗᵢ[ℝ] Space := by
  let f : Space →ₗᵢ[ℝ] Space :=
    { toFun := fun x => x 0 • e0 + x 1 • e1 + x 2 • e2
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun x => by
        change ‖x 0 • e0 + x 1 • e1 + x 2 • e2‖ = ‖x‖
        have h10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm, h01]
        have h20 : inner ℝ e2 e0 = 0 := by rw [real_inner_comm, h02]
        have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, h12]
        have hsq : ‖x 0 • e0 + x 1 • e1 + x 2 • e2‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_left,
            inner_add_right, inner_add_right, inner_add_right,
            inner_add_right, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            h0, h1, h2, h01, h02, h12, h10, h20, h21, space_norm_sq]
          simp only [conj_trivial]
          ring
        nlinarith [norm_nonneg (x 0 • e0 + x 1 • e1 + x 2 • e2), norm_nonneg x] }
  have hsurj : Function.Surjective f :=
    LinearMap.surjective_of_injective (f.injective)
  exact LinearIsometryEquiv.ofSurjective f hsurj

lemma ortho_coord_sq_sum {e0 e1 e2 : Space}
    (h0 : ‖e0‖ = 1) (h1 : ‖e1‖ = 1) (h2 : ‖e2‖ = 1)
    (h01 : inner ℝ e0 e1 = 0) (h02 : inner ℝ e0 e2 = 0) (h12 : inner ℝ e1 e2 = 0) :
    e0 0 ^ 2 + e1 0 ^ 2 + e2 0 ^ 2 = 1 := by
  let T := orthoEquiv e0 e1 e2 h0 h1 h2 h01 h02 h12
  let z : Space := T.symm (EuclideanSpace.single 0 1)
  have hTz : T z = EuclideanSpace.single 0 1 := T.apply_symm_apply _
  have h10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm, h01]
  have h20 : inner ℝ e2 e0 = 0 := by rw [real_inner_comm, h02]
  have h21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, h12]
  have hnorm : ‖z‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    simp
  have hz0 : z 0 = e0 0 := by
    have h : inner ℝ (T z) e0 = inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) e0 := by
      rw [hTz]
    change inner ℝ (z 0 • e0 + z 1 • e1 + z 2 • e2) e0 = _ at h
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, h0, h10, h20, space_inner] at h
    simp at h
    linarith
  have hz1 : z 1 = e1 0 := by
    have h : inner ℝ (T z) e1 = inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) e1 := by
      rw [hTz]
    change inner ℝ (z 0 • e0 + z 1 • e1 + z 2 • e2) e1 = _ at h
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      h01, real_inner_self_eq_norm_sq, h1, h21, space_inner] at h
    simp at h
    linarith
  have hz2 : z 2 = e2 0 := by
    have h : inner ℝ (T z) e2 = inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) e2 := by
      rw [hTz]
    change inner ℝ (z 0 • e0 + z 1 • e1 + z 2 • e2) e2 = _ at h
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      h02, h12, real_inner_self_eq_norm_sq, h2, space_inner] at h
    simp at h
    linarith
  have hsq := space_norm_sq z
  rw [hnorm, hz0, hz1, hz2] at hsq
  linarith

noncomputable def frameEquiv (u : Space) (hu : ‖u‖ = 1) :
    WithLp 2 (ℝ × Plane) ≃ₗᵢ[ℝ] Space := by
  let f : WithLp 2 (ℝ × Plane) →ₗᵢ[ℝ] Space :=
    { toFun := fun p => (WithLp.ofLp p).1 • u + (WithLp.ofLp p).2 0 • frameV0 u +
        (WithLp.ofLp p).2 1 • frameV1 u
      map_add' := fun p q => by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul]
        abel
      map_smul' := fun c p => by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply,
          smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
      norm_map' := fun p => by
        set t := (WithLp.ofLp p).1
        set y := (WithLp.ofLp p).2
        change ‖t • u + y 0 • frameV0 u + y 1 • frameV1 u‖ = ‖p‖
        have h10 : inner ℝ (frameV0 u) u = 0 := by rw [real_inner_comm, inner_u_frameV0 hu]
        have h20 : inner ℝ (frameV1 u) u = 0 := by rw [real_inner_comm, inner_u_frameV1 u]
        have h21 : inner ℝ (frameV1 u) (frameV0 u) = 0 := by
          rw [real_inner_comm, inner_frameV0_frameV1 u]
        have h1 : ‖t • u + y 0 • frameV0 u + y 1 • frameV1 u‖ ^ 2 =
            t ^ 2 + y 0 ^ 2 + y 1 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_left,
            inner_add_right, inner_add_right, inner_add_right,
            inner_add_right, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            inner_smul_left, inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            hu, frameV0_norm hu, frameV1_norm hu,
            inner_u_frameV0 hu, inner_u_frameV1 u, inner_frameV0_frameV1 u, h10, h20, h21]
          simp only [conj_trivial]
          ring
        have h2 : ‖p‖ ^ 2 = t ^ 2 + y 0 ^ 2 + y 1 ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, plane_norm_sq]
          change t ^ 2 + (y 0 ^ 2 + y 1 ^ 2) = t ^ 2 + y 0 ^ 2 + y 1 ^ 2
          ring
        nlinarith [norm_nonneg (t • u + y 0 • frameV0 u + y 1 • frameV1 u), norm_nonneg p] }
  have hfin : Module.finrank ℝ (WithLp 2 (ℝ × Plane)) = Module.finrank ℝ Space := by
    have h1 : Module.finrank ℝ (WithLp 2 (ℝ × Plane)) = Module.finrank ℝ (ℝ × Plane) :=
      (WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq
    rw [h1, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp f.injective
  exact LinearIsometryEquiv.ofSurjective f hsurj

noncomputable def frameMap (u : Space) (hu : ‖u‖ = 1) : ℝ × Plane ≃ᵐ Space :=
  (MeasurableEquiv.toLp 2 (ℝ × Plane)).trans (frameEquiv u hu).toMeasurableEquiv

lemma frameMap_apply (u : Space) (hu : ‖u‖ = 1) (p : ℝ × Plane) :
    frameMap u hu p = p.1 • u + p.2 0 • frameV0 u + p.2 1 • frameV1 u := rfl

lemma frameMap_measurePreserving (u : Space) (hu : ‖u‖ = 1) :
    MeasurePreserving (frameMap u hu) :=
  (frameEquiv u hu).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ Plane)

lemma inner_u_frameMap (u : Space) (hu : ‖u‖ = 1) (p : ℝ × Plane) :
    inner ℝ u (frameMap u hu p) = p.1 := by
  rw [frameMap_apply, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hu, inner_u_frameV0 hu, inner_u_frameV1 u]
  ring

noncomputable def planeLin (u : Space) (hu : ‖u‖ = 1) : Plane →ₗᵢ[ℝ] Space where
  toFun y := y 0 • frameV0 u + y 1 • frameV1 u
  map_add' x y := by simp only [PiLp.add_apply, add_smul]; abel
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
  norm_map' y := by
    change ‖y 0 • frameV0 u + y 1 • frameV1 u‖ = ‖y‖
    have h21 : inner ℝ (frameV1 u) (frameV0 u) = 0 := by
      rw [real_inner_comm, inner_frameV0_frameV1 u]
    have hsq : ‖y 0 • frameV0 u + y 1 • frameV1 u‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        frameV0_norm hu, frameV1_norm hu, inner_frameV0_frameV1 u, h21, plane_norm_sq]
      simp only [conj_trivial]
      ring
    nlinarith [norm_nonneg (y 0 • frameV0 u + y 1 • frameV1 u), norm_nonneg y]

noncomputable def planeIso (u : Space) (hu : ‖u‖ = 1) (h : ℝ) : Plane →ᵃⁱ[ℝ] Space where
  toFun y := h • u + y 0 • frameV0 u + y 1 • frameV1 u
  linear := (planeLin u hu).toLinearMap
  map_vadd' p v := by
    change h • u + (v + p) 0 • frameV0 u + (v + p) 1 • frameV1 u =
      (v 0 • frameV0 u + v 1 • frameV1 u) + (h • u + p 0 • frameV0 u + p 1 • frameV1 u)
    simp only [PiLp.add_apply, add_smul]
    abel
  norm_map := (planeLin u hu).norm_map

lemma planeIso_apply (u : Space) (hu : ‖u‖ = 1) (h : ℝ) (y : Plane) :
    planeIso u hu h y = frameMap u hu (h, y) := rfl

lemma range_planeIso (u : Space) (hu : ‖u‖ = 1) (h : ℝ) :
    Set.range (planeIso u hu h) = {x : Space | inner ℝ u x = h} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact inner_u_frameMap u hu (h, y)
  · intro hx
    let p := (frameMap u hu).symm x
    have hpx : frameMap u hu p = x := (frameMap u hu).apply_symm_apply x
    have hp1 : p.1 = h := by
      rw [← inner_u_frameMap u hu p, hpx, hx]
    refine ⟨p.2, ?_⟩
    rw [planeIso_apply, ← hp1, Prod.mk.eta, hpx]

lemma volume_preimage_affineIsometry_eq {e₁ e₂ : Plane →ᵃⁱ[ℝ] Space}
    (hr : Set.range e₁ = Set.range e₂) (F : Set Space) :
    volume (e₁ ⁻¹' F) = volume (e₂ ⁻¹' F) := by
  have hinj₂ : Function.Injective e₂ := e₂.isometry.injective
  have hmem : ∀ y : Plane, ∃ z : Plane, e₂ z = e₁ y := fun y => by
    have : e₁ y ∈ Set.range e₂ := hr ▸ ⟨y, rfl⟩
    exact this
  choose g hg using hmem
  have hgi : Isometry g := by
    intro x y
    have h1 := e₂.isometry.edist_eq (g x) (g y)
    have h2 := e₁.isometry.edist_eq x y
    rw [hg x, hg y] at h1
    exact h1.symm.trans h2
  have hgsurj : Function.Surjective g := by
    intro z
    have : e₂ z ∈ Set.range e₁ := hr.symm ▸ ⟨z, rfl⟩
    rcases this with ⟨y, hy⟩
    exact ⟨y, hinj₂ ((hg y).trans hy)⟩
  let g0 : Plane := g 0
  have hlin_rel : ∀ y : Plane,
      e₂.linearIsometry (g y - g0) = e₁.linearIsometry y := fun y => by
    have h1 : e₁ y = e₁.linearIsometry y + e₁ 0 := by
      have := e₁.map_vadd (0 : Plane) y
      simpa [vadd_eq_add] using this
    have h2 : e₂ (g y) = e₂.linearIsometry (g y - g0) + e₂ g0 := by
      have := e₂.map_vadd g0 (g y - g0)
      simpa [vadd_eq_add, sub_add_cancel] using this
    have h0 : e₂ g0 = e₁ 0 := hg 0
    have heq := (hg y).symm
    rw [h1, h2, h0] at heq
    exact add_right_cancel heq.symm
  let Llin : Plane →ₗᵢ[ℝ] Plane :=
    { toFun := fun y => g y - g0
      map_add' := fun x y => by
        apply e₂.linearIsometry.injective
        rw [map_add, hlin_rel, hlin_rel, hlin_rel, map_add]
      map_smul' := fun c x => by
        apply e₂.linearIsometry.injective
        rw [map_smul, hlin_rel, hlin_rel, map_smul]
        rfl
      norm_map' := fun y => by
        change ‖g y - g0‖ = ‖y‖
        rw [← e₂.linearIsometry.norm_map, hlin_rel, e₁.linearIsometry.norm_map] }
  have hLsurj : Function.Surjective Llin := by
    intro z
    rcases hgsurj (z + g0) with ⟨y, hy⟩
    exact ⟨y, by change g y - g0 = z; rw [hy, add_sub_cancel_right]⟩
  let Leq : Plane ≃ₗᵢ[ℝ] Plane :=
    LinearIsometryEquiv.ofSurjective Llin hLsurj
  have hg_eq : ∀ y, g y = g0 + Leq y := fun y => by
    change g y = g0 + (g y - g0)
    abel
  have hpre : e₁ ⁻¹' F = Leq.toMeasurableEquiv ⁻¹' ((fun z => g0 + z) ⁻¹' (e₂ ⁻¹' F)) := by
    ext y
    simp only [mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, ← hg_eq, hg]
  have hmp : MeasurePreserving Leq.toMeasurableEquiv volume volume := Leq.measurePreserving
  rw [hpre, hmp.measure_preimage_equiv, measure_preimage_add]

lemma facetArea_eq_volume_div_norm {n : Space}
    (hn : OMA.S_mo_514288.lorentz n n = 1 ∨ OMA.S_mo_514288.lorentz n n = -1)
    {b : ℝ} {e : Plane →ᵃⁱ[ℝ] Space}
    (he : Set.range e = OMA.S_mo_514288.supportingPlane n b) (F : Set Space) :
    OMA.S_mo_514288.facetArea e F = (volume (e ⁻¹' F)).toReal / ‖n‖ := by
  have hnpos : 0 < ‖n‖ := norm_pos_of_lorentz_unit hn
  let u : Space := ‖n‖⁻¹ • eta n
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, norm_inv, norm_norm, eta.norm_map, inv_mul_cancel₀ hnpos.ne']
  set e0 : Space := e.toAffineMap.linear (EuclideanSpace.single (0 : Fin 2) 1)
  set e1 : Space := e.toAffineMap.linear (EuclideanSpace.single (1 : Fin 2) 1)
  have he0_norm : ‖e0‖ = 1 := by
    change ‖e.linearIsometry (EuclideanSpace.single (0 : Fin 2) 1)‖ = 1
    rw [e.linearIsometry.norm_map]
    simp
  have he1_norm : ‖e1‖ = 1 := by
    change ‖e.linearIsometry (EuclideanSpace.single (1 : Fin 2) 1)‖ = 1
    rw [e.linearIsometry.norm_map]
    simp
  have he01 : inner ℝ e0 e1 = 0 := by
    change inner ℝ (e.linearIsometry (EuclideanSpace.single (0 : Fin 2) 1))
      (e.linearIsometry (EuclideanSpace.single (1 : Fin 2) 1)) = 0
    rw [e.linearIsometry.inner_map_map, plane_inner]
    simp
  have hortho : ∀ v : Plane, inner ℝ u (e.toAffineMap.linear v) = 0 := fun v => by
    have h0 : e 0 ∈ OMA.S_mo_514288.supportingPlane n b := he ▸ ⟨0, rfl⟩
    have hv : e (v +ᵥ (0 : Plane)) ∈ OMA.S_mo_514288.supportingPlane n b :=
      he ▸ ⟨v +ᵥ (0 : Plane), rfl⟩
    change OMA.S_mo_514288.lorentz n (e 0) = b at h0
    change OMA.S_mo_514288.lorentz n (e (v +ᵥ (0 : Plane))) = b at hv
    rw [e.map_vadd, vadd_eq_add] at hv
    have hsub : OMA.S_mo_514288.lorentz n (e.toAffineMap.linear v) = 0 := by
      rw [← inner_eta] at h0 hv ⊢
      rw [inner_add_right] at hv
      change inner ℝ (eta n) (e.toAffineMap.linear v) + inner ℝ (eta n) (e 0) = b at hv
      linarith
    dsimp [u]
    rw [inner_smul_left, inner_eta, hsub]
    simp
  have he0u : inner ℝ e0 u = 0 := by rw [real_inner_comm]; exact hortho _
  have he1u : inner ℝ e1 u = 0 := by rw [real_inner_comm]; exact hortho _
  have hsum : e0 0 ^ 2 + e1 0 ^ 2 + u 0 ^ 2 = 1 :=
    ortho_coord_sq_sum he0_norm he1_norm hu_norm he01 he0u he1u
  have hlor0 : OMA.S_mo_514288.lorentz e0 e0 = 1 - 2 * e0 0 ^ 2 := by
    have := space_norm_sq e0; rw [he0_norm] at this
    rw [OMA.S_mo_514288.lorentz]; linarith
  have hlor1 : OMA.S_mo_514288.lorentz e1 e1 = 1 - 2 * e1 0 ^ 2 := by
    have := space_norm_sq e1; rw [he1_norm] at this
    rw [OMA.S_mo_514288.lorentz]; linarith
  have hlor01 : OMA.S_mo_514288.lorentz e0 e1 = -2 * e0 0 * e1 0 := by
    have := space_inner e0 e1; rw [he01] at this
    rw [OMA.S_mo_514288.lorentz]; linarith
  have hu0 : u 0 = -n 0 / ‖n‖ := by
    dsimp [u, eta]
    simp [etaFun_apply_0, div_eq_inv_mul]
  have hdet :
      OMA.S_mo_514288.lorentz e0 e0 * OMA.S_mo_514288.lorentz e1 e1 -
        OMA.S_mo_514288.lorentz e0 e1 ^ 2 =
        -(OMA.S_mo_514288.lorentz n n) / ‖n‖ ^ 2 := by
    rw [hlor0, hlor1, hlor01]
    have h1 : (1 - 2 * e0 0 ^ 2) * (1 - 2 * e1 0 ^ 2) - (-2 * e0 0 * e1 0) ^ 2 =
        2 * u 0 ^ 2 - 1 := by
      nlinarith
    rw [h1, hu0]
    have hnsq := space_norm_sq n
    rw [OMA.S_mo_514288.lorentz]
    field_simp [hnpos.ne']
    linarith
  have habs :
      |OMA.S_mo_514288.lorentz e0 e0 * OMA.S_mo_514288.lorentz e1 e1 -
        OMA.S_mo_514288.lorentz e0 e1 ^ 2| = 1 / ‖n‖ ^ 2 := by
    rw [hdet, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hnpos)]
    rcases hn with h | h <;> rw [h] <;> norm_num
  have hsqrt :
      Real.sqrt |OMA.S_mo_514288.lorentz e0 e0 * OMA.S_mo_514288.lorentz e1 e1 -
        OMA.S_mo_514288.lorentz e0 e1 ^ 2| = ‖n‖⁻¹ := by
    rw [habs, one_div, Real.sqrt_inv, Real.sqrt_sq hnpos.le]
  rw [OMA.S_mo_514288.facetArea, hsqrt, div_eq_mul_inv]

def EucRealizes {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (A : Fin k → ℝ) (P : Set Space) : Prop :=
  IsCompact P ∧ (interior P).Nonempty ∧
    ∃ h : Fin k → ℝ,
      P = (⋂ i, {x : Space | inner ℝ (u i) x ≤ h i}) ∧
      ∀ i : Fin k,
        (volume ((planeIso (u i) (hu i) (h i)) ⁻¹'
          (P ∩ {x : Space | inner ℝ (u i) x = h i}))).toReal = A i

lemma lorentz_data_to_euc {k : ℕ} (n : Fin k → Space) (w : Fin k → ℝ)
    (hinj : Function.Injective n)
    (hspan : Submodule.span ℝ (Set.range n) = ⊤)
    (hunit : ∀ i, OMA.S_mo_514288.lorentz (n i) (n i) = 1 ∨
      OMA.S_mo_514288.lorentz (n i) (n i) = -1)
    (hw : ∀ i, 0 < w i) (hsum : (∑ i, w i • n i) = 0) :
    let u : Fin k → Space := fun i => ‖n i‖⁻¹ • eta (n i)
    let A : Fin k → ℝ := fun i => w i * ‖n i‖
    Function.Injective u ∧ Submodule.span ℝ (Set.range u) = ⊤ ∧
    (∀ i, ‖u i‖ = 1) ∧ (∀ i, 0 < A i) ∧ (∑ i, A i • u i) = 0 := by
  intro u A
  have hnpos : ∀ i, 0 < ‖n i‖ := fun i => norm_pos_of_lorentz_unit (hunit i)
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i => by
    dsimp [u]
    rw [norm_smul, norm_inv, norm_norm, eta.norm_map, inv_mul_cancel₀ (hnpos i).ne']
  have hA_pos : ∀ i, 0 < A i := fun i => mul_pos (hw i) (hnpos i)
  have hA_sum : (∑ i, A i • u i) = 0 := by
    have h1 : ∀ i, A i • u i = eta (w i • n i) := fun i => by
      dsimp [A, u]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hnpos i).ne', mul_one, map_smul]
    simp_rw [h1, ← map_sum, hsum, map_zero]
  have hu_inj : Function.Injective u := by
    intro i j hij
    have hscaled : eta (‖n i‖⁻¹ • n i) = eta (‖n j‖⁻¹ • n j) := by
      simpa [u, map_smul] using hij
    have hneq : ‖n i‖⁻¹ • n i = ‖n j‖⁻¹ • n j := eta.injective hscaled
    have hni : n i = (‖n i‖ / ‖n j‖) • n j := by
      have h2 := congrArg (fun v => ‖n i‖ • v) hneq
      simp only [smul_smul, mul_inv_cancel₀ (hnpos i).ne', one_smul] at h2
      simpa [div_eq_mul_inv] using h2
    have hlor : OMA.S_mo_514288.lorentz (n i) (n i) =
        (‖n i‖ / ‖n j‖) ^ 2 * OMA.S_mo_514288.lorentz (n j) (n j) := by
      set c := ‖n i‖ / ‖n j‖
      rw [← inner_eta, ← inner_eta, hni, map_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have hcpos : 0 < ‖n i‖ / ‖n j‖ := div_pos (hnpos i) (hnpos j)
    have hc1 : ‖n i‖ / ‖n j‖ = 1 := by
      rcases hunit i with hi | hi <;> rcases hunit j with hj | hj <;> rw [hi, hj] at hlor
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith
    rw [hc1, one_smul] at hni
    exact hinj hni
  have hu_span : Submodule.span ℝ (Set.range u) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : eta x ∈ Submodule.span ℝ (Set.range n) := by rw [hspan]; trivial
    have hmap : eta (eta x) ∈ Submodule.map eta.toLinearMap (Submodule.span ℝ (Set.range n)) :=
      ⟨eta x, hx, rfl⟩
    have hinv : eta (eta x) = x := etaFun_invol x
    rw [hinv, Submodule.map_span] at hmap
    refine Submodule.span_le.mpr ?_ hmap
    rintro y ⟨z, ⟨i, rfl⟩, rfl⟩
    have hy : eta (n i) = ‖n i‖ • u i := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ (hnpos i).ne', one_smul]
    rw [show eta.toLinearMap (n i) = ‖n i‖ • u i from hy]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨hu_inj, hu_span, hu_norm, hA_pos, hA_sum⟩

lemma realizes_iff_eucRealizes {k : ℕ} (n : Fin k → Space) (w : Fin k → ℝ)
    (hunit : ∀ i, OMA.S_mo_514288.lorentz (n i) (n i) = 1 ∨
      OMA.S_mo_514288.lorentz (n i) (n i) = -1)
    (hu : ∀ i, ‖‖n i‖⁻¹ • eta (n i)‖ = 1) (P : Set Space) :
    OMA.S_mo_514288.Realizes n w P ↔
      EucRealizes (fun i => ‖n i‖⁻¹ • eta (n i)) hu (fun i => w i * ‖n i‖) P := by
  have hnpos : ∀ i, 0 < ‖n i‖ := fun i => norm_pos_of_lorentz_unit (hunit i)
  let u : Fin k → Space := fun i => ‖n i‖⁻¹ • eta (n i)
  have hhs : ∀ i b x, OMA.S_mo_514288.lorentz (n i) x ≤ b ↔
      inner ℝ (u i) x ≤ b / ‖n i‖ := fun i b x => by
    dsimp [u]
    rw [inner_smul_left, inner_eta, conj_trivial, ← div_eq_inv_mul,
      div_le_div_iff_of_pos_right (hnpos i)]
  have hpl : ∀ i b, OMA.S_mo_514288.supportingPlane (n i) b =
      {x : Space | inner ℝ (u i) x = b / ‖n i‖} := fun i b => by
    ext x
    simp only [OMA.S_mo_514288.supportingPlane, mem_ofPred_eq]
    dsimp [u]
    rw [inner_smul_left, inner_eta, conj_trivial, ← div_eq_inv_mul,
      div_eq_div_iff (hnpos i).ne' (hnpos i).ne', mul_eq_mul_right_iff]
    simp [(hnpos i).ne']
  constructor
  · rintro ⟨hcomp, hint, b, hP, harea⟩
    refine ⟨hcomp, hint, fun i => b i / ‖n i‖, ?_, ?_⟩
    · rw [hP]
      ext x
      simp only [mem_iInter, mem_ofPred_eq, hhs]
      rfl
    · intro i
      rcases harea i with ⟨e, he, hfa⟩
      have hrange : Set.range e = Set.range (planeIso (u i) (hu i) (b i / ‖n i‖)) := by
        rw [he, hpl, range_planeIso]
      have hvol := volume_preimage_affineIsometry_eq hrange
        (P ∩ {x : Space | inner ℝ (u i) x = b i / ‖n i‖})
      rw [facetArea_eq_volume_div_norm (hunit i) he, hpl] at hfa
      rw [← hvol]
      exact (div_eq_iff (hnpos i).ne').mp hfa
  · rintro ⟨hcomp, hint, h, hP, harea⟩
    refine ⟨hcomp, hint, fun i => h i * ‖n i‖, ?_, ?_⟩
    · rw [hP]
      ext x
      simp only [mem_iInter, mem_ofPred_eq, hhs, mul_div_cancel_right₀ _ (hnpos _).ne']
      rfl
    · intro i
      refine ⟨planeIso (u i) (hu i) (h i), ?_, ?_⟩
      · rw [range_planeIso, hpl, mul_div_cancel_right₀ _ (hnpos i).ne']
      · have hrange : Set.range (planeIso (u i) (hu i) (h i)) =
            OMA.S_mo_514288.supportingPlane (n i) (h i * ‖n i‖) := by
          rw [range_planeIso, hpl, mul_div_cancel_right₀ _ (hnpos i).ne']
        rw [facetArea_eq_volume_div_norm (hunit i) hrange, hpl,
          mul_div_cancel_right₀ _ (hnpos i).ne', harea i,
          mul_div_cancel_right₀ _ (hnpos i).ne']

lemma volume_hyperplane_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v : E} (hv : v ≠ 0) (c : ℝ) :
    volume {x : E | inner ℝ v x = c} = 0 := by
  let S : AffineSubspace ℝ E :=
    { carrier := {x : E | inner ℝ v x = c}
      smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ h1 h2 h3 => by
        simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at h1 h2 h3 ⊢
        rw [inner_add_right, inner_smul_right, inner_sub_right, h1, h2, h3]
        ring }
  have hne : S ≠ ⊤ := by
    intro htop
    have h1 : (0 : E) ∈ S := by rw [htop]; trivial
    have h2 : v ∈ S := by rw [htop]; trivial
    change inner ℝ v 0 = c at h1
    change inner ℝ v v = c at h2
    rw [inner_zero_right] at h1
    rw [real_inner_self_eq_norm_sq, ← h1] at h2
    exact hv (norm_eq_zero.mp (by nlinarith [norm_nonneg v]))
  exact Measure.addHaar_affineSubspace volume S hne

lemma integral_indicator_one_eq_toReal {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {s : Set E} (hs : MeasurableSet s) :
    ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ = (μ s).toReal := by
  rw [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one, measureReal_def]

def poly {k : ℕ} (u : Fin k → Space) (h : Fin k → ℝ) : Set Space :=
  ⋂ i, {x : Space | inner ℝ (u i) x ≤ h i}

noncomputable def polyVol {k : ℕ} (u : Fin k → Space) (h : Fin k → ℝ) : ℝ :=
  (volume (poly u h)).toReal

def facetSet {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (h : Fin k → ℝ) (i : Fin k) : Set Plane :=
  planeIso (u i) (hu i) (h i) ⁻¹' (poly u h ∩ {x : Space | inner ℝ (u i) x = h i})

def sliceSet {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (h : Fin k → ℝ) (i : Fin k) (t : ℝ) : Set Plane :=
  {y : Plane | ∀ j : Fin k, j ≠ i → inner ℝ (u j) (frameMap (u i) (hu i) (t, y)) ≤ h j}

noncomputable def facetArea2 {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (h : Fin k → ℝ) (i : Fin k) : ℝ :=
  (volume (facetSet u hu h i)).toReal

noncomputable def sliceArea2 {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (h : Fin k → ℝ) (i : Fin k) (t : ℝ) : ℝ :=
  (volume (sliceSet u hu h i t)).toReal

lemma facetSet_eq_sliceSet {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (h : Fin k → ℝ) (i : Fin k) :
    facetSet u hu h i = sliceSet u hu h i (h i) := by
  ext y
  simp only [facetSet, sliceSet, poly, mem_preimage, mem_inter_iff, mem_iInter, mem_ofPred_eq,
    planeIso_apply, inner_u_frameMap]
  constructor
  · rintro ⟨hy, _⟩ j _
    exact hy j
  · intro hy
    refine ⟨fun j => ?_, trivial⟩
    by_cases hji : j = i
    · subst hji
      rw [inner_u_frameMap]
    · exact hy j hji

lemma facetArea2_eq_sliceArea2 {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (h : Fin k → ℝ) (i : Fin k) :
    facetArea2 u hu h i = sliceArea2 u hu h i (h i) := by
  rw [facetArea2, sliceArea2, facetSet_eq_sliceSet]

lemma poly_isClosed {k : ℕ} (u : Fin k → Space) (h : Fin k → ℝ) :
    IsClosed (poly u h) := by
  refine isClosed_iInter fun i => ?_
  exact isClosed_le (continuous_const.inner continuous_id) continuous_const

lemma poly_measurableSet {k : ℕ} (u : Fin k → Space) (h : Fin k → ℝ) :
    MeasurableSet (poly u h) :=
  (poly_isClosed u h).measurableSet

lemma poly_convex {k : ℕ} (u : Fin k → Space) (h : Fin k → ℝ) :
    Convex ℝ (poly u h) := by
  refine convex_iInter fun i => ?_
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc a * inner ℝ (u i) x + b * inner ℝ (u i) y
      ≤ a * h i + b * h i := by gcongr
    _ = h i := by rw [← add_mul, hab, one_mul]

lemma sliceSet_isClosed {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (h : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    IsClosed (sliceSet u hu h i t) := by
  have heq : sliceSet u hu h i t =
      ⋂ j : Fin k, ⋂ (_ : j ≠ i),
        {y : Plane | inner ℝ (u j) (frameMap (u i) (hu i) (t, y)) ≤ h j} := by
    ext y; simp [sliceSet]
  rw [heq]
  refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  have hcont : Continuous (fun y : Plane => frameMap (u i) (hu i) (t, y)) := by
    simp only [frameMap_apply]
    have h0 : Continuous (fun y : Plane => y 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun y : Plane => y 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (continuous_const.add (h0.smul continuous_const)).add (h1.smul continuous_const)
  exact isClosed_le (continuous_const.inner hcont) continuous_const

lemma sliceSet_measurableSet {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (h : Fin k → ℝ) (i : Fin k) (t : ℝ) :
    MeasurableSet (sliceSet u hu h i t) :=
  (sliceSet_isClosed u hu h i t).measurableSet

lemma poly_preimage_add {k : ℕ} (u : Fin k → Space) (h : Fin k → ℝ) (c : Space) :
    (fun x => x + c) ⁻¹' poly u h = poly u (fun i => h i - inner ℝ (u i) c) := by
  ext x
  simp only [poly, mem_preimage, mem_iInter, mem_ofPred_eq, inner_add_right]
  constructor <;> intro hx i <;> linarith [hx i]

lemma poly_image_add {k : ℕ} (u : Fin k → Space) (h : Fin k → ℝ) (c : Space) :
    (fun x => c + x) '' poly u h = poly u (fun i => h i + inner ℝ (u i) c) := by
  ext y
  simp only [poly, mem_image, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    rw [inner_add_right]
    linarith [hx i]
  · intro hy
    refine ⟨y - c, fun i => ?_, by abel⟩
    rw [inner_sub_right]
    linarith [hy i]

lemma polyVol_translate {k : ℕ} (u : Fin k → Space) (h : Fin k → ℝ) (c : Space) :
    polyVol u (fun i => h i - inner ℝ (u i) c) = polyVol u h := by
  rw [polyVol, polyVol, ← poly_preimage_add, measure_preimage_add_right]

lemma facetArea2_translate {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (h : Fin k → ℝ) (c : Space) (i : Fin k) :
    facetArea2 u hu (fun j => h j - inner ℝ (u j) c) i = facetArea2 u hu h i := by
  rw [facetArea2, facetArea2, facetSet_eq_sliceSet, facetSet_eq_sliceSet]
  let yc : Plane := WithLp.toLp 2 ![inner ℝ (frameV0 (u i)) c, inner ℝ (frameV1 (u i)) c]
  have hdecomp : c = inner ℝ (u i) c • u i + yc 0 • frameV0 (u i) + yc 1 • frameV1 (u i) := by
    let p := (frameMap (u i) (hu i)).symm c
    have hpc : frameMap (u i) (hu i) p = c := (frameMap (u i) (hu i)).apply_symm_apply c
    have hp1 : p.1 = inner ℝ (u i) c := by rw [← hpc, inner_u_frameMap]
    have h01 : inner ℝ (frameV0 (u i)) (u i) = 0 := by rw [real_inner_comm, inner_u_frameV0 (hu i)]
    have h02 : inner ℝ (frameV1 (u i)) (u i) = 0 := by rw [real_inner_comm, inner_u_frameV1 (u i)]
    have h12 : inner ℝ (frameV1 (u i)) (frameV0 (u i)) = 0 := by
      rw [real_inner_comm, inner_frameV0_frameV1 (u i)]
    have hp20 : p.2 0 = yc 0 := by
      have h1 : inner ℝ (frameV0 (u i)) c = p.2 0 := by
        rw [← hpc, frameMap_apply, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          h01, real_inner_self_eq_norm_sq, frameV0_norm (hu i), inner_frameV0_frameV1 (u i)]
        ring
      change p.2 0 = inner ℝ (frameV0 (u i)) c
      exact h1.symm
    have hp21 : p.2 1 = yc 1 := by
      have h1 : inner ℝ (frameV1 (u i)) c = p.2 1 := by
        rw [← hpc, frameMap_apply, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right,
          h02, h12, real_inner_self_eq_norm_sq, frameV1_norm (hu i)]
        ring
      change p.2 1 = inner ℝ (frameV1 (u i)) c
      exact h1.symm
    conv_lhs => rw [← hpc, frameMap_apply, hp1, hp20, hp21]
  have hpre : sliceSet u hu (fun j => h j - inner ℝ (u j) c) i (h i - inner ℝ (u i) c) =
      (fun y => y + yc) ⁻¹' sliceSet u hu h i (h i) := by
    ext y
    simp only [sliceSet, mem_preimage, mem_ofPred_eq]
    have hfm : frameMap (u i) (hu i) (h i - inner ℝ (u i) c, y) + c =
        frameMap (u i) (hu i) (h i, y + yc) := by
      simp only [frameMap_apply, PiLp.add_apply]
      conv_lhs => arg 2; rw [hdecomp]
      simp only [sub_smul, add_smul]
      abel
    constructor
    · intro hy j hji
      have := hy j hji
      rw [← hfm, inner_add_right]
      linarith
    · intro hy j hji
      have := hy j hji
      rw [← hfm, inner_add_right] at this
      linarith
  rw [hpre, measure_preimage_add_right]

lemma poly_smul_pos {k : ℕ} (u : Fin k → Space) (h : Fin k → ℝ) {c : ℝ} (hc : 0 < c) :
    c • poly u h = poly u (fun i => c * h i) := by
  ext x
  simp only [poly, mem_smul_set, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hy i) hc.le
  · intro hx
    refine ⟨c⁻¹ • x, fun i => ?_, smul_inv_smul₀ hc.ne' x⟩
    rw [inner_smul_right, inv_mul_le_iff₀ hc]
    exact hx i

lemma polyVol_smul_pos {k : ℕ} (u : Fin k → Space) (h : Fin k → ℝ) {c : ℝ} (hc : 0 < c) :
    polyVol u (fun i => c * h i) = c ^ 3 * polyVol u h := by
  rw [polyVol, polyVol, ← poly_smul_pos u h hc, Measure.addHaar_smul_of_nonneg volume hc.le,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

lemma facetArea2_smul_pos {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (h : Fin k → ℝ) {c : ℝ} (hc : 0 < c) (i : Fin k) :
    facetArea2 u hu (fun j => c * h j) i = c ^ 2 * facetArea2 u hu h i := by
  rw [facetArea2, facetArea2, facetSet_eq_sliceSet, facetSet_eq_sliceSet]
  have hsmul : c • sliceSet u hu h i (h i) = sliceSet u hu (fun j => c * h j) i (c * h i) := by
    ext y
    simp only [sliceSet, mem_smul_set, mem_ofPred_eq]
    have hfm : ∀ z : Plane, frameMap (u i) (hu i) (c * h i, c • z) =
        c • frameMap (u i) (hu i) (h i, z) := fun z => by
      simp only [frameMap_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
    constructor
    · rintro ⟨z, hz, rfl⟩ j hji
      rw [hfm, inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hz j hji) hc.le
    · intro hy
      refine ⟨c⁻¹ • y, fun j hji => ?_, smul_inv_smul₀ hc.ne' y⟩
      have h1 : frameMap (u i) (hu i) (c * h i, y) =
          c • frameMap (u i) (hu i) (h i, c⁻¹ • y) := by
        simpa [smul_inv_smul₀ hc.ne'] using hfm (c⁻¹ • y)
      have := hy j hji
      rw [h1, inner_smul_right] at this
      exact le_of_mul_le_mul_left this hc
  rw [← hsmul, Measure.addHaar_smul_of_nonneg volume hc.le,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

lemma poly_convex_comb_subset {k : ℕ} (u : Fin k → Space) (h₁ h₂ : Fin k → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • poly u h₁ + t • poly u h₂ ⊆ poly u (fun i => (1 - t) * h₁ i + t * h₂ i) := by
  rintro x ⟨a, ⟨x₁, hx₁, rfl⟩, b, ⟨x₂, hx₂, rfl⟩, rfl⟩
  simp only [poly, mem_iInter, mem_ofPred_eq] at hx₁ hx₂ ⊢
  intro i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc (1 - t) * inner ℝ (u i) x₁ + t * inner ℝ (u i) x₂
      ≤ (1 - t) * h₁ i + t * h₂ i := by
        have h1 : 0 ≤ 1 - t := by linarith
        gcongr
        · exact hx₁ i
        · exact hx₂ i

lemma exists_pos_inner_bound {k : ℕ} (u : Fin k → Space)
    (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    (A : Fin k → ℝ) (hA : ∀ i, 0 < A i) (hAsum : (∑ i, A i • u i) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x := by
  have hk : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : IsEmpty (Fin k) := ⟨fun i => by
      have : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
      rw [hempty] at this
      exact Finset.notMem_empty i this⟩
    have h1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∈ Submodule.span ℝ (Set.range u) := by
      rw [hspan]; trivial
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
    have h2 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = (0 : Space) 0 := congrArg (· 0) h1
    simp at h2
  let m : Space → ℝ := fun x => Finset.univ.sup' hk (fun i => inner ℝ (u i) x)
  have hm_pos : ∀ x : Space, x ≠ 0 → 0 < m x := fun x hx => by
    by_contra hle
    push Not at hle
    have hall : ∀ i : Fin k, inner ℝ (u i) x ≤ 0 := fun i =>
      le_trans (Finset.le_sup' (fun j => inner ℝ (u j) x) (Finset.mem_univ i)) hle
    have hsum0 : ∑ i : Fin k, A i * inner ℝ (u i) x = 0 := by
      have h1 : inner ℝ (∑ i : Fin k, A i • u i) x = 0 := by rw [hAsum, inner_zero_left]
      rw [sum_inner] at h1
      simpa only [inner_smul_left, conj_trivial] using h1
    have hzero : ∀ i : Fin k, inner ℝ (u i) x = 0 := fun i => by
      have hle' : ∀ j ∈ (Finset.univ : Finset (Fin k)), A j * inner ℝ (u j) x ≤ 0 := fun j _ =>
        mul_nonpos_of_nonneg_of_nonpos (hA j).le (hall j)
      have hneg : ∑ j : Fin k, -(A j * inner ℝ (u j) x) = 0 := by
        rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => by linarith [hle' j hj])).mp hneg i
        (Finset.mem_univ i)
      have hmul : A i * inner ℝ (u i) x = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (hA i).ne'
    have horth : ∀ y : Space, inner ℝ y x = 0 := fun y => by
      have hy : y ∈ Submodule.span ℝ (Set.range u) := by rw [hspan]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩; exact hzero i
      · exact inner_zero_left x
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
    have hxx := horth x
    rw [real_inner_self_eq_norm_sq] at hxx
    exact hx (norm_eq_zero.mp (by nlinarith [norm_nonneg x]))
  have hm_cont : Continuous m := by
    have h1 : ∀ s : Finset (Fin k), (hs : s.Nonempty) →
        Continuous (fun x : Space => s.sup' hs (fun i => inner ℝ (u i) x)) := by
      intro s
      refine Finset.induction_on s (fun hs => (Finset.not_nonempty_empty hs).elim) ?_
      intro a s ha ih _
      by_cases hse : s.Nonempty
      · have heq : (fun x : Space => (insert a s).sup' (Finset.insert_nonempty a s)
            (fun i => inner ℝ (u i) x)) =
            fun x => max (inner ℝ (u a) x) (s.sup' hse (fun i => inner ℝ (u i) x)) := by
          ext x; exact Finset.sup'_insert hse _
        rw [heq]
        exact (continuous_const.inner continuous_id).max (ih hse)
      · rw [Finset.not_nonempty_iff_eq_empty] at hse
        subst hse
        simpa using continuous_const.inner continuous_id
    exact h1 Finset.univ hk
  have hsphere_comp : IsCompact (Metric.sphere (0 : Space) 1) := isCompact_sphere 0 1
  have hsphere_ne : (Metric.sphere (0 : Space) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hsphere_comp.exists_isMinOn hsphere_ne hm_cont.continuousOn
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hx₀; norm_num at hx₀
  refine ⟨m x₀, hm_pos x₀ hx₀_ne, fun x => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨i, _⟩ := hk
    exact ⟨i, by simp⟩
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : Space := ‖x‖⁻¹ • x
    have hy : y ∈ Metric.sphere (0 : Space) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
    have hmy : m x₀ ≤ m y := hmin hy
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hk (fun i => inner ℝ (u i) y)
    refine ⟨i, ?_⟩
    have h1 : m x₀ ≤ inner ℝ (u i) y := hi ▸ hmy
    dsimp [y] at h1
    rw [inner_smul_right] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hxn.le
    rw [← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul] at h2
    linarith

lemma poly_subset_closedBall {k : ℕ} {u : Fin k → Space} {δ : ℝ}
    (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x)
    (h : Fin k → ℝ) (M : ℝ) (hM : ∀ i, h i ≤ M) :
    poly u h ⊆ Metric.closedBall 0 (max M 0 / δ) := by
  intro x hx
  simp only [poly, mem_iInter, mem_ofPred_eq] at hx
  obtain ⟨i, hi⟩ := hb x
  rw [mem_closedBall_zero_iff]
  have h1 : δ * ‖x‖ ≤ max M 0 := le_trans hi (le_trans (hx i) (le_trans (hM i) (le_max_left M 0)))
  exact (le_div_iff₀' hδ).mpr h1

lemma poly_isCompact {k : ℕ} {u : Fin k → Space} {δ : ℝ}
    (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x)
    (h : Fin k → ℝ) : IsCompact (poly u h) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i : Fin k, h i ≤ M :=
    ⟨∑ i : Fin k, |h i|, fun i => le_trans (le_abs_self (h i))
      (Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i))⟩
  exact (isCompact_closedBall (0 : Space) (max M 0 / δ)).of_isClosed_subset
    (poly_isClosed u h) (poly_subset_closedBall hδ hb h M hM)

lemma sliceSet_subset_closedBall {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x)
    (h : Fin k → ℝ) (i : Fin k) (t M : ℝ) (hM : ∀ j, h j ≤ M) (ht : t ≤ M) :
    sliceSet u hu h i t ⊆ Metric.closedBall 0 (max M 0 / δ) := by
  intro y hy
  let x := frameMap (u i) (hu i) (t, y)
  have hx : x ∈ poly u (fun _ => M) := by
    simp only [poly, mem_iInter, mem_ofPred_eq]
    intro j
    by_cases hji : j = i
    · subst hji; rw [inner_u_frameMap]; exact ht
    · exact le_trans (hy j hji) (hM j)
  have hxb : ‖x‖ ≤ max M 0 / δ := by
    have := poly_subset_closedBall hδ hb (fun _ => M) M (fun _ => le_rfl) hx
    rwa [mem_closedBall_zero_iff] at this
  have hyn : ‖y‖ ≤ ‖x‖ := by
    have hsq : ‖x‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
      have h1 : ‖x‖ = ‖WithLp.toLp 2 (t, y)‖ := by
        change ‖frameEquiv (u i) (hu i) (WithLp.toLp 2 (t, y))‖ = _
        exact (frameEquiv (u i) (hu i)).norm_map _
      rw [h1, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      rfl
    nlinarith [norm_nonneg y, norm_nonneg x, sq_nonneg t]
  rw [mem_closedBall_zero_iff]
  exact le_trans hyn hxb

lemma continuous_polyVol {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x) :
    Continuous (polyVol u) := by
  rw [continuous_iff_continuousAt]
  intro h₀
  let M : ℝ := (∑ i : Fin k, |h₀ i|) + 1
  let R : ℝ := max M 0 / δ
  let bound : Space → ℝ := (Metric.closedBall (0 : Space) R).indicator (fun _ => 1)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      isClosed_closedBall.measurableSet
  have h_ev : ∀ᶠ h in 𝓝 h₀, ∀ i : Fin k, h i ≤ M := by
    have hball : Metric.ball h₀ 1 ∈ 𝓝 h₀ := Metric.ball_mem_nhds h₀ zero_lt_one
    filter_upwards [hball] with h hh i
    have hi : |h i - h₀ i| < 1 := by
      have := dist_le_pi_dist h h₀ i
      rw [Real.dist_eq] at this
      exact lt_of_le_of_lt this (Metric.mem_ball.mp hh)
    have hle : h₀ i ≤ ∑ j : Fin k, |h₀ j| :=
      le_trans (le_abs_self _)
        (Finset.single_le_sum (f := fun j => |h₀ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    linarith [(abs_lt.mp hi).2]
  have hnull : volume (⋃ i : Fin k, {x : Space | inner ℝ (u i) x = h₀ i}) = 0 := by
    refine measure_iUnion_null fun i => volume_hyperplane_eq_zero ?_ (h₀ i)
    intro h0; have := hu i; rw [h0, norm_zero] at this; norm_num at this
  have hlim : ∀ᵐ x ∂volume, Tendsto
      (fun h => (poly u h).indicator (fun _ => (1 : ℝ)) x) (𝓝 h₀)
      (𝓝 ((poly u h₀).indicator (fun _ => (1 : ℝ)) x)) := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists] at hx
    by_cases hmem : x ∈ poly u h₀
    · have hstrict : ∀ i : Fin k, inner ℝ (u i) x < h₀ i := fun i =>
        lt_of_le_of_ne (by simpa [poly] using mem_iInter.mp hmem i) (hx i)
      have hev : ∀ᶠ h in 𝓝 h₀, x ∈ poly u h := by
        have hopen : ∀ i : Fin k, {h : Fin k → ℝ | inner ℝ (u i) x < h i} ∈ 𝓝 h₀ := fun i =>
          (isOpen_lt continuous_const (continuous_apply i)).mem_nhds (hstrict i)
        have hall : (⋂ i : Fin k, {h : Fin k → ℝ | inner ℝ (u i) x < h i}) ∈ 𝓝 h₀ :=
          Filter.iInter_mem.mpr hopen
        filter_upwards [hall] with h hh
        simp only [poly, mem_iInter, mem_ofPred_eq] at hh ⊢
        exact fun i => (hh i).le
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with h hh
      simp [hh, hmem]
    · simp only [poly, mem_iInter, mem_ofPred_eq, not_forall, not_le] at hmem
      obtain ⟨i, hi⟩ := hmem
      have hev : ∀ᶠ h in 𝓝 h₀, x ∉ poly u h := by
        have hopen : {h : Fin k → ℝ | h i < inner ℝ (u i) x} ∈ 𝓝 h₀ :=
          (isOpen_lt (continuous_apply i) continuous_const).mem_nhds hi
        filter_upwards [hopen] with h hh hx'
        exact not_le_of_gt hh (by simpa [poly] using mem_iInter.mp hx' i)
      have hnot : x ∉ poly u h₀ := fun hx' =>
        not_le_of_gt hi (by simpa [poly] using mem_iInter.mp hx' i)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with h hh
      simp [hh, hnot]
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun h =>
      (aestronglyMeasurable_const.indicator (poly_measurableSet u h)))
    (by
      filter_upwards [h_ev] with h hh
      refine Eventually.of_forall fun x => ?_
      have hsub := poly_subset_closedBall hδ hb h M hh
      by_cases hx : x ∈ poly u h
      · have hxb : x ∈ Metric.closedBall (0 : Space) R := hsub hx
        simp only [bound, indicator_of_mem hx, indicator_of_mem hxb, norm_one, le_rfl]
      · simp only [indicator_of_notMem hx, norm_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) x)
    hbound_int hlim
  have heq : ∀ h : Fin k → ℝ,
      ∫ x, (poly u h).indicator (fun _ => (1 : ℝ)) x ∂volume = polyVol u h := fun h =>
    integral_indicator_one_eq_toReal (poly_measurableSet u h)
  simpa only [ContinuousAt, heq] using htend

lemma exists_strict_interior_of_polyVol_pos {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    {h : Fin k → ℝ} (hpos : 0 < polyVol u h) :
    ∃ x₀ : Space, ∀ i : Fin k, inner ℝ (u i) x₀ < h i := by
  by_contra hnone
  push Not at hnone
  have hsub : poly u h ⊆ ⋃ i : Fin k, {x : Space | inner ℝ (u i) x = h i} := by
    intro x hx
    obtain ⟨i, hi⟩ := hnone x
    exact mem_iUnion.mpr ⟨i, le_antisymm (by simpa [poly] using mem_iInter.mp hx i) hi⟩
  have hnull : volume (⋃ i : Fin k, {x : Space | inner ℝ (u i) x = h i}) = 0 := by
    refine measure_iUnion_null fun i => volume_hyperplane_eq_zero ?_ (h i)
    intro h0; have := hu i; rw [h0, norm_zero] at this; norm_num at this
  have hvol0 : volume (poly u h) = 0 := measure_mono_null hsub hnull
  rw [polyVol, hvol0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

lemma zero_mem_interior_poly_of_pos {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    {h : Fin k → ℝ} (hpos : ∀ i : Fin k, 0 < h i) :
    (0 : Space) ∈ interior (poly u h) := by
  by_cases hk : (Finset.univ : Finset (Fin k)).Nonempty
  · let r : ℝ := Finset.univ.inf' hk h
    have hr : 0 < r := (Finset.lt_inf'_iff hk).mpr fun i _ => hpos i
    have hsub : Metric.ball (0 : Space) r ⊆ poly u h := by
      intro x hx
      rw [mem_ball_zero_iff] at hx
      simp only [poly, mem_iInter, mem_ofPred_eq]
      intro i
      calc inner ℝ (u i) x ≤ ‖u i‖ * ‖x‖ := real_inner_le_norm _ _
        _ = ‖x‖ := by rw [hu i, one_mul]
        _ ≤ r := hx.le
        _ ≤ h i := Finset.inf'_le h (Finset.mem_univ i)
    exact mem_interior.mpr ⟨Metric.ball 0 r, hsub, isOpen_ball, mem_ball_self hr⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hk
    have htop : poly u h = Set.univ := by
      ext x; simp only [poly, mem_iInter, mem_univ, iff_true]
      intro i
      have : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
      rw [hk] at this
      exact (Finset.notMem_empty i this).elim
    rw [htop, interior_univ]
    trivial

lemma polyVol_pos_of_pos {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x)
    {h : Fin k → ℝ} (hpos : ∀ i : Fin k, 0 < h i) :
    0 < polyVol u h := by
  have hint := zero_mem_interior_poly_of_pos hu hpos
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hint
  have hsub : Metric.ball (0 : Space) r ⊆ poly u h := hball.trans interior_subset
  have hne0 : volume (poly u h) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hr) (measure_mono hsub))
  have hlt : volume (poly u h) ≠ ⊤ := (poly_isCompact hδ hb h).measure_lt_top.ne
  exact ENNReal.toReal_pos hne0 hlt

lemma inner_frameMap_split (u : Space) (hu : ‖u‖ = 1) (v : Space) (t : ℝ) (y : Plane) :
    inner ℝ v (frameMap u hu (t, y)) =
      t * inner ℝ v u +
        inner ℝ (WithLp.toLp 2 ![inner ℝ v (frameV0 u), inner ℝ v (frameV1 u)] : Plane) y := by
  rw [frameMap_apply, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right, plane_inner]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

lemma proj_plane_ne_zero_of_ne_pm {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : v ≠ u) (hneg : v ≠ -u) :
    (WithLp.toLp 2 ![inner ℝ v (frameV0 u), inner ℝ v (frameV1 u)] : Plane) ≠ 0 := by
  intro h0
  have hc0 : inner ℝ v (frameV0 u) = 0 := by
    have := congrArg (fun p : Plane => p 0) h0
    simpa using this
  have hc1 : inner ℝ v (frameV1 u) = 0 := by
    have := congrArg (fun p : Plane => p 1) h0
    simpa using this
  let p := (frameMap u hu).symm v
  have hpv : frameMap u hu p = v := (frameMap u hu).apply_symm_apply v
  have h12 : inner ℝ (frameV1 u) (frameV0 u) = 0 := by
    rw [real_inner_comm, inner_frameV0_frameV1 u]
  have hp20 : p.2 0 = 0 := by
    have h1 : inner ℝ v (frameV0 u) = p.2 0 := by
      rw [← hpv, frameMap_apply, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left,
        inner_u_frameV0 hu, real_inner_self_eq_norm_sq, frameV0_norm hu, h12]
      simp only [conj_trivial]; ring
    linarith
  have hp21 : p.2 1 = 0 := by
    have h1 : inner ℝ v (frameV1 u) = p.2 1 := by
      rw [← hpv, frameMap_apply, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left,
        inner_u_frameV1 u, inner_frameV0_frameV1 u,
        real_inner_self_eq_norm_sq, frameV1_norm hu]
      simp only [conj_trivial]; ring
    linarith
  have hv_eq : v = p.1 • u := by
    rw [← hpv, frameMap_apply, hp20, hp21]
    simp
  have hp1_sq : |p.1| = 1 := by
    have := congrArg norm hv_eq
    rw [hv, norm_smul, hu, mul_one, Real.norm_eq_abs] at this
    exact this.symm
  rcases eq_or_eq_neg_of_abs_eq hp1_sq with h1 | h1
  · rw [h1, one_smul] at hv_eq; exact hne hv_eq
  · rw [h1, neg_one_smul] at hv_eq; exact hneg hv_eq

lemma sliceSet_indicator_ae_tendsto {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u)
    (i : Fin k) {h₀ : Fin k → ℝ} (hh₀ : ∀ j, 0 < h₀ j) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∀ᵐ y ∂volume, Tendsto
      (fun p : (Fin k → ℝ) × ℝ => (sliceSet u hu p.1 i p.2).indicator (fun _ => (1 : ℝ)) y)
      (𝓝 (h₀, t₀))
      (𝓝 ((sliceSet u hu h₀ i t₀).indicator (fun _ => (1 : ℝ)) y)) := by
  have hbad_null : volume (⋃ j : Fin k, ⋃ (_ : j ≠ i), ⋃ (_ : u j ≠ -u i),
      {y : Plane | inner ℝ (u j) (frameMap (u i) (hu i) (t₀, y)) = h₀ j}) = 0 := by
    refine measure_iUnion_null fun j => measure_iUnion_null fun hji =>
      measure_iUnion_null fun hneg => ?_
    let vj : Plane := WithLp.toLp 2 ![inner ℝ (u j) (frameV0 (u i)), inner ℝ (u j) (frameV1 (u i))]
    have hvj : vj ≠ 0 := proj_plane_ne_zero_of_ne_pm (hu i) (hu j) (fun h => hji (hinj h)) hneg
    have heq : {y : Plane | inner ℝ (u j) (frameMap (u i) (hu i) (t₀, y)) = h₀ j} =
        {y : Plane | inner ℝ vj y = h₀ j - t₀ * inner ℝ (u j) (u i)} := by
      ext y
      simp only [mem_ofPred_eq, inner_frameMap_split]
      constructor <;> intro h <;> linarith
    rw [heq]
    exact volume_hyperplane_eq_zero hvj _
  filter_upwards [compl_mem_ae_iff.mpr hbad_null] with y hy
  have hnot_eq : ∀ j : Fin k, j ≠ i → inner ℝ (u j) (frameMap (u i) (hu i) (t₀, y)) ≠ h₀ j := by
    intro j hji heq
    by_cases hneg : u j = -u i
    · rw [hneg, inner_neg_left, inner_u_frameMap] at heq
      linarith [hh₀ j, ht₀]
    · exact hy (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hji, mem_iUnion.mpr ⟨hneg, heq⟩⟩⟩)
  by_cases hmem : y ∈ sliceSet u hu h₀ i t₀
  · have hstrict : ∀ j : Fin k, j ≠ i →
        inner ℝ (u j) (frameMap (u i) (hu i) (t₀, y)) < h₀ j := fun j hji =>
      lt_of_le_of_ne (hmem j hji) (hnot_eq j hji)
    have hev : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (h₀, t₀), y ∈ sliceSet u hu p.1 i p.2 := by
      have hopen : ∀ j : Fin k,
          ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (h₀, t₀),
            j ≠ i → inner ℝ (u j) (frameMap (u i) (hu i) (p.2, y)) ≤ p.1 j := fun j => by
        by_cases hji : j = i
        · subst hji; exact Eventually.of_forall fun _ h => (h rfl).elim
        · have hc : Continuous (fun p : (Fin k → ℝ) × ℝ =>
              inner ℝ (u j) (frameMap (u i) (hu i) (p.2, y))) := by
            simp_rw [inner_frameMap_split]
            exact (continuous_snd.mul continuous_const).add continuous_const
          have ho : {p : (Fin k → ℝ) × ℝ |
              inner ℝ (u j) (frameMap (u i) (hu i) (p.2, y)) < p.1 j} ∈ 𝓝 (h₀, t₀) :=
            (isOpen_lt hc ((continuous_apply j).comp continuous_fst)).mem_nhds (hstrict j hji)
          filter_upwards [ho] with p hp _
          exact hp.le
      filter_upwards [Filter.eventually_all.mpr hopen] with p hp j hji
      exact hp j hji
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with p hp
    simp only [indicator_of_mem hp, indicator_of_mem hmem]
  · simp only [sliceSet, mem_ofPred_eq, not_forall, not_le] at hmem
    obtain ⟨j, hji, hj⟩ := hmem
    have hc : Continuous (fun p : (Fin k → ℝ) × ℝ =>
        inner ℝ (u j) (frameMap (u i) (hu i) (p.2, y))) := by
      simp_rw [inner_frameMap_split]
      exact (continuous_snd.mul continuous_const).add continuous_const
    have hev : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (h₀, t₀), y ∉ sliceSet u hu p.1 i p.2 := by
      have ho : {p : (Fin k → ℝ) × ℝ |
          p.1 j < inner ℝ (u j) (frameMap (u i) (hu i) (p.2, y))} ∈ 𝓝 (h₀, t₀) :=
        (isOpen_lt ((continuous_apply j).comp continuous_fst) hc).mem_nhds hj
      filter_upwards [ho] with p hp hy'
      exact not_le_of_gt hp (hy' j hji)
    have hnot : y ∉ sliceSet u hu h₀ i t₀ := fun hy' => not_le_of_gt hj (hy' j hji)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with p hp
    simp only [indicator_of_notMem hp, indicator_of_notMem hnot]

lemma continuousAt_sliceArea2 {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x)
    (i : Fin k) {h₀ : Fin k → ℝ} (hh₀ : ∀ j, 0 < h₀ j) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun p : (Fin k → ℝ) × ℝ => sliceArea2 u hu p.1 i p.2) (h₀, t₀) := by
  obtain ⟨M, hM_eq⟩ : ∃ M : ℝ, M = (∑ j : Fin k, |h₀ j|) + |t₀| + 2 := ⟨_, rfl⟩
  obtain ⟨R, hR_eq⟩ : ∃ R : ℝ, R = max M 0 / δ := ⟨_, rfl⟩
  have hbound_int : Integrable ((Metric.closedBall (0 : Plane) R).indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      isClosed_closedBall.measurableSet
  have h_ev : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (h₀, t₀),
      (∀ j : Fin k, p.1 j ≤ M) ∧ p.2 ≤ M := by
    have h1 : ∀ j : Fin k, ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (h₀, t₀), p.1 j < M := fun j => by
      have hj : h₀ j < M := by
        have hle : h₀ j ≤ ∑ l : Fin k, |h₀ l| :=
          le_trans (le_abs_self _)
            (Finset.single_le_sum (f := fun l => |h₀ l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j))
        linarith [abs_nonneg t₀, hM_eq]
      exact (isOpen_lt ((continuous_apply j).comp continuous_fst) continuous_const).mem_nhds hj
    have h2 : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (h₀, t₀), p.2 < M := by
      have ht : t₀ < M := by
        have hsum_nn : 0 ≤ ∑ j : Fin k, |h₀ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
        linarith [le_abs_self t₀, hM_eq]
      exact (isOpen_lt continuous_snd continuous_const).mem_nhds ht
    filter_upwards [Filter.eventually_all.mpr h1, h2] with p hp1 hp2
    exact ⟨fun j => (hp1 j).le, hp2.le⟩
  have hlim := sliceSet_indicator_ae_tendsto hu hinj i hh₀ ht₀
  have hbound_ev : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (h₀, t₀),
      ∀ᵐ y ∂volume, ‖(sliceSet u hu p.1 i p.2).indicator (fun _ => (1 : ℝ)) y‖ ≤
        (Metric.closedBall (0 : Plane) R).indicator (fun _ => (1 : ℝ)) y := by
    filter_upwards [h_ev] with p hp
    refine Eventually.of_forall fun y => ?_
    have hsub := sliceSet_subset_closedBall hu hδ hb p.1 i p.2 M hp.1 hp.2
    by_cases hy : y ∈ sliceSet u hu p.1 i p.2
    · have hyb : y ∈ Metric.closedBall (0 : Plane) R := hR_eq.symm ▸ hsub hy
      simp only [indicator_of_mem hy, indicator_of_mem hyb, norm_one, le_rfl]
    · simp only [indicator_of_notMem hy, norm_zero]
      exact indicator_nonneg (fun _ _ => zero_le_one) y
  have hmeas_ev : ∀ᶠ p : (Fin k → ℝ) × ℝ in 𝓝 (h₀, t₀),
      AEStronglyMeasurable ((sliceSet u hu p.1 i p.2).indicator (fun _ => (1 : ℝ))) volume :=
    Eventually.of_forall fun p =>
      aestronglyMeasurable_const.indicator (sliceSet_measurableSet u hu p.1 i p.2)
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    ((Metric.closedBall (0 : Plane) R).indicator (fun _ => (1 : ℝ)))
    hmeas_ev hbound_ev hbound_int hlim
  have heq : (fun p : (Fin k → ℝ) × ℝ =>
      ∫ y, (sliceSet u hu p.1 i p.2).indicator (fun _ => (1 : ℝ)) y ∂volume) =
      (fun p : (Fin k → ℝ) × ℝ => sliceArea2 u hu p.1 i p.2) := by
    funext p
    exact integral_indicator_one_eq_toReal (sliceSet_measurableSet u hu p.1 i p.2)
  have heq0 : (∫ y, (sliceSet u hu h₀ i t₀).indicator (fun _ => (1 : ℝ)) y ∂volume) =
      sliceArea2 u hu h₀ i t₀ :=
    integral_indicator_one_eq_toReal (sliceSet_measurableSet u hu h₀ i t₀)
  rw [ContinuousAt, ← heq, ← heq0]
  exact htend

lemma continuousAt_facetArea2 {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x)
    (i : Fin k) {h₀ : Fin k → ℝ} (hh₀ : ∀ j, 0 < h₀ j) :
    ContinuousAt (fun h => facetArea2 u hu h i) h₀ := by
  have hc := continuousAt_sliceArea2 hu hinj hδ hb i hh₀ (hh₀ i)
  have hcomp : ContinuousAt (fun h : Fin k → ℝ => (h, h i)) h₀ :=
    continuousAt_id.prodMk (continuous_apply i).continuousAt
  have hres := hc.tendsto.comp hcomp.tendsto
  simpa only [ContinuousAt, Function.comp_def, ← facetArea2_eq_sliceArea2] using hres

lemma polyVol_update_eq_intervalIntegral {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x)
    (h : Fin k → ℝ) (i : Fin k) (T : ℝ) :
    ∃ a : ℝ, a < 0 ∧ a < T ∧
      ∀ t : ℝ, a ≤ t → t ≤ T →
        polyVol u (Function.update h i t) = ∫ s in a..t, sliceArea2 u hu h i s := by
  let M : ℝ := (∑ j : Fin k, |h j|) + |T| + 1
  let R : ℝ := max M 0 / δ
  let a : ℝ := -(R + 1 + |T|)
  have hR_nn : 0 ≤ R := div_nonneg (le_max_right M 0) hδ.le
  have ha_neg : a < 0 := by linarith [abs_nonneg T]
  have ha_lt : a < T := by linarith [neg_abs_le T]
  refine ⟨a, ha_neg, ha_lt, fun t hat htT => ?_⟩
  have hupd_le : ∀ j : Fin k, Function.update h i t j ≤ M := fun j => by
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have hsn : 0 ≤ ∑ l : Fin k, |h l| := Finset.sum_nonneg fun l _ => abs_nonneg _
      linarith [le_abs_self T]
    · rw [Function.update_of_ne hji]
      have hle : h j ≤ ∑ l : Fin k, |h l| :=
        le_trans (le_abs_self _)
          (Finset.single_le_sum (f := fun l => |h l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j))
      linarith [abs_nonneg T]
  let S : Set (ℝ × Plane) := (frameMap (u i) (hu i)) ⁻¹' poly u (Function.update h i t)
  have hS_meas : MeasurableSet S :=
    (frameMap (u i) (hu i)).measurable (poly_measurableSet u _)
  have hS_fin : (volume.prod volume) S ≠ ⊤ := by
    have hmp := (frameMap_measurePreserving (u i) (hu i)).measure_preimage_equiv
      (poly u (Function.update h i t))
    change (volume.prod volume) S = volume (poly u (Function.update h i t)) at hmp
    rw [hmp]
    exact (poly_isCompact hδ hb _).measure_lt_top.ne
  have hS_eq : ∀ s : ℝ, {y : Plane | (s, y) ∈ S} =
      if s ≤ t then sliceSet u hu h i s else ∅ := fun s => by
    ext y
    simp only [S, poly, mem_preimage, mem_iInter, mem_ofPred_eq]
    by_cases hst : s ≤ t
    · rw [if_pos hst]
      simp only [sliceSet, mem_ofPred_eq]
      constructor
      · intro hy j hji
        simpa [Function.update_of_ne hji] using hy j
      · intro hy j
        by_cases hji : j = i
        · subst hji; rw [Function.update_self, inner_u_frameMap]; exact hst
        · rw [Function.update_of_ne hji]; exact hy j hji
    · rw [if_neg hst]
      simp only [mem_empty_iff_false, iff_false]
      intro hy
      have hi := hy i
      rw [Function.update_self, inner_u_frameMap] at hi
      exact hst hi
  have hvol_S : polyVol u (Function.update h i t) = ((volume.prod volume) S).toReal := by
    have hmp := (frameMap_measurePreserving (u i) (hu i)).measure_preimage_equiv
      (poly u (Function.update h i t))
    change (volume.prod volume) S = volume (poly u (Function.update h i t)) at hmp
    rw [polyVol, hmp]
  have hf_int : Integrable (S.indicator (fun _ => (1 : ℝ))) (volume.prod volume) :=
    (integrableOn_const (hs := hS_fin)).integrable_indicator hS_meas
  have hfub : ((volume.prod volume) S).toReal =
      ∫ s : ℝ, (if s ≤ t then sliceArea2 u hu h i s else 0) ∂volume := by
    rw [← integral_indicator_one_eq_toReal hS_meas, integral_prod _ hf_int]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    have hslice_eq : (fun y : Plane => S.indicator (fun _ => (1 : ℝ)) (s, y)) =
        ({y : Plane | (s, y) ∈ S}).indicator (fun _ => (1 : ℝ)) := by
      ext y; by_cases hy : (s, y) ∈ S <;> simp [hy]
    rw [hslice_eq, hS_eq s]
    by_cases hst : s ≤ t
    · rw [if_pos hst, if_pos hst, integral_indicator_one_eq_toReal (sliceSet_measurableSet u hu h i s)]
      rfl
    · rw [if_neg hst, if_neg hst, indicator_empty, integral_zero]
  have hzero_left : ∀ s : ℝ, s ≤ a → sliceArea2 u hu h i s = 0 := fun s hsa => by
    have hempty : sliceSet u hu h i s = ∅ := by
      ext y
      simp only [mem_empty_iff_false, iff_false]
      intro hy
      let x := frameMap (u i) (hu i) (s, y)
      have hx : x ∈ poly u (Function.update h i t) := by
        simp only [poly, mem_iInter, mem_ofPred_eq]
        intro j
        by_cases hji : j = i
        · subst hji; rw [Function.update_self, inner_u_frameMap]; linarith
        · rw [Function.update_of_ne hji]; exact hy j hji
      have hxb := poly_subset_closedBall hδ hb _ M hupd_le hx
      rw [mem_closedBall_zero_iff] at hxb
      have hsx : |s| ≤ ‖x‖ := by
        have h1 : inner ℝ (u i) x = s := inner_u_frameMap (u i) (hu i) (s, y)
        have h2 := abs_real_inner_le_norm (u i) x
        rw [hu i, one_mul, h1] at h2
        exact h2
      have habs_s : -s ≤ R := le_trans (neg_le_abs s) (le_trans hsx hxb)
      linarith [abs_nonneg T]
    rw [sliceArea2, hempty, measure_empty, ENNReal.toReal_zero]
  rw [hvol_S, hfub, intervalIntegral.integral_of_le hat]
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hst : s ≤ t
  · by_cases hsa : a < s
    · simp [hst, hsa, mem_Ioc]
    · push Not at hsa
      simp [hst, hsa, mem_Ioc, hzero_left s hsa]
  · have hnot : s ∉ Ioc a t := fun hm => hst hm.2
    simp [hst, hnot]

lemma hasDerivAt_polyVol_update {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x)
    {h : Fin k → ℝ} (hh : ∀ j, 0 < h j) (i : Fin k) :
    HasDerivAt (fun t => polyVol u (Function.update h i t)) (facetArea2 u hu h i) (h i) := by
  let T : ℝ := h i + 1
  obtain ⟨a, ha_neg, _, heq⟩ := polyVol_update_eq_intervalIntegral hu hδ hb h i T
  have hat : a < h i := lt_trans ha_neg (hh i)
  have hcont_on : ContinuousOn (fun s => sliceArea2 u hu h i s) (Ioi 0) := fun s hs =>
    ((continuousAt_sliceArea2 hu hinj hδ hb i hh hs).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hcont_at : ContinuousAt (fun s => sliceArea2 u hu h i s) (h i) :=
    hcont_on.continuousAt (isOpen_Ioi.mem_nhds (hh i))
  have hint : IntervalIntegrable (fun s => sliceArea2 u hu h i s) volume a (h i) := by
    have hM_exists : ∃ C : ℝ, ∀ s ∈ uIoc a (h i), ‖sliceArea2 u hu h i s‖ ≤ C := by
      let M : ℝ := (∑ j : Fin k, |h j|) + |T| + 1
      let R : ℝ := max M 0 / δ
      refine ⟨(volume (Metric.closedBall (0 : Plane) R)).toReal, fun s hs => ?_⟩
      rw [uIoc_of_le hat.le] at hs
      have hMj : ∀ j : Fin k, h j ≤ M := fun j => by
        have hle : h j ≤ ∑ l : Fin k, |h l| :=
          le_trans (le_abs_self _)
            (Finset.single_le_sum (f := fun l => |h l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j))
        linarith [abs_nonneg T]
      have hsM : s ≤ M := by
        have hsn : 0 ≤ ∑ l : Fin k, |h l| := Finset.sum_nonneg fun l _ => abs_nonneg _
        linarith [hs.2, le_abs_self T]
      have hsub := sliceSet_subset_closedBall hu hδ hb h i s M hMj hsM
      have hnn : 0 ≤ sliceArea2 u hu h i s := ENNReal.toReal_nonneg
      rw [Real.norm_of_nonneg hnn]
      exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono hsub)
    obtain ⟨C, hC⟩ := hM_exists
    have hmeas : AEStronglyMeasurable (fun s => sliceArea2 u hu h i s)
        (volume.restrict (uIoc a (h i))) := by
      let S : Set (ℝ × Plane) := (frameMap (u i) (hu i)) ⁻¹' poly u (Function.update h i (h i))
      have hS_meas : MeasurableSet S :=
        (frameMap (u i) (hu i)).measurable (poly_measurableSet u _)
      have hS_fin : (volume.prod volume) S ≠ ⊤ := by
        have hmp := (frameMap_measurePreserving (u i) (hu i)).measure_preimage_equiv
          (poly u (Function.update h i (h i)))
        change (volume.prod volume) S = volume (poly u (Function.update h i (h i))) at hmp
        rw [hmp]
        exact (poly_isCompact hδ hb _).measure_lt_top.ne
      have hint_prod : Integrable (S.indicator (fun _ => (1 : ℝ))) (volume.prod volume) :=
        (integrableOn_const (hs := hS_fin)).integrable_indicator hS_meas
      have hm_all := hint_prod.integral_prod_left.aestronglyMeasurable
      have hcongr : ∀ s ∈ uIoc a (h i),
          (∫ y : Plane, S.indicator (fun _ => (1 : ℝ)) (s, y) ∂volume) =
            sliceArea2 u hu h i s := fun s hs => by
        rw [uIoc_of_le hat.le] at hs
        have hst : s ≤ h i := hs.2
        have hslice_eq : (fun y : Plane => S.indicator (fun _ => (1 : ℝ)) (s, y)) =
            (sliceSet u hu h i s).indicator (fun _ => (1 : ℝ)) := by
          ext y
          have hmem : (s, y) ∈ S ↔ y ∈ sliceSet u hu h i s := by
            simp only [S, poly, sliceSet, mem_preimage, mem_iInter, mem_ofPred_eq]
            constructor
            · intro hy j hji; simpa [Function.update_of_ne hji] using hy j
            · intro hy j
              by_cases hji : j = i
              · subst hji; rw [Function.update_self, inner_u_frameMap]; exact hst
              · rw [Function.update_of_ne hji]; exact hy j hji
          by_cases hy : y ∈ sliceSet u hu h i s <;> simp [hmem, hy]
        rw [hslice_eq, integral_indicator_one_eq_toReal (sliceSet_measurableSet u hu h i s)]
        rfl
      refine (hm_all.mono_measure Measure.restrict_le_self).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      exact hcongr s hs
    rw [intervalIntegrable_iff]
    exact Integrable.mono' (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)) hmeas
      (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs; exact hC s hs)
  have hsm : StronglyMeasurableAtFilter (fun s => sliceArea2 u hu h i s) (𝓝 (h i)) volume :=
    hcont_on.stronglyMeasurableAtFilter isOpen_Ioi (h i) (hh i)
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at
  rw [← facetArea2_eq_sliceArea2] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  have hmem : Ioo a T ∈ 𝓝 (h i) := Ioo_mem_nhds hat (by linarith)
  filter_upwards [hmem] with t ht
  exact heq t ht.1.le ht.2.le

lemma hasDerivAt_polyVol_dir {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x)
    {h₀ : Fin k → ℝ} (hh₀ : ∀ j, 0 < h₀ j) (v : Fin k → ℝ) :
    HasDerivAt (fun s => polyVol u (fun j => h₀ j + s * v j))
      (∑ i : Fin k, v i * facetArea2 u hu h₀ i) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, smul_eq_mul]
  let w : ℝ → ℕ → (Fin k → ℝ) := fun s m j => if j.val < m then h₀ j + s * v j else h₀ j
  have hw0 : ∀ s, w s 0 = h₀ := fun s => by ext j; simp [w]
  have hwk : ∀ s, w s k = fun j => h₀ j + s * v j := fun s => by ext j; simp [w, j.isLt]
  have hstep : ∀ s (m : ℕ) (hm : m < k),
      w s (m + 1) = Function.update (w s m) ⟨m, hm⟩ (h₀ ⟨m, hm⟩ + s * v ⟨m, hm⟩) := by
    intro s m hm
    ext j
    by_cases hjm : j = ⟨m, hm⟩
    · subst hjm; simp [w]
    · rw [Function.update_of_ne hjm]
      have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
      have hiff : j.val < m + 1 ↔ j.val < m := by omega
      simp [w, hiff]
  have hw_pos_nhds : ∃ r > 0, ∀ s : ℝ, |s| < r → ∀ m : ℕ, ∀ j : Fin k, 0 < w s m j := by
    by_cases hk : (Finset.univ : Finset (Fin k)).Nonempty
    · let eps : ℝ := Finset.univ.inf' hk h₀
      have heps : 0 < eps := (Finset.lt_inf'_iff hk).mpr fun j _ => hh₀ j
      let vmax : ℝ := (∑ j : Fin k, |v j|) + 1
      have hvmax : 0 < vmax := by
        have : 0 ≤ ∑ j : Fin k, |v j| := Finset.sum_nonneg fun j _ => abs_nonneg _
        linarith
      refine ⟨eps / vmax, div_pos heps hvmax, fun s hs m j => ?_⟩
      dsimp [w]
      split_ifs
      · have hle : eps ≤ h₀ j := Finset.inf'_le h₀ (Finset.mem_univ j)
        have hvj : |v j| < vmax := by
          have := Finset.single_le_sum (fun l _ => abs_nonneg (v l)) (Finset.mem_univ j)
          linarith
        have hprod : |s * v j| < eps := by
          rw [abs_mul]
          calc |s| * |v j| ≤ |s| * vmax := mul_le_mul_of_nonneg_left hvj.le (abs_nonneg s)
            _ < (eps / vmax) * vmax := mul_lt_mul_of_pos_right hs hvmax
            _ = eps := div_mul_cancel₀ eps hvmax.ne'
        linarith [(abs_lt.mp hprod).1]
      · exact hh₀ j
    · rw [Finset.not_nonempty_iff_eq_empty] at hk
      refine ⟨1, zero_lt_one, fun s _ m j => ?_⟩
      have : j ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ j
      rw [hk] at this
      exact (Finset.notMem_empty j this).elim
  obtain ⟨r, hr, hpos_w⟩ := hw_pos_nhds
  let term : Fin k → ℝ → ℝ := fun i s =>
    s⁻¹ * (polyVol u (w s (i.val + 1)) - polyVol u (w s i.val))
  have hsum_eq : ∀ s : ℝ,
      s⁻¹ * (polyVol u (fun j => h₀ j + s * v j) - polyVol u h₀) =
        ∑ i : Fin k, term i s := fun s => by
    have htelesc : polyVol u (w s k) - polyVol u (w s 0) =
        ∑ m ∈ Finset.range k, (polyVol u (w s (m + 1)) - polyVol u (w s m)) :=
      (Finset.sum_range_sub (fun m => polyVol u (w s m)) k).symm
    rw [← hwk s, ← hw0 s, htelesc, Finset.mul_sum]
    symm
    rw [Fin.sum_univ_eq_sum_range (fun m => s⁻¹ * (polyVol u (w s (m + 1)) - polyVol u (w s m))) k]
  simp only [zero_mul, add_zero]
  simp_rw [hsum_eq]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hcont_i := continuousAt_facetArea2 hu hinj hδ hb i hh₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hη_close⟩ := Metric.continuousAt_iff.mp hcont_i
    (ε / (|v i| + 1)) (div_pos hε (by linarith [abs_nonneg (v i)]))
  let vmax : ℝ := (∑ j : Fin k, |v j|) + 1
  have hvmax : 0 < vmax := by
    have : 0 ≤ ∑ j : Fin k, |v j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  let r' : ℝ := min r (η / vmax)
  have hr' : 0 < r' := lt_min hr (div_pos hη hvmax)
  have hmem : {s : ℝ | s ≠ 0 ∧ |s| < r'} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    refine ⟨Metric.ball 0 r', isOpen_ball, mem_ball_self hr', fun s hs => ?_⟩
    exact ⟨hs.2, by simpa [Real.dist_eq] using hs.1⟩
  filter_upwards [hmem] with s hs
  have hs_ne : s ≠ 0 := hs.1
  have hs_r : |s| < r := lt_of_lt_of_le hs.2 (min_le_left _ _)
  have hs_eta : |s| < η / vmax := lt_of_lt_of_le hs.2 (min_le_right _ _)
  let g : ℝ → ℝ := fun τ => polyVol u (Function.update (w s i.val) i (h₀ i + τ * v i))
  have hg0 : g 0 = polyVol u (w s i.val) := by
    dsimp [g]
    have hwi : w s i.val i = h₀ i := by simp [w]
    rw [zero_mul, add_zero, ← hwi, Function.update_eq_self]
  have hgs : g s = polyVol u (w s (i.val + 1)) := by
    dsimp [g]
    rw [hstep s i.val i.isLt]
  have hg_pos : ∀ τ : ℝ, |τ| ≤ |s| → ∀ j : Fin k,
      0 < Function.update (w s i.val) i (h₀ i + τ * v i) j := fun τ hτ j => by
    by_cases hji : j = i
    · rw [hji, Function.update_self]
      have hτr : |τ| < r := lt_of_le_of_lt hτ hs_r
      have := hpos_w τ hτr (i.val + 1) i
      simpa [w] using this
    · rw [Function.update_of_ne hji]
      exact hpos_w s hs_r i.val j
  have hg_deriv : ∀ τ : ℝ, |τ| ≤ |s| →
      HasDerivAt g (v i * facetArea2 u hu (Function.update (w s i.val) i (h₀ i + τ * v i)) i) τ := by
    intro τ hτ
    have hupd := hasDerivAt_polyVol_update hu hinj hδ hb (hg_pos τ hτ) i
    have hupd' : HasDerivAt (fun t => polyVol u (Function.update (w s i.val) i t))
        (facetArea2 u hu (Function.update (w s i.val) i (h₀ i + τ * v i)) i) (h₀ i + τ * v i) := by
      simpa [Function.update_idem] using hupd
    have hlin : HasDerivAt (fun t => h₀ i + t * v i) (v i) τ := by
      simpa using (hasDerivAt_id τ).mul_const (v i) |>.const_add (h₀ i)
    have hcomp := hupd'.comp τ hlin
    simpa [g, Function.comp_def, mul_comm] using hcomp
  have hmvt : ∃ ξ : ℝ, |ξ| ≤ |s| ∧
      term i s = v i * facetArea2 u hu (Function.update (w s i.val) i (h₀ i + ξ * v i)) i := by
    rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
    · have hcont : ContinuousOn g (Icc s 0) := fun τ hτ =>
        (hg_deriv τ (by rw [abs_of_neg hs_neg]; rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2])).continuousAt.continuousWithinAt
      have hdiff : ∀ τ ∈ Ioo s 0, HasDerivAt g
          (v i * facetArea2 u hu (Function.update (w s i.val) i (h₀ i + τ * v i)) i) τ := fun τ hτ =>
        hg_deriv τ (by rw [abs_of_neg hs_neg]; rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2])
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g _ hs_neg hcont hdiff
      refine ⟨ξ, by rw [abs_of_neg hs_neg]; rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2], ?_⟩
      dsimp [term]
      rw [← hg0, ← hgs]
      rw [hslope]
      field_simp [hs_ne]
      ring
    · have hcont : ContinuousOn g (Icc 0 s) := fun τ hτ =>
        (hg_deriv τ (by rw [abs_of_pos hs_pos]; rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2])).continuousAt.continuousWithinAt
      have hdiff : ∀ τ ∈ Ioo 0 s, HasDerivAt g
          (v i * facetArea2 u hu (Function.update (w s i.val) i (h₀ i + τ * v i)) i) τ := fun τ hτ =>
        hg_deriv τ (by rw [abs_of_pos hs_pos]; rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2])
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g _ hs_pos hcont hdiff
      refine ⟨ξ, by rw [abs_of_pos hs_pos]; rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2], ?_⟩
      dsimp [term]
      rw [← hg0, ← hgs]
      rw [hslope]
      field_simp [hs_ne]
      ring
  obtain ⟨ξ, hξ_le, hterm_eq⟩ := hmvt
  rw [hterm_eq, Real.dist_eq, ← mul_sub, abs_mul]
  let hξ : Fin k → ℝ := Function.update (w s i.val) i (h₀ i + ξ * v i)
  have hdist : dist hξ h₀ < η := by
    rw [dist_pi_lt_iff hη]
    intro j
    rw [Real.dist_eq]
    have hvj : |v j| < vmax := by
      have := Finset.single_le_sum (fun l _ => abs_nonneg (v l)) (Finset.mem_univ j)
      linarith
    by_cases hji : j = i
    · subst hji
      simp only [hξ, Function.update_self, add_sub_cancel_left, abs_mul]
      calc |ξ| * |v j| ≤ |s| * vmax :=
            mul_le_mul hξ_le hvj.le (abs_nonneg _) (abs_nonneg _)
        _ < (η / vmax) * vmax := mul_lt_mul_of_pos_right hs_eta hvmax
        _ = η := div_mul_cancel₀ η hvmax.ne'
    · simp only [hξ, Function.update_of_ne hji, w]
      split_ifs
      · rw [add_sub_cancel_left, abs_mul]
        calc |s| * |v j| ≤ |s| * vmax := mul_le_mul_of_nonneg_left hvj.le (abs_nonneg _)
          _ < (η / vmax) * vmax := mul_lt_mul_of_pos_right hs_eta hvmax
          _ = η := div_mul_cancel₀ η hvmax.ne'
      · simpa using hη
  have hfa_close : |facetArea2 u hu hξ i - facetArea2 u hu h₀ i| < ε / (|v i| + 1) := by
    simpa [Real.dist_eq] using hη_close hdist
  calc |v i| * |facetArea2 u hu hξ i - facetArea2 u hu h₀ i|
      ≤ |v i| * (ε / (|v i| + 1)) := mul_le_mul_of_nonneg_left hfa_close.le (abs_nonneg _)
    _ < (|v i| + 1) * (ε / (|v i| + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith [abs_nonneg (v i)]))
    _ = ε := mul_div_cancel₀ ε (by linarith [abs_nonneg (v i)])

lemma three_mul_polyVol_eq_sum_facetArea2 {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x)
    {h : Fin k → ℝ} (hh : ∀ j, 0 < h j) :
    3 * polyVol u h = ∑ i : Fin k, h i * facetArea2 u hu h i := by
  have hd1 := hasDerivAt_polyVol_dir hu hinj hδ hb hh h
  have hd2 : HasDerivAt (fun s => (1 + s) ^ 3 * polyVol u h) (3 * polyVol u h) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => (1 + s) ^ 3) (3 * (1 + 0) ^ 2 * 1) 0 := h1.pow 3
    simpa using h2.mul_const (polyVol u h)
  have hd2' : HasDerivAt (fun s => polyVol u (fun j => h j + s * h j)) (3 * polyVol u h) 0 := by
    refine hd2.congr_of_eventuallyEq ?_
    have hmem : Ioi (-1 : ℝ) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    have hs1 : 0 < 1 + s := by linarith [mem_Ioi.mp hs]
    have hfun : (fun j => h j + s * h j) = (fun j => (1 + s) * h j) := by ext j; ring
    rw [hfun, polyVol_smul_pos u h hs1]
  exact hd2'.unique hd1

theorem euc_minkowski_existence {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u) (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    (A : Fin k → ℝ) (hA : ∀ i, 0 < A i) (hAsum : (∑ i, A i • u i) = 0) :
    ∃ P : Set Space, EucRealizes u hu A P := by
  obtain ⟨δ, hδ, hb⟩ := exists_pos_inner_bound u hspan A hA hAsum
  have hk : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : IsEmpty (Fin k) := ⟨fun i => by
      have : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
      rw [hempty] at this
      exact Finset.notMem_empty i this⟩
    have h1 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∈ Submodule.span ℝ (Set.range u) := by
      rw [hspan]; trivial
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
    have h2 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = (0 : Space) 0 := congrArg (· 0) h1
    simp at h2
  have ⟨i₀, _⟩ := hk
  have hAtot_pos : 0 < ∑ i : Fin k, A i :=
    Finset.sum_pos (fun i _ => hA i) hk
  let S : Set (Fin k → ℝ) := {h | (∀ i, 0 ≤ h i) ∧ (∑ i : Fin k, A i * h i) = 1}
  let h0 : Fin k → ℝ := fun _ => (∑ j : Fin k, A j)⁻¹
  have hh0_pos : ∀ i : Fin k, 0 < h0 i := fun _ => inv_pos.mpr hAtot_pos
  have hh0_mem : h0 ∈ S := by
    refine ⟨fun i => (hh0_pos i).le, ?_⟩
    dsimp [h0]
    rw [← Finset.sum_mul, mul_inv_cancel₀ hAtot_pos.ne']
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {h : Fin k → ℝ | ∀ i : Fin k, 0 ≤ h i} := by
      have heq : {h : Fin k → ℝ | ∀ i : Fin k, 0 ≤ h i} =
          ⋂ i : Fin k, {h : Fin k → ℝ | 0 ≤ h i} := by ext h; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {h : Fin k → ℝ | (∑ i : Fin k, A i * h i) = 1} := by
      refine isClosed_eq ?_ continuous_const
      exact continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)
    exact h1.inter h2
  have hS_sub : S ⊆ Set.univ.pi (fun i : Fin k => Icc (0 : ℝ) (1 / A i)) := by
    intro h hh i _
    refine ⟨hh.1 i, ?_⟩
    rw [le_div_iff₀' (hA i)]
    have hle : A i * h i ≤ ∑ j : Fin k, A j * h j :=
      Finset.single_le_sum (f := fun j => A j * h j)
        (fun j _ => mul_nonneg (hA j).le (hh.1 j)) (Finset.mem_univ i)
    linarith [hh.2]
  have hS_comp : IsCompact S :=
    (isCompact_univ_pi fun i => isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  obtain ⟨hstar, hstar_mem, hmax⟩ :=
    hS_comp.exists_isMaxOn ⟨h0, hh0_mem⟩ (continuous_polyVol hu hδ hb).continuousOn
  have hvol_hstar_pos : 0 < polyVol u hstar :=
    lt_of_lt_of_le (polyVol_pos_of_pos hu hδ hb hh0_pos) (hmax hh0_mem)
  obtain ⟨x₀, hx₀⟩ := exists_strict_interior_of_polyVol_pos hu hvol_hstar_pos
  let h₁ : Fin k → ℝ := fun i => hstar i - inner ℝ (u i) x₀
  have hh₁_pos : ∀ i : Fin k, 0 < h₁ i := fun i => sub_pos.mpr (hx₀ i)
  have hh₁_sum : (∑ i : Fin k, A i * h₁ i) = 1 := by
    have hdot : (∑ i : Fin k, A i * inner ℝ (u i) x₀) = 0 := by
      have h1 : inner ℝ (∑ i : Fin k, A i • u i) x₀ = 0 := by rw [hAsum, inner_zero_left]
      rw [sum_inner] at h1
      simpa only [inner_smul_left, conj_trivial] using h1
    have hexp : (∑ i : Fin k, A i * h₁ i) =
        (∑ i : Fin k, A i * hstar i) - (∑ i : Fin k, A i * inner ℝ (u i) x₀) := by
      simp_rw [h₁, mul_sub, Finset.sum_sub_distrib]
    rw [hexp, hstar_mem.2, hdot, sub_zero]
  have hh₁_vol : polyVol u h₁ = polyVol u hstar := polyVol_translate u hstar x₀
  have hvol_h₁_pos : 0 < polyVol u h₁ := hh₁_vol ▸ hvol_hstar_pos
  have hdir_zero : ∀ v : Fin k → ℝ, (∑ i : Fin k, A i * v i) = 0 →
      (∑ i : Fin k, v i * facetArea2 u hu h₁ i) = 0 := by
    intro v hv
    let eps : ℝ := Finset.univ.inf' hk h₁
    have heps : 0 < eps := (Finset.lt_inf'_iff hk).mpr fun i _ => hh₁_pos i
    let vmax : ℝ := (∑ i : Fin k, |v i|) + 1
    have hvmax : 0 < vmax := by
      have : 0 ≤ ∑ i : Fin k, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    have hloc : IsLocalMax (fun s : ℝ => polyVol u (fun j => h₁ j + s * v j)) 0 := by
      rw [IsLocalMax, IsMaxFilter]
      have hball : Metric.ball (0 : ℝ) (eps / vmax) ∈ 𝓝 (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (div_pos heps hvmax)
      filter_upwards [hball] with s hs
      simp only [zero_mul, add_zero]
      have hs_abs : |s| < eps / vmax := by simpa [Real.dist_eq] using hs
      have hmem : (fun j => h₁ j + s * v j) ∈ S := by
        refine ⟨fun j => ?_, ?_⟩
        · have hle : eps ≤ h₁ j := Finset.inf'_le h₁ (Finset.mem_univ j)
          have hvj : |v j| < vmax := by
            have := Finset.single_le_sum (f := fun l => |v l|)
              (fun l _ => abs_nonneg _) (Finset.mem_univ j)
            linarith
          have hprod : |s * v j| < eps := by
            rw [abs_mul]
            calc |s| * |v j| ≤ |s| * vmax := mul_le_mul_of_nonneg_left hvj.le (abs_nonneg s)
              _ < (eps / vmax) * vmax := mul_lt_mul_of_pos_right hs_abs hvmax
              _ = eps := div_mul_cancel₀ eps hvmax.ne'
          linarith [(abs_lt.mp hprod).1]
        · calc ∑ j : Fin k, A j * (h₁ j + s * v j)
              = (∑ j : Fin k, A j * h₁ j) + s * (∑ j : Fin k, A j * v j) := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
            _ = 1 + s * 0 := by rw [hh₁_sum, hv]
            _ = 1 := by ring
      rw [hh₁_vol]
      exact hmax hmem
    exact hloc.hasDerivAt_eq_zero (hasDerivAt_polyVol_dir hu hinj hδ hb hh₁_pos v)
  let lam : ℝ := facetArea2 u hu h₁ i₀ / A i₀
  have hprop : ∀ i : Fin k, facetArea2 u hu h₁ i = lam * A i := fun i => by
    let v : Fin k → ℝ := fun j => (if j = i then A i₀ else 0) - (if j = i₀ then A i else 0)
    have hv : (∑ j : Fin k, A j * v j) = 0 := by
      simp [v, mul_sub, Finset.sum_sub_distrib, mul_ite, Finset.sum_ite_eq']
      ring
    have hz := hdir_zero v hv
    simp [v, sub_mul, Finset.sum_sub_distrib, ite_mul, Finset.sum_ite_eq'] at hz
    dsimp [lam]
    field_simp [(hA i₀).ne']
    linarith
  have hlam_eq : lam = 3 * polyVol u h₁ := by
    have heuler := three_mul_polyVol_eq_sum_facetArea2 hu hinj hδ hb hh₁_pos
    simp_rw [hprop] at heuler
    have hsum_eq : (∑ i : Fin k, h₁ i * (lam * A i)) = lam * (∑ i : Fin k, A i * h₁ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum_eq, hh₁_sum, mul_one] at heuler
    exact heuler.symm
  have hlam_pos : 0 < lam := by linarith
  let c : ℝ := (Real.sqrt lam)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hlam_pos)
  let hf : Fin k → ℝ := fun i => c * h₁ i
  have hhf_pos : ∀ i : Fin k, 0 < hf i := fun i => mul_pos hc_pos (hh₁_pos i)
  refine ⟨poly u hf, poly_isCompact hδ hb hf,
    ⟨0, zero_mem_interior_poly_of_pos hu hhf_pos⟩, hf, rfl, fun i => ?_⟩
  change facetArea2 u hu hf i = A i
  rw [facetArea2_smul_pos u hu h₁ hc_pos i, hprop i]
  dsimp [c]
  rw [inv_pow, Real.sq_sqrt hlam_pos.le, ← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul]

lemma convex_interior_nonempty_of_vol_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {S : Set E} (hconv : Convex ℝ S) (hvol : 0 < (volume S).toReal) :
    (interior S).Nonempty := by
  have hne0 : volume S ≠ 0 := fun h0 => by rw [h0, ENNReal.toReal_zero] at hvol; exact lt_irrefl 0 hvol
  have hspan : affineSpan ℝ S = ⊤ := by
    by_contra hne
    exact hne0 (measure_mono_null (subset_affineSpan ℝ S) (Measure.addHaar_affineSubspace volume _ hne))
  exact (hconv.interior_nonempty_iff_affineSpan_eq_top).mpr hspan

lemma isCompact_convex_proj_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    {K : Set (ℝ × F)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_vol : 0 < (volume K).toReal) :
    let a := sInf (Prod.fst '' K)
    let b := sSup (Prod.fst '' K)
    a < b ∧ Prod.fst '' K = Icc a b := by
  intro a b
  have hne0 : volume K ≠ 0 := fun h0 => by rw [h0, ENNReal.toReal_zero] at hK_vol; exact lt_irrefl 0 hK_vol
  have hne : K.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; rw [h, measure_empty] at hne0; exact hne0 rfl
  have hI_comp : IsCompact (Prod.fst '' K) := hK_comp.image continuous_fst
  have hI_ne : (Prod.fst '' K).Nonempty := hne.image Prod.fst
  have hI_conv : Convex ℝ (Prod.fst '' K) := hK_conv.linear_image (LinearMap.fst ℝ ℝ F)
  have ha_mem : a ∈ Prod.fst '' K := hI_comp.sInf_mem hI_ne
  have hb_mem : b ∈ Prod.fst '' K := hI_comp.sSup_mem hI_ne
  have hI_eq : Prod.fst '' K = Icc a b := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨csInf_le hI_comp.bddBelow hx, le_csSup hI_comp.bddAbove hx⟩
    · exact hI_conv.ordConnected.out ha_mem hb_mem
  have hab_le : a ≤ b := csInf_le hI_comp.bddBelow hb_mem
  have hab : a < b := by
    refine lt_of_le_of_ne hab_le fun heq => ?_
    have hsub : K ⊆ ({a} : Set ℝ) ×ˢ (Set.univ : Set F) := by
      intro z hz
      have h1 : z.1 ∈ Icc a b := hI_eq ▸ ⟨z, hz, rfl⟩
      exact ⟨by simp [le_antisymm (heq ▸ h1.2) h1.1], trivial⟩
    have hnull : volume (({a} : Set ℝ) ×ˢ (Set.univ : Set F)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    exact hne0 (measure_mono_null hsub hnull)
  exact ⟨hab, hI_eq⟩

def xSlice {F : Type*} (K : Set (ℝ × F)) (x : ℝ) : Set F :=
  {y : F | (x, y) ∈ K}

noncomputable def sliceVol {F : Type*} [MeasureSpace F]
    (K : Set (ℝ × F)) (x : ℝ) : ℝ :=
  (volume (xSlice K x)).toReal

lemma xSlice_convex {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {K : Set (ℝ × F)} (hK : Convex ℝ K) (x : ℝ) : Convex ℝ (xSlice K x) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have h := hK hy₁ hy₂ ha hb hab
  have hx : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
  simpa [xSlice, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hx] using h

lemma xSlice_isClosed {F : Type*} [TopologicalSpace F]
    {K : Set (ℝ × F)} (hK : IsClosed K) (x : ℝ) : IsClosed (xSlice K x) :=
  hK.preimage (continuous_const.prodMk continuous_id)

lemma xSlice_isCompact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (ℝ × F)} (hK : IsCompact K) (x : ℝ) : IsCompact (xSlice K x) := by
  refine (hK.image continuous_snd).of_isClosed_subset (xSlice_isClosed hK.isClosed x) ?_
  intro y hy
  exact ⟨(x, y), hy, rfl⟩

lemma xSlice_interior_nonempty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    {K : Set (ℝ × F)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_vol : 0 < (volume K).toReal)
    {x : ℝ} (hx : x ∈ Ioo (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K))) :
    (interior (xSlice K x)).Nonempty := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × F)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := convex_interior_nonempty_of_vol_pos hK_conv hK_vol
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (x₀, y₀) hxy₀
  have hprod_sub : Metric.ball x₀ r ×ˢ Metric.ball y₀ r ⊆ K := by
    intro p hp
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2)
  have hI := isCompact_convex_proj_fst hK_comp hK_conv hK_vol
  set a0 := sInf (Prod.fst '' K)
  set b0 := sSup (Prod.fst '' K)
  have ha_mem : a0 ∈ Prod.fst '' K := by rw [hI.2]; exact ⟨le_rfl, hI.1.le⟩
  have hb_mem : b0 ∈ Prod.fst '' K := by rw [hI.2]; exact ⟨hI.1.le, le_rfl⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · rcases ha_mem with ⟨⟨a, ya⟩, haK, ha_eq⟩
    dsimp only at ha_eq
    have hxa : 0 < x - a := sub_pos.mpr (ha_eq.symm ▸ hx.1)
    have hx0a : 0 < x₀ - a := sub_pos.mpr (lt_trans (ha_eq.symm ▸ hx.1) hlt)
    let t : ℝ := (x - a) / (x₀ - a)
    have ht0 : 0 < t := div_pos hxa hx0a
    have ht1 : t < 1 := (div_lt_one hx0a).mpr (by linarith)
    let yc : F := (1 - t) • ya + t • y₀
    have hsub : Metric.ball yc (t * r) ⊆ xSlice K x := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      let z : F := y₀ + t⁻¹ • (y - yc)
      have hz : z ∈ Metric.ball y₀ r := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos ht0]
        rwa [inv_mul_lt_iff₀ ht0]
      have hzK : (x₀, z) ∈ K := hprod_sub ⟨Metric.mem_ball_self hr, hz⟩
      have hcomb := hK_conv haK hzK (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
      have hx_eq : (1 - t) * a + t * x₀ = x := by
        dsimp [t]; field_simp [hx0a.ne']; ring
      have hy_eq : (1 - t) • ya + t • z = y := by
        dsimp [z, yc]
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
        abel
      simpa [xSlice, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hx_eq, hy_eq] using hcomb
    exact ⟨yc, mem_interior.mpr ⟨Metric.ball yc (t * r), hsub, isOpen_ball,
      Metric.mem_ball_self (mul_pos ht0 hr)⟩⟩
  · have hsub : Metric.ball y₀ r ⊆ xSlice K x := fun y hy =>
      hprod_sub ⟨Metric.mem_ball_self hr, hy⟩
    exact ⟨y₀, mem_interior.mpr ⟨Metric.ball y₀ r, hsub, isOpen_ball, Metric.mem_ball_self hr⟩⟩
  · rcases hb_mem with ⟨⟨b, yb⟩, hbK, hb_eq⟩
    dsimp only at hb_eq
    have hbx : 0 < b - x := sub_pos.mpr (hb_eq.symm ▸ hx.2)
    have hbx0 : 0 < b - x₀ := sub_pos.mpr (lt_trans hgt (hb_eq.symm ▸ hx.2))
    let t : ℝ := (b - x) / (b - x₀)
    have ht0 : 0 < t := div_pos hbx hbx0
    have ht1 : t < 1 := (div_lt_one hbx0).mpr (by linarith)
    let yc : F := (1 - t) • yb + t • y₀
    have hsub : Metric.ball yc (t * r) ⊆ xSlice K x := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      let z : F := y₀ + t⁻¹ • (y - yc)
      have hz : z ∈ Metric.ball y₀ r := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos ht0]
        rwa [inv_mul_lt_iff₀ ht0]
      have hzK : (x₀, z) ∈ K := hprod_sub ⟨Metric.mem_ball_self hr, hz⟩
      have hcomb := hK_conv hbK hzK (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
      have hx_eq : (1 - t) * b + t * x₀ = x := by
        dsimp [t]; field_simp [hbx0.ne']; ring
      have hy_eq : (1 - t) • yb + t • z = y := by
        dsimp [z, yc]
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
        abel
      simpa [xSlice, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hx_eq, hy_eq] using hcomb
    exact ⟨yc, mem_interior.mpr ⟨Metric.ball yc (t * r), hsub, isOpen_ball,
      Metric.mem_ball_self (mul_pos ht0 hr)⟩⟩

lemma sliceVol_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    {K : Set (ℝ × F)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_vol : 0 < (volume K).toReal)
    {x : ℝ} (hx : x ∈ Ioo (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K))) :
    0 < sliceVol K x := by
  obtain ⟨y₀, hy₀⟩ := xSlice_interior_nonempty hK_comp hK_conv hK_vol hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  have hsub : Metric.ball y₀ r ⊆ xSlice K x := hball.trans interior_subset
  have hne0 : volume (xSlice K x) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume y₀ hr) (measure_mono hsub))
  have hlt : volume (xSlice K x) ≠ ⊤ := (xSlice_isCompact hK_comp x).measure_lt_top.ne
  exact ENNReal.toReal_pos hne0 hlt

lemma mem_interior_of_mem_interior_xSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    {K : Set (ℝ × F)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_vol : 0 < (volume K).toReal)
    {x : ℝ} (hx : x ∈ Ioo (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K)))
    {y : F} (hy : y ∈ interior (xSlice K x)) :
    (x, y) ∈ interior K := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hsub : Metric.ball y r ⊆ xSlice K x := hball.trans interior_subset
  have hI := isCompact_convex_proj_fst hK_comp hK_conv hK_vol
  set a0 := sInf (Prod.fst '' K)
  set b0 := sSup (Prod.fst '' K)
  have ha_mem : a0 ∈ Prod.fst '' K := by rw [hI.2]; exact ⟨le_rfl, hI.1.le⟩
  have hb_mem : b0 ∈ Prod.fst '' K := by rw [hI.2]; exact ⟨hI.1.le, le_rfl⟩
  rcases ha_mem with ⟨⟨a, ya⟩, haK, ha_eq⟩
  rcases hb_mem with ⟨⟨b, yb⟩, hbK, hb_eq⟩
  dsimp only at ha_eq hb_eq
  have hxa : 0 < x - a := sub_pos.mpr (ha_eq.symm ▸ hx.1)
  have hbx : 0 < b - x := sub_pos.mpr (hb_eq.symm ▸ hx.2)
  let M : ℝ := ‖ya - y‖ / (x - a) + ‖yb - y‖ / (b - x) + 1
  have hM : 0 < M := by positivity
  let eps : ℝ := min (min ((x - a) / 2) ((b - x) / 2)) (r / (4 * M))
  have heps : 0 < eps := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hnbhd : Metric.ball x eps ×ˢ Metric.ball y (r / 4) ⊆ K := by
    rintro ⟨x', y'⟩ ⟨hx', hy'⟩
    rw [Metric.mem_ball, Real.dist_eq] at hx'
    rw [Metric.mem_ball, dist_eq_norm] at hy'
    rcases lt_trichotomy x' x with hlt | rfl | hgt
    · let t : ℝ := (x - x') / (x - a)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hlt) hxa
      have ht_half : t < 1 / 2 := by
        have h1 : x - x' < (x - a) / 2 := by
          have := lt_of_lt_of_le hx' (le_trans (min_le_left _ _) (min_le_left _ _))
          linarith [(abs_lt.mp this).1]
        rw [div_lt_div_iff₀ hxa (by norm_num : (0 : ℝ) < 2)]
        linarith
      have h1mt : 1 / 2 < 1 - t := by linarith
      let z : F := y + (1 - t)⁻¹ • ((y' - y) - t • (ya - y))
      have htz : t * ‖ya - y‖ < r / 4 := by
        have h1 : x - x' < r / (4 * M) := by
          have := lt_of_lt_of_le hx' (min_le_right _ _)
          linarith [(abs_lt.mp this).1]
        have h2 : ‖ya - y‖ / (x - a) ≤ M := by
          dsimp [M]; linarith [div_nonneg (norm_nonneg (yb - y)) hbx.le]
        calc t * ‖ya - y‖ = (x - x') * (‖ya - y‖ / (x - a)) := by dsimp [t]; ring
          _ ≤ (x - x') * M := mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hlt).le
          _ < (r / (4 * M)) * M := mul_lt_mul_of_pos_right h1 hM
          _ = r / 4 := by field_simp [hM.ne']
      have hz : z ∈ Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (by linarith : 0 < 1 - t)]
        have htri : ‖(y' - y) - t • (ya - y)‖ ≤ ‖y' - y‖ + t * ‖ya - y‖ := by
          calc ‖(y' - y) - t • (ya - y)‖ ≤ ‖y' - y‖ + ‖t • (ya - y)‖ := norm_sub_le _ _
            _ = ‖y' - y‖ + t * ‖ya - y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        have hnum : ‖(y' - y) - t • (ya - y)‖ < r / 2 := by linarith
        have hinv : (1 - t)⁻¹ < 2 := by
          rw [inv_lt_comm₀ (by linarith) (by norm_num)]
          linarith
        nlinarith [norm_nonneg ((y' - y) - t • (ya - y))]
      have hzK : (x, z) ∈ K := hsub hz
      have hcomb := hK_conv haK hzK ht0.le (by linarith : 0 ≤ 1 - t) (by ring)
      have hx_eq : t * a + (1 - t) * x = x' := by
        dsimp [t]; field_simp [hxa.ne']; ring
      have hy_eq : t • ya + (1 - t) • z = y' := by
        dsimp [z]
        rw [smul_add, smul_smul, mul_inv_cancel₀ (by linarith : 1 - t ≠ 0), one_smul]
        module
      simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hx_eq, hy_eq] using hcomb
    · exact hsub (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
    · let t : ℝ := (x' - x) / (b - x)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hgt) hbx
      have ht_half : t < 1 / 2 := by
        have h1 : x' - x < (b - x) / 2 := by
          have := lt_of_lt_of_le hx' (le_trans (min_le_left _ _) (min_le_right _ _))
          linarith [(abs_lt.mp this).2]
        rw [div_lt_div_iff₀ hbx (by norm_num : (0 : ℝ) < 2)]
        linarith
      let z : F := y + (1 - t)⁻¹ • ((y' - y) - t • (yb - y))
      have htz : t * ‖yb - y‖ < r / 4 := by
        have h1 : x' - x < r / (4 * M) := by
          have := lt_of_lt_of_le hx' (min_le_right _ _)
          linarith [(abs_lt.mp this).2]
        have h2 : ‖yb - y‖ / (b - x) ≤ M := by
          dsimp [M]; linarith [div_nonneg (norm_nonneg (ya - y)) hxa.le]
        calc t * ‖yb - y‖ = (x' - x) * (‖yb - y‖ / (b - x)) := by dsimp [t]; ring
          _ ≤ (x' - x) * M := mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hgt).le
          _ < (r / (4 * M)) * M := mul_lt_mul_of_pos_right h1 hM
          _ = r / 4 := by field_simp [hM.ne']
      have hz : z ∈ Metric.ball y r := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [z, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (by linarith : 0 < 1 - t)]
        have htri : ‖(y' - y) - t • (yb - y)‖ ≤ ‖y' - y‖ + t * ‖yb - y‖ := by
          calc ‖(y' - y) - t • (yb - y)‖ ≤ ‖y' - y‖ + ‖t • (yb - y)‖ := norm_sub_le _ _
            _ = ‖y' - y‖ + t * ‖yb - y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
        have hnum : ‖(y' - y) - t • (yb - y)‖ < r / 2 := by linarith
        have hinv : (1 - t)⁻¹ < 2 := by
          rw [inv_lt_comm₀ (by linarith) (by norm_num)]
          linarith
        nlinarith [norm_nonneg ((y' - y) - t • (yb - y))]
      have hzK : (x, z) ∈ K := hsub hz
      have hcomb := hK_conv hbK hzK ht0.le (by linarith : 0 ≤ 1 - t) (by ring)
      have hx_eq : t * b + (1 - t) * x = x' := by
        dsimp [t]; field_simp [hbx.ne']; ring
      have hy_eq : t • yb + (1 - t) • z = y' := by
        dsimp [z]
        rw [smul_add, smul_smul, mul_inv_cancel₀ (by linarith : 1 - t ≠ 0), one_smul]
        module
      simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hx_eq, hy_eq] using hcomb
  exact mem_interior.mpr ⟨Metric.ball x eps ×ˢ Metric.ball y (r / 4), hnbhd,
    isOpen_ball.prod isOpen_ball, ⟨Metric.mem_ball_self heps, Metric.mem_ball_self (by linarith)⟩⟩

lemma continuousOn_sliceVol {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    {K : Set (ℝ × F)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_vol : 0 < (volume K).toReal) :
    ContinuousOn (sliceVol K) (Ioo (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K))) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨R, hR⟩ := (hK_comp.image continuous_snd).isBounded.subset_closedBall (0 : F)
  have hbound_int : Integrable ((Metric.closedBall (0 : F) R).indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      isClosed_closedBall.measurableSet
  have hnull : volume (frontier (xSlice K x)) = 0 := (xSlice_convex hK_conv x).addHaar_frontier volume
  have hlim : ∀ᵐ y ∂volume, Tendsto
      (fun x' : ℝ => (xSlice K x').indicator (fun _ => (1 : ℝ)) y) (𝓝 x)
      (𝓝 ((xSlice K x).indicator (fun _ => (1 : ℝ)) y)) := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
    by_cases hmem : y ∈ xSlice K x
    · have hint : y ∈ interior (xSlice K x) := by
        by_contra hni
        exact hy ⟨subset_closure hmem, hni⟩
      have hintK : (x, y) ∈ interior K :=
        mem_interior_of_mem_interior_xSlice hK_comp hK_conv hK_vol hx hint
      have hopen : {x' : ℝ | (x', y) ∈ interior K} ∈ 𝓝 x :=
        (isOpen_interior.preimage (continuous_id.prodMk continuous_const)).mem_nhds hintK
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hopen] with x' hx'
      have hx'K : y ∈ xSlice K x' := show (x', y) ∈ K from interior_subset hx'
      simp only [indicator_of_mem hx'K, indicator_of_mem hmem]
    · have hopen : {x' : ℝ | (x', y) ∉ K} ∈ 𝓝 x :=
        (hK_comp.isClosed.isOpen_compl.preimage (continuous_id.prodMk continuous_const)).mem_nhds hmem
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hopen] with x' hx'
      have hx'K : y ∉ xSlice K x' := hx'
      simp only [indicator_of_notMem hx'K, indicator_of_notMem hmem]
  have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    ((Metric.closedBall (0 : F) R).indicator (fun _ => (1 : ℝ)))
    (Eventually.of_forall fun x' =>
      aestronglyMeasurable_const.indicator (xSlice_isClosed hK_comp.isClosed x').measurableSet)
    (Eventually.of_forall fun x' => Eventually.of_forall fun y => by
      by_cases hy : y ∈ xSlice K x'
      · have hyb : y ∈ Metric.closedBall (0 : F) R := hR ⟨(x', y), hy, rfl⟩
        simp only [indicator_of_mem hy, indicator_of_mem hyb, norm_one, le_rfl]
      · simp only [indicator_of_notMem hy, norm_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) y)
    hbound_int hlim
  have heq : ∀ x' : ℝ,
      ∫ y, (xSlice K x').indicator (fun _ => (1 : ℝ)) y ∂volume = sliceVol K x' := fun x' =>
    integral_indicator_one_eq_toReal (xSlice_isClosed hK_comp.isClosed x').measurableSet
  simpa only [ContinuousAt, heq] using htend

lemma vol_eq_integral_sliceVol {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    {K : Set (ℝ × F)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_vol : 0 < (volume K).toReal) :
    (volume K).toReal = ∫ x in Ioo (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K)), sliceVol K x := by
  have hI := isCompact_convex_proj_fst hK_comp hK_conv hK_vol
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hf_int : Integrable (K.indicator (fun _ => (1 : ℝ))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
  have hvol_int : (volume K).toReal = ∫ x : ℝ, sliceVol K x := by
    rw [← integral_indicator_one_eq_toReal hK_meas, Measure.volume_eq_prod, integral_prod _ hf_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have hslice : (fun y : F => K.indicator (fun _ => (1 : ℝ)) (x, y)) =
        (xSlice K x).indicator (fun _ => (1 : ℝ)) := by
      ext y; by_cases hy : (x, y) ∈ K <;> simp [xSlice, hy]
    rw [hslice, integral_indicator_one_eq_toReal (xSlice_isClosed hK_comp.isClosed x).measurableSet]
    rfl
  rw [hvol_int, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hnull : volume ({sInf (Prod.fst '' K), sSup (Prod.fst '' K)} : Set ℝ) = 0 :=
    (Set.toFinite _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
  by_cases hmem : x ∈ Ioo (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K))
  · simp [hmem]
  · simp only [indicator_of_notMem hmem]
    have hempty : xSlice K x = ∅ := by
      ext y
      simp only [xSlice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hy
      have h1 : x ∈ Icc (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K)) :=
        hI.2 ▸ ⟨(x, y), hy, rfl⟩
      exact hmem ⟨lt_of_le_of_ne h1.1 (Ne.symm hx.1), lt_of_le_of_ne h1.2 hx.2⟩
    rw [sliceVol, hempty, measure_empty, ENNReal.toReal_zero]

lemma integral_fst_eq_integral_mul_sliceVol {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    {K : Set (ℝ × F)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_vol : 0 < (volume K).toReal) :
    ∫ z in K, z.1 =
      ∫ x in Ioo (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K)), x * sliceVol K x := by
  have hI := isCompact_convex_proj_fst hK_comp hK_conv hK_vol
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hf_int : Integrable (K.indicator (fun z : ℝ × F => z.1)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (continuous_fst.continuousOn.integrableOn_compact hK_comp).integrable_indicator hK_meas
  have h1 : ∫ z in K, z.1 = ∫ x : ℝ, x * sliceVol K x := by
    rw [← integral_indicator hK_meas, Measure.volume_eq_prod, integral_prod _ hf_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have hslice : (fun y : F => K.indicator (fun z : ℝ × F => z.1) (x, y)) =
        (xSlice K x).indicator (fun _ => x) := by
      ext y; by_cases hy : (x, y) ∈ K <;> simp [xSlice, hy]
    rw [hslice, integral_indicator_const x (xSlice_isClosed hK_comp.isClosed x).measurableSet,
      smul_eq_mul, measureReal_def, mul_comm]
    rfl
  rw [h1, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hnull : volume ({sInf (Prod.fst '' K), sSup (Prod.fst '' K)} : Set ℝ) = 0 :=
    (Set.toFinite _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
  by_cases hmem : x ∈ Ioo (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K))
  · simp [hmem]
  · simp only [indicator_of_notMem hmem]
    have hempty : xSlice K x = ∅ := by
      ext y
      simp only [xSlice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hy
      have h1 : x ∈ Icc (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K)) :=
        hI.2 ▸ ⟨(x, y), hy, rfl⟩
      exact hmem ⟨lt_of_le_of_ne h1.1 (Ne.symm hx.1), lt_of_le_of_ne h1.2 hx.2⟩
    rw [sliceVol, hempty, measure_empty, ENNReal.toReal_zero, mul_zero]

lemma hasDerivAt_left_inv {f g : ℝ → ℝ} {a b f' : ℝ}
    (hfa : f a = b) (hg_cont : ContinuousAt g b)
    (hfg : ∀ᶠ y in 𝓝 b, f (g y) = y) (hga : g b = a)
    (hf : HasDerivAt f f' a) (hf' : f' ≠ 0) :
    HasDerivAt g f'⁻¹ b := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope_f : Tendsto (slope f a) (𝓝[≠] a) (𝓝 f') := hf.tendsto_slope
  have hgm : Tendsto g (𝓝[≠] b) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto g (𝓝[≠] b) (𝓝 (g b)) := hg_cont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hga] at h1
    · filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with y hy hne hEq
      rw [mem_compl_iff, mem_singleton_iff] at hne
      exact hne (by rw [← hy, hEq, hfa])
  have hcomp := (hslope_f.comp hgm).inv₀ hf'
  refine hcomp.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with y hy hne
  have hne' : y ≠ b := hne
  have hgn : g y ≠ a := fun h => hne' (by rw [← hy, h, hfa])
  simp only [Function.comp_def, slope_def_field, hga, hy, hfa, inv_div]

lemma exists_quantile {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    {K : Set (ℝ × F)} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_vol : (volume K).toReal = 1) :
    let a := sInf (Prod.fst '' K)
    let b := sSup (Prod.fst '' K)
    ∃ φ : ℝ → ℝ,
      φ '' Ioo 0 1 = Ioo a b ∧
      InjOn φ (Ioo 0 1) ∧
      StrictMonoOn φ (Ioo 0 1) ∧
      (∀ u ∈ Ioo 0 1, HasDerivAt φ (sliceVol K (φ u))⁻¹ u) ∧
      Tendsto φ (𝓝[<] 1) (𝓝 b) ∧
      (∫ z in K, z.1 = ∫ u in Ioo (0 : ℝ) 1, φ u) := by
  intro a b
  have hvol_pos : 0 < (volume K).toReal := by linarith
  have hI := isCompact_convex_proj_fst hK_comp hK_conv hvol_pos
  have hab : a < b := hI.1
  have hcont_sv : ContinuousOn (sliceVol K) (Ioo a b) :=
    continuousOn_sliceVol hK_comp hK_conv hvol_pos
  have hpos_sv : ∀ x ∈ Ioo a b, 0 < sliceVol K x := fun x hx =>
    sliceVol_pos hK_comp hK_conv hvol_pos hx
  have hint_sv : ∀ c d : ℝ, IntervalIntegrable (sliceVol K) volume c d := by
    obtain ⟨R, hR⟩ := (hK_comp.image continuous_snd).isBounded.subset_closedBall (0 : F)
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
    have hf_int : Integrable (K.indicator (fun _ => (1 : ℝ))) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrableOn_const (hs := hK_fin)).integrable_indicator hK_meas
    have hmeas : AEStronglyMeasurable (sliceVol K) volume := by
      have hm := hf_int.integral_prod_left.aestronglyMeasurable
      refine hm.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      have hslice : (fun y : F => K.indicator (fun _ => (1 : ℝ)) (x, y)) =
          (xSlice K x).indicator (fun _ => (1 : ℝ)) := by
        ext y; by_cases hy : (x, y) ∈ K <;> simp [xSlice, hy]
      rw [hslice, integral_indicator_one_eq_toReal (xSlice_isClosed hK_comp.isClosed x).measurableSet]
      rfl
    intro c d
    rw [intervalIntegrable_iff]
    refine Integrable.mono'
      (integrableOn_const (C := (volume (Metric.closedBall (0 : F) R)).toReal)
        (hs := measure_Ioc_lt_top.ne))
      (hmeas.mono_measure Measure.restrict_le_self)
      (Eventually.of_forall fun x => ?_)
    rw [sliceVol, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne
      (measure_mono fun y hy => hR ⟨(x, y), hy, rfl⟩)
  let Fcdf : ℝ → ℝ := fun x => ∫ t in a..x, sliceVol K t
  have hF_cont : Continuous Fcdf := intervalIntegral.continuous_primitive hint_sv a
  have hFa : Fcdf a = 0 := intervalIntegral.integral_same
  have hFb : Fcdf b = 1 := by
    dsimp [Fcdf]
    rw [intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← vol_eq_integral_sliceVol hK_comp hK_conv hvol_pos, hK_vol]
  have hF_deriv : ∀ x ∈ Ioo a b, HasDerivAt Fcdf (sliceVol K x) x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_right (hint_sv a x)
      (hcont_sv.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hcont_sv.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hF_mono : StrictMonoOn Fcdf (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hF_cont.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hF_deriv x hx).deriv]
    exact hpos_sv x hx
  have hF_img : Fcdf '' Ioo a b = Ioo 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hFa ▸ hF_mono ⟨le_rfl, hab.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1,
        hFb ▸ hF_mono ⟨hx.1.le, hx.2.le⟩ ⟨hab.le, le_rfl⟩ hx.2⟩
    · intro u hu
      have hsub := intermediate_value_Icc hab.le hF_cont.continuousOn
      rw [hFa, hFb] at hsub
      obtain ⟨x, hx, hFx⟩ := hsub ⟨hu.1.le, hu.2.le⟩
      have hxa : x ≠ a := fun h => by rw [h, hFa] at hFx; linarith [hu.1]
      have hxb : x ≠ b := fun h => by rw [h, hFb] at hFx; linarith [hu.2]
      exact ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩, hFx⟩
  let φ : ℝ → ℝ := Function.invFunOn Fcdf (Ioo a b)
  have hφ_mem : ∀ u ∈ Ioo 0 1, φ u ∈ Ioo a b := fun u hu => by
    have hmem : u ∈ Fcdf '' Ioo a b := hF_img ▸ hu
    exact Function.invFunOn_mem hmem
  have hFφ : ∀ u ∈ Ioo 0 1, Fcdf (φ u) = u := fun u hu => by
    have hmem : u ∈ Fcdf '' Ioo a b := hF_img ▸ hu
    exact Function.invFunOn_eq hmem
  have hφF : ∀ x ∈ Ioo a b, φ (Fcdf x) = x := fun x hx => by
    have hmem : Fcdf x ∈ Ioo 0 1 := hF_img ▸ ⟨x, hx, rfl⟩
    have h1 := hFφ (Fcdf x) hmem
    have h2 := hφ_mem (Fcdf x) hmem
    exact (hF_mono.injOn) ⟨h2.1.le, h2.2.le⟩ ⟨hx.1.le, hx.2.le⟩ h1
  have hφ_mono : StrictMonoOn φ (Ioo 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    by_contra hge
    push Not at hge
    have h1 := hF_mono.monotoneOn ⟨(hφ_mem u₂ hu₂).1.le, (hφ_mem u₂ hu₂).2.le⟩
      ⟨(hφ_mem u₁ hu₁).1.le, (hφ_mem u₁ hu₁).2.le⟩ hge
    rw [hFφ u₁ hu₁, hFφ u₂ hu₂] at h1
    linarith
  have hφ_img : φ '' Ioo 0 1 = Ioo a b := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩; exact hφ_mem u hu
    · intro x hx; exact ⟨Fcdf x, hF_img ▸ ⟨x, hx, rfl⟩, hφF x hx⟩
  have hφ_cont : ∀ u ∈ Ioo 0 1, ContinuousAt φ u := fun u hu => by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hx := hφ_mem u hu
    let x₁ : ℝ := max ((a + φ u) / 2) (φ u - ε / 2)
    let x₂ : ℝ := min ((φ u + b) / 2) (φ u + ε / 2)
    have hx₁_mem : x₁ ∈ Ioo a b := ⟨lt_of_lt_of_le (by linarith [hx.1]) (le_max_left _ _),
      max_lt (by linarith [hx.1, hx.2]) (by linarith [hx.2])⟩
    have hx₂_mem : x₂ ∈ Ioo a b := ⟨lt_min (by linarith [hx.1, hx.2]) (by linarith [hx.1]),
      lt_of_le_of_lt (min_le_left _ _) (by linarith [hx.2])⟩
    have hx₁_lt : x₁ < φ u := max_lt (by linarith [hx.1]) (by linarith)
    have hx₂_gt : φ u < x₂ := lt_min (by linarith [hx.2]) (by linarith)
    have hu₁ : Fcdf x₁ < u := by
      rw [← hFφ u hu]
      exact hF_mono ⟨hx₁_mem.1.le, hx₁_mem.2.le⟩ ⟨hx.1.le, hx.2.le⟩ hx₁_lt
    have hu₂ : u < Fcdf x₂ := by
      rw [← hFφ u hu]
      exact hF_mono ⟨hx.1.le, hx.2.le⟩ ⟨hx₂_mem.1.le, hx₂_mem.2.le⟩ hx₂_gt
    have hu₁_mem : Fcdf x₁ ∈ Ioo 0 1 := hF_img ▸ ⟨x₁, hx₁_mem, rfl⟩
    have hu₂_mem : Fcdf x₂ ∈ Ioo 0 1 := hF_img ▸ ⟨x₂, hx₂_mem, rfl⟩
    let δ : ℝ := min (u - Fcdf x₁) (Fcdf x₂ - u)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    refine ⟨δ, hδ, fun v hv => ?_⟩
    rw [Real.dist_eq] at hv ⊢
    have hv1 : Fcdf x₁ < v := by
      have := lt_of_lt_of_le hv (min_le_left _ _)
      linarith [(abs_lt.mp this).1]
    have hv2 : v < Fcdf x₂ := by
      have := lt_of_lt_of_le hv (min_le_right _ _)
      linarith [(abs_lt.mp this).2]
    have hv_mem : v ∈ Ioo 0 1 := ⟨lt_trans hu₁_mem.1 hv1, lt_trans hv2 hu₂_mem.2⟩
    have hlo : x₁ < φ v := by rw [← hφF x₁ hx₁_mem]; exact hφ_mono hu₁_mem hv_mem hv1
    have hhi : φ v < x₂ := by rw [← hφF x₂ hx₂_mem]; exact hφ_mono hv_mem hu₂_mem hv2
    have hlo' : φ u - ε / 2 < φ v := lt_of_le_of_lt (le_max_right _ _) hlo
    have hhi' : φ v < φ u + ε / 2 := lt_of_lt_of_le hhi (min_le_right _ _)
    rw [abs_lt]
    constructor <;> linarith
  have hφ_deriv : ∀ u ∈ Ioo 0 1, HasDerivAt φ (sliceVol K (φ u))⁻¹ u := fun u hu => by
    refine hasDerivAt_left_inv (hFφ u hu) (hφ_cont u hu) ?_ rfl
      (hF_deriv (φ u) (hφ_mem u hu)) (hpos_sv (φ u) (hφ_mem u hu)).ne'
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact hFφ v hv
  have hφ_tend : Tendsto φ (𝓝[<] 1) (𝓝 b) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let x₀ : ℝ := max ((a + b) / 2) (b - ε / 2)
    have hx₀_mem : x₀ ∈ Ioo a b := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      max_lt (by linarith) (by linarith)⟩
    have hu₀_mem : Fcdf x₀ ∈ Ioo 0 1 := hF_img ▸ ⟨x₀, hx₀_mem, rfl⟩
    have hmem : Ioo (Fcdf x₀) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hu₀_mem.2
    filter_upwards [hmem] with u hu
    have hu_mem : u ∈ Ioo 0 1 := ⟨lt_trans hu₀_mem.1 hu.1, hu.2⟩
    have hlo : x₀ < φ u := by rw [← hφF x₀ hx₀_mem]; exact hφ_mono hu₀_mem hu_mem hu.1
    have hhi : φ u < b := (hφ_mem u hu_mem).2
    have hlo' : b - ε / 2 < φ u := lt_of_le_of_lt (le_max_right _ _) hlo
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcent : ∫ z in K, z.1 = ∫ u in Ioo (0 : ℝ) 1, φ u := by
    rw [integral_fst_eq_integral_mul_sliceVol hK_comp hK_conv hvol_pos, ← hφ_img]
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioo (0 : ℝ) 1) (f := φ) (f' := fun u => (sliceVol K (φ u))⁻¹)
      measurableSet_Ioo (fun u hu => (hφ_deriv u hu).hasDerivWithinAt)
      hφ_mono.injOn (fun x => x * sliceVol K x)
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hp := hpos_sv (φ u) (hφ_mem u hu)
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hp)]
    field_simp [hp.ne']
  exact ⟨φ, hφ_img, hφ_mono.injOn, hφ_mono, hφ_deriv, hφ_tend, hcent⟩

lemma compact_convex_comb_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L) (t : ℝ) :
    IsCompact ((1 - t) • K + t • L) := by
  have h1 : IsCompact ((1 - t) • K) := hK.image (continuous_const_smul (1 - t))
  have h2 : IsCompact (t • L) := hL.image (continuous_const_smul t)
  have heq : (1 - t) • K + t • L = (fun p : E × E => p.1 + p.2) '' (((1 - t) • K) ×ˢ (t • L)) := by
    ext x; simp [Set.mem_add]
  rw [heq]
  exact (h1.prod h2).image continuous_add

lemma add_zero_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Set E} (hL : L.Nonempty) : K + (0 : ℝ) • L = K := by
  ext x
  simp only [Set.mem_add, mem_smul_set]
  constructor
  · rintro ⟨a, ha, _, ⟨b, _, rfl⟩, rfl⟩; simpa using ha
  · intro hx; obtain ⟨b, hb⟩ := hL; exact ⟨x, hx, (0 : ℝ) • b, ⟨b, hb, rfl⟩, by simp⟩

lemma zero_smul_add_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Set E} (hK : K.Nonempty) : (0 : ℝ) • K + L = L := by
  rw [add_comm, add_zero_smul_eq hK]

lemma compact_convex_comb_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Set E} (hK : Convex ℝ K) (hL : Convex ℝ L) (t : ℝ) :
    Convex ℝ ((1 - t) • K + t • L) :=
  (hK.smul (1 - t)).add (hL.smul t)

lemma xSlice_convex_comb_subset {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (K L : Set (ℝ × F)) (t x y : ℝ) :
    (1 - t) • xSlice K x + t • xSlice L y ⊆
      xSlice ((1 - t) • K + t • L) ((1 - t) * x + t * y) := by
  rintro w ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  refine ⟨(1 - t) • (x, u), ⟨(x, u), hu, rfl⟩, t • (y, v), ⟨(y, v), hv, rfl⟩, ?_⟩
  simp [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]

lemma bm_1d {A B : Set ℝ} (hA_comp : IsCompact A) (hA_conv : Convex ℝ A)
    (hA_vol : 0 < (volume A).toReal)
    (hB_comp : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_vol : 0 < (volume B).toReal)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (volume A).toReal + t * (volume B).toReal ≤
      (volume ((1 - t) • A + t • B)).toReal := by
  have hAne : A.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, ENNReal.toReal_zero] at hA_vol; exact lt_irrefl 0 hA_vol
  have hBne : B.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, ENNReal.toReal_zero] at hB_vol; exact lt_irrefl 0 hB_vol
  let a₁ := sInf A; let a₂ := sSup A
  let b₁ := sInf B; let b₂ := sSup B
  have ha₁ : a₁ ∈ A := hA_comp.sInf_mem hAne
  have ha₂ : a₂ ∈ A := hA_comp.sSup_mem hAne
  have hb₁ : b₁ ∈ B := hB_comp.sInf_mem hBne
  have hb₂ : b₂ ∈ B := hB_comp.sSup_mem hBne
  have hA_eq : A = Icc a₁ a₂ := Subset.antisymm
    (fun x hx => ⟨csInf_le hA_comp.bddBelow hx, le_csSup hA_comp.bddAbove hx⟩)
    (hA_conv.ordConnected.out ha₁ ha₂)
  have hB_eq : B = Icc b₁ b₂ := Subset.antisymm
    (fun x hx => ⟨csInf_le hB_comp.bddBelow hx, le_csSup hB_comp.bddAbove hx⟩)
    (hB_conv.ordConnected.out hb₁ hb₂)
  have ha_le : a₁ ≤ a₂ := csInf_le hA_comp.bddBelow ha₂
  have hb_le : b₁ ≤ b₂ := csInf_le hB_comp.bddBelow hb₂
  have hA_v : (volume A).toReal = a₂ - a₁ := by
    rw [hA_eq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ha_le)]
  have hB_v : (volume B).toReal = b₂ - b₁ := by
    rw [hB_eq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hb_le)]
  have hM_conv : Convex ℝ ((1 - t) • A + t • B) := compact_convex_comb_convex hA_conv hB_conv t
  have hM_comp : IsCompact ((1 - t) • A + t • B) := compact_convex_comb_isCompact hA_comp hB_comp t
  have hlo : (1 - t) * a₁ + t * b₁ ∈ (1 - t) • A + t • B :=
    ⟨(1 - t) * a₁, ⟨a₁, ha₁, rfl⟩, t * b₁, ⟨b₁, hb₁, rfl⟩, rfl⟩
  have hhi : (1 - t) * a₂ + t * b₂ ∈ (1 - t) • A + t • B :=
    ⟨(1 - t) * a₂, ⟨a₂, ha₂, rfl⟩, t * b₂, ⟨b₂, hb₂, rfl⟩, rfl⟩
  have hsub : Icc ((1 - t) * a₁ + t * b₁) ((1 - t) * a₂ + t * b₂) ⊆ (1 - t) • A + t • B :=
    hM_conv.ordConnected.out hlo hhi
  have hmono := ENNReal.toReal_mono (hM_comp.measure_lt_top (μ := volume)).ne (measure_mono hsub)
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by nlinarith)] at hmono
  rw [hA_v, hB_v]
  linarith

lemma bm_alg_2d {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ ((1 - t) * a + t * b) * ((1 - t) * a⁻¹ + t * b⁻¹) := by
  have h : ((1 - t) * a + t * b) * ((1 - t) * a⁻¹ + t * b⁻¹) - 1 =
      t * (1 - t) * (a - b) ^ 2 / (a * b) := by
    field_simp [ha.ne', hb.ne']
    ring
  have hnn : 0 ≤ t * (1 - t) * (a - b) ^ 2 / (a * b) := by
    have : 0 ≤ 1 - t := by linarith
    positivity
  linarith

lemma bm_alg_3d {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((1 - t) * x + t * y) ^ 2 * ((1 - t) * (x ^ 2)⁻¹ + t * (y ^ 2)⁻¹) - 1 =
      t * (1 - t) * (x - y) ^ 2 *
        ((1 - t) * x * (x + 2 * y) + t * y * (2 * x + y)) / (x ^ 2 * y ^ 2) := by
  field_simp [hx.ne', hy.ne']
  ring

lemma bm_alg_3d_ge_one {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ ((1 - t) * Real.sqrt a + t * Real.sqrt b) ^ 2 * ((1 - t) * a⁻¹ + t * b⁻¹) := by
  set x := Real.sqrt a
  set y := Real.sqrt b
  have hx : 0 < x := Real.sqrt_pos.mpr ha
  have hy : 0 < y := Real.sqrt_pos.mpr hb
  have hxa : x ^ 2 = a := Real.sq_sqrt ha.le
  have hyb : y ^ 2 = b := Real.sq_sqrt hb.le
  rw [← hxa, ← hyb]
  have hid := bm_alg_3d (t := t) hx hy
  have h1mt : 0 ≤ 1 - t := by linarith
  have hnn : 0 ≤ t * (1 - t) * (x - y) ^ 2 *
      ((1 - t) * x * (x + 2 * y) + t * y * (2 * x + y)) / (x ^ 2 * y ^ 2) := by
    positivity
  linarith

lemma bm_alg_3d_eq_iff {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 < t) (ht1 : t < 1)
    (heq : ((1 - t) * Real.sqrt a + t * Real.sqrt b) ^ 2 * ((1 - t) * a⁻¹ + t * b⁻¹) = 1) :
    a = b := by
  set x := Real.sqrt a
  set y := Real.sqrt b
  have hx : 0 < x := Real.sqrt_pos.mpr ha
  have hy : 0 < y := Real.sqrt_pos.mpr hb
  have hxa : x ^ 2 = a := Real.sq_sqrt ha.le
  have hyb : y ^ 2 = b := Real.sq_sqrt hb.le
  rw [← hxa, ← hyb] at heq
  have hid := bm_alg_3d (t := t) hx hy
  rw [heq, sub_self] at hid
  have hden : 0 < x ^ 2 * y ^ 2 := by positivity
  have hnum : t * (1 - t) * (x - y) ^ 2 *
      ((1 - t) * x * (x + 2 * y) + t * y * (2 * x + y)) = 0 := by
    have := (div_eq_zero_iff.mp hid.symm).resolve_right hden.ne'
    exact this
  have hfac : 0 < (1 - t) * x * (x + 2 * y) + t * y * (2 * x + y) := by
    have h1 : 0 < 1 - t := by linarith
    positivity
  have ht1t : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
  have hsq : (x - y) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hnum with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · linarith
      · exact h4
    · linarith
  have hxy : x = y := by nlinarith
  rw [← hxa, ← hyb, hxy]

lemma bm_2d_prod_unit {K L : Set (ℝ × ℝ)}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_vol : (volume K).toReal = 1)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) (hL_vol : (volume L).toReal = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 ≤ (volume ((1 - t) • K + t • L)).toReal := by
  let M : Set (ℝ × ℝ) := (1 - t) • K + t • L
  have hM_comp : IsCompact M := compact_convex_comb_isCompact hK_comp hL_comp t
  have hM_conv : Convex ℝ M := compact_convex_comb_convex hK_conv hL_conv t
  obtain ⟨φK, hφK_img, _, hφK_mono, hφK_deriv, _, _⟩ := exists_quantile hK_comp hK_conv hK_vol
  obtain ⟨φL, hφL_img, _, hφL_mono, hφL_deriv, _, _⟩ := exists_quantile hL_comp hL_conv hL_vol
  have hK_pos : 0 < (volume K).toReal := by linarith
  have hL_pos : 0 < (volume L).toReal := by linarith
  let ψ : ℝ → ℝ := fun u => (1 - t) * φK u + t * φL u
  let ψ' : ℝ → ℝ := fun u => (1 - t) * (sliceVol K (φK u))⁻¹ + t * (sliceVol L (φL u))⁻¹
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' u) u := fun u hu =>
    ((hφK_deriv u hu).const_mul (1 - t)).add ((hφL_deriv u hu).const_mul t)
  have hψ_mono : StrictMonoOn ψ (Ioo 0 1) := fun u₁ hu₁ u₂ hu₂ hlt => by
    have h1 := hφK_mono hu₁ hu₂ hlt
    have h2 := hφL_mono hu₁ hu₂ hlt
    dsimp [ψ]
    nlinarith
  have hsv_posK : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < sliceVol K (φK u) := fun u hu =>
    sliceVol_pos hK_comp hK_conv hK_pos (hφK_img ▸ ⟨u, hu, rfl⟩)
  have hsv_posL : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < sliceVol L (φL u) := fun u hu =>
    sliceVol_pos hL_comp hL_conv hL_pos (hφL_img ▸ ⟨u, hu, rfl⟩)
  have hψ'_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < ψ' u := fun u hu => by
    have h1 := inv_pos.mpr (hsv_posK u hu)
    have h2 := inv_pos.mpr (hsv_posL u hu)
    dsimp [ψ']; nlinarith
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1, 1 ≤ ψ' u * sliceVol M (ψ u) := fun u hu => by
    have hsub := xSlice_convex_comb_subset K L t (φK u) (φL u)
    have hMslice_comp : IsCompact (xSlice M (ψ u)) := xSlice_isCompact hM_comp (ψ u)
    have h1 := bm_1d (xSlice_isCompact hK_comp _) (xSlice_convex hK_conv _) (hsv_posK u hu)
      (xSlice_isCompact hL_comp _) (xSlice_convex hL_conv _) (hsv_posL u hu) ht0.le ht1.le
    have h2 : (volume ((1 - t) • xSlice K (φK u) + t • xSlice L (φL u))).toReal ≤
        sliceVol M (ψ u) :=
      ENNReal.toReal_mono hMslice_comp.measure_lt_top.ne (measure_mono hsub)
    have h3 : (1 - t) * sliceVol K (φK u) + t * sliceVol L (φL u) ≤ sliceVol M (ψ u) :=
      le_trans h1 h2
    calc (1 : ℝ) ≤ ((1 - t) * sliceVol K (φK u) + t * sliceVol L (φL u)) * ψ' u :=
          bm_alg_2d (hsv_posK u hu) (hsv_posL u hu) ht0.le ht1.le
      _ ≤ sliceVol M (ψ u) * ψ' u := mul_le_mul_of_nonneg_right h3 (hψ'_pos u hu).le
      _ = ψ' u * sliceVol M (ψ u) := mul_comm _ _
  have hM_meas : MeasurableSet M := hM_comp.isClosed.measurableSet
  have hM_fin : volume M ≠ ⊤ := hM_comp.measure_lt_top.ne
  have hfM_int : Integrable (M.indicator (fun _ => (1 : ℝ))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_const (hs := hM_fin)).integrable_indicator hM_meas
  have hvolM_eq : (volume M).toReal = ∫ x : ℝ, sliceVol M x := by
    rw [← integral_indicator_one_eq_toReal hM_meas, Measure.volume_eq_prod, integral_prod _ hfM_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have hslice : (fun y : ℝ => M.indicator (fun _ => (1 : ℝ)) (x, y)) =
        (xSlice M x).indicator (fun _ => (1 : ℝ)) := by
      ext y; by_cases hy : (x, y) ∈ M <;> simp [xSlice, hy]
    rw [hslice, integral_indicator_one_eq_toReal (xSlice_isClosed hM_comp.isClosed x).measurableSet]
    rfl
  have hsvM_int : Integrable (sliceVol M) volume := by
    have h1 := hfM_int.integral_prod_left
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    have hslice : (fun y : ℝ => M.indicator (fun _ => (1 : ℝ)) (x, y)) =
        (xSlice M x).indicator (fun _ => (1 : ℝ)) := by
      ext y; by_cases hy : (x, y) ∈ M <;> simp [xSlice, hy]
    rw [hslice, integral_indicator_one_eq_toReal (xSlice_isClosed hM_comp.isClosed x).measurableSet]
    rfl
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioo (0 : ℝ) 1) (f := ψ) (f' := ψ') measurableSet_Ioo
    (fun u hu => (hψ_deriv u hu).hasDerivWithinAt) hψ_mono.injOn (sliceVol M)
  have hint_img : IntegrableOn (fun u => |ψ' u| • sliceVol M (ψ u)) (Ioo (0 : ℝ) 1) volume :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u hu => (hψ_deriv u hu).hasDerivWithinAt) hψ_mono.injOn (sliceVol M)).mp
      hsvM_int.integrableOn
  have hle1 : ∫ u in Ioo (0 : ℝ) 1, (1 : ℝ) ≤
      ∫ u in Ioo (0 : ℝ) 1, |ψ' u| • sliceVol M (ψ u) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hint_img
      measurableSet_Ioo fun u hu => ?_
    rw [smul_eq_mul, abs_of_pos (hψ'_pos u hu)]
    exact hpt u hu
  have hle2 : ∫ x in ψ '' Ioo (0 : ℝ) 1, sliceVol M x ≤ ∫ x : ℝ, sliceVol M x :=
    setIntegral_le_integral hsvM_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hone : ∫ u in Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo]
    norm_num
  linarith

noncomputable def planeProdEquiv : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] Plane := by
  let f : WithLp 2 (ℝ × ℝ) →ₗᵢ[ℝ] Plane :=
    { toFun := fun p => WithLp.toLp 2 ![(WithLp.ofLp p).1, (WithLp.ofLp p).2]
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp
      map_smul' := fun c p => by
        ext i; fin_cases i <;> simp
      norm_map' := fun p => by
        change ‖(WithLp.toLp 2 ![(WithLp.ofLp p).1, (WithLp.ofLp p).2] : Plane)‖ = ‖p‖
        have h1 : ‖(WithLp.toLp 2 ![(WithLp.ofLp p).1, (WithLp.ofLp p).2] : Plane)‖ ^ 2 =
            ‖p‖ ^ 2 := by
          rw [plane_norm_sq, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, Real.norm_eq_abs,
            sq_abs, sq_abs]
          rfl
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(WithLp.ofLp p).1, (WithLp.ofLp p).2] : Plane),
          norm_nonneg p] }
  have hsurj : Function.Surjective f := fun y =>
    ⟨WithLp.toLp 2 (y 0, y 1), by ext i; fin_cases i <;> rfl⟩
  exact LinearIsometryEquiv.ofSurjective f hsurj

noncomputable def planeProdMap : ℝ × ℝ ≃ᵐ Plane :=
  (MeasurableEquiv.toLp 2 (ℝ × ℝ)).trans planeProdEquiv.toMeasurableEquiv

lemma planeProdMap_measurePreserving : MeasurePreserving planeProdMap :=
  planeProdEquiv.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ ℝ)

lemma bm_2d_plane {K L : Set Plane}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_vol : 0 < (volume K).toReal)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) (hL_vol : 0 < (volume L).toReal)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * Real.sqrt (volume K).toReal + t * Real.sqrt (volume L).toReal) ^ 2 ≤
      (volume ((1 - t) • K + t • L)).toReal := by
  have hKne : K.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, ENNReal.toReal_zero] at hK_vol; exact lt_irrefl 0 hK_vol
  have hLne : L.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, ENNReal.toReal_zero] at hL_vol; exact lt_irrefl 0 hL_vol
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp [add_zero_smul_eq hLne, Real.sq_sqrt hK_vol.le]
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp [zero_smul_add_eq hKne, Real.sq_sqrt hL_vol.le]
  set rK := Real.sqrt (volume K).toReal
  set rL := Real.sqrt (volume L).toReal
  have hrK : 0 < rK := Real.sqrt_pos.mpr hK_vol
  have hrL : 0 < rL := Real.sqrt_pos.mpr hL_vol
  let K0 : Set Plane := rK⁻¹ • K
  let L0 : Set Plane := rL⁻¹ • L
  have hK0_vol : (volume K0).toReal = 1 := by
    dsimp [K0]
    rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hrK.le),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      inv_pow, Real.sq_sqrt hK_vol.le, inv_mul_cancel₀ hK_vol.ne']
  have hL0_vol : (volume L0).toReal = 1 := by
    dsimp [L0]
    rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hrL.le),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      inv_pow, Real.sq_sqrt hL_vol.le, inv_mul_cancel₀ hL_vol.ne']
  let s : ℝ := t * rL / ((1 - t) * rK + t * rL)
  have hden : 0 < (1 - t) * rK + t * rL := by nlinarith
  have hs0 : 0 < s := div_pos (mul_pos ht0' hrL) hden
  have hs1 : s < 1 := (div_lt_one hden).mpr (by nlinarith)
  have h1ms : 1 - s = (1 - t) * rK / ((1 - t) * rK + t * rL) := by
    dsimp [s]; field_simp [hden.ne']; ring
  let eL : (ℝ × ℝ) ≃ₗ[ℝ] Plane :=
    (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.trans planeProdEquiv.toLinearEquiv
  have heL_eq : ∀ p : ℝ × ℝ, planeProdMap p = eL p := fun _ => rfl
  let Kp : Set (ℝ × ℝ) := planeProdMap ⁻¹' K0
  let Lp : Set (ℝ × ℝ) := planeProdMap ⁻¹' L0
  have heL_cont : Continuous eL.symm := eL.symm.continuous_of_finiteDimensional
  have hKp_comp : IsCompact Kp := by
    have hpre : Kp = eL.symm '' K0 := by
      ext p; simp only [Kp, mem_preimage, mem_image, heL_eq]
      exact ⟨fun h => ⟨eL p, h, eL.symm_apply_apply p⟩, fun ⟨y, hy, hp⟩ => hp ▸ by simpa using hy⟩
    rw [hpre]
    exact (hK_comp.image (continuous_const_smul rK⁻¹)).image heL_cont
  have hLp_comp : IsCompact Lp := by
    have hpre : Lp = eL.symm '' L0 := by
      ext p; simp only [Lp, mem_preimage, mem_image, heL_eq]
      exact ⟨fun h => ⟨eL p, h, eL.symm_apply_apply p⟩, fun ⟨y, hy, hp⟩ => hp ▸ by simpa using hy⟩
    rw [hpre]
    exact (hL_comp.image (continuous_const_smul rL⁻¹)).image heL_cont
  have hKp_conv : Convex ℝ Kp := (hK_conv.smul rK⁻¹).linear_preimage eL.toLinearMap
  have hLp_conv : Convex ℝ Lp := (hL_conv.smul rL⁻¹).linear_preimage eL.toLinearMap
  have hKp_vol : (volume Kp).toReal = 1 := by
    dsimp [Kp]
    rw [planeProdMap_measurePreserving.measure_preimage_equiv, hK0_vol]
  have hLp_vol : (volume Lp).toReal = 1 := by
    dsimp [Lp]
    rw [planeProdMap_measurePreserving.measure_preimage_equiv, hL0_vol]
  have hbm := bm_2d_prod_unit hKp_comp hKp_conv hKp_vol hLp_comp hLp_conv hLp_vol hs0 hs1
  have hcomb_pre : (1 - s) • Kp + s • Lp = planeProdMap ⁻¹' ((1 - s) • K0 + s • L0) := by
    ext p
    simp only [mem_preimage, Set.mem_add, mem_smul_set, Kp, Lp, heL_eq]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨(1 - s) • eL a, ⟨eL a, ha, rfl⟩, s • eL b, ⟨eL b, hb, rfl⟩, by
        simp [map_add, map_smul]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩
      refine ⟨(1 - s) • eL.symm x, ⟨eL.symm x, by simpa using hx, rfl⟩,
        s • eL.symm y, ⟨eL.symm y, by simpa using hy, rfl⟩, ?_⟩
      apply eL.injective
      simpa [map_add, map_smul] using hxy
  have h1le : 1 ≤ (volume ((1 - s) • K0 + s • L0)).toReal := by
    rw [← planeProdMap_measurePreserving.measure_preimage_equiv, ← hcomb_pre]
    exact hbm
  have hscale_eq : ((1 - t) * rK + t * rL) • ((1 - s) • K0 + s • L0) =
      (1 - t) • K + t • L := by
    ext x
    simp only [mem_smul_set, Set.mem_add, K0, L0]
    have hc1 : ((1 - t) * rK + t * rL) * ((1 - t) * rK / ((1 - t) * rK + t * rL)) * rK⁻¹ = 1 - t := by
      field_simp [hden.ne', hrK.ne']
    have hc2 : ((1 - t) * rK + t * rL) * (t * rL / ((1 - t) * rK + t * rL)) * rL⁻¹ = t := by
      field_simp [hden.ne', hrL.ne']
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(1 - t) • a, ⟨a, ha, rfl⟩, t • b, ⟨b, hb, rfl⟩, ?_⟩
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1ms]
      dsimp [s]
      rw [hc1, hc2]
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨(1 - s) • (rK⁻¹ • a) + s • (rL⁻¹ • b),
        ⟨(1 - s) • (rK⁻¹ • a), ⟨rK⁻¹ • a, ⟨a, ha, rfl⟩, rfl⟩,
          s • (rL⁻¹ • b), ⟨rL⁻¹ • b, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1ms]
      dsimp [s]
      rw [hc1, hc2]
  rw [← hscale_eq, Measure.addHaar_smul_of_nonneg volume hden.le,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  nlinarith

lemma eq_zero_of_setIntegral_eq_zero_of_continuousOn_nonneg {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioo 0 1)) (hf_nn : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ f u)
    (hf_int : IntegrableOn f (Ioo (0 : ℝ) 1) volume)
    (h0 : ∫ u in Ioo (0 : ℝ) 1, f u = 0) :
    ∀ u ∈ Ioo (0 : ℝ) 1, f u = 0 := by
  intro u hu
  by_contra hne
  have hpos : 0 < f u := lt_of_le_of_ne (hf_nn u hu) (Ne.symm hne)
  have hcat : ContinuousAt f u := hf_cont.continuousAt (isOpen_Ioo.mem_nhds hu)
  have hopen : {v : ℝ | f u / 2 < f v} ∩ Ioo 0 1 ∈ 𝓝 u :=
    Filter.inter_mem (hcat.tendsto (isOpen_Ioi.mem_nhds (show f u / 2 < f u by linarith)))
      (isOpen_Ioo.mem_nhds hu)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hopen
  let S : Set ℝ := Ioo (u - r / 2) (u + r / 2)
  have hS_sub : S ⊆ {v : ℝ | f u / 2 < f v} ∩ Ioo 0 1 := fun v hv => by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hv.1, hv.2]
  have hS_sub01 : S ⊆ Ioo 0 1 := fun v hv => (hS_sub hv).2
  have hlow : ∫ v in S, (f u / 2 : ℝ) ≤ ∫ v in S, f v := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (hf_int.mono_set hS_sub01) measurableSet_Ioo fun v hv => (hS_sub hv).1.le
  have hup : ∫ v in S, f v ≤ ∫ v in Ioo (0 : ℝ) 1, f v :=
    setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn)
      hS_sub01.eventuallyLE
  have hconst : ∫ v in S, (f u / 2 : ℝ) = r * (f u / 2) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hpos_int : 0 < r * (f u / 2) := mul_pos hr (by linarith)
  linarith

lemma bm_3d_prod_unit {K L : Set (ℝ × Plane)}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_vol : (volume K).toReal = 1)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) (hL_vol : (volume L).toReal = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 ≤ (volume ((1 - t) • K + t • L)).toReal ∧
      ((volume ((1 - t) • K + t • L)).toReal = 1 →
        sSup (Prod.fst '' L) = sSup (Prod.fst '' K) + ((∫ z in L, z.1) - (∫ z in K, z.1))) := by
  let M : Set (ℝ × Plane) := (1 - t) • K + t • L
  have hM_comp : IsCompact M := compact_convex_comb_isCompact hK_comp hL_comp t
  have hM_conv : Convex ℝ M := compact_convex_comb_convex hK_conv hL_conv t
  obtain ⟨φK, hφK_img, _, hφK_mono, hφK_deriv, hφK_tend, hφK_cent⟩ :=
    exists_quantile hK_comp hK_conv hK_vol
  obtain ⟨φL, hφL_img, _, hφL_mono, hφL_deriv, hφL_tend, hφL_cent⟩ :=
    exists_quantile hL_comp hL_conv hL_vol
  have hK_pos : 0 < (volume K).toReal := by linarith
  have hL_pos : 0 < (volume L).toReal := by linarith
  let ψ : ℝ → ℝ := fun u => (1 - t) * φK u + t * φL u
  let ψ' : ℝ → ℝ := fun u => (1 - t) * (sliceVol K (φK u))⁻¹ + t * (sliceVol L (φL u))⁻¹
  let J : ℝ → ℝ := fun u =>
    ((1 - t) * Real.sqrt (sliceVol K (φK u)) + t * Real.sqrt (sliceVol L (φL u))) ^ 2 * ψ' u
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' u) u := fun u hu =>
    ((hφK_deriv u hu).const_mul (1 - t)).add ((hφL_deriv u hu).const_mul t)
  have hψ_mono : StrictMonoOn ψ (Ioo 0 1) := fun u₁ hu₁ u₂ hu₂ hlt => by
    have h1 := hφK_mono hu₁ hu₂ hlt
    have h2 := hφL_mono hu₁ hu₂ hlt
    dsimp [ψ]; nlinarith
  have hsv_posK : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < sliceVol K (φK u) := fun u hu =>
    sliceVol_pos hK_comp hK_conv hK_pos (hφK_img ▸ ⟨u, hu, rfl⟩)
  have hsv_posL : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < sliceVol L (φL u) := fun u hu =>
    sliceVol_pos hL_comp hL_conv hL_pos (hφL_img ▸ ⟨u, hu, rfl⟩)
  have hψ'_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < ψ' u := fun u hu => by
    have h1 := inv_pos.mpr (hsv_posK u hu)
    have h2 := inv_pos.mpr (hsv_posL u hu)
    dsimp [ψ']; nlinarith
  have hJ_ge_one : ∀ u ∈ Ioo (0 : ℝ) 1, 1 ≤ J u := fun u hu =>
    bm_alg_3d_ge_one (hsv_posK u hu) (hsv_posL u hu) ht0.le ht1.le
  have hJ_le : ∀ u ∈ Ioo (0 : ℝ) 1, J u ≤ ψ' u * sliceVol M (ψ u) := fun u hu => by
    have hsub := xSlice_convex_comb_subset K L t (φK u) (φL u)
    have hMslice_comp : IsCompact (xSlice M (ψ u)) := xSlice_isCompact hM_comp (ψ u)
    have h1 := bm_2d_plane (xSlice_isCompact hK_comp _) (xSlice_convex hK_conv _) (hsv_posK u hu)
      (xSlice_isCompact hL_comp _) (xSlice_convex hL_conv _) (hsv_posL u hu) ht0.le ht1.le
    have h2 : (volume ((1 - t) • xSlice K (φK u) + t • xSlice L (φL u))).toReal ≤
        sliceVol M (ψ u) :=
      ENNReal.toReal_mono hMslice_comp.measure_lt_top.ne (measure_mono hsub)
    have h3 := le_trans h1 h2
    calc J u ≤ sliceVol M (ψ u) * ψ' u := mul_le_mul_of_nonneg_right h3 (hψ'_pos u hu).le
      _ = ψ' u * sliceVol M (ψ u) := mul_comm _ _
  have hM_meas : MeasurableSet M := hM_comp.isClosed.measurableSet
  have hM_fin : volume M ≠ ⊤ := hM_comp.measure_lt_top.ne
  have hfM_int : Integrable (M.indicator (fun _ => (1 : ℝ))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_const (hs := hM_fin)).integrable_indicator hM_meas
  have hvolM_eq : (volume M).toReal = ∫ x : ℝ, sliceVol M x := by
    rw [← integral_indicator_one_eq_toReal hM_meas, Measure.volume_eq_prod, integral_prod _ hfM_int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have hslice : (fun y : Plane => M.indicator (fun _ => (1 : ℝ)) (x, y)) =
        (xSlice M x).indicator (fun _ => (1 : ℝ)) := by
      ext y; by_cases hy : (x, y) ∈ M <;> simp [xSlice, hy]
    rw [hslice, integral_indicator_one_eq_toReal (xSlice_isClosed hM_comp.isClosed x).measurableSet]
    rfl
  have hsvM_int : Integrable (sliceVol M) volume := by
    have h1 := hfM_int.integral_prod_left
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    have hslice : (fun y : Plane => M.indicator (fun _ => (1 : ℝ)) (x, y)) =
        (xSlice M x).indicator (fun _ => (1 : ℝ)) := by
      ext y; by_cases hy : (x, y) ∈ M <;> simp [xSlice, hy]
    rw [hslice, integral_indicator_one_eq_toReal (xSlice_isClosed hM_comp.isClosed x).measurableSet]
    rfl
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioo (0 : ℝ) 1) (f := ψ) (f' := ψ') measurableSet_Ioo
    (fun u hu => (hψ_deriv u hu).hasDerivWithinAt) hψ_mono.injOn (sliceVol M)
  have hint_img : IntegrableOn (fun u => |ψ' u| • sliceVol M (ψ u)) (Ioo (0 : ℝ) 1) volume :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u hu => (hψ_deriv u hu).hasDerivWithinAt) hψ_mono.injOn (sliceVol M)).mp
      hsvM_int.integrableOn
  have hJ_cont : ContinuousOn J (Ioo (0 : ℝ) 1) := by
    have hφK_cont : ContinuousOn φK (Ioo 0 1) := fun u hu => (hφK_deriv u hu).continuousAt.continuousWithinAt
    have hφL_cont : ContinuousOn φL (Ioo 0 1) := fun u hu => (hφL_deriv u hu).continuousAt.continuousWithinAt
    have hsvK_cont : ContinuousOn (fun u => sliceVol K (φK u)) (Ioo 0 1) :=
      (continuousOn_sliceVol hK_comp hK_conv hK_pos).comp hφK_cont
        (fun u hu => hφK_img ▸ ⟨u, hu, rfl⟩)
    have hsvL_cont : ContinuousOn (fun u => sliceVol L (φL u)) (Ioo 0 1) :=
      (continuousOn_sliceVol hL_comp hL_conv hL_pos).comp hφL_cont
        (fun u hu => hφL_img ▸ ⟨u, hu, rfl⟩)
    have h1 : ContinuousOn (fun u => ((1 - t) * Real.sqrt (sliceVol K (φK u)) +
        t * Real.sqrt (sliceVol L (φL u))) ^ 2) (Ioo 0 1) :=
      ((continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hsvK_cont)).add
        (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hsvL_cont))).pow 2
    have h2 : ContinuousOn ψ' (Ioo 0 1) :=
      (continuousOn_const.mul (hsvK_cont.inv₀ fun u hu => (hsv_posK u hu).ne')).add
        (continuousOn_const.mul (hsvL_cont.inv₀ fun u hu => (hsv_posL u hu).ne'))
    exact h1.mul h2
  have hJ_int : IntegrableOn J (Ioo (0 : ℝ) 1) volume := by
    refine Integrable.mono' hint_img (hJ_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (le_trans zero_le_one (hJ_ge_one u hu)),
      smul_eq_mul, abs_of_pos (hψ'_pos u hu)]
    exact hJ_le u hu
  have hle_1J : ∫ u in Ioo (0 : ℝ) 1, (1 : ℝ) ≤ ∫ u in Ioo (0 : ℝ) 1, J u :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hJ_int
      measurableSet_Ioo hJ_ge_one
  have hle_JM : ∫ u in Ioo (0 : ℝ) 1, J u ≤ ∫ u in Ioo (0 : ℝ) 1, |ψ' u| • sliceVol M (ψ u) := by
    refine setIntegral_mono_on hJ_int hint_img measurableSet_Ioo fun u hu => ?_
    rw [smul_eq_mul, abs_of_pos (hψ'_pos u hu)]
    exact hJ_le u hu
  have hle_M : ∫ x in ψ '' Ioo (0 : ℝ) 1, sliceVol M x ≤ ∫ x : ℝ, sliceVol M x :=
    setIntegral_le_integral hsvM_int (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hone : ∫ u in Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo]
    norm_num
  have hbm : 1 ≤ (volume M).toReal := by linarith
  refine ⟨hbm, fun hMeq => ?_⟩
  have hJ_int_eq : ∫ u in Ioo (0 : ℝ) 1, J u = 1 := by linarith
  have hJm1_zero : ∫ u in Ioo (0 : ℝ) 1, (J u - 1) = 0 := by
    rw [integral_sub hJ_int (integrableOn_const (hs := measure_Ioo_lt_top.ne)), hJ_int_eq, hone,
      sub_self]
  have hJm1_eq : ∀ u ∈ Ioo (0 : ℝ) 1, J u - 1 = 0 :=
    eq_zero_of_setIntegral_eq_zero_of_continuousOn_nonneg
      (hJ_cont.sub continuousOn_const) (fun u hu => sub_nonneg.mpr (hJ_ge_one u hu))
      (hJ_int.sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))) hJm1_zero
  have hsv_eq : ∀ u ∈ Ioo (0 : ℝ) 1, sliceVol K (φK u) = sliceVol L (φL u) := fun u hu =>
    bm_alg_3d_eq_iff (hsv_posK u hu) (hsv_posL u hu) ht0 ht1 (sub_eq_zero.mp (hJm1_eq u hu))
  have hdiff_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v => φL v - φK v) 0 u := fun u hu => by
    have h := (hφL_deriv u hu).sub (hφK_deriv u hu)
    rwa [hsv_eq u hu, sub_self] at h
  have hdiff_const : ∀ u ∈ Ioo (0 : ℝ) 1, φL u - φK u = φL (1 / 2) - φK (1 / 2) := fun u hu =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun v hv => (hdiff_deriv v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hdiff_deriv v hv).deriv) hu (by norm_num)
  let c : ℝ := φL (1 / 2) - φK (1 / 2)
  have hφL_eq : ∀ u ∈ Ioo (0 : ℝ) 1, φL u = φK u + c := fun u hu => by
    linarith [hdiff_const u hu]
  have hb_eq : sSup (Prod.fst '' L) = sSup (Prod.fst '' K) + c := by
    have htend1 : Tendsto φL (𝓝[<] 1) (𝓝 (sSup (Prod.fst '' K) + c)) := by
      have h1 : Tendsto (fun u => φK u + c) (𝓝[<] 1) (𝓝 (sSup (Prod.fst '' K) + c)) :=
        hφK_tend.add tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u hu
      exact (hφL_eq u hu).symm
    exact tendsto_nhds_unique hφL_tend htend1
  have hφK_int : IntegrableOn φK (Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn φK (Ioo (0 : ℝ) 1) := fun u hu =>
      (hφK_deriv u hu).continuousAt.continuousWithinAt
    let B : ℝ := max |sInf (Prod.fst '' K)| |sSup (Prod.fst '' K)|
    refine Integrable.mono' (integrableOn_const (C := B) (hs := measure_Ioo_lt_top.ne))
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hmem : φK u ∈ Ioo (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K)) :=
      hφK_img ▸ ⟨u, hu, rfl⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (sInf (Prod.fst '' K)), le_max_left |sInf (Prod.fst '' K)| |sSup (Prod.fst '' K)|, hmem.1]
    · linarith [le_abs_self (sSup (Prod.fst '' K)), le_max_right |sInf (Prod.fst '' K)| |sSup (Prod.fst '' K)|, hmem.2]
  have hcent_eq : ∫ z in L, z.1 = (∫ z in K, z.1) + c := by
    rw [hφL_cent, hφK_cent]
    have hcongr : ∫ u in Ioo (0 : ℝ) 1, φL u = ∫ u in Ioo (0 : ℝ) 1, (φK u + c) :=
      setIntegral_congr_fun measurableSet_Ioo hφL_eq
    rw [hcongr, integral_add hφK_int (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo]
    norm_num
  linarith

lemma bm_3d_space {K L : Set Space}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_vol : 0 < (volume K).toReal)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) (hL_vol : 0 < (volume L).toReal)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (volume K).toReal ^ (1 / 3 : ℝ) + t * (volume L).toReal ^ (1 / 3 : ℝ) ≤
      (volume ((1 - t) • K + t • L)).toReal ^ (1 / 3 : ℝ) := by
  have hKne : K.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, ENNReal.toReal_zero] at hK_vol; exact lt_irrefl 0 hK_vol
  have hLne : L.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, ENNReal.toReal_zero] at hL_vol; exact lt_irrefl 0 hL_vol
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp [add_zero_smul_eq hLne]
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp [zero_smul_add_eq hKne]
  set rK := (volume K).toReal ^ (1 / 3 : ℝ)
  set rL := (volume L).toReal ^ (1 / 3 : ℝ)
  have hrK : 0 < rK := Real.rpow_pos_of_pos hK_vol _
  have hrL : 0 < rL := Real.rpow_pos_of_pos hL_vol _
  have hrK3 : rK ^ 3 = (volume K).toReal := by
    dsimp [rK]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK_vol.le]
    norm_num
  have hrL3 : rL ^ 3 = (volume L).toReal := by
    dsimp [rL]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL_vol.le]
    norm_num
  let K0 : Set Space := rK⁻¹ • K
  let L0 : Set Space := rL⁻¹ • L
  have hK0_vol : (volume K0).toReal = 1 := by
    dsimp [K0]
    rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hrK.le),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      inv_pow, hrK3, inv_mul_cancel₀ hK_vol.ne']
  have hL0_vol : (volume L0).toReal = 1 := by
    dsimp [L0]
    rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hrL.le),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      inv_pow, hrL3, inv_mul_cancel₀ hL_vol.ne']
  let s : ℝ := t * rL / ((1 - t) * rK + t * rL)
  have hden : 0 < (1 - t) * rK + t * rL := by nlinarith
  have hs0 : 0 < s := div_pos (mul_pos ht0' hrL) hden
  have hs1 : s < 1 := (div_lt_one hden).mpr (by nlinarith)
  have h1ms : 1 - s = (1 - t) * rK / ((1 - t) * rK + t * rL) := by
    dsimp [s]; field_simp [hden.ne']; ring
  let u0 : Space := EuclideanSpace.single 0 1
  have hu0 : ‖u0‖ = 1 := by simp [u0]
  let eL : (ℝ × Plane) ≃ₗ[ℝ] Space :=
    (WithLp.linearEquiv 2 ℝ (ℝ × Plane)).symm.trans (frameEquiv u0 hu0).toLinearEquiv
  have heL_eq : ∀ p : ℝ × Plane, frameMap u0 hu0 p = eL p := fun _ => rfl
  let Kp : Set (ℝ × Plane) := frameMap u0 hu0 ⁻¹' K0
  let Lp : Set (ℝ × Plane) := frameMap u0 hu0 ⁻¹' L0
  have heL_cont : Continuous eL.symm := eL.symm.continuous_of_finiteDimensional
  have hKp_comp : IsCompact Kp := by
    have hpre : Kp = eL.symm '' K0 := by
      ext p; simp only [Kp, mem_preimage, mem_image, heL_eq]
      exact ⟨fun h => ⟨eL p, h, eL.symm_apply_apply p⟩, fun ⟨y, hy, hp⟩ => hp ▸ by simpa using hy⟩
    rw [hpre]
    exact (hK_comp.image (continuous_const_smul rK⁻¹)).image heL_cont
  have hLp_comp : IsCompact Lp := by
    have hpre : Lp = eL.symm '' L0 := by
      ext p; simp only [Lp, mem_preimage, mem_image, heL_eq]
      exact ⟨fun h => ⟨eL p, h, eL.symm_apply_apply p⟩, fun ⟨y, hy, hp⟩ => hp ▸ by simpa using hy⟩
    rw [hpre]
    exact (hL_comp.image (continuous_const_smul rL⁻¹)).image heL_cont
  have hKp_conv : Convex ℝ Kp := (hK_conv.smul rK⁻¹).linear_preimage eL.toLinearMap
  have hLp_conv : Convex ℝ Lp := (hL_conv.smul rL⁻¹).linear_preimage eL.toLinearMap
  have hKp_vol : (volume Kp).toReal = 1 := by
    dsimp [Kp]
    rw [(frameMap_measurePreserving u0 hu0).measure_preimage_equiv, hK0_vol]
  have hLp_vol : (volume Lp).toReal = 1 := by
    dsimp [Lp]
    rw [(frameMap_measurePreserving u0 hu0).measure_preimage_equiv, hL0_vol]
  have hbm := (bm_3d_prod_unit hKp_comp hKp_conv hKp_vol hLp_comp hLp_conv hLp_vol hs0 hs1).1
  have hcomb_pre : (1 - s) • Kp + s • Lp = frameMap u0 hu0 ⁻¹' ((1 - s) • K0 + s • L0) := by
    ext p
    simp only [mem_preimage, Set.mem_add, mem_smul_set, Kp, Lp, heL_eq]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨(1 - s) • eL a, ⟨eL a, ha, rfl⟩, s • eL b, ⟨eL b, hb, rfl⟩, by
        simp [map_add, map_smul]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩
      refine ⟨(1 - s) • eL.symm x, ⟨eL.symm x, by simpa using hx, rfl⟩,
        s • eL.symm y, ⟨eL.symm y, by simpa using hy, rfl⟩, ?_⟩
      apply eL.injective
      simpa [map_add, map_smul] using hxy
  have h1le : 1 ≤ (volume ((1 - s) • K0 + s • L0)).toReal := by
    rw [← (frameMap_measurePreserving u0 hu0).measure_preimage_equiv, ← hcomb_pre]
    exact hbm
  have hscale_eq : ((1 - t) * rK + t * rL) • ((1 - s) • K0 + s • L0) =
      (1 - t) • K + t • L := by
    ext x
    simp only [mem_smul_set, Set.mem_add, K0, L0]
    have hc1 : ((1 - t) * rK + t * rL) * ((1 - t) * rK / ((1 - t) * rK + t * rL)) * rK⁻¹ = 1 - t := by
      field_simp [hden.ne', hrK.ne']
    have hc2 : ((1 - t) * rK + t * rL) * (t * rL / ((1 - t) * rK + t * rL)) * rL⁻¹ = t := by
      field_simp [hden.ne', hrL.ne']
    constructor
    · rintro ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(1 - t) • a, ⟨a, ha, rfl⟩, t • b, ⟨b, hb, rfl⟩, ?_⟩
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1ms]
      dsimp [s]
      rw [hc1, hc2]
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨(1 - s) • (rK⁻¹ • a) + s • (rL⁻¹ • b),
        ⟨(1 - s) • (rK⁻¹ • a), ⟨rK⁻¹ • a, ⟨a, ha, rfl⟩, rfl⟩,
          s • (rL⁻¹ • b), ⟨rL⁻¹ • b, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1ms]
      dsimp [s]
      rw [hc1, hc2]
  have hpow : ((1 - t) * rK + t * rL) ^ 3 ≤ (volume ((1 - t) • K + t • L)).toReal := by
    rw [← hscale_eq, Measure.addHaar_smul_of_nonneg volume hden.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    nlinarith [pow_pos hden 3]
  have hle_rpow := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hcancel : (((1 - t) * rK + t * rL) ^ 3) ^ (1 / 3 : ℝ) = (1 - t) * rK + t * rL := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hden.le]
    norm_num
  linarith

lemma eq_of_support_eq {A B : Set Space} (hA_comp : IsCompact A) (hA_conv : Convex ℝ A)
    (hA_ne : A.Nonempty)
    (hB_comp : IsCompact B) (hB_conv : Convex ℝ B) (hB_ne : B.Nonempty)
    (hsup : ∀ e : Space, ‖e‖ = 1 → sSup ((inner ℝ e) '' A) = sSup ((inner ℝ e) '' B)) :
    A = B := by
  have hsub : ∀ X Y : Set Space, IsCompact X → Convex ℝ X → X.Nonempty →
      IsCompact Y → Y.Nonempty →
      (∀ e : Space, ‖e‖ = 1 → sSup ((inner ℝ e) '' Y) ≤ sSup ((inner ℝ e) '' X)) →
      Y ⊆ X := by
    intro X Y hX_comp hX_conv hX_ne hY_comp _ hle y hy
    by_contra hyX
    obtain ⟨f, r, hfy, hrx⟩ := geometric_hahn_banach_point_closed hX_conv hX_comp.isClosed hyX
    let v : Space := -((InnerProductSpace.toDual ℝ Space).symm f)
    have hv_eq : ∀ z : Space, -f z = inner ℝ v z := fun z => by
      dsimp [v]
      rw [inner_neg_left]
      change -f z = -((InnerProductSpace.toDual ℝ Space) ((InnerProductSpace.toDual ℝ Space).symm f) z)
      simp
    have hv_ne : v ≠ 0 := by
      intro h0
      obtain ⟨x₀, hx₀⟩ := hX_ne
      have h1 := hrx x₀ hx₀
      have h2 := hv_eq x₀
      have h3 := hv_eq y
      rw [h0, inner_zero_left] at h2 h3
      linarith
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let e : Space := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by
      dsimp [e]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    have hX_img_comp : IsCompact ((inner ℝ e) '' X) :=
      hX_comp.image (continuous_const.inner continuous_id)
    have hY_img_comp : IsCompact ((inner ℝ e) '' Y) :=
      hY_comp.image (continuous_const.inner continuous_id)
    obtain ⟨x₀, hx₀, hx₀_sup⟩ : ∃ x₀ ∈ X, inner ℝ e x₀ = sSup ((inner ℝ e) '' X) := by
      have hm := hX_img_comp.sSup_mem (hX_ne.image _)
      rcases hm with ⟨x₀, hx₀, hEq⟩
      exact ⟨x₀, hx₀, hEq⟩
    have h1 : inner ℝ v x₀ < inner ℝ v y := by
      rw [← hv_eq, ← hv_eq]
      linarith [hrx x₀ hx₀, hfy]
    have h2 : inner ℝ e x₀ < inner ℝ e y := by
      dsimp [e]
      rw [inner_smul_left, inner_smul_left, conj_trivial]
      exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr hvn)
    have h3 : inner ℝ e y ≤ sSup ((inner ℝ e) '' Y) :=
      le_csSup hY_img_comp.bddAbove ⟨y, hy, rfl⟩
    have h4 := hle e he
    linarith
  exact Subset.antisymm
    (hsub B A hB_comp hB_conv hB_ne hA_comp hA_ne fun e he => (hsup e he).le)
    (hsub A B hA_comp hA_conv hA_ne hB_comp hB_ne fun e he => (hsup e he).ge)

lemma bm_3d_space_eq {K L : Set Space}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_vol : 0 < (volume K).toReal)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) (hKL_vol : (volume K).toReal = (volume L).toReal)
    (hmid : (volume ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L)).toReal = (volume K).toReal) :
    ∃ c : Space, L = (fun x => c + x) '' K := by
  set r := (volume K).toReal ^ (1 / 3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hK_vol _
  have hr3 : r ^ 3 = (volume K).toReal := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hK_vol.le]; norm_num
  let K0 : Set Space := r⁻¹ • K
  let L0 : Set Space := r⁻¹ • L
  have hK0_comp : IsCompact K0 := hK_comp.image (continuous_const_smul r⁻¹)
  have hL0_comp : IsCompact L0 := hL_comp.image (continuous_const_smul r⁻¹)
  have hK0_conv : Convex ℝ K0 := hK_conv.smul r⁻¹
  have hL0_conv : Convex ℝ L0 := hL_conv.smul r⁻¹
  have hK0_vol : (volume K0).toReal = 1 := by
    dsimp [K0]
    rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr.le),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      inv_pow, hr3, inv_mul_cancel₀ hK_vol.ne']
  have hL0_vol : (volume L0).toReal = 1 := by
    dsimp [L0]
    rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr.le),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      inv_pow, hr3, ← hKL_vol, inv_mul_cancel₀ hK_vol.ne']
  have hmid0_eq : (1 - (1 / 2 : ℝ)) • K0 + (1 / 2 : ℝ) • L0 =
      r⁻¹ • ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L) := by
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf]
    ext x
    simp only [Set.mem_add, mem_smul_set, K0, L0]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b,
        ⟨(1 / 2 : ℝ) • a, ⟨a, ha, rfl⟩, (1 / 2 : ℝ) • b, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
      simp only [smul_add, smul_smul]
      rw [mul_comm r⁻¹ (1 / 2)]
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(1 / 2 : ℝ) • (r⁻¹ • a), ⟨r⁻¹ • a, ⟨a, ha, rfl⟩, rfl⟩,
        (1 / 2 : ℝ) • (r⁻¹ • b), ⟨r⁻¹ • b, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
      simp only [smul_add, smul_smul]
      rw [mul_comm r⁻¹ (1 / 2)]
  have hmid0_vol : (volume ((1 - (1 / 2 : ℝ)) • K0 + (1 / 2 : ℝ) • L0)).toReal = 1 := by
    rw [hmid0_eq, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr.le),
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      hmid, inv_pow, hr3, inv_mul_cancel₀ hK_vol.ne']
  let c0 : Space := (∫ x in L0, x) - (∫ x in K0, x)
  have hK0_ne : K0.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, ENNReal.toReal_zero] at hK0_vol; norm_num at hK0_vol
  have hL0_ne : L0.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty, ENNReal.toReal_zero] at hL0_vol; norm_num at hL0_vol
  have hsup_eq : ∀ e : Space, ‖e‖ = 1 →
      sSup ((inner ℝ e) '' ((fun x => c0 + x) '' K0)) = sSup ((inner ℝ e) '' L0) := by
    intro e he
    let eL : (ℝ × Plane) ≃ₗ[ℝ] Space :=
      (WithLp.linearEquiv 2 ℝ (ℝ × Plane)).symm.trans (frameEquiv e he).toLinearEquiv
    have heL_eq : ∀ p : ℝ × Plane, frameMap e he p = eL p := fun _ => rfl
    let Kp : Set (ℝ × Plane) := frameMap e he ⁻¹' K0
    let Lp : Set (ℝ × Plane) := frameMap e he ⁻¹' L0
    have heL_cont : Continuous eL.symm := eL.symm.continuous_of_finiteDimensional
    have hKp_comp : IsCompact Kp := by
      have hpre : Kp = eL.symm '' K0 := by
        ext p; simp only [Kp, mem_preimage, mem_image, heL_eq]
        exact ⟨fun h => ⟨eL p, h, eL.symm_apply_apply p⟩, fun ⟨y, hy, hp⟩ => hp ▸ by simpa using hy⟩
      rw [hpre]; exact hK0_comp.image heL_cont
    have hLp_comp : IsCompact Lp := by
      have hpre : Lp = eL.symm '' L0 := by
        ext p; simp only [Lp, mem_preimage, mem_image, heL_eq]
        exact ⟨fun h => ⟨eL p, h, eL.symm_apply_apply p⟩, fun ⟨y, hy, hp⟩ => hp ▸ by simpa using hy⟩
      rw [hpre]; exact hL0_comp.image heL_cont
    have hKp_conv : Convex ℝ Kp := hK0_conv.linear_preimage eL.toLinearMap
    have hLp_conv : Convex ℝ Lp := hL0_conv.linear_preimage eL.toLinearMap
    have hKp_vol : (volume Kp).toReal = 1 := by
      dsimp [Kp]; rw [(frameMap_measurePreserving e he).measure_preimage_equiv, hK0_vol]
    have hLp_vol : (volume Lp).toReal = 1 := by
      dsimp [Lp]; rw [(frameMap_measurePreserving e he).measure_preimage_equiv, hL0_vol]
    have hcomb_pre : (1 - (1 / 2 : ℝ)) • Kp + (1 / 2 : ℝ) • Lp =
        frameMap e he ⁻¹' ((1 - (1 / 2 : ℝ)) • K0 + (1 / 2 : ℝ) • L0) := by
      ext p
      simp only [mem_preimage, Set.mem_add, mem_smul_set, Kp, Lp, heL_eq]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨(1 - 1 / 2 : ℝ) • eL a, ⟨eL a, ha, rfl⟩, (1 / 2 : ℝ) • eL b, ⟨eL b, hb, rfl⟩, by
          simp [map_add, map_smul]⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩
        refine ⟨(1 - 1 / 2 : ℝ) • eL.symm x, ⟨eL.symm x, by simpa using hx, rfl⟩,
          (1 / 2 : ℝ) • eL.symm y, ⟨eL.symm y, by simpa using hy, rfl⟩, ?_⟩
        apply eL.injective
        simpa [map_add, map_smul] using hxy
    have hmid_p : (volume ((1 - (1 / 2 : ℝ)) • Kp + (1 / 2 : ℝ) • Lp)).toReal = 1 := by
      rw [hcomb_pre, (frameMap_measurePreserving e he).measure_preimage_equiv, hmid0_vol]
    have heq_sup := (bm_3d_prod_unit hKp_comp hKp_conv hKp_vol hLp_comp hLp_conv hLp_vol
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).2 hmid_p
    have hproj_eq : ∀ S : Set Space, Prod.fst '' (frameMap e he ⁻¹' S) = (inner ℝ e) '' S := by
      intro S
      ext s
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨frameMap e he p, hp, inner_u_frameMap e he p⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨(frameMap e he).symm x, by simpa using hx, ?_⟩
        have := inner_u_frameMap e he ((frameMap e he).symm x)
        simpa using this.symm
    have hint_eq : ∀ S : Set Space, IsCompact S →
        ∫ z in frameMap e he ⁻¹' S, z.1 = inner ℝ e (∫ x in S, x) := by
      intro S hS_comp
      have hmp := frameMap_measurePreserving e he
      have h1 : ∫ x in S, inner ℝ e x = ∫ z in frameMap e he ⁻¹' S, inner ℝ e (frameMap e he z) := by
        rw [← hmp.map_eq, (frameMap e he).measurableEmbedding.setIntegral_map]
      have h2 : ∫ z in frameMap e he ⁻¹' S, inner ℝ e (frameMap e he z) =
          ∫ z in frameMap e he ⁻¹' S, z.1 :=
        setIntegral_congr_fun ((frameMap e he).measurable hS_comp.isClosed.measurableSet)
          fun z _ => inner_u_frameMap e he z
      have h3 : ∫ x in S, inner ℝ e x = inner ℝ e (∫ x in S, x) := by
        have hint : IntegrableOn (fun x : Space => x) S volume :=
          continuous_id.continuousOn.integrableOn_compact hS_comp
        simpa using (innerSL ℝ e).integral_comp_comm hint
      linarith
    rw [hproj_eq K0, hproj_eq L0, hint_eq K0 hK0_comp, hint_eq L0 hL0_comp, ← inner_sub_right] at heq_sup
    have htrans_img : (inner ℝ e) '' ((fun x => c0 + x) '' K0) =
        (fun s => s + inner ℝ e c0) '' ((inner ℝ e) '' K0) := by
      ext s
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨inner ℝ e x, ⟨x, hx, rfl⟩, by rw [inner_add_right]; ring⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨c0 + x, ⟨x, hx, rfl⟩, by rw [inner_add_right]; ring⟩
    have hK0_img_comp : IsCompact ((inner ℝ e) '' K0) :=
      hK0_comp.image (continuous_const.inner continuous_id)
    have hsup_shift : sSup ((fun s => s + inner ℝ e c0) '' ((inner ℝ e) '' K0)) =
        sSup ((inner ℝ e) '' K0) + inner ℝ e c0 := by
      apply le_antisymm
      · refine csSup_le ((hK0_ne.image _).image _) ?_
        rintro _ ⟨s, hs, rfl⟩
        linarith [le_csSup hK0_img_comp.bddAbove hs]
      · have hmem := hK0_img_comp.sSup_mem (hK0_ne.image _)
        have hbdd : BddAbove ((fun s => s + inner ℝ e c0) '' ((inner ℝ e) '' K0)) :=
          (hK0_img_comp.image (continuous_id.add continuous_const)).bddAbove
        exact le_csSup hbdd ⟨sSup ((inner ℝ e) '' K0), hmem, rfl⟩
    rw [htrans_img, hsup_shift]
    exact heq_sup.symm
  have hK0'_eq_L0 : (fun x => c0 + x) '' K0 = L0 :=
    eq_of_support_eq (hK0_comp.image (continuous_const.add continuous_id))
      (hK0_conv.translate c0) (hK0_ne.image _) hL0_comp hL0_conv hL0_ne hsup_eq
  refine ⟨r • c0, ?_⟩
  ext y
  constructor
  · intro hy
    have hy0 : r⁻¹ • y ∈ L0 := ⟨y, hy, rfl⟩
    rw [← hK0'_eq_L0] at hy0
    rcases hy0 with ⟨_, ⟨x, hx, rfl⟩, hEq⟩
    refine ⟨x, hx, ?_⟩
    have h1 := congrArg (fun z : Space => r • z) hEq
    simp only [smul_add, smul_inv_smul₀ hr.ne'] at h1
    exact h1
  · rintro ⟨x, hx, rfl⟩
    have hmem : c0 + r⁻¹ • x ∈ (fun z => c0 + z) '' K0 := ⟨r⁻¹ • x, ⟨x, hx, rfl⟩, rfl⟩
    rw [hK0'_eq_L0] at hmem
    rcases hmem with ⟨z, hz, hEq⟩
    have h1 := congrArg (fun w : Space => r • w) hEq
    simp only [smul_add, smul_inv_smul₀ hr.ne'] at h1
    dsimp only
    rwa [← h1]

lemma strict_inner_of_mem_interior_poly {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    {h : Fin k → ℝ} {x₀ : Space} (hx₀ : x₀ ∈ interior (poly u h)) :
    ∀ i : Fin k, inner ℝ (u i) x₀ < h i := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  intro i
  have hmem : x₀ + (r / 2) • u i ∈ poly u h := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu i, mul_one,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hi : inner ℝ (u i) (x₀ + (r / 2) • u i) ≤ h i := by
    simpa [poly] using mem_iInter.mp hmem i
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu i] at hi
  linarith

lemma polyVol_le_of_same_facetArea2 {k : ℕ} {u : Fin k → Space} (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u)
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x : Space, ∃ i : Fin k, δ * ‖x‖ ≤ inner ℝ (u i) x)
    {A h₁ h₂ : Fin k → ℝ} (hh₁ : ∀ i, 0 < h₁ i) (hh₂ : ∀ i, 0 < h₂ i)
    (hf₁ : ∀ i, facetArea2 u hu h₁ i = A i) (hf₂ : ∀ i, facetArea2 u hu h₂ i = A i) :
    polyVol u h₁ ≤ polyVol u h₂ := by
  have hv₁ : 0 < polyVol u h₁ := polyVol_pos_of_pos hu hδ hb hh₁
  have hv₂ : 0 < polyVol u h₂ := polyVol_pos_of_pos hu hδ hb hh₂
  let g : ℝ → ℝ := fun t => (polyVol u (fun i => h₁ i + t * (h₂ i - h₁ i))) ^ (1 / 3 : ℝ)
  have hg0 : g 0 = (polyVol u h₁) ^ (1 / 3 : ℝ) := by simp [g]
  have hd_lin := hasDerivAt_polyVol_dir hu hinj hδ hb hh₁ (fun i => h₂ i - h₁ i)
  have hd_rpow : HasDerivAt (fun x : ℝ => x ^ (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * (polyVol u h₁) ^ ((1 / 3 : ℝ) - 1)) (polyVol u h₁) :=
    Real.hasDerivAt_rpow_const (Or.inl hv₁.ne')
  have hd_g : HasDerivAt g
      (((1 / 3 : ℝ) * (polyVol u h₁) ^ ((1 / 3 : ℝ) - 1)) *
        (∑ i : Fin k, (h₂ i - h₁ i) * facetArea2 u hu h₁ i)) 0 := by
    have hcomp := HasDerivAt.comp (0 : ℝ)
      (by simpa [zero_mul, add_zero] using hd_rpow) hd_lin
    simpa [g, Function.comp_def] using hcomp
  have hsum_diff : (∑ i : Fin k, (h₂ i - h₁ i) * facetArea2 u hu h₁ i) =
      3 * (polyVol u h₂ - polyVol u h₁) := by
    have he1 := three_mul_polyVol_eq_sum_facetArea2 hu hinj hδ hb hh₁
    have he2 := three_mul_polyVol_eq_sum_facetArea2 hu hinj hδ hb hh₂
    simp_rw [hf₁] at he1 ⊢
    simp_rw [hf₂] at he2
    have hsub : (∑ i : Fin k, (h₂ i - h₁ i) * A i) =
        (∑ i : Fin k, h₂ i * A i) - (∑ i : Fin k, h₁ i * A i) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hsl : Tendsto (fun t : ℝ => t⁻¹ * (g t - g 0)) (𝓝[>] 0)
      (𝓝 ((polyVol u h₁) ^ ((1 / 3 : ℝ) - 1) * (polyVol u h₂ - polyVol u h₁))) := by
    have h1 := hd_g.tendsto_slope_zero_right
    simp only [zero_add, smul_eq_mul, hsum_diff] at h1
    have hval : (1 / 3 : ℝ) * (polyVol u h₁) ^ ((1 / 3 : ℝ) - 1) *
        (3 * (polyVol u h₂ - polyVol u h₁)) =
        (polyVol u h₁) ^ ((1 / 3 : ℝ) - 1) * (polyVol u h₂ - polyVol u h₁) := by ring
    rwa [hval] at h1
  have hlow : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (polyVol u h₂) ^ (1 / 3 : ℝ) - (polyVol u h₁) ^ (1 / 3 : ℝ) ≤ t⁻¹ * (g t - g 0) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hsub := poly_convex_comb_subset u h₁ h₂ ht.1.le ht.2.le
    have hfun : (fun i => (1 - t) * h₁ i + t * h₂ i) = (fun i => h₁ i + t * (h₂ i - h₁ i)) := by
      ext i; ring
    rw [hfun] at hsub
    have hvol_le : (volume ((1 - t) • poly u h₁ + t • poly u h₂)).toReal ≤
        polyVol u (fun i => h₁ i + t * (h₂ i - h₁ i)) :=
      ENNReal.toReal_mono (poly_isCompact hδ hb _).measure_lt_top.ne (measure_mono hsub)
    have hbm := bm_3d_space (poly_isCompact hδ hb h₁) (poly_convex u h₁) hv₁
      (poly_isCompact hδ hb h₂) (poly_convex u h₂) hv₂ ht.1.le ht.2.le
    have hrpow_le : (volume ((1 - t) • poly u h₁ + t • poly u h₂)).toReal ^ (1 / 3 : ℝ) ≤ g t :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_le (by norm_num)
    have hineq : (1 - t) * (polyVol u h₁) ^ (1 / 3 : ℝ) + t * (polyVol u h₂) ^ (1 / 3 : ℝ) ≤ g t :=
      le_trans hbm hrpow_le
    rw [hg0]
    have h1 : t * ((polyVol u h₂) ^ (1 / 3 : ℝ) - (polyVol u h₁) ^ (1 / 3 : ℝ)) ≤
        g t - (polyVol u h₁) ^ (1 / 3 : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr ht.1).le
    rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at h2
  have hlim_le : (polyVol u h₂) ^ (1 / 3 : ℝ) - (polyVol u h₁) ^ (1 / 3 : ℝ) ≤
      (polyVol u h₁) ^ ((1 / 3 : ℝ) - 1) * (polyVol u h₂ - polyVol u h₁) :=
    ge_of_tendsto hsl hlow
  set a := (polyVol u h₁) ^ (1 / 3 : ℝ)
  set b := (polyVol u h₂) ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hv₁ _
  have hb' : 0 < b := Real.rpow_pos_of_pos hv₂ _
  have ha3 : a ^ 3 = polyVol u h₁ := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hv₁.le]; norm_num
  have hb3 : b ^ 3 = polyVol u h₂ := by
    dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hv₂.le]; norm_num
  have ha_inv2 : (polyVol u h₁) ^ ((1 / 3 : ℝ) - 1) = (a ^ 2)⁻¹ := by
    have h1 : (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) := by norm_num
    rw [h1, Real.rpow_neg hv₁.le]
    congr 1
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv₁.le]
    norm_num
  rw [ha_inv2, ← ha3, ← hb3] at hlim_le
  have hmul := mul_le_mul_of_nonneg_left hlim_le (sq_pos_of_pos ha).le
  rw [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos ha).ne', one_mul] at hmul
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < b * (a - b) * (a + b) := mul_pos (mul_pos hb' (sub_pos.mpr hlt)) (add_pos ha hb')
    nlinarith
  rw [← ha3, ← hb3]
  exact pow_le_pow_left₀ ha.le hab 3

lemma convex_smul_add_mid {P Q : Set Space} (hP : Convex ℝ P) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : 2 * s ≤ 1) :
    (1 - 2 * s) • P + (2 * s) • ((1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q) ⊆
      (1 - s) • P + s • Q := by
  rintro x ⟨_, ⟨p₁, hp₁, rfl⟩, _, ⟨_, ⟨_, ⟨p₂, hp₂, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have h1ms : 0 < 1 - s := by linarith
  let p : Space := ((1 - 2 * s) / (1 - s)) • p₁ + (s / (1 - s)) • p₂
  have hp : p ∈ P :=
    hP hp₁ hp₂ (div_nonneg (by linarith) h1ms.le) (div_nonneg hs0 h1ms.le)
      (by field_simp [h1ms.ne']; ring)
  refine ⟨(1 - s) • p, ⟨p, hp, rfl⟩, s • q, ⟨q, hq, rfl⟩, ?_⟩
  dsimp [p]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  have hc1 : (1 - s) * ((1 - 2 * s) / (1 - s)) = 1 - 2 * s := by field_simp [h1ms.ne']
  have hc2 : (1 - s) * (s / (1 - s)) = s := by field_simp [h1ms.ne']
  have hc3 : 2 * s * (1 / 2 : ℝ) = s := by ring
  rw [hc1, hc2, hc3]
  abel

theorem euc_minkowski_uniqueness {k : ℕ} (u : Fin k → Space) (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u) (hspan : Submodule.span ℝ (Set.range u) = ⊤)
    (A : Fin k → ℝ) (hA : ∀ i, 0 < A i) (hAsum : (∑ i, A i • u i) = 0)
    {P Q : Set Space} (hP : EucRealizes u hu A P) (hQ : EucRealizes u hu A Q) :
    ∃ t : Space, Q = (fun x => t + x) '' P := by
  obtain ⟨δ, hδ, hb⟩ := exists_pos_inner_bound u hspan A hA hAsum
  rcases hP with ⟨_, ⟨xP, hxP⟩, hP, rfl, hPf⟩
  rcases hQ with ⟨_, ⟨xQ, hxQ⟩, hQ, rfl, hQf⟩
  have hxP_strict := strict_inner_of_mem_interior_poly hu hxP
  have hxQ_strict := strict_inner_of_mem_interior_poly hu hxQ
  let hP' : Fin k → ℝ := fun i => hP i - inner ℝ (u i) xP
  let hQ' : Fin k → ℝ := fun i => hQ i - inner ℝ (u i) xQ
  have hhP' : ∀ i, 0 < hP' i := fun i => sub_pos.mpr (hxP_strict i)
  have hhQ' : ∀ i, 0 < hQ' i := fun i => sub_pos.mpr (hxQ_strict i)
  have hfP' : ∀ i, facetArea2 u hu hP' i = A i := fun i => by
    rw [facetArea2_translate]; exact hPf i
  have hfQ' : ∀ i, facetArea2 u hu hQ' i = A i := fun i => by
    rw [facetArea2_translate]; exact hQf i
  have hvol_eq : polyVol u hP' = polyVol u hQ' :=
    le_antisymm
      (polyVol_le_of_same_facetArea2 hu hinj hδ hb hhP' hhQ' hfP' hfQ')
      (polyVol_le_of_same_facetArea2 hu hinj hδ hb hhQ' hhP' hfQ' hfP')
  have hvP' : 0 < polyVol u hP' := polyVol_pos_of_pos hu hδ hb hhP'
  let M : Set Space := (1 / 2 : ℝ) • poly u hP' + (1 / 2 : ℝ) • poly u hQ'
  have hM_comp : IsCompact M := by
    have h1 := compact_convex_comb_isCompact (poly_isCompact hδ hb hP') (poly_isCompact hδ hb hQ') (1 / 2)
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rwa [h2] at h1
  have hM_conv : Convex ℝ M := by
    have h1 := compact_convex_comb_convex (poly_convex u hP') (poly_convex u hQ') (1 / 2)
    have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rwa [h2] at h1
  have hbm_mid : (polyVol u hP') ^ (1 / 3 : ℝ) ≤ (volume M).toReal ^ (1 / 3 : ℝ) := by
    have hvQ' : 0 < (volume (poly u hQ')).toReal := by
      change 0 < polyVol u hQ'; rw [← hvol_eq]; exact hvP'
    have h1 := bm_3d_space (poly_isCompact hδ hb hP') (poly_convex u hP') hvP'
      (poly_isCompact hδ hb hQ') (poly_convex u hQ') hvQ'
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at h1
    change (1 / 2 : ℝ) * (polyVol u hP') ^ (1 / 3 : ℝ) +
        (1 / 2 : ℝ) * (polyVol u hQ') ^ (1 / 3 : ℝ) ≤ (volume M).toReal ^ (1 / 3 : ℝ) at h1
    rw [← hvol_eq] at h1
    linarith
  have hM_vol_pos : 0 < (volume M).toReal := by
    by_contra hle
    push Not at hle
    have h0 : (volume M).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    rw [h0, Real.zero_rpow (by norm_num)] at hbm_mid
    linarith [Real.rpow_pos_of_pos hvP' (1 / 3 : ℝ)]
  let g : ℝ → ℝ := fun s => (polyVol u (fun i => hP' i + s * (hQ' i - hP' i))) ^ (1 / 3 : ℝ)
  have hg0 : g 0 = (polyVol u hP') ^ (1 / 3 : ℝ) := by simp [g]
  have hd_g0 : HasDerivAt g 0 0 := by
    have hd_lin := hasDerivAt_polyVol_dir hu hinj hδ hb hhP' (fun i => hQ' i - hP' i)
    have hd_rpow : HasDerivAt (fun x : ℝ => x ^ (1 / 3 : ℝ))
        ((1 / 3 : ℝ) * (polyVol u hP') ^ ((1 / 3 : ℝ) - 1)) (polyVol u hP') :=
      Real.hasDerivAt_rpow_const (Or.inl hvP'.ne')
    have hcomp := HasDerivAt.comp (0 : ℝ)
      (by simpa [zero_mul, add_zero] using hd_rpow) hd_lin
    have hsum0 : (∑ i : Fin k, (hQ' i - hP' i) * facetArea2 u hu hP' i) = 0 := by
      have he1 := three_mul_polyVol_eq_sum_facetArea2 hu hinj hδ hb hhP'
      have he2 := three_mul_polyVol_eq_sum_facetArea2 hu hinj hδ hb hhQ'
      simp_rw [hfP'] at he1 ⊢
      simp_rw [hfQ'] at he2
      have hsub : (∑ i : Fin k, (hQ' i - hP' i) * A i) =
          (∑ i : Fin k, hQ' i * A i) - (∑ i : Fin k, hP' i * A i) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith
    rw [hsum0, mul_zero] at hcomp
    simpa [g, Function.comp_def] using hcomp
  have hsl0 : Tendsto (fun s : ℝ => s⁻¹ * (g s - g 0)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_add, smul_eq_mul] using hd_g0.tendsto_slope_zero_right
  have hupper : ∀ᶠ s : ℝ in 𝓝[>] 0,
      2 * ((volume M).toReal ^ (1 / 3 : ℝ) - (polyVol u hP') ^ (1 / 3 : ℝ)) ≤
        s⁻¹ * (g s - g 0) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have hs1 : s ≤ 1 := by linarith [hs.2]
    have h2s0 : 0 ≤ 2 * s := by linarith [hs.1]
    have h2s1 : 2 * s ≤ 1 := by linarith [hs.2]
    have hsub1 : (1 - 2 * s) • poly u hP' + (2 * s) • M ⊆
        (1 - s) • poly u hP' + s • poly u hQ' :=
      convex_smul_add_mid (poly_convex u hP') hs.1.le h2s1
    have hsub2 := poly_convex_comb_subset u hP' hQ' hs.1.le hs1
    have hfun : (fun i => (1 - s) * hP' i + s * hQ' i) = (fun i => hP' i + s * (hQ' i - hP' i)) := by
      ext i; ring
    rw [hfun] at hsub2
    have hvol_le : (volume ((1 - 2 * s) • poly u hP' + (2 * s) • M)).toReal ≤
        polyVol u (fun i => hP' i + s * (hQ' i - hP' i)) :=
      ENNReal.toReal_mono (poly_isCompact hδ hb _).measure_lt_top.ne (measure_mono (hsub1.trans hsub2))
    have hbm := bm_3d_space (poly_isCompact hδ hb hP') (poly_convex u hP') hvP'
      hM_comp hM_conv hM_vol_pos h2s0 h2s1
    have hrpow_le : (volume ((1 - 2 * s) • poly u hP' + (2 * s) • M)).toReal ^ (1 / 3 : ℝ) ≤ g s :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_le (by norm_num)
    have hineq : (1 - 2 * s) * (polyVol u hP') ^ (1 / 3 : ℝ) +
        (2 * s) * (volume M).toReal ^ (1 / 3 : ℝ) ≤ g s := le_trans hbm hrpow_le
    rw [hg0]
    have h1 : s * (2 * ((volume M).toReal ^ (1 / 3 : ℝ) - (polyVol u hP') ^ (1 / 3 : ℝ))) ≤
        g s - (polyVol u hP') ^ (1 / 3 : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hs.1).le
    rwa [← mul_assoc, inv_mul_cancel₀ hs.1.ne', one_mul] at h2
  have hmid_le : (volume M).toReal ^ (1 / 3 : ℝ) ≤ (polyVol u hP') ^ (1 / 3 : ℝ) := by
    have h0 := ge_of_tendsto hsl0 hupper
    linarith
  have hmid_rpow_eq : (volume M).toReal ^ (1 / 3 : ℝ) = (polyVol u hP') ^ (1 / 3 : ℝ) :=
    le_antisymm hmid_le hbm_mid
  have hmid_eq : (volume M).toReal = polyVol u hP' := by
    have h1 := congrArg (fun z : ℝ => z ^ 3) hmid_rpow_eq
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hM_vol_pos.le,
      ← Real.rpow_mul hvP'.le] at h1
    simpa using h1
  obtain ⟨c, hc⟩ := bm_3d_space_eq (poly_isCompact hδ hb hP') (poly_convex u hP') hvP'
    (poly_isCompact hδ hb hQ') (poly_convex u hQ') hvol_eq hmid_eq
  have hP'_eq : poly u hP' = (fun x => -xP + x) '' poly u hP := by
    rw [poly_image_add]
    congr 1; ext i; dsimp [hP']; rw [inner_neg_right]; ring
  have hQ'_eq : poly u hQ' = (fun x => -xQ + x) '' poly u hQ := by
    rw [poly_image_add]
    congr 1; ext i; dsimp [hQ']; rw [inner_neg_right]; ring
  refine ⟨xQ + c - xP, ?_⟩
  ext y
  constructor
  · intro hy
    have hy' : -xQ + y ∈ poly u hQ' := hQ'_eq ▸ ⟨y, hy, rfl⟩
    rw [hc, hP'_eq] at hy'
    rcases hy' with ⟨_, ⟨x, hx, rfl⟩, hEq⟩
    refine ⟨x, hx, ?_⟩
    have h1 := congrArg (fun z : Space => xQ + z) hEq
    dsimp only at h1
    abel_nf at h1 ⊢
    exact h1
  · rintro ⟨x, hx, rfl⟩
    have hx' : c + (-xP + x) ∈ poly u hQ' := by
      rw [hc, hP'_eq]
      exact ⟨-xP + x, ⟨x, hx, rfl⟩, rfl⟩
    rw [hQ'_eq] at hx'
    rcases hx' with ⟨z, hz, hEq⟩
    have h1 : z = xQ + c - xP + x := by
      have h2 := congrArg (fun w : Space => xQ + w) hEq
      dsimp only at h2
      abel_nf at h2 ⊢
      exact h2
    dsimp only
    rwa [← h1]

theorem lorentz_minkowski_main : type_of% @OMA.S_mo_514288.main := by
  intro k n w hinj hspan hunit _ _ hw hsum
  obtain ⟨hu_inj, hu_span, hu_norm, hA_pos, hA_sum⟩ :=
    lorentz_data_to_euc n w hinj hspan hunit hw hsum
  let u : Fin k → Space := fun i => ‖n i‖⁻¹ • eta (n i)
  let A : Fin k → ℝ := fun i => w i * ‖n i‖
  obtain ⟨P, hP⟩ := euc_minkowski_existence u hu_norm hu_inj hu_span A hA_pos hA_sum
  refine ⟨P, (realizes_iff_eucRealizes n w hunit hu_norm P).mpr hP, fun Q hQ => ?_⟩
  have hQe : EucRealizes u hu_norm A Q :=
    (realizes_iff_eucRealizes n w hunit hu_norm Q).mp hQ
  obtain ⟨t, ht⟩ := euc_minkowski_uniqueness u hu_norm hu_inj hu_span A hA_pos hA_sum hP hQe
  exact ⟨LinearEquiv.refl ℝ Space, t, fun _ _ => rfl, ht⟩


end OMA.P_mo_514288

theorem OMA.solution : type_of% @OMA.S_mo_514288.main :=
  OMA.P_mo_514288.lorentz_minkowski_main
