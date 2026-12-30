import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H1_R2_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis leaf proof (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Bend ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open Filter Set
open scoped Topology
structure Bend where
  I : Type
  [fin : Fintype I]
  center : I → ℝ
  slope : I → ℝ
  intercept : I → ℝ
  main : I
noncomputable instance _inst_bend_fin (b : Bend) : Fintype b.I := b.fin
namespace Bend
variable (b : Bend)
instance : Nonempty b.I := ⟨b.main⟩
def piece (θ : b.I → ℝ) (i : b.I) (s : ℝ) : ℝ :=
  b.slope i * s + (b.intercept i + θ i)
structure Valid (d u ρ η : ℝ) (θ : b.I → ℝ) : Prop where
  center_mem (i) : b.center i ∈ Icc d u
  slope_mem (i) : b.slope i ∈ Ioo 0 η
  intercept_mem (i) : b.intercept i + θ i ∈ Ioo 0 η
  top (i) (hi : i ≠ b.main) :
    b.intercept i + θ i < b.intercept b.main + θ b.main
  close (i) {s} (hs : s ∈ Icc d u)
    (hmax : ∀ j, b.piece θ j s ≤ b.piece θ i s) :
    |Real.log s - Real.log (b.center i)| ≤ ρ
private lemma tangent_close {κ δ x y s v e e' : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ)
    (hnear : dist s x < δ / 2)
    (he : e' - e < κ * δ ^ 2 / 2)
    (h : κ * (2 * x) * s + (κ * (v - x ^ 2) + e) ≤
      κ * (2 * y) * s + (κ * (v - y ^ 2) + e')) :
    dist s y < δ := by
  rw [Real.dist_eq] at hnear ⊢
  have h₁ : (s - x) ^ 2 < (δ / 2) ^ 2 := sq_lt_sq.mpr (lt_of_lt_of_le hnear (le_abs_self _))
  rw [← abs_of_pos hδ, ← sq_lt_sq]
  apply lt_of_mul_lt_mul_left _ hκ.le
  linarith [mul_lt_mul_of_pos_left h₁ hκ, mul_nonneg hκ.le (sq_nonneg δ)]
lemma exists_valid {d u ρ η : ℝ}
    (hd : 0 < d) (hu : d ≤ u) (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ b : Bend, ∀ᶠ θ in 𝓝 0, b.Valid d u ρ η θ := by
  have hc : IsCompact (Icc d u) := isCompact_Icc
  have hcl : ContinuousOn Real.log (Icc d u) :=
    continuousOn_id.log fun _ hx => (hd.trans_le hx.1).ne'
  obtain ⟨δ, hδ, hlog⟩ :=
    Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hcl) _ hρ
  obtain ⟨t, ht, htfin, ht'⟩ := hc.finite_cover_balls (half_pos hδ)
  let T := insert d t
  have htT : T ⊆ Icc d u := insert_subset_iff.mpr ⟨left_mem_Icc.mpr hu, ht⟩
  let := (htfin.insert d).fintype
  let v := u ^ 2 + 1
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨κ, hκ, hκ'⟩ := exists_between (div_pos hη hv)
  have hκη := (lt_div_iff₀ hv).mp hκ'
  let b : Bend := {
    I := T
    center := fun i => i.val
    slope := fun i => κ * (2 * i.val)
    intercept := fun i => κ * (v - i.val ^ 2)
    main := ⟨d, mem_insert _ _⟩ }
  have hc' (i : b.I) : b.center i ∈ Icc d u := htT i.property
  have hp (i : b.I) : 0 < b.center i := hd.trans_le (hc' i).1
  have hs (i : b.I) : b.slope i ∈ Ioo 0 η := by
    change κ * (2 * b.center i) ∈ _
    refine ⟨mul_pos hκ (by have := hp i; positivity),
      (mul_le_mul_of_nonneg_left ?_ hκ.le).trans_lt hκη⟩
    dsimp only [v]
    linarith [(hc' i).2, sq_nonneg (u - 1)]
  have cont (i : b.I) :
      ContinuousAt (fun θ : b.I → ℝ => b.intercept i + θ i) 0 :=
    continuousAt_const.add (continuous_apply i).continuousAt
  have ei : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i, b.intercept i + θ i ∈ Ioo 0 η := by
    rw [eventually_all]
    intro i
    apply (cont i).eventually
    apply isOpen_Ioo.mem_nhds
    simp only [Pi.zero_apply, add_zero]
    change κ * (v - b.center i ^ 2) ∈ _
    refine ⟨mul_pos hκ (sub_pos.mpr <|
      (pow_le_pow_left₀ (hp i).le (hc' i).2 2).trans_lt (lt_add_one _)),
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hκ.le).trans_lt hκη⟩
  have et : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i, i ≠ b.main →
      b.intercept i + θ i < b.intercept b.main + θ b.main := by
    simp only [eventually_all]
    intro i hi
    apply (cont i).eventually_lt (cont b.main)
    have hci : d < b.center i := (hc' i).1.lt_of_ne (fun he => hi (Subtype.ext he.symm))
    simp only [Pi.zero_apply, add_zero]
    change κ * (v - b.center i ^ 2) < κ * (v - d ^ 2)
    gcongr
  have eδ : ∀ᶠ θ : b.I → ℝ in 𝓝 0, ∀ i j, θ i - θ j < κ * δ ^ 2 / 2 := by
    simp only [eventually_all]
    intro i j
    apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
    simp only [Pi.zero_apply, sub_self]
    positivity
  refine ⟨b, ?_⟩
  filter_upwards [ei, et, eδ] with θ he ht₀ heδ
  refine ⟨hc', hs, he, ht₀, ?_⟩
  intro i s hsi hm
  obtain ⟨x, hx, hnear⟩ := mem_iUnion₂.mp (ht' hsi)
  let j : b.I := ⟨x, mem_insert_of_mem _ hx⟩
  rw [← Real.dist_eq]
  exact (hlog s hsi _ (hc' i)
    (tangent_close hκ hδ hnear (heδ i j) (hm j))).le
def value (θ : b.I → ℝ) (s : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => b.piece θ i s
lemma piece_le_value (θ) (i) (s) : b.piece θ i s ≤ b.value θ s :=
  Finset.le_sup' (fun j => b.piece θ j s) (Finset.mem_univ i)
lemma exists_active (θ) (s) : ∃ i, b.value θ s = b.piece θ i s := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => b.piece θ i s)
  exact ⟨i, hi⟩
variable {b} {θ φ : b.I → ℝ}
lemma value_loss {s : ℝ} {i : b.I} (hi : b.value θ s = b.piece θ i s) :
    b.value θ s - b.value φ s ≤ θ i - φ i := by
  rw [hi]
  calc
    _ ≤ _ := sub_le_sub_left (b.piece_le_value φ i s) _
    _ = _ := by unfold piece; ring
lemma Valid.value_mem {d u ρ η s : ℝ} (h : b.Valid d u ρ η θ) (hs : 0 ≤ s) :
    b.value θ s ∈ Ioo 0 (η * (s + 1)) := by
  obtain ⟨i, hi⟩ := b.exists_active θ s
  rw [hi, mul_add, mul_one]
  exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (h.slope_mem i).1.le hs) (h.intercept_mem i).1,
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (h.slope_mem i).2.le hs)
      (h.intercept_mem i).2⟩
end Bend
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Variation ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open Filter MeasureTheory Set
open scoped NNReal Topology
variable {ι : Type}
structure Lowering (Ω : Set (ι → ℝ)) (B : (ι → ℝ) → ℝ) (C : (ι → ℝ) → ℝ → ℝ) : Prop where
  mono : MonotoneOn B Ω
  convex (x) (hx : x ∈ Ω) : ConvexOn ℝ (Ici 0) (C x)
  agrees {x y} {t : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) (ht : 0 ≤ t)
    (hxy : ∀ i, y i = x i - t) : C x t = B y
variable {Ω : Set (ι → ℝ)} {B : (ι → ℝ) → ℝ} {C : (ι → ℝ) → ℝ → ℝ}
section
variable [Fintype ι]
private lemma entry_le_norm (x : ι → ℝ) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
private lemma lipschitz (h : Lowering Ω B C) {r : ℝ} (hr : 0 < r)
    (hΩ : {x | ‖x‖ ≤ 4 * r} ⊆ Ω) :
    ∃ K, LipschitzOnWith K B (Metric.ball 0 r) := by
  let hi : ι → ℝ := fun _ => 4 * r
  let lo : ι → ℝ := fun _ => -(4 * r)
  have hn : 0 ≤ 4 * r := by positivity
  have hhi : hi ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun _ =>
    (by simp only [hi, Real.norm_eq_abs, abs_of_nonneg hn, le_refl]))
  have hlo : lo ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun _ =>
    (by simp only [lo, Real.norm_eq_abs, abs_neg, abs_of_nonneg hn, le_refl]))
  have hdiff : 0 ≤ B hi - B lo :=
    sub_nonneg.mpr (h.mono hlo hhi fun _ => neg_le_self hn)
  let K : ℝ≥0 := ⟨(B hi - B lo) / r, div_nonneg hdiff hr.le⟩
  have key (x y : ι → ℝ) (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
      B x - B y ≤ K * dist x y := by
    by_cases e : x = y
    · simp [e]
    let t := dist x y
    have ht : 0 < t := dist_pos.mpr e
    have ht' : t ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
    have hx' : x ∈ Ω := hΩ (show ‖x‖ ≤ _ by linarith)
    have hy' : y ∈ Ω := hΩ (show ‖y‖ ≤ _ by linarith)
    let z := fun i => x i + r
    let w := fun i => x i - t
    have hz : z ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun i => by
      rw [Real.norm_eq_abs]; dsimp only [z]
      obtain ⟨_, _⟩ := abs_le.mp (entry_le_norm x i)
      rw [abs_le]; constructor <;> linarith)
    have hw : w ∈ Ω := hΩ ((pi_norm_le_iff_of_nonneg hn).mpr fun i => by
      rw [Real.norm_eq_abs]; dsimp only [w]
      obtain ⟨_, _⟩ := abs_le.mp (entry_le_norm x i)
      rw [abs_le]; constructor <;> linarith)
    have hrt : 0 ≤ r + t := (add_pos hr ht).le
    have hs := (h.convex _ hz).slope_mono_adjacent
      self_mem_Ici (mem_Ici.mpr hrt) hr (lt_add_of_pos_right _ ht)
    rw [h.agrees hz hz le_rfl (by simp), h.agrees hz hx' hr.le (by simp [z]),
      h.agrees hz hw hrt (by intro; dsimp [w, z]; ring),
      sub_zero, add_sub_cancel_left] at hs
    have hwy := h.mono hw hy' fun i => by
      apply sub_le_iff_le_add'.mpr
      rw [← sub_le_iff_le_add]
      simpa only [Pi.sub_apply, t, dist_eq_norm] using le_of_abs_le (entry_le_norm (x - y) i)
    apply (sub_le_sub_left hwy _).trans
    apply (div_le_iff₀ ht).mp
    rw [← neg_sub, neg_div]
    apply (neg_le_neg hs).trans
    rw [← neg_div, neg_sub]
    refine div_le_div_of_nonneg_right (sub_le_sub (h.mono hz hhi ?_) (h.mono hlo hx' ?_)) hr.le
    · intro i; unfold z hi
      linarith [le_of_abs_le (entry_le_norm x i)]
    · intro i; unfold lo
      linarith [(abs_le.mp (entry_le_norm x i)).1]
  refine ⟨K, .of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx hy
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨key x y hx hy, by rw [dist_comm]; exact key y x hy hx⟩
end
variable [Finite ι]
private lemma differentiable (h : Lowering Ω B C) (hΩ : Ω ∈ 𝓝 0) :
    ∃ x : ι → ℝ, Ω ∈ 𝓝 x ∧ DifferentiableAt ℝ B x := by
  let := Fintype.ofFinite ι
  obtain ⟨s, hs, hsΩ⟩ := Metric.mem_nhds_iff.mp hΩ
  let r := s / 5
  have hr : 0 < r := by unfold r; positivity
  have sub : {x | ‖x‖ ≤ 4 * r} ⊆ Ω := by
    apply subset_trans _ hsΩ
    intro x (hx : ‖x‖ ≤ _)
    rw [Metric.mem_ball, dist_zero_right]
    unfold r at hx
    linarith
  have sub' : Metric.ball 0 r ⊆ Ω := by
    apply subset_trans _ sub
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hx.le.trans (by linarith)
  obtain ⟨_, hLip⟩ := lipschitz h hr sub
  let μ : Measure (ι → ℝ) := volume
  have pos := Metric.isOpen_ball.measure_pos μ
    ⟨(0 : ι → ℝ), Metric.mem_ball_self hr⟩
  by_contra hno
  apply pos.ne'
  refine measure_mono_null ?_ (ae_iff.mp <|
    hLip.ae_differentiableWithinAt_of_mem (μ := μ))
  intro x hx he
  have hn := Metric.isOpen_ball.mem_nhds hx
  exact hno ⟨x, mem_of_superset hn sub', (he hx).differentiableAt hn⟩
private lemma deriv_le {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0)
    (h0 : f 0 = g 0) (hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ g t) :
    f' ≤ g' := by
  apply le_of_tendsto_of_tendsto (hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
    (hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [hle, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [slope_def_field, slope_def_field, h0, sub_zero]
  gcongr
private lemma deriv_cost {x : ι → ℝ} {D : (ι → ℝ) →L[ℝ] ℝ}
    (hD : HasFDerivAt B D x) (a : ι → ℝ) :
    HasDerivAt (fun t : ℝ => B (x - t • a)) (-D a) 0 := by
  let := Fintype.ofFinite ι
  have ha := ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_sub x
  have hh : HasFDerivAt B D (x - (0 : ℝ) • a) := by simpa using hD
  simpa only [one_smul, map_neg] using! hh.comp_hasDerivAt 0 ha
omit [Finite ι] in
private lemma nearby {x : ι → ℝ} (hx : Ω ∈ 𝓝 x) (a : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), x - t • a ∈ Ω := by
  have hc : ContinuousAt (fun t : ℝ => x - t • a) 0 := by fun_prop
  exact hc.eventually (by simpa using hx)
section
variable {x : ι → ℝ} {D : (ι → ℝ) →L[ℝ] ℝ}
private lemma derivative_mono (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x)
    (hD : HasFDerivAt B D x) : Monotone D := by
  intro a b hab
  apply neg_le_neg_iff.mp
  apply deriv_le (deriv_cost hD b) (deriv_cost hD a) (by simp)
  filter_upwards [(nearby hx b).filter_mono nhdsWithin_le_nhds,
    (nearby hx a).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hb ha (ht : 0 < t)
  exact h.mono hb ha (fun i => sub_le_sub_left
    (mul_le_mul_of_nonneg_left (hab i) ht.le) _)
private lemma cost_le_peak_mul (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x)
    (hD : HasFDerivAt B D x)
    {peak : ℝ} (hp : 0 < peak) :
    B x - C x peak ≤ peak * D 1 := by
  have hx' := mem_of_mem_nhds hx
  have h0 := h.agrees hx' hx' le_rfl (by simp)
  have hd : HasDerivWithinAt (C x) (-D 1) (Ici 0) 0 := by
    apply (deriv_cost hD 1).hasDerivWithinAt.congr_of_eventuallyEq _ (by simpa)
    filter_upwards [(nearby hx 1).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t hy ht using h.agrees hx' hy ht (by simp)
  have hs := (h.convex _ hx').le_slope_of_hasDerivWithinAt self_mem_Ici hp.le hp hd
  rw [slope_def_field, h0, sub_zero, le_div_iff₀ hp] at hs
  linarith
variable {V : Type}
private lemma derivative_bound
    (h : Lowering Ω B C) (hx : Ω ∈ 𝓝 x) (hD : HasFDerivAt B D x)
    {fee U M : ℝ} (hf : 0 ≤ fee)
    {s : Finset V} {w : V → ℝ} (hw : ∑ v ∈ s, w v = M) (hm : 0 < M)
    {a : V → ι → ℝ}
    (hPF : ∀ᶠ c in 𝓝[>] (0 : ℝ),
      M * C x (c / M * fee) ≤ ∑ v ∈ s, w v * B (x - c • a v) + c * U) :
    D (∑ v ∈ s, w v • a v) ≤ fee * D 1 + U := by
  let b : ι → ℝ := (fee / M) • 1
  have hf₁ := (deriv_cost hD b).const_mul M
  have hf₂ : HasDerivAt (fun t : ℝ => ∑ v ∈ s, w v * B (x - t • a v) + t * U)
      (∑ v ∈ s, w v * (-D (a v)) + 1 * U) 0 := by
    refine HasDerivAt.add ?_ ((hasDerivAt_id' _).mul_const U)
    exact HasDerivAt.fun_sum fun v _ => (deriv_cost hD (a v)).const_mul _
  have hd := deriv_le hf₁ hf₂ (by simp [← Finset.sum_mul, hw]) (by
    filter_upwards [hPF, (nearby hx b).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with c hc hy (hc0 : 0 < c)
    rw [h.agrees (mem_of_mem_nhds hx) hy (by positivity) (by intro; simp [b]; ring)] at hc
    exact hc)
  have he : M * -D b = -(fee * D 1) := by
    dsimp only [b]
    rw [map_smul, smul_eq_mul]
    field_simp
  rw [he] at hd
  simp_rw [mul_neg, Finset.sum_neg_distrib, one_mul] at hd
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  linarith
end
theorem penalty_bound {V : Type} {peak fee surplus U b base M : ℝ}
    (h : Lowering Ω B C) (hΩ : Ω ∈ 𝓝 0)
    (hp : 0 < peak) (hz : ∀ x ∈ Ω, C x peak ≤ base)
    (hb : ∀ x ∈ Ω, b ≤ B x)
    (hf : 0 ≤ fee) (hs : 0 ≤ surplus)
    {s : Finset V} {w : V → ℝ} (hw : ∑ v ∈ s, w v = M) (hm : 0 < M)
    {a : V → ι → ℝ}
    (hgain : ∀ i, fee + surplus ≤ ∑ v ∈ s, w v * a v i)
    (hPF : ∀ x, Ω ∈ 𝓝 x → ∀ᶠ c in 𝓝[>] (0 : ℝ),
      M * C x (c / M * fee) ≤ ∑ v ∈ s, w v * B (x - c • a v) + c * U) :
    surplus * (b - base) ≤ peak * U := by
  obtain ⟨x, hx, D, hD⟩ := differentiable h hΩ
  have hx' := mem_of_mem_nhds hx
  have c₁ := (sub_le_sub (hb x hx') (hz x hx')).trans (cost_le_peak_mul h hx hD hp)
  have c₂ := derivative_bound h hx hD hf hw hm (hPF x hx)
  have c₃ : D ((fee + surplus) • 1) ≤ _ :=
    (derivative_mono h hx hD (by intro i; simpa [Finset.sum_apply] using hgain i)).trans c₂
  rw [map_smul, smul_eq_mul, add_mul, add_le_add_iff_left] at c₃
  calc
    _ ≤ surplus * (peak * D 1) := by gcongr
    _ = peak * (surplus * D 1) := mul_left_comm ..
    _ ≤ _ := by gcongr
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Perturb ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open Filter Set
open scoped Topology
structure Perturb (t : Tent) (d u peak ρ ε : ℝ) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  center : I → ℝ
  center_mem (i) : center i ∈ Icc d u
  tent : (I → ℝ) → Tent
  region : Set (I → ℝ)
  region_mem : region ∈ 𝓝 0
  anchor {θ} (h : θ ∈ region) (s) (hs : 0 < t.W s) : t.W s ≤ (tent θ).W s
  cut {θ} (h : θ ∈ region) : (tent θ).ValidCut d
  bound {θ} (h : θ ∈ region) (s) : (tent θ).W s ≤ peak
  loss {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (s) :
    ∃ i, (tent θ).W s - (tent φ).W s ≤ θ i - φ i ∧
      (0 < (tent θ).W s → s ∈ Icc d u ∧ |Real.log s - Real.log (center i)| ≤ ρ ∧
        (tent θ).W s ≤ t.W s + ε)
noncomputable instance _inst_perturb_fin {t : Tent} {d u peak ρ ε : ℝ} (p : Perturb t d u peak ρ ε) : Fintype p.I := p.fin
noncomputable instance _inst_perturb_ne {t : Tent} {d u peak ρ ε : ℝ} (p : Perturb t d u peak ρ ε) : Nonempty p.I := p.ne
variable {t : Tent} {d u peak ρ ε : ℝ}
lemma Perturb.shift (P : Perturb t d u peak ρ ε)
    {θ φ} (h : θ ∈ P.region) (h' : φ ∈ P.region)
    {r : ℝ} (hr : 0 ≤ r) (hshift : ∀ i, φ i = θ i - r) (s) :
    ((P.tent θ).lower r).W s = (P.tent φ).W s := by
  obtain ⟨i, hi, _⟩ := P.loss h h' s
  obtain ⟨j, hj, _⟩ := P.loss h' h s
  rw [Tent.W_lower, max_eq_left hr]
  linarith [hshift i, hshift j]
lemma Perturb.mono (P : Perturb t d u peak ρ ε)
    {θ φ} (h : θ ∈ P.region) (h' : φ ∈ P.region) (hle : θ ≤ φ) (s) :
    (P.tent θ).W s ≤ (P.tent φ).W s := by
  obtain ⟨i, hi, _⟩ := P.loss h h' s
  exact sub_nonpos.mp (hi.trans (sub_nonpos.mpr (hle i)))
private lemma realize {η : ℝ} {b : Bend} {θ}
    (h : b.Valid d u ρ η θ)
    (hhead : ∀ i, (t.head i).b + η ≤ 0)
    (htail : ∀ j, (t.branch j).a + η ≤ 0) :
    ∃ t' : Tent, ∀ s,
      t'.f s = t.f s + b.value θ s ∧
      t'.g s = t.g s + b.value θ s ∧
      t'.W s = t.W s + b.value θ s := by
  classical
  let lift (l : Line) (i : b.I) : Line :=
    ⟨l.a + b.slope i, l.b + (b.intercept i + θ i)⟩
  have heval (l : Line) (i) (s) : lift l i s = l s + b.piece θ i s := by
    simp only [lift, Line.apply, Bend.piece]
    ring
  have neg (j) (i) : (lift (t.branch j) i).a < 0 :=
    (add_lt_add_right (h.slope_mem i).2 _).trans_le (htail j)
  have lt (l : Line) (i) (hl : l.b < t.row.b) : (lift l i).b < (lift t.row b.main).b := by
    apply add_lt_add_of_lt_of_le hl
    rcases eq_or_ne i b.main with rfl | hi
    · exact le_rfl
    · exact (h.top i hi).le
  let t' : Tent := {
    I := t.I × b.I
    J := {j : Option t.J × b.I // j ≠ (none, b.main)}
    head := fun ⟨i, k⟩ => lift (t.head i) k
    row := lift t.row b.main
    side := fun ⟨⟨j, k⟩, _⟩ => lift (t.branch j) k
    head_pos := fun ⟨i, k⟩ => add_pos (t.head_pos i) (h.slope_mem k).1
    row_neg := neg none _
    side_neg := fun ⟨⟨_, _⟩, _⟩ => neg _ _
    head_neg := fun ⟨i, k⟩ =>
      (add_lt_add_right (h.intercept_mem k).2 _).trans_le (hhead i)
    head_lt := fun ⟨i, k⟩ => lt _ k (t.head_lt i)
    side_lt := by
      rintro ⟨⟨j, k⟩, hne⟩
      cases j with
      | none =>
        exact add_lt_add_right (h.top _ (fun he => hne (Prod.ext rfl he))) _
      | some j => exact lt _ k (t.side_lt j)
  }
  refine ⟨t', fun s => ?_⟩
  obtain ⟨k, hk⟩ := b.exists_active θ s
  have upper (l : Line) (j) (v) (hl : l s ≤ v) : lift l j s ≤ v + b.value θ s :=
    (heval _ _ _).trans_le (add_le_add hl (b.piece_le_value _ _ _))
  have hf : t'.f s = _ := le_antisymm
    (t'.f_le.mpr fun ⟨i, _⟩ => upper _ _ _ (t.head_le s i)) (by
      rw [hk, ← le_sub_iff_add_le]
      refine t.f_le.mpr fun i => ?_
      rw [le_sub_iff_add_le, ← heval]
      exact t'.head_le s (i, k))
  have hg : t'.g s = _ := le_antisymm
    (t'.g_le.mpr ⟨upper _ _ _ (t.row_le s), fun ⟨⟨j, k⟩, _⟩ =>
      upper (t.branch j) k _ (Finset.le_sup' (fun j => t.branch j s) (Finset.mem_univ j))⟩)
    (by
      rw [hk, ← le_sub_iff_add_le]
      apply Finset.sup'_le
      intro j _
      rw [le_sub_iff_add_le, ← heval]
      by_cases e : (j, k) = (none, b.main)
      · cases e; exact t'.row_le _
      exact t'.side_le s ⟨(j, k), e⟩)
  exact ⟨hf, hg, by simp [Tent.W, hf, hg, min_add_add_right]⟩
theorem perturb (hp : 0 < peak) (hρ : 0 < ρ) (hε : 0 < ε)
    (h : t.Window d u peak) :
    Nonempty (Perturb t d u peak ρ ε) := by
  obtain ⟨s₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.lt.le)
    t.continuous_W.continuousOn
  have eh : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i, (t.head i).b + η ≤ 0 := by
    rw [eventually_all]
    intro i
    simp only [← le_neg_add_iff_add_le]
    exact ge_mem_nhds (by simpa using t.head_neg i)
  have et : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ j, (t.branch j).a + η ≤ 0 := by
    rw [eventually_all]
    intro j
    have : (t.branch j).a < 0 := by
      cases j with
      | none => exact t.row_neg
      | some j => exact t.side_neg j
    simp only [← le_neg_add_iff_add_le]
    exact ge_mem_nhds (by simpa)
  have small (r : ℝ) (hr : 0 < r) :
      ∀ᶠ η in 𝓝 (0 : ℝ), η * (u + 1) ≤ r := by
    have hc : ContinuousAt (fun η => η * (u + 1)) 0 := by fun_prop
    exact hc.eventually (ge_mem_nhds (by simpa))
  have all := eh.and (et.and <| (small _ hε).and <|
    (small _ (neg_pos.mpr h.f_neg)).and <| (small _ (neg_pos.mpr h.g_neg)).and <|
    small _ (sub_pos.mpr (h.bound s₀)))
  have pos : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η, (hη : 0 < η), hh, ht, hsmall, hf, hg, hb⟩ :=
    (pos.and
      (all.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  obtain ⟨b, he⟩ := Bend.exists_valid h.pos h.lt.le hρ hη
  let region := {θ | b.Valid d u ρ η θ}
  have : Nonempty Tent := ⟨t⟩
  choose! tent eq using fun (θ) (hv : b.Valid d u ρ η θ) => realize hv hh ht
  have small' {θ} (hv : θ ∈ region) {s} (hs : s ∈ Icc d u) :
      b.value θ s < η * (u + 1) :=
    (Bend.Valid.value_mem hv (h.pos.le.trans hs.1)).2.trans_le
      (mul_le_mul_of_nonneg_left (by gcongr; exact hs.2) hη.le)
  have cut {θ} (hv : θ ∈ region) : (tent θ).ValidCut d := by
    refine ⟨h.pos, ?_⟩
    rw [(eq θ hv d).1, (eq θ hv d).2.1]
    refine ⟨?_, by gcongr; exact h.f_lt.le⟩
    linarith only [small' hv (left_mem_Icc.mpr h.lt.le), hf]
  have loc {θ} (hv : θ ∈ region) {s} (hs : 0 < (tent θ).W s) : s ∈ Icc d u := by
    constructor
    · by_contra! hlt
      exact hs.not_ge ((cut hv).nonpos hlt.le)
    · have hgu : (tent θ).g u ≤ 0 := by
        rw [(eq θ hv u).2.1]
        linarith only [hg, small' hv (right_mem_Icc.mpr h.lt.le)]
      by_contra! hlt
      exact hs.not_ge ((min_le_right _ _).trans (((tent θ).g_anti hlt.le).trans hgu))
  refine ⟨{
    I := b.I
    center := b.center
    center_mem := (mem_of_mem_nhds he).center_mem
    tent := tent
    region := region
    region_mem := he
    anchor := ?_
    cut := cut
    bound := ?_
    loss := ?_
  }⟩
  · intro θ hv s hs
    have hs' : 0 ≤ s := by
      by_contra! hlt
      exact hs.not_ge ((min_le_left _ _).trans ((t.f_mono hlt.le).trans t.f_neg.le))
    rw [(eq θ hv s).2.2]
    exact le_add_of_nonneg_right (Bend.Valid.value_mem hv hs').1.le
  · intro θ hv s
    rcases le_or_gt ((tent θ).W s) 0 with hs | hs
    · exact hs.trans hp.le
    rw [(eq θ hv s).2.2]
    have : t.W s ≤ t.W s₀ := hmax (loc hv hs)
    linarith only [this, hb, small' hv (loc hv hs)]
  · intro θ φ hv hv' s
    obtain ⟨i, hi⟩ := b.exists_active θ s
    refine ⟨i, ?_, fun hs => ⟨loc hv hs, Bend.Valid.close hv i (loc hv hs) ?_, ?_⟩⟩
    · rw [(eq θ hv s).2.2, (eq φ hv' s).2.2, add_sub_add_left_eq_sub]
      exact Bend.value_loss hi
    · rw [← hi]; exact fun j => b.piece_le_value θ j s
    · rw [(eq θ hv s).2.2]
      exact add_le_add_right ((small' hv (loc hv hs)).le.trans hsmall) _
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Ulim ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Filter Topology Set
variable {I X : Type} [TopologicalSpace X]
def ulim (U : Ultrafilter I) (S : I → Set X) : Set X :=
  {x | ∃ᶠ p in (U : Filter I) ×ˢ 𝓝 x, p.2 ∈ S p.1}
namespace ulim
variable {U : Ultrafilter I} {S : I → Set X} {x : X}
lemma isClosed (U : Ultrafilter I) (S : I → Set X) : IsClosed (ulim U S) := by
  refine isClosed_iff_frequently.mpr ?_
  intro x hx h
  obtain ⟨D, hD, V, hV, h⟩ := mem_prod_iff.mp h
  obtain ⟨y, hy, hyV⟩ := (hx.and_eventually (eventually_eventually_nhds.mpr hV)).exists
  exact hy (mem_prod_iff.mpr ⟨D, hD, V, hyV, h⟩)
lemma of_witness {J : Type} {V : Filter J} [NeBot V] {i : J → I} {y : J → X}
    (hi : Tendsto i V U) (hy : Tendsto y V (𝓝 x))
    (h : ∀ᶠ j in V, y j ∈ S (i j)) : x ∈ ulim U S := by
  intro bad
  exact h.frequently ((hi.prodMk hy).eventually bad)
lemma witness (hx : x ∈ ulim U S) :
    ∃ (J : Type) (V : Ultrafilter J) (i : J → I) (y : J → X),
      Tendsto i V U ∧ Tendsto y V (𝓝 x) ∧ ∀ᶠ j in V, y j ∈ S (i j) := by
  have := frequently_iff_neBot.mp hx
  obtain ⟨h₁, h₂⟩ := le_inf_iff.mp (@Ultrafilter.of_le _ _ this)
  exact ⟨_, _, _, _, tendsto_fst.mono_left h₁, tendsto_snd.mono_left h₁,
    le_principal_iff.mp h₂⟩
lemma mono {T : I → Set X} (h : ∀ᶠ i in U, S i ⊆ T i) :
    ulim U S ⊆ ulim U T := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  exact of_witness hi hy ((hi.eventually h).mp (he.mono fun _ hmem hsub => hsub hmem))
lemma union (U : Ultrafilter I) (S T : I → Set X) :
    ulim U (fun i => S i ∪ T i) = ulim U S ∪ ulim U T :=
  Set.ext fun _ => frequently_or_distrib
lemma subset_closed {C : Set X} (hc : IsClosed C) (h : ∀ᶠ i in U, S i ⊆ C) :
    ulim U S ⊆ C := by
  intro x hx
  obtain ⟨J, V, i, y, hi, hy, he⟩ := witness hx
  apply hc.mem_of_tendsto hy
  filter_upwards [hi.eventually h, he] with j hj hj' using hj hj'
lemma empty (h : ∀ᶠ i in U, S i = ∅) : ulim U S = ∅ :=
  subset_empty_iff.mp (subset_closed isClosed_empty (h.mono fun _ hi => hi.subset))
end ulim
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient ===
section
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]
@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]
theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m
@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m
theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p
theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p
theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]
theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m
theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m
theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p
theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm ===
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R : Type*}
def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
section Radius
variable (r : σ → ℝ≥0)
lemma radiusWeight_nonneg (d : σ →₀ ℕ) : 0 ≤ radiusWeight r d := by
  unfold radiusWeight Finsupp.prod
  positivity
@[simp]
lemma radiusWeight_one (d : σ →₀ ℕ) : radiusWeight 1 d = 1 := by
  simp [radiusWeight]
@[simp]
lemma radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]
lemma radiusWeight_add (d e : σ →₀ ℕ) :
    radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
@[simp]
lemma radiusWeight_single (i : σ) (n : ℕ) :
    radiusWeight r (Finsupp.single i n) = (r i : ℝ) ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..
end Radius
lemma map_sum_le_sum {A B F ι : Type*} [AddCommMonoid A] [AddCommMonoid B] [PartialOrder B]
    [IsOrderedAddMonoid B] [FunLike F A B] [ZeroHomClass F A B] [SubadditiveHomClass F A B]
    (v : F) (s : Finset ι) (f : ι → A) :
    v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) :=
  s.le_sum_of_subadditive v (map_zero v).le (map_add_le_add v) f
section Weighted
variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)
namespace L1Aux
def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
  toFun p := ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d
  map_zero' := by simp
  neg' p := by simp [map_neg_eq_map]
  add_le' p q := by
    classical
    let s := p.support ∪ q.support
    have extSum (f : MvPolynomial σ R) (h : f.support ⊆ s) :
        ∑ d ∈ f.support, v (coeff d f) * radiusWeight r d =
        ∑ d ∈ s, v (coeff d f) * radiusWeight r d := by
      refine Finset.sum_subset h fun d _ hd => ?_
      simp [not_not.mp (mt mem_support_iff.mpr hd)]
    rw [extSum _ support_add, extSum p Finset.subset_union_left,
      extSum q Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [coeff_add_apply, ← add_mul]
    exact mul_le_mul_of_nonneg_right (map_add_le_add v _ _) (radiusWeight_nonneg ..)
lemma monomial_eq (d : σ →₀ ℕ) (a : R) :
    addNorm v r (monomial d a) = v a * radiusWeight r d := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  change ∑ e ∈ _, _ = _
  simp [support_monomial, ha]
lemma mul_le (p q : MvPolynomial σ R) :
    addNorm v r (p * q) ≤ addNorm v r p * addNorm v r q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  change _ ≤ (∑ d ∈ p.support, v (coeff d p) * radiusWeight r d) *
    (∑ e ∈ q.support, v (coeff e q) * radiusWeight r e)
  rw [Finset.sum_mul]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [MvPolynomial.monomial_mul, monomial_eq, mul_mul_mul_comm (v _), ← radiusWeight_add]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul v _ _) (radiusWeight_nonneg ..)
end L1Aux
def l1 : RingSeminorm (MvPolynomial σ R) where
  __ := L1Aux.addNorm v r
  mul_le' := L1Aux.mul_le v r
lemma l1_apply (p : MvPolynomial σ R) :
    l1 v r p = ∑ d ∈ p.support, v (coeff d p) * radiusWeight r d := rfl
lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]
lemma l1_apply_one (p : MvPolynomial σ R) : l1 v 1 p = ∑ d ∈ p.support, v (coeff d p) := by
  simp [l1_apply]
lemma coeff_weight_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) * radiusWeight r d ≤ l1 v r p := by
  by_cases h : coeff d p = 0
  · simp [h]
  rw [l1_apply]
  exact Finset.single_le_sum
    (fun e _ => mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg r e)) (mem_support_iff.mpr h)
lemma coeff_le_l1 (d : σ →₀ ℕ) (p : MvPolynomial σ R) :
    v (coeff d p) ≤ l1 v 1 p := by
  simpa using coeff_weight_le_l1 v 1 d p
@[simp]
lemma l1_monomial (d : σ →₀ ℕ) (a : R) :
    l1 v r (monomial d a) = v a * radiusWeight r d :=
  L1Aux.monomial_eq ..
@[simp]
lemma l1_C (a : R) : l1 v r (C a) = v a := by
  change l1 v r (monomial 0 a) = _
  simp only [l1_monomial, radiusWeight_zero, mul_one]
@[simp]
lemma l1_one : l1 v r 1 = v 1 := l1_C ..
@[simp]
lemma l1_X (i : σ) : l1 v r (X i) = v 1 * r i := by
  change l1 v r (monomial (Finsupp.single i 1) 1) = _
  rw [l1_monomial, radiusWeight_single, pow_one]
end Weighted
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [SeminormedCommRing R] : SeminormedCommRing (MvPolynomial σ R) where
  __ := (l1 (SeminormedRing.toRingSeminorm R) 1).toSeminormedRing
  __ := (inferInstance : CommRing (MvPolynomial σ R))
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ R : Type*} [SeminormedCommRing R]
lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl
lemma norm_eq_sum (p : MvPolynomial σ R) : ‖p‖ = ∑ d ∈ p.support, ‖coeff d p‖ :=
  l1_apply_one (SeminormedRing.toRingSeminorm R) p
lemma norm_eq_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : ‖p‖ = ∑ d ∈ s, ‖coeff d p‖ := by
  rw [norm_eq_l1, l1_apply_of_support_subset _ _ h]
  simp
lemma norm_coeff_le (d : σ →₀ ℕ) (p : MvPolynomial σ R) : ‖coeff d p‖ ≤ ‖p‖ :=
  coeff_le_l1 (SeminormedRing.toRingSeminorm R) d p
@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]
@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a
@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one
end MvPolynomial
namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
variable {σ R : Type*}
scoped instance [NormedCommRing R] : NormedCommRing (MvPolynomial σ R) where
  __ := (inferInstance : SeminormedCommRing (MvPolynomial σ R))
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq_norm] at h
    apply sub_eq_zero.mp
    ext d
    rw [coeff_zero]
    exact norm_eq_zero.mp ((norm_coeff_le d (p - q)).trans_eq h |>.antisymm (norm_nonneg _))
variable [SeminormedCommRing R]
scoped instance [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one
scoped instance {S : Type*} [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (MvPolynomial σ R) := .of_norm_smul_le fun c p => by
  rw [norm_eq_sum_of_support_subset support_smul, MvPolynomial.norm_eq_sum p, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [coeff_smul_apply]
  exact norm_smul_le ..
scoped instance {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 R] :
    NormedAlgebra 𝕜 (MvPolynomial σ R) where
  norm_smul_le := norm_smul_le
end OAI.NumberTheory.Transcendence.MvPolynomialNorm
namespace MvPolynomial
variable {σ τ R S : Type*}
section Weighted
variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)
lemma eval_le_l1 {x : σ → R} {r : σ → ℝ≥0}
    (hx : ∀ i, v (x i) ≤ r i) (p : MvPolynomial σ R) :
    v (eval x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p
lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)
lemma l1_const_le (v : F) {r : ℝ≥0} (hr : 1 ≤ r) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ l1 v 1 p * (r : ℝ) ^ p.totalDegree := by
  refine l1_le_of_radiusWeight_le v fun d hd => ?_
  rw [radiusWeight_const]
  exact pow_le_pow_right₀ (by exact_mod_cast hr) (le_totalDegree hd)
lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)
lemma l1_map_le (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) ≤ v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) ≤ l1 v r p :=
  l1_le_of_coeff_le r fun d => by rw [coeff_map_apply]; exact h _
lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]
lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)
lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]
lemma l1_rename (v : F) (r : τ → ℝ≥0) {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) : l1 v r (rename f p) = l1 v (r ∘ f) p := by
  classical
  refine (l1_rename_le ..).antisymm ?_
  have hs : p.support.image (Finsupp.mapDomain f) ⊆ (rename f p).support := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    rwa [mem_support_iff, coeff_rename_mapDomain f hf, ← mem_support_iff]
  rw [l1_apply, l1_apply]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..))
  rw [Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simp_rw [coeff_rename_mapDomain f hf, radiusWeight_mapDomain]
  exact le_rfl
end Weighted
variable [SeminormedCommRing R] [SeminormedCommRing S]
lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) : ‖p‖ ≤ ‖q‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h
lemma norm_map_le {φ : R →+* S} (h : ∀ a, ‖φ a‖ ≤ ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ ≤ ‖p‖ :=
  norm_le_of_coeff_le fun d => by rw [coeff_map_apply]; exact h _
lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p
lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) : ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p
lemma norm_rename {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    ‖rename f p‖ = ‖p‖ :=
  l1_rename (SeminormedRing.toRingSeminorm R) 1 hf p
variable {B : ℝ}
lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p
lemma norm_eval₂Hom_le_pow {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ * B ^ p.totalDegree := by
  let b : ℝ≥0 := ⟨B, zero_le_one.trans hB⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R)
    (w := SeminormedRing.toRingSeminorm S) (r := fun _ => b) hφ hx p).trans
  exact l1_const_le _ (r := b) hB p
lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p
lemma norm_eval_le_pow {x : σ → R} (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B)
    (p : MvPolynomial σ R) : ‖eval x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := RingHom.id R) (fun _ => le_rfl) hB hx p
lemma norm_bind₁_le {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := C) (fun _ => (norm_C _).le) hx p
lemma norm_bind₁_le_pow {x : σ → MvPolynomial τ R}
    (hB : 1 ≤ B) (hx : ∀ i, ‖x i‖ ≤ B) (p : MvPolynomial σ R) :
    ‖bind₁ x p‖ ≤ ‖p‖ * B ^ p.totalDegree :=
  norm_eval₂Hom_le_pow (φ := C) (fun _ => (norm_C _).le) hB hx p
end MvPolynomial
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Summable ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open MvPolynomial Real
theorem sum_pi_le {I A B : Type*} [Fintype I] (f : I → B → ℝ)
    (hnn : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Summable (f i))
    {e : A → I → B} (he : Function.Injective e) (s : Finset A) :
    ∑ x ∈ s, ∏ i, f i (e x i) ≤ ∏ i, ∑' y, f i y := by
  classical
  let t i := s.image fun x => e x i
  calc
    _ = ∑ g ∈ s.image e, ∏ i, f i (g i) := (Finset.sum_image he.injOn).symm
    _ ≤ ∑ g ∈ Fintype.piFinset t, ∏ i, f i (g i) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => hnn _ _)
      intro g hg
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
      exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx
    _ = ∏ i, ∑ y ∈ t i, f i y := (Finset.prod_univ_sum t f).symm
    _ ≤ _ := Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun y _ => hnn i y)
      fun i _ => (hf i).sum_le_tsum _ fun y _ => hnn i y
private theorem summable_pi_geom {I : Type*} [Fintype I] (r : I → ℝ)
    (hnn : ∀ i, 0 ≤ r i) (h : ∀ i, r i < 1) :
    Summable fun k : I →₀ ℕ => ∏ i, r i ^ (k i) :=
  summable_of_sum_le (fun _ => Finset.prod_nonneg fun i _ => pow_nonneg (hnn i) _) <|
    sum_pi_le (fun i k => r i ^ k)
      (fun i _ => pow_nonneg (hnn i) _)
      (fun i => summable_geometric_of_lt_one (hnn i) (h i)) DFunLike.coe_injective
private theorem map_prod_pow_le {I R : Type*} [CommRing R] (v : RingSeminorm R)
    (hv : v 1 ≤ 1) (s : Finset I) (t : I → R) (k : I → ℕ) :
    v (∏ i ∈ s, t i ^ k i) ≤ ∏ i ∈ s, v (t i) ^ k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty]
  | @insert i s h ih =>
    rw [Finset.prod_insert h, Finset.prod_insert h]
    exact (map_mul_le_mul v _ _).trans (mul_le_mul (map_pow_le_pow' hv _ _) ih
      (apply_nonneg v _) (pow_nonneg (apply_nonneg v _) _))
variable {X I R : Type*} [Fintype X] [Fintype I] [CommRing R]
open scoped NNReal
noncomputable def radius (x : ℝ) : ℝ≥0 := ⟨exp x, exp_nonneg _⟩
private theorem hasSum_weighted (v : MulRingNorm R) (a : X → ℝ)
    (p : MvPolynomial X R) :
    HasSum (fun d => v (p.coeff d) * exp (∑ x, d x * a x)) (l1 v (radius ∘ a) p) := by
  have rwgt (d : X →₀ ℕ) :
      radiusWeight (radius ∘ a) d = exp (∑ x, d x * a x) := by
    rw [radiusWeight, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), exp_sum]
    simp_rw [exp_nat_mul]
    rfl
  simp_rw [l1_apply, rwgt]
  refine hasSum_sum_of_ne_finset_zero fun d hd => ?_
  have : p.coeff d = 0 := not_not.mp (mt mem_support_iff.mpr hd)
  rw [this, map_zero, zero_mul]
theorem summable_weighted (v : MulRingNorm R) (a : X → ℝ) (b : I → ℝ)
    (t : I → MvPolynomial X R) (ht : ∀ i, l1 v (radius ∘ a) (t i) < exp (b i)) :
    Summable fun d : (X →₀ ℕ) × (I →₀ ℕ) =>
      v ((∏ i, t i ^ d.2 i).coeff d.1) *
        exp (-((∑ i, d.2 i * b i) - ∑ x, d.1 x * a x)) := by
  let p (k : I →₀ ℕ) := ∏ i, t i ^ k i
  let damp (k : I →₀ ℕ) := ∏ i, exp (-b i) ^ k i
  apply (Equiv.summable_iff (Equiv.prodComm ..)).mp
  have expr (k : I →₀ ℕ) (d : X →₀ ℕ) :
      exp (-((∑ i, k i * b i) - ∑ x, d x * a x)) =
        exp (∑ x, d x * a x) * damp k := by
    unfold damp
    rw [neg_sub, sub_eq_add_neg, exp_add, ← Finset.sum_neg_distrib]
    simp_rw [exp_sum, ← mul_neg, exp_nat_mul]
  simp only [Function.comp_def, Equiv.prodComm_apply, Prod.snd_swap, Prod.fst_swap,
    expr, ← mul_assoc]
  let n := l1 v (radius ∘ a)
  have hn : n 1 ≤ 1 := by simp [n]
  have hdamp (k) : 0 ≤ damp k := Finset.prod_nonneg fun _ _ => pow_nonneg (exp_nonneg _) _
  have hs (k) := (hasSum_weighted v a (p k)).mul_right (damp k)
  rw [summable_prod_of_nonneg (fun _ => mul_nonneg
    (mul_nonneg (apply_nonneg v _) (exp_nonneg _)) (hdamp _))]
  refine ⟨fun k => (hs k).summable, ?_⟩
  change Summable fun k : I →₀ ℕ => ∑' d, v ((p k).coeff d) * _ * damp k
  simp_rw [fun k => (hs k).tsum_eq]
  have geo := summable_pi_geom (fun i => n (t i) * exp (-b i))
    (fun _ => mul_nonneg (apply_nonneg n _) (exp_nonneg _))
    (fun i => by
      rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
      exact ht i)
  refine geo.of_nonneg_of_le (fun _ => mul_nonneg (apply_nonneg n _) (hdamp _)) fun k => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (map_prod_pow_le n hn _ t k) (hdamp k)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Raw ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {R k L B : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}
structure Spectra (π : R →+* k) (L : Type) (m : ℕ) (B : Type) [CommRing B] where
  label : (L → R) →+* B
  spec : ℕ → B → Set Momentum
  spec_bot (x : B) : spec 0 x = ∅
  spec_mono {i j : ℕ} (h : i ≤ j) {x : B} : spec i x ⊆ spec j x
  spec_subset_last (i : ℕ) {x : B} : spec i x ⊆ spec m x
  spec_one_subset : spec m 1 ⊆ {0}
  spec_add (i : ℕ) (x y : B) : spec i (x + y) ⊆ spec i x ∪ spec i y
  spec_scalar (i : ℕ) (c : R) (x : B) : spec i (label (fun _ => c) * x) ⊆ spec i x
  spec_kernel {f : L → R} (h : π ∘ f = 0) : spec m (label f) = ∅
namespace Spectra
variable [CommRing B] (s : Spectra π L m B)
lemma spec_zero (i : ℕ) : s.spec i 0 = ∅ := by
  apply subset_empty_iff.mp
  rw [← map_zero s.label]
  exact (s.spec_subset_last i).trans (s.spec_kernel (by ext; simp)).subset
lemma spec_neg (i : ℕ) (x : B) : s.spec i (-x) = s.spec i x := by
  have h (x : B) : s.spec i (-x) ⊆ s.spec i x := by
    have hy : (fun _ : L => (-1 : R)) = -(1 : L → R) := rfl
    simpa only [hy, map_neg, map_one, neg_mul, one_mul] using s.spec_scalar i (-1) x
  exact (h x).antisymm (by simpa only [neg_neg] using h (-x))
lemma spec_sub (i : ℕ) (x y : B) : s.spec i (x - y) ⊆ s.spec i x ∪ s.spec i y := by
  simpa only [sub_eq_add_neg, s.spec_neg] using s.spec_add i x (-y)
lemma spec_sum {ι : Type} (i : ℕ) (t : Finset ι) (f : ι → B)
    {P : Momentum} (h : P ∈ s.spec i (∑ j ∈ t, f j)) : ∃ j ∈ t, P ∈ s.spec i (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [s.spec_zero] at h
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha] at h
    rcases s.spec_add _ _ _ h with h | h
    · exact ⟨a, Finset.mem_insert_self .., h⟩
    · obtain ⟨j, hj, h⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h⟩
lemma subset_sum_of_disjoint {x y : B}
    (h : Disjoint (s.spec m x) (s.spec m y)) (j : ℕ) :
    s.spec j x ⊆ s.spec j (x + y) := by
  intro P hx
  have hs := s.spec_sub j (x + y) y
  rw [add_sub_cancel_right] at hs
  exact (hs hx).resolve_right fun hy =>
    Set.disjoint_left.mp h (s.spec_subset_last _ hx) (s.spec_subset_last _ hy)
def Product : Prop :=
  ∀ (i : ℕ) (x y : B) (P : Momentum), P ∈ s.spec i (x * y) →
    ∃ (X Y : Momentum) (a b : ℕ),
      X.SumsTo Y P ∧ X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (X ≠ 0 ∨ Y ≠ 0 → a + b < i)
structure Split (u : Plane) (b : ℝ) where
  rel : B → B → Prop
  add {x y x' y' : B} : rel x y → rel x' y' → rel (x + x') (y + y')
  scalar (c : R) {x y : B} :
    rel x y → rel (s.label (fun _ => c) * x) (s.label (fun _ => c) * y)
  total (x : B) : ∃ y z, rel y z ∧ y + z = x
  fst (i : ℕ) {x y : B} : rel x y →
    s.spec i x ⊆ s.spec i (x + y) ∩ {P | P.coord u ≤ b}
  snd (i : ℕ) {x y : B} : rel x y →
    s.spec i y ⊆ s.spec i (x + y) ∩ {P | (b : EReal) ≤ P.coord u}
variable {s} {u : Plane} {b : ℝ}
lemma Split.sub (d : s.Split u b) {x y x' y' : B}
    (h : d.rel x y) (h' : d.rel x' y') : d.rel (x - x') (y - y') := by
  have he : (fun _ : L => (-1 : R)) = -(1 : L → R) := rfl
  simpa only [sub_eq_add_neg, he, map_neg, map_one, neg_mul, one_mul]
    using! d.add h (d.scalar (-1) h')
def Split.reverse (d : s.Split (-u) (-b)) : s.Split u b where
  rel x y := d.rel y x
  add h h' := d.add h h'
  scalar c _ _ h := d.scalar c h
  total x := by
    obtain ⟨y, z, h, e⟩ := d.total x
    exact ⟨z, y, h, (add_comm z y).trans e⟩
  fst i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.snd i h
  snd i x y h := by
    rw [add_comm]
    simpa [Momentum.coord_neg] using! d.fst i h
def nullIdeal (h : s.Product) : Ideal B where
  carrier := {x | s.spec m x = ∅}
  add_mem' {a b} ha hb := by
    refine subset_empty_iff.mp ((s.spec_add m a b).trans ?_)
    change s.spec m a = ∅ at ha
    change s.spec m b = ∅ at hb
    rw [ha, hb, union_empty]
  zero_mem' := s.spec_zero _
  smul_mem' c x hx := by
    apply subset_empty_iff.mp
    intro P hP
    obtain ⟨_, _, _, _, _, _, hy, _⟩ := h m c x P hP
    exact ((show s.spec m x = ∅ from hx).subset (s.spec_subset_last _ hy)).elim
variable {Q : Type} [CommRing Q] {q : B →+* Q}
  (surj : Function.Surjective q) (kernel : ∀ x, q x = 0 ↔ s.spec m x = ∅)
include kernel in
private lemma quotient_label (hπ : Function.Surjective π) :
    ∃ φ : (L → k) →+* Q, ∀ f, φ (π ∘ f) = q (s.label f) := by
  let r : (L → R) →+* (L → k) := RingHom.pi fun i => π.comp (Pi.evalRingHom _ i)
  have hr : Function.Surjective r := by
    intro f
    choose g hg using fun i => hπ (f i)
    exact ⟨g, funext hg⟩
  have hk : RingHom.ker r ≤ RingHom.ker (q.comp s.label) := by
    intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    exact (kernel _).mpr (s.spec_kernel hf)
  exact ⟨r.liftOfSurjective hr ⟨_, hk⟩, r.liftOfSurjective_comp_apply hr ⟨_, hk⟩⟩
include surj kernel
private lemma quotient_spec :
    ∃ F : ℕ → Q → Set Momentum, ∀ i x, F i (q x) = s.spec i x := by
  have sub i x y (h : q x = q y) : s.spec i x ⊆ s.spec i y := by
    have h0 := subset_empty_iff.mp ((s.spec_subset_last i).trans
      ((kernel (x - y)).mp (by simp [h])).subset)
    simpa only [h0, sub_add_cancel, empty_union] using s.spec_add i (x - y) y
  obtain ⟨r, hr⟩ := surj.hasRightInverse
  exact ⟨fun i x => s.spec i (r x), fun i x =>
    (sub i _ _ (hr _)).antisymm (sub i _ _ (hr _).symm)⟩
omit surj in
private lemma split_unique (d : s.Split u b) {x y x' y' : B}
    (a : d.rel x y) (a' : d.rel x' y') (h : q (x + y) = q (x' + y')) :
    q x = q x' ∧ q y = q y' := by
  have he : s.spec m ((x - x') + (y - y')) = ∅ :=
    (kernel _).mp (by rw [sub_add_sub_comm, map_sub, h, sub_self])
  have hr := d.sub a a'
  rw [← sub_eq_zero, ← map_sub, kernel, ← sub_eq_zero (a := q y), ← map_sub, kernel]
  exact ⟨subset_empty_iff.mp (fun _ hx => he.subset (d.fst _ hr hx).1),
    subset_empty_iff.mp (fun _ hx => he.subset (d.snd _ hr hx).1)⟩
private lemma quotient_split (hπ : Function.Surjective π) (d : s.Split u b)
    [Algebra k Q] (action : ∀ c x, q (s.label (fun _ => c) * x) = π c • q x)
    {F : ℕ → Q → Set Momentum} (spec : ∀ i x, F i (q x) = s.spec i x) :
    ∃ L R : Q →ₗ[k] Q,
      (∀ x, L x + R x = x) ∧
      (∀ i x, F i (L x) ⊆ F i x ∩ {P | P.coord u ≤ b}) ∧
      (∀ i x, F i (R x) ⊆ F i x ∩ {P | (b : EReal) ≤ P.coord u}) := by
  have aux (z : Q) : ∃ x y, d.rel x y ∧ q (x + y) = z := by
    obtain ⟨t, rfl⟩ := surj z
    obtain ⟨x, y, a, rfl⟩ := d.total t
    exact ⟨x, y, a, rfl⟩
  choose x y hxy hadd using aux
  have add z z' : q (x (z + z')) = q (x z) + q (x z') ∧ q (y (z + z')) = q (y z) + q (y z') := by
    rw [← map_add, ← map_add]
    apply split_unique kernel d (hxy _) (d.add (hxy z) (hxy z'))
    rw [hadd, add_add_add_comm, map_add, hadd, hadd]
  have smul (c : k) z : q (x (c • z)) = c • q (x z) ∧ q (y (c • z)) = c • q (y z) := by
    obtain ⟨a, rfl⟩ := hπ c
    rw [← action, ← action]
    apply split_unique kernel d (hxy _) (d.scalar a (hxy z))
    rw [hadd, ← mul_add, action, hadd]
  refine ⟨{ toFun := fun z => q (x z)
            map_add' := fun z z' => (add z z').1
            map_smul' := fun c z => (smul c z).1 },
          { toFun := fun z => q (y z)
            map_add' := fun z z' => (add z z').2
            map_smul' := fun c z => (smul c z).2 }, ?_, ?_, ?_⟩
  · exact fun z => (map_add q _ _).symm.trans (hadd z)
  · intro i z
    simpa only [← spec, hadd] using! d.fst i (hxy z)
  · intro i z
    simpa only [← spec, hadd] using! d.snd i (hxy z)
private lemma descent (hπ : Function.Surjective π)
    (closed : ∀ i x, IsClosed (s.spec i x)) (prod : s.Product)
    (split : ∀ u b, Nonempty (s.Split u b)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      ∀ i f, A.spec i (φ (π ∘ f)) = s.spec i (s.label f) := by
  obtain ⟨φ, hφ⟩ := quotient_label kernel hπ
  obtain ⟨F, hF⟩ := quotient_spec surj kernel
  let : Algebra k Q := (φ.comp (Pi.constRingHom L k)).toAlgebra
  let ψ : (L → k) →ₐ[k] Q := { φ with commutes' := fun _ => rfl }
  have action (c : R) (x : B) : q (s.label (fun _ => c) * x) = π c • q x := by
    rw [map_mul, ← hφ, Algebra.smul_def]
    rfl
  refine ⟨{ carrier := Q
            spec := F
            isClosed_spec := ?_
            spec_bot := ?_
            spec_mono := ?_
            spec_subset_last := ?_
            spec_last_eq_empty := ?_
            spec_one_subset := ?_
            spec_add := ?_
            spec_smul_subset := ?_
            product := ?_
            split := fun u b => quotient_split surj kernel hπ (split u b).some action hF },
          ψ, fun i f => (congrArg (F i) (hφ f)).trans (hF _ _)⟩
  · intro i x
    obtain ⟨y, rfl⟩ := surj x
    simpa only [hF] using closed i y
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, s.spec_bot]
  · intro i j h x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, hF]
    exact s.spec_mono h
  · intro i x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, hF]
    exact s.spec_subset_last _
  · intro x
    obtain ⟨y, rfl⟩ := surj x
    rw [hF, kernel]
  · rw [← map_one q, hF]
    exact s.spec_one_subset
  · intro i x y
    obtain ⟨_, rfl⟩ := surj x
    obtain ⟨_, rfl⟩ := surj y
    rw [← map_add, hF, hF, hF]
    exact s.spec_add ..
  · intro i c x
    obtain ⟨_, rfl⟩ := hπ c
    obtain ⟨_, rfl⟩ := surj x
    rw [← action, hF, hF]
    exact s.spec_scalar ..
  · intro i x y P
    obtain ⟨a, rfl⟩ := surj x
    obtain ⟨b, rfl⟩ := surj y
    simpa only [← map_mul, hF] using prod i a b P
omit surj kernel
theorem descend (hπ : Function.Surjective π)
    (closed : ∀ i x, IsClosed (s.spec i x)) (prod : s.Product)
    (split : ∀ u b, 0 ≤ b → Nonempty (s.Split u b)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A),
      ∀ i f, A.spec i (φ (π ∘ f)) = s.spec i (s.label f) := by
  refine descent (q := Ideal.Quotient.mk (nullIdeal prod)) Ideal.Quotient.mk_surjective
    (fun _ => Ideal.Quotient.eq_zero_iff_mem) hπ closed prod ?_
  intro u b
  rcases le_total 0 b with hb | hb
  · exact split u b hb
  · exact (split (-u) (-b) (neg_nonneg.mpr hb)).map Split.reverse
end Spectra
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Compactness ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {R k L : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ}
structure Problem (R L : Type) where
  D : Set Momentum
  closed : IsClosed D
  z : L → R
  n : ℕ
  constraint : (L → R) → ℕ → Momentum → Momentum → Prop
  closed_constraint (f : L → R) (i : ℕ) :
    IsClosed {p : Momentum × Momentum | constraint f i p.1 p.2}
structure Cut where
  u : Plane
  b : ℝ
  pos : 0 < b
def Close (C : Finset Cut) (X Y : Momentum) : Prop :=
  ∀ c ∈ C, (X.coord c.u ≤ c.b ∧ Y.coord c.u ≤ c.b) ∨
    (c.b ≤ X.coord c.u ∧ c.b ≤ Y.coord c.u)
structure Stage (π : R →+* k) (m : ℕ) (p : Problem R L)
    (d : ℕ) (C : Finset Cut) (F : Finset (L → R)) where
  B : Type
  [ring : CommRing B]
  s : Spectra π L m B
  P : Momentum
  mem : P ∈ p.D
  fail : P ∈ s.spec p.n (s.label p.z)
  respects (f : L → R) (i : ℕ) (Q : Momentum) (h : Q ∈ s.spec i (s.label f)) :
    p.constraint f i P Q
  pool : ℕ → Set B
  mono : Monotone pool
  base (f : L → R) (h : f ∈ F) : s.label f ∈ pool 0
  operations (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j) :
    -x ∈ pool (j + 1) ∧ x + y ∈ pool (j + 1) ∧ x * y ∈ pool (j + 1)
  split (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (c : Cut) (hc : c ∈ C) :
    ∃ y ∈ pool (j + 1), ∃ z ∈ pool (j + 1),
      y + z = x ∧ s.spec m y ⊆ {X | X.coord c.u < c.b} ∧
      s.spec m z ⊆ {X | c.b < X.coord c.u}
  product (j : ℕ) (h : j < d) (x : B) (hx : x ∈ pool j) (y : B) (hy : y ∈ pool j)
      (i : ℕ) (P : Momentum) (hp : P ∈ s.spec i (x * y)) :
    ∃ (X Y X' Y' : Momentum) (a b : ℕ),
      Close C X X' ∧ Close C Y Y' ∧ X'.SumsTo Y' P ∧
      X ∈ s.spec (a + 1) x ∧ Y ∈ s.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (a + b < i ∨ (Close C X 0 ∧ Close C Y 0))
noncomputable instance _inst_stage_ring {R k L : Type} [CommRing R] [Field k] {π : R →+* k} {m : ℕ} {p : Problem R L} {d : ℕ} {C : Finset Cut} {F : Finset (L → R)} (s : Stage π m p d C F) : CommRing s.B := s.ring
structure Net (π : R →+* k) (m : ℕ) (p : Problem R L) where
  I : Type
  U : Ultrafilter I
  d : I → ℕ
  C : I → Finset Cut
  F : I → Finset (L → R)
  large (j : ℕ) : ∀ᶠ i in U, j < d i
  cut (u : Plane) (b : ℝ) (hb : 0 ≤ b) : ∃ c : I → Cut,
    Tendsto (fun i => (c i).b) U (𝓝 b) ∧
    (∀ i, (c i).u = u) ∧ ∀ᶠ i in U, c i ∈ C i
  labels (f : L → R) : ∀ᶠ i in U, f ∈ F i
  st (i : I) : Stage π m p (d i) (C i) (F i)
variable {p : Problem R L}
private lemma exists_net
    (h : ∀ d C F, C.Nonempty → Nonempty (Stage π m p d C F)) : Nonempty (Net π m p) := by
  classical
  let A := Plane × {b : ℝ // 0 ≤ b}
  let I := ℕ × Finset A × Finset (L → R)
  let cut (i : I) (a : A) : Cut :=
    ⟨a.1, a.2 + 1 / (i.1 + 1 : ℝ), add_pos_of_nonneg_of_pos a.2.2 (by positivity)⟩
  let dummy : Cut := ⟨0, 1, one_pos⟩
  let U : Ultrafilter I := Ultrafilter.of atTop
  have big (i : I) : ∀ᶠ j in U, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  have td : Tendsto (fun i : I => i.1) U atTop :=
    tendsto_atTop.2 fun n => (big (n, ∅, ∅)).mono fun _ hi => hi.1
  refine ⟨⟨I, U, Prod.fst, fun i => insert dummy (i.2.1.image (cut i)), fun i => i.2.2,
    fun j => td.eventually (eventually_gt_atTop _), ?_, ?_,
    fun _ => (h _ _ _ (Finset.insert_nonempty ..)).some⟩⟩
  · intro u b hb
    let a : A := (u, ⟨b, hb⟩)
    refine ⟨fun i => cut i a, ?_, fun _ => rfl, ?_⟩
    · simpa only [add_zero] using!
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp td).const_add b
    · filter_upwards [big (0, {a}, ∅)] with i hi
      exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hi.2.1 (Finset.mem_singleton_self a)))
  · intro f
    filter_upwards [big (0, ∅, {f})] with i hi
    exact hi.2.2 (Finset.mem_singleton_self f)
namespace Net
variable (N : Net π m p)
def Bounded (x : ∀ i, (N.st i).B) : Prop :=
  ∃ j, ∀ᶠ i in N.U, x i ∈ (N.st i).pool j
lemma bounded_label (f : L → R) : N.Bounded (fun i => (N.st i).s.label f) :=
  ⟨0, (N.labels f).mono fun i hi => (N.st i).base f hi⟩
lemma both {x y : ∀ i, (N.st i).B} (hx : N.Bounded x) (hy : N.Bounded y) :
    ∃ j, ∀ᶠ i in N.U, j < N.d i ∧
      x i ∈ (N.st i).pool j ∧ y i ∈ (N.st i).pool j := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨max a b, ?_⟩
  filter_upwards [ha, hb, N.large (max a b)] with i hx hy hd
  exact ⟨hd, (N.st i).mono (le_max_left ..) hx, (N.st i).mono (le_max_right ..) hy⟩
def ring : Subring (∀ i, (N.st i).B) where
  carrier := {x | N.Bounded x}
  zero_mem' := by simpa using! N.bounded_label 0
  one_mem' := by simpa using! N.bounded_label 1
  neg_mem' hx := by
    obtain ⟨j, h⟩ := N.both hx hx
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).1⟩
  add_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.1⟩
  mul_mem' hx hy := by
    obtain ⟨j, h⟩ := N.both hx hy
    exact ⟨_, h.mono fun i hi => ((N.st i).operations j hi.1 _ hi.2.1 _ hi.2.2).2.2⟩
def spectra : Spectra π L m N.ring where
  label := (RingHom.pi (fun i => (N.st i).s.label)).codRestrict _ N.bounded_label
  spec j x := ulim N.U (fun i => (N.st i).s.spec j (x.val i))
  spec_bot x := ulim.empty (.of_forall fun i => (N.st i).s.spec_bot _)
  spec_mono h x := ulim.mono (.of_forall fun i => (N.st i).s.spec_mono h)
  spec_subset_last j x := ulim.mono (.of_forall fun i => (N.st i).s.spec_subset_last _)
  spec_one_subset := ulim.subset_closed isClosed_singleton
    (.of_forall fun i => (N.st i).s.spec_one_subset)
  spec_add j x y := by
    rw [← ulim.union]
    exact ulim.mono (.of_forall fun i => (N.st i).s.spec_add j (x.val i) (y.val i))
  spec_scalar j c x := ulim.mono (.of_forall fun i => (N.st i).s.spec_scalar j c (x.val i))
  spec_kernel h := ulim.empty (.of_forall fun i => (N.st i).s.spec_kernel h)
private def Sides (c : N.I → Cut) (x y : N.ring) : Prop :=
  ∀ᶠ i in N.U, (N.st i).s.spec m (x.val i) ⊆ {X | X.coord (c i).u < (c i).b} ∧
    (N.st i).s.spec m (y.val i) ⊆ {X | (c i).b < X.coord (c i).u}
private lemma sides_total (c : N.I → Cut) (hc : ∀ᶠ i in N.U, c i ∈ N.C i)
    (x : N.ring) : ∃ y z, N.Sides c y z ∧ y + z = x := by
  classical
  obtain ⟨j, h⟩ := N.both x.property x.property
  have loc (i : N.I) (hi : c i ∈ N.C i ∧ j < N.d i ∧ x.val i ∈ (N.st i).pool j) :
      ∃ y ∈ (N.st i).pool (j + 1),
        (N.st i).s.spec m y ⊆ {X | X.coord (c i).u < (c i).b} ∧
        (N.st i).s.spec m (x.val i - y) ⊆ {X | (c i).b < X.coord (c i).u} := by
    obtain ⟨y, hy, z, _, e, hL, hR⟩ := (N.st i).split _ hi.2.1 _ hi.2.2 _ hi.1
    rw [← e]
    exact ⟨y, hy, hL, by simpa only [add_sub_cancel_left]⟩
  choose! y hy using loc
  have hyb : N.Bounded y := by
    refine ⟨j + 1, ?_⟩
    filter_upwards [hc, h] with i hci hi using (hy i ⟨hci, hi.1, hi.2.1⟩).1
  refine ⟨⟨y, hyb⟩, x - ⟨y, hyb⟩, ?_, add_sub_cancel ..⟩
  filter_upwards [hc, h] with i hci hi using (hy i ⟨hci, hi.1, hi.2.1⟩).2
private lemma sides_disjoint {c : N.I → Cut} {x y : N.ring} (h : N.Sides c x y) :
    ∀ᶠ i in N.U, Disjoint ((N.st i).s.spec m (x.val i)) ((N.st i).s.spec m (y.val i)) := by
  filter_upwards [h] with i hi
  exact Set.disjoint_left.mpr fun P hx hy =>
    lt_asymm (show P.coord _ < (c i).b from hi.1 hx) (hi.2 hy)
lemma witness {P : Momentum} {x : N.ring} {j : ℕ} (hp : P ∈ N.spectra.spec j x) :
    ∃ (J : Type) (V : Ultrafilter J) (f : J → N.I) (X : J → Momentum),
      Tendsto f V N.U ∧ Tendsto X V (𝓝 P) ∧
      ∀ᶠ t in V, X t ∈ (N.st (f t)).s.spec j (x.val (f t)) :=
  ulim.witness (S := fun i => (N.st i).s.spec j (x.val i)) hp
lemma split (u : Plane) (b : ℝ) (hb : 0 ≤ b) :
    Nonempty (N.spectra.Split u b) := by
  obtain ⟨c, hb, hu, hc⟩ := N.cut u b hb
  have tb := EReal.tendsto_coe.mpr hb
  refine ⟨{ rel := N.Sides c
            total := N.sides_total c hc
            add := ?_
            scalar := ?_
            fst := ?_
            snd := ?_ }⟩
  · intro x y x' y' h h'
    filter_upwards [h, h'] with i hi hi'
    exact ⟨((N.st i).s.spec_add _ _ _).trans (union_subset hi.1 hi'.1),
      ((N.st i).s.spec_add _ _ _).trans (union_subset hi.2 hi'.2)⟩
  · intro a x y h
    filter_upwards [h] with i hi
    exact ⟨((N.st i).s.spec_scalar _ a _).trans hi.1,
      ((N.st i).s.spec_scalar _ a _).trans hi.2⟩
  · intro j x y h
    refine subset_inter ?_ ?_
    · exact ulim.mono ((N.sides_disjoint h).mono fun i hd => (N.st i).s.subset_sum_of_disjoint hd j)
    · intro P hp
      obtain ⟨J, V, f, X, hf, hx, hmem⟩ := N.witness (N.spectra.spec_subset_last _ hp)
      apply le_of_tendsto_of_tendsto
        (((Momentum.continuous_coord u).tendsto _).comp hx) (tb.comp hf)
      filter_upwards [hmem, hf.eventually h] with t ht hi
      change (X t).coord u ≤ _
      rw [← hu (f t)]
      exact le_of_lt (hi.1 ht)
  · intro j x y h
    rw [add_comm]
    refine subset_inter ?_ ?_
    · exact ulim.mono ((N.sides_disjoint h).mono fun i hd =>
        (N.st i).s.subset_sum_of_disjoint hd.symm j)
    · intro P hp
      obtain ⟨J, V, f, Y, hf, hy, hmem⟩ := N.witness (N.spectra.spec_subset_last _ hp)
      apply le_of_tendsto_of_tendsto (tb.comp hf)
        (((Momentum.continuous_coord u).tendsto _).comp hy)
      filter_upwards [hmem, hf.eventually h] with t ht hi
      change _ ≤ (Y t).coord u
      rw [← hu (f t)]
      exact le_of_lt (hi.2 ht)
variable {J : Type} {V : Ultrafilter J} {f : J → N.I}
lemma eq_of_close {x y : J → Momentum} {X Y : Momentum} (hf : Tendsto f V N.U)
    (tx : Tendsto x V (𝓝 X)) (ty : Tendsto y V (𝓝 Y))
    (h : ∀ᶠ t in V, Close (N.C (f t)) (x t) (y t)) : X = Y := by
  by_contra hne
  obtain ⟨u, b, hb, hsep⟩ := Momentum.exists_separating_cut hne
  obtain ⟨c, hb, hu, hc⟩ := N.cut u b hb
  have sx := ((Momentum.continuous_coord u).tendsto _).comp tx
  have sy := ((Momentum.continuous_coord u).tendsto _).comp ty
  have sb := (EReal.tendsto_coe.mpr hb).comp hf
  rcases hsep with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · obtain ⟨t, ht, hc, hx, hy⟩ := (h.and ((hf.eventually hc).and ((sx.eventually_lt sb hl).and
      (sb.eventually_lt sy hr)))).exists
    specialize ht _ hc
    rw [hu] at ht
    exact ht.elim (fun he => hy.not_ge he.2) (fun he => hx.not_ge he.1)
  · obtain ⟨t, ht, hc, hy, hx⟩ := (h.and ((hf.eventually hc).and ((sy.eventually_lt sb hl).and
      (sb.eventually_lt sx hr)))).exists
    specialize ht _ hc
    rw [hu] at ht
    exact ht.elim (fun he => hx.not_ge he.1) (fun he => hy.not_ge he.2)
private lemma choose_tag {i : ℕ} {q : J → ℕ → Prop} (h : ∀ᶠ t in V, ∃ a < i, q t a) :
    ∃ a < i, ∀ᶠ t in V, q t a := by
  refine (Ultrafilter.finite_biUnion_mem_iff (s := fun a => {t | q t a})
    (Set.finite_Iio i)).mp ?_
  refine Filter.mem_of_superset h ?_
  intro t ht
  obtain ⟨a, ha, h⟩ := ht
  exact mem_iUnion₂_of_mem (show a ∈ Set.Iio i from ha) h
private lemma limit (V : Ultrafilter J) (x : J → Momentum) :
    ∃ X, Tendsto x V (𝓝 X) :=
  ⟨_, (V.map x).le_nhds_lim⟩
lemma product : N.spectra.Product := by
  intro i x y P hp
  obtain ⟨J, V, f, R, hf, tR, hr⟩ := N.witness hp
  obtain ⟨j, hj⟩ := N.both x.property y.property
  have he : ∀ᶠ t in V, ∃ a < i, ∃ b < i,
      ∃ X Y X' Y' : Momentum,
        X ∈ (N.st (f t)).s.spec (a + 1) (x.val (f t)) ∧
        Y ∈ (N.st (f t)).s.spec (b + 1) (y.val (f t)) ∧
        Close (N.C (f t)) X X' ∧ Close (N.C (f t)) Y Y' ∧
        X'.SumsTo Y' (R t) ∧
        (a + b < i ∨ (Close (N.C (f t)) X 0 ∧ Close (N.C (f t)) Y 0)) := by
    filter_upwards [hr, hf.eventually hj] with t ht hj
    obtain ⟨X, Y, X', Y', a, b, hc, hd, hs, hx, hy, ha, hb, hab⟩ :=
      (N.st _).product _ hj.1 _ hj.2.1 _ hj.2.2 _ _ ht
    exact ⟨a, ha, b, hb, X, Y, X', Y', hx, hy, hc, hd, hs, hab⟩
  obtain ⟨a, ha, he⟩ := choose_tag he
  obtain ⟨b, hb, he⟩ := choose_tag he
  obtain ⟨u, he⟩ := he.choice
  obtain ⟨v, he⟩ := he.choice
  obtain ⟨u', he⟩ := he.choice
  obtain ⟨v', he⟩ := he.choice
  simp only [eventually_and] at he
  obtain ⟨hu, hv, hc, hd, hs, hab⟩ := he
  obtain ⟨X, tx⟩ := limit V u
  obtain ⟨Y, ty⟩ := limit V v
  obtain ⟨X', tx'⟩ := limit V u'
  obtain ⟨Y', ty'⟩ := limit V v'
  obtain rfl := N.eq_of_close hf tx tx' hc
  obtain rfl := N.eq_of_close hf ty ty' hd
  refine ⟨X, Y, a, b, Momentum.isClosed_sumsTo.mem_of_tendsto
    (tx'.prodMk_nhds (ty'.prodMk_nhds tR)) hs, ?_, ?_, ha, hb, ?_⟩
  · exact ulim.of_witness (S := fun i => (N.st i).s.spec (a + 1) (x.val i)) hf tx hu
  · exact ulim.of_witness (S := fun i => (N.st i).s.spec (b + 1) (y.val i)) hf ty hv
  · rcases Ultrafilter.eventually_or.mp hab with h | h
    · exact fun _ => h.exists.choose_spec
    · intro hn
      obtain ⟨hc, hd⟩ := eventually_and.mp h
      obtain rfl := N.eq_of_close hf tx tendsto_const_nhds hc
      obtain rfl := N.eq_of_close hf ty tendsto_const_nhds hd
      simp at hn
end Net
theorem compactness
    (hπ : Function.Surjective π)
    (h : ∀ d C F, C.Nonempty → Nonempty (Stage π m p d C F)) :
    ∃ (A : SpectralAlgebra k m) (φ : (L → k) →ₐ[k] A), ∃ P ∈ p.D,
      P ∈ A.spec p.n (φ (π ∘ p.z)) ∧
      ∀ f i Q, Q ∈ A.spec i (φ (π ∘ f)) → p.constraint f i P Q := by
  obtain ⟨N⟩ := exists_net h
  obtain ⟨A, φ, hφ⟩ := Spectra.descend hπ
    (fun j x => ulim.isClosed N.U (fun i => (N.st i).s.spec j (x.val i))) N.product N.split
  obtain ⟨P, tp⟩ := Net.limit N.U (fun i => (N.st i).P)
  refine ⟨A, φ, P, p.closed.mem_of_tendsto tp (.of_forall fun i => (N.st i).mem), ?_, ?_⟩
  · rw [hφ]
    change P ∈ ulim N.U (fun i => (N.st i).s.spec p.n ((N.st i).s.label p.z))
    apply ulim.of_witness tendsto_id tp
    exact .of_forall fun i => (N.st i).fail
  · intro f j Q
    rw [hφ]
    intro hq
    obtain ⟨J, V, i, y, hi, ty, hy⟩ := N.witness hq
    exact (p.closed_constraint f j).mem_of_tendsto ((tp.comp hi).prodMk_nhds ty)
      (hy.mono fun _ h => (N.st _).respects _ _ _ h)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Basic ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma ae_norm_angular : ∀ᵐ x ∂angular, ‖x‖ = 1 := by
  rw [angular_def]
  apply Measure.ae_smul_measure
  rw [ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact .of_forall fun x => mem_sphere_zero_iff_norm.mp x.property
lemma _root_.Continuous.integrable_angular {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} (hf : Continuous f) : Integrable f angular := by
  have h : ∀ᵐ x ∂angular, x ∈ Metric.sphere (0 : Plane) 1 :=
    ae_norm_angular.mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)
lemma angular_univ : angular Set.univ = ENNReal.ofReal Real.pi := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe .univ,
    Set.preimage_univ, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_two]
  simp [Plane, smul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma angular_real_univ : angular.real Set.univ = Real.pi := by
  rw [Measure.real, angular_univ, ENNReal.toReal_ofReal Real.pi_pos.le]
lemma angular_pos {s : Set Plane} (hs : IsOpen s) {x : Plane} (hx : x ∈ s)
    (hx' : ‖x‖ = 1) : 0 < angular s := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs.measurableSet,
    smul_eq_mul]
  exact ENNReal.mul_pos (by simp) ((hs.preimage continuous_subtype_val).measure_pos _
    ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx'⟩, hx⟩).ne'
lemma angular_apply {s : Set Plane} (hs : MeasurableSet s) :
    angular s = volume (Set.Ioo (0 : ℝ) 1 • (s ∩ Metric.sphere 0 1)) := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' volume (measurable_subtype_coe hs), smul_eq_mul,
    Set.image_preimage_eq_inter_range, Subtype.range_val, ← mul_assoc]
  simp [Plane]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma measurePreserving_angular (g : Plane ≃ₗᵢ[ℝ] Plane) : MeasurePreserving g angular angular := by
  have hg := g.measurePreserving.measurable
  refine ⟨hg, ?_⟩
  ext s hs
  rw [Measure.map_apply hg hs, angular_apply (hg hs), angular_apply hs,
    ← g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding
      (Set.Ioo (0 : ℝ) 1 • (s ∩ _))]
  congr 1
  ext x
  rw [Set.mem_smul, Set.mem_preimage, Set.mem_smul]
  constructor
  · rintro ⟨r, hr, y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨r, hr, g y, ⟨hy, by simpa using hy'⟩, (map_smul _ _ _).symm⟩
  · rintro ⟨r, hr, y, h, e⟩
    obtain ⟨y, rfl⟩ := g.surjective y
    exact ⟨_, hr, _, by simpa using h, g.injective (by rwa [map_smul])⟩
private lemma angular_real_strip_fst {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |x 0| ≤ a} ≤ 4 * a := by
  rw [Measure.real, angular_apply (measurableSet_le (by fun_prop) measurable_const)]
  let b : Fin 2 → ℝ := ![a, 1]
  have mbox : MeasurableSet (Set.univ.pi fun i => Set.Icc (-b i) (b i)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [show 4 * a = (a - -a) * (1 - -1) by ring]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) (by norm_num)) ?_
  rw [ENNReal.ofReal_mul (by linarith)]
  calc
    _ ≤ volume (WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Icc (-b i) (b i) : Set Plane) := by
      apply measure_mono
      intro x hx
      obtain ⟨r, ⟨hr, hr'⟩, y, ⟨hy, hy'⟩, rfl⟩ := Set.mem_smul.mp hx
      intro i _
      change -(b i) ≤ (r • y) i ∧ _
      rw [← abs_le, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      refine (mul_le_of_le_one_left (abs_nonneg _) hr'.le).trans ?_
      fin_cases i
      · exact hy
      · exact (y.norm_apply_le _).trans_eq (mem_sphere_zero_iff_norm.mp hy')
    _ = _ := by
      rw [(PiLp.volume_preserving_ofLp _).measure_preimage mbox.nullMeasurableSet, volume_pi_pi,
        Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc]
      rfl
lemma angular_real_strip_le {v : Plane} (hv : 1 ≤ ‖v‖) {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |⟪v, x⟫| ≤ a} ≤ 4 * a := by
  let w : Plane := EuclideanSpace.single 0 ‖v‖
  let g := (ℝ ∙ (w - v))ᗮ.reflection
  have hg : g w = v := Submodule.reflection_sub (by simp [w])
  rw [← (measurePreserving_angular g).measureReal_preimage
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet]
  refine le_trans (measureReal_mono ?_) (angular_real_strip_fst ha)
  intro x hx
  change |⟪v, g x⟫| ≤ a at hx
  refine (le_mul_of_one_le_left (abs_nonneg _) hv).trans ?_
  rw [← hg, LinearIsometryEquiv.inner_map_map] at hx
  simpa [w, EuclideanSpace.inner_single_left, abs_mul] using hx
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Polar ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma lintegral_polar {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ θ, ∫⁻ r in Set.Ioi (0 : ℝ),
      2 * ENNReal.ofReal r * f (r • θ) ∂volume ∂angular := by
  let e := homeomorphUnitSphereProd Plane
  let F := fun z => f (e.symm z).val
  have he := (volume : Measure Plane).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp [Plane]] at he
  have hF : Measurable F := by unfold F; fun_prop
  have H := he.lintegral_comp hF
  simp only [F, e, Homeomorph.symm_apply_apply] at H
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    at H
  rw [H, lintegral_prod _ hF.aemeasurable, angular_def, lintegral_smul_measure,
    lintegral_map (by fun_prop) measurable_subtype_coe, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun θ => ?_
  change ∫⁻ r : Set.Ioi (0 : ℝ), f (r.val • θ.val) ∂Measure.volumeIoiPow 1 = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply, pow_one]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal r * f (r • θ.val)),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma polar_density {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hrel : ∀ r : ℝ, 0 < r → 2 * r * g r = h r) :
    (volume : Measure Plane).withDensity (fun x => ENNReal.ofReal (g ‖x‖)) =
      (angular.prod ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (h r)))).map (fun x => x.2 • x.1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_polar (by fun_prop), lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_norm_angular] with θ hθ
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  rw [← hrel _ hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ← mul_assoc]
lemma radial_eq_density :
    radial = volume.withDensity (fun x => ENNReal.ofReal (2 * ‖x‖ ^ 3)⁻¹) := by
  rw [radial_def]
  refine (polar_density (g := fun r => (2 * r ^ 3)⁻¹) (by fun_prop) (by fun_prop) ?_).symm
  intro r hr
  field_simp
instance : SigmaFinite radial := by
  rw [radial_eq_density]
  infer_instance
lemma radial_ac : radial ≪ volume := by
  rw [radial_eq_density]
  exact withDensity_absolutelyContinuous _ _
open scoped RealInnerProductSpace in
lemma ae_inner_ne_radial (v : Plane) {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ x ∂radial, ⟪v, x⟫ ≠ b := by
  rw [ae_iff]
  simp only [not_not, ne_eq]
  apply radial_ac
  let s : AffineSubspace ℝ Plane := ⟨{x | ⟪v, x⟫ = b}, by
    intro c x y z hx hy hz
    rw [Set.mem_ofPred] at hx hy hz ⊢
    rw [vsub_eq_sub, vadd_eq_add, inner_add_right, real_inner_smul_right, inner_sub_right,
      hx, hy, hz, sub_self, mul_zero, zero_add]⟩
  refine Measure.addHaar_affineSubspace _ s fun h => ?_
  have : (0 : Plane) ∈ s := by simp [h]
  exact hb ((show ⟪v, (0 : Plane)⟫ = b from this).symm.trans (inner_zero_right _))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Radial ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
instance : SigmaFinite rayMeasure := by unfold rayMeasure; infer_instance
lemma ae_pos_ray : ∀ᵐ r ∂rayMeasure, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
lemma setIntegral_ray {s : Set ℝ} (hs : MeasurableSet s) (hpos : s ⊆ Set.Ioi 0)
    (f : ℝ → ℝ) :
    ∫ r in s, f r ∂rayMeasure = ∫ r in s, (r ^ 2)⁻¹ * f r := by
  rw [rayMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs, Measure.restrict_restrict hs,
    Set.inter_eq_self_of_subset_left hpos]
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]
lemma rayMeasure_Ioi {a : ℝ} (ha : 0 < a) :
    rayMeasure (Set.Ioi a) = ENNReal.ofReal a⁻¹ := by
  have h : rayMeasure.real (Set.Ioi a) = a⁻¹ := by
    have key := setIntegral_ray measurableSet_Ioi (Set.Ioi_subset_Ioi ha.le) (fun _ => 1)
    simp only [mul_one, setIntegral_const, smul_eq_mul] at key
    rw [key]
    convert! integral_Ioi_rpow_of_lt (a := -2) (by norm_num) ha using 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [Real.rpow_neg (ha.trans hx).le, Real.rpow_ofNat]
    · norm_num
      rw [Real.rpow_neg ha.le, Real.rpow_one]
  have fin : rayMeasure (Set.Ioi a) ≠ ∞ := by
    intro he
    rw [Measure.real, he, ENNReal.toReal_top] at h
    exact (inv_pos.mpr ha).ne h
  rw [← h, Measure.real, ENNReal.ofReal_toReal fin]
lemma radial_tail {ρ : Plane → ℝ} (hc : Continuous ρ)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x) {a : ℝ} (ha : 0 < a) :
    radial {x | a < ρ x} = ENNReal.ofReal ((∫ x, max (ρ x) 0 ∂angular) / a) := by
  have ms := measurableSet_lt (measurable_const (a := a)) hc.measurable
  rw [radial_def, Measure.map_apply (by fun_prop) ms, Measure.prod_apply (ms.preimage (by fun_prop)),
    ← integral_div,
    ofReal_integral_eq_lintegral_ofReal (Continuous.integrable_angular (by fun_prop))
      (.of_forall fun _ => div_nonneg (le_max_right _ _) ha.le)]
  refine lintegral_congr fun x => ?_
  change rayMeasure {r | a < ρ (r • x)} = ENNReal.ofReal (max (ρ x) 0 / a)
  rcases le_or_gt (ρ x) 0 with h | h
  · rw [max_eq_right h, zero_div, ENNReal.ofReal_zero, ← measure_empty (μ := rayMeasure)]
    refine measure_congr ?_
    filter_upwards [ae_pos_ray] with r hr
    have : ¬ a < ρ (r • x) := by
      rw [hom r hr]
      exact not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hr.le h).trans ha.le)
    exact eq_false this
  · rw [max_eq_left h.le, ← inv_div, ← rayMeasure_Ioi (div_pos ha h)]
    refine measure_congr ?_
    filter_upwards [ae_pos_ray] with r hr
    change (a < ρ (r • x)) = (a / ρ x < r)
    rw [hom r hr, div_lt_iff₀ h]
open scoped Topology in
lemma radial_lt_top {s : Set Plane} (hs : sᶜ ∈ 𝓝 (0 : Plane)) : radial s < ∞ := by
  obtain ⟨a, ha, h⟩ := Metric.mem_nhds_iff.mp hs
  have sub : s ⊆ {x | a / 2 < ‖x‖} := by
    intro x hx
    by_contra! hn
    have : ‖x‖ < a := (le_of_not_gt hn).trans_lt (half_lt_self ha)
    exact h (Metric.mem_ball.mpr (by rwa [dist_zero_right])) hx
  refine (measure_mono sub).trans_lt ?_
  rw [radial_tail continuous_norm (by
    intro r hr x; rw [norm_smul, Real.norm_of_nonneg hr.le]) (half_pos ha)]
  exact ENNReal.ofReal_lt_top
lemma integrable_radial_iff {f : Plane → ℝ} (hf : Measurable f) :
    Integrable f radial ↔
      (∀ᵐ θ ∂angular, Integrable (fun r => f (r • θ)) rayMeasure) ∧
      Integrable (fun θ => ∫ r, ‖f (r • θ)‖ ∂rayMeasure) angular := by
  rw [radial_def, integrable_map_measure hf.aestronglyMeasurable (by fun_prop),
    integrable_prod_iff (by exact (hf.comp (by fun_prop)).aestronglyMeasurable)]
  rfl
lemma integral_radial_aux {f : Plane → ℝ} (hf : Integrable f radial) :
    Integrable (fun θ => ∫ r, f (r • θ) ∂rayMeasure) angular ∧
      (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular := by
  rw [radial_def] at hf ⊢
  have h := (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp hf
  exact ⟨h.integral_prod_left,
    (integral_map (by fun_prop) hf.aestronglyMeasurable).trans (integral_prod _ h)⟩
lemma integral_radial {f : Plane → ℝ} (hf : Integrable f radial) :
    (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular :=
  (integral_radial_aux hf).2
lemma setIntegral_Icc_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Set.Icc a b, r ∂rayMeasure = Real.log b - Real.log a := by
  rw [setIntegral_ray measurableSet_Icc (fun r hr => ha.trans_le hr.1)]
  simp_rw [show ∀ r : ℝ, (r ^ 2)⁻¹ * r = r⁻¹ from fun r => by
    by_cases h : r = 0
    · simp [h]
    · field_simp]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab), Real.log_div (ha.trans_le hab).ne' ha.ne']
lemma integrableOn_Icc_ray {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r => r) (Set.Icc a b) rayMeasure := by
  refine IntegrableOn.of_bound ?_ (by fun_prop) b ?_
  · have : Set.Icc a b ⊆ Set.Ioi (a / 2) := fun _ h => (half_lt_self ha).trans_le h.1
    refine (measure_mono this).trans_lt ?_
    rw [rayMeasure_Ioi (half_pos ha)]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa [Real.norm_of_nonneg (ha.le.trans hr.1)] using hr.2
private lemma shell_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0)
    (x : Plane) :
    let g := (ρ ⁻¹' Set.Icc a b).indicator f
    Integrable (fun r => g (r • x)) rayMeasure ∧
      (∫ r, g (r • x) ∂rayMeasure) = (Real.log b - Real.log a) * f x := by
  classical
  intro g
  obtain h | h := le_or_gt (ρ x) 0
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure] 0 := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hf r hr, hf0 x h]
    refine ⟨(integrable_zero _ _ _).congr he.symm, ?_⟩
    rw [integral_congr_ae he, hf0 x h]
    simp
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure]
        (Set.Icc (a / ρ x) (b / ρ x)).indicator (fun r => r * f x) := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hρ r hr, hf r hr, div_le_iff₀ h, le_div_iff₀ h]
    constructor
    · refine Integrable.congr ((integrable_indicator_iff measurableSet_Icc).mpr ?_) he.symm
      exact (integrableOn_Icc_ray (div_pos ha h)).mul_const _
    · rw [integral_congr_ae he, integral_indicator measurableSet_Icc,
        integral_mul_const, setIntegral_Icc_ray (div_pos ha h)
          (div_le_div_of_nonneg_right hab h.le),
        Real.log_div (ha.trans_le hab).ne' h.ne', Real.log_div ha.ne' h.ne',
        sub_sub_sub_cancel_right]
lemma shell_integral_of_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ f : Plane → ℝ} (mρ : Measurable ρ) (mf : Measurable f) (if' : Integrable f angular)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular := by
  let h := shell_ray ha hab hρ hf hf0
  have ms := mρ (measurableSet_Icc (a := a) (b := b))
  have hi : Integrable ((ρ ⁻¹' Set.Icc a b).indicator f) radial := by
    rw [integrable_radial_iff (mf.indicator ms)]
    refine ⟨.of_forall fun x => (h x).1, ?_⟩
    refine (if'.norm.const_mul (Real.log b - Real.log a)).congr (.of_forall fun x => ?_)
    simpa only [norm_indicator_eq_indicator_norm] using (shell_ray ha hab (f := fun x => ‖f x‖) hρ
      (fun r hr x => by rw [hf r hr, norm_mul, Real.norm_of_nonneg hr.le])
      (fun x hx => by rw [hf0 x hx, norm_zero]) x).2.symm
  refine ⟨(integrable_indicator_iff ms).mp hi, ?_⟩
  rw [← integral_indicator ms, integral_radial hi, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => (h x).2)
lemma shell_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (cρ : Continuous ρ) (cf : Continuous f)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular :=
  shell_integral_of_integrable ha hab cρ.measurable cf.measurable cf.integrable_angular hρ hf hf0
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hyperbolic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real Filter Set
open scoped Topology
def axis (t x : ℝ) : ℝ := 1 / (4 * t ^ 2 * sinh (x / (2 * t)) ^ 2)
def tail (t x : ℝ) : ℝ := (1 / (exp (x / t) - 1)) / t
def potential (t x : ℝ) : ℝ := -log (1 - exp (-(x / t)))
variable {t x : ℝ}
theorem kernel_nonneg (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ kernel t x := by
  unfold kernel
  have : 0 ≤ sinh (x / (2 * t)) := sinh_nonneg_iff.mpr (by positivity)
  positivity
theorem hasDerivAt_neg_axis (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -axis t x) (2 * π * x * kernel t x) x := by
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! ((hasDerivAt_const x (1 : ℝ)).div
    (((((hasDerivAt_id' x).div_const (2 * t)).sinh).fun_pow 2).const_mul (4 * t ^ 2))
    (by dsimp; positivity)).neg using 1
  unfold kernel
  field_simp
  ring
theorem hasDerivAt_neg_tail (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -tail t x) (axis t x) x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hs : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! (((hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_id' x).div_const t).exp.sub_const 1) he.ne').div_const t).neg using 1
  unfold axis
  field_simp
  rw [sinh_eq, exp_neg, show exp (x / t) = exp (x / (2 * t)) ^ 2 by
    rw [← exp_nat_mul]; congr 1; ring]
  field_simp
  ring
theorem tail_nonneg (ht : 0 < t) (hx : 0 < x) : 0 ≤ tail t x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  unfold tail
  positivity
theorem hasDerivAt_neg_potential (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -potential t x) (tail t x) x := by
  have h : 0 < x / t := by positivity
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have he' : 0 < 1 - exp (-(x / t)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
  simp only [potential, neg_neg]
  convert! (((hasDerivAt_id' x).div_const t).neg.exp.const_sub 1).log he'.ne' using 1
  unfold tail
  dsimp
  field_simp
  rw [exp_neg]
  field_simp
theorem tendsto_axis (ht : 0 < t) : Tendsto (axis t) atTop (𝓝 0) := by
  have hs : Tendsto sinh atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact self_le_sinh_iff.mpr hx
  refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) ?_)
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (hs.comp (tendsto_id.atTop_div_const (by positivity)))
theorem tendsto_tail (ht : 0 < t) : Tendsto (tail t) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right _ (-1) (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const ht)))
  unfold tail
  simpa [sub_eq_add_neg] using h.div_const t
theorem tendsto_potential (ht : 0 < t) : Tendsto (potential t) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const ht))
  unfold potential
  simpa using ((h.const_sub 1).log (by norm_num)).neg
private theorem mul_cosh_le (hx : 0 ≤ x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  let r (x : ℝ) := cosh x ^ (1 / 3 : ℝ)
  have rc (x) : r x ^ 3 = cosh x := by
    unfold r
    rw [← rpow_mul_natCast (cosh_pos x).le]; norm_num
  have rp (x) : 0 < r x := rpow_pos_of_pos (cosh_pos x) _
  have rd (x) : HasDerivAt r (sinh x * (1 / 3) * (r x / cosh x)) x := by
    convert! (hasDerivAt_cosh x).rpow_const (p := 1 / 3) (.inl (cosh_pos x).ne') using 1
    rw [rpow_sub_one (cosh_pos x).ne']
  have d (x) : HasDerivAt (fun x => sinh x / r x - x)
      ((r x ^ 2 - 1) ^ 2 * (2 * r x ^ 2 + 1) / (3 * cosh x * r x)) x := by
    convert! ((hasDerivAt_sinh x).div (rd x) (rp x).ne').sub (hasDerivAt_id' x) using 1
    rw [← rc]
    have := rp x
    field_simp
    have h := cosh_sq_sub_sinh_sq x
    rw [← rc] at h
    linear_combination -h
  have h := monotone_of_hasDerivAt_nonneg d (fun x => by have := rp x; dsimp; positivity) hx
  simp only [sinh_zero, zero_div, sub_zero, sub_nonneg] at h
  rw [← rc, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hx (rp x).le) ((le_div_iff₀ (rp x)).mp h) _
theorem kernel_le (ht : 0 < t) (hx : 0 < x) :
    kernel t x ≤ 1 / (π * x ^ 4) := by
  have hy : 0 < x / (2 * t) := by positivity
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr hy
  have h := mul_cosh_le hy.le
  unfold kernel
  field_simp at h ⊢
  linear_combination h
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Projection ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {t a x : ℝ}
private theorem ftc {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -f x) (g x) x)
    (hp : ∀ x ∈ Ioi a, 0 ≤ g x) (hl : Tendsto f atTop (𝓝 0)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (g x) = ENNReal.ofReal (f a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hl.neg)
    ((ae_restrict_mem measurableSet_Ioi).mono hp), integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl.neg]
  simp
private theorem radial_sq {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (f (y ^ 2 + z ^ 2)) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (2 * π * r * f (r ^ 2)) := by
  rw [← lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.1 ^ 2 + p.2 ^ 2))) (by fun_prop),
    ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm, polarCoord_target]
  simp only [polarCoord_symm_apply, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, smul_eq_mul]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  dsimp only
  rw [setLIntegral_const, volume_Ioo, sub_neg_eq_add, ← two_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π * r), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π)]
  ac_rfl
private theorem measurable_kernel (t) : Measurable (kernel t) := by
  unfold kernel
  fun_prop
private theorem lintegral_kernel (ht : 0 < t) (hx : x ≠ 0) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(x ^ 2 + y ^ 2 + z ^ 2))) =
      ENNReal.ofReal (axis t |x|) := by
  simp_rw [add_assoc]
  rw [radial_sq (f := fun r => kernel t (√(x ^ 2 + r))) ((measurable_kernel t).comp (by fun_prop)),
    ftc (f := fun r => axis t (√(x ^ 2 + r ^ 2)))]
  · simp [sqrt_sq_eq_abs]
  · intro r hr
    have h : 0 < x ^ 2 + r ^ 2 := by positivity
    convert! (hasDerivAt_neg_axis ht (sqrt_pos_of_pos h)).comp r
      ((((hasDerivAt_id' r).fun_pow 2).const_add (x ^ 2)).sqrt h.ne') using 1
    dsimp
    field_simp
  · intro r (hr : 0 < r)
    exact mul_nonneg (by positivity) (kernel_nonneg ht (sqrt_nonneg _))
  · exact (tendsto_axis ht).comp (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop (by decide))))
variable {u : Plane}
private theorem coordinates (hu : ‖u‖ = 1) {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ P, f ⟪u, P⟫ (‖P‖ ^ 2) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x (x ^ 2 + y ^ 2) := by
  obtain ⟨e, he⟩ : ∃ e : Plane ≃ₗᵢ[ℝ] ℂ, e u = 1 := by
    let e := Complex.orthonormalBasisOneI.repr.symm
    exact ⟨e.trans (ℝ ∙ (e u - 1))ᗮ.reflection, Submodule.reflection_sub (by simp [hu])⟩
  have hm : Measurable (fun p : ℝ × ℝ => f p.1 (p.1 ^ 2 + p.2 ^ 2)) :=
    hf.comp (f := fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
  rw [← lintegral_prod _ hm.aemeasurable, ← Measure.volume_eq_prod,
    ← (Complex.volume_preserving_equiv_real_prod.comp e.measurePreserving).lintegral_comp hm]
  refine lintegral_congr fun P => ?_
  rw [← e.inner_map_map, he, Complex.inner, map_one, mul_one, ← e.norm_map P,
    Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  rfl
private theorem measurable_int_kernel (t : ℝ) :
    Measurable (fun r : ℝ => ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) :=
  Measurable.lintegral_prod_right'
    (f := fun p : ℝ × ℝ => ENNReal.ofReal (kernel t (√(p.1 + p.2 ^ 2))))
    (ENNReal.measurable_ofReal.comp ((measurable_kernel t).comp
      (Real.continuous_sqrt.measurable.comp (measurable_fst.add (measurable_snd.pow_const 2)))))
theorem measurable_density (t) : Measurable (density t) :=
  (measurable_int_kernel t).comp (continuous_norm.measurable.pow_const 2)
theorem projection (ht : 0 < t) (hu : ‖u‖ = 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f ⟪u, P⟫ ∂(bose t) = ∫⁻ x, ENNReal.ofReal (axis t |x|) * f x := by
  rw [bose_def ht, lintegral_withDensity_eq_lintegral_mul _ (measurable_density t) (by fun_prop)]
  apply (coordinates hu (f := fun x r =>
    (∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) * f x)
    (((measurable_int_kernel t).comp measurable_snd).mul (hf.comp measurable_fst))).trans
  apply lintegral_congr_ae
  have : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with x hx
  have hm_y : Measurable (fun y : ℝ => ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(x ^ 2 + y ^ 2 + z ^ 2)))) :=
    (measurable_int_kernel t).comp (measurable_const.add (measurable_id.pow_const 2))
  rw [lintegral_mul_const _ hm_y, lintegral_kernel ht hx]
theorem mass (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    bose t {P | a < ⟪u, P⟫} = ENNReal.ofReal (tail t a) := by
  have h := projection ht hu (f := (Ioi a).indicator 1) (measurable_one.indicator measurableSet_Ioi)
  simp only [← indicator_comp_right (fun P => ⟪u, P⟫),
    ← indicator_mul_right _ (fun x => ENNReal.ofReal (axis t |x|)), Pi.one_apply, mul_one] at h
  rw [lintegral_indicator measurableSet_Ioi] at h
  refine (lintegral_indicator_one (by measurability)).symm.trans (h.trans ?_)
  apply ftc _ _ (tendsto_tail ht)
  · intro x hx
    rw [abs_of_pos (ha.trans_le hx)]
    exact hasDerivAt_neg_tail ht (ha.trans_le hx)
  · intro x _
    unfold axis
    positivity
private theorem unit_hinge (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (potential t a) := by
  rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop)]
  calc
    _ = ∫⁻ x in Ioi 0, ENNReal.ofReal (tail t (x + a)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      simp only [posPart_def, lt_sup_iff, lt_sub_iff_add_lt, hx.not_gt, or_false]
      exact mass ht hu (by positivity)
    _ = _ := by
      rw [ftc (f := fun x => potential t (x + a)), zero_add]
      · intro x hx
        exact (hasDerivAt_neg_potential ht (add_pos_of_nonneg_of_pos hx ha)).comp_add_const x a
      · exact fun _ hx => tail_nonneg ht (add_pos hx ha)
      · exact (tendsto_potential ht).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
theorem lintegral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (‖u‖ * potential t (a / ‖u‖)) := by
  by_cases h : u = 0
  · simp [h, posPart_eq_zero.mpr (neg_nonpos.mpr ha.le)]
  have hu : 0 < ‖u‖ := by positivity
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hu.ne']
  rw [ENNReal.ofReal_mul hu.le, ← unit_hinge ht h1 (div_pos ha hu), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun P => ?_
  simp only [← ENNReal.ofReal_mul hu.le, posPart_def, real_inner_smul_left]
  rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hu.ne',
    mul_div_cancel₀ _ hu.ne']
theorem integrable_hinge (t : ℝ) (u : Plane) (ha : 0 < a) :
    Integrable (fun P => (⟪u, P⟫ - a)⁺) (bose t) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [bose_of_nonpos ht]
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => posPart_nonneg _)).mpr ?_⟩
  rw [lintegral_hinge ht u ha]
  exact ENNReal.ofReal_lt_top
theorem potential_nonneg (ht : 0 < t) (ha : 0 ≤ a) : 0 ≤ potential t a :=
  neg_nonneg.mpr (log_nonpos
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (sub_le_self _ (by positivity)))
theorem integral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫ P, (⟪u, P⟫ - a)⁺ ∂(bose t) = ‖u‖ * potential t (a / ‖u‖) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop),
    lintegral_hinge ht u ha, ENNReal.toReal_ofReal
      (mul_nonneg (norm_nonneg _) (potential_nonneg ht (by positivity)))]
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Radial ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Set Filter MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure
private theorem vertical {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : ℝ, ENNReal.ofReal (1 / (π * (r ^ 2 + x ^ 2) ^ 2)) =
      ENNReal.ofReal (1 / (2 * r ^ 3)) := by
  have hd x := ((hasDerivAt_id' x).div_const r).arctan
  have hm := monotone_of_hasDerivAt_nonneg hd (fun x => by dsimp; positivity)
  have hs : Function.Surjective (fun x => x/r) := fun y => ⟨y*r, mul_div_cancel_right₀ _ hr.ne'⟩
  calc
    _ = ∫⁻ θ in (fun x => arctan (x/r)) '' univ, ENNReal.ofReal (cos θ ^ 2 / (π * r ^ 3)) := by
      rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
        (fun x _ => (hd x).hasDerivWithinAt) (hm.monotoneOn _), Measure.restrict_univ]
      refine lintegral_congr (fun x => ?_)
      rw [cos_sq_arctan, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = _ := by
      rw [image_univ, show range (fun x => arctan (x/r)) = _ from hs.range_comp arctan, range_arctan,
        restrict_Ioo_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal ((show Continuous _ from ?_).integrableOn_Ioc)
          (Eventually.of_forall fun _ => by dsimp; positivity), integral_div,
        ← intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_cos_sq]
      · congr 1
        rw [cos_neg, cos_pi_div_two]
        field_simp
        ring
      · fun_prop
theorem bose_le_radial (t : ℝ) : bose t ≤ radial := by
  rcases le_or_gt t 0 with ht | ht
  · rw [bose_of_nonpos ht]
    exact bot_le
  rw [bose_def ht, radial_eq_density]
  apply withDensity_mono
  have : ∀ᵐ p : Plane ∂volume, p ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with p hp
  rw [← one_div, ← vertical (norm_pos_iff.mpr hp)]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((kernel_le ht (by positivity)).trans ?_)
  rw [show 4 = 2*2 from rfl, pow_mul, sq_sqrt (by positivity)]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hinge ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure
section
variable {p : Pair} {t : ℝ}
theorem eventually_hinge_eq_zero (hb : p.b < 0) : ∀ᶠ P in 𝓝 0, (p P)⁺ = 0 :=
  (p.lipschitz.continuous.continuousAt.eventually
    (gt_mem_nhds (by simpa using hb))).mono fun _ h => posPart_eq_zero.mpr (le_of_lt h)
theorem integrable_pair_bose (t : ℝ) (hb : p.b < 0) :
    Integrable (fun P => (p P)⁺) (bose t) := by
  simpa only [Pair.apply_def, sub_neg_eq_add] using
    integrable_hinge t p.site (neg_pos.mpr hb)
theorem integral_pair_bose (ht : 0 < t) (hb : p.b < 0) :
    ∫ P, (p P)⁺ ∂(bose t) = ‖p.site‖ * log (1 / (1 - exp (p.b / t / ‖p.site‖))) := by
  simpa only [Pair.apply_def, sub_neg_eq_add, potential, neg_div, neg_neg, one_div, log_inv,
    div_right_comm p.b t] using integral_hinge ht p.site (neg_pos.mpr hb)
def hinges (s : List Pair) : PL := (s.map fun p => p.pl⁺).sum
@[simp] theorem hinges_nil : hinges [] = 0 := by simp [hinges]
@[simp] theorem hinges_cons (p : Pair) (s : List Pair) :
    hinges (p :: s) = p.pl⁺ + hinges s := by simp [hinges]
@[simp] theorem hinges_append (s t : List Pair) :
    hinges (s ++ t) = hinges s + hinges t := by simp [hinges]
namespace BoseMeasure
inductive IsSum : PL → Prop
| zero : IsSum 0
| hinge {p : Pair} : p.b < 0 → IsSum p.pl⁺
| add {f g} : IsSum f → IsSum g → IsSum (f + g)
namespace IsSum
variable {f : PL}
theorem of_list {s : List Pair} (h : ∀ p ∈ s, p.b < 0) : IsSum (hinges s) := by
  induction s with
  | nil => rw [hinges_nil]; exact zero
  | cons p s ih =>
    simp only [List.forall_mem_cons] at h
    rw [hinges_cons]
    exact (hinge h.1).add (ih h.2)
theorem exists_list (hf : IsSum f) : ∃ s, (∀ p : Pair, p ∈ s → p.b < 0) ∧ f = hinges s := by
  induction hf with
  | zero => exact ⟨[], by simp⟩
  | @hinge p hp => exact ⟨[p], by simp [hp]⟩
  | add _ _ ih jh =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨t, ht, rfl⟩ := jh
    exact ⟨s ++ t, fun p h => (List.mem_append.mp h).elim (hs p) (ht p), (hinges_append ..).symm⟩
theorem smul (hf : IsSum f) {c : ℝ} (hc : 0 ≤ c) : IsSum (c • f) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul]
    exact zero
  induction hf with
  | zero => rw [smul_zero]; exact zero
  | @hinge p hp =>
    convert hinge (p := c • p) (mul_neg_of_pos_of_neg hc hp) using 1
    apply PL.ext; intro P
    simp [posPart_def, mul_max_of_nonneg _ _ hc.le]
  | add _ _ ih jh => rw [smul_add]; exact ih.add jh
theorem nonneg (hf : IsSum f) : 0 ≤ f := by
  induction hf with
  | zero => exact le_rfl
  | hinge _ => exact posPart_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh
theorem eventually_eq_zero (hf : IsSum f) : ∀ᶠ P in 𝓝 0, f P = 0 := by
  induction hf with
  | zero => simp
  | hinge hp => exact eventually_hinge_eq_zero hp
  | add _ _ ih jh =>
    filter_upwards [ih, jh] with P h k
    simp [h, k]
theorem integrable (hf : IsSum f) (t : ℝ) : Integrable f (bose t) := by
  induction hf with
  | zero => exact integrable_zero _ _ _
  | hinge hp => exact integrable_pair_bose t hp
  | add _ _ ih jh => exact ih.add jh
end IsSum
def buffer (a : ℝ) : PL := ∑ i, ((Pair.mk ((EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺ + (Pair.mk (-(EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺)
private theorem buffer_apply (a : ℝ) (P : Plane) :
    buffer a P = ∑ i, ((⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ - a)⁺ + (⟪-(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ - a)⁺) := by
  rw [buffer, PL.sum_apply]
  simp [posPart_def, sub_eq_add_neg]
variable {a : ℝ} {P : Plane}
theorem buffer_sum (ha : 0 < a) : IsSum (buffer a) := by
  rw [buffer, Fin.sum_univ_two]
  exact .add (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
    (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
theorem buffer_antitone : Antitone buffer := by
  intro a b hab P
  simp only [buffer_apply, posPart_def]
  gcongr
theorem buffer_zero (h : ‖P‖ ≤ a) : buffer a P = 0 := by
  have key (u : Plane) (hu : ‖u‖ = 1) : (⟪u, P⟫ - a)⁺ = 0 :=
    posPart_eq_zero.mpr (sub_nonpos.mpr ((real_inner_le_norm ..).trans (by rwa [hu, one_mul])))
  rw [buffer_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [key _ (((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one i), key _ (by rw [norm_neg, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one]), add_zero]
theorem buffer_bound (h : 4 * a ≤ ‖P‖) : ‖P‖ ≤ 2 * buffer a P := by
  have : ‖P‖ ≤ buffer a P + 2 * a := by
    nth_rw 1 [← ((EuclideanSpace.basisFun (Fin 2) ℝ)).sum_repr' P]
    refine (norm_sum_le ..).trans ?_
    rw [buffer_apply, show 2*a = ∑ _i : Fin 2, a by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one, mul_one, Real.norm_eq_abs, inner_neg_left]
    generalize ⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ = x
    exact abs_le'.mpr ⟨by linarith [le_posPart (x-a), posPart_nonneg (-x-a)],
      by linarith [le_posPart (-x-a), posPart_nonneg (x-a)]⟩
  linarith
theorem integral_buffer (ht : 0 < t) (ha : 0 < a) :
    ∫ P, buffer a P ∂(bose t) = 4 * potential t a := by
  simp_rw [buffer_apply]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => (integrable_hinge t _ ha).add (integrable_hinge t _ ha)
  calc
    _ = ∑ _i : Fin 2, (potential t a + potential t a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_add (integrable_hinge t _ ha) (integrable_hinge t _ ha),
        integral_hinge ht _ ha, integral_hinge ht _ ha, norm_neg, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one, one_mul, div_one]
    _ = _ := by rw [Fin.sum_univ_two]; ring
theorem exists_buffer {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ a > 0, ∃ c ≥ 0, ∀ P, f P ≤ c * buffer a P := by
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ C := by simpa [hz.self_of_nhds] using hC 0
  obtain ⟨r, hr, hz⟩ := Metric.eventually_nhds_iff.mp hz
  have ha : 0 < r/4 := by positivity
  refine ⟨r/4, ha, C * (1/r + 1) * 2, by positivity, fun P => ?_⟩
  rcases lt_or_ge ‖P‖ r with h | h
  · rw [hz (by simpa using h)]
    exact mul_nonneg (by positivity) ((buffer_sum ha).nonneg P)
  calc
    f P ≤ C * (1 + ‖P‖) := hC _
    _ ≤ C * ((1/r + 1) * ‖P‖) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      field_simp
      linarith
    _ ≤ C * ((1/r + 1) * (2 * buffer (r/4) P)) := by
      gcongr
      exact buffer_bound (by linarith)
    _ = _ := by ring
theorem exists_sum {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ s, IsSum s ∧ f ≤ s := by
  obtain ⟨_, ha, _, hc, h⟩ := exists_buffer hz hg
  exact ⟨_, (buffer_sum ha).smul hc, h⟩
theorem norm_le (f : PL) (hz : f 0 = 0) :
    ∃ C ≥ 0, ∀ P, ‖f P‖ ≤ C * ‖P‖ := by
  obtain ⟨C, h⟩ := f.exists_lipschitz
  exact ⟨C, C.coe_nonneg, fun P => by simpa [hz] using h.dist_le_mul P 0⟩
theorem linear_growth (f : PL) (hz : f 0 = 0) :
    ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖) := by
  obtain ⟨C, hc, h⟩ := norm_le f hz
  exact ⟨C, fun P => (h P).trans (by gcongr; linarith)⟩
end BoseMeasure
theorem integrable_bose_of_le {f : Plane → ℝ} (hm : Measurable f)
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖)) (t : ℝ) :
    Integrable f (bose t) := by
  obtain ⟨_, hs, h⟩ := exists_sum (f := fun P => ‖f P‖)
    (hz.mono fun _ h => norm_eq_zero.mpr h) hg
  exact (hs.integrable t).mono' hm.aestronglyMeasurable (Eventually.of_forall h)
theorem PL.integrable_bose (h : PL) (h0 : ∀ᶠ P in 𝓝 0, h P = 0) (t : ℝ) :
    Integrable h (bose t) :=
  integrable_bose_of_le h.continuous.measurable h0 (linear_growth h h0.self_of_nhds) t
theorem integrable_hinges {s : List Pair} (hs : ∀ p ∈ s, p.b < 0) (t : ℝ) :
    Integrable (hinges s) (bose t) :=
  (IsSum.of_list hs).integrable t
end
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Cvx ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL
variable {ι : Type*} {f g : PL} {a : ℝ}
lemma cvx_zero : Cvx 0 := Pair.pl_zero ▸ (0 : Pair).cvx
lemma cvx_const (a) : (const a).Cvx := by
  convert (Pair.mk 0 a).cvx
  apply PL.ext; intro _; simp
lemma Cvx.sup (hf : f.Cvx) (hg : g.Cvx) : (f ⊔ g).Cvx := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf
  obtain ⟨t, ht, rfl⟩ := hg
  exact ⟨s ∪ t, hs.mono Finset.subset_union_left, (Finset.sup'_union hs ht _).symm⟩
lemma cvx_sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (hf : ∀ i ∈ s, (f i).Cvx) : (s.sup' hs f).Cvx :=
  Finset.sup'_induction hs _ (fun _ h _ k => h.sup k) hf
lemma cvx_sup'_pl {s : Finset Pair} (hs : s.Nonempty) :
    (s.sup' hs Pair.pl).Cvx := ⟨_, _, rfl⟩
lemma Cvx.induction {motive : ∀ f : PL, f.Cvx → Prop} (hf : f.Cvx)
    (pair : ∀ p : Pair, motive p.pl p.cvx)
    (sup : ∀ f g hf hg, motive f hf → motive g hg → motive (f ⊔ g) (hf.sup hg)) :
    motive f hf := by
  obtain ⟨s, hs, rfl⟩ := hf
  have : ∃ h, motive (s.sup' hs Pair.pl) h := by
    apply Finset.sup'_induction hs _ (p := fun f => ∃ h, motive f h)
    · rintro f ⟨hf, hf'⟩ g ⟨hg, hg'⟩
      exact ⟨_, sup f g hf hg hf' hg'⟩
    · exact fun i _ => ⟨_, pair i⟩
  exact this.choose_spec
lemma Cvx.add (hf : f.Cvx) (hg : g.Cvx) : (f + g).Cvx := by
  induction hf using Cvx.induction with
  | pair p =>
    induction hg using Cvx.induction with
    | pair q => rw [← Pair.pl_add]; exact Pair.cvx _
    | sup _ _ _ _ h k => rw [add_sup]; exact h.sup k
  | sup _ _ _ _ h k => rw [sup_add]; exact h.sup k
lemma cvx_sum {s : Finset ι} {f : ι → PL} (hf : ∀ i ∈ s, (f i).Cvx) :
    (∑ i ∈ s, f i).Cvx :=
  Finset.sum_induction _ _ (fun _ _ => Cvx.add) cvx_zero hf
lemma Cvx.sub_pair (hf : f.Cvx) (p : Pair) : (f - p.pl).Cvx := by
  rw [sub_eq_add_neg, ← Pair.pl_neg]
  exact hf.add (Pair.cvx _)
lemma Cvx.sub_const (hf : f.Cvx) (a) : (f - const a).Cvx := by
  rw [sub_eq_add_neg]
  exact hf.add (cvx_const (-a))
lemma Cvx.smul (hf : f.Cvx) (ha : 0 ≤ a) : (a • f).Cvx := by
  induction hf using Cvx.induction with
  | pair p => rw [← Pair.pl_smul]; exact Pair.cvx _
  | sup _ _ _ _ h k =>
    convert h.sup k
    apply PL.ext; intro _; exact mul_max_of_nonneg _ _ ha
lemma Cvx.preScale (hf : f.Cvx) (a) : (f.preScale a).Cvx := by
  induction hf using Cvx.induction with
  | pair p =>
    convert (Pair.mk (a • p.site) p.b).cvx
    apply PL.ext; intro _
    simp [Pair.apply_def, real_inner_smul_left, real_inner_smul_right]
  | sup _ _ _ _ h k => exact h.sup k
lemma Cvx.rescale (hf : f.Cvx) (ha : 0 ≤ a) : (f.rescale a).Cvx :=
  (hf.preScale a).smul (inv_nonneg.mpr ha)
lemma Cvx.exists_pair_le (hf : f.Cvx) (P : Plane) :
    ∃ p : Pair, p.pl ≤ f ∧ p P = f P := by
  obtain ⟨s, hs, rfl⟩ := hf
  rw [sup'_apply]
  obtain ⟨p,hp,e⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
  exact ⟨p, Finset.le_sup' _ hp, e.symm⟩
lemma Cvx.le_iff (hf : f.Cvx) : f ≤ g ↔ ∀ p : Pair, p.pl ≤ f → p.pl ≤ g := by
  refine ⟨fun h _ k => k.trans h, fun h P => ?_⟩
  obtain ⟨p,hp,e⟩ := hf.exists_pair_le P
  exact e ▸ (h _ hp P : p P ≤ g P)
lemma Cvx.convexOn (hf : f.Cvx) : ConvexOn ℝ Set.univ f := by
  induction hf using Cvx.induction with
  | pair p =>
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ e
    simp only [Pair.pl_apply, Pair.apply_def, inner_add_right, real_inner_smul_right, smul_eq_mul]
    apply le_of_eq
    linear_combination -p.b * e
  | sup _ _ _ _ h k => exact h.sup k
lemma exists_cvx_add (f : PL) : ∃ g : PL, g.Cvx ∧ (f + g).Cvx := by
  have join {f g u v : PL} (hu : u.Cvx) (hv : v.Cvx) (hf : (f + u).Cvx) (hg : (g + v).Cvx) :
      ((f ⊔ g) + (u + v)).Cvx := by
    rw [sup_add, ← add_assoc f, add_comm u v, ← add_assoc g]
    exact (hf.add hv).sup (hg.add hu)
  induction f using PL.induction with
  | pair p => exact ⟨0, cvx_zero, by simpa using p.cvx⟩
  | sup _ _ h k =>
    obtain ⟨u,hu,hf⟩ := h
    obtain ⟨v,hv,hg⟩ := k
    exact ⟨u + v, hu.add hv, join hu hv hf hg⟩
  | inf f g h k =>
    obtain ⟨u,hu,hf⟩ := h
    obtain ⟨v,hv,hg⟩ := k
    refine ⟨(f ⊔ g) + (u + v), join hu hv hf hg, ?_⟩
    rw [← add_assoc, inf_add_sup, add_add_add_comm]
    exact hf.add hg
lemma exists_cvx_sub (f : PL) : ∃ g h : PL, g.Cvx ∧ h.Cvx ∧ f = g - h := by
  obtain ⟨g,hg,hf⟩ := f.exists_cvx_add
  exact ⟨_, _, hf, hg, (add_sub_cancel_right ..).symm⟩
lemma exists_inf'_cvx (f : PL) :
    ∃ (s : Finset PL) (hs : s.Nonempty), (∀ g ∈ s, Cvx g) ∧ f = s.inf' hs id := by
  classical
  obtain ⟨g,h,hg,hh,rfl⟩ := f.exists_cvx_sub
  obtain ⟨s,hs,rfl⟩ := hh
  refine ⟨s.image (fun p => g - p.pl), hs.image _, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg.sub_pair p
  · rw [Finset.inf'_image, Function.id_comp]
    apply le_antisymm
    · refine Finset.le_inf' _ _ (fun p hp => sub_le_sub_left ?_ _)
      exact Finset.le_sup' _ hp
    · rw [le_sub_comm, Finset.sup'_le_iff]
      intro p hp
      rw [le_sub_comm]
      exact Finset.inf'_le (fun p => g - p.pl) hp
lemma inf_induction {motive : PL → Prop} (f : PL)
    (base : ∀ f : PL, f.Cvx → motive f)
    (inf : ∀ f g, motive f → motive g → motive (f ⊓ g)) : motive f := by
  obtain ⟨s, hs, h, rfl⟩ := f.exists_inf'_cvx
  exact Finset.inf'_induction _ _ (fun _ h _ k => inf _ _ h k) (fun _ hi => base _ (h _ hi))
lemma homog_zero : Homog 0 := fun _ _ _ => by simp
namespace Homog
lemma apply_zero (hf : f.Homog) : f 0 = 0 := by simpa using hf 0 le_rfl 0
lemma add (hf : f.Homog) (hg : g.Homog) : (f + g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_add]
lemma neg (hf : f.Homog) : (-f).Homog := by
  intro c hc P; simp [hf c hc]
lemma sub (hf : f.Homog) (hg : g.Homog) : (f - g).Homog := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg
lemma smul (hf : f.Homog) (a : ℝ) : (a • f).Homog := by
  intro c hc P; simp only [smul_apply, hf c hc]; ring
lemma sup (hf : f.Homog) (hg : g.Homog) : (f ⊔ g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_max_of_nonneg _ _ hc]
lemma inf (hf : f.Homog) (hg : g.Homog) : (f ⊓ g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_min_of_nonneg _ _ hc]
lemma rescale_eq (hf : f.Homog) (ha : 0 < a) : f.rescale a = f := by
  apply PL.ext; intro _
  simp only [rescale_apply, hf _ ha.le]
  field_simp
end Homog
lemma homog_sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (hf : ∀ i ∈ s, (f i).Homog) : (s.sup' hs f).Homog :=
  Finset.sup'_induction hs _ (fun _ h _ k => h.sup k) hf
lemma homog_inf' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (hf : ∀ i ∈ s, (f i).Homog) : (s.inf' hs f).Homog :=
  Finset.inf'_induction hs _ (fun _ h _ k => h.inf k) hf
lemma homog_sum {s : Finset ι} {f : ι → PL} (hf : ∀ i ∈ s, (f i).Homog) :
    (∑ i ∈ s, f i).Homog :=
  Finset.sum_induction _ _ (fun _ _ => Homog.add) homog_zero hf
open Filter Topology
def IsRec (f g : PL) : Prop :=
  ∀ P, Tendsto (fun t => f.rescale t P) atTop (𝓝 (g P))
lemma Homog.isRec (hf : f.Homog) : IsRec f f := by
  intro P
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hf.rescale_eq ht]
lemma isRec_pair (p : Pair) : IsRec p.pl (Pair.mk p.site 0).pl := by
  intro P
  simp only [rescale_apply, Pair.pl_apply, Pair.apply_def,
    real_inner_smul_right]
  refine (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (a := p.b) tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [id_eq]
  field_simp
lemma IsRec.sup {h k : PL} (hf : IsRec f g) (hh : IsRec h k) :
    IsRec (f ⊔ h) (g ⊔ k) := by
  intro P
  refine ((hf P).max (hh P)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [rescale_apply, sup_apply, max_div_div_right ht]
lemma IsRec.inf {h k : PL} (hf : IsRec f g) (hh : IsRec h k) :
    IsRec (f ⊓ h) (g ⊓ k) := by
  intro P
  refine ((hf P).min (hh P)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [rescale_apply, inf_apply, min_div_div_right ht]
lemma exists_isRec (f : PL) : ∃ g, IsRec f g := by
  induction f using PL.induction with
  | pair p => exact ⟨_, isRec_pair p⟩
  | sup _ _ h k => exact ⟨_, h.choose_spec.sup k.choose_spec⟩
  | inf _ _ h k => exact ⟨_, h.choose_spec.inf k.choose_spec⟩
def recession (f : PL) : PL := f.exists_isRec.choose
lemma isRec_recession (f : PL) : IsRec f f.recession := f.exists_isRec.choose_spec
lemma IsRec.recession_eq (h : IsRec f g) : f.recession = g :=
  PL.ext fun P => tendsto_nhds_unique (f.isRec_recession P) (h P)
lemma Homog.recession_eq (hf : f.Homog) : f.recession = f := hf.isRec.recession_eq
lemma recession_pair (p : Pair) : p.pl.recession = (Pair.mk p.site 0).pl :=
  (isRec_pair p).recession_eq
lemma recession_sup (f g : PL) : (f ⊔ g).recession = f.recession ⊔ g.recession :=
  (f.isRec_recession.sup g.isRec_recession).recession_eq
lemma recession_inf (f g : PL) : (f ⊓ g).recession = f.recession ⊓ g.recession :=
  (f.isRec_recession.inf g.isRec_recession).recession_eq
lemma recession_add (f g : PL) : (f + g).recession = f.recession + g.recession := by
  apply IsRec.recession_eq
  intro P
  simpa only [rescale_apply, add_apply, add_div] using
    (f.isRec_recession P).add (g.isRec_recession P)
def recessionLat : LatticeHom PL PL where
  toFun := recession
  map_sup' := recession_sup
  map_inf' := recession_inf
lemma recession_sup' {s : Finset ι} (hs : s.Nonempty) (f : ι → PL) :
    (s.sup' hs f).recession = s.sup' hs (fun i => (f i).recession) :=
  map_finset_sup' recessionLat hs f
lemma recession_inf' {s : Finset ι} (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).recession = s.inf' hs (fun i => (f i).recession) :=
  map_finset_inf' recessionLat hs f
lemma homog_recession (f : PL) : f.recession.Homog := by
  induction f using PL.induction with
  | pair p => rw [recession_pair]; exact Pair.homog _ rfl
  | sup _ _ h k => rw [recession_sup]; exact h.sup k
  | inf _ _ h k => rw [recession_inf]; exact h.inf k
lemma Cvx.recession (hf : f.Cvx) : f.recession.Cvx := by
  induction hf using Cvx.induction with
  | pair p => rw [recession_pair]; exact Pair.cvx _
  | sup _ _ _ _ h k => rw [recession_sup]; exact h.sup k
lemma Homog.exists_cvx_add (hf : f.Homog) :
    ∃ g : PL, g.Cvx ∧ g.Homog ∧ (f + g).Cvx := by
  obtain ⟨g,hg,hfg⟩ := f.exists_cvx_add
  refine ⟨_, hg.recession, g.homog_recession, ?_⟩
  simpa only [recession_add, hf.recession_eq] using hfg.recession
lemma Cvx.exists_lin (hf : f.Cvx) (hf' : f.Homog) :
    ∃ (s : Finset Plane) (hs : s.Nonempty), f = s.sup' hs (fun x => (Pair.mk x 0).pl) := by
  classical
  obtain ⟨s,hs,rfl⟩ := hf
  refine ⟨s.image Pair.site, hs.image _, ?_⟩
  rw [← hf'.recession_eq, recession_sup', Finset.sup'_image]
  simp only [recession_pair, Function.comp_def]
lemma Homog.exists_inf'_cvx (hf : f.Homog) :
    ∃ (s : Finset PL) (hs : s.Nonempty), (∀ g ∈ s, Cvx g ∧ Homog g) ∧ f = s.inf' hs id := by
  classical
  obtain ⟨s,hs,h,rfl⟩ := f.exists_inf'_cvx
  refine ⟨s.image recession, hs.image _, ?_, ?_⟩
  · intro _ hg
    obtain ⟨g,hg',rfl⟩ := Finset.mem_image.mp hg
    exact ⟨(h _ hg').recession, g.homog_recession⟩
  · rw [← hf.recession_eq, recession_inf', Finset.inf'_image]
    rfl
end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Affine ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
variable (M : Mask)
@[simp]
lemma shift_headProfile_apply (c : ℝ) (x : Plane) :
    (M.shift c).headProfile x = M.headProfile x + c := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp
@[simp]
lemma scale_headProfile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).headProfile x = r * M.headProfile x := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp
lemma shift_sideFacet (c : ℝ) (y : M.Y) (j : Option (M.J y)) :
    (M.shift c).sideFacet y j = M.sideFacet y j + ⟨0, c⟩ := by
  cases j <;> rfl
lemma scale_sideFacet (r : ℝ) (hr : 0 < r) (y : M.Y) (j : Option (M.J y)) :
    (M.scale r hr).sideFacet y j = r • M.sideFacet y j := by
  cases j <;> rfl
@[simp]
lemma shift_sideProfile_apply (c : ℝ) (y : M.Y) (x : Plane) :
    (M.shift c).sideProfile y x = M.sideProfile y x + c := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp [shift_sideFacet]
@[simp]
lemma shift_clause_apply (c : ℝ) (k : Option M.Y) (x : Plane) :
    (M.shift c).clause k x = M.clause k x + c := by
  cases k with
  | none => exact M.shift_headProfile_apply c x
  | some y => exact M.shift_sideProfile_apply c y x
@[simp]
lemma shift_profile_apply (c : ℝ) (x : Plane) :
    (M.shift c).profile x = M.profile x + c := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp
lemma shift_row (c : ℝ) (y : M.Y) :
    (M.shift c).row y = M.row y + ⟨0, c⟩ := rfl
@[simp]
lemma scale_sideProfile_apply (r : ℝ) (hr : 0 < r) (y : M.Y) (x : Plane) :
    (M.scale r hr).sideProfile y x = r * M.sideProfile y x := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp [scale_sideFacet]
@[simp]
lemma scale_clause_apply (r : ℝ) (hr : 0 < r) (k : Option M.Y) (x : Plane) :
    (M.scale r hr).clause k x = r * M.clause k x := by
  cases k with
  | none => exact M.scale_headProfile_apply r hr x
  | some y => exact M.scale_sideProfile_apply r hr y x
@[simp]
lemma scale_profile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).profile x = r * M.profile x := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp
lemma scale_row (r : ℝ) (hr : 0 < r) (y : M.Y) :
    (M.scale r hr).row y = r • M.row y := rfl
lemma dummyProfile_apply (x : Plane) :
    M.dummyProfile x =
      M.headProfile x - M.profile x + ∑ y, (M.sideProfile y x - M.row y x) := by
  simp [dummyProfile]
@[simp]
lemma shift_dummyProfile (c : ℝ) :
    (M.shift c).dummyProfile = M.dummyProfile := by
  apply PL.ext; intro x
  simp [dummyProfile_apply]
@[simp]
lemma scale_dummyProfile (r : ℝ) (hr : 0 < r) :
    (M.scale r hr).dummyProfile = r • M.dummyProfile := by
  apply PL.ext; intro x
  simp [dummyProfile_apply, mul_add, mul_sub, Finset.mul_sum]
lemma shift_tapLoc (c : ℝ) (k : M.Tap) :
    (M.shift c).tapLoc k = M.tapLoc k + ⟨0, c⟩ := by
  cases k <;> rfl
lemma scale_tapLoc (r : ℝ) (hr : 0 < r) (k : M.Tap) :
    (M.scale r hr).tapLoc k = r • M.tapLoc k := by
  cases k <;> rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Approx ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
variable {ι : Type} [Finite ι] [Nonempty ι] {ε : ℝ}
private theorem exists_approx_cvx (f : ι → PL) (hf : ∀ i, (f i).Cvx) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  choose p hp hzero using fun i => (hf i).exists_pair_le 0
  simp only [Pair.apply_zero] at hzero
  choose s hs heq using fun i => (hf i).sub_const ε
  have bound i (j : s i) : j.val.pl ≤ f i - PL.const ε := by
    rw [heq]
    exact Finset.le_sup' _ j.prop
  obtain ⟨a, ha⟩ := exists_eq_finInf (fun i => f i 0)
  let := Fintype.ofFinite ι
  let M : Mask :=
    { Y := ι
      I := s a
      J := fun y => s y
      nonemptyI := (hs a).to_subtype
      row := fun y => p y - ⟨0, ε / 2⟩
      head := fun j => j
      side := fun _ j => j
      head_lt := by
        intro j y
        have hj := bound a j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith [finInf_le (fun i => f i 0) y]
      side_lt := by
        intro y j
        have hj := bound y j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith }
  refine ⟨M, fun c => c.elim a id, ?_, ?_⟩
  · intro c
    suffices f (c.elim a id) - PL.const ε ≤ M.clause c by exact this
    cases c with
    | none =>
      change f a - PL.const ε ≤ M.headProfile
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.head_le ⟨j, hj⟩
    | some y =>
      change f y - PL.const ε ≤ M.sideProfile y
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.side_le y ⟨j, hj⟩
  · intro i x
    refine (M.profile_le_side i x).trans_lt ?_
    rw [sideProfile, PL.finSup_apply, finSup_lt_iff]
    rintro (_ | j)
    · change (p i - ⟨0, ε / 2⟩) x < f i x
      simpa using (sub_lt_self (p i x) (half_pos hε)).trans_le (hp i x)
    · exact (bound i j x).trans_lt (sub_lt_self _ hε)
theorem exists_approx (f : ι → PL) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  choose s hs hc heq using fun i => (f i).exists_inf'_cvx
  have : Nonempty (Σ i, s i) := by
    let i := Classical.arbitrary ι
    exact ⟨⟨i, (hs i).to_subtype.some⟩⟩
  let g : (Σ i, s i) → PL := fun j => j.2
  obtain ⟨M, π, hlo, hhi⟩ := exists_approx_cvx g (fun j => hc j.1 _ j.2.prop) hε
  refine ⟨M, fun c => (π c).1, ?_, ?_⟩
  · have h (j : Σ i, s i) : f j.1 ≤ g j := by
      rw [heq]
      exact Finset.inf'_le id j.2.prop
    exact fun c x => le_trans (sub_le_sub_right (h (π c) x) ε) (hlo c x)
  · intro i x
    rw [heq, PL.inf'_apply, Finset.lt_inf'_iff]
    exact fun k hk => hhi ⟨i, k, hk⟩ x
theorem exists_profile (f : PL) (hε : 0 < ε) :
    ∃ M : Mask, (∀ x, f x - ε ≤ M.profile x) ∧ (∀ x, M.profile x < f x) := by
  obtain ⟨M, _, hlo, hhi⟩ := exists_approx (fun _ : Unit => f) hε
  refine ⟨M, ?_, hhi ()⟩
  intro x
  rw [profile, PL.finInf_apply]
  exact le_finInf fun c => hlo c x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Integrable ===
section
section
open Filter MeasureTheory
open scoped Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma PL.eventually_lt {f g : PL} {x : OAI.NumberTheory.Transcendence.Tensor.Plane} (h : f x < g x) :
    ∀ᶠ p in 𝓝 x, f p < g p :=
  f.continuous.continuousAt.eventually_lt g.continuous.continuousAt h
lemma PL.integrable_excess {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Integrable (fun p => (f p - g p)⁺) (bose t) := by
  apply ((f - g) ⊔ 0).integrable_bose _ t
  filter_upwards [eventually_lt h] with p hp
  exact posPart_eq_zero.mpr (sub_nonpos.mpr hp.le)
namespace Mask
variable (M : Mask)
lemma eventually_sideProfile (y : M.Y) :
    ∀ᶠ p in 𝓝 0, M.sideProfile y p = M.row y p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ j, (M.side y j).pl p < (M.row y).pl p :=
    eventually_all.mpr fun j => PL.eventually_lt (by simpa using M.side_lt y j)
  filter_upwards [h] with p hp
  refine le_antisymm ?_ (M.row_le y p)
  rw [sideProfile, PL.finSup_apply]
  apply finSup_le
  rintro (_|j)
  · exact le_rfl
  · exact (hp j).le
lemma eventually_profile : ∀ᶠ p in 𝓝 0, M.profile p = M.headProfile p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ y, M.headProfile p < M.sideProfile y p :=
    eventually_all.mpr fun y => PL.eventually_lt (by simpa using M.headProfile_lt y)
  filter_upwards [h] with p hp
  refine le_antisymm (M.profile_le_head p) ?_
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_|y)
  · exact le_rfl
  · exact (hp y).le
lemma integrable_dummyProfile (t : ℝ) : Integrable M.dummyProfile (bose t) := by
  apply M.dummyProfile.integrable_bose _ t
  filter_upwards [M.eventually_profile, eventually_all.mpr M.eventually_sideProfile]
    with p hp hs
  simp [dummyProfile_apply, hp, hs]
end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Match ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Motzkin
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
private lemma between (s t : Finset ℝ) (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) :
    ∃ c, (∀ x ∈ s, x ≤ c) ∧ (∀ y ∈ t, c ≤ y) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨c, hc⟩ := t.bddBelow
    exact ⟨c, by simp, fun _ hy => hc hy⟩
  · exact ⟨s.max' hs, s.le_max', h _ (s.max'_mem _)⟩
lemma one (s : Finset E) (D : E →ₗ[ℝ] ℝ) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ a, ∀ x ∈ s, L x + D x * a ≤ r := by
  classical
  let flat := s.filter (fun x => D x = 0)
  let lo := s.filter (fun x => D x < 0)
  let hi := s.filter (fun x => 0 < D x)
  let mix (x y : E) :=
    (D y / (D y - D x)) • x + (-D x / (D y - D x)) • y
  refine ⟨flat ∪ Finset.image₂ mix lo hi, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hz, hD⟩ := Finset.mem_filter.mp hz
      exact ⟨subset_convexHull ℝ _ hz, hD⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_image₂.mp hz
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      dsimp [mix]
      constructor
      · apply convex_convexHull ℝ _ (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
        · exact div_nonneg hy'.le hd.le
        · exact div_nonneg (neg_nonneg.mpr hx'.le) hd.le
        · rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
      · simp only [map_add, map_smul, smul_eq_mul]
        ring
  · intro L r h
    let bound (x : E) := (r - L x) / D x
    have hb : ∀ u ∈ lo.image bound, ∀ v ∈ hi.image bound, u ≤ v := by
      intro _ hu _ hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      specialize h _ (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨_, hx, _, hy, rfl⟩))
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      simp only [mix, map_add, map_smul, smul_eq_mul] at h
      field_simp at h
      dsimp only [bound]
      rw [← neg_div_neg_eq (r - L x), div_le_div_iff₀ (neg_pos.mpr hx') hy']
      linarith only [h]
    obtain ⟨a, hlo, hhi⟩ := between _ _ hb
    refine ⟨a, fun x hx => ?_⟩
    rcases lt_trichotomy (D x) 0 with hD | hD | hD
    · have := hlo _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((div_le_iff_of_neg' hD).mp this)
    · simpa [hD] using h x (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hD⟩))
    · have := hhi _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((le_div_iff₀' hD).mp this)
lemma plane (s : Finset E) (D : E →ₗ[ℝ] Plane) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ P, ∀ x ∈ s, L x + ⟪D x, P⟫ ≤ r := by
  let d (i : Fin 2) := (EuclideanSpace.projₗ i).comp D
  obtain ⟨s', hs', elim₀⟩ := one s (d 0)
  obtain ⟨t, ht, elim₁⟩ := one s' (d 1)
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, h₁⟩ := ht x hx
    have h₀ : d 0 x = 0 :=
      convexHull_min (fun y hy => (hs' y hy).2)
        ((convex_singleton _).linear_preimage (d 0)) hx
    refine ⟨convexHull_min (fun y hy => (hs' y hy).1) (convex_convexHull ..) hx, ?_⟩
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  · intro L r h
    obtain ⟨b, hb⟩ := elim₁ L r h
    obtain ⟨a, ha⟩ := elim₀ (L + b • d 1) r fun x hx => by
      simpa [mul_comm] using hb x hx
    refine ⟨!₂[a, b], fun x hx => ?_⟩
    specialize ha x hx
    change L x + b * D x 1 + D x 0 * a ≤ r at ha
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    linarith only [ha]
end Motzkin
namespace Pair
lemma matching (s t : Finset Pair) :
    ∃ u : Finset (Pair × Pair),
      (∀ x ∈ u, x.1 ∈ convexHull ℝ (s : Set Pair) ∧
        x.2 ∈ convexHull ℝ (t : Set Pair) ∧ x.1.site = x.2.site) ∧
      ∀ (X : Plane) (r : ℝ), (∀ x ∈ u, x.1 X + x.2.b ≤ r) →
        ∃ P Q, P + Q = X ∧ ∀ p ∈ s, ∀ q ∈ t, p P + q Q ≤ r := by
  let D := siteLinear.comp (LinearMap.snd ℝ Pair Pair) -
    siteLinear.comp (LinearMap.fst ℝ Pair Pair)
  obtain ⟨u, hu, elim⟩ := Motzkin.plane (s ×ˢ t) D
  refine ⟨u, ?_, ?_⟩
  · have h : convexHull ℝ ((s ×ˢ t : Finset _) : Set (Pair × Pair)) ⊆
        convexHull ℝ (s : Set Pair) ×ˢ convexHull ℝ (t : Set Pair) := by
      refine convexHull_min ?_ ((convex_convexHull ..).prod (convex_convexHull ..))
      rw [Finset.coe_product]
      apply Set.prod_mono (subset_convexHull ..) (subset_convexHull ..)
    intro x hx
    obtain ⟨hx, he⟩ := hu _ hx
    exact ⟨(h hx).1, (h hx).2, (sub_eq_zero.mp he).symm⟩
  · intro X r h
    obtain ⟨Q, hQ⟩ := elim ((evalLinear X).comp (LinearMap.fst ..) +
      bLinear.comp (LinearMap.snd ..)) r h
    refine ⟨X-Q, Q, sub_add_cancel .., fun p hp q hq => ?_⟩
    specialize hQ (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    change p X + q.b + ⟪q.site - p.site, Q⟫ ≤ r at hQ
    simp only [apply_def, inner_sub_left, inner_sub_right] at hQ ⊢
    linarith only [hQ]
variable {s : Finset Pair}
lemma dominated_of_le {a : Pair} (hs : s.Nonempty) (ha : a.pl ≤ s.sup' hs Pair.pl) :
    ∃ p ∈ convexHull ℝ (s : Set Pair), p.site = a.site ∧ a.b ≤ p.b := by
  let q : Pair := ⟨a.site, -a.b⟩
  obtain ⟨u, hu, elim⟩ := matching s {q}
  have h (r) (hr : ∀ x ∈ u, x.1 0 + x.2.b ≤ r) : 0 ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim 0 r hr
    have he : Q = -P := by linear_combination (norm := abel) e
    subst Q
    have hp := ha P
    rw [PL.sup'_apply] at hp
    obtain ⟨p, hp', hp⟩ := (Finset.le_sup'_iff hs).mp hp
    specialize h p hp' q (Finset.mem_singleton_self _)
    have : q (-P) = -a P := by simp [q, apply_def]; ring
    rw [this] at h
    change a P ≤ p P at hp
    linarith only [h, hp]
  have hn : u.Nonempty := by
    by_contra hempty
    specialize h (-1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    linarith
  obtain ⟨x, hx, hmax⟩ := u.exists_max_image (fun x => x.1 0 + x.2.b) hn
  specialize h _ hmax
  obtain ⟨h₁, h₂, he⟩ := hu x hx
  have hq : x.2 = q := by simpa using h₂
  rw [hq] at h he
  exact ⟨_, h₁, he, sub_nonneg.mp (by simpa [q, sub_eq_add_neg] using h)⟩
lemma mem_of_le {A : Set Pair} (hA : Convex ℝ A)
    (down : ∀ x a b, b ≤ a → Pair.mk x a ∈ A → Pair.mk x b ∈ A)
    (hs : s.Nonempty) (h : (s : Set Pair) ⊆ A)
    {p : Pair} (hp : p.pl ≤ s.sup' hs Pair.pl) : p ∈ A := by
  obtain ⟨q, hq, e, hb⟩ := dominated_of_le hs hp
  apply down p.site q.b p.b hb
  rw [← e]
  exact convexHull_min h hA hq
lemma convex_setOf_pl_le (f : PL) : Convex ℝ {p : Pair | p.pl ≤ f} := by
  intro p hp q hq a b ha hb e P
  simp only [pl_apply, add_apply, smul_apply]
  calc
    _ ≤ a * f P + b * f P :=
      add_le_add (mul_le_mul_of_nonneg_left (hp P) ha)
        (mul_le_mul_of_nonneg_left (hq P) hb)
    _ = _ := by rw [← add_mul, e, one_mul]
lemma pl_le_of_mem_convexHull (hs : s.Nonempty) {p : Pair}
    (hp : p ∈ convexHull ℝ (s : Set Pair)) : p.pl ≤ s.sup' hs Pair.pl :=
  convexHull_min (fun _ h => Finset.le_sup' Pair.pl h) (convex_setOf_pl_le _) hp
lemma pl_le_iff (p q : Pair) :
    p.pl ≤ q.pl ↔ p.site = q.site ∧ p.b ≤ q.b := by
  constructor
  · intro h
    obtain ⟨r, hr, he, hb⟩ := dominated_of_le (a := p) (Finset.singleton_nonempty q) (by simpa)
    have : r = q := by simpa using hr
    subst r
    exact ⟨he.symm, hb⟩
  · rintro ⟨he, hb⟩ P
    simpa [apply_def, he]
end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Conv ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL
variable {f g h k l : PL}
lemma FiniteConv.symm (h : f.FiniteConv g) : g.FiniteConv f := by
  obtain ⟨M, h⟩ := h
  exact ⟨M, fun P => by simpa [add_comm] using h (-P)⟩
lemma FiniteConv.mono (hc : f.FiniteConv g) (hf : f ≤ h) (hg : g ≤ k) :
    h.FiniteConv k := by
  obtain ⟨M, h⟩ := hc
  exact ⟨M, fun P => (h P).trans (add_le_add (hf _) (hg _))⟩
lemma finiteConv_of_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : f.FiniteConv g :=
  ⟨0, fun _ => add_nonneg (hf _) (hg _)⟩
def IsConv (f g h : PL) : Prop :=
  (∀ P Q, h (P + Q) ≤ f P + g Q) ∧
  (∀ X, ∃ P Q, P + Q = X ∧ h X = f P + g Q)
lemma isConv_of_le (lower : ∀ P Q, h (P + Q) ≤ f P + g Q)
    (upper : ∀ X, ∃ P Q, P + Q = X ∧ f P + g Q ≤ h X) : IsConv f g h := by
  refine ⟨lower, fun X => ?_⟩
  obtain ⟨P, Q, rfl, e⟩ := upper X
  exact ⟨P, Q, rfl, (lower _ _).antisymm e⟩
lemma IsConv.finiteConv (hc : IsConv f g h) : f.FiniteConv g :=
  ⟨h 0, fun P => by simpa using hc.1 P (-P)⟩
lemma IsConv.le_iff (hc : IsConv f g h) :
    k ≤ h ↔ ∀ P Q, k (P + Q) ≤ f P + g Q := by
  refine ⟨fun e P Q => (e _).trans (hc.1 P Q), fun e X => ?_⟩
  obtain ⟨P, Q, rfl, he⟩ := hc.2 X
  rw [he]
  exact e _ _
lemma IsConv.unique (hc : IsConv f g h) (hc' : IsConv f g k) : h = k :=
  le_antisymm (hc'.le_iff.mpr hc.1) (hc.le_iff.mpr hc'.1)
lemma IsConv.symm (hc : IsConv f g h) : IsConv g f h := by
  constructor
  · intro P Q
    simpa [add_comm] using hc.1 Q P
  · intro X
    obtain ⟨P, Q, rfl, e⟩ := hc.2 X
    exact ⟨Q, P, add_comm .., e.trans (add_comm ..)⟩
lemma IsConv.inf_left (hf : IsConv f h k) (hg : IsConv g h l) :
    IsConv (f ⊓ g) h (k ⊓ l) := by
  apply isConv_of_le
  · intro P Q
    rw [inf_apply, inf_apply, min_add]
    exact min_le_min (hf.1 _ _) (hg.1 _ _)
  · intro X
    simp only [inf_apply]
    rcases le_total (k X) (l X) with h | h
    · rw [min_eq_left h]
      obtain ⟨P, Q, rfl, e⟩ := hf.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_left ..) le_rfl⟩
    · rw [min_eq_right h]
      obtain ⟨P, Q, rfl, e⟩ := hg.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_right ..) le_rfl⟩
lemma IsConv.inf_right (hf : IsConv h f k) (hg : IsConv h g l) :
    IsConv h (f ⊓ g) (k ⊓ l) :=
  (hf.symm.inf_left hg.symm).symm
lemma exists_cvx_isConv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    ∃ h, h.Cvx ∧ IsConv f g h := by
  obtain ⟨s, hs, ef⟩ := hf
  obtain ⟨t, ht, eg⟩ := hg
  obtain ⟨u, hu, elim⟩ := Pair.matching s t
  let F (x : Pair × Pair) := x.1.pl + const x.2.b
  have upper (X r) (h : ∀ x ∈ u, F x X ≤ r) :
      ∃ P Q, P + Q = X ∧ f P + g Q ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim X r h
    refine ⟨P, Q, e, ?_⟩
    rw [ef, eg, sup'_apply, sup'_apply]
    obtain ⟨p, hp, ep⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
    obtain ⟨q, hq, eq⟩ := t.exists_mem_eq_sup' ht (fun q => q.pl Q)
    rw [ep, eq]
    exact h p hp q hq
  have hn : u.Nonempty := by
    by_contra hempty
    obtain ⟨M, hM⟩ := hc
    obtain ⟨P, Q, e, h⟩ := upper 0 (M - 1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    have : Q = -P := by linear_combination (norm := abel) e
    subst Q
    linarith [hM P]
  refine ⟨u.sup' hn F, cvx_sup' hn (fun x _ => x.1.cvx.add (cvx_const _)), ?_⟩
  apply isConv_of_le
  · intro P Q
    rw [sup'_apply]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨hsx, htx, e⟩ := hu _ hx
    calc
      _ = x.1.pl P + x.2.pl Q := by
        simp only [F, add_apply, const_apply, Pair.pl_apply, Pair.apply_def, e, inner_add_right]
        ring
      _ ≤ _ := by
        rw [ef, eg]
        exact add_le_add (Pair.pl_le_of_mem_convexHull hs hsx P)
          (Pair.pl_le_of_mem_convexHull ht htx Q)
  · exact fun X => upper _ _ (fun x hx => Finset.le_sup' F hx X)
lemma exists_isConv (hc : f.FiniteConv g) : ∃ h, IsConv f g h := by
  induction f using PL.inf_induction with
  | base f hf =>
    induction g using PL.inf_induction with
    | base g hg =>
      obtain ⟨_, _, h⟩ := exists_cvx_isConv hf hg hc
      exact ⟨_, h⟩
    | inf _ _ h k =>
      obtain ⟨_, h⟩ := h (hc.mono le_rfl inf_le_left)
      obtain ⟨_, k⟩ := k (hc.mono le_rfl inf_le_right)
      exact ⟨_, h.inf_right k⟩
  | inf _ _ h k =>
    obtain ⟨_, h⟩ := h (hc.mono inf_le_left le_rfl)
    obtain ⟨_, k⟩ := k (hc.mono inf_le_right le_rfl)
    exact ⟨_, h.inf_left k⟩
lemma FiniteConv.isConv (hc : f.FiniteConv g) : IsConv f g (f.conv g) :=
  Classical.epsilon_spec (exists_isConv hc)
lemma IsConv.conv_eq (hc : IsConv f g h) : f.conv g = h :=
  hc.finiteConv.isConv.unique hc
lemma Cvx.conv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    (f.conv g).Cvx := by
  obtain ⟨_, h, h'⟩ := exists_cvx_isConv hf hg hc
  rwa [h'.conv_eq]
namespace FiniteConv
variable (hc : f.FiniteConv g)
include hc
lemma le_add (P Q) : f.conv g (P + Q) ≤ f P + g Q := hc.isConv.1 _ _
lemma attain (X) : ∃ P Q, P + Q = X ∧ f.conv g X = f P + g Q := hc.isConv.2 _
lemma le_iff : h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := hc.isConv.le_iff
lemma le_apply_iff (X : Plane) (r : ℝ) :
    r ≤ f.conv g X ↔ ∀ P Q, P + Q = X → r ≤ f P + g Q := by
  constructor
  · rintro h P Q rfl
    exact h.trans (hc.le_add P Q)
  · intro h
    obtain ⟨P, Q, e, e'⟩ := hc.attain X
    exact (h _ _ e).trans e'.ge
lemma conv_comm : f.conv g = g.conv f := hc.isConv.symm.conv_eq.symm
lemma conv_mono (hf : f ≤ h) (hg : g ≤ k) : f.conv g ≤ h.conv k :=
  (hc.mono hf hg).le_iff.mpr (fun P Q => (hc.le_add P Q).trans (add_le_add (hf _) (hg _)))
end FiniteConv
lemma le_conv_iff :
    f.FiniteConv g ∧ h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := by
  refine ⟨fun ⟨hc, h⟩ => hc.le_iff.mp h, fun H => ?_⟩
  have hc : f.FiniteConv g := ⟨h 0, fun P => by simpa using H P (-P)⟩
  exact ⟨hc, hc.le_iff.mpr H⟩
lemma conv_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f.conv g :=
  (finiteConv_of_nonneg hf hg).le_iff.mpr (fun _ _ => add_nonneg (hf _) (hg _))
lemma finiteConv_of_bound (X : Plane) (b : ℝ)
    (H : ∀ P Q, P + Q = X → b ≤ f P + g Q) : f.FiniteConv g := by
  obtain ⟨K, hK⟩ := g.exists_lipschitz
  refine ⟨b - K * ‖X‖, fun P => ?_⟩
  have h : g (X + -P) - g (-P) ≤ K * ‖X‖ := by
    apply (le_abs_self _).trans
    simpa [Real.dist_eq, dist_eq_norm] using hK.dist_le_mul (X + -P) (-P)
  linarith [H P (X + -P) (by abel)]
lemma finiteConv_inf_left :
    (f ⊓ g).FiniteConv h ↔ f.FiniteConv h ∧ g.FiniteConv h :=
  ⟨fun hc => ⟨hc.mono inf_le_left le_rfl, hc.mono inf_le_right le_rfl⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_left hg.isConv).finiteConv⟩
lemma finiteConv_inf_right :
    h.FiniteConv (f ⊓ g) ↔ h.FiniteConv f ∧ h.FiniteConv g :=
  ⟨fun hc => ⟨hc.mono le_rfl inf_le_left, hc.mono le_rfl inf_le_right⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_right hg.isConv).finiteConv⟩
lemma conv_inf_left (hf : f.FiniteConv h) (hg : g.FiniteConv h) :
    (f ⊓ g).conv h = f.conv h ⊓ g.conv h :=
  (hf.isConv.inf_left hg.isConv).conv_eq
lemma conv_inf_right (hf : h.FiniteConv f) (hg : h.FiniteConv g) :
    h.conv (f ⊓ g) = h.conv f ⊓ h.conv g :=
  (hf.isConv.inf_right hg.isConv).conv_eq
section
variable {ι : Type*} {s : Finset ι}
lemma isConv_inf' (hs : s.Nonempty) {f g : ι → PL}
    (hc : ∀ i ∈ s, IsConv (f i) h (g i)) :
    IsConv (s.inf' hs f) h (s.inf' hs g) := by
  apply isConv_of_le
  · intro P Q
    rw [inf'_apply, inf'_apply]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => f i P)
    rw [e]
    exact (Finset.inf'_le _ hi).trans ((hc _ hi).1 P Q)
  · intro X
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => g i X)
    obtain ⟨P, Q, hx, e'⟩ := (hc i hi).2 X
    refine ⟨P, Q, hx, ?_⟩
    rw [inf'_apply, inf'_apply, e, e']
    exact add_le_add (Finset.inf'_le (fun i => f i P) hi) le_rfl
lemma conv_inf'_left (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, (f i).FiniteConv h) :
    (s.inf' hs f).conv h = s.inf' hs (fun i => (f i).conv h) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv)).conv_eq
lemma conv_inf'_right (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, h.FiniteConv (f i)) :
    h.conv (s.inf' hs f) = s.inf' hs (fun i => h.conv (f i)) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.conv_eq
lemma finiteConv_inf'_left (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).FiniteConv h ↔ ∀ i ∈ s, (f i).FiniteConv h :=
  ⟨fun hc _ hi => hc.mono (Finset.inf'_le _ hi) le_rfl,
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv)).finiteConv⟩
lemma finiteConv_inf'_right (hs : s.Nonempty) (f : ι → PL) :
    h.FiniteConv (s.inf' hs f) ↔ ∀ i ∈ s, h.FiniteConv (f i) :=
  ⟨fun hc _ hi => hc.mono le_rfl (Finset.inf'_le _ hi),
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.finiteConv⟩
end
lemma FiniteConv.split_iff (hc : f.FiniteConv g) (p : Pair) :
    p.pl ≤ f.conv g ↔ ∃ a b : ℝ, a + b = p.b ∧
      (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g := by
  rw [hc.le_iff]
  constructor
  · intro H
    let F (P : Plane) := f P - ⟪p.site, P⟫
    let G (Q : Plane) := g Q - ⟪p.site, Q⟫
    have h (Q P) : p.b - G Q ≤ F P := by
      specialize H P Q
      rw [Pair.pl_apply, Pair.apply_def, inner_add_right] at H
      dsimp [F, G]
      linarith
    let a := ⨅ P, F P
    refine ⟨a, p.b - a, by ring, fun P => ?_, fun Q => ?_⟩
    · have ha : a ≤ F P := by
        apply ciInf_le
        exact ⟨_, Set.forall_mem_range.mpr (h 0)⟩
      exact add_le_of_le_sub_left ha
    · have ha : p.b - G Q ≤ a := le_ciInf (h Q)
      rw [Pair.pl_apply, Pair.mk_apply]
      dsimp [G] at ha
      linarith
  · rintro ⟨a, b, e, h, k⟩ P Q
    refine le_trans ?_ (add_le_add (h P) (k Q))
    simp only [Pair.pl_apply, Pair.apply_def, inner_add_right]
    linarith
lemma FiniteConv.split (hc : f.FiniteConv g) {p : Pair} (hp : p.pl ≤ f.conv g) :
    ∃ a b : ℝ, a + b = p.b ∧ (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g :=
  (hc.split_iff p).mp hp
lemma IsConv.smul (hc : IsConv f g h) {a : ℝ} (ha : 0 ≤ a) :
    IsConv (a • f) (a • g) (a • h) := by
  constructor
  · intro P Q
    rw [smul_apply, smul_apply, smul_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hc.1 P Q) ha
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 X
    exact ⟨P, Q, e, by simp only [smul_apply, e', mul_add]⟩
lemma IsConv.preScale (hc : IsConv f g h) {a : ℝ} (ha : a ≠ 0) :
    IsConv (f.preScale a) (g.preScale a) (h.preScale a) := by
  constructor
  · intro P Q
    rw [preScale_apply, smul_add]
    exact hc.1 _ _
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 (a • X)
    refine ⟨a⁻¹ • P, a⁻¹ • Q, ?_, ?_⟩
    · rw [← smul_add, e, inv_smul_smul₀ ha]
    · simp only [preScale_apply, smul_inv_smul₀ ha, e']
lemma IsConv.rescale (hc : IsConv f g h) {a : ℝ} (ha : 0 < a) :
    IsConv (f.rescale a) (g.rescale a) (h.rescale a) :=
  (hc.preScale ha.ne').smul (inv_nonneg.mpr ha.le)
lemma FiniteConv.rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).FiniteConv (g.rescale a) :=
  (hc.isConv.rescale ha).finiteConv
lemma FiniteConv.conv_rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).conv (g.rescale a) = (f.conv g).rescale a :=
  (hc.isConv.rescale ha).conv_eq
lemma Homog.conv (hf : f.Homog) (hg : g.Homog) (hc : f.FiniteConv g) :
    (f.conv g).Homog := by
  have H (a : ℝ) (ha : 0 < a) (P) : f.conv g (a • P) = a * f.conv g P := by
    have h := hc.conv_rescale ha
    rw [hf.rescale_eq ha, hg.rescale_eq ha] at h
    have hp := DFunLike.congr_fun h P
    rw [rescale_apply, eq_div_iff_mul_eq ha.ne'] at hp
    rw [← hp, mul_comm]
  intro a ha P
  rcases ha.eq_or_lt with rfl | ha
  · have h := H 2 (by norm_num) 0
    simp only [smul_zero] at h
    rw [zero_smul, zero_mul]
    linarith
  · exact H a ha P
end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
variable {R L X : Type} [CommRing R] {T : Bose R L X}
  {x y : Signal R L X} {f g : PL} {ι : Type*}
lemma Read.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Read x (f i)) : T.Read x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h
lemma Read.zero (f : PL) : T.Read 0 f := by
  induction f using PL.induction with
  | pair a => exact .tap (.zero a)
  | sup _ _ h h' => exact h.sup h'
  | inf _ _ h _ => exact h.mono inf_le_left
lemma Read.add_same (hx : T.Read x f) (hy : T.Read y f) :
    T.Read (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)
lemma Read.sum {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Read (z i) f) : T.Read (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Read x f) (fun _ _ => Read.add_same) (.zero f) h
namespace Tapped
lemma zero (hf : f.Cvx) : T.Tapped 0 f :=
  ⟨hf, fun _ _ => .zero _⟩
lemma add (hx : T.Tapped x f) (hy : T.Tapped y f) :
    T.Tapped (x + y) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).add (hy.2 _ h)⟩
lemma smul (hx : T.Tapped x f) (r : R) : T.Tapped (r • x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).smul r⟩
lemma neg (hx : T.Tapped x f) : T.Tapped (-x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).neg⟩
lemma sum {s : Finset ι} {z : ι → Signal R L X} (hf : f.Cvx)
    (h : ∀ i ∈ s, T.Tapped (z i) f) : T.Tapped (∑ i ∈ s, z i) f :=
  ⟨hf, fun _ ha => .sum fun _ hi => (h _ hi).2 _ ha⟩
lemma mono (hx : T.Tapped x f) (hg : g.Cvx) (h : g ≤ f) : T.Tapped x g :=
  ⟨hg, fun _ ha => hx.2 _ (ha.trans h)⟩
lemma read (hx : T.Tapped x f) : T.Read x f := by
  obtain ⟨⟨s, hs, rfl⟩, h⟩ := hx
  exact .sup' hs fun _ ha => .tap (h _ (Finset.le_sup' _ ha))
end Tapped
lemma Taps.one (s : Plane) : T.Taps 1 ⟨s, 0⟩ := by
  rw [← map_one (Signal.C (R := R) (L := L) (X := X))]
  exact .has fun _ _ _ => rfl
lemma Taps.pow {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) ⟨a.site, n * a.b⟩ := by
  induction n with
  | zero => simpa using Taps.one (T := T) a.site
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx
lemma Taps.pow_rescale {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) (a.rescale (n : ℝ)⁻¹) := by
  simpa only [Pair.rescale, div_inv_eq_mul, mul_comm] using hx.pow n
lemma Tapped.pow (hx : T.Tapped x f) {n : ℕ} (hn : 0 < n) :
    T.Tapped (x ^ n) (f.rescale (n : ℝ)⁻¹) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hx.1.rescale (by positivity), fun a ha => ?_⟩
  have ha' := PL.rescale_mono _ h.le ha
  simp only [← Pair.pl_rescale _ h.ne', PL.rescale_rescale, inv_mul_cancel₀ h.ne',
    PL.rescale_one] at ha'
  simpa only [Pair.rescale_rescale, mul_inv_cancel₀ h.ne', Pair.rescale_one] using
    (hx.2 _ ha').pow_rescale n
lemma Read.frob (hx : T.Read x f) (p j : ℕ) [Fact p.Prime] [CharP R p] :
    T.Read (x ^ p ^ j) (f.rescale ((p : ℝ) ^ j)⁻¹) := by
  have hp := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow]
  have hn : 0 < ((p ^ j : ℕ) : ℝ)⁻¹ := by positivity
  induction hx with
  | tap h =>
    rw [← Pair.pl_rescale _ hn.ne']
    exact .tap (h.pow_rescale _)
  | @add x y f g _ _ hx hy =>
    have hadd : (x + y) ^ p ^ j = x ^ p ^ j + y ^ p ^ j :=
      funext fun l => add_pow_char_pow (x l) (y l) p j
    rw [hadd]
    refine (hx.add hy).mono ?_
    intro P
    simp only [PL.inf_apply, PL.rescale_apply, min_div_div_right hn.le, le_refl]
  | sup _ _ hx hy =>
    refine (hx.sup hy).mono ?_
    intro P
    simp only [PL.sup_apply, PL.rescale_apply, max_div_div_right hn.le, le_refl]
  | mono _ h hx => exact hx.mono (PL.rescale_mono _ hn.le h)
lemma Taps.tapped {a : Pair} (hx : T.Taps x a) : T.Tapped x a.pl := by
  refine ⟨a.cvx, fun b hb => ?_⟩
  obtain ⟨e, h⟩ := (b.pl_le_iff a).mp hb
  change T.Taps x ⟨b.site, b.b⟩
  rw [e]
  exact hx.lower h
lemma tapped_sup'_pl {s : Finset Pair} (hs : s.Nonempty) (h : ∀ a ∈ s, T.Taps x a) :
    T.Tapped x (s.sup' hs Pair.pl) :=
  ⟨PL.cvx_sup'_pl hs, fun _ ha =>
    Pair.mem_of_le (A := {a | T.Taps x a})
      (fun _ ha _ hb _ _ => Taps.convex ha hb)
      (fun _ _ _ hab ha => Taps.lower ha hab) hs (fun {_} => h _) ha⟩
lemma Tapped.sup (hf : T.Tapped x f) (hg : T.Tapped x g) :
    T.Tapped x (f ⊔ g) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf.1
  obtain ⟨u, hu, rfl⟩ := hg.1
  rw [← Finset.sup'_union hs hu]
  refine tapped_sup'_pl _ fun a ha => ?_
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hf.2 a (Finset.le_sup' _ ha)
  · exact hg.2 a (Finset.le_sup' _ ha)
lemma Tapped.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Tapped x (f i)) : T.Tapped x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h
lemma Tapped.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Tapped x (f i)) : T.Tapped x (finSup f) :=
  finSup_induction (fun _ _ => Tapped.sup) h
lemma Read.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Read x (f i)) : T.Read x (finSup f) :=
  finSup_induction (fun _ _ => Read.sup) h
lemma Tapped.mul (hx : T.Tapped x f) (hy : T.Tapped y g)
    (hc : f.FiniteConv g) : T.Tapped (x * y) (f.conv g) := by
  refine ⟨hx.1.conv hy.1 hc, fun a ha => ?_⟩
  obtain ⟨b, c, e, hb, hc⟩ := hc.split ha
  simpa only [e] using (hx.2 _ hb).mul (hy.2 _ hc)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Universal ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X Y Z J : Type} [CommRing R] [Finite J]
  {T : Bose R L X} {U : Bose R L Y}
lemma addRows_embeds_iff {r : Z → Pair} {e : X ⊕ Z → Y} (he : Function.Injective e) :
    (T.addRows r).Embeds U e ↔
      T.Embeds U (e ∘ Sum.inl) ∧ ∀ z, U.row (e (.inr z)) = r z :=
  ⟨fun h => ⟨(T.embeds_addRows r).trans h, fun z => h.row (.inr z)⟩,
    fun h => h.1.addRows he h.2⟩
lemma addTaps_embeds_iff {b : J → Pair} {z : J → Signal R L X} {e : X → Y} :
    (T.addTaps b z).Embeds U e ↔
      T.Embeds U e ∧ ∀ j, U.Taps (Signal.rename e (z j)) (b j) :=
  ⟨fun h => ⟨(T.embeds_addTaps b z).trans h, fun j => h.tap (.inr j)⟩,
    fun h => h.1.addTaps h.2⟩
lemma addTap_embeds_iff {b : Pair} {z : Signal R L X} {e : X → Y} :
    (T.addTap b z).Embeds U e ↔
      T.Embeds U e ∧ U.Taps (Signal.rename e z) b := by
  simp [addTap, addTaps_embeds_iff]
theorem prod_embeds_iff {L' : Type} {U : Bose R L' Y} {V : Bose R (L × L') Z}
    {e : X ⊕ Y → Z} (he : Function.Injective e) :
    (T.prod U).Embeds V e ↔
      (T.comap Prod.fst).Embeds V (e ∘ Sum.inl) ∧
      (U.comap Prod.snd).Embeds V (e ∘ Sum.inr) := by
  constructor
  · intro h
    refine ⟨⟨he.comp Sum.inl_injective,
        fun _ _ _ k => ⟨(h.label k).1.1, (h.label k).2⟩,
        fun x => h.row (.inl x), ?_⟩,
      ⟨he.comp Sum.inr_injective,
        fun _ _ _ k => ⟨(h.label k).1.2, (h.label k).2⟩,
        fun y => h.row (.inr y), ?_⟩⟩
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inl i)
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inr i)
  · rintro ⟨h, g⟩
    refine ⟨he, fun _ _ _ k => ⟨⟨(h.label k).1, (g.label k).1⟩, (h.label k).2⟩,
      Sum.rec h.row g.row, ?_⟩
    rintro (i | j) <;> simp only [prod, Sum.elim_inl, Sum.elim_inr,
      Signal.comap_rename, Signal.rename_rename]
    · exact h.tap i
    · exact g.tap j
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Embedding ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X Z α : Type} [CommRing R] [Finite α]
namespace Mask
variable (M : Mask)
lemma rename_share (f : X → Z) (j : M.Y → X) (z : Signal R L X) (c : Option M.Y) :
    Signal.rename f (M.share j z c) = M.share (f ∘ j) (Signal.rename f z) c := by
  cases c <;> simp
lemma rename_tapSig (f : X → Z) (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    Signal.rename f (M.tapSig j z i) = M.tapSig (f ∘ j) (Signal.rename f z) i := by
  cases i
  · exact M.rename_share f j z none
  · exact Signal.rename_var f _
structure Applied (T : Bose R L X) (j : M.Y → X) (z : Signal R L X) : Prop where
  row (y : M.Y) : T.row (j y) = M.row y
  tap (i : M.Tap) : T.Taps (M.tapSig j z i) (M.tapLoc i)
namespace Applied
variable {M} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X} (h : M.Applied T j z)
include h
lemma head (i : M.I) : T.Taps (M.share j z none) (M.head i) :=
  h.tap (.inl i)
lemma side (y : M.Y) (i : M.J y) : T.Taps (Signal.var (j y)) (M.side y i) :=
  h.tap (.inr ⟨y, i⟩)
lemma sideFacet (y : M.Y) (i : Option (M.J y)) :
    T.Taps (Signal.var (j y)) (M.sideFacet y i) := by
  cases i with
  | none => rw [sideFacet_none, ← h.row]; exact .row _
  | some i => exact h.side y i
lemma rename {U : Bose R L Z} {f : X → Z} (hf : T.Embeds U f) :
    M.Applied U (f ∘ j) (Signal.rename f z) where
  row y := (hf.row _).trans (h.row y)
  tap i := by rw [← rename_tapSig]; exact hf.taps (h.tap i)
end Applied
end Mask
namespace Bose
lemma mask_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : Mask} {z : Signal R L X} {f : X ⊕ M.Y → Z}
    (hf : Function.Injective f) :
    (T.mask M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      M.Applied U (f ∘ Sum.inr) (Signal.rename (f ∘ Sum.inl) z) := by
  simp only [mask, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc]
  exact and_congr_right' ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩
lemma masks_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : α → Mask} {z : α → Signal R L X}
    {f : X ⊕ (Σ i, (M i).Y) → Z} (hf : Function.Injective f) :
    (T.masks M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      ∀ i, (M i).Applied U (fun y => f (.inr ⟨i, y⟩)) (Signal.rename (f ∘ Sum.inl) (z i)) := by
  simp only [masks, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc, Sigma.forall, ← forall_and]
  exact and_congr_right' (forall_congr' fun i => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩)
variable (T : Bose R L X)
lemma embeds_mask (M : Mask) (z : Signal R L X) :
    T.Embeds (T.mask M z) Sum.inl :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).1
lemma applied_mask (M : Mask) (z : Signal R L X) :
    M.Applied (T.mask M z) Sum.inr (Signal.rename Sum.inl z) :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).2
lemma embeds_masks (M : α → Mask) (z : α → Signal R L X) :
    T.Embeds (T.masks M z) Sum.inl :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).1
lemma applied_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (M i).Applied (T.masks M z) (fun y => Sum.inr ⟨i, y⟩) (Signal.rename Sum.inl (z i)) :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).2 i
variable {T} {U : Bose R L Z} {f : X → Z}
lemma Embeds.mask (h : T.Embeds U f) (M : Mask) (z : Signal R L X) :
    (T.mask M z).Embeds (U.mask M (Signal.rename f z)) (Sum.map f id) := by
  rw [mask_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_mask _ _), ?_⟩
  change M.Applied _ _ (Signal.rename (Sum.inl ∘ f) z)
  rw [← Signal.rename_rename]
  exact U.applied_mask _ _
lemma Embeds.masks (h : T.Embeds U f) (M : α → Mask) (z : α → Signal R L X) :
    (T.masks M z).Embeds (U.masks M (fun i => Signal.rename f (z i))) (Sum.map f id) := by
  rw [masks_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_masks _ _), fun i => ?_⟩
  change (M i).Applied _ _ (Signal.rename (Sum.inl ∘ f) (z i))
  rw [← Signal.rename_rename]
  exact U.applied_masks _ _ _
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X : Type} [CommRing R]
namespace Mask.Applied
variable {M : Mask} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X}
  (h : M.Applied T j z)
include h
lemma tappedShare (c : Option M.Y) :
    T.Tapped (M.share j z c) (M.clause c) := by
  cases c with
  | none => exact Bose.Tapped.finSup fun i => (h.head i).tapped
  | some y => exact Bose.Tapped.finSup fun i => (h.sideFacet y i).tapped
lemma read : T.Read z M.profile := by
  rw [← M.sum_share j z]
  exact .sum fun c _ => (h.tappedShare c).read.mono (finInf_le M.clause c)
end Mask.Applied
namespace Bose
variable {α : Type} [Finite α] (T : Bose R L X)
lemma read_mask (M : Mask) (z : Signal R L X) :
    (T.mask M z).Read (Signal.rename Sum.inl z) M.profile :=
  (T.applied_mask M z).read
lemma read_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (T.masks M z).Read (Signal.rename Sum.inl (z i)) (M i).profile :=
  (T.applied_masks M z i).read
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Basic ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R S L L' X Y : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y} {V : Bose S L' Y}
  {x y : Signal R L X} {p n : ℕ} {f g : PL}
lemma Tag.lower (hx : T.Tag p n x f) {m : ℕ} (h : m ≤ n) : T.Tag p m x f := by
  induction hx generalizing m with
  | bottom => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h; exact .bottom
  | read hx => exact .read hx
  | dvd hx => exact .dvd hx
  | frob hz he hfg =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact .bottom
    · obtain rfl : m = 1 := le_antisymm h hm
      exact .frob hz he hfg
  | add _ _ ix iy => exact .add (ix h) (iy h)
  | sup _ _ ix iy => exact .sup (ix h) (iy h)
  | mono _ he ix => exact .mono (ix h) he
  | smul _ _ ix => exact .smul (ix h) _
  | mul _ hy ix => exact .mul (ix h) hy
  | @mul_add a b _ _ _ _ _ _ xt yt hc hx0 hu huc ix iy =>
    rw [← Nat.add_sub_of_le (min_le_left m a)]
    exact .mul_add (ix (min_le_right _ _)) (iy (by omega)) xt yt hc hx0 hu huc
lemma Tag.transport (hx : T.Tag p n x f) (F : Signal R L X →+* Signal S L' Y) (φ : R → S)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a)
    (hs : ∀ r x, F (r • x) = φ r • F x)
    (hc : ∀ {x}, (∀ l, MvPolynomial.constantCoeff (x l) = 0) →
      ∀ l, MvPolynomial.constantCoeff (F x l) = 0) :
    V.Tag p n (F x) f := by
  induction hx with
  | bottom => exact .bottom
  | read hx => exact .read (hx.transport F.toAddMonoidHom ht)
  | dvd hx => exact .dvd (by simpa using map_dvd F hx)
  | frob hz he hfg =>
    exact .frob (hz.transport F.toAddMonoidHom ht) (by simpa using map_dvd F he) hfg
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ he ix => exact .mono ix he
  | smul _ _ ix => rw [hs]; exact .smul ix _
  | mul _ hy ix => rw [map_mul]; exact .mul ix (ht hy)
  | mul_add _ _ xt yt hpos hx0 hu huc ix iy =>
    rw [map_mul]
    exact .mul_add ix iy (ht xt) (ht yt) hpos (hc hx0) (ht hu) huc
lemma Embeds.tag {e : X → Y} (h : T.Embeds U e) (hx : T.Tag p n x f) :
    U.Tag p n (Signal.rename e x) f := by
  refine hx.transport (Signal.rename e).toRingHom id h.taps (map_smul (Signal.rename e)) ?_
  intro x h l
  simp [Signal.rename_apply, h]
lemma Tag.map (hx : T.Tag p n x f) (φ : R →+* S) :
    (T.map φ).Tag p n (Signal.map φ x) f := by
  refine hx.transport (Signal.map φ) φ (fun h => h.map φ) (fun r x => ?_) (fun h l => ?_)
  · funext l
    simp [Signal.map_apply, Algebra.smul_def]
  · simp [Signal.map_apply, h]
lemma Tag.comap (hx : T.Tag p n x f) (c : L' → L) :
    (T.comap c).Tag p n (Signal.comap c x) f :=
  hx.transport (Signal.comap c).toRingHom id (fun h => h.comap c)
    (fun _ _ => rfl) (fun h l => h (c l))
lemma Tag.zero : T.Tag p n 0 f := .dvd (dvd_zero _)
lemma Tag.add_same (hx : T.Tag p n x f) (hy : T.Tag p n y f) : T.Tag p n (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)
lemma Tag.neg (hx : T.Tag p n x f) : T.Tag p n (-x) f := by
  simpa using hx.smul (-1 : R)
lemma Tag.sub (hx : T.Tag p n x f) (hy : T.Tag p n y g) : T.Tag p n (x - y) (f ⊓ g) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma Tag.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Tag p n (z i) f) :
    T.Tag p n (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Tag p n x f) (fun _ _ => Tag.add_same) .zero h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.VTagLift ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X : Type} [CommRing R]
variable {T : Bose R L X} {p : ℕ}
lemma VTag.of_tag {n : ℕ} {z : L → R} {req : PL → Prop} {g : PL}
    (ht : T.Tag p n (Signal.C z) g) (hr : req g) :
    T.VTag p n z req := by
  intro Y _ U e he _ hε
  exact ⟨Y, U, id, .refl U hε.le, g, by simpa using he.tag ht, hr⟩
lemma VTag.realize [Finite X] {ι : Type} [Finite ι]
    {n : ι → ℕ} {z : ι → L → R} {req : ι → PL → Prop}
    (hv : ∀ i, T.VTag p (n i) (z i) (req i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y),
      T.Path U e ε ∧ ∀ i, ∃ g, U.Tag p (n i) (Signal.C (z i)) g ∧ req i g := by
  classical
  suffices ∀ s : Finset ι, ∃ (Y : Type) (U : Bose R L Y) (e : X → Y),
      T.Path U e ε ∧ ∀ i ∈ s, ∃ g, U.Tag p (n i) (Signal.C (z i)) g ∧ req i g by
    let fin := Fintype.ofFinite ι
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨X, T, id, .refl T hε.le, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨Y, U, e, hpath, htags⟩ := ih (half_pos hε)
    have := hpath.finite
    obtain ⟨Z, V, d, hpath', htag⟩ := hv i hpath.embeds (half_pos hε)
    refine ⟨Z, V, d ∘ e, (hpath.trans hpath').mono (add_halves ε).le, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact htag
    · obtain ⟨g, ht, hr⟩ := htags j hj
      exact ⟨g, by simpa using hpath'.embeds.tag ht, hr⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Gap ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Bose Set
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {R k L X : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {m : ℕ} {x y : Signal R L X} {i j : ℕ} {P : Momentum}
lemma compact_tag {p : ℕ} {D : Set Momentum} (hD : IsCompact D) {g : Momentum → ℝ}
    (hg : ContinuousOn g D) (init : ∃ f, T.Tag p i x f)
    (h : ∀ P ∈ D, ∃ f, T.Tag p i x f ∧ (g P : EReal) < f.eval P) :
    ∃ f, T.Tag p i x f ∧ ∀ P ∈ D, (g P : EReal) < f.eval P := by
  let U : {f : PL // T.Tag p i x f} → Set D :=
    fun f => {P | (g P : EReal) < f.val.eval P}
  have := isCompact_iff_compactSpace.mp hD
  have : Nonempty {f : PL // T.Tag p i x f} := ⟨⟨_, init.choose_spec⟩⟩
  refine (isCompact_univ.elim_directed_cover U ?_ ?_ ?_).elim fun f hf =>
    ⟨_, f.property, fun P hp => hf (mem_univ (⟨P, hp⟩ : D))⟩
  · exact fun f => isOpen_lt (continuous_coe_real_ereal.comp hg.domRestrict)
      (f.val.continuous_eval.comp continuous_subtype_val)
  · intro P _
    obtain ⟨f, hf, hlt⟩ := h P.val P.property
    exact mem_iUnion.mpr ⟨⟨f, hf⟩, hlt⟩
  · intro f f'
    refine ⟨⟨_, f.property.sup f'.property⟩, ?_, ?_⟩
    · exact fun P hp => lt_of_lt_of_le hp (PL.eval_mono le_sup_left P)
    · exact fun P hp => lt_of_lt_of_le hp (PL.eval_mono le_sup_right P)
lemma eq_zero_of_bounded_coord {G : ℝ} (hg : 0 < G)
    (h : ∀ u, P.coord u ≤ G) : P = 0 := by
  have hnu (u : Plane) : P.coord u ≤ 0 := by
    by_contra! hp
    obtain ⟨a, ha, hlt⟩ := EReal.exists_between_coe_real hp
    have ha : 0 < a := EReal.coe_lt_coe_iff.mp ha
    let c := (G + 1) / a
    have hc : (0 : EReal) ≤ c := EReal.coe_le_coe_iff.mpr (by unfold c; positivity)
    have ge : (G + 1 : ℝ) ≤ G := by
      rw [← EReal.coe_le_coe_iff]
      refine le_trans ?_ (h (c • u))
      rw [Momentum.coord_smul, ← show c * a = G + 1 from div_mul_cancel₀ _ ha.ne', EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hlt.le hc
    linarith
  apply Momentum.ext; intro u
  rw [Momentum.zero_coord]
  exact le_antisymm (hnu u) (by simpa [Momentum.coord_neg] using hnu (-u))
structure Gap (π : R →+* k) (_m : ℕ) (_T : Bose R L X) where
  p : ℕ
  kernel : ∀ r : R, π r = 0 → (p : R) ∣ r
  G : ℝ
  pos : 0 < G
namespace Gap
variable (g : Gap π m T)
def spec (i : ℕ) (x : Signal R L X) : Set Momentum :=
  {P | ∀ f, T.Tag g.p (min i m) x f → f.eval P ≤ g.G}
lemma spec_mono_tag (hij : min i m ≤ min j m) :
    g.spec i x ⊆ g.spec j x :=
  fun _ h f hf => h f (hf.lower hij)
lemma bound {f : PL} (hp : P ∈ g.spec i x) (hf : T.Tag g.p i x f) :
    f.eval P ≤ g.G :=
  hp f (hf.lower (min_le_left ..))
lemma empty_of_const (c : ℝ) (hc : g.G < c) (h : T.Tag g.p (min i m) x (.const c)) :
    g.spec i x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  exact hc.not_ge (by simpa using hp _ h)
lemma kernel_signal {f : L → R} (hf : π ∘ f = 0) :
    (g.p : Signal R L X) ∣ Signal.C f := by
  choose w hw using fun l => g.kernel (f l) (congrFun hf l)
  have e : f = g.p * w := funext hw
  rw [e, map_mul, map_natCast]
  exact dvd_mul_right _ _
def spectra : Spectra π L m (Signal R L X) where
  label := Signal.C.toRingHom
  spec := g.spec
  spec_bot _ := g.empty_of_const (g.G + 1) (lt_add_one _) (by rw [Nat.zero_min]; exact .bottom)
  spec_mono hij _ := g.spec_mono_tag (by omega)
  spec_subset_last _ _ := g.spec_mono_tag (by omega)
  spec_one_subset := by
    intro P hp
    apply eq_zero_of_bounded_coord g.pos
    intro u
    have hu : T.Taps 1 ⟨u, 0⟩ := by
      rw [← map_one Signal.C]
      exact .has (fun _ _ _ => rfl)
    simpa using hp _ (.read (.tap hu))
  spec_add _ x y := by
    intro P hp
    by_contra h
    simp only [mem_union, not_or, spec, mem_ofPred_eq] at h
    push Not at h
    obtain ⟨⟨f, hf, hfx⟩, ⟨f', hf', hfy⟩⟩ := h
    exact (lt_min hfx hfy).not_ge (by simpa using hp _ (hf.add hf'))
  spec_scalar i c x := by
    change g.spec i (algebraMap _ _ c * x) ⊆ _
    rw [← Algebra.smul_def]
    exact fun _ hp f hf => hp f (hf.smul c)
  spec_kernel hk := g.empty_of_const (g.G + 1) (lt_add_one _) (.dvd (g.kernel_signal hk))
lemma const_of_empty (hx : g.spec i x = ∅) :
    ∃ c, g.G < c ∧ T.Tag g.p (min i m) x (.const c) := by
  have loc (P : Momentum) : ∃ f, T.Tag g.p (min i m) x f ∧ (g.G : EReal) < f.eval P := by
    simpa [spec] using eq_empty_iff_forall_notMem.mp hx P
  obtain ⟨_, h₀, _⟩ := loc 0
  obtain ⟨f, hf, h⟩ := compact_tag isCompact_univ continuousOn_const ⟨_, h₀⟩ (fun P _ => loc P)
  obtain ⟨P, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous_eval.continuousOn
  obtain ⟨c, hc, hcp⟩ := EReal.exists_between_coe_real (h P (mem_univ P))
  refine ⟨c, EReal.coe_lt_coe_iff.mp hc, hf.mono fun q => ?_⟩
  simpa using hcp.le.trans (hmin (mem_univ (Momentum.of q)))
lemma empty_mul (hx : g.spec i x = ∅) (hy : T.Taps y 0) :
    g.spec i (x * y) = ∅ := by
  obtain ⟨c, hc, h⟩ := g.const_of_empty hx
  exact g.empty_of_const c hc (h.mul hy)
lemma first_tag (hy : T.Taps y 0) (hp : P ∈ g.spec i (x * y)) :
    ∃ a < i, g.spec a x = ∅ ∧ (g.spec (a + 1) x).Nonempty := by
  have hex : ∃ j ≤ i, (g.spec j x).Nonempty :=
    ⟨i, le_rfl, nonempty_iff_ne_empty.mpr (fun h => (g.empty_mul h hy).subset hp)⟩
  classical
  obtain ⟨j, ⟨hji, hj⟩, hmin⟩ := Nat.findX hex
  cases j with
  | zero => exact (hj.ne_empty (g.spectra.spec_bot x)).elim
  | succ a =>
    exact ⟨a, hji, not_nonempty_iff_eq_empty.mp
      (fun h => hmin a (Nat.lt_succ_self _) ⟨le_of_lt hji, h⟩), hj⟩
lemma count {a b : ℕ} (xt : T.Taps x 0) (yt : T.Taps y 0)
    (x0 : ∀ l, MvPolynomial.constantCoeff (x l) = 0)
    (tap : ∃ u : Pair, T.Taps x u ∧ g.G < u.b)
    (hp : P ∈ g.spec i (x * y))
    (ha : g.spec a x = ∅) (hb : g.spec b y = ∅) :
    a + b < i := by
  by_contra! hi
  obtain ⟨u, hu, hub⟩ := tap
  obtain ⟨c, hc, hx⟩ := g.const_of_empty ha
  obtain ⟨d, hd, hy⟩ := g.const_of_empty hb
  have h := lt_min (lt_min hc hd) hub
  refine (g.empty_of_const _ h (Tag.lower (.mul_add (hx.mono ?_) (hy.mono ?_)
    xt yt (g.pos.trans h) x0 hu (min_le_right ..)) (by omega))).subset hp
  · exact fun _ => min_le_of_left_le (min_le_left ..)
  · exact fun _ => min_le_of_left_le (min_le_right ..)
end Gap
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Cell ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Set Bose
variable {C : Finset Cut} {s t : Set C} {P Q : Momentum}
open scoped Classical in
def Fits (s : Set C) (P : Momentum) : Prop :=
  ∀ c : C, if c ∈ s then c.val.b < P.coord c.val.u else P.coord c.val.u < c.val.b
lemma Fits.unique (hs : Fits s P) (ht : Fits t P) : s = t := by
  ext c
  specialize hs c
  specialize ht c
  split_ifs at hs ht <;> grind
lemma fits_zero : Fits (∅ : Set C) 0 := by
  intro c
  simpa using c.val.pos
lemma Fits.close (hs : Fits s P) (ht : Fits s Q) : Close C P Q := by
  intro c hc
  specialize hs ⟨c, hc⟩
  specialize ht ⟨c, hc⟩
  split_ifs at hs ht
  · exact Or.inr ⟨hs.le, ht.le⟩
  · exact Or.inl ⟨hs.le, ht.le⟩
lemma conv_bound {f g : PL} (hf : 0 ≤ f) (hg : 0 ≤ g) (P : Momentum) :
    ∃ X Y : Momentum, X.SumsTo Y P ∧
      f.eval X ≤ (f.conv g).eval P ∧ g.eval Y ≤ (f.conv g).eval P := by
  let S := {p : Momentum × Momentum × Momentum |
    p.1.SumsTo p.2.1 p.2.2 ∧
    f.eval p.1 ≤ (f.conv g).eval p.2.2 ∧ g.eval p.2.1 ≤ (f.conv g).eval p.2.2}
  have hc : IsClosed S := by
    unfold S
    rw [ofPred_and, ofPred_and]
    exact Momentum.isClosed_sumsTo.inter
      ((isClosed_le (f.continuous_eval.comp continuous_fst)
        ((f.conv g).continuous_eval.comp (continuous_snd.comp continuous_snd))).inter
      (isClosed_le (g.continuous_eval.comp (continuous_fst.comp continuous_snd))
        ((f.conv g).continuous_eval.comp (continuous_snd.comp continuous_snd))))
  have mem : P ∈ (fun p => p.2.2) '' S := by
    refine Momentum.denseRange_of.induction_on P
      (hc.isCompact.image (continuous_snd.comp continuous_snd)).isClosed ?_
    intro p
    obtain ⟨x, y, rfl, hxy⟩ := (PL.finiteConv_of_nonneg hf hg).attain p
    refine ⟨(Momentum.of x, Momentum.of y, Momentum.of (x + y)),
      ⟨Momentum.sumsTo_of x y, ?_⟩, rfl⟩
    simp only [PL.eval_of, hxy, EReal.coe_le_coe_iff]
    exact ⟨le_add_of_nonneg_right (hg y), le_add_of_nonneg_left (hf x)⟩
  obtain ⟨⟨X, Y, Z⟩, h, rfl⟩ := mem
  exact ⟨X, Y, h⟩
variable {R k L X Y : Type} [CommRing R] [Field k] {π : R →+* k}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {m i : ℕ}
  {g : Gap π m T} {H : ℝ}
  {x y : Signal R L X}
structure Localized (T : Bose R L X) (H : ℝ) (s : Set C) (x : Signal R L X) : Prop where
  witness : ∃ f, T.Tapped x f ∧ 0 ≤ f ∧ ∀ P, f.eval P ≤ H → Fits s P
  vanishes : s ≠ ∅ → ∀ l, MvPolynomial.constantCoeff (x l) = 0
namespace Localized
lemma embeds (hx : Localized T H s x) (he : T.Embeds U e) :
    Localized U H s (Signal.rename e x) where
  witness := by
    obtain ⟨f, hf, h⟩ := hx.witness
    exact ⟨f, he.tapped hf, h⟩
  vanishes hs l := by rw [Signal.rename_apply, MvPolynomial.constantCoeff_rename, hx.vanishes hs]
lemma taps (hx : Localized T H s x) : T.Taps x 0 := by
  obtain ⟨f, hf, h0, -⟩ := hx.witness
  exact hf.2 0 (by rwa [Pair.pl_zero])
lemma fits (hx : Localized T H s x) (hg : g.G ≤ H) (hp : P ∈ g.spec i x) :
    Fits s P := by
  obtain ⟨f, hf, -, hf'⟩ := hx.witness
  exact hf' P ((hp f (.read hf.read)).trans (EReal.coe_le_coe_iff.mpr hg))
lemma high_tap (hx : Localized T H s x) (hs : s ≠ ∅) (hg : g.G ≤ H) :
    ∃ u : Pair, T.Taps x u ∧ g.G < u.b := by
  obtain ⟨f, hf, -, hf'⟩ := hx.witness
  obtain ⟨a, ha, e⟩ := hf.1.exists_pair_le 0
  refine ⟨a, hf.2 a ha, hg.trans_lt ?_⟩
  by_contra! hle
  apply hs
  exact (hf' 0 (by simpa [PL.eval_origin, ← e] using hle)).unique fits_zero
lemma locate (hx : Localized T H s x) (hy : Localized T H t y)
    (hg : g.G ≤ H) (hp : P ∈ g.spec i (x * y)) :
    ∃ X Y : Momentum, X.SumsTo Y P ∧ Fits s X ∧ Fits t Y := by
  obtain ⟨f, hf, hf0, hf'⟩ := hx.witness
  obtain ⟨w, hw, hw0, hw'⟩ := hy.witness
  have hconv := hf.mul hw (PL.finiteConv_of_nonneg hf0 hw0)
  have h := (hp _ (.read hconv.read)).trans (EReal.coe_le_coe_iff.mpr hg)
  obtain ⟨X, Y, hp, hx, hy⟩ := conv_bound hf0 hw0 P
  exact ⟨X, Y, hp, hf' X (hx.trans h), hw' Y (hy.trans h)⟩
end Localized
structure Resolution (T : Bose R L X) (H : ℝ) (x : Signal R L X)
    (u : Set C → Signal R L X) : Prop where
  sum : ∑ s, u s = x
  loc (s : Set C) : Localized T H s (u s)
namespace Resolution
variable {u v : Set C → Signal R L X}
lemma embeds (hx : Resolution T H x u) (he : T.Embeds U e) :
    Resolution U H (Signal.rename e x) (fun s => Signal.rename e (u s)) where
  sum := by rw [← map_sum, hx.sum]
  loc s := (hx.loc s).embeds he
lemma split (hx : Resolution T H x u) {pool : Set (Signal R L X)}
    (parts : ∀ S : Finset (Set C), ∑ s ∈ S, u s ∈ pool)
    (hg : g.G ≤ H) (c : Cut) (hc : c ∈ C) :
    ∃ y ∈ pool, ∃ z ∈ pool,
      y + z = x ∧ g.spec m y ⊆ {X | X.coord c.u < c.b} ∧
      g.spec m z ⊆ {X | c.b < X.coord c.u} := by
  classical
  let d : C := ⟨c, hc⟩
  refine ⟨_, parts _, _, parts _,
    (add_comm ..).trans ((Finset.sum_filter_add_sum_filter_not _
      (fun s : Set C => d ∈ s) u).trans hx.sum), ?_, ?_⟩
  · intro X hX
    obtain ⟨s, hs, hX⟩ := g.spectra.spec_sum _ _ u hX
    simpa only [if_neg (Finset.mem_filter.mp hs).2] using! (hx.loc s).fits hg hX d
  · intro X hX
    obtain ⟨s, hs, hX⟩ := g.spectra.spec_sum _ _ u hX
    simpa only [if_pos (Finset.mem_filter.mp hs).2] using! (hx.loc s).fits hg hX d
lemma spectrum (hx : Resolution T H x u) (hg : g.G ≤ H) :
    g.spec i (u s) ⊆ g.spec i x := by
  classical
  rw [← hx.sum, ← Finset.add_sum_erase _ u (Finset.mem_univ s)]
  apply g.spectra.subset_sum_of_disjoint
  refine Set.disjoint_left.mpr fun P hs hp => ?_
  obtain ⟨t, ht, hpt⟩ := g.spectra.spec_sum _ _ _ hp
  exact (Finset.mem_erase.mp ht).1 (((hx.loc t).fits hg hpt).unique ((hx.loc s).fits hg hs))
lemma product (hx : Resolution T H x u) (hy : Resolution T H y v)
    (hg : g.G ≤ H) (hp : P ∈ g.spec i (x * y)) :
    ∃ (X Y X' Y' : Momentum) (a b : ℕ),
      Close C X X' ∧ Close C Y Y' ∧ X'.SumsTo Y' P ∧
      X ∈ g.spec (a + 1) x ∧ Y ∈ g.spec (b + 1) y ∧
      a < i ∧ b < i ∧ (a + b < i ∨ (Close C X 0 ∧ Close C Y 0)) := by
  rw [← hx.sum, Finset.sum_mul] at hp
  obtain ⟨s, -, hp⟩ := g.spectra.spec_sum _ _ _ hp
  rw [← hy.sum, Finset.mul_sum] at hp
  obtain ⟨t, -, hp⟩ := g.spectra.spec_sum _ _ _ hp
  have hu := hx.loc s
  have hv := hy.loc t
  have hp' : P ∈ g.spec i (v t * u s) := by rw [mul_comm]; exact hp
  obtain ⟨X', Y', hsum, hx', hy'⟩ := hu.locate hv hg hp
  obtain ⟨a, ha, he, X, hX⟩ := g.first_tag hv.taps hp
  obtain ⟨b, hb, he', Y, hY⟩ := g.first_tag hu.taps hp'
  have hx0 := hu.fits hg hX
  have hy0 := hv.fits hg hY
  refine ⟨X, Y, X', Y', a, b, hx0.close hx', hy0.close hy', hsum,
    hx.spectrum hg hX, hy.spectrum hg hY, ha, hb, ?_⟩
  rcases ne_or_eq s ∅ with hs | rfl
  · exact Or.inl (g.count hu.taps hv.taps (hu.vanishes hs) (hu.high_tap hs hg) hp he he')
  rcases ne_or_eq t ∅ with ht | rfl
  · left
    rw [add_comm]
    exact g.count hv.taps hu.taps (hv.vanishes ht) (hv.high_tap ht hg) hp' he' he
  exact Or.inr ⟨hx0.close fits_zero, hy0.close fits_zero⟩
end Resolution
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Wall ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Filter Set Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace
structure WallMask (C : Finset Cut) (H : ℝ) where
  M : Mask
  assign : Option M.Y → Set C
  wall : Set C → PL
  convex (s) : (wall s).Cvx
  high (s) (P) : (wall s).eval P ≤ H → Fits s P
  nonneg {s} (hs : s ≠ ∅) : 0 ≤ wall s
  le_clause (c) : wall (assign c) ≤ M.clause c
  neg : M.profile 0 < 0
namespace WallMask
variable {C : Finset Cut}
open scoped Classical in
private def residual (s : Set C) (c : C) : PL :=
  let q := (Pair.mk c.val.u (-c.val.b)).pl
  if c ∈ s then -q else q
variable [Nonempty C] {s : Set C}
private def violation (s : Set C) : PL := finSup (residual s)
private lemma violation_convex (s : Set C) : (violation s).Cvx := by
  refine finSup_induction (fun _ _ => PL.Cvx.sup) (fun c => ?_)
  dsimp only [residual]
  split
  · rw [← Pair.pl_neg]
    exact Pair.cvx _
  · exact Pair.cvx _
private lemma violation_zero : violation (∅ : Set C) 0 < 0 := by
  rw [violation, PL.finSup_apply, finSup_lt_iff]
  intro c
  simpa [residual] using c.val.pos
private lemma fits_of_neg {P : Momentum} (h : (violation s).eval P < 0) :
    Fits s P := by
  intro c
  have hr := lt_of_le_of_lt (PL.eval_mono (le_finSup (residual s) c) P) h
  dsimp only [residual] at hr
  have ha : (c.val.b : EReal) + (-c.val.b : ℝ) = 0 := by rw [← EReal.coe_add]; simp
  split_ifs at hr ⊢
  · rw [PL.eval_neg, PL.eval_pair] at hr
    by_contra! hle
    apply hr.not_ge
    simpa using EReal.neg_le_neg_iff.mpr ((add_le_add_left hle _).trans_eq ha)
  · rw [PL.eval_pair] at hr
    by_contra! hle
    exact hr.not_ge (ha.ge.trans (add_le_add_left hle _))
omit [Nonempty C] in
private def sign (C : Finset Cut) (x : Plane) : Set C :=
  {c | c.val.b < ⟪c.val.u, x⟫}
private lemma violation_sign (x : Plane) :
    violation (sign C x) x ≤ 0 := by
  rw [violation, PL.finSup_apply]
  apply finSup_le
  intro c
  simp only [residual, sign, mem_ofPred_eq]
  by_cases h : c.val.b < ⟪c.val.u, x⟫ <;> simp [h, Pair.apply_def] <;> linarith
private lemma violation_sign_ae :
    ∀ᵐ x ∂radial, violation (sign C x) x < 0 := by
  have h : ∀ᵐ x ∂radial, ∀ c : C, ⟪c.val.u, x⟫ ≠ c.val.b :=
    eventually_all.mpr fun c => ae_inner_ne_radial _ c.val.pos.ne'
  filter_upwards [h] with x hx
  rw [violation, PL.finSup_apply, finSup_lt_iff]
  intro c
  simp only [residual, sign, mem_ofPred_eq]
  by_cases h : c.val.b < ⟪c.val.u, x⟫ <;>
    simp only [h, ite_true, ite_false, PL.neg_apply, Pair.pl_apply, Pair.mk_apply] <;>
    rcases (hx c).lt_or_gt with h | h <;> linarith
private def steep (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  (n : ℝ) • violation s + PL.const (H + 1)
open scoped Classical in
private def target (H : ℝ) (n : ℕ) (s : Set C) : PL :=
  if s = ∅ then steep H n s else steep H n s ⊔ 0
variable {H : ℝ} {n : ℕ}
private lemma target_convex : (target H n s).Cvx := by
  have h : (steep H n s).Cvx :=
    ((violation_convex s).smul (by positivity)).add (PL.cvx_const _)
  unfold target
  split
  · exact h
  · exact h.sup PL.cvx_zero
private lemma target_high {P : Momentum} (h : (target H n s).eval P ≤ H) :
    Fits s P := by
  have le : steep H n s ≤ target H n s := by
    unfold target
    split
    · exact le_rfl
    · exact le_sup_left
  have hb := (PL.eval_mono le P).trans h
  rw [steep, PL.eval_add_const, PL.eval_smul] at hb
  apply fits_of_neg
  by_contra! hn
  exact hb.not_gt ((EReal.coe_lt_coe_iff.mpr (lt_add_one H)).trans_le
    (le_add_of_nonneg_left (mul_nonneg (by positivity) hn)))
private lemma target_le {x : Plane} {a : ℝ} (ha : 0 ≤ a)
    (h : n * violation s x + (H + 1) ≤ a) :
    target H n s x ≤ a := by
  unfold target
  split
  · exact h
  · exact max_le h ha
private lemma steep_eventually (H : ℝ) {a : ℝ} (ha : a < 0) :
    ∀ᶠ n : ℕ in atTop, n * a + (H + 1) ≤ -1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((-1 - (H + 1)) / a))] with n hn
  exact le_sub_iff_add_le.mp ((div_le_iff_of_neg ha).mp hn)
private lemma err_mem (n : ℕ) :
    0 < 1 / (n + 1 : ℝ) ∧ 1 / (n + 1 : ℝ) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))⟩
private lemma cheap_index {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) (f : ℕ → PL)
    (hi : ∀ n (s : Set C) x, f n x < target H n s x + 1 / (n + 1 : ℝ)) :
    ∃ n, f n 0 < 0 ∧ ∀ t, (∫ x, max (f n x) 0 ∂(bose t)) ≤ ε := by
  let F n x := max (f n x) 0
  have nn (n x) : 0 ≤ F n x := le_max_right ..
  have mf n : AEStronglyMeasurable (F n) radial :=
    ((f n).continuous.max continuous_const).aestronglyMeasurable
  have lim : ∀ᵐ x ∂radial, Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [violation_sign_ae (C := C)] with x hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun n => nn n x) ?_
    filter_upwards [steep_eventually H hx] with n hn
    exact max_le ((hi n _ x).le.trans
      (add_le_of_nonpos_left (target_le le_rfl (hn.trans (by norm_num))))) (err_mem n).1.le
  let v := violation (∅ : Set C)
  obtain ⟨a, ha, ha'⟩ := exists_between (show v 0 < 0 from violation_zero)
  let A := {x | a ≤ v x}
  have cl : IsClosed A := isClosed_le continuous_const v.continuous
  have fin := radial_lt_top (cl.isOpen_compl.mem_nhds ha.not_ge)
  let b := A.indicator (fun _ => H + 1 + 1)
  have ib : Integrable b radial :=
    (integrable_indicator_iff cl.measurableSet).mpr (integrableOn_const fin.ne)
  have neg : ∀ᶠ n in atTop, ∀ x ∉ A, f n x < 0 := by
    filter_upwards [steep_eventually H ha'] with n hn x hx
    apply (hi n ∅ x).trans_le
    have hb : target H n (∅ : Set C) x ≤ -1 := by
      rw [target, if_pos rfl]
      refine le_trans ?_ hn
      exact add_le_add (mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by positivity)) le_rfl
    simpa using add_le_add hb (err_mem n).2
  have bd : ∀ᶠ n in atTop, ∀ᵐ x ∂radial, ‖F n x‖ ≤ b x := by
    filter_upwards [neg] with n hn
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (nn n x)]
    by_cases hx : x ∈ A
    · unfold b
      rw [indicator_of_mem hx]
      refine max_le ((hi n (sign C x) x).le.trans (add_le_add ?_ (err_mem n).2))
        (by positivity)
      exact target_le (by positivity) (add_le_of_nonpos_left
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (violation_sign x)))
    · unfold b
      rw [indicator_of_notMem hx]
      exact max_le (hn x hx).le le_rfl
  have conv := tendsto_integral_filter_of_dominated_convergence b (f := fun _ => 0)
    (.of_forall mf) bd ib lim
  rw [integral_zero] at conv
  obtain ⟨n, hn, hb, he⟩ := (neg.and (bd.and (conv.eventually (ge_mem_nhds hε)))).exists
  refine ⟨n, hn 0 ha.not_ge, fun t => ?_⟩
  exact (integral_mono_measure (bose_le_radial t) (.of_forall (nn n))
    (ib.mono' (mf n) hb)).trans he
lemma exists_cheap {ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    ∃ W : WallMask C H, ∀ t, (∫ x, max (W.M.profile x) 0 ∂(bose t)) ≤ ε := by
  choose M assign lo hi using fun n => Mask.exists_approx (fun s : Set C =>
    target H n s + PL.const (1 / (n + 1 : ℝ))) (err_mem n).1
  obtain ⟨n, hn, hc⟩ := cheap_index hH hε (fun i => (M i).profile) hi
  refine ⟨{ M := M n
            assign := assign n
            wall := target H n
            convex := fun _ => target_convex
            high := fun _ _ => target_high
            nonneg := fun {s} hs => by rw [target, if_neg hs]; exact le_sup_right
            le_clause := fun c x => by simpa using lo n c x
            neg := hn }, hc⟩
variable {R L X : Type} [CommRing R] {T : Bose R L X}
  (W : WallMask C H) {x : Signal R L X} {j : W.M.Y → X}
omit [Nonempty C]
lemma assign_head : W.assign none = ∅ := by
  by_contra h
  have hz := ((W.nonneg h).trans (W.le_clause none)) 0
  apply W.neg.not_ge
  simpa using hz
open Bose in
lemma resolve (ha : W.M.Applied T j x) (hx : T.Taps x 0) :
    ∃ u : Set C → Signal R L X, Resolution T H x u := by
  classical
  let u (s : Set C) := ∑ c with W.assign c = s, W.M.share j x c
  have wall (s) : T.Tapped (u s) (W.wall s) := by
    refine .sum (W.convex s) ?_
    intro c hc
    rw [← (Finset.mem_filter.mp hc).2]
    exact (ha.tappedShare c).mono (W.convex _) (W.le_clause c)
  have sum : ∑ s, u s = x := (Finset.sum_fiberwise ..).trans (W.M.sum_share j x)
  have side (s) (hs : s ≠ ∅) : T.Taps (u s) 0 :=
    (wall s).2 _ (by rw [Pair.pl_zero]; exact W.nonneg hs)
  have taps (s) : T.Taps (u s) 0 := by
    rcases ne_or_eq s ∅ with hs | rfl
    · exact side s hs
    · rw [← sum, ← Finset.add_sum_erase _ u (Finset.mem_univ ∅)] at hx
      simpa only [add_sub_cancel_right] using
        hx.sub (.sum (s := Finset.univ.erase ∅) (z := u)
          (fun s hs => side s (Finset.mem_erase.mp hs).1))
  refine ⟨u, sum, fun s => ⟨?_, ?_⟩⟩
  · have ht := (taps s).tapped
    rw [Pair.pl_zero] at ht
    exact ⟨_, (wall s).sup ht, le_sup_right,
      fun P hp => W.high s P ((PL.eval_mono le_sup_left P).trans hp)⟩
  · intro hs l
    unfold u
    rw [Finset.sum_apply, map_sum]
    apply Finset.sum_eq_zero
    rintro (_ | y) hc
    · exact (hs (((Finset.mem_filter.mp hc).2).symm.trans W.assign_head)).elim
    · simp [Signal.var]
end WallMask
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Pools ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Bose Set
variable {R L X Y : Type} [CommRing R] {T : Bose R L X}
  {C : Finset Cut} {H : ℝ}
  {S S' : Set (Signal R L X)}
structure Step (T : Bose R L X) (C : Finset Cut) (H : ℝ) (S S' : Set (Signal R L X)) : Prop where
  subset : S ⊆ S'
  operations (x : Signal R L X) (hx : x ∈ S) (y : Signal R L X) (hy : y ∈ S) :
    -x ∈ S' ∧ x + y ∈ S' ∧ x * y ∈ S'
  resolve (x : Signal R L X) (hx : x ∈ S) :
    ∃ u : Set C → Signal R L X,
      Resolution T H x u ∧ ∀ A : Finset (Set C), ∑ s ∈ A, u s ∈ S'
lemma Step.embeds (h : Step T C H S S') {U : Bose R L Y} {e : X → Y}
    (he : T.Embeds U e) : Step U C H (Signal.rename e '' S) (Signal.rename e '' S') where
  subset := image_mono h.subset
  operations := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_neg, ← map_add, ← map_mul]
    obtain ⟨hn, ha, hm⟩ := h.operations x hx y hy
    exact ⟨mem_image_of_mem _ hn, mem_image_of_mem _ ha, mem_image_of_mem _ hm⟩
  resolve := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hA⟩ := h.resolve x hx
    refine ⟨_, hu.embeds he, fun A => ?_⟩
    rw [← map_sum]
    exact mem_image_of_mem _ (hA A)
structure Pool (T : Bose R L X) (S : Set (Signal R L X)) : Prop where
  finite : S.Finite
  taps : ∀ x ∈ S, T.Taps x 0
lemma Pool.embeds (h : Pool T S) {U : Bose R L Y} {e : X → Y}
    (he : T.Embeds U e) : Pool U (Signal.rename e '' S) where
  finite := h.finite.image _
  taps := by
    rintro _ ⟨x, hx, rfl⟩
    exact he.taps (h.taps x hx)
lemma Pool.step (h : Pool T S)
    (hr : ∀ x ∈ S, ∃ u : Set C → Signal R L X, Resolution T H x u) :
    ∃ S', Pool T S' ∧ Step T C H S S' := by
  choose u hu using fun x : S => hr x x.property
  have := h.finite.to_subtype
  let A := (fun x => -x) '' S
  let B := image2 (· + ·) S S
  let D := image2 (· * ·) S S
  let E := range (fun p : S × Finset (Set C) => ∑ s ∈ p.2, u p.1 s)
  refine ⟨(S ∪ A) ∪ ((B ∪ D) ∪ E), ⟨?_, ?_⟩, (subset_union_left.trans subset_union_left), ?_, ?_⟩
  · exact (h.finite.union (h.finite.image _)).union
      (((h.finite.image2 _ h.finite).union (h.finite.image2 _ h.finite)).union (finite_range _))
  · rintro _ ((hx | ⟨x, hx, rfl⟩) | ((⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩) | ⟨⟨x, I⟩, rfl⟩))
    · exact h.taps _ hx
    · exact (h.taps x hx).neg
    · exact (h.taps x hx).add (h.taps y hy)
    · simpa using! Taps.mul (s := 0) (a := 0) (b := 0) (h.taps x hx) (h.taps y hy)
    · exact .sum fun s _ => ((hu x).loc s).taps
  · intro x hx y hy
    exact ⟨.inl (.inr ⟨x, hx, rfl⟩),
      .inr (.inl (.inl ⟨x, hx, y, hy, rfl⟩)),
      .inr (.inl (.inr ⟨x, hx, y, hy, rfl⟩))⟩
  · exact fun x hx => ⟨_, hu ⟨x, hx⟩, fun I => .inr (.inr ⟨(⟨x, hx⟩, I), rfl⟩)⟩
structure Chain (T : Bose R L X) (C : Finset Cut) (H : ℝ) (d : ℕ)
    (S : Set (Signal R L X)) where
  pool : ℕ → Set (Signal R L X)
  start : pool 0 = S
  mono : Monotone pool
  step : ∀ j < d, Step T C H (pool j) (pool (j + 1))
def Chain.cons {d : ℕ} (h : Step T C H S S') (c : Chain T C H d S') :
    Chain T C H (d + 1) S where
  pool j := Nat.casesOn j S c.pool
  start := rfl
  mono := by
    apply monotone_nat_of_le_succ
    rintro (_ | j)
    · exact h.subset.trans c.start.ge
    · exact c.mono (Nat.le_succ j)
  step := by
    rintro (_ | j) hj
    · change Step _ _ _ _ (c.pool 0)
      rw [c.start]
      exact h
    · exact c.step j (Nat.lt_of_succ_lt_succ hj)
variable [Nonempty C] {ε : ℝ}
lemma resolve_one (hH : 0 < H) (hε : 0 < ε) {x : Signal R L X} (hx : T.Taps x 0) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      ∃ u : Set C → Signal R L Y, Resolution U H (Signal.rename e x) u := by
  obtain ⟨W, h⟩ := WallMask.exists_cheap (C := C) hH hε
  refine ⟨_, _, _, ?_, W.resolve (T.applied_mask W.M x) ((T.embeds_mask W.M x).taps hx)⟩
  have hr : T.Read x 0 := Pair.pl_zero ▸ Read.tap hx
  refine .mask W.M hr W.neg ?_
  simpa using! fun t (_ : 0 < t) => h t
lemma resolve_pool (hH : 0 < H) (hε : 0 < ε) (fin : S.Finite)
    (hz : ∀ x ∈ S, T.Taps x 0) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      ∀ y ∈ Signal.rename e '' S,
        ∃ u : Set C → Signal R L Y, Resolution U H y u := by
  induction S, fin using Set.Finite.induction_on generalizing ε with
  | empty => exact ⟨_, _, _, .refl _ hε.le, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨Y, U, e, he, h⟩ := ih (half_pos hε)
      (fun y hy => hz y (mem_insert_of_mem _ hy))
    obtain ⟨Z, V, f, hf, hx⟩ := resolve_one (C := C) hH (half_pos hε)
      (he.embeds.taps (hz x (mem_insert x S)))
    refine ⟨Z, V, f ∘ e, add_halves ε ▸ he.trans hf, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← Signal.rename_rename]
    rcases hy with rfl | hy
    · exact hx
    · obtain ⟨u, hu⟩ := h _ (mem_image_of_mem _ hy)
      exact ⟨_, hu.embeds hf.embeds⟩
lemma build_chain (hH : 0 < H) (hε : 0 < ε) (d : ℕ) (hS : Pool T S) :
    ∃ (Y : Type) (U : Bose R L Y) (e : X → Y), T.Path U e ε ∧
      Nonempty (Chain U C H d (Signal.rename e '' S)) := by
  induction d generalizing X ε with
  | zero =>
    exact ⟨_, _, _, .refl _ hε.le, ⟨⟨fun _ => _, rfl, monotone_const, by simp⟩⟩⟩
  | succ d ih =>
    obtain ⟨Y, U, e, he, hr⟩ := resolve_pool (C := C) hH (half_pos hε) hS.finite hS.taps
    obtain ⟨S', hS', step⟩ := (hS.embeds he.embeds).step hr
    obtain ⟨Z, V, f, hf, ⟨c⟩⟩ := ih (half_pos hε) hS'
    refine ⟨Z, V, f ∘ e, add_halves ε ▸ he.trans hf, ?_⟩
    have s := step.embeds hf.embeds
    simp only [image_image, Signal.rename_rename] at s
    exact ⟨c.cons s⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Main ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
open Bose Set
variable {R k L X : Type} [CommRing R] [Field k] {T : Bose R L X}
  {π : R →+* k} {p m : ℕ}
  {D : Set Momentum} {g : Momentum → ℝ}
private def problem (T : Bose R L X) (p n : ℕ) (z : L → R)
    (hD : IsCompact D) (hg : ContinuousOn g D) : Problem R L where
  D := D
  closed := hD.isClosed
  z := z
  n := n
  constraint y i P Q := ∀ f, T.Tag p i (Signal.C y) f → P ∈ D ∧ f.eval Q ≤ g P
  closed_constraint y i := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun f => isClosed_iInter fun _ =>
      (hD.isClosed.preimage continuous_fst).isClosed_le
        (f.continuous_eval.comp continuous_snd).continuousOn
        (continuous_coe_real_ereal.comp_continuousOn
          (hg.comp continuousOn_fst (fun _ h => h)))
private lemma stage
    (kernel : ∀ x : R, π x = 0 → (p : R) ∣ x)
    (z : L → R) {n : ℕ} (hn : n ≤ m)
    (hD : IsCompact D) (hg : ContinuousOn g D) (pos : ∀ P ∈ D, 0 < g P)
    (d : ℕ) (C : Finset Cut) (F : Finset (L → R))
    {Y : Type} {U : Bose R L Y} {e : X → Y} (he : T.Embeds U e)
    (bad : ¬ ∃ f, U.Tag p n (Signal.C z) f ∧ ∀ P ∈ D, (g P : EReal) < f.eval P)
    {H : ℝ} (hH : ∀ P ∈ D, g P ≤ H)
    {S : Set (Signal R L Y)} (init : ∀ y ∈ F, Signal.C y ∈ S)
    (c : Chain U C H d S) :
    Nonempty (Stage π m (problem T p n z hD hg) d C F) := by
  have h₀ : ∃ f, U.Tag p n (Signal.C z) f := ⟨_, .read (.tap (.center z))⟩
  have h := mt (compact_tag hD hg h₀) bad
  push Not at h
  obtain ⟨P, hP, h⟩ := h
  let G : Gap π m U := ⟨p, kernel, g P, pos P hP⟩
  have hG : G.G ≤ H := hH P hP
  refine ⟨{
    B := Signal R L Y
    s := G.spectra
    P := P
    mem := hP
    fail := ?_
    respects := ?_
    pool := c.pool
    mono := c.mono
    base := fun y hy => c.start.symm.subset (init y hy)
    operations := fun j hj => (c.step j hj).operations
    split := ?_
    product := ?_
  }⟩
  · change P ∈ G.spec n (Signal.C z)
    intro f hf
    rw [min_eq_left hn] at hf
    exact h f hf
  · intro y i Q hq f hf
    exact ⟨hP, G.bound hq (by simpa using! he.tag hf)⟩
  · intro j hj x hx
    obtain ⟨_, hres, parts⟩ := (c.step j hj).resolve x hx
    exact hres.split parts hG
  · intro j hj x hx y hy i Q hq
    obtain ⟨_, hu, -⟩ := (c.step j hj).resolve x hx
    obtain ⟨_, hv, -⟩ := (c.step j hj).resolve y hy
    exact hu.product hv hG hq
theorem transfer : Theorem := by
  intro R k L X _ _ _ T π surj p m kernel z n hn D hD g hg pos test Y _ U e he ε hε
  by_contra fail
  have allStages (d C F) (hc : C.Nonempty) :
      Nonempty (Stage π m (problem T p n z hD hg) d C F) := by
    let S : Set (Signal R L Y) := Signal.C '' (F : Set (L → R))
    have hS : Pool U S :=
      ⟨F.finite_toSet.image _, by rintro _ ⟨y, _, rfl⟩; exact .center y⟩
    obtain ⟨b, hb⟩ := (hD.image_of_continuousOn hg).bddAbove
    have hH : 0 < max b 1 := lt_max_of_lt_right one_pos
    have := hc.to_subtype
    obtain ⟨Z, V, f, path, ⟨c⟩⟩ := build_chain (C := C) hH hε d hS
    refine stage kernel z hn hD hg pos d C F (he.trans path.embeds)
      (fun h => fail ⟨_, _, _, path, h⟩)
      (fun P hP => (hb (mem_image_of_mem g hP)).trans (le_max_left ..)) ?_ c
    intro y hy
    exact ⟨_, mem_image_of_mem _ hy, Signal.rename_C _ _⟩
  obtain ⟨A, φ, P, hP, bad, respects⟩ := compactness surj allStages
  exact test P hP A φ (fun y i f hf Q hlt hq => hlt.not_ge
    (respects y i Q hq f hf).2) bad
end OAI.NumberTheory.ExtendedRiemannHypothesis.Transfer
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor
open NumberField
variable {K X Y I : Type} [Field K]
section
variable (v : InfinitePlace K)
lemma archEu_nonneg (T : X → K) : 0 ≤ archEu v T := Real.sqrt_nonneg _
@[simp] lemma archEu_zero : archEu v (0 : X → K) = 0 := by simp [archEu]
@[simp] lemma archEu_neg (T : X → K) : archEu v (-T) = archEu v T := by
  simp [archEu, InfinitePlace.coe_apply]
lemma archEu_unit [Unique X] : archEu v (1 : X → K) = 1 := by
  simp [archEu, finsum_eq_sum_of_fintype]
lemma archEu_mk [Fintype X] (σ : K →+* ℂ) (T : X → K) :
    archEu (.mk σ) T = ‖WithLp.toLp 2 (σ ∘ T)‖ := by
  rw [archEu, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq]
  rfl
lemma archEu_pos [Finite X] {T : X → K} (h : T ≠ 0) : 0 < archEu v T := by
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [archEu, finsum_eq_sum_of_fintype, Real.sqrt_pos]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ _, pow_pos (InfinitePlace.pos_iff.mpr hx) _⟩
lemma archEu_sum_le [Finite X] (s : Finset I) (T : I → X → K) :
    archEu v (∑ i ∈ s, T i) ≤ ∑ i ∈ s, archEu v (T i) := by
  let := Fintype.ofFinite X
  have eq : v.embedding ∘ (∑ i ∈ s, T i) = ∑ i ∈ s, (v.embedding ∘ T i) := by
    ext; simp [Finset.sum_apply]
  rw [← v.mk_embedding]
  simp_rw [archEu_mk, eq, WithLp.toLp_sum]
  exact norm_sum_le _ _
lemma archEu_smul [Finite X] (c : K) (T : X → K) :
    archEu v (c • T) = v c * archEu v T := by
  let := Fintype.ofFinite X
  simp only [archEu, finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, map_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq]
  exact v.val.nonneg _
lemma archEu_tmul [Finite X] [Finite Y] (T : X → K) (U : Y → K) :
    archEu v (tmul T U) = archEu v T * archEu v U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    tmul, map_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul (by positivity)]
lemma archEu_tpi [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (T : ∀ i, A i → K) :
    archEu v (tpi T) = ∏ i, archEu v (T i) := by
  classical
  let := fun i => Fintype.ofFinite (A i)
  simp only [archEu, finsum_eq_sum_of_fintype, tpi, map_prod]
  rw [← Real.sqrt_prod _ (fun _ _ => by positivity), Fintype.prod_sum]
  simp only [Finset.prod_pow]
lemma archEu_tpow [Finite X] (T : X → K) (n : ℕ) :
    archEu v (tpow T n) = archEu v T ^ n := by simp [tpow, archEu_tpi]
end
variable [NumberField K]
lemma arch_unit [Unique X] : arch (1 : X → K) = 0 := by simp [arch, archEu_unit]
lemma arch_tmul [Finite X] [Finite Y] {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    arch (tmul T U) = arch T + arch U := by
  unfold arch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [archEu_tmul, Real.log_mul (archEu_pos v hT).ne' (archEu_pos v hU).ne', mul_add]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Word ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Real OAI.NumberTheory.Transcendence Arith
variable {K : Type} [Field K] [NumberField K]
namespace Price
theorem arch_le_of_sum_le_exp {X : Type} [Fintype X] {T : X → K}
    (hT : T ≠ 0) {A : ℝ} (h : ∀ v : InfinitePlace K, ∑ x, v (T x) ≤ exp A) :
    arch T ≤ A := by
  calc
    _ ≤ ∑ v : InfinitePlace K, (Place.inf v).weight * A := Finset.sum_le_sum fun v _ => by
      gcongr
      · exact (Place.inf v).weight_pos.le
      rw [Real.log_le_iff_le_exp (archEu_pos v hT), archEu, finsum_eq_sum_of_fintype]
      apply le_trans _ (h v)
      exact sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => v.val.nonneg _,
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => v.val.nonneg _⟩
    _ = A := by rw [← Finset.sum_mul, Place.sum_weight_inf, one_mul]
end Price
namespace Activation.Arch
theorem arch_words {B : Type} (f : B → K) (cost : B → ℝ)
    (hs : ∀ v : InfinitePlace K, Summable fun b => v (f b) * exp (-cost b)) :
    ∃ C : ℝ, ∀ (n : ℕ) {X : Type} [Finite X] (e : X → Fin n → B),
      Function.Injective e → ∀ d : ℝ, (∀ x, ∑ i, cost (e x i) = d) →
      ∀ T : X → K, (∀ x, T x = ∏ i, f (e x i)) → T ≠ 0 →
        Price.arch T ≤ n * C + d := by
  let F (v : InfinitePlace K) (b : B) := v (f b) * exp (-cost b)
  obtain ⟨C, hC⟩ := Set.finite_range (fun v => ∑' b, F v b) |>.bddAbove
  refine ⟨C, ?_⟩
  intro n X _ e he d hd T hT hn
  let := Fintype.ofFinite X
  apply Price.arch_le_of_sum_le_exp hn
  intro v
  have nn (b) : 0 ≤ F v b := mul_nonneg (v.val.nonneg _) (exp_nonneg _)
  rw [exp_add, ← div_le_iff₀ (exp_pos d), div_eq_mul_inv, ← exp_neg]
  calc
    _ = ∑ x, ∏ i, F v (e x i) := by
      simp_rw [F, Finset.prod_mul_distrib, ← map_prod, ← exp_sum, Finset.sum_neg_distrib,
        hd, Finset.sum_mul, hT]
    _ ≤ ∏ _i : Fin n, ∑' b, F v b := sum_pi_le _ (fun _ => nn) (fun _ => hs v) he _
    _ ≤ exp (n * C) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, exp_nat_mul]
      exact pow_le_pow_left₀ (tsum_nonneg nn)
        ((hC (Set.mem_range_self v)).trans ((le_add_of_nonneg_right zero_le_one).trans
          (add_one_le_exp C))) _
end Activation.Arch
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
theorem coe_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    ↑(MvPolynomial.map φ p) = MvPowerSeries.map φ (p : MvPowerSeries σ R) := by
  ext
  simp [MvPolynomial.coeff_map]
open Graded
variable {R S S' K L X : Type} [CommRing R] [CommRing S] [CommRing S'] [Field K]
  (T : Bose R L X)
theorem ext {T U : Bose R L X} (label : T.label = U.label) (row : T.row = U.row)
    (I : T.I = U.I) (loc : T.loc ≍ U.loc) (tap : T.tap ≍ U.tap) : T = U := by
  cases T; cases U; dsimp at *
  cases I
  cases loc; cases tap
  subst_vars
  rfl
lemma map_map (φ : R →+* S) (ψ : S →+* S') :
    (T.map φ).map ψ = T.map (ψ.comp φ) :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_map ..)
lemma map_id : T.map (RingHom.id R) = T :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_id ..)
@[simp] lemma powers_zero : T.powers 0 = 1 := by simp [powers]
lemma powers_single (i : T.I) (n : ℕ) :
    T.powers (Finsupp.single i n) = T.tap i ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma powers_add (d e : T.I →₀ ℕ) : T.powers (d + e) = T.powers d * T.powers e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)
lemma powers_map (φ : R →+* S) (d : T.I →₀ ℕ) :
    (T.map φ).powers d = Signal.map φ (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma powers_comap {L' : Type} (f : L' → L) (d : T.I →₀ ℕ) :
    (T.comap f).powers d = Signal.comap f (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma powers_addRows {Y : Type} (r : Y → Pair) (d : T.I →₀ ℕ) :
    (T.addRows r).powers d = Signal.rename Sum.inl (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma map_addRows {Y : Type} (r : Y → Pair) (φ : R →+* S) :
    (T.addRows r).map φ = (T.map φ).addRows r :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <| funext fun _ => Signal.map_rename ..)
variable (t : ℝ)
lemma graded_coeff (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    (T.graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * (T.powers d.2 l : MvPowerSeries X R)) := rfl
lemma graded_map_coeff (φ : R →+* S) (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    ((T.map φ).graded t (BoseWeight.map φ w)).coeff l d = φ ((T.graded t w).coeff l d) := by
  erw [graded_coeff, BoseWeight.map_apply, powers_map, Signal.map_apply, coe_map,
    ← map_mul, MvPowerSeries.coeff_map]
variable [Finite L] [Finite X]
lemma press_map (T : Bose R L X) (φ : R →+* S) (P : Pricing S K) (t : ℝ)
    (w : BoseWeight K L X) :
    (T.map φ).press P t w = T.press (P.comp φ) t w :=
  congrArg (fun U : Bose K L X => (U.graded t w).pressure P.price) (T.map_map φ P.map)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Read ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {R L α : Type} [CommRing R] [Finite α]
variable (V : View Plane L) (M : α → Mask) (x : α → L → R)
lemma applied_maskBose (i : α) :
    (M i).Applied (V.maskBose M x) (fun y => Sum.inr ⟨i, y⟩) (Signal.C (x i)) := by
  simpa only [Signal.rename_C] using
    (Bose.empty R V).applied_masks M (fun j => Signal.C (x j)) i
lemma read_maskBose (i : α) :
    (V.maskBose M x).Read (Signal.C (x i)) (M i).profile :=
  (V.applied_maskBose M x i).read
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Thermal ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter
def Covered {K L : Type} [Field K] [NumberField K] (S : Sensors (𝓞 K) L)
    (V : View Plane L) (v : FinPlace K) (c : ℝ)
    (z : L → 𝓞 K) (plus minus : Tent) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (req : α → PL → Prop) (δ : ℝ), 0 < δ ∧
      (∀ a, n a ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n a) (v.toWhole ∘ z) (req a)) ∧
      ∀ P : Plane, max 0 (minus.W (P 0)) < plus.W (P 0) → ∃ a,
        plus.W (P 0) ≤ max 0 (minus.W (P 0)) + c * (n a * dLog v.resPrime) ∧
        ∀ g, req a g → plus.W (P 0) + δ ≤ g P
def Thermal : Prop :=
  ∀ {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    [Finite L] [Nonempty L] (H : ColdPrice A) (i : K →+* A) (V : View Plane L)
    (S T : Sensors (𝓞 K) L) (minus : T.I → Tent) (v : FinPlace K) {c : ℝ} (_ : 0 < c),
    (∀ j, Covered S V v c (T.z j) (T.tent j) (minus j)) →
    ∀ ε > 0, ∀ᶠ t in barFilter, ∀ (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
      (S ++ T).price V (p.pricing ht) t ≤
        (S ++ { T with tent := minus }).bar V (H.global i) + ε
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Global ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open scoped Topology
variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak goal : ℝ} {d u : T.I → ℝ}
private structure Design (S T : Sensors (𝓞 K) L) (V : View Plane L)
    (d : T.I → ℝ) (peak goal : ℝ) where
  Knob : Type
  [fin : Finite Knob]
  region : Set (Knob → ℝ)
  region_mem : region ∈ 𝓝 0
  tent : (Knob → ℝ) → T.I → Tent
  cut {θ} (h : θ ∈ region) (j) : (tent θ j).ValidCut (d j)
  bound {θ} (h : θ ∈ region) (j s) : (tent θ j).W s ≤ peak
  anchor {θ} (h : θ ∈ region) (j s) (hs : 0 < (T.tent j).W s) :
    (T.tent j).W s ≤ (tent θ j).W s
  mono {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (hle : θ ≤ φ) (j s) :
    (tent θ j).W s ≤ (tent φ j).W s
  shift {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    {r : ℝ} (hr : 0 ≤ r) (hshift : ∀ i, φ i = θ i - r) (j s) :
    ((tent θ j).lower r).W s = (tent φ j).W s
  D : Finset (FinPlace K)
  nonempty : D.Nonempty
  dir : FinPlace K → Knob → ℝ
  gain (i) : goal ≤ ∑ v ∈ D, v.place.weight * dir v i
  cover {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    (v : FinPlace K) (c : ℝ) (hstep : φ = θ - c • dir v) (j) :
    Covered S V v c (T.z j) (tent θ j) (tent φ j)
local instance _inst_design_fin {K L : Type} [Field K] [NumberField K] {S T : Sensors (𝓞 K) L} {V : View Plane L} {d : T.I → ℝ} {peak goal : ℝ} (D : Design S T V d peak goal) : Finite D.Knob := D.fin
private lemma design [Nonempty T.I] (hp : 0 < peak) (hg : 0 < goal)
    (window : ∀ j, (T.tent j).Window (d j) (u j) peak)
    (gain : ∀ j, Gains S V (T.z j) (T.tent j) (d j) (u j) goal) :
    Nonempty (Design S T V d peak goal) := by
  classical
  choose ρ hρ hex using gain
  choose δ hδ gains using hex
  let P := fun j => (perturb hp (hρ j) (half_pos (hδ j)) (window j)).some
  let Knob := Σ j, (P j).I
  choose E n total cert using fun i : Knob =>
    gains i.1 ((P i.1).center i.2) ((P i.1).center_mem i.2)
  let D := Finset.univ.biUnion E
  let dir (v : FinPlace K) (i : Knob) : ℝ :=
    if v ∈ E i then (n i v : ℝ) * dLog v.resPrime else 0
  have totals (i : Knob) : goal ≤ ∑ v ∈ D, v.place.weight * dir v i := by
    rw [← Finset.sum_subset (s₁ := E i) (s₂ := D)]
    · apply (total i).trans_eq
      exact Finset.sum_congr rfl fun v hv => by simp [dir, hv]
    · intro v hv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩
    · intro v _ hv; simp [dir, hv]
  have hD : D.Nonempty := by
    let i : Knob := ⟨Classical.ofNonempty, Classical.ofNonempty⟩
    contrapose! hg
    simpa [hg] using totals i
  let slice (θ : Knob → ℝ) (j : T.I) := fun k => θ ⟨j, k⟩
  refine ⟨{
    Knob := Knob
    region := {θ | ∀ j, slice θ j ∈ (P j).region}
    region_mem := eventually_all.mpr fun j => by
      have hc : ContinuousAt (fun θ => slice θ j) 0 :=
        (continuous_pi (fun k => continuous_apply (⟨j, k⟩ : Knob))).continuousAt
      exact hc.eventually (P j).region_mem
    tent θ j := (P j).tent (slice θ j)
    cut h j := (P j).cut (h j)
    bound h j := (P j).bound (h j)
    anchor h j := (P j).anchor (h j)
    mono h h' hle j := (P j).mono (h j) (h' j) (fun _ => hle _)
    shift h h' _ hr hshift j := (P j).shift (h j) (h' j) hr (fun _ => hshift _)
    D := D
    nonempty := hD
    dir := dir
    gain := totals
    cover := ?_
  }⟩
  intro θ φ h h' v c hstep j
  refine ⟨{k : (P j).I // v ∈ E ⟨j, k⟩}, inferInstance,
    fun a => n ⟨j, a.1⟩ v,
    fun a g => ∀ q : Plane, q 0 ∈ Icc (d j) (u j) →
      |Real.log (q 0) - Real.log ((P j).center a.1)| ≤ ρ j →
      (T.tent j).W (q 0) + δ j ≤ g q,
    _, half_pos (hδ j), fun a => cert _ v a.2, ?_⟩
  intro q hq
  obtain ⟨k, loss, hopen⟩ := (P j).loss (h j) (h' j) (q 0)
  have hj : slice θ j k - slice φ j k = c * dir v ⟨j, k⟩ := by
    simp [hstep, slice]
  rw [hj] at loss
  have hv : v ∈ E ⟨j, k⟩ := by
    by_contra hn
    simp only [dir, if_neg hn, mul_zero, sub_nonpos] at loss
    exact hq.not_ge (loss.trans (le_max_right ..))
  simp only [dir, if_pos hv] at loss
  refine ⟨⟨k, hv⟩, (sub_le_iff_le_add'.mp loss).trans (add_le_add_left (le_max_right ..) _), ?_⟩
  obtain ⟨hs, close, hb⟩ := hopen ((le_max_left ..).trans_lt hq)
  intro g hreq
  apply le_trans _ (hreq q hs close)
  linarith only [hb]
theorem law_of_thermal [Sensors.Law] (heat : Thermal) : Law := by
  constructor
  intro K A L _ _ _ _ _ _ H i hPF V S T U h r peak d u old hU hh hr hp hw window gain
  let R := r / 2
  have hR : 0 ≤ R := (half_pos hr).le
  rcases isEmpty_or_nonempty T.I with hempty | hT
  · have hle := S.bar_append_le (T := T) V (H.global i) (fun j => isEmptyElim j)
    rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact (mul_nonpos_of_nonneg_of_nonpos hR (sub_nonpos.mpr hle)).trans (mul_nonneg hp.le hU)
  obtain ⟨f⟩ := design hp (add_pos_of_nonneg_of_pos hh hr) window gain
  let bent (θ : f.Knob → ℝ) := { T with tent := f.tent θ }
  let P := H.global i
  let B θ := (S ++ bent θ).bar V P
  let C θ t := (S ++ (bent θ).lower (fun _ => t)).bar V P
  have lower : Lowering f.region B C := by
    constructor
    · intro θ hθ φ hφ hle
      exact S.bar_append_mono V P (fun j => .inr
        ⟨_, (bent φ).has j, fun s => le_max_of_le_left (f.mono hθ hφ hle j s)⟩)
    · exact fun _ _ => Sensors.Law.convex ..
    · intro θ φ t hθ hφ ht hs
      apply le_antisymm
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, (bent φ).has j, fun s => le_max_of_le_left (f.shift hθ hφ ht hs j s).le⟩)
      · exact S.bar_append_mono V P (fun j => .inr
          ⟨_, ((bent θ).lower (fun _ => t)).has j,
            fun s => le_max_of_le_left (f.shift hθ hφ ht hs j s).ge⟩)
  have hz : ∀ θ ∈ f.region, C θ peak ≤ S.bar V P := by
    intro θ hθ
    apply S.bar_append_le
    intro j s
    change ((f.tent θ j).lower peak).W s ≤ 0
    rw [Tent.W_lower, max_eq_left hp.le]
    exact sub_nonpos.mpr (f.bound hθ j s)
  have hb : ∀ θ ∈ f.region, (S ++ T).bar V P ≤ B θ := by
    intro θ hθ
    apply S.bar_append_mono
    intro j
    refine .inr ⟨_, (bent θ).has j, fun s => ?_⟩
    rcases le_or_gt ((T.tent j).W s) 0 with hs | hs
    · exact le_max_of_le_right hs
    · exact le_max_of_le_left (f.anchor hθ j s hs)
  have : Nonempty f.D := f.nonempty.to_subtype
  let w (v : f.D) := v.val.place.weight
  have mass : 0 < ∑ v, w v :=
    Finset.sum_pos (fun v _ => v.val.place.weight_pos) Finset.univ_nonempty
  have gains : ∀ k, h + R + R ≤ ∑ v, w v * f.dir v k := by
    intro k
    rw [add_assoc, add_halves]
    exact (f.gain k).trans_eq (f.D.sum_attach (fun v => v.place.weight * f.dir v k)).symm
  rw [mul_assoc (4 : ℝ), Finset.mul_sum]
  simp_rw [mul_one_div]
  refine penalty_bound lower f.region_mem hp hz hb (add_nonneg hh hR) hR
    rfl mass (a := fun (v : f.D) => f.dir v) gains ?_
  intro θ hθ
  have hθ' := mem_of_mem_nhds hθ
  have near : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ v : f.D, θ - c • f.dir v ∈ f.region := by
    rw [eventually_all]
    intro v
    have ct : ContinuousAt (fun c : ℝ => θ - c • f.dir v) 0 := by fun_prop
    exact ct.eventually (by simpa)
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with c step (hc : 0 < c)
  refine Sensors.Law.pf (T := bent θ) (D := f.D) (d := d) (B := fun v => B (θ - c • f.dir v))
    hPF old hh hR hw (f.cut hθ') rfl mass hc ?_
  exact fun ε hε => eventually_all.mpr fun v =>
    heat H i V S (bent θ) (f.tent (θ - c • f.dir v)) v hc (f.cover hθ' (step v) v c rfl) ε hε
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Read ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open OAI.NumberTheory.Transcendence.Tensor (Plane)
lemma Has.read {R L : Type} [CommRing R]
    {S : Sensors R L} {z : L → R} {t : Tent}
    (V : View Plane L) (h : S.Has z t) :
    (S.bose V).Read (Signal.C z) t.mask.profile := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact V.read_maskBose S.masks S.z i
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.ProductFormula ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
variable {K A : Type} [Field K] [NumberField K] [Field A]
section View
variable {X : Type} {V : View Plane X}
theorem pf_view {H : ColdPrice A} {i : K →+* A} (pf : H.ProductFormulaAt i)
    [Finite X] (sep : V.Separates)
    {T : X → K} (hne : T ≠ 0) (hint : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ P : ∀ v : s, H.Sample i τ v,
      0 ≤ (∑ v : s, v.val.place.weight *
        (((P v).price.cost V (i ∘ T)).unbotD 0 - (H.cost V (i ∘ T)).unbotD 0)) +
        τ * Price.arch T := by
  have ne : V.expand T ≠ 0 := (sep.expand_eq_zero T).not.mpr hne
  have int : ∀ y, IsIntegral ℤ (V.expand T y) := by
    intro y
    by_cases hy : y ∈ Set.range V.encode
    · obtain ⟨x, rfl⟩ := hy
      rw [sep.expand_encode T]
      exact hint x
    · rw [V.expand_of_notMem T hy]
      exact isIntegral_zero
  have arch : Price.arch T = Price.arch (V.expand T) := by
    unfold Price.arch Price.archEu
    let := Fintype.ofFinite X
    let := Fintype.ofFinite V.Space
    refine Finset.sum_congr rfl fun v _ =>
      congrArg (fun x => (Place.inf v).weight * Real.log (Real.sqrt x)) ?_
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact Fintype.sum_of_injective V.encode sep.injective _ _
      (fun y hy => by simp [V.expand_of_notMem T hy]) (fun x => by rw [sep.expand_encode T])
  unfold Price.cost
  rw [V.expand_hom i T, arch]
  exact pf V.layout ne int s hτ
end View
open Graded
variable {L X I : Type} [Finite L] [Finite X] [Finite I]
private theorem pf_arithmetic {V : Type} [Fintype V]
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (M : ℝ) (hM : M = ∑ v, w v)
    (n : ℝ) (hn : 0 < n) (C c arch τ : ℝ)
    (hτ : 0 ≤ τ) (harch : arch ≤ n * C + c)
    (cost neg pos negPrice : ℝ) (thermal posPrice : V → ℝ)
    (hpf : 0 ≤ (∑ v, w v * (thermal v - cost)) + τ * arch)
    (hneg : M * (n * negPrice) ≤ M * (cost + neg) + τ * n)
    (hsco : M * (pos - neg) = τ * c)
    (hprice : ∀ v, (thermal v + pos) / n ≤ posPrice v) :
    M * negPrice ≤ (∑ v, w v * posPrice v) + τ * (C + 1) := by
  apply le_of_mul_le_mul_left _ hn
  have hp : ∑ v, w v * thermal v + M * pos ≤ n * ∑ v, w v * posPrice v := by
    rw [hM, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, mul_comm n, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp (hprice v)) (hw v)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hM] at hpf
  linarith [mul_le_mul_of_nonneg_left harch hτ]
theorem pf_pressure {H : ColdPrice A} {i : K →+* A}
    (pf : H.ProductFormulaAt i)
    (a : L → Deg X I → 𝓞 K) (budget : Deg X I →+ ℝ)
    (hs : ∀ v : InfinitePlace K, Summable fun p : L × Deg X I =>
      v (a p.1 p.2) * Real.exp (-budget p.2)) :
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M τ : ℝ) (_ : M = ∑ v : s, v.val.place.weight)
      (_ : 0 < M) (_ : 0 < τ)
      (neg pos : Graded A L X I)
      (_ : ∀ n d, neg.sectorView n d = pos.sectorView n d)
      (_ : neg.coeff = fun l d => i (a l d))
      (_ : pos.coeff = fun l d => i (a l d))
      (_ : ∀ d, M * (pos.score d - neg.score d) = τ * budget d)
      (r : ℝ) (q : ∀ v : s, H.Sample i τ v → ℝ)
      (_ : neg.pressure H.toPrice = r)
      (_ : ∀ v P, pos.pressure (P : H.Sample i τ v.val).price = q v P),
      ∃ P : ∀ v : s, H.Sample i τ v,
        M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + τ * C := by
  obtain ⟨C, hC⟩ := arch_words (fun p : L × Deg X I => (a p.1 p.2 : K)) (fun p => budget p.2) hs
  refine ⟨C + 1, ?_⟩
  intro s M τ hm hM hτ neg pos view cn cp score r q hr hq
  obtain ⟨n, hn, d, ne, near⟩ :=
    (neg.lt_pressure_iff (p := H.toPrice) (e := ((r - τ / M : ℝ) : EReal))).mp <| by
      rw [hr]
      exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ (div_pos hτ hM))
  rw [EReal.coe_lt_coe_iff] at near
  have same : pos.sector n d = neg.sector n d := by funext; simp only [sector, cn, cp]
  let T (x : (Fin n → L) × Word n d) : K := ∏ j, (a (x.1 j) (x.2 j) : K)
  have map : i ∘ T = neg.sector n d := by
    funext
    simp only [Function.comp_apply, T, map_prod, sector, cn]
  have ne' : T ≠ 0 := fun h => ne (by rw [← map, h]; ext; simp)
  have int (x) : IsIntegral ℤ (T x) :=
    show T x ∈ (integralClosure ℤ K) from
      prod_mem fun j _ => (a (x.1 j) (x.2 j)).property
  have harch : Price.arch T ≤ n * C + budget d := by
    refine hC n (fun (x : (Fin n → L) × Word n d) j => (x.1 j, x.2 j)) ?_ _ ?_ T (fun _ => rfl) ne'
    · intro x y h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (Word.ext fun j => congrArg Prod.snd (congrFun h j))
    · intro x
      simp only [← map_sum, Word.sum_eq]
  obtain ⟨P, hP⟩ := pf_view pf (neg.sectorView_separates n d) ne' int s hτ
  rw [map] at hP
  have n_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨P, pf_arithmetic (fun v : s => v.val.place.weight) (fun v => v.val.place.weight_pos.le)
    M hm n n_pos C _ _ _ hτ.le harch ((neg.cost H.toPrice n d).unbotD 0) _ _ _
    (fun v => (neg.cost (P v).price n d).unbotD 0) _ hP ?_ (score d) ?_⟩
  · rw [rate, sub_lt_iff_lt_add, div_add_div _ _ n_pos.ne' hM.ne',
      lt_div_iff₀ (mul_pos n_pos hM)] at near
    linarith
  · intro v
    have h := pos.rate_le_pressure (P v).price hn (same.symm ▸ ne)
    simpa only [hq, rate, Graded.cost, same, ← view, EReal.coe_le_coe_iff] using h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Bose ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open Graded NumberField OAI.NumberTheory.Transcendence Arith
variable {K A L X : Type} [Field K] [Field A]
def normIntegral (v : InfinitePlace K) : MulRingNorm (𝓞 K) :=
  MulRingNorm.mulRingNormEquivAbsoluteValue.symm
    (v.val.comp RingOfIntegers.coe_injective)
variable (T : Bose (𝓞 K) L X) (a : X → ℝ) (b : T.I → ℝ)
def damp (c : ℝ) : Bose (𝓞 K) L X :=
  T.place (fun x => ⟨(T.row x).site, (T.row x).b - c * a x⟩)
    (fun i => ⟨(T.loc i).site, (T.loc i).b - c * b i⟩)
private def budget : Deg X T.I →+ ℝ :=
  (T.place (fun x => ⟨0, a x⟩) (fun i => ⟨0, b i⟩)).score 1
private theorem score_apply (d : Deg X T.I) (t : ℝ) :
    T.score t d =
      (d.2.sum (fun i n => n * (T.loc i).b) - d.1.sum (fun x n => n * (T.row x).b)) / t := rfl
private theorem score_damp (d : Deg X T.I) (c t : ℝ) :
    T.score t d - (damp T a b c).score t d = (c * budget T a b d) / t := by
  unfold budget
  erw [score_apply, score_apply, score_apply, div_one, ← sub_div]
  simp only [damp, Bose.place]
  congr 1
  simp_rw [mul_sub, mul_left_comm _ c, Finsupp.sum_sub, ← Finsupp.mul_sum]
  abel
variable [Finite L] [Finite X]
private theorem summable
    (h : ∀ v i l, MvPolynomial.l1 (normIntegral v) (radius ∘ a) (T.tap i l) < Real.exp (b i))
    (v : InfinitePlace K) :
    Summable (fun p : L × Deg X T.I =>
      v ((T.graded 1 1).coeff p.1 p.2) * Real.exp (-budget T a b p.2)) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite T.I
  let := Fintype.ofFinite L
  refine (summable_prod_of_nonneg ?_).mpr ⟨fun l => ?_, (hasSum_fintype _).summable⟩
  · exact fun _ => mul_nonneg (v.val.nonneg _) (Real.exp_nonneg _)
  have H := summable_weighted (normIntegral v) a b (fun i => T.tap i l) (fun i => h v i l)
  have formula (d : Deg X T.I) :
      budget T a b d = (∑ i, d.2 i * b i) - ∑ x, d.1 x * a x := by
    unfold budget
    erw [score_apply, div_one]
    simp only [Bose.place]
    rw [Finsupp.sum_fintype, Finsupp.sum_fintype] <;> simp
  simp_rw [formula, Bose.graded_coeff, Pi.one_apply, one_mul, MvPolynomial.coeff_coe,
    Bose.powers, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_apply, Pi.pow_apply]
  exact H
variable [NumberField K]
theorem pf_bose
    (h : ∀ v j l, MvPolynomial.l1 (normIntegral v) (radius ∘ a) (T.tap j l) < Real.exp (b j))
    {H : ColdPrice A} {i : K →+* A} (pf : H.ProductFormulaAt i) :
    let f := i.comp (algebraMap (𝓞 K) K)
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M c t τ : ℝ),
      M = ∑ v : s, v.val.place.weight → 0 < M →
      τ = M * c / t → 0 < τ →
      ∀ (r : ℝ) (q : ∀ v : s, H.Sample i τ v → ℝ),
      (((damp T a b c).map f).graded t 1).pressure H.toPrice = r →
      (∀ v P, ((T.map f).graded t 1).pressure (P : H.Sample i τ v.val).price = q v P) →
      ∃ P : ∀ v : s, H.Sample i τ v,
        M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + τ * C := by
  intro f
  obtain ⟨C, hC⟩ := pf_pressure pf _ _ (summable T a b h)
  refine ⟨C, ?_⟩
  intro s M c t τ hm hM hτ hτ' r q hr hq
  have coeff : ((T.map f).graded t 1).coeff =
      fun l d => f ((T.graded 1 1).coeff l d) := by
    funext l d
    have := T.graded_map_coeff t f 1 l d
    rw [map_one] at this
    exact this
  exact hC s M τ hm hM hτ'
    (((damp T a b c).map f).graded t 1)
    ((T.map f).graded t 1)
    (fun _ _ => rfl)
    coeff coeff
    (fun d => by
      change M * (T.score t d - (damp T a b c).score t d) = _
      rw [score_damp, hτ]
      ring)
    r q hr hq
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Sensor ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
open NumberField OAI.NumberTheory.Transcendence Tensor Arith
open Real MvPolynomial
private theorem head_budget {K X : Type} [Field K] (v : InfinitePlace K) (a : X → ℝ)
    (x : X) (h R : ℝ) (hx : a x = h + R) (z : 𝓞 K) (hz : v z ≤ exp h) :
    l1 (normIntegral v) (radius ∘ a) (C z - MvPolynomial.X x) <
      exp (h + R + exp (-R)) := by
  refine lt_of_le_of_lt (map_sub_le_add _ _ _) ?_
  rw [l1_C, l1_X, map_one, one_mul]
  change v z + exp (a x) < _
  rw [hx, exp_add (h + R)]
  calc
    _ ≤ exp h + exp (h + R) := by gcongr
    _ = exp (h + R) * (exp (-R) + 1) := by rw [mul_add, mul_one, ← exp_add]; ring_nf
    _ < _ := mul_lt_mul_of_pos_left (add_one_lt_exp (exp_pos _).ne') (exp_pos _)
variable {K A L : Type} [Field K] [Field A] (S : Sensors (𝓞 K) L)
  (V : View Plane L) (h R δ : S.I → ℝ)
private abbrev Rows := Empty ⊕ Σ i, (S.masks i).Y
private abbrev Taps := Empty ⊕ Σ i, (S.masks i).Tap
private def rowBudget : Rows S → ℝ :=
  Sum.elim Empty.elim fun y => h y.1 + R y.1
private def tapBudget : Taps S → ℝ :=
  Sum.elim Empty.elim fun y =>
    h y.1 + R y.1 + Sum.elim (fun _ => exp (-R y.1)) (fun _ => δ y.1) y.2
private theorem budget_ok (hd : ∀ i, 0 < δ i)
    (hz : ∀ i l (v : InfinitePlace K), v (S.z i l) ≤ exp (h i)) :
    ∀ v j l, l1 (normIntegral v) (radius ∘ rowBudget S h R) ((S.bose V).tap j l) <
      exp (tapBudget S h R δ j) := by
  intro v j l
  change Taps S at j
  rcases j with j | ⟨i, f | ⟨y, g⟩⟩
  · exact j.elim
  ·
    let row (y : (S.masks i).Y) : Rows S := .inr ⟨i, y⟩
    change l1 (normIntegral v) (radius ∘ rowBudget S h R)
      ((Signal.rename (Sum.inl : Empty → Rows S) (Signal.C (S.z i)) -
        ∑ y, Signal.var (L := L) (R := 𝓞 K) (row y)) l) < _
    rw [Signal.rename_C]
    rw [Fintype.sum_unique]
    exact head_budget v _ (row default) _ _ rfl _ (hz i l v)
  ·
    change l1 (normIntegral v) (radius ∘ rowBudget S h R) (X (Sum.inr ⟨i, y⟩)) <
      exp (h i + R i + δ i)
    rw [l1_X, map_one, one_mul]
    exact exp_lt_exp.mpr (lt_add_of_pos_right _ (hd i))
private theorem damp_bose (hb : ∀ i, 0 ≤ h i + R i) (hd : ∀ i, 0 < δ i)
    (u : ℝ) (hu : 0 ≤ u) :
    damp (S.bose V) (rowBudget S h R) (tapBudget S h R δ) u =
      (S.damp (fun i => u * (h i + R i)) (fun i => u * exp (-R i))
        (fun i => u * δ i)).bose V := by
  let U := (S.damp (fun i => u * (h i + R i)) (fun i => u * exp (-R i))
      (fun i => u * δ i)).bose V
  change _ = (S.bose V).place U.row U.loc
  unfold damp
  congr 1
  · funext x
    change Rows S at x
    rcases x with x | ⟨i, y⟩
    · exact x.elim
    refine Pair.ext rfl ?_
    change (S.tent i).row.b - u * (h i + R i) =
      (S.tent i).row.b - max (u * (h i + R i)) 0
    rw [max_eq_left (mul_nonneg hu (hb i))]
  · funext j
    change Taps S at j
    rcases j with j | ⟨i, f | ⟨y, g⟩⟩
    · exact j.elim
    · refine Pair.ext rfl ?_
      change ((S.tent i).head f).b - u * (h i + R i + exp (-R i)) =
        ((S.tent i).head f).b - (max (u * (h i + R i)) 0 + max (u * exp (-R i)) 0)
      rw [max_eq_left (mul_nonneg hu (hb i)), max_eq_left (mul_nonneg hu (exp_nonneg _)),
        ← mul_add]
    · refine Pair.ext rfl ?_
      change ((S.tent i).side g).b - u * (h i + R i + δ i) =
        ((S.tent i).side g).b - (max (u * (h i + R i)) 0 + max (u * δ i) 0)
      rw [max_eq_left (mul_nonneg hu (hb i)), max_eq_left (mul_nonneg hu (hd i).le),
        ← mul_add]
variable [NumberField K] [Finite L]
theorem pf_sensor (hb : ∀ i, 0 ≤ h i + R i) (hd : ∀ i, 0 < δ i)
    (hz : ∀ i l (v : InfinitePlace K), v (S.z i l) ≤ exp (h i))
    {H : ColdPrice A} {ι : K →+* A} (pf : H.ProductFormulaAt ι) :
    ∃ C : ℝ, ∀ (s : Finset (FinPlace K)) (M c t : ℝ)
      (_ : M = ∑ v : s, v.val.place.weight)
      (_ : 0 < M) (hc : 0 < c) (ht : 0 < t),
      let U := S.damp (fun i => c / M * (h i + R i)) (fun i => c / M * exp (-R i))
        (fun i => c / M * δ i)
      ∀ (r : ℝ) (q : ∀ v : s, H.Sample ι (c / t) v → ℝ),
        (U.bose V).press (H.global ι) t = r →
        (∀ (v : s) (P : H.Sample ι (c / t) v),
          (S.bose V).press (P.pricing (div_pos hc ht).le) t = q v P) →
        ∃ P : ∀ v : s, H.Sample ι (c / t) v,
          M * r ≤ (∑ v, v.val.place.weight * q v (P v)) + c / t * C := by
  obtain ⟨C, hC⟩ := pf_bose (S.bose V) (rowBudget S h R) (tapBudget S h R δ)
    (budget_ok S V h R δ hd hz) pf
  refine ⟨C, ?_⟩
  intro s M c t hm hM hc ht U r q hr hq
  refine hC s M (c / M) t (c / t) hm hM ?_ (div_pos hc ht) r q ?_ hq
  · rw [mul_div_cancel₀ _ hM.ne']
  · rw [damp_bose S V h R δ hb hd _ (div_pos hc hM).le]
    exact hr
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Change ===
section
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R S L L' X α : Type} [CommRing R] [CommRing S]
namespace Mask
variable (M : Mask) (j : M.Y → X) (z : Signal R L X)
lemma map_tapSig (φ : R →+* S) (i : M.Tap) :
    Signal.map φ (M.tapSig j z i) = M.tapSig j (Signal.map φ z) i := by
  cases i <;> simp [tapSig]
lemma comap_tapSig (f : L' → L) (i : M.Tap) :
    Signal.comap f (M.tapSig j z i) = M.tapSig j (Signal.comap f z) i := by
  cases i <;> simp [tapSig]
end Mask
variable [Finite α]
namespace Bose
variable (T : Bose R L X) (M : α → Mask) (z : α → Signal R L X)
lemma map_masks (φ : R →+* S) :
    (T.masks M z).map φ = (T.map φ).masks M (fun i => Signal.map φ (z i)) := by
  dsimp [map, masks, addTaps, addRows]
  congr 1
  funext i
  cases i <;> simp [Mask.map_tapSig, Signal.map_rename]
lemma comap_masks (f : L' → L) :
    (T.masks M z).comap f = (T.comap f).masks M (fun i => Signal.comap f (z i)) := by
  dsimp [comap, masks, addTaps, addRows]
  congr 1
  funext i
  cases i <;> simp [Mask.comap_tapSig, Signal.comap_rename]
end Bose
namespace View
variable (V : View Plane L) (M : α → Mask) (x : α → L → R)
lemma map_maskBose (φ : R →+* S) :
    (V.maskBose M x).map φ = V.maskBose M (fun i => φ ∘ x i) := by
  have : (Bose.empty R V).map φ = Bose.empty S V := by
    dsimp [Bose.empty, Bose.map]
    congr 1
    exact Subsingleton.elim _ _
  simp [maskBose, Bose.map_masks, this]
lemma comap_maskBose (f : L' → L) :
    (V.maskBose M x).comap f = (V.comap f).maskBose M (fun i => x i ∘ f) := by
  have : (Bose.empty R V).comap f = Bose.empty R (V.comap f) := by
    dsimp [Bose.empty, Bose.comap]
    congr 1
    exact Subsingleton.elim _ _
  simp [maskBose, Bose.comap_masks, this]
end View
namespace Pricing
variable {K : Type} [Field K] [Finite L]
lemma maskPrice_eq (P : Pricing R K) (t : ℝ)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) :
    P.maskPrice t V M x =
      ((V.maskBose M x).press P t - (∑ᶠ i, (M i).dummy t : ℝ)).toReal := by
  simp [maskPrice, Bose.normPress, View.maskBose]
lemma maskPrice_comap [Bose.Law] [Finite L']
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) (e : L' ≃ L) :
    P.maskPrice t (V.comap e) M (fun i => x i ∘ e) = P.maskPrice t V M x := by
  have h := (Bose.Law.at_scale P ht).press_comap (V.maskBose M x) e 1
  rw [map_one] at h
  rw [maskPrice_eq, maskPrice_eq, ← View.comap_maskBose, h]
lemma maskPrice_map (P : Pricing S K) (t : ℝ)
    (V : View Plane L) (M : α → Mask) (x : α → L → R) (φ : R →+* S) :
    P.maskPrice t V M (fun i => φ ∘ x i) = (P.comp φ).maskPrice t V M x := by
  rw [maskPrice_eq, maskPrice_eq, ← View.map_maskBose, Bose.press_map]
end Pricing
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Yoneda ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt
variable {R K L X Y : Type} [CommRing R] [Field K] [Finite L] [Finite X] [Finite Y]
  {P : Pricing R K} {t : ℝ} (law : LawAt P t)
  {T : Bose R L X} {U : Bose R L Y}
include law
lemma press_yoneda {w : BoseWeight K L X} {v : BoseWeight K L Y}
    (e : X ≃ Y) (hw : BoseWeight.rename e w = v)
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : Y → Z), Function.Injective f →
      (T.Embeds V (f ∘ e) ↔ U.Embeds V f)) :
    T.press P t w = U.press P t v := by
  subst v
  apply le_antisymm
  · exact law.press_mono ((h U id Function.injective_id).mpr (.refl _)) w
  · have ht : U.Embeds T e.symm := (h T e.symm e.symm.injective).mp (by
      simpa using Embeds.refl T)
    simpa [BoseWeight.rename_rename] using law.press_mono ht (BoseWeight.rename e w)
lemma press_yoneda_id {w : BoseWeight K L X} {T' : Bose R L X}
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : X → Z), Function.Injective f →
      (T.Embeds V f ↔ T'.Embeds V f)) :
    T.press P t w = T'.press P t w :=
  law.press_yoneda (.refl X) (BoseWeight.rename_id w) h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Reindex ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
private def sigmaOption {α : Type} (γ : Option α → Type) :
    (Σ i, γ i) ≃ γ none ⊕ (Σ i, γ (some i)) where
  toFun
    | ⟨none, x⟩ => Sum.inl x
    | ⟨some i, x⟩ => Sum.inr ⟨i, x⟩
  invFun := Sum.elim (Sigma.mk none) (fun p => ⟨some p.1, p.2⟩)
  left_inv := by rintro ⟨(_|_), _⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl
def swapRight (X Y Z : Type) : (X ⊕ Y) ⊕ Z ≃ (X ⊕ Z) ⊕ Y :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (.refl X) (.sumComm Y Z)).trans
    (.symm (.sumAssoc _ _ _)))
private lemma sub_sum (a : EReal) (b c : ℝ) : a - (↑(b + c) : EReal) = a - c - b := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, neg_add_rev, EReal.coe_add, ← add_assoc]
  rfl
section
variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
include ht
lemma press_masks_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  let e := Equiv.sumEmpty X (Σ i, (M i).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id w
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective)]
    exact ⟨And.left, fun h => ⟨h, isEmptyElim⟩⟩
lemma normPress_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    T.normPress P t M x w = T.press P t w := by
  rw [normPress, finsum_of_isEmpty, EReal.coe_zero, sub_zero, press_masks_empty _ _ ht]
lemma normPress_equiv (e : α ≃ β)
    {M : α → Mask} {x : α → Signal R L X} {N : β → Mask} {y : β → Signal R L X}
    (hM : ∀ i, M i = N (e i)) (hx : ∀ i, x i = y (e i)) :
    T.normPress P t M x w = T.normPress P t N y w := by
  obtain rfl : M = (fun i => N (e i)) := funext hM
  obtain rfl : x = y ∘ e := funext hx
  unfold normPress
  congr 1
  · let d := Equiv.sumCongr (.refl X) (Equiv.sigmaCongrLeft (β := fun i => (N i).Y) e)
    apply (Law.at_scale P ht).press_yoneda d
    · rw [BoseWeight.rename_rename]; rfl
    · intro Z _ V f hf
      rw [masks_embeds_iff (hf.comp d.injective), masks_embeds_iff hf]
      rw [e.surjective.forall]
      rfl
  · exact congrArg _ (finsum_comp_equiv e (f := fun i => (N i).dummy t))
lemma normPress_option (M : Option α → Mask) (x : Option α → Signal R L X) :
    T.normPress P t M x w =
      (T.mask (M none) (x none)).normPress P t
        (fun i => M (some i)) (fun i => Signal.rename Sum.inl (x (some i)))
        (BoseWeight.rename Sum.inl w) -
      (↑((M none).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  rw [normPress_eq, Fintype.sum_option, sub_sum, normPress_eq]
  congr 2
  let e := (Equiv.sumCongr (.refl X) (sigmaOption (fun i => (M i).Y))).trans
    (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Option.forall, Signal.rename_rename, and_assoc]
    rfl
lemma normPress_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    T.normPress P t M x w =
      (T.mask (M i) (x i)).normPress P t
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (BoseWeight.rename Sum.inl w) -
      (↑((M i).dummy t) : EReal) := by
  classical
  let e := Equiv.optionSubtypeNe i
  rw [← T.normPress_equiv P ht w e (M := M ∘ e) (x := x ∘ e) (fun _ => rfl) (fun _ => rfl)]
  exact T.normPress_option P ht w (M ∘ e) (x ∘ e)
lemma press_masks_masks_comm
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    ((T.masks M x).masks N (fun j => Signal.rename Sum.inl (y j))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.masks N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) (Σ j, (N j).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [masks_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm
lemma press_masks_mask_comm
    (M : α → Mask) (x : α → Signal R L X) (N : Mask) (y : Signal R L X) :
    ((T.masks M x).mask N (Signal.rename Sum.inl y)).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.mask N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) N.Y
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [mask_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm
lemma press_masks_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) =
      ((T.masks (fun j : {j // j ≠ i} => M j) (fun j => x j)).mask (M i)
        (Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  classical
  let := Fintype.ofFinite α
  rw [press_masks_mask_comm _ _ ht]
  have h := T.normPress_split P ht w M x i
  rw [normPress_eq, normPress_eq, ← sub_sum,
    ← Fintype.sum_eq_add_sum_subtype_ne (fun j => (M j).dummy t) i] at h
  simpa only [EReal.sub_add_cancel] using
    congrArg (· + (↑(∑ j, (M j).dummy t) : EReal)) h
lemma normPress_sum
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    T.normPress P t (Sum.elim M N) (Sum.elim x y) w =
      (T.masks M x).normPress P t N (fun j => Signal.rename Sum.inl (y j))
        (BoseWeight.rename Sum.inl w) -
      (↑(∑ᶠ i, (M i).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [normPress_eq, Fintype.sum_sum_type, sub_sum, normPress_eq, finsum_eq_sum_of_fintype]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 2
  let e : X ⊕ (Σ k, (Sum.elim M N k).Y) ≃ (X ⊕ (Σ i, (M i).Y)) ⊕ (Σ j, (N j).Y) :=
    (Equiv.sumCongr (.refl X) (Equiv.sumSigmaDistrib (fun k => (Sum.elim M N k).Y))).trans
      (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Sum.forall, Signal.rename_rename, and_assoc]
    rfl
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.PathPressure ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path
private def Gap (d ε : ℝ) (a b : EReal) : Prop :=
  a + ↑d ≤ b ∧ b ≤ a + ↑d + ↑ε
private lemma Gap.refl {ε : ℝ} (h : 0 ≤ ε) (a : EReal) : Gap 0 ε a a := by
  rw [Gap, EReal.coe_zero, add_zero]
  exact ⟨le_rfl, le_add_of_nonneg_right (by exact_mod_cast h)⟩
private lemma Gap.trans {d ε d' ε' : ℝ} {a b c : EReal}
    (h : Gap d ε a b) (h' : Gap d' ε' b c) :
    Gap (d + d') (ε + ε') a c := by
  rw [Gap, EReal.coe_add, EReal.coe_add, ← add_assoc]
  refine ⟨(add_le_add_left h.1 _).trans h'.1, h'.2.trans ?_⟩
  exact (add_le_add_left (add_le_add_left h.2 _) _).trans_eq (by ac_rfl)
private lemma Gap.sub {d ε : ℝ} {a b : EReal}
    (h : Gap d ε a b) (c : EReal) :
    Gap d ε (a - c) (b - c) := by
  rw [Gap, sub_eq_add_neg, sub_eq_add_neg, add_right_comm a, add_right_comm (a + _)]
  exact ⟨add_le_add_left h.1 _, add_le_add_left h.2 _⟩
private lemma Gap.compare {d ε : ℝ} {a b a' b' C : EReal}
    (h : Gap d ε a b) (h' : Gap d ε a' b') (hb : b ≤ b' + C) :
    a ≤ a' + (↑ε + C) := by
  have : a + (d : EReal) ≤ a' + (↑ε + C) + (d : EReal) :=
    h.1.trans (hb.trans ((add_le_add_left h'.2 _).trans_eq (by ac_rfl)))
  simpa only [EReal.add_sub_cancel_right] using EReal.sub_le_of_le_add this
variable {R L X Y : Type} [CommRing R] [Finite L]
variable {K : Type} [Field K]
private lemma mask_bound [Mask.Law] [Finite X] (T : Bose R L X) (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) (M : Mask) {z : Signal R L X} {g : PL} {ε : ℝ}
    (hr : T.Read z g) (h : M.profile 0 < g 0)
    (bound : ∫ x, (M.profile x - g x)⁺ ∂bose t ≤ ε) :
    Gap (M.dummy t) ε (T.press P t) ((T.mask M z).press P t) := by
  have lo := Mask.Law.lower T P ht 1 M z
  have hi := Mask.Law.upper T P ht 1 M hr h
  rw [map_one] at lo hi
  exact ⟨lo, hi.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr bound) _)⟩
private lemma uniform [Mask.Law] [hx : Finite X] [hy : Finite Y]
    {t : ℝ} (ht : 0 < t) {T : Bose R L X} {U : Bose R L Y}
    {e : X → Y} {ε : ℝ} (path : T.Path U e ε) :
    ∃ d, ∀ {K : Type} [Field K] (P : Pricing R K),
      Gap d ε (T.press P t) (U.press P t) ∧
      ∀ {α : Type} [Finite α] (M : α → Mask) (x : α → Signal R L X),
        Gap d ε (T.normPress P t M x)
          (U.normPress P t M (fun i => Signal.rename e (x i))) := by
  revert hx hy
  induction path with
  | refl _ h =>
    intro _ _
    refine ⟨0, fun P => ⟨.refl h _, fun M x => ?_⟩⟩
    simp only [Signal.rename_id]
    exact .refl h _
  | @mask X T M z g ε hr h hb =>
    intro _ _
    refine ⟨M.dummy t, fun P => ⟨mask_bound T P ht M hr h (hb t ht), fun N x => ?_⟩⟩
    have hc := T.press_masks_mask_comm P ht 1 N x M z
    simp only [map_one] at hc
    simp only [normPress, map_one, ← hc]
    exact (mask_bound _ P ht M ((T.embeds_masks N x).read hr) h (hb t ht)).sub _
  | trans path _ ih ih' =>
    intro _ _
    have := path.finite
    obtain ⟨d, hd⟩ := ih
    obtain ⟨d', hd'⟩ := ih'
    refine ⟨d + d', fun P => ⟨(hd P).1.trans (hd' P).1, fun M x => ?_⟩⟩
    simp_rw [← Signal.rename_rename]
    exact ((hd P).2 M x).trans ((hd' P).2 M _)
variable [Mask.Law] [Finite X] [Finite Y] {α : Type} [Finite α]
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y} {ε t : ℝ}
lemma normPress_le (path : T.Path U e ε) (ht : 0 < t)
    {P : Pricing R K} {M : α → Mask} {x : α → Signal R L X} {C : EReal}
    (h : U.normPress P t M (fun i => Signal.rename e (x i)) ≤ U.press P t + C) :
    T.normPress P t M x ≤ T.press P t + (↑ε + C) := by
  obtain ⟨d, hd⟩ := uniform ht path
  exact ((hd P).2 M x).compare (hd P).1 h
lemma compare (path : T.Path U e ε) (ht : 0 < t)
    {P Q : Pricing R K} {M N : α → Mask} {x : α → Signal R L X} {C : EReal}
    (h : U.normPress P t M (fun i => Signal.rename e (x i)) ≤
      U.normPress Q t N (fun i => Signal.rename e (x i)) + C) :
    T.normPress P t M x ≤ T.normPress Q t N x + (↑ε + C) := by
  obtain ⟨d, hd⟩ := uniform ht path
  exact ((hd P).2 M x).compare ((hd Q).2 N x) h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Path
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Compare ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Mask.Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)
include ht
lemma press_le_normPress : T.press P t w ≤ T.normPress P t M x w := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ => exact le_of_eq (T.normPress_empty P ht w M x).symm
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [T.normPress_split P ht w M x i, EReal.le_sub_iff_add_le (by simp) (by simp)]
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact (Mask.Law.lower T P ht w _ _).trans (ih _ hlt _ _ _ _ rfl)
lemma normPress_add_le :
    T.normPress P t M x w + (↑(∑ᶠ j, (N j).dummy t) : EReal) ≤
      (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) := by
  rw [normPress, normPress, ← press_masks_masks_comm _ _ ht,
    sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
  refine EReal.sub_le_sub ?_ le_rfl
  exact EReal.add_le_of_le_sub ((T.masks M x).press_le_normPress P ht _ N _)
lemma normPress_compare {C : EReal}
    (h : (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) ≤
      (T.masks N y).press P t (BoseWeight.rename Sum.inl w) + C) :
    T.normPress P t M x w ≤ T.normPress P t N y w + C := by
  conv_rhs => lhs; rw [normPress]
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
    EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact (T.normPress_add_le P ht w M x N y).trans h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Basic ===
section
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
variable {R K L α : Type} [CommRing R] [Field K] [Finite L] [Nonempty L]
lemma maskPrice_empty [Bose.Law] [Finite α] [IsEmpty α]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) :
    P.maskPrice t V M x = P.price.center V := by
  rw [maskPrice, Bose.normPress_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty,
    EReal.toReal_coe]
variable [Mask.Law] (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
include ht
private lemma lower [Finite α] (M : α → Mask) (x : α → L → R) :
    ↑(P.price.center V) ≤ (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  rw [← (Bose.Law.at_scale P ht).press_empty]
  exact Bose.press_le_normPress _ _ ht _ _ _
include hM
private lemma finite_aux [Finite α] :
    ((Bose.empty R V).masks M (fun i => Signal.C (x i))).press P t
      (BoseWeight.rename Sum.inl 1) ≠ ⊤ := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [Bose.press_masks_empty _ _ ht, (Bose.Law.at_scale P ht).press_empty]
      simp
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [Bose.press_masks_split _ _ ht _ _ _ i, Signal.rename_C]
      apply ne_top_of_le_ne_top _ (Mask.Law.upper _ P ht _ _ (.tap (Bose.Taps.center _))
        (by simpa using hM i))
      refine EReal.add_ne_top (EReal.add_ne_top ?_ (by simp)) (by simp)
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact ih _ hlt (M := fun j : {j // j ≠ i} => M j) (fun j => hM j) (fun j => x j) rfl
lemma coe_maskPrice [Finite α] :
    (↑(P.maskPrice t V M x) : EReal) =
      (Bose.empty R V).normPress P t M (fun i => Signal.C (x i)) := by
  refine EReal.coe_toReal ?_ ((EReal.bot_lt_coe _).trans_le (lower P ht V M x)).ne'
  rw [Bose.normPress, sub_eq_add_neg]
  exact EReal.add_ne_top (finite_aux P ht V hM x) (by simp)
lemma center_le_maskPrice [Finite α] :
    P.price.center V ≤ P.maskPrice t V M x := by
  rw [← EReal.coe_le_coe_iff, coe_maskPrice P ht V hM]
  exact lower P ht V M x
lemma press_maskBose [Fintype α] :
    (V.maskBose M x).press P t = (↑(P.maskPrice t V M x + ∑ i, (M i).dummy t) : EReal) := by
  rw [EReal.coe_add, coe_maskPrice P ht V hM, Bose.normPress_eq, EReal.sub_add_cancel, map_one]
variable {V}
lemma maskPrice_mono [Finite α] {W : View Plane L} (h : V.center ≤ W.center) :
    P.maskPrice t V M x ≤ P.maskPrice t W M x := by
  let := Fintype.ofFinite α
  have he : (V.maskBose M x).Embeds (W.maskBose M x) id :=
    Bose.embeds_setLabel (T := V.maskBose M x) (V := W) h
  have hh := (Bose.Law.at_scale P ht).press_mono he 1
  rwa [map_one, press_maskBose P ht V hM, press_maskBose P ht W hM,
    EReal.coe_le_coe_iff, add_le_add_iff_right] at hh
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Convex ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R K L α : Type} [CommRing R] [Field K] [Finite L]
variable [Mask.Law]
private theorem place_le [Fintype α] {X : Type} [Finite X]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (W : Bose R L X)
    (r₁ r₂ : X → Pair) (a₁ a₂ : W.I → Pair)
    {p p₁ p₂ : ℝ} {d d₁ d₂ : α → ℝ}
    (h : W.press P t = ↑(p + ∑ i, d i))
    (h₁ : (W.place r₁ a₁).press P t = ↑(p₁ + ∑ i, d₁ i))
    (h₂ : (W.place r₂ a₂).press P t = ↑(p₂ + ∑ i, d₂ i))
    (hr : ∀ i, u • r₁ i + v • r₂ i = W.row i)
    (ha : ∀ i, u • a₁ i + v • a₂ i = W.loc i)
    (hd : ∀ i, d i = u * d₁ i + v * d₂ i) :
    p ≤ u * p₁ + v * p₂ := by
  have b := (Bose.Law.at_scale P ht).press_convex W r₁ r₂ a₁ a₂ hu hv hs 1
  rw [show u • r₁ + v • r₂ = W.row from funext hr,
      show u • a₁ + v • a₂ = W.loc from funext ha,
      show W.place W.row W.loc = W from rfl, h, h₁, h₂,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at b
  simp_rw [hd] at b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at b
  linarith
variable [Nonempty L] [Finite α]
theorem Pricing.maskPrice_le_scale
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) {m : α → Mask} (hm : ∀ i, (m i).profile 0 < 0)
    (x : α → L → R)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    {b c : α → ℝ} (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (h : ∀ i, u * b i + v * c i = 1) :
    P.maskPrice t V m x ≤
      u * P.maskPrice t V (fun i ↦ (m i).scale (b i) (hb i)) x +
      v * P.maskPrice t V (fun i ↦ (m i).scale (c i) (hc i)) x := by
  cases nonempty_fintype α
  let m₁ i := (m i).scale (b i) (hb i)
  let m₂ i := (m i).scale (c i) (hc i)
  have h₁ (i) : (m₁ i).profile 0 < 0 := by
    rw [Mask.scale_profile_apply]; exact mul_neg_of_pos_of_neg (hb i) (hm i)
  have h₂ (i) : (m₂ i).profile 0 < 0 := by
    rw [Mask.scale_profile_apply]; exact mul_neg_of_pos_of_neg (hc i) (hm i)
  let W₁ := V.maskBose m₁ x
  let W₂ := V.maskBose m₂ x
  refine place_le P ht hu hv hs (V.maskBose m x) W₁.row W₂.row W₁.loc W₂.loc
    (P.press_maskBose ht V hm x)
    (P.press_maskBose ht V h₁ x)
    (P.press_maskBose ht V h₂ x) ?_ ?_ ?_
  · rintro (_ | ⟨i, y⟩)
    · contradiction
    change u • (m₁ i).row y + v • (m₂ i).row y = (m i).row y
    rw [Mask.scale_row, Mask.scale_row, smul_smul, smul_smul, ← add_smul, h, one_smul]
  · rintro (_ | ⟨i, a⟩)
    · contradiction
    change u • (m₁ i).tapLoc a + v • (m₂ i).tapLoc a = (m i).tapLoc a
    rw [Mask.scale_tapLoc, Mask.scale_tapLoc, smul_smul, smul_smul, ← add_smul, h, one_smul]
  · intro i
    simp only [m₁, m₂, Mask.dummy, Mask.scale_dummyProfile, PL.smul_apply,
      MeasureTheory.integral_const_mul]
    rw [← mul_assoc, ← mul_assoc v, ← add_mul, h, one_mul]
theorem Pricing.maskPrice_shift
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (V : View Plane L) (m : α → Mask) (x : α → L → R) :
    ConvexOn ℝ {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
      (fun c ↦ P.maskPrice t V (fun i ↦ (m i).shift (c i)) x) := by
  cases nonempty_fintype α
  let ms (c : α → ℝ) i := (m i).shift (c i)
  let S := {c : α → ℝ | ∀ i, (m i).profile 0 + c i < 0}
  have hneg {c} (hc : c ∈ S) (i) : (ms c i).profile 0 < 0 := by
    rw [Mask.shift_profile_apply]
    exact hc i
  have hS : Convex ℝ S := by
    intro b hb c hc u v hu hv hs i
    exact lt_sub_iff_add_lt'.mp <| (convex_Iio _)
      (lt_sub_iff_add_lt'.mpr (hb i)) (lt_sub_iff_add_lt'.mpr (hc i)) hu hv hs
  refine ⟨hS, ?_⟩
  intro b hb c hc u v hu hv hs
  let d := u • b + v • c
  let W₁ := V.maskBose (ms b) x
  let W₂ := V.maskBose (ms c) x
  have eqn (i : α) (a : Pair) :
      u • (a + ⟨0, b i⟩) + v • (a + ⟨0, c i⟩) = a + ⟨0, d i⟩ := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hs, one_smul]
    refine congrArg (a + ·) ?_
    apply Pair.ext <;> simp [d]
  refine place_le P ht hu hv hs (V.maskBose (ms d) x) W₁.row W₂.row W₁.loc W₂.loc
    (P.press_maskBose ht V (hneg (hS hb hc hu hv hs)) x)
    (P.press_maskBose ht V (hneg hb) x)
    (P.press_maskBose ht V (hneg hc) x) ?_ ?_ ?_
  · rintro (_ | ⟨i, y⟩)
    · contradiction
    exact eqn i ((m i).row y)
  · rintro (_ | ⟨i, a⟩)
    · contradiction
    change u • (ms b i).tapLoc a + v • (ms c i).tapLoc a = (ms d i).tapLoc a
    rw [Mask.shift_tapLoc, Mask.shift_tapLoc, Mask.shift_tapLoc]
    exact eqn ..
  · intro i
    simp only [ms, Mask.dummy, Mask.shift_dummyProfile]
    rw [← add_mul, hs, one_mul]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Envelope ===
section
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L X α β γ : Type} [CommRing R] [Field K] [Fintype γ]
private lemma charge {μ : Measure Plane} {b : γ → Plane → ℝ} {d : Plane → ℝ}
    (can : γ → Prop) (hb : ∀ j, Integrable (b j) μ) (hpos : ∀ j p, 0 ≤ b j p)
    (hd : Integrable d μ) (h : d = 0 ∨ ∃ j, can j ∧ d ≤ b j) :
    ∃ b' : γ → Plane → ℝ, (∀ j, Integrable (b' j) μ) ∧ (∀ j p, 0 ≤ b' j p) ∧
      (∀ j, b' j = b j ∨ can j ∧ b' j = b j - d) ∧
      (∫ p, d p ∂μ) + ∑ j, ∫ p, b' j p ∂μ = ∑ j, ∫ p, b j p ∂μ := by
  classical
  rcases h with rfl | ⟨j, hj, hj'⟩
  · exact ⟨b, hb, hpos, fun _ => .inl rfl, by simp⟩
  refine ⟨fun k => if k = j then b k - d else b k, ?_, ?_, ?_, ?_⟩ <;> beta_reduce
  · intro k
    split
    · exact (hb k).sub hd
    · exact hb k
  · intro k
    split
    · subst k
      exact fun p => sub_nonneg.mpr (hj' p)
    · exact hpos k
  · intro k
    split
    · subst k
      exact .inr ⟨hj, rfl⟩
    · exact .inl rfl
  · conv_lhs => rhs; rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    rw [if_pos rfl, integral_sub' (hb j) hd, ← add_assoc, add_sub_cancel]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [if_neg k.prop])
private def Covered (T : Bose R L X) (M : Mask) (x : Signal R L X)
    (b : γ → Plane → ℝ) (z : γ → Signal R L X) : Prop :=
  ∃ g, T.Read x g ∧ M.profile 0 < g 0 ∧
    (M.profile ≤ g ∨ ∃ j, x = z j ∧ ∀ p, M.profile p ≤ g p + b j p)
private lemma peel [Finite α] {t : ℝ} {b : γ → Plane → ℝ} {z : γ → Signal R L X}
    {T : Bose R L X} {M : α → Mask} {x : α → Signal R L X}
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ k, T.Covered (M k) (x k) b z) (i : α) :
    ∃ (G : PL) (b' : γ → Plane → ℝ), T.Read (x i) G ∧ (M i).profile 0 < G 0 ∧
      ((∫ p, ((M i).profile p - G p)⁺ ∂bose t) + ∑ j, ∫ p, b' j p ∂bose t =
        ∑ j, ∫ p, b j p ∂bose t) ∧
      (∀ j, Integrable (b' j) (bose t)) ∧ (∀ j p, 0 ≤ b' j p) ∧
      ∀ k, (T.mask (M i) (x i)).Covered (M k) (Signal.rename Sum.inl (x k)) b'
        (fun j => Signal.rename Sum.inl (z j)) := by
  unfold Covered at *
  choose g hg hlt hcover using hr
  have : Nonempty {k // x k = x i} := ⟨⟨i, rfl⟩⟩
  let G := finSup (fun k : {k // x k = x i} => g k)
  have hG : T.Read (x i) G := .finSup fun k => by
    have hh := hg k
    rw [k.prop] at hh
    exact hh
  have hle (k) (hk : x k = x i) : g k ≤ G :=
    le_finSup (fun k : {k // x k = x i} => g k) ⟨k, hk⟩
  have hzero := (hlt i).trans_le (hle i rfl 0)
  let d := fun p => ((M i).profile p - G p)⁺
  have hc : d = 0 ∨ ∃ j, x i = z j ∧ d ≤ b j := by
    rcases hcover i with h | ⟨j, hx, h⟩
    · left
      exact funext fun p => posPart_eq_zero.mpr (sub_nonpos.mpr ((h p).trans (hle i rfl p)))
    · right
      refine ⟨j, hx, fun p => max_le (sub_le_iff_le_add'.mpr ?_) (hpos j p)⟩
      exact (h p).trans (add_le_add_left (hle i rfl p) _)
  obtain ⟨b', hb', hpos', hupd, hsum⟩ := charge (fun j => x i = z j) hb hpos
    (PL.integrable_excess hzero t) hc
  refine ⟨G, b', hG, hzero, hsum, hb', hpos', fun k => ?_⟩
  have e := T.embeds_mask (M i) (x i)
  rcases hcover k with h | ⟨j, hx, h⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inl h⟩
  rcases hupd j with hb | ⟨hj, hb⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inr ⟨j, congrArg _ hx, hb.symm ▸ h⟩⟩
  have hk : x k = x i := hx.trans hj.symm
  refine ⟨G ⊔ (M i).profile, ?_, ?_, .inr ⟨j, congrArg _ hx, ?_⟩⟩
  · rw [hk]
    exact .sup (e.read hG) (T.read_mask _ _)
  · exact (hlt k).trans_le ((hle k hk 0).trans (le_max_left _ _))
  · intro p
    have hd : G p + d p = max (G p) ((M i).profile p) := by
      change _ + max _ 0 = _
      rw [add_max, add_zero, add_sub_cancel, max_comm]
    rw [PL.sup_apply, hb, Pi.sub_apply, ← hd, add_assoc, add_sub_cancel]
    exact (h p).trans (add_le_add_left (hle k hk p) _)
section
variable [Finite L] [Finite X] [Finite β] [Mask.Law]
  (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)
include ht
lemma normPress_le_base_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤ T.press P t w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α b with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [normPress_empty _ _ ht]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (Finset.sum_nonneg
        fun j _ => integral_nonneg (hpos j)))
    | inr hα =>
      obtain ⟨i⟩ := hα
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      obtain ⟨G, b', hG, hzero, hsum, hb', hpos', hcov⟩ :=
        peel (T := T) (M := M) (x := x) (z := z) hb hpos hr i
      rw [T.normPress_split P ht w M x i]
      apply EReal.sub_le_of_le_add
      refine (ih _ hlt (T.mask (M i) (x i)) (BoseWeight.rename Sum.inl w)
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (fun j => Signal.rename Sum.inl (z j)) hb' hpos' (fun j => hcov j) rfl).trans ?_
      rw [← hsum, EReal.coe_add, add_right_comm _ (_ + _), ← add_assoc]
      exact add_le_add_left (Mask.Law.upper T P ht w _ hG hzero) _
lemma normPress_le_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤
      T.normPress P t N y w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  apply T.normPress_compare P ht
  apply normPress_le_base_budget _ _ ht _ _ _ (fun j => Signal.rename Sum.inl (z j)) hb hpos
  intro i
  obtain ⟨g, hg, h0, h⟩ := hr i
  refine ⟨g, hg, h0, h.imp_right ?_⟩
  rintro ⟨j, hj, hj'⟩
  exact ⟨j, congrArg _ hj, hj'⟩
lemma normPress_le_base_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, T.Read (x i) (g i)) (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.press P t w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) := by
  refine T.normPress_le_base_budget P ht w M x x (fun i => PL.integrable_excess (hg i) t)
    (fun _ _ => posPart_nonneg _) ?_
  exact fun i => ⟨g i, hr i, hg i, .inr ⟨i, rfl, fun _ => sub_le_iff_le_add'.mp (le_max_left ..)⟩⟩
lemma normPress_le_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, (T.masks N y).Read (Signal.rename Sum.inl (x i)) (g i))
    (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.normPress P t N y w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) :=
  T.normPress_compare P ht w M x N y (normPress_le_base_sum _ _ ht _ _ _ hr hg)
lemma normPress_le_base_of_read [Finite α]
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    T.normPress P t M x w ≤ T.press P t w := by
  have h := T.normPress_le_base_budget P ht w M x (b := Empty.elim)
    Empty.elim isEmptyElim isEmptyElim
  rw [Fintype.sum_empty, EReal.coe_zero, add_zero] at h
  apply h
  intro i
  obtain ⟨g, hg, h0, hi⟩ := hr i
  exact ⟨g, hg, h0, .inl hi⟩
lemma normPress_le_of_read [Finite α]
    (hr : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    T.normPress P t M x w ≤ T.normPress P t N y w := by
  rw [← add_zero (T.normPress P t N y w)]
  apply T.normPress_compare P ht
  rw [add_zero]
  exact normPress_le_base_of_read _ _ ht _ _ _ hr
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.API ===
section
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
variable [Mask.Law] {R K L α β : Type} [CommRing R] [Field K]
  [Finite L] [Nonempty L] [Finite β]
  (P : Pricing R K) {t : ℝ} (ht : 0 < t)
  (V : View Plane L) {M : α → Mask} (hM : ∀ i, (M i).profile 0 < 0) (x : α → L → R)
  {N : β → Mask} (hN : ∀ i, (N i).profile 0 < 0) (y : β → L → R)
include ht hM
lemma maskPrice_le_center_add [Fintype α] :
    P.maskPrice t V M x ≤
      P.price.center V + ∑ i, ∫ p, ((M i).profile p)⁺ ∂bose t := by
  rw [← EReal.coe_le_coe_iff, P.coe_maskPrice ht V hM, EReal.coe_add,
    ← (Bose.Law.at_scale P ht).press_empty]
  simpa using (Bose.empty R V).normPress_le_base_sum P ht 1 M (fun i => Signal.C (x i))
    (fun _ => Bose.Read.tap (Bose.Taps.center _)) (by simpa using hM)
include hN
lemma maskPrice_le_of_read [Finite α]
    (hr : ∀ i, (V.maskBose N y).Read (Signal.C (x i)) (M i).profile) :
    P.maskPrice t V M x ≤ P.maskPrice t V N y := by
  rw [← EReal.coe_le_coe_iff, P.coe_maskPrice ht V hM, P.coe_maskPrice ht V hN]
  apply Bose.normPress_le_of_read _ _ ht
  intro i
  rw [Signal.rename_C]
  refine ⟨_, (hr i).sup (Bose.Read.tap (Bose.Taps.center _)), ?_, le_sup_left⟩
  simpa using hM i
lemma maskPrice_le_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, (V.maskBose N y).Read (Signal.C (x i)) (g i))
    (hg : ∀ i, (M i).profile 0 < g i 0) :
    P.maskPrice t V M x ≤ P.maskPrice t V N y +
      ∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, P.coe_maskPrice ht V hM,
    P.coe_maskPrice ht V hN]
  exact Bose.normPress_le_sum _ _ ht _ _ _ _ _
    (fun i => by rw [Signal.rename_C]; exact hr i) hg
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pricing
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.ProductFormula ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Tent
def fee (p d x : ℝ) : ℝ := if d < x then p else 0
lemma fee_nonneg {p : ℝ} (hp : 0 ≤ p) (d x : ℝ) : 0 ≤ fee p d x :=
  ite_nonneg hp le_rfl
@[simp] lemma fee_zero (d x : ℝ) : fee 0 d x = 0 := by simp [fee]
variable {p q d t : ℝ}
private lemma budget_aux {u : Plane} (ht : 0 < t) (hu : ‖u‖ = 1) (hp : 0 ≤ p) (hd : 0 < d) :
    Integrable (fun P => fee p d ⟪u, P⟫) (bose t) ∧
    (∫ P, fee p d ⟪u, P⟫ ∂(bose t)) ≤ p / d := by
  let s := {P | d < ⟪u, P⟫}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  have h : bose t s = _ := BoseMeasure.mass ht hu hd
  have he : (fun P => fee p d ⟪u, P⟫) = s.indicator (fun _ => p) := by
    ext P; simp [fee, s, Set.indicator]
  rw [he]
  refine ⟨(integrable_indicator_iff hs).mpr
    (integrableOn_const (by rw [h]; exact ENNReal.ofReal_lt_top.ne)), ?_⟩
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, measureReal_def,
    h, ENNReal.toReal_ofReal (BoseMeasure.tail_nonneg ht hd), mul_comm _ p, div_eq_mul_inv p]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [BoseMeasure.tail, div_div, ← one_div]
  apply one_div_le_one_div_of_le hd
  exact (div_le_iff₀ ht).mp (by linarith only [Real.add_one_le_exp (d / t)])
lemma budget (ht : 0 < t) (hp : 0 ≤ p) (hd : 0 < d) :
    Integrable (fun P : Plane => fee p d (P 0)) (bose t) ∧
    (∫ P, fee p d (P 0) ∂(bose t)) ≤ p / d := by
  simpa using budget_aux ht norm_axis hp hd
variable {s : Tent} (r : ℝ) {x : ℝ}
private lemma row_damp : (s.damp r p q).row x = s.row x - max r 0 :=
  Line.lower_apply ..
private lemma f_damp (hp : 0 ≤ p) :
    (s.damp r p q).f x = s.f x - (max r 0 + p) := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, damp, Line.lower_apply, max_eq_left hp]
private lemma g_damp (hq : 0 ≤ q) :
    s.g x ≤ (s.damp r p q).g x + (max r 0 + q) := by
  rw [g_le]
  constructor
  · have h := (s.damp r p q).row_le x
    rw [row_damp] at h
    linarith only [h, hq]
  · intro j
    rw [← sub_le_iff_le_add, ← Line.lower_apply]
    nth_rw 1 [← max_eq_left hq]
    exact (s.damp r p q).side_le x j
lemma lower_le_damp (hd : s.ValidCut d) (hq : 0 ≤ q) (hqp : q ≤ p) (x : ℝ) :
    (s.lower r).W x ≤ max ((s.damp r p q).W x) 0 + fee p d x := by
  rw [W_lower, fee]
  split_ifs with hx
  · refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    unfold W
    rw [← min_add_add_right, sub_eq_add_neg, ← min_add_add_right]
    apply min_le_min
    · rw [f_damp _ (hq.trans hqp)]
      exact le_of_eq (by ring)
    · linarith only [g_damp (p := p) (s := s) (x := x) r hq, hqp]
  · rw [add_zero]
    exact le_max_of_le_right (sub_nonpos.mpr
      ((hd.nonpos (le_of_not_gt hx)).trans (le_max_right _ _)))
private lemma dummy_formula (s : Tent) (P : Plane) :
    s.mask.dummyProfile P = max (s.f (P 0)) (s.g (P 0)) - s.row (P 0) := by
  have hr : s.mask.row () P = s.row (P 0) := Line.pair_apply ..
  rw [Mask.dummyProfile_apply, Fintype.sum_unique, mask_headProfile, mask_sideProfile,
    mask_profile, hr, W]
  linarith only [min_add_max (s.f (P 0)) (s.g (P 0))]
private lemma row_near (hd : 0 < d) (s : Tent) :
    ∃ η, 0 < η ∧ η ≤ d ∧ ∀ x : ℝ, |x| ≤ η → s.g x ≤ s.row x := by
  have h : ∀ᶠ x in 𝓝 (0 : ℝ), s.g x ≤ s.row x := by
    simp only [g_le, le_refl, true_and, eventually_all]
    intro j
    exact ((s.side j).continuous.continuousAt.eventually_lt
      s.row.continuous.continuousAt (by simpa using s.side_lt j)).mono
        fun _ h => h.le
  obtain ⟨η, hη, hn⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨min η d, lt_min hη hd, min_le_right .., fun x h =>
    hn (by simpa [Metric.mem_closedBall] using (le_min_iff.mp h).1)⟩
private lemma dummy_loss (hd : s.ValidCut d) (hq : 0 ≤ q) (hqp : q ≤ p)
    {η : ℝ} (hn : ∀ x : ℝ, |x| ≤ η → s.g x ≤ s.row x) (P : Plane) :
    s.mask.dummyProfile P - (s.damp r p q).mask.dummyProfile P ≤
      fee p d (P 0) + (fee q η (P 0) + fee q η (-(P 0))) := by
  rw [dummy_formula, dummy_formula, row_damp]
  generalize P 0 = x
  have hp := hq.trans hqp
  have hf := le_max_left ((s.damp r p q).f x) ((s.damp r p q).g x)
  have hg := le_max_right ((s.damp r p q).f x) ((s.damp r p q).g x)
  have hf' := f_damp (s := s) (q := q) (x := x) r hp
  have hg' := g_damp (s := s) (p := p) (x := x) r hq
  have hnn := add_nonneg (fee_nonneg hq η x) (fee_nonneg hq η (-x))
  rcases lt_or_ge d x with hx | hx
  · rw [fee, if_pos hx]
    rcases max_choice (s.f x) (s.g x) with e | e
    · linarith only [e, hf, hf', hnn]
    · linarith only [e, hg, hg', hnn, hqp]
  · rw [fee, if_neg hx.not_gt, zero_add,
      max_eq_right ((s.f_mono hx).trans (hd.2.2.trans (s.g_anti hx)))]
    rcases le_or_gt |x| η with h | h
    · have hr := (s.damp r p q).row_le x
      rw [row_damp] at hr
      linarith only [hn x h, hg, hr, hnn]
    · have hz : q ≤ fee q η x + fee q η (-x) := by
        rcases lt_max_iff.mp h with h | h
        · rw [fee, if_pos h]
          exact le_add_of_nonneg_right (fee_nonneg hq ..)
        · rw [add_comm, fee, if_pos h]
          exact le_add_of_nonneg_right (fee_nonneg hq ..)
      linarith only [hg, hg', hz]
lemma exists_damp
    (hd : s.ValidCut d) (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ a * δ ≤ p ∧ ∀ t : ℝ, 0 < t →
      s.mask.dummy t ≤ (s.damp r p (a * δ)).mask.dummy t + 3 * (p / d) := by
  obtain ⟨η, hη, hηd, hn⟩ := row_near hd.1 s
  let q := η * (p / d)
  have hq : 0 < q := mul_pos hη (div_pos hp hd.1)
  have hqp : q ≤ p := by
    unfold q
    calc
      _ ≤ d * (p / d) := mul_le_mul_of_nonneg_right hηd (div_pos hp hd.1).le
      _ = p := mul_div_cancel₀ p hd.1.ne'
  refine ⟨q / a, div_pos hq ha, ?_⟩
  rw [mul_div_cancel₀ q ha.ne']
  refine ⟨hqp, fun t ht => ?_⟩
  obtain ⟨if₁, hf₁⟩ := budget ht hp.le hd.1
  obtain ⟨if₂, hf₂⟩ := budget ht hq.le hη
  have hf₃ := budget_aux ht (u := -axis) (by simp) hq.le hη
  simp only [inner_neg_left, axis_inner] at hf₃
  obtain ⟨if₃, hf₃⟩ := hf₃
  have hi := s.mask.integrable_dummyProfile t
  have hi' := (s.damp r p q).mask.integrable_dummyProfile t
  rw [add_comm, ← sub_le_iff_le_add, Mask.dummy, Mask.dummy,
    ← integral_sub hi hi']
  have h := integral_mono (hi.sub hi')
    (if₁.add (if₂.add if₃)) (dummy_loss r hd hq.le hqp hn)
  rw [integral_add' if₁ (if₂.add if₃), integral_add' if₂ if₃] at h
  have : q / η = p / d := mul_div_cancel_left₀ (p / d) hη.ne'
  exact h.trans (by linarith only [hf₁, hf₂, hf₃, this])
end Tent
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor Real NumberField MeasureTheory
variable [Mask.Law] {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
lemma price_fee
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t)
    (p d : S.I → ℝ) (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, 0 < d i)
    (h : ∀ i, (∀ x, (S.tent i).W x ≤ Tent.fee (p i) (d i) x) ∨
      ∃ τ, T.Has (S.z i) τ ∧ ∀ x,
        (S.tent i).W x ≤ max (τ.W x) 0 + Tent.fee (p i) (d i) x) :
    S.price V P t ≤ T.price V P t + ∑ i, p i / d i := by
  have aux (i : S.I) : ∃ g : PL,
      (T.bose V).Read (Signal.C (S.z i)) g ∧ (S.masks i).profile 0 < g 0 ∧
      ∀ x, (S.masks i).profile x ≤ g x + Tent.fee (p i) (d i) (x 0) := by
    have hz : (T.bose V).Read (Signal.C (S.z i)) 0 := by
      rw [← Pair.pl_zero]
      exact .tap (.center _)
    rcases h i with h | ⟨τ, h, h'⟩
    · exact ⟨0, hz, S.neg i, fun x => by simpa [masks] using h (x 0)⟩
    · refine ⟨_, (Has.read V h).sup hz, (S.neg i).trans_le (le_max_right ..), ?_⟩
      exact fun x => by simpa [masks] using h' (x 0)
  choose g hr hg h using aux
  apply le_trans (Pricing.maskPrice_le_sum P ht V S.neg S.z T.neg T.z hr hg)
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hi, hb⟩ := Tent.budget ht (hp i) (hd i)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => posPart_nonneg _) hi ?_) hb
  exact .of_forall fun x => max_le (sub_le_iff_le_add'.mpr (h i x)) (Tent.fee_nonneg (hp i) _ _)
lemma price_mono
    (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t)
    {S T : Sensors R L}
    (h : ∀ j, (∀ x, (S.tent j).W x ≤ 0) ∨ ∃ t, T.Has (S.z j) t ∧
      ∀ x, (S.tent j).W x ≤ max (t.W x) 0) :
    S.price V P t ≤ T.price V P t := by
  simpa using S.price_fee T V P ht (fun _ => 0) (fun _ => 1)
    (fun _ => le_rfl) (fun _ => zero_lt_one) (by simpa using h)
lemma price_empty
    (V : View Plane L) (P : Pricing R A) {t : ℝ} (ht : 0 < t) :
    empty.price V P t = P.price.center V := by
  have : IsEmpty (empty : Sensors R L).I := inferInstanceAs (IsEmpty Empty)
  exact Pricing.maskPrice_empty P ht V _ _
lemma tendsto_price (S : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    Tendsto (S.price V P) barFilter (𝓝 (S.bar V P)) := by
  choose d hd using fun i => (S.tent i).exists_validCut
  let p (i : S.I) := max (S.tent i).row.b 0
  have bound : Set.Icc (P.price.center V) (P.price.center V + ∑ i, p i / d i)
      ∈ Ultrafilter.map (S.price V P) (Ultrafilter.of atTop) := by
    apply barFilter_pos.mono
    intro t ht
    rw [← price_empty V P ht]
    refine ⟨price_mono V P ht (fun i => Empty.elim i), ?_⟩
    refine S.price_fee _ V P ht p d (fun _ => le_max_right ..) (fun i => (hd i).1) ?_
    refine fun i => .inl (fun x => ?_)
    rw [Tent.fee]
    split_ifs with hx
    · exact ((S.tent i).W_le x).trans (le_max_left ..)
    · exact (hd i).nonpos (le_of_not_gt hx)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ bound
  exact tendsto_nhds_limUnder ⟨x, hx⟩
lemma convex_bar (S T : Sensors R L) (V : View Plane L) (P : Pricing R A) :
    ConvexOn ℝ (Set.Ici 0) (fun r => (S ++ T.lower (fun _ => r)).bar V P) := by
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
  apply le_of_tendsto_of_tendsto (tendsto_price ..)
    (((tendsto_price ..).const_smul a).add ((tendsto_price ..).const_smul b))
  filter_upwards [barFilter_pos] with t ht
  let U := S ++ T
  let c (r : ℝ) : U.I → ℝ := Sum.elim (fun _ => 0) (fun _ => -r)
  have he (r : ℝ) (hr : 0 ≤ r) :
      (S ++ T.lower (fun _ => r)).price V P t =
      P.maskPrice t V (fun i => (U.masks i).shift (c r i)) U.z := by
    apply congrArg (fun M => P.maskPrice t V M U.z)
    funext i
    rcases i with i | i
    · change (S.tent i).mask = (S.tent i).mask.shift 0
      simpa only [Tent.lower_zero, max_self, neg_zero] using (S.tent i).mask_lower 0
    · change ((T.tent i).lower r).mask = (T.tent i).mask.shift (-r)
      rw [Tent.mask_lower, max_eq_left hr]
  have hc (r : ℝ) (hr : 0 ≤ r) (i : U.I) : (U.masks i).profile 0 + c r i < 0 := by
    apply add_neg_of_neg_of_nonpos (U.neg i)
    rcases i with i | i
    · exact le_rfl
    · exact neg_nonpos.mpr hr
  have hc' : c (a • x + b • y) = a • c x + b • c y := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply]
    rcases i with i | i <;> simp [c, neg_add_rev, add_comm]
  rw [he _ ((convex_Ici 0) hx hy ha hb hab), he x hx, he y hy, hc']
  exact (Pricing.maskPrice_shift P ht V U.masks U.z).2 (hc x hx) (hc y hy) ha hb hab
private lemma bar_lower
    (S T : Sensors R L) (V : View Plane L) (P : Pricing R A)
    (p d : S.I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hd : ∀ i, (S.tent i).ValidCut (d i)) :
    (S ++ T).bar V P - (S.lower p ++ T).bar V P ≤ ∑ i, p i / d i := by
  rw [sub_le_iff_le_add']
  apply le_of_tendsto_of_tendsto (tendsto_price ..)
    ((tendsto_price ..).add_const _)
  filter_upwards [barFilter_pos] with t ht
  refine le_trans (price_fee (S ++ T) (S.lower p ++ T) V P ht
    (Sum.elim p (fun _ => 0)) (Sum.elim d (fun _ => 1))
    (Sum.rec hp fun _ => le_rfl)
    (Sum.rec (fun i => (hd i).1) (fun _ => zero_lt_one)) ?_) ?_
  · rintro (i | i)
    · refine .inr ⟨_, ((S.lower p).has i).inl T, fun x => ?_⟩
      change (S.tent i).W x ≤ max (((S.tent i).lower (p i)).W x) 0 +
        Tent.fee (p i) (d i) x
      rw [Tent.W_lower, max_eq_left (hp i), Tent.fee]
      split_ifs with hx
      · exact sub_le_iff_le_add.mp (le_max_left ..)
      · rw [add_zero]
        exact ((hd i).nonpos (le_of_not_gt hx)).trans (le_max_right ..)
    · refine .inr ⟨_, (T.has i).inr _, fun x => ?_⟩
      simp only [Sum.elim_inr, Tent.fee_zero, add_zero]
      exact le_max_left ..
  · simp [sum_append]
variable {K : Type} [Field K] [NumberField K]
lemma charged_generic (S : Sensors (𝓞 K) L) (V : View Plane L) (P : Pricing (𝓞 K) A) :
    ∃ U, 0 ≤ U ∧ S.Charged V P U := by
  obtain ⟨h, hh, hw⟩ : ∃ h, 0 ≤ h ∧ ∀ i l, WidthLE (S.z i l) h := by
    let f (x : S.I × L × InfinitePlace K) := x.2.2 (S.z x.1 x.2.1)
    obtain ⟨h, h'⟩ := (Set.finite_range f).bddAbove
    refine ⟨max h 0, le_max_right .., fun i l => WidthLE.of_place fun v => ?_⟩
    exact (h' (Set.mem_range_self (i, l, v))).trans
      ((le_max_left h 0).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  choose d hd using fun i => (S.tent i).exists_validCut
  refine ⟨(∑ i, h / d i) + 4 * (∑ i, 1 / d i), ?_,
    fun _ => h, fun _ => 0, d, fun _ => hh, fun _ => le_rfl, hw, hd,
    fun T a ha => ?_⟩
  · exact add_nonneg (Finset.sum_nonneg fun i _ => div_nonneg hh (hd i).1.le)
      (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => div_nonneg zero_le_one (hd i).1.le))
  · simpa [Finset.mul_sum, mul_div_assoc] using
      S.bar_lower T V P (fun _ => a * h) d (fun _ => mul_nonneg ha hh) hd
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
open Filter Topology OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField Real
variable [Mask.Law]
section
variable {R A L : Type} [CommRing R] [Field A] [Finite L] [Nonempty L]
    (S : Sensors R L) (V : View Plane L)
private lemma press_eq (P : Pricing R A) {t : ℝ} (ht : 0 < t) :
    (S.bose V).press P t = ↑(S.price V P t + S.dummy t : ℝ) :=
  Pricing.press_maskBose P ht V S.neg S.z
private lemma restore
    (P : Pricing R A) {a : ℝ} (ha : 0 < a)
    (r p d : S.I → ℝ) (hp : ∀ j, 0 < p j) (cut : ∀ j, (S.tent j).ValidCut (d j)) :
    ∃ δ : S.I → ℝ, (∀ j, 0 < δ j) ∧ ∀ t : ℝ, 0 < t →
      let T := S.damp r p (fun j => a * δ j)
      (S.lower r).price V P t + S.dummy t ≤
        T.price V P t + T.dummy t + 4 * ∑ j, p j / d j := by
  choose δ hδ hδ' hd using fun j => Tent.exists_damp (r j)
    (cut j) (hp j) ha
  refine ⟨δ, hδ, ?_⟩
  intro t ht T
  have hdum : S.dummy t ≤ T.dummy t + 3 * ∑ j, p j / d j := by
    unfold dummy
    change (∑ j : S.I, _) ≤ (∑ j : S.I, (T.masks j).dummy t) + _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hd j t ht
  have hprice : (S.lower r).price V P t ≤ T.price V P t + ∑ j, p j / d j := by
    refine price_fee (S.lower r) T V P ht p d (fun j => (hp j).le) (fun j => (cut j).1) ?_
    exact fun j => .inr ⟨_, T.has j,
      Tent.lower_le_damp (r j) (cut j) (mul_pos ha (hδ j)).le (hδ' j)⟩
  linarith only [hdum, hprice]
end
section
variable {K A L : Type} [Field K] [NumberField K] [Field A] [Finite L] [Nonempty L]
    {H : ColdPrice A} {i : K →+* A} (hPF : H.ProductFormulaAt i)
    {V : View Plane L} {S : Sensors (𝓞 K) L} {M c : ℝ}
    (h R d : S.I → ℝ)
    (hh : ∀ j, 0 ≤ h j + R j)
    (hw : ∀ j l, WidthLE (S.z j l) (h j))
    (cut : ∀ j, (S.tent j).ValidCut (d j))
    {D : Finset (FinPlace K)}
    (hm : M = ∑ v : D, v.val.place.weight)
    (hM : 0 < M) (hc : 0 < c)
include hPF hh hw cut hm hM hc
private lemma pf_price :
    ∃ C : ℝ, ∀ (t : ℝ) (ht : 0 < t),
    ∃ P : ∀ v : D, H.Sample i (c / t) v,
      M * (S.lower (fun j => c / M * (h j + R j))).price V (H.global i) t ≤
        (∑ v : D, v.val.place.weight *
          S.price V ((P v).pricing (div_pos hc ht).le) t) +
          c / t * C + c * (4 * ∑ j, exp (-R j) / d j) := by
  let r j := c / M * (h j + R j)
  let p j := c / M * exp (-R j)
  obtain ⟨δ, hδ, hr⟩ := S.restore V (H.global i) (div_pos hc hM) r p d
    (fun j => mul_pos (div_pos hc hM) (exp_pos _)) cut
  let T := S.damp r p (fun j => c / M * δ j)
  obtain ⟨C, hC⟩ := Arch.pf_sensor S V h R δ hh hδ (fun j l => (hw j l).place) hPF
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨P, hP⟩ := hC D M c t hm hM hc ht _
    (fun _ Q => S.price V (Q.pricing (div_pos hc ht).le) t + S.dummy t)
    (T.press_eq V (H.global i) ht) (fun _ _ => S.press_eq V _ ht)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hm] at hP
  have hsum : M * (∑ j, p j / d j) = c * ∑ j, exp (-R j) / d j := by
    simp only [p, mul_div_assoc, ← Finset.mul_sum]
    rw [← mul_assoc, mul_div_cancel₀ c hM.ne']
  exact ⟨P, by linear_combination M * hr t ht + hP + 4 * hsum⟩
private lemma pf_bar {B : D → ℝ}
    (hb : ∀ ε > 0, ∀ᶠ t in barFilter,
        ∀ (v : D) (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
          S.price V (p.pricing ht) t ≤ B v + ε) :
    M * (S.lower (fun j => c / M * (h j + R j))).bar V (H.global i) ≤
      (∑ v : D, v.val.place.weight * B v) + c * (4 * ∑ j, exp (-R j) / d j) := by
  obtain ⟨C, hC⟩ := pf_price (V := V) (S := S) hPF h R d hh hw cut hm hM hc
  have hz : Tendsto (fun t => c / t * C) barFilter (𝓝 0) := by
    simpa using ((tendsto_const_nhds.div_atTop (tendsto_id.mono_left barFilter_le)
      (a := c)).mul_const C)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [add_right_comm, ← add_zero ((∑ v : D, _) + ε)]
  apply le_of_tendsto_of_tendsto ((tendsto_price ..).const_mul M)
    ((hz.const_add _).add_const _)
  filter_upwards [barFilter_pos, hb _ (div_pos hε hM)] with t ht hb'
  obtain ⟨P, hP⟩ := hC t ht
  apply hP.trans
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  apply le_trans (Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (hb' v _ _) v.val.place.weight_pos.le)
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← hm, mul_div_cancel₀ ε hM.ne']
  exact le_rfl
end
theorem law : Law where
  tendsto := tendsto_price
  mono V P _ _ h := le_of_tendsto_of_tendsto (tendsto_price ..) (tendsto_price ..)
    (barFilter_pos.mono fun _ ht => price_mono V P ht h)
  convex := convex_bar
  exists_charged := charged_generic
  pf := by
    intro K A L _ _ _ _ _ H i hPF V S T U h R M c d D B old hh hR hw cut hm hM hc hb
    obtain ⟨h', R', d', hh', hR', hw', cut', pay⟩ := old
    have bound := pf_bar (S := S ++ T) hPF
      (Sum.elim h' (fun _ => h)) (Sum.elim R' (fun _ => R)) (Sum.elim d' d)
      (Sum.rec (fun j => add_nonneg (hh' j) (hR' j)) (fun _ => add_nonneg hh hR))
      (Sum.rec hw' hw) (Sum.rec cut' cut) hm hM hc hb
    let r (_ : T.I) := c / M * (h + R)
    have e :
        (fun j : (S ++ T).I => c / M * (Sum.elim h' (fun _ => h) j +
          Sum.elim R' (fun _ => R) j)) =
        Sum.elim (fun j => c / M * (h' j + R' j)) r := by
      funext j; cases j <;> rfl
    rw [e, lower_append, sum_append] at bound
    simp only [Sum.elim_inl, Sum.elim_inr] at bound
    have paid := mul_le_mul_of_nonneg_left (pay (T.lower r) _ (div_pos hc hM).le) hM.le
    rw [← mul_assoc, mul_div_cancel₀ c hM.ne'] at paid
    linear_combination bound + paid
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Final ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter
private lemma balance [Mask.Law]
    {R R' A L : Type} [CommRing R] [CommRing R'] [Field A] [Finite L] [Nonempty L]
    (S T : Sensors R L) (V : View Plane L) (φ : R →+* R') (P : Pricing R' A)
    {t : ℝ} (ht : 0 < t) :
    ((S.map φ).bose V).normPress P t T.masks (fun j => Signal.C (φ ∘ T.z j)) =
      (↑((S ++ T).price V (P.comp φ) t + S.dummy t) : EReal) := by
  let x : S.I → Signal R' L Empty := fun i => Signal.C (φ ∘ S.z i)
  let y : T.I → Signal R' L Empty := fun i => Signal.C (φ ∘ T.z i)
  have hm : (S ++ T).masks = Sum.elim S.masks T.masks := by
    funext i
    cases i <;> rfl
  have hsig : (fun i => Signal.C (φ ∘ (S ++ T).z i)) = Sum.elim x y := by
    funext i
    cases i <;> rfl
  rw [Sensors.price, ← P.maskPrice_map, EReal.coe_add,
    P.coe_maskPrice ht V (S ++ T).neg, hm, hsig]
  change _ = (Bose.empty R' V).normPress P t (Sum.elim S.masks T.masks) (Sum.elim x y) + _
  rw [Bose.normPress_sum _ _ ht, map_one, finsum_eq_sum_of_fintype]
  simp only [y, Signal.rename_C, Sensors.dummy, EReal.sub_add_cancel]
  rfl
variable {K A : Type} [Field K] [NumberField K] [Field A]
private lemma datum [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A)
    (v : FinPlace K) {c : ℝ} (hc : 0 < c) :
    ∃ D : LocalData v.whole A v.resPrime.val,
      D.beta = c * dLog v.resPrime ∧
      ∀ t > 0, ∀ (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
        D.Admissible t (p.atWhole ht) (H.pricing.comp (i.comp v.whole.subtype)) := by
  have hp := v.resPrime.property
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq
    (-(v.resPrime.val : A)) (Nat.sub_pos_of_lt hp.one_lt)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    ((v.resPrime.val : A)⁻¹ ^ (v.resPrime.val - 1)) (sq_pos_of_pos hp.pos)
  let D : LocalData v.whole A v.resPrime.val :=
    ⟨c, hc, i.comp v.whole.subtype, π, hπ, s, hs⟩
  refine ⟨D, mul_assoc .., fun t ht p ht' => ?_⟩
  refine ⟨ht, rfl, rfl, rfl, ?_, fun l _ h => p.upper l h⟩
  change Real.log (p.av _) = -(c * _) / _
  have h := p.av_map v.resPrime.val
  rw [map_natCast, FinPlace.abv_resPrime] at h
  rw [h, Real.log_rpow (inv_pos.mpr (by exact_mod_cast hp.pos)), Real.log_inv]
  ring
private lemma comparison [Mask.Law] [LocalData.EnvelopeLaw]
    [CharZero A] {L : Type} [Finite L]
    (V : View Plane L) (S T : Sensors (𝓞 K) L)
    (minus : T.I → Tent) (v : FinPlace K) (c : ℝ)
    (D : LocalData v.whole A v.resPrime.val) (hβ : D.beta = c * dLog v.resPrime)
    (cov : ∀ j, Covered S V v c (T.z j) (T.tent j) (minus j)) :
    D.Rel
      (fun P t => ((S.map v.toWhole).bose V).normPress P t T.masks
        (fun j => Signal.C (v.toWhole ∘ T.z j)))
      (fun P t => ((S.map v.toWhole).bose V).normPress P t (fun j => (minus j).mask)
        (fun j => Signal.C (v.toWhole ∘ T.z j))) := by
  intro ε hε
  choose α fin hs using cov
  choose n req δ pos cert geom using hs
  obtain ⟨Y, U, e, path, tags⟩ := Bose.VTag.realize
    (fun i : Σ j, α j => (cert i.1 i.2).2) (half_pos hε)
  have := path.finite
  have cover (j : T.I) :
      D.TagCover U (Signal.C (v.toWhole ∘ T.z j))
        (T.masks j).profile (minus j).mask.profile := by
    choose g htag hr using fun a => tags ⟨j, a⟩
    refine ⟨α j, fin j, n j, g, fun _ => δ j,
      fun a => ⟨(cert j a).1, htag a, pos j⟩, fun P => ?_⟩
    simp only [Sensors.masks, Tent.mask_profile]
    intro hp
    obtain ⟨a, hloss, hgt⟩ := geom j P hp
    refine ⟨a, ?_, hgt _ (hr a)⟩
    rw [hβ, mul_left_comm]
    exact hloss
  have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  have rel := LocalData.EnvelopeLaw.compare D U T.masks (fun j => (minus j).mask)
    (fun j => Signal.C (v.toWhole ∘ T.z j)) (fun _ => .center _) T.neg cover
  filter_upwards [rel (ε / 2) (half_pos hε)] with t h P Q hadm
  rw [← add_halves ε, EReal.coe_add]
  apply Bose.Path.compare path hadm.pos
  simpa using h P Q hadm
theorem thermal [Sensors.Law] [Mask.Law] [LocalData.EnvelopeLaw] : Thermal := by
  intro K A L _ _ _ _ _ _ H i V S T minus v c hpos cover ε hε
  let T' := { T with tent := minus }
  let Q := H.pricing.comp (i.comp v.whole.subtype)
  obtain ⟨D, hβ, adm⟩ := datum H i v hpos
  have : CharZero A := charZero_of_injective_ringHom i.injective
  have rel := comparison V S T minus v c D hβ cover
  have lim := Sensors.Law.tendsto (S ++ T') V (H.global i)
  filter_upwards [barFilter_pos, (rel (ε / 2) (half_pos hε)).filter_mono barFilter_le,
    lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))] with t ht cmp hlim p ht'
  have h := cmp (p.atWhole ht') Q (adm t ht p ht')
  rw [balance S T V v.toWhole _ ht] at h
  erw [balance S T' V v.toWhole Q ht] at h
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  change (S ++ T).price V (p.pricing ht') t + S.dummy t ≤
    (S ++ T').price V (H.global i) t + S.dummy t + ε / 2 at h
  change (S ++ T').price V (H.global i) t ≤ _ + _ at hlim
  change _ ≤ (S ++ T').bar V (H.global i) + ε
  linarith only [h, hlim]
theorem law [Sensors.Law] [Mask.Law] [LocalData.EnvelopeLaw] : Law :=
  law_of_thermal thermal
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end


section
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R1_H1_R2_H3_R1.H3 := by
  intro hMask hEnv
  haveI := hMask
  haveI := hEnv
  haveI hSens : Sensors.Law := Sensors.law
  exact ⟨hSens, Gain.law, Transfer.transfer⟩
end
