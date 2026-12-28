import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (4 levels below H1).
-/

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module Matrix
open scoped InnerProductSpace
public def gaussian : Subring ℂ := GaussianInt.toComplex.range
theorem mem_gaussian {z : ℂ} :
    z ∈ gaussian ↔ ∃ a b : ℤ, z = a + b * Complex.I := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, _, GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩, GaussianInt.toComplex_def' ..⟩
theorem I_mem_gaussian : Complex.I ∈ gaussian :=
  mem_gaussian.mpr ⟨0, 1, by simp⟩
public class TransferLaws : Prop where
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Basic ===
section
namespace OAI.NumberTheory.Transcendence
public noncomputable abbrev qbar : IntermediateField ℚ ℂ :=
  algebraicClosure ℚ ℂ
public instance : IsAlgClosure ℚ qbar := algebraicClosure.isAlgClosure ℚ ℂ
public instance : IsAlgClosed qbar := IsAlgClosure.isAlgClosed ℚ
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.CAT
open Filter
open scoped unitInterval Topology NNReal
public class Space (X : Type*) [MetricSpace X] : Prop where
  segment (a b : X) (t : I) : ∃ c : X, ∀ z : X,
    dist z c ^ 2 ≤ (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2
variable {X Y : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]
public def chord (a b : X) (t : I) : X :=
  (Space.segment a b t).choose
theorem cn (a b : X) (t : I) (z : X) :
    dist z (chord a b t) ^ 2 ≤
      (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2 :=
  (Space.segment a b t).choose_spec z
variable {a b z : X} {t : I}
theorem eq_chord (ha : dist z a ≤ t * dist a b)
    (hb : dist z b ≤ (1 - (t : ℝ)) * dist a b) : z = chord a b t := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) le_rfl
  have ha' := pow_le_pow_left₀ dist_nonneg ha 2
  have hb' := pow_le_pow_left₀ dist_nonneg hb 2
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  linear_combination (1 - (t : ℝ)) * ha' + (t : ℝ) * hb'
@[simp] theorem chord_zero (a b : X) : chord a b 0 = a := by
  symm
  exact eq_chord (by simp) (by simp)
@[simp] theorem chord_one (a b : X) : chord a b 1 = b := by
  symm
  exact eq_chord (by simp [dist_comm]) (by simp)
@[simp] theorem chord_same (a : X) (t : I) : chord a a t = a := by
  symm
  exact eq_chord (by simp) (by simp)
private theorem chord_endpoints (a b : X) (t : I) :
    dist (chord a b t) a = t * dist a b ∧
    dist (chord a b t) b = (1 - (t : ℝ)) * dist a b := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ha : dist (chord a b t) a ≤ t * dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self]
    exact le_of_eq (by ring)
  have hb : dist (chord a b t) b ≤ (1 - (t : ℝ)) * dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self, dist_comm b a]
    exact le_of_eq (by ring)
  constructor
  · linarith [dist_triangle_left a b (chord a b t)]
  · linarith [dist_triangle_left a b (chord a b t)]
@[simp] theorem dist_chord_left (a b : X) (t : I) :
    dist (chord a b t) a = t * dist a b := (chord_endpoints a b t).1
@[simp] theorem dist_chord_right (a b : X) (t : I) :
    dist (chord a b t) b = (1 - (t : ℝ)) * dist a b := (chord_endpoints a b t).2
@[simp] theorem chord_symm (a b : X) (t : I) :
    chord a b (σ t) = chord b a t := by
  apply eq_chord
  · rw [dist_chord_right, unitInterval.coe_symm_eq, sub_sub_cancel, dist_comm a b]
  · rw [dist_chord_left, unitInterval.coe_symm_eq, dist_comm a b]
theorem map_chord {f : X → Y} (hf : Isometry f) (a b : X) (t : I) :
    f (chord a b t) = chord (f a) (f b) t := by
  apply eq_chord <;> simp [hf.dist_eq]
@[simp] theorem dist_chord_time (a b : X) (s t : I) :
    dist (chord a b s) (chord a b t) = dist s t * dist a b := by
  rw [Subtype.dist_eq, Real.dist_eq]
  apply le_antisymm
  · refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_chord_left, dist_chord_right, mul_pow |(s : ℝ) - t|, sq_abs]
    exact le_of_eq (by ring)
  · have h := abs_dist_sub_le (chord a b s) (chord a b t) a
    rwa [dist_chord_left, dist_chord_left, ← sub_mul, abs_mul,
      abs_of_nonneg (dist_nonneg (x := a) (y := b))] at h
theorem dist_chord_tip (a b c : X) (t : I) :
    dist (chord a b t) (chord a c t) ≤ t * dist b c := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
  rw [dist_chord_left, dist_comm _ c]
  have h := cn a b t c
  rw [dist_comm c a, dist_comm c b] at h
  linear_combination (t : ℝ) * h
theorem dist_chord_le (a b c d : X) (t : I) :
    dist (chord a b t) (chord c d t) ≤ (1 - (t : ℝ)) * dist a c + t * dist b d := by
  refine (dist_triangle _ (chord c b t) _).trans (add_le_add ?_ (dist_chord_tip c b d t))
  simpa only [chord_symm, unitInterval.coe_symm_eq] using dist_chord_tip b a c (σ t)
theorem chord_convexComb (a b : X) (r s t : I) :
    chord a b (Set.Icc.convexComb r s t) =
    chord (chord a b r) (chord a b s) t := by
  symm
  apply eq_chord
  · have h := dist_chord_le (chord a b r) (chord a b s) a a t
    rw [chord_same, dist_chord_left, dist_chord_left] at h
    rw [Set.Icc.coe_convexComb]
    linear_combination h
  · have h := dist_chord_le (chord a b r) (chord a b s) b b t
    rw [chord_same, dist_chord_right, dist_chord_right] at h
    rw [Set.Icc.coe_convexComb]
    linear_combination h
theorem chord_chord_tip (a b : X) (s t : I) :
    chord a (chord a b s) t = chord a b (s * t) := by
  have h := (chord_convexComb a b 0 s t).symm
  rw [chord_zero] at h
  rw [h]
  congr 1
  ext
  simp [mul_comm]
theorem tendsto_chord {α : Type*} {l : Filter α}
    {f g : α → X} {r : α → I}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hr : Tendsto r l (𝓝 t)) :
    Tendsto (fun i => chord (f i) (g i) (r i)) l (𝓝 (chord a b t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h :
      Tendsto (fun i => ((1 - (r i : ℝ)) * dist (f i) a + r i * dist (g i) b) +
        dist (r i) t * dist a b) l (𝓝 0) := by
    have hr' := (continuous_subtype_val.tendsto t).comp hr
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hr').mul
      (tendsto_iff_dist_tendsto_zero.mp hf) |>.add
      (hr'.mul (tendsto_iff_dist_tendsto_zero.mp hg))).add
      ((tendsto_iff_dist_tendsto_zero.mp hr).mul_const (dist a b))
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro i
  exact (dist_triangle _ (chord a b (r i)) _).trans
    (add_le_add (dist_chord_le _ _ _ _ _) (dist_chord_time a b (r i) t).le)
 theorem continuous_chord {α : Type*} [TopologicalSpace α]
    {f g : α → X} {r : α → I}
    (hf : Continuous f) (hg : Continuous g) (hr : Continuous r) :
    Continuous (fun i => chord (f i) (g i) (r i)) :=
  continuous_iff_continuousAt.mpr fun x => tendsto_chord (hf.tendsto x) (hg.tendsto x) (hr.tendsto x)
public def halfTime : I := ⟨1 / 2, by constructor <;> norm_num⟩
@[simp] theorem coe_halfTime : (halfTime : ℝ) = 1 / 2 := rfl
@[simp] theorem symm_halfTime : σ halfTime = halfTime := by ext; simp; norm_num
theorem chord_halfTime_symm (a b : X) : chord a b halfTime = chord b a halfTime := by
  simpa only [symm_halfTime] using chord_symm a b halfTime
public def Geoconvex (s : Set X) : Prop :=
  ∀ ⦃a : X⦄, a ∈ s → ∀ ⦃b : X⦄, b ∈ s → ∀ t, chord a b t ∈ s
namespace Geoconvex
variable {s u : Set X}
theorem univ : Geoconvex (Set.univ : Set X) :=
  fun _ _ _ _ _ => Set.mem_univ _
theorem inter (hs : Geoconvex s) (hu : Geoconvex u) : Geoconvex (s ∩ u) :=
  fun _ ha _ hb t => ⟨hs ha.1 hb.1 t, hu ha.2 hb.2 t⟩
theorem iInter {ι : Sort*} {S : ι → Set X} (h : ∀ i, Geoconvex (S i)) :
    Geoconvex (⋂ i, S i) := by
  intro a ha b hb t
  simp only [Set.mem_iInter] at *
  exact fun i => h i (ha i) (hb i) t
theorem closure (hs : Geoconvex s) : Geoconvex (closure s) := by
  intro a ha b hb t
  refine map_mem_closure₂ (f := fun x y => chord x y t) ?_ ha hb (fun _ hx _ hy => hs hx hy t)
  exact continuous_chord continuous_fst continuous_snd continuous_const
theorem of_range {Z : Type*} [MetricSpace Z] {f : Z → X}
    (h : Geoconvex (Set.range f)) (hf : Isometry f) : Space Z where
  segment a b t := by
    obtain ⟨c, hc⟩ := h (Set.mem_range_self a) (Set.mem_range_self b) t
    refine ⟨c, fun z => ?_⟩
    simpa only [← hc, hf.dist_eq] using cn (f a) (f b) t (f z)
theorem space (hs : Geoconvex s) : Space s :=
  of_range (by simpa) isometry_subtype_coe
theorem range_iso {f : Y → X} (hf : Isometry f) :
    Geoconvex (Set.range f) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t
  exact ⟨_, map_chord hf a b t⟩
theorem closedBall (x : X) (r : ℝ) : Geoconvex (Metric.closedBall x r) := by
  intro a ha b hb t
  rw [Metric.mem_closedBall] at *
  have h := dist_chord_le a b x x t
  rw [chord_same] at h
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  linear_combination h + (1 - (t : ℝ)) * ha + (t : ℝ) * hb
theorem equalizer {f g : X → Y} (hf : Isometry f) (hg : LipschitzWith 1 g) :
    Geoconvex {x | f x = g x} := by
  intro a ha b hb t
  simp only [Set.mem_ofPred_eq] at *
  rw [map_chord hf]
  symm
  apply eq_chord
  · rw [hf.dist_eq, ha]
    simpa using hg.dist_le_mul (chord a b t) a
  · rw [hf.dist_eq, hb]
    simpa using hg.dist_le_mul (chord a b t) b
theorem fixed {f : X → X} (hf : LipschitzWith 1 f) :
    Geoconvex {x | f x = x} := by
  simpa [eq_comm] using equalizer isometry_id hf
end Geoconvex
theorem val_chord {s : Set X} [Space s] (a b : s) (t : I) :
    ((chord a b t : s) : X) = chord (a : X) b t :=
  map_chord isometry_subtype_coe a b t
public def cross (a b c d : X) : ℝ :=
  (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2
omit [Space X] in
theorem cross_symm (a b c d : X) : cross a b c d = cross c d a b := by
  simp only [cross]
  rw [dist_comm a d, dist_comm b c, dist_comm a c, dist_comm b d]
  ring
omit [Space X] in
theorem cross_neg (a b c d : X) : cross a b d c = -cross a b c d := by
  simp only [cross]; ring
omit [Space X] in
@[simp] theorem cross_self (a b : X) : cross a b a b = dist a b ^ 2 := by
  simp only [cross, dist_self, dist_comm b a]
  ring
omit [Space X] in
theorem cross_add (a b c d m : X) :
    cross a b c d = cross a b c m + cross a b m d := by
  simp only [cross]; ring
theorem cn_joint (a b c d : X) (t : I) :
    dist (chord a c t) (chord b d t) ^ 2 ≤
    (1 - (t : ℝ)) ^ 2 * dist a b ^ 2 + (t : ℝ) ^ 2 * dist c d ^ 2 +
      2 * (1 - (t : ℝ)) * t * cross a b c d := by
  refine (cn _ _ _ _).trans ?_
  rw [dist_comm _ b, dist_comm _ d]
  have hb := cn a c t b
  have hd := cn a c t d
  rw [dist_comm b a] at hb
  rw [dist_comm d a, dist_comm d c] at hd
  unfold cross
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  linear_combination (1 - (t : ℝ)) * hb + (t : ℝ) * hd
private theorem polar {A B c : ℝ} (a : 0 < A) (b : 0 < B)
    (h : ∀ t : I, 0 ≤ (1 - (t : ℝ)) ^ 2 * A ^ 2 + (t : ℝ) ^ 2 * B ^ 2 +
      2 * (1 - (t : ℝ)) * t * -c) : c ≤ A * B := by
  let t : I := ⟨A / (A+B), unitInterval.div_mem a.le (by positivity) (by linarith)⟩
  specialize h t
  dsimp [t] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*A*B by positivity)
  linear_combination h
theorem cross_le (a b c d : X) : cross a b c d ≤ dist a b * dist c d := by
  by_cases hab : a = b
  · subst b; simp only [cross, dist_self]; exact le_of_eq (by ring)
  by_cases hcd : c = d
  · subst d; simp only [cross, dist_self]; exact le_of_eq (by ring)
  refine polar (dist_pos.mpr hab) (dist_pos.mpr hcd) ?_
  intro t
  rw [dist_comm c d, ← cross_neg]
  exact (sq_nonneg _).trans (cn_joint _ _ _ _ _)
theorem abs_cross_le (a b c d : X) : |cross a b c d| ≤ dist a b * dist c d := by
  refine abs_le.mpr ⟨neg_le.mp ?_, cross_le _ _ _ _⟩
  rw [← cross_neg, dist_comm c d]
  exact cross_le _ _ _ _
public def Quad (s : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ t : I,
    f (chord a b t) ≤ (1 - (t : ℝ)) * f a + t * f b -
      (1 - (t : ℝ)) * t * dist a b ^ 2
variable {s : Set X} {f : X → ℝ}
theorem quad_dist (s : Set X) (z : X) : Quad s (fun a => dist z a ^ 2) :=
  fun a _ b _ t => cn a b t z
theorem Quad.variance (hf : Quad s f) (hs : Geoconvex s)
    (ha : a ∈ s) (h : IsMinOn f s a) (hb : b ∈ s) :
    f a + dist a b ^ 2 ≤ f b := by
  suffices f a + (1 - 0) * dist a b ^ 2 ≤ f b by simpa using this
  refine le_of_tendsto (show Tendsto (fun t : ℝ => f a + (1 - t) * dist a b ^ 2)
    (𝓝[>] 0) (𝓝 (f a + (1 - 0) * dist a b ^ 2)) from
    (Continuous.continuousWithinAt (by fun_prop))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht'
  let t' : I := ⟨t, (show 0 < t from ht).le, ht'⟩
  have hh := (h (hs ha hb t')).trans (hf ha hb t')
  apply le_of_mul_le_mul_left _ (show 0 < t from ht)
  dsimp [t'] at hh
  linear_combination hh
theorem Quad.exists_min (hf : Quad s f) (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty)
    (hb : BddBelow (f '' s)) (hclosed : ∀ r, IsClosed {x ∈ s | f x ≤ r}) :
    ∃ a ∈ s, IsMinOn f s a := by
  let l := sInf (f '' s)
  have hl {x} (hx : x ∈ s) : l ≤ f x := csInf_le hb ⟨x, hx, rfl⟩
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_tendsto_sInf (hne.image f) hb
  choose x hx heq using hr'
  have hx' : Tendsto (fun n => f (x n)) atTop (𝓝 l) := by simpa only [heq]
  have hcau : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx'.eventually
      (gt_mem_nhds (show l < l + ε^2/4 from lt_add_of_pos_right _ (by positivity))))
    change ∀ n ≥ N, f (x n) < _ at hN
    refine ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h := (hl (hs (hx m) (hx n) halfTime)).trans (hf (hx m) (hx n) halfTime)
    rw [coe_halfTime] at h
    linarith only [h, hN m hm, hN n hn]
  obtain ⟨a, ha, hxa⟩ := hc _ hcau (le_principal_iff.mpr (show ∀ᶠ n in atTop, x n ∈ s
    from Eventually.of_forall hx))
  have ha' : f a ≤ l := by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    refine ((hclosed b).mem_of_tendsto (show Tendsto x atTop (𝓝 a) from hxa) ?_).2
    filter_upwards [hx'.eventually (ge_mem_nhds hb)] with n hn
    exact ⟨hx n, hn⟩
  exact ⟨a, ha, isMinOn_iff.mpr fun y hy => ha'.trans (hl hy)⟩
theorem Quad.unique (hf : Quad s f) (hs : Geoconvex s)
    (ha : a ∈ s) (h : IsMinOn f s a) (hb : b ∈ s) (hle : f b ≤ f a) : b = a := by
  symm
  apply dist_le_zero.mp
  nlinarith [hf.variance hs ha h hb]
public structure Projects (s : Set X) (x p : X) : Prop where
  mem : p ∈ s
  sq_le : ∀ ⦃y⦄, y ∈ s → dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2
omit [Space X] in
theorem Projects.dist_le {x p y : X} (h : Projects s x p) (hy : y ∈ s) :
    dist x p ≤ dist x y :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.sq_le hy)) dist_nonneg
omit [Space X] in
theorem Projects.unique {x p y : X} (h : Projects s x p) (hy : y ∈ s)
    (hle : dist x y ≤ dist x p) : y = p := by
  symm
  apply dist_le_zero.mp
  nlinarith [h.sq_le hy, dist_nonneg (x:=x) (y:=y)]
theorem Projects.contract {x p y q : X} (h : Projects s x p) (h' : Projects s y q) :
    dist p q ≤ dist x y := by
  have ha := h.sq_le h'.mem
  have hb := h'.sq_le h.mem
  rw [dist_comm q p] at hb
  have hc := cross_le x y p q
  unfold cross at hc
  nlinarith [dist_nonneg (x:=x) (y:=y)]
public def project (s : Set X) (x : X) : X := by
  classical
  exact if h : ∃ p, Projects s x p then h.choose else x
theorem Geoconvex.projects (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty) (x : X) : Projects s x (project s x) := by
  have hex : ∃ p, Projects s x p := by
    have hb : BddBelow ((fun y => dist x y ^ 2) '' s) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, -, rfl⟩
      exact sq_nonneg _
    obtain ⟨p, hp, h⟩ := (quad_dist s x).exists_min hs hc hne hb (fun r =>
      hc.isClosed.inter (isClosed_le (show Continuous (fun y => dist x y ^ 2) by fun_prop)
        (continuous_const (y := r))))
    exact ⟨p, hp, fun _ hy => (quad_dist s x).variance hs hp h hy⟩
  rw [project, dif_pos hex]
  exact hex.choose_spec
omit [Space X] in
theorem project_self {x : X} (h : x ∈ s) : project s x = x := by
  unfold project
  split
  · rename_i hp
    exact (hp.choose_spec.unique h (by simp)).symm
  · rfl
theorem Geoconvex.lipschitz_project (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty) : LipschitzWith 1 (project s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using (hs.projects hc hne x).contract (hs.projects hc hne y)
end OAI.NumberTheory.Transcendence.Schanuel.CAT
namespace Isometry
export OAI.NumberTheory.Transcendence.Schanuel.CAT (map_chord)
end Isometry
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K S S' S'' I X Y : Type} [Field K]
public structure Raw (K S : Type) [Field K] where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → K
public instance inst_OAI_NumberTheory_Transcendence_Schanuel_TensorPrice_Raw_finite_0 : ∀ {K S : Type} [inst : Field K] (self : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw K S), Finite self.X := @OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Raw.finite
variable {r s t : Raw K S}
namespace Raw
public abbrev of [Finite X] (L : Layout S X) (T : X → K) : Raw K S := ⟨X, L, T⟩
public def Iso (r s : Raw K S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)
lemma Iso.refl (r : Raw K S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩
lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩
lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩
lemma Iso.zero (h : Iso r s) (z : s.val = 0) : r.val = 0 :=
  let ⟨_, _, hv⟩ := h
  funext fun x => by rw [hv, z]; rfl
public def Rel (r s : Raw K S) := Iso r s ∨ (r.val = 0 ∧ s.val = 0)
lemma Rel.zero (h : Rel r s) (z : s.val = 0) : r.val = 0 :=
  h.elim (fun i => i.zero z) And.left
lemma Rel.refl (r : Raw K S) : Rel r r := .inl (.refl r)
lemma Rel.symm (h : Rel r s) : Rel s r := h.imp Iso.symm And.symm
lemma Rel.trans (h : Rel r s) (g : Rel s t) : Rel r t := by
  rcases g with g|⟨z,z'⟩
  · exact h.imp (fun i => i.trans g) (fun zz => ⟨zz.1,g.symm.zero zz.2⟩)
  · exact .inr ⟨h.zero z,z'⟩
public def isoSetoid (K S : Type) [Field K] : Setoid (Raw K S) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩
end Raw
public def Obj (K S : Type) [Field K] := Quotient (Raw.isoSetoid K S)
public def Raw.obj (r : Raw K S) : Obj K S := Quotient.mk _ r
lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Rel r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid K S) r s⟩
lemma Obj.induct {motive : Obj K S → Prop} (o : Obj K S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk
lemma Obj.exists_rep (o : Obj K S) : ∃ r : Raw K S, r.obj = o :=
  Quotient.mk_surjective o
public abbrev Raw.one (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) (fun _ => 1)
public abbrev Raw.prod (r s : Raw K S) : Raw K S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val)
lemma Raw.prod_zero_left (z : r.val = 0) : (r.prod s).val = 0 := by
  funext x
  change r.val x.1 * _ = 0
  rw [z]
  exact zero_mul _
lemma Raw.prod_zero_right (z : s.val = 0) : (r.prod s).val = 0 := by
  funext x
  change _ * s.val x.2 = 0
  rw [z]
  exact mul_zero _
public instance : One (Obj K S) := ⟨(Raw.one K S).obj⟩
public instance : Mul (Obj K S) where
  mul := Quotient.lift₂ (fun r s : Raw K S => (r.prod s).obj) (by
    intro r s r' s' h g
    rw [Raw.obj_eq]
    rcases (show Raw.Rel r r' from h) with ⟨e,he,hv⟩ | ⟨a,b⟩
    · rcases (show Raw.Rel s s' from g) with ⟨f,hf,hw⟩ | ⟨a,b⟩
      · exact .inl ⟨e.prodCongr f, fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
          fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩
      · exact .inr ⟨Raw.prod_zero_right a, Raw.prod_zero_right b⟩
    · exact .inr ⟨Raw.prod_zero_left a, Raw.prod_zero_left b⟩)
@[simp] lemma Raw.one_obj : (Raw.one K S).obj = 1 := rfl
@[simp] lemma Raw.prod_obj (r s : Raw K S) : (r.prod s).obj = r.obj * s.obj := rfl
public instance : CommMonoid (Obj K S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩
namespace Raw
public abbrev pi [Fintype I] (R : I → Raw K S) : Raw K S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val)
@[simp] lemma pi_obj [Fintype I] (R : I → Raw K S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact .inl ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact .inl ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩
public abbrev power (r : Raw K S) (n : ℕ) := pi (fun _ : Fin n => r)
@[simp] lemma power_obj (r : Raw K S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
public abbrev map (f : S → S') (r : Raw K S) : Raw K S' :=
  .of (r.lay.map f) r.val
lemma map_prod (f : S → S') (r s : Raw K S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L (r.prod s).val) (Layout.map_prod ..)
lemma map_one (f : S → S') : map f (one K S) = one K S' := by
  refine congrArg (fun L => of L (one K S).val)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  apply Layout.ext; intro _ _ _; simp
lemma map_map (f : S → S') (g : S' → S'') (r : Raw K S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L r.val) (Layout.map_comp ..).symm
lemma map_id (r : Raw K S) : r.map id = r :=
  congrArg (fun L => of L r.val) (Layout.map_id _)
lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩
end Raw
public abbrev Raw.zero (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) 0
public instance : Zero (Obj K S) := ⟨(Raw.zero K S).obj⟩
@[simp] lemma Raw.zero_obj : (Raw.zero K S).obj = 0 := rfl
lemma Raw.obj_zero : r.obj = 0 ↔ r.val = 0 := by
  rw [← zero_obj, obj_eq]
  exact ⟨fun h => h.zero rfl, fun z => .inr ⟨z,rfl⟩⟩
lemma Raw.obj_ne : r.obj ≠ 0 ↔ r.val ≠ 0 := not_congr Raw.obj_zero
lemma Raw.exists_ne (h : r.obj ≠ 0) : ∃ i, r.val i ≠ 0 := by
  by_contra! g
  exact h (obj_zero.mpr (funext g))
lemma Raw.iso_of (h : r.obj = s.obj) (z : r.obj ≠ 0) : r.Iso s :=
  (obj_eq.mp h).resolve_right fun hz => z (obj_zero.mpr hz.1)
public instance : CommMonoidWithZero (Obj K S) where
  zero_mul x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ ((Raw.zero K S).prod r)).mpr (Raw.prod_zero_left rfl)
  mul_zero x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ (r.prod (.zero K S))).mpr (Raw.prod_zero_right rfl)
public instance : Nontrivial (Obj K S) :=
  ⟨1, 0, fun h => one_ne_zero (congrFun ((Raw.obj_zero (r := .one K S)).mp h) ())⟩
public def Obj.map (f : S → S') : Obj K S →*₀ Obj K S' where
  map_zero' := Raw.obj_zero.mpr rfl
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun r s h => Raw.obj_eq.mpr ((show r.Rel s from h).imp (fun i => i.map f) id))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)
@[simp] lemma Raw.map_obj (f : S → S') (r : Raw K S) :
    (r.map f).obj = Obj.map f r.obj := rfl
lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj K S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)
lemma Obj.map_id (x : Obj K S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)
public instance : NoZeroDivisors (Obj K S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj,Raw.obj_zero] at h
    by_contra! g
    obtain ⟨i,hi⟩ := Raw.exists_ne g.1
    obtain ⟨j,hj⟩ := Raw.exists_ne g.2
    exact mul_ne_zero hi hj (congrFun h (i,j))
@[simp] lemma Obj.map_eq_zero (f : S → S') (x : Obj K S) : map f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj, Raw.obj_zero, Raw.obj_zero]
lemma Raw.res_zero (r : Raw K S) (z : s.val = 0) : r.lay.Res r.val s.lay s.val := by
  let := Fintype.ofFinite r.X
  rw [z]
  change r.lay.Res r.val s.lay (fun _ => 0)
  simpa using Layout.res_kernel r.val ((r.lay.prod s.lay).pure_const (0 : K))
lemma Raw.Rel.res (h : Rel r s) : r.lay.Res r.val s.lay s.val := by
  rcases h with i|z
  · obtain ⟨e,a,h⟩ := i.symm
    rw [funext h]
    exact Layout.res_pull _ a
  · exact Raw.res_zero r z.2
namespace Obj
public def Res : Obj K S → Obj K S → Prop :=
  Quotient.lift₂ (fun r s : Raw K S => r.lay.Res r.val s.lay s.val) (by
    intro a b c d f g
    change a.Rel c at f
    change b.Rel d at g
    exact propext ⟨fun h => (f.symm.res.trans h).trans g.res,
      fun h => (f.res.trans h).trans g.symm.res⟩)
variable {x y z a b : Obj K S}
lemma res_obj : r.obj.Res s.obj ↔ r.lay.Res r.val s.lay s.val := Iff.rfl
 lemma Res.refl (x : Obj K S) : x.Res x := by
  induction x using Obj.induct
  exact res_obj.mpr (Layout.res_refl _ _)
 lemma Res.trans (h : x.Res y) (g : y.Res z) : x.Res z := by
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact res_obj.mpr ((res_obj.mp h).trans (res_obj.mp g))
lemma Res.zero (x : Obj K S) : x.Res 0 := by
  induction x using Obj.induct
  rw [← Raw.zero_obj,res_obj]
  exact Raw.res_zero _ rfl
lemma Res.mul (h : x.Res y) (g : a.Res b) : (x * a).Res (y * b) := by
  induction x using Obj.induct; induction y using Obj.induct
  induction a using Obj.induct; induction b using Obj.induct
  rw [← Raw.prod_obj, ← Raw.prod_obj,res_obj]
  exact (res_obj.mp h).tmul (res_obj.mp g)
lemma Res.ne (h : x.Res y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨r,rfl⟩ := y.exists_rep
  rw [← Raw.zero_obj,res_obj] at h
  obtain ⟨_,_,e⟩ := h
  exact hy (Raw.obj_zero.mpr (funext fun i => by rw [e]; simp [Raw.zero,Raw.of]))
lemma Res.pure (hx : x ≠ 0) (h : r.lay.Pure r.val) : x.Res r.obj := by
  obtain ⟨s,rfl⟩ := x.exists_rep
  obtain ⟨i,hi⟩ := Raw.exists_ne hx
  rw [res_obj]
  have eq : r.val = fun j => s.val i * ((s.val i)⁻¹ * r.val j) := by
    funext j; rw [mul_inv_cancel_left₀ hi]
  rw [eq]
  exact Layout.res_pull_mul (f := fun _ => i) s.val (fun k _ _ _ => s.lay.refl k i)
    ((r.lay.pure_const _).mul h)
lemma Res.one (hx : x ≠ 0) : x.Res 1 :=
  Res.pure (r := .one K S) hx (Layout.pure_const _ 1)
lemma Res.map (h : x.Res y) (f : S → S') : (Obj.map f x).Res (Obj.map f y) := by
  induction x using Obj.induct; induction y using Obj.induct
  rw [← Raw.map_obj, ← Raw.map_obj,res_obj]
  exact (res_obj.mp h).map f
lemma Res.pow (h : x.Res y) (n : ℕ) : (x^n).Res (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact .refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h
lemma Res.prod {J : Type*} {s : Finset J} {f g : J → Obj K S}
    (h : ∀ i ∈ s, (f i).Res (g i)) :
    (∏ i ∈ s, f i).Res (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))
public def supp (x : Obj K S) : Set S := if x = 0 then ∅ else (Quotient.out x).lay.supp
@[simp] lemma supp_zero : (0 : Obj K S).supp = ∅ := if_pos rfl
lemma supp_obj (hr : r.obj ≠ 0) : r.obj.supp = r.lay.supp := by
  rw [supp, if_neg hr]
  obtain ⟨e,he,_⟩ := Raw.iso_of (Quotient.out_eq r.obj).symm hr
  apply Set.Subset.antisymm
  · rintro i ⟨x,y,h⟩
    refine ⟨e.symm x, e.symm y, fun g => h ?_⟩
    simpa using he i g
  · rintro i ⟨x,y,h⟩
    refine ⟨e x, e y, fun g => h ?_⟩
    simpa using he.symm i g
lemma supp_obj_le (r : Raw K S) : r.obj.supp ⊆ r.lay.supp := by
  by_cases h : r.obj = 0
  · simp [h]
  · exact Set.Subset.rfl.trans (supp_obj h).subset
lemma finite_supp (x : Obj K S) : x.supp.Finite := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact r.lay.finite_supp.subset (supp_obj_le _)
lemma supp_mul (hx : x ≠ 0) (hy : y ≠ 0) : (x*y).supp = x.supp ∪ y.supp := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, supp_obj (by rw [Raw.prod_obj]; exact mul_ne_zero hx hy),
    supp_obj hx, supp_obj hy]
  apply Set.Subset.antisymm (Layout.supp_prod _ _)
  obtain ⟨i,_⟩ := Raw.exists_ne hx
  obtain ⟨j,_⟩ := Raw.exists_ne hy
  rintro k (⟨u,v,h⟩|⟨u,v,h⟩)
  · exact ⟨(u,j),(v,j), fun a => h a.1⟩
  · exact ⟨(i,u),(i,v), fun a => h a.2⟩
lemma supp_of_dvd (hy : y ≠ 0) (h : x ∣ y) : x.supp ⊆ y.supp := by
  obtain ⟨z,rfl⟩ := h
  rw [supp_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Set.subset_union_left
lemma supp_map (f : S → S') (x : Obj K S) : (map f x).supp = f '' x.supp := by
  by_cases h : x = 0
  · simp [h]
  · obtain ⟨r,rfl⟩ := x.exists_rep
    rw [supp_obj h, ← Raw.map_obj, supp_obj (by rwa [Raw.map_obj,Ne,map_eq_zero])]
    exact Layout.supp_map _ _
lemma map_congr {f g : S → S'} (h : Set.EqOn f g x.supp) : map f x = map g x := by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [supp_obj z] at h
  exact congrArg (fun L => (Raw.of L r.val).obj) (r.lay.map_congr h)
end Obj
namespace Raw
variable (K)
public abbrev edge (a b : S) (X : Type) [Finite X] : Raw K S :=
  .of (.wire a b X) (wire X K)
@[simp]
lemma edge_ne (a b : S) (X : Type) [Finite X] [Nonempty X] : (edge K a b X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
  simp [wire] at g
variable (a b : S) [Finite X]
lemma map_edge (f : S → S') : (edge K a b X).map f = edge K (f a) (f b) X := by
  refine congrArg (fun L => of L (wire X K))
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]
lemma edge_equiv [Finite Y] (e : X ≃ Y) :
    (edge K a b X).obj = (edge K a b Y).obj := by
  refine obj_eq.mpr (.inl ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩, ?_⟩)
  intro p
  change wire X K p = wire Y K (e p.1, e p.2)
  simp [wire]
lemma edge_pow (n : ℕ) :
    (edge K a b X).obj ^ n = (edge K a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X K (p i) = wire _ K (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]
variable [Finite I]
public abbrev label (f : I → S) (X : Type) [Finite X] : Raw K S :=
  .of (.shared f X) (shared I X K)
@[simp] lemma label_ne (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    (label K f X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (fun _ => Classical.arbitrary X)
  simp [shared] at g
lemma map_label (g : S → S') (f : I → S) :
    (label K f X).map g = label K (g ∘ f) X := by
  refine congrArg (fun L => of L (shared I X K))
    (show (Layout.shared f X).map g = .shared (g ∘ f) X from ?_)
  simp [Layout.shared]
lemma label_pow (f : I → S) (n : ℕ) :
    (label K f X).obj ^ n = (label K f (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.piComm (fun _ _ => X),
    fun _ _ _ h i g => funext (fun j => h j i g), ?_⟩
  intro p
  change ∏ j, shared I X K (p j) = shared I _ K (fun i j => p j i)
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr (forall_comm.trans (forall_congr' fun _ => forall_comm)) rfl rfl
end Raw
variable {L : Type} [Field L]
public abbrev Raw.base (f : K →+* L) (r : Raw K S) : Raw L S :=
  .of r.lay (fun i => f (r.val i))
lemma Raw.base_obj_zero (f : K →+* L) : (r.base f).obj = 0 ↔ r.obj = 0 := by
  rw [obj_zero,obj_zero,funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  change f (r.val i) = 0 ↔ r.val i = 0
  constructor
  · exact fun h => of_not_not fun g => ((isUnit_iff_ne_zero.mpr g).map f).ne_zero h
  · rintro h; rw [h,map_zero]
public def Obj.base (f : K →+* L) : Obj K S →*₀ Obj L S where
  toFun := Quotient.lift (fun r => (r.base f).obj) (by
    intro r s h
    rcases h with ⟨e,a,h⟩ | ⟨z,z'⟩
    · exact Raw.obj_eq.mpr (.inl ⟨e,a,fun i => congrArg f (h i)⟩)
    · exact ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z)).trans
        ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z')).symm)
  map_zero' := (Raw.base_obj_zero (r := .zero K S) f).mpr rfl
  map_one' := show ((Raw.one K S).base f).obj = (Raw.one L S).obj from
    congrArg (fun t => (Raw.of (.subsingle S Unit) t).obj) (funext fun _ => map_one f)
  map_mul' x y := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    exact congrArg (fun t => (Raw.of (r.lay.prod s.lay) t).obj)
      (funext fun i => map_mul f (r.val i.1) (s.val i.2))
@[simp] lemma Raw.base_obj (f : K →+* L) : (r.base f).obj = Obj.base f r.obj := rfl
lemma Obj.Res.base {x y : Obj K S} (h : x.Res y) (f : K →+* L) :
    (Obj.base f x).Res (Obj.base f y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.base_obj, ← Raw.base_obj, Obj.res_obj]
  exact (Obj.res_obj.mp h).hom f
@[simp]
lemma Obj.base_eq_zero (f : K →+* L) (x : Obj K S) : base f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact Raw.base_obj_zero f
lemma Obj.map_base (g : S → S') (f : K →+* L) (x : Obj K S) :
    map g (base f x) = base f (map g x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Defs ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
public abbrev Distance (I : Type) := I → I → ℝ
variable {I J : Type}
public def Distance.pull (d : Distance J) (f : I → J) : Distance I := fun x y => d (f x) (f y)
public structure IsPseudo (d : Distance I) : Prop where
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
public abbrev IsPseudo.space {d : Distance I} (h : IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle
theorem isPseudo_dist (I : Type) [PseudoMetricSpace I] : IsPseudo (dist : Distance I) :=
  ⟨dist_self, dist_comm, dist_triangle⟩
public def NonTree (d : Distance I) : Prop :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e
public def Between (d : Distance I) (a b z : I) (t : ℝ) : Prop :=
  d a z = t * d a b ∧ d z b = (1-t) * d a b
public structure WireLaws (d : Distance I) : Prop extends IsPseudo d where
  convex : ∀ a b z a' b' z', ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Between d a b z t → Between d a' b' z' t →
    d z z' ≤ (1-t) * d a a' + t * d b b'
  crossing : ∀ x y z w, ∀ t u δ : ℝ,
    0 < t → 0 < u → -(t^2+u^2) < δ → δ < t^2+u^2 → ∀ p p' m m',
    t * d x y + u * d z w ≤
    max
      (t * (d x p + d y p') + u * (d z p + d w p') + Real.sqrt (t^2+u^2+δ) * d p p')
      (t * (d x m + d y m') + u * (d w m + d z m') + Real.sqrt (t^2+u^2-δ) * d m m')
public structure Family where
  good : ∀ {I : Type} [Fintype I] [Nonempty I], Distance I → Prop
  closed : ∀ (I : Type) [Fintype I] [Nonempty I], IsClosed {d : Distance I | good d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J}, good d → ∀ f : I → J, good (d.pull f)
  smul : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ s : ℝ, 0 < s → good (s • d)
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), good d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t
  laws : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d → WireLaws d
public structure Constraint (F : Family) (A : Type) where
  holds : ∀ {I : Type} [Fintype I] [Nonempty I], (A → I) → Distance I → Prop
  closed : ∀ {I : Type} [Fintype I] [Nonempty I] (i : A → I), IsClosed {d | holds i d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J} (f : I → J) (i : A → I), holds (f ∘ i) d → holds i (d.pull f)
  good : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → F.good d
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), holds (some ∘ i) d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t
public class MetricResults : Prop where
  extend (F : Family) {A : Type} (C : Constraint F A)
    {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance I} {i : A → I} (h : C.holds i d)
    (f : I → J) (hf : Function.Injective f)
    (p : J → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ a b, d a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ d' : Distance J, C.holds (f ∘ i) d' ∧ d'.pull f = d ∧
      ∀ a b, d' a b ≤ s * dist (p a) (p b)
  plane (F : Family) {I : Type} [Fintype I] [Nonempty I] {d : Distance I}
    (hd : F.good d) (hnt : NonTree d) {J : Type} [Fintype J] [Nonempty J]
    (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y))
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K S S' S'' I X Y : Type} [Field K]
open Filter Topology
open scoped Pointwise
public def ShortEntry (c : ℝ) (x : K) : Prop :=
  NumberField K → IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 2 ^ c
public def Tests (A : Set (Obj K S)) (c b : ℝ)
    [Fintype X] (L : Layout S X) (t : X → K) : Prop :=
  ∃ W : Finset (X → K), (W.card : ℝ) ≤ 2 ^ b ∧
    (∀ w ∈ W, (Raw.of L w).obj ∈ A) ∧
    ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0
public def DualBound (A : Set (Obj K S)) (c b : ℝ) (x : Obj K S) : Prop :=
  ∀ (X) [Fintype X] (L : Layout S X) (t : X → K),
    (Raw.of L t).obj = x → Tests A c b L t
public abbrev Alpha (K S : Type) [Field K] := Set (ℕ × Obj K S)
public def Words (A : Alpha K S) (n : ℕ) : Set (Obj K S) :=
  {x | ∃ (I : Type) (_ : Fintype I) (l : I → ℕ) (w : I → Obj K S),
    (∀ i, 0 < l i) ∧ (∀ i, (l i, w i) ∈ A) ∧ ∑ i, l i = n ∧ ∏ i, w i = x}
public def Packets (U : Set (Obj K S)) : Alpha K S :=
  {p | ∃ y ∈ U ^ p.1, y.Res p.2}
public def AsymptoticSpan (x : Obj K S) (U : Set (Obj K S)) : Prop :=
  ∀ c : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ A : Alpha K S, A.Finite ∧ A ⊆ Packets U ∧
      ∀ᶠ n in atTop, DualBound (Words A n) (c*n) (ε*n) (x^n)
public def AsymptoticOrder (U V : Set (Obj K S)) : Prop :=
  ∀ (T) [Finite T] [Nonempty T] (f : S → T) (m : ℕ) x,
    x ∈ (Obj.map f '' U)^m → ∀ s z : Obj K T, (s * x).Res z →
    AsymptoticSpan z ({s} * (Obj.map f '' V)^m)
public def Live (U : Set (Obj K S)) := ∃ x ∈ U, x ≠ 0
public structure IsPrice (p : Obj K S → ℝ) : Prop where
  zero : p 0 = 0
  nonneg (x) : 0 ≤ p x
  mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y
  res {x y} : x.Res y → p y ≤ p x
  tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y
public def Price (K S : Type) [Field K] := {p : Obj K S → ℝ // IsPrice p}
public instance : CoeFun (Price K S) fun _ => Obj K S → ℝ := ⟨Subtype.val⟩
public instance : TopologicalSpace (Price K S) := by unfold Price; infer_instance
namespace Price
variable (p : Price K S)
lemma ext {p q : Price K S} (h : ∀ x, p x = q x) : p = q := Subtype.ext (funext h)
lemma spec : IsPrice (p : Obj K S → ℝ) := p.2
@[simp] lemma zero : p 0 = 0 := p.spec.zero
lemma nonneg (x) : 0 ≤ p x := p.spec.nonneg x
lemma mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y := p.spec.mul
lemma res {x y} : x.Res y → p y ≤ p x := p.spec.res
lemma tx {x V} : V.Finite → Live V → AsymptoticOrder {x} V → ∃ y ∈ V, p x ≤ p y := p.spec.tx
@[simp] lemma one : p 1 = 0 := by
  have := p.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rwa [one_mul, eq_comm, add_eq_left] at this
lemma mul_le (x y) : p (x*y) ≤ p x + p y := by
  by_cases hx : x = 0
  · simpa [hx] using p.nonneg y
  by_cases hy : y = 0
  · simpa [hy] using p.nonneg x
  exact (p.mul hx hy).le
@[simp] lemma pow (x) (n : ℕ) : p (x^n) = n * p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, p.mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]
lemma prod {J : Type*} (s : Finset J) (f : J → Obj K S) (h : ∀ i ∈ s, f i ≠ 0) :
    p (∏ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      p.mul h.1 (Finset.prod_ne_zero_iff.mpr h.2), ih h.2]
lemma prod_le {J : Type*} (s : Finset J) (f : J → Obj K S) :
    p (∏ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  by_cases h : ∏ i ∈ s, f i = 0
  · rw [h,p.zero]
    exact Finset.sum_nonneg fun _ _ => p.nonneg _
  exact (p.prod _ _ (Finset.prod_ne_zero_iff.mp h)).le
public def d (a b : S) := p (Raw.edge K a b (Fin 2)).obj
public def width [Finite I] (g : I → S) := p (Raw.label K g (Fin 2)).obj
public def ρ (x : Obj K S) : ℝ := if x = 0 then 0 else 2 ^ p x
lemma nonneg_ρ (x) : 0 ≤ p.ρ x := by unfold ρ; split <;> positivity
@[simp] lemma ρ_zero : p.ρ 0 = 0 := by simp [ρ]
lemma ρ_of {x} (h : x ≠ 0) : p.ρ x = 2 ^ p x := if_neg h
lemma pos_ρ {x} (h : x ≠ 0) : 0 < p.ρ x := by rw [p.ρ_of h]; positivity
@[simp] lemma ρ_mul (x y) : p.ρ (x*y) = p.ρ x * p.ρ y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [p.ρ_of (mul_ne_zero hx hy), p.ρ_of hx, p.ρ_of hy, p.mul hx hy,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
lemma ρ_res {x y} (h : x.Res y) : p.ρ y ≤ p.ρ x := by
  by_cases hy : y = 0
  · simpa [hy] using p.nonneg_ρ x
  rw [p.ρ_of hy, p.ρ_of (h.ne hy)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (p.res h)
@[simp] lemma ρ_one : p.ρ 1 = 1 := by simp [ρ]
lemma ρ_prod {J : Type*} (s : Finset J) (f : J → Obj K S) :
    p.ρ (∏ i ∈ s, f i) = ∏ i ∈ s, p.ρ (f i) :=
  map_prod (⟨⟨p.ρ,p.ρ_one⟩,p.ρ_mul⟩ : Obj K S →* ℝ) _ _
end Price
lemma AsymptoticOrder.map {U V : Set (Obj K S)} (h : AsymptoticOrder U V) (f : S → S') :
    AsymptoticOrder (Obj.map f '' U) (Obj.map f '' V) := by
  intro T _ _ g m
  rw [Set.image_image, Set.image_image]
  have eq : _ := funext (Obj.map_map (K := K) f g)
  simp_rw [eq]
  exact h T _ m
lemma Live.map {U : Set (Obj K S)} (h : Live U) (f : S → S') : Live (Obj.map f '' U) :=
  let ⟨x,hx,z⟩ := h
  ⟨Obj.map f x, ⟨_,hx,rfl⟩, by simpa using z⟩
public def Price.pull (p : Price K S') (f : S → S') : Price K S :=
  ⟨fun x => p (Obj.map f x), {
    zero := by simp
    nonneg := fun _ => p.nonneg _
    mul := by
      intro x y hx hy
      rw [map_mul]
      exact p.mul (by simpa using hx) (by simpa using hy)
    res := fun h => p.res (h.map _)
    tx := by
      intro x V hf hl h
      obtain ⟨_, ⟨y,hy,rfl⟩,g⟩ := p.tx (hf.image _) (hl.map f)
        (x := Obj.map f x) (by simpa using h.map f)
      exact ⟨_,hy,g⟩
  }⟩
@[simp] lemma Price.pull_apply (p : Price K S') (f : S → S') (x) :
    p.pull f x = p (Obj.map f x) := rfl
lemma Price.pull_comp (p : Price K S'') (f : S → S') (g : S' → S'') :
    p.pull (g ∘ f) = (p.pull g).pull f := by
  exact Subtype.ext (funext fun x => by simp [Obj.map_map])
namespace Price
variable (p : Price K S)
@[simp] lemma d_pull (f : S' → S) (a b) : (p.pull f).d a b = p.d (f a) (f b) := by
  simp only [d,pull_apply]
  rw [← Raw.map_obj,Raw.map_edge]
@[simp] lemma width_pull [Finite I] (f : S' → S) (g : I → S') :
    (p.pull f).width g = p.width (f ∘ g) := by
  simp only [width,pull_apply]
  rw [← Raw.map_obj,Raw.map_label]
public def scale (c : ℝ) (h : 0 ≤ c) : Price K S :=
  ⟨fun x => c * p x, {
    zero := by simp
    nonneg := fun _ => mul_nonneg h (p.nonneg _)
    mul := by intro x y hx hy; rw [p.mul hx hy, mul_add]
    res := fun g => mul_le_mul_of_nonneg_left (p.res g) h
    tx := by
      intro x V hf hl t
      obtain ⟨y,hy,g⟩ := p.tx hf hl t
      exact ⟨_,hy,mul_le_mul_of_nonneg_left g h⟩
  }⟩
@[simp] lemma scale_apply (c h x) : p.scale c h x = c * p x := rfl
@[simp] lemma d_scale (c h a b) : (p.scale c h).d a b = c * p.d a b := rfl
@[simp] lemma width_scale [Finite I] (c h) (g : I → S) :
    (p.scale c h).width g = c * p.width g := rfl
public instance : Zero (Price K S) := ⟨⟨fun _ => 0, {
  zero := rfl
  nonneg := fun _ => le_rfl
  mul := by intros; simp
  res := fun _ => le_rfl
  tx := by
    rintro x V _ ⟨y,h,_⟩ _
    exact ⟨y,h,le_rfl⟩
}⟩⟩
@[simp] lemma zero_apply (x) : (0 : Price K S) x = 0 := rfl
public instance : Nonempty (Price K S) := ⟨0⟩
lemma continuous_val : Continuous (fun p : Price K S => (p : Obj K S → ℝ)) :=
  continuous_subtype_val
lemma continuous_eval (x) : Continuous (fun p : Price K S => p x) :=
  (continuous_apply x).comp continuous_val
lemma continuous_of {A : Type*} [TopologicalSpace A] {f : A → Price K S}
    (h : ∀ x, Continuous (fun a => f a x)) : Continuous f :=
  IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi h)
lemma continuous_pull (f : S → S') : Continuous (fun p : Price K S' => p.pull f) :=
  continuous_of (fun _ => continuous_eval _)
lemma continuous_d (a b : S) : Continuous (fun p : Price K S => p.d a b) :=
  continuous_eval _
public instance : T2Space (Price K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsPrice p})
lemma closed : IsClosed {p : Obj K S → ℝ | IsPrice p} := by
  rw [← closure_subset_iff_isClosed]
  intro q h
  let D := {p : Obj K S → ℝ | IsPrice p}
  have aux (E : Set _) (hc : IsClosed E) (hs : D ⊆ E) : q ∈ E :=
    closure_minimal hs hc h
  have e (x) : Continuous (fun p : Obj K S → ℝ => p x) := continuous_apply x
  exact {
    zero := aux {p | p 0 = 0} (isClosed_eq (continuous_apply _) continuous_const)
      (fun _ g => g.zero)
    nonneg := fun x =>
      aux {p | 0 ≤ p x} (isClosed_le continuous_const (continuous_apply _))
        (fun _ g => g.nonneg _)
    mul := fun {x y} hx hy =>
      aux {p | p (x*y) = p x + p y}
        (isClosed_eq (continuous_apply _) ((e x).add (e y)))
        (fun _ g => g.mul hx hy)
    res := fun {x y} hxy =>
      aux {p | p y ≤ p x}
        (isClosed_le (continuous_apply _) (continuous_apply _)) (fun _ g => g.res hxy)
    tx := fun {x V} hf hl t =>
      aux {p | ∃ y ∈ V, p x ≤ p y} (by
        have eq : {p : Obj K S → ℝ | ∃ y ∈ V, p x ≤ p y} =
            ⋃ y ∈ V, {p | p x ≤ p y} := by ext; simp
        rw [eq]
        exact hf.isClosed_biUnion fun y _ => isClosed_le (e x) (e y))
        (fun _ g => g.tx hf hl t)
  }
lemma compact_of (E : Set (Price K S)) (he : IsClosed E)
    (hb : ∀ x, ∃ M, ∀ p ∈ E, p x ≤ M) : IsCompact E := by
  choose M h using hb
  have emb : IsClosedEmbedding (fun p : Price K S => (p : Obj K S → ℝ)) :=
    closed.isClosedEmbedding_subtypeVal
  rw [emb.isEmbedding.isCompact_iff]
  refine (isCompact_univ_pi (fun x => isCompact_Icc (a := 0) (b := M x))).of_isClosed_subset
    (emb.isClosedMap _ he) ?_
  rintro _ ⟨p,hp,rfl⟩ x _
  exact ⟨p.nonneg _, h x _ hp⟩
end Price
public class Laws : Prop where
  splice {K S : Type} [Field K] (x : Obj K S) (V : Set (Obj K S)) (hl : Live V)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V
  compare {K S : Type} [Field K] [Finite S] [Nonempty S]
    (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V
  wirelaws {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    WireGeometry.WireLaws p.d
  stretch {K S T : Type} [Field K]
    [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)
  plane (K : Type) [Field K] [NumberField K] : ∃ p : Price K Plane, p.d = dist
  compact {K S : Type} [Field K] (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}
  lift {K S : Type} [Field K] (σ : K →+* ℂ) (p : Price K S) :
    ∃ q : Price ℂ S, ∀ x, q (Obj.base σ x) = p x
  profile (p : Price ℂ Plane) :
    ∃ v : Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj
  summation {K S : Type} [Field K] (p : Price K S)
    {X I J : Type} [Finite X] [Finite I] [Fintype J] [Nonempty J]
    (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J
  wire {K S : Type} [Field K] (p : Price K S)
    (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p (Raw.edge K a b X).obj = p.d a b * bits X
  label {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S)
    (X : Type) [Finite X] [Nonempty X] :
    p (Raw.label K g X).obj = p.width g * bits X
  width_mono {K S : Type} [Field K] (p : Price K S)
    {I J : Type} [Finite I] [Finite J] (f : I → S) (g : J → S)
    (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g
  d_width {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Finite I] (g : I → S) (i j : I) :
    p.d (g i) (g j) ≤ p.width g
  width_star {K S : Type} [Field K] (p : Price K S)
    {I : Type} [Fintype I] (g : I → S) (a : S) :
    p.width g ≤ ∑ i, p.d a (g i)
  cost {K S : Type} [Field K] (p : Price K S)
    (r : Raw K S) {I : Type} [Finite I] (g : I → S) (h : r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g * bits r.X
  colocate {K S T : Type} [Field K] (p : Price K T)
    (x : Obj K S) (a : T) : p (Obj.map (fun _ => a) x) = 0
  move {K S T : Type} [Field K] (p : Price K T)
    (r : Raw K S) (s : Finset S) (hs : r.lay.supp ⊆ s) (f g : S → T) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X
variable [Laws]
lemma compare_one [Finite S] [Nonempty S]
    (x y : Obj K S) (hne : x ≠ 0) (hne' : y ≠ 0)
    (h : ∀ p : Price K S, p x ≤ p y) :
    AsymptoticOrder {x} {y} :=
  Laws.compare _ _ (Set.finite_singleton _) ⟨_,rfl,hne⟩ (Set.finite_singleton _) ⟨_,rfl,hne'⟩
    (by rintro p _ rfl; exact ⟨_,rfl,h p⟩)
lemma buy_of_prices [Finite S] [Nonempty S] (x : Obj K S)
    (V : Set (Obj K S)) (hV : V.Finite) (hl : Live V)
    (h : ∀ p : Price K S, ∃ y ∈ V, p x ≤ p y) :
    AsymptoticSpan x V := by
  have t := Laws.compare ({x,1} : Set (Obj K S)) V
    ((Set.finite_singleton _).insert _) ⟨1,by simp,one_ne_zero⟩ hV hl
    (by
      rintro p _ (rfl | rfl)
      · exact h p
      · obtain ⟨y,hy,_⟩ := hl
        exact ⟨y,hy,p.one.le.trans (p.nonneg y)⟩)
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  specialize t S id 1 x
  rw [e, Set.image_id, pow_one] at t
  specialize t (by simp) 1 x (by rw [one_mul]; exact .refl _)
  simpa using t
omit [Laws] in
lemma Price.mono_context (p : Price K S)
    (x y : Obj K S) (hy : y ≠ 0)
    (h : ∀ {T} [Finite T] [Nonempty T] (f : S → T) (m : ℕ) (s z : Obj K T),
      (s * Obj.map f x ^ m).Res z → AsymptoticSpan z {s * Obj.map f y ^ m}) :
    p x ≤ p y := by
  have t : AsymptoticOrder {x} {y} := by
    intro T _ _ f m
    rw [Set.image_singleton, Set.image_singleton, Set.singleton_pow, Set.singleton_pow]
    rintro _ rfl s z g
    rw [Set.singleton_mul_singleton]
    exact h _ _ _ _ g
  obtain ⟨_,rfl,b⟩ := p.tx (Set.finite_singleton _) ⟨_,rfl,hy⟩ t
  exact b
namespace Price
variable (p : Price K S)
omit [Laws] in
lemma d_nonneg (a b) : 0 ≤ p.d a b := p.nonneg _
omit [Laws] in
lemma width_nonneg [Finite I] (g : I → S) : 0 ≤ p.width g := p.nonneg _
lemma add_le [Finite X] (L : Layout S X) (t u : X → K)
    {I} [Finite I] (g : I → S) (h : L.supp ⊆ Set.range g) :
    p (Raw.of L (t + u)).obj ≤ max (p (Raw.of L t).obj) (p (Raw.of L u).obj) + p.width g := by
  obtain ⟨j,b⟩ := Laws.summation p L (fun b : Bool => if b then t else u) g h
  have e : bits Bool = 1 := by norm_num [bits]
  rw [e,mul_one] at b
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at b
  apply b.trans
  split
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _
end Price
lemma obj_motion [Fintype S] (x : Obj K S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T} (p : Price K T) (f g : S → T),
      p (Obj.map f x) ≤ p (Obj.map g x) + (∑ i, p.d (f i) (g i)) * C := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨bits r.X, bits_nonneg _, fun p => Laws.move _ r _ (by simp)⟩
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.Cube.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube
open Tensor
open TensorPrice
open Filter Topology
open scoped Classical BigOperators
variable {K S : Type} [Field K]
public structure Outline (H : Price K Plane) where
  B : Type
  [fintype : Fintype B]
  [nonempty : Nonempty B]
  b : B → Plane
  unit : ∃ i j, dist (b i) (b j) = 1
  U : Set (Price K B)
  nhds : U ∈ 𝓝 (H.pull b)
  β : ℝ
  nonneg : 0 ≤ β
  C : ℕ
public instance inst_OAI_NumberTheory_Transcendence_Schanuel_Cube_Outline_fintype_0 : {K : Type} → [inst : Field K] → {H : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K OAI.NumberTheory.Transcendence.Tensor.Plane} → (self : OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline H) → Fintype self.B := @OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.fintype
public instance inst_OAI_NumberTheory_Transcendence_Schanuel_Cube_Outline_nonempty_1 : ∀ {K : Type} [inst : Field K] {H : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K OAI.NumberTheory.Transcendence.Tensor.Plane} (self : OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline H), Nonempty self.B := @OAI.NumberTheory.Transcendence.Schanuel.Cube.Outline.nonempty
public structure Device (K S B : Type) [Field K] where
  N : ℕ
  J : ℕ
  Npos : 0 < N
  Jpos : 0 < J
  Tile : Type
  [tiles : Fintype Tile]
  card : Fintype.card Tile = N*J
  X : Type
  [hidden : Fintype X]
  tile : Tile → S → X
  scaffold : Raw K (B ⊕ X)
  live : scaffold.obj ≠ 0
  indicator : ∀ x, scaffold.val x = 0 ∨ scaffold.val x = 1
public instance inst_OAI_NumberTheory_Transcendence_Schanuel_Cube_Device_tiles_0 : {K S B : Type} → [inst : Field K] → (self : OAI.NumberTheory.Transcendence.Schanuel.Cube.Device K S B) → Fintype self.Tile := @OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.tiles
public instance inst_OAI_NumberTheory_Transcendence_Schanuel_Cube_Device_hidden_1 : {K S B : Type} → [inst : Field K] → (self : OAI.NumberTheory.Transcendence.Schanuel.Cube.Device K S B) → Fintype self.X := @OAI.NumberTheory.Transcendence.Schanuel.Cube.Device.hidden
public def Device.place {B : Type} (d : Device K S B) (i : d.Tile) :
    Obj K S →*₀ Obj K (B ⊕ d.X) :=
  Obj.map (Sum.inr ∘ d.tile i)
public structure Good {H : Price K Plane} (w : Outline H) (s : S → Plane) (T : Obj K S)
    (L : Finset (Obj K S)) (d : Device K S w.B) : Prop where
  sparse : (Function.support d.scaffold.val).ncard ≤ 2 ^ (w.C * d.J)
  lower (q : Price K (w.B ⊕ d.X)) : q.pull Sum.inl ∈ w.U →
    d.J * (w.β + H.pull s T - 1) ≤
      q d.scaffold.obj + ∑ i, q (d.place i T)
  upper {B' : Type} [Finite B'] (f : w.B → B') (p : Price K B') : p.pull f ∈ w.U →
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ d.J * (w.β + 1) ∧
      ∃ e : d.Tile → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ (d.N:ℝ)*d.J ∧
        ∀ i, ∀ W ∈ L, d.N * q (d.place i W) ≤ H.pull s W + e i
  rough {B' : Type} (f : w.B → B') (p : Price K B') :
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ (w.C:ℝ)*d.J*p.width f ∧
        ∀ i W, q (d.place i W) = 0
public def Square (H : Price K Plane) : Prop :=
  ∀ {S : Type} [Finite S] [Nonempty S] (s : S → Plane)
    (T : Obj K S) (L : Finset (Obj K S)),
    ∃ w : Outline H, ∀ t : ℕ, ∃ d : Device K S w.B, t ≤ d.N ∧ Good w s T L d
public def Amplification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ),
    ∃ H : Price K Plane, H.d = dist ∧ Square H ∧
      ∃ v : Flat.Profile, v.Tight ∧ PeriodRelations.Score.Conic v ∧
        ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → K),
          v.ρ L (σ ∘ T) = H.ρ (Raw.of L T).obj
end OAI.NumberTheory.Transcendence.Schanuel.Cube
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Sector ===
section
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
public def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y
public def IsGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ, IsSegment γ x y
end
section
open Set
variable {X : Type*} [MetricSpace X]
public def SectorFraction (a b z : X) (t : ℝ) : Prop :=
  dist a z = t * dist a b ∧ dist z b = (1-t) * dist a b
public def SectorBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b a' b' z w : X, ∀ t ∈ Icc (0 : ℝ) 1,
    SectorFraction a b z t → SectorFraction a' b' w t →
    dist z w ≤ (1-t) * dist a a' + t * dist b b'
public noncomputable def sectorSegment (g : IsGeodesic X) (a b : X) : ℝ → X := (g a b).choose
theorem sectorSegment_fraction (g : IsGeodesic X) (a b : X) {t : ℝ} (ht : t ∈ Icc 0 1) :
    SectorFraction a b (sectorSegment g a b t) t := by
  have h : IsSegment (sectorSegment g a b) a b := (g a b).choose_spec
  constructor
  · calc
      dist a _ = dist (sectorSegment g a b 0) (sectorSegment g a b t) := by rw [h.1]
      _ = _ := by simpa [abs_of_nonneg ht.1] using h.2.2 0 (by norm_num) t ht
  · calc
      dist _ b = dist (sectorSegment g a b t) (sectorSegment g a b 1) := by rw [h.2.1]
      _ = _ := by simpa [abs_of_nonpos (sub_nonpos.mpr ht.2)] using h.2.2 t ht 1 (by norm_num)
theorem SectorBusemann.fraction_unique (hB : SectorBusemann X) {a b z w : X} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hz : SectorFraction a b z t) (hw : SectorFraction a b w t) :
    z = w := by
  exact dist_le_zero.mp (by simpa using hB a b a b z w t ht hz hw)
public def sectorDomain (D : Set ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ D}
private theorem sectorRatio_mem {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    v / (u+v) ∈ Icc 0 1 := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · simp [← h]
  exact ⟨div_nonneg hv h.le, (div_le_one h).mpr (by linarith)⟩
public noncomputable def sectorMap (g : IsGeodesic X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  sectorSegment g (a (p.1+p.2)) (b (p.1+p.2)) (p.2/(p.1+p.2))
theorem sectorMap_boundary_dist (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c : ℝ}
    (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r) {p : ℝ × ℝ} (hp : p ∈ sectorDomain D) :
    dist (a (p.1+p.2)) (sectorMap g a b p) = c*p.2 ∧
    dist (sectorMap g a b p) (b (p.1+p.2)) = c*p.1 := by
  obtain ⟨hu, hv, hD⟩ := hp
  obtain ⟨ha, hb⟩ := sectorSegment_fraction g (a (p.1+p.2)) (b (p.1+p.2))
    (sectorRatio_mem hu hv)
  change dist _ (sectorMap g a b p) = _ at ha
  change dist (sectorMap g a b p) _ = _ at hb
  rw [hsep _ hD] at ha hb
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · have hu0 : p.1 = 0 := by linarith
    have hv0 : p.2 = 0 := by linarith
    simpa [hu0, hv0] using And.intro ha hb
  · constructor
    · rw [ha]
      field_simp
    · rw [hb]
      field_simp
      ring
private theorem radial_fraction {a : ℝ → X} {D : Set ℝ} {A : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    {r s t : ℝ} (hr : r ∈ D) (hs : s ∈ D) (ht : t ∈ Icc 0 1)
    (hi : (1-t)*r+t*s ∈ D) :
    SectorFraction (a r) (a s) (a ((1-t)*r+t*s)) t := by
  constructor
  · rw [ha _ hr _ hi, ha _ hr _ hs, show r-((1-t)*r+t*s) = t*(r-s) by ring,
      abs_mul, abs_of_nonneg ht.1]
    ring
  · rw [ha _ hi _ hs, ha _ hr _ hs, show (1-t)*r+t*s-s = (1-t)*(r-s) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring
theorem sectorMap_affine (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {D : Set ℝ} (hD : Convex ℝ D) {A B c : ℝ}
    (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ D, ∀ s ∈ D, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ D, dist (a r) (b r) = c*r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain D) (hq : q ∈ sectorDomain D)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    sectorMap g a b ((1-t) • p + t • q) =
      sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t := by
  let k := (1-t) • p + t • q
  let w := sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t
  have hw : SectorFraction (sectorMap g a b p) (sectorMap g a b q) w t :=
    sectorSegment_fraction g _ _ ht
  have hk₁ : k.1 = (1-t)*p.1+t*q.1 := rfl
  have hk₂ : k.2 = (1-t)*p.2+t*q.2 := rfl
  have hr : k.1+k.2 = (1-t)*(p.1+p.2)+t*(q.1+q.2) := by rw [hk₁, hk₂]; ring
  have ht' := sub_nonneg.mpr ht.2
  have hsum : (1-t)*(p.1+p.2)+t*(q.1+q.2) ∈ D :=
    hD hp.2.2 hq.2.2 ht' ht.1 (by ring)
  have hk : k ∈ sectorDomain D := ⟨add_nonneg (mul_nonneg ht' hp.1) (mul_nonneg ht.1 hq.1),
    add_nonneg (mul_nonneg ht' hp.2.1) (mul_nonneg ht.1 hq.2.1), hr ▸ hsum⟩
  have hp' := sectorMap_boundary_dist g hsep hp
  have hq' := sectorMap_boundary_dist g hsep hq
  have hleft := hB _ _ _ _ _ _ t ht (radial_fraction ha hp.2.2 hq.2.2 ht hsum) hw
  have hright := hB _ _ _ _ _ _ t ht hw (radial_fraction hb hp.2.2 hq.2.2 ht hsum)
  rw [←hr, hp'.1, hq'.1] at hleft
  rw [←hr, hp'.2, hq'.2] at hright
  rw [show (1-t)*(c*p.2)+t*(c*q.2) = c*k.2 by rw [hk₂]; ring] at hleft
  rw [show (1-t)*(c*p.1)+t*(c*q.1) = c*k.1 by rw [hk₁]; ring] at hright
  have htr := dist_triangle (a (k.1+k.2)) w (b (k.1+k.2))
  rw [hsep _ hk.2.2] at htr
  have hval := sectorMap_boundary_dist g hsep hk
  have hfra := sectorSegment_fraction g (a (k.1+k.2)) (b (k.1+k.2)) (sectorRatio_mem hk.1 hk.2.1)
  apply hB.fraction_unique (sectorRatio_mem hk.1 hk.2.1) hfra
  constructor
  · rw [←hfra.1]
    change dist _ w = dist _ (sectorMap g a b k)
    rw [hval.1]
    linarith only [hleft, hright, htr]
  · rw [←hfra.2]
    change dist w _ = dist (sectorMap g a b k) _
    rw [hval.2]
    linarith only [hleft, hright, htr]
theorem sectorMap_axes (g : IsGeodesic X) {a b : ℝ → X} {D : Set ℝ} {c r : ℝ}
    (hsep : ∀ s ∈ D, dist (a s) (b s) = c*s) (hr : 0 ≤ r) (hrD : r ∈ D) :
    sectorMap g a b (r,0) = a r ∧ sectorMap g a b (0,r) = b r := by
  have h₁ := (sectorMap_boundary_dist g hsep (p := (r,0)) ⟨hr, le_rfl, by simpa⟩).1
  have h₂ := (sectorMap_boundary_dist g hsep (p := (0,r)) ⟨le_rfl, hr, by simpa⟩).2
  constructor
  · exact (dist_eq_zero.mp (by simpa using h₁)).symm
  · exact dist_eq_zero.mp (by simpa using h₂)
end
section
open Set Filter
open scoped Topology
variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {C : Set E} (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q))
include hseg hcon
theorem convex_chord_dist_le {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s - r)) : dist (H p) (H q) ≤ c * dist (H r) (H s) := by
  let z (t : ℝ) := (1-t)⁻¹ • (p - t • r)
  have hcont : ContinuousAt z 0 := by dsimp [z]; fun_prop (disch := norm_num)
  have hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ C := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont (mem_interior_iff_mem_nhds.1 ?_)
    simpa [z] using hp
  have ht₁ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  have htc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc)
  have ht₀ : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hz,ht₁,htc,ht₀⟩ := (hz.and (ht₁.and (htc.and ht₀))).exists
  have hbase : (1-t) • z t + t • r = p := by
    simp [z, smul_smul, sub_ne_zero.mpr ht₁.ne']
  have htI : t / c ∈ Icc 0 1 := ⟨div_nonneg ht₀.le hc.le, (div_le_one hc).2 htc.le⟩
  have htq : (t / c) • (q - p) = t • (s - r) := by
    rw [he, smul_smul, div_mul_cancel₀ _ hc.ne']
  have hend : (1-t) • z t + t • s = (1 - t/c) • p + (t/c) • q := by
    calc
      (1-t) • z t + t • s = ((1-t) • z t + t • r) + t • (s-r) := by rw [smul_sub]; abel
      _ = p + (t / c) • (q - p) := by rw [hbase, htq]
      _ = _ := by rw [smul_sub, sub_smul, one_smul]; abel
  have h := hcon (z t) hz r hr s hs t ⟨ht₀.le,ht₁.le⟩
  rw [hbase, hend, hseg p (interior_subset hp) q hq _ htI] at h
  have h' := mul_le_mul_of_nonneg_left h hc.le
  rw [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h'
  apply le_of_mul_le_mul_left _ ht₀
  convert h' using 1
  ring
theorem convex_chord_dist_eq {p q r s : E} (hp : p ∈ interior C)
    (hq : q ∈ C) (hr : r ∈ interior C) (hs : s ∈ C) {c : ℝ} (hc : 0 < c)
    (he : q - p = c • (s-r)) : dist (H p) (H q) = c * dist (H r) (H s) := by
  refine le_antisymm (convex_chord_dist_le H hseg hcon hp hq (interior_subset hr) hs hc he) ?_
  have he' : s - r = c⁻¹ • (q-p) := by rw [he, inv_smul_smul₀ hc.ne']
  have h := convex_chord_dist_le H hseg hcon hr hs (interior_subset hp) hq (inv_pos.mpr hc) he'
  simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left h hc.le
end
section
open Filter Set
open scoped Topology
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]
theorem convex_chord_dist_boundary {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1-t) • p + t • q)) = t * dist (H p) (H q))
    (N : Seminorm ℝ E) (hN : ∀ p ∈ interior C, ∀ q ∈ interior C,
      dist (H p) (H q) = N (p-q)) :
    ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨o, ho⟩ := hI
  let chord (x : E) (t : ℝ) := (1-t) • x + t • o
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hzero : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim (x : E) (hx : x ∈ C) :
      Tendsto (fun t ↦ H (chord x t)) (𝓝[>] 0) (𝓝 (H x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h := hzero.mul_const (dist (H x) (H o))
    simp only [zero_mul] at h
    apply h.congr'
    filter_upwards [hsmall] with t ht
    exact (hseg x hx o (interior_subset ho) t ⟨ht.1.le, ht.2.le⟩).symm.trans (dist_comm _ _)
  have hint (x : E) (hx : x ∈ C) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      chord x t ∈ interior C :=
    hC.openSegment_self_interior_subset_interior hx ho
      ⟨1-t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  intro p hp q hq
  have hnorm := ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).mul_const (N (p-q))
  apply tendsto_nhds_unique ((hlim p hp).dist (hlim q hq))
  simp only [sub_zero, one_mul] at hnorm
  apply hnorm.congr'
  filter_upwards [hsmall] with t ht
  rw [hN _ (hint p hp t ht) _ (hint q hq t ht)]
  simp only [chord, add_sub_add_right_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2.le)]
end
section
open Filter Set Topology
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]
private theorem seminorm_of_interior_chords {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (H : E → X)
    (hchord : ∀ {p q r s : E}, p ∈ U → q ∈ U → r ∈ U → s ∈ U →
      ∀ {c : ℝ}, 0 < c → q - p = c • (s - r) → dist (H p) (H q) = c * dist (H r) (H s)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ U, ∀ q ∈ U, dist (H p) (H q) = N (p - q) := by
  classical
  obtain ⟨o, ho⟩ := hne
  have shrink (v : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, o + t • v ∈ U := by
    have hlim : Tendsto (fun t : ℝ ↦ o + t • v) (𝓝[>] 0) (𝓝 o) := by
      simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const v).const_add o
    exact hlim (hU.mem_nhds ho)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  choose k hk hkU using fun v ↦ (hpos.and (shrink v)).exists
  let f (v : E) := dist (H o) (H (o + k v • v)) / k v
  have rep {p q : E} (hp : p ∈ U) (hq : q ∈ U) {c : ℝ} (hc : 0 < c) (v : E)
      (he : q - p = c • v) : dist (H p) (H q) = c * f v := by
    calc
      _ = (c / k v) * dist (H o) (H (o + k v • v)) := by
        apply hchord hp hq ho (hkU v) (div_pos hc (hk v))
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hk v).ne', he]
      _ = _ := by dsimp [f]; ring
  have fzero : f 0 = 0 := by simp [f]
  have fneg (v : E) : f (-v) = f v := by
    have h := rep (hkU v) ho (hk v) (-v) (by simp)
    rw [dist_comm, rep ho (hkU v) (hk v) v (by simp)] at h
    exact (mul_left_cancel₀ (hk v).ne' h).symm
  have fpos (a : ℝ) (ha : 0 < a) (v : E) : f (a • v) = a * f v := by
    let t := k (a • v)
    have ht : 0 < t := hk _
    have h : o + t • (a • v) ∈ U := hkU _
    have hd := rep ho h ht (a • v) (by simp)
    rw [rep ho h (mul_pos ht ha) v (by rw [add_sub_cancel_left, smul_smul]), mul_assoc] at hd
    exact (mul_left_cancel₀ ht.ne' hd).symm
  have fadd (v w : E) : f (v + w) ≤ f v + f w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((shrink v).and (shrink (v+w)))).exists
    have hd := dist_triangle (H o) (H (o+t • v)) (H (o+t • (v+w)))
    rw [rep ho hvw ht (v+w) (by simp), rep ho hv ht v (by simp),
      rep hv hvw ht w (by simp [smul_add]), ← mul_add] at hd
    exact le_of_mul_le_mul_left hd ht
  refine ⟨Seminorm.of f fadd (fun a v ↦ ?_), fun p hp q hq ↦ ?_⟩
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · have h := fpos (-a) (neg_pos.mpr ha) v
      rw [neg_smul, fneg] at h
      simpa [Real.norm_eq_abs, abs_of_neg ha] using h
    · simp [fzero]
    · rw [Real.norm_of_nonneg ha.le, fpos a ha]
  · change dist (H p) (H q) = f (p-q)
    rw [dist_comm]
    simpa using rep hq hp zero_lt_one (p-q) (by simp)
theorem convex_seminorm_of_affine {C : Set E} (hC : Convex ℝ C)
    (hI : (interior C).Nonempty) (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ, t ∈ Icc 0 1 →
      dist (H ((1-t) • z + t • p)) (H ((1-t) • z + t • q)) ≤ t * dist (H p) (H q)) :
    ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p-q) := by
  obtain ⟨N, hN⟩ := seminorm_of_interior_chords isOpen_interior hI H
    (fun {_ _ _ _} hp hq hr hs {_} hc he ↦ convex_chord_dist_eq H hseg hcon hp (interior_subset hq)
      hr (interior_subset hs) hc he)
  exact ⟨N, convex_chord_dist_boundary hC hI H hseg N hN⟩
end
section
open Set
theorem convex_sectorDomain {D : Set ℝ} (hD : Convex ℝ D) : Convex ℝ (sectorDomain D) := by
  intro p hp q hq a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
  change (a*p.1+b*q.1)+(a*p.2+b*q.2) ∈ D
  rw [show (a*p.1+b*q.1)+(a*p.2+b*q.2) = a*(p.1+p.2)+b*(q.1+q.2) by ring]
  exact hD hp.2.2 hq.2.2 ha hb hab
theorem sectorDomain_Icc_interior_nonempty {R : ℝ} (hR : 0 < R) :
    (interior (sectorDomain (Icc 0 R))).Nonempty := by
  let U := Ioo 0 (R/2) ×ˢ Ioo 0 (R/2)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ sectorDomain (Icc 0 R) := by
    intro p hp
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hp
    exact ⟨hx.le, hy.le, add_nonneg hx.le hy.le, by linarith⟩
  refine ⟨(R/4,R/4), interior_maximal hsub hU ?_⟩
  have hquarter : R/4 ∈ Ioo 0 (R/2) := ⟨by linarith, by linarith⟩
  exact ⟨hquarter, hquarter⟩
variable {X : Type*} [MetricSpace X]
theorem sectorMap_triangle_seminorm (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {A B c R : ℝ} (hR : 0 < R)
    (ha : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ Icc 0 R, dist (a r) (b r) = c*r) :
    ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p ∈ sectorDomain (Icc 0 R), ∀ q ∈ sectorDomain (Icc 0 R),
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p-q) := by
  let H := sectorMap g a b
  have hfrac {p q : ℝ × ℝ} (hp : p ∈ sectorDomain (Icc 0 R))
      (hq : q ∈ sectorDomain (Icc 0 R)) {t : ℝ} (ht : t ∈ Icc 0 1) :
      SectorFraction (H p) (H q) (H ((1-t) • p + t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Icc _ _) ha hb hsep hp hq ht]
    exact sectorSegment_fraction g _ _ ht
  apply convex_seminorm_of_affine (convex_sectorDomain (convex_Icc _ _))
    (sectorDomain_Icc_interior_nonempty hR) H
  · exact fun _ hp _ hq _ ht ↦ (hfrac hp hq ht).1
  · intro z hz p hp q hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac hz hp ht) (hfrac hz hq ht)
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Realize ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Set OAI.NumberTheory.Transcendence.Shared.SpectralBooks
variable {I J : Type}
theorem IsPseudo.nonneg {d : Distance I} (h : IsPseudo d) (x y : I) : 0 ≤ d x y := by
  let := h.space
  exact @dist_nonneg I _ x y
theorem Distance.of_pull_eq {d : Distance J} {e : Distance I} {f : I → J}
    (h : d.pull f = e) (x y : I) : d (f x) (f y) = e x y :=
  congrFun (congrFun h x) y
theorem Distance.continuous_pull (f : I → J) :
    Continuous (fun d : Distance J => d.pull f) := by unfold pull; fun_prop
public def Local (F : Family) (d : Distance I) : Prop :=
  ∀ {J : Type} [Fintype J] [Nonempty J] (p : J → I), F.good (d.pull p)
variable {F : Family}
theorem Local.laws {d : Distance I} (h : Local F d) : WireLaws d where
  self x := (F.laws (h ![x])).self 0
  comm x y := (F.laws (h ![x, y])).comm 0 1
  triangle x y z := (F.laws (h ![x, y, z])).triangle 0 1 2
  convex a b z a' b' z' t ht hz hz' :=
    (F.laws (h ![a, b, z, a', b', z'])).convex 0 1 2 3 4 5 t ht hz hz'
  crossing x y z w t u δ ht hu hl hr p p' m m' :=
    (F.laws (h ![x, y, z, w, p, p', m, m'])).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
theorem Local.busemann [MetricSpace I] (h : Local F (dist : Distance I)) :
    SectorBusemann I :=
  fun _ _ _ _ _ _ => h.laws.convex _ _ _ _ _ _
theorem local_closed : IsClosed {d : Distance I | Local F d} := by
  simp only [Local, Set.ofPred_forall]
  exact isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun p => (F.closed J).preimage (Distance.continuous_pull p)
public inductive Term (I : Type) where
| leaf (i : I)
| mix (a b : Term I) (t : Icc (0 : ℝ) 1)
open Term
public def height : Term I → ℕ
| .leaf _ => 0
| .mix a b _ => max (height a) (height b) + 1
public structure Request (I : Type) where
  a : Term I
  b : Term I
  t : Icc (0 : ℝ) 1
public def Request.z (v : Request I) := mix v.a v.b v.t
theorem Request.lt (v : Request I) :
    height v.a < height v.z ∧ height v.b < height v.z := by
  simp only [z, height]; omega
public def req (v : Request I) : Set (Distance (Term I)) :=
  {d | Between d v.a v.b v.z v.t}
theorem req_closed (v : Request I) : IsClosed (req v) :=
  (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
variable [Fintype I] [Nonempty I]
theorem satisfy_finite {d : Distance I} (hd : F.good d) {M : ℝ} (hdM : ∀ x y, d x y ≤ M)
    (s : Finset (Request I)) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (e : Distance J) (f : Term I → J),
      F.good e ∧ (∀ x y, e x y ≤ M) ∧ e.pull (f ∘ leaf) = d ∧
      ∀ v ∈ s, e.pull f ∈ req v := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hne
    · let f : Term I → I
        | .leaf i => i
        | .mix .. => Classical.arbitrary _
      exact ⟨I, inferInstance, inferInstance, d, f, hd, hdM, rfl, by simp [he]⟩
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image (fun v => height v.z) hne
    obtain ⟨J, _, _, e, f, he, heM, hef, hi⟩ := ih _ (Finset.erase_ssubset hv)
    obtain ⟨e', he', hp, hz⟩ := F.insert he (f v.a) (f v.b) v.t v.t.property
    have hd' := Distance.of_pull_eq hp
    let f' (u : Term I) := if u = v.z then none else some (f u)
    refine ⟨Option J, inferInstance, inferInstance, e', f', he', ?_, ?_, ?_⟩
    · have h := F.laws he'
      have hh (x : J) : e' none (some x) ≤ M := by
        apply le_trans (h.convex _ _ _ (some x) (some x) _ _ v.t.property hz
          (by simp [Between, h.self]))
        rw [hd', hd']
        exact le_trans (add_le_add
          (mul_le_mul_of_nonneg_left (heM ..) (sub_nonneg.mpr v.t.property.2))
          (mul_le_mul_of_nonneg_left (heM ..) v.t.property.1)) (by linarith)
      rintro (_ | x) (_ | y)
      · simpa [h.self, (F.laws he).self] using heM (f v.a) (f v.a)
      · exact hh y
      · rw [h.comm]; exact hh x
      · rw [hd']; exact heM x y
    · rw [← hef]
      funext i j
      simp [Distance.pull, f', Request.z, hd']
    · intro w hw
      change Between e' (f' _) (f' _) (f' _) _
      have ha : w.a ≠ v.z := ne_of_apply_ne _ (lt_of_lt_of_le w.lt.1 (hmax w hw)).ne
      have hb : w.b ≠ v.z := ne_of_apply_ne _ (lt_of_lt_of_le w.lt.2 (hmax w hw)).ne
      by_cases hwv : w = v
      · subst w
        simpa [f', ha, hb] using hz
      · have hzw : w.z ≠ v.z := by cases w; cases v; simpa [Request.z] using hwv
        simp only [f', if_neg ha, if_neg hb, if_neg hzw, Between, hd']
        exact hi w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
theorem satisfy_all {d : Distance I} (hd : F.good d) :
    ∃ e : Distance (Term I), Local F e ∧ e.pull leaf = d ∧ ∀ v, e ∈ req v := by
  obtain ⟨M, hM⟩ := (finite_range (Function.uncurry d)).bddAbove
  have hc : IsCompact ({e : Distance (Term I) | ∀ x y, e x y ∈ Icc 0 M} ∩
      {e | Local F e ∧ e.pull leaf = d}) :=
    (isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc).inter_right
      (local_closed.inter (isClosed_eq (Distance.continuous_pull leaf) continuous_const))
  obtain ⟨e, ⟨-, he, he'⟩, hreq⟩ := hc.inter_iInter_nonempty req req_closed fun s => by
    obtain ⟨J, _, _, e, f, he, hM, hl, hr⟩ := satisfy_finite hd
      (fun x y => hM (mem_range_self (x, y))) s
    refine ⟨e.pull f, ⟨?_, fun p => F.pull he (f ∘ p), hl⟩, mem_iInter₂.mpr hr⟩
    exact fun x y => ⟨(F.laws he).nonneg _ _, hM ..⟩
  exact ⟨e, he, he', mem_iInter.mp hreq⟩
theorem geodesic_of_fraction {X : Type} [MetricSpace X] (hb : SectorBusemann X)
    (h : ∀ x y : X, ∀ t ∈ Icc (0 : ℝ) 1, ∃ z, SectorFraction x y z t) :
    IsGeodesic X := by
  intro x y
  have hz (t : ℝ) : ∃ z, t ∈ Icc (0 : ℝ) 1 → SectorFraction x y z t := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simpa [ht] using h x y t ht
    · exact ⟨x, fun h => (ht h).elim⟩
  choose f hf using hz
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (dist_eq_zero.mp (by simpa using (hf 0 (by simp)).1)).symm
  · exact dist_eq_zero.mp (by simpa using (hf 1 (by simp)).2)
  have hh {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
      dist (f s) (f t) = (t - s) * dist x y := by
    have htp : 0 < t := lt_of_le_of_lt hs.1 hst
    obtain ⟨z, hz, hz'⟩ := h x (f t) (s/t) ⟨div_nonneg hs.1 ht.1, (div_le_one htp).mpr hst.le⟩
    rw [(hf t ht).1, ← mul_assoc, div_mul_cancel₀ _ htp.ne'] at hz
    rw [(hf t ht).1, ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ htp.ne'] at hz'
    have he : f s = z := hb.fraction_unique hs (hf s hs) ⟨hz, by
      linarith only [hz, hz', (hf t ht).2, dist_triangle z (f t) y, dist_triangle x z y]⟩
    rwa [he]
  intro s hs t ht
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hst), hh hs ht hst]
  · simp
  · rw [abs_of_pos (sub_pos.mpr hts), dist_comm, hh ht hs hts]
theorem Family.realize (F : Family) {d : Distance I} (hd : F.good d) :
    ∃ (X : Type) (_ : MetricSpace X) (f : I → X),
      Local F (dist : Distance X) ∧ (∀ x y, dist (f x) (f y) = d x y) ∧ IsGeodesic X := by
  obtain ⟨e, he, hl, hr⟩ := satisfy_all hd
  let := he.laws.space
  let X := SeparationQuotient (Term I)
  let π : Term I → X := SeparationQuotient.mk
  have hp : Function.Surjective π := SeparationQuotient.surjective_mk
  have hX : Local F (dist : Distance X) := by
    intro J _ _ p
    choose q hq using fun j => hp (p j)
    rw [show p = π ∘ q from (funext hq).symm]
    exact he q
  refine ⟨X, inferInstance, π ∘ leaf, hX, Distance.of_pull_eq hl, ?_⟩
  apply geodesic_of_fraction hX.busemann
  intro x y t ht
  obtain ⟨a, rfl⟩ := hp x
  obtain ⟨b, rfl⟩ := hp y
  let v : Request I := ⟨a, b, t, ht⟩
  exact ⟨π v.z, hr v⟩
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Rigidity ===
section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks
section
noncomputable section
open Filter Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))
private theorem exists_positive_direction (L : E →L[ℝ] ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : r < ‖L‖) : ∃ z : E, r * ‖z‖ < L z := by
  obtain ⟨z, hz⟩ := L.exists_mul_lt_of_lt_opNorm hr h
  rw [Real.norm_eq_abs, lt_abs] at hz
  rcases hz with h | h
  · exact ⟨z, h⟩
  · exact ⟨-z, by simpa using h⟩
private theorem eventually_cost_lt {x y z : E} {f g : E →L[ℝ] ℝ} {t u r : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hz : r * ‖z‖ < t * f z + u * g z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r < t + u := by
  let cost (ε : ℝ) := t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * (‖z‖ * r)
  have dx : HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hf.hasLineDerivAt (-z)
  have dy : HasDerivAt (fun ε : ℝ => ‖y - ε • z‖) (-g z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hg.hasLineDerivAt (-z)
  have hd : HasDerivAt cost (t * -f z + u * -g z + ‖z‖ * r) 0 := by
    simpa [cost, Pi.add_def] using ((dx.const_mul t).add (dy.const_mul u)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (‖z‖ * r))
  have hs := hd.hasDerivWithinAt (s := Set.Ioi (0 : ℝ)) |>.limsup_slope_le'
    (Set.notMem_Ioi.mpr le_rfl) (show t * -f z + u * -g z + ‖z‖ * r < 0 by linarith)
  filter_upwards [hs, self_mem_nhdsWithin] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_lt_zero] at hε
  simpa [cost, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, hx, hy] using hε
theorem ShiftedCrossingCost.smooth_dual {x y : E} {f g : E →L[ℝ] ℝ}
    (cost : ShiftedCrossingCost E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  let A := ‖t • f + u • g‖
  let B := ‖t • f - u • g‖
  let S := t ^ 2 + u ^ 2
  have htf : ‖t • f‖ ≤ t := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      mul_le_mul_of_nonneg_left (hf.le_of_lipschitz lipschitzWith_one_norm) ht.le
  have hug : ‖u • g‖ ≤ u := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hu] using
      mul_le_mul_of_nonneg_left (hg.le_of_lipschitz lipschitzWith_one_norm) hu.le
  have hA : A ≤ t + u := (norm_add_le _ _).trans (add_le_add htf hug)
  have hB : B ≤ t + u := (norm_sub_le _ _).trans (add_le_add htf hug)
  have hA₀ : 0 ≤ A := norm_nonneg _
  have hB₀ : 0 ≤ B := norm_nonneg _
  have hA₂ : A ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ A) hA, sq_nonneg (t-u)]
  have hB₂ : B ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ B) hB, sq_nonneg (t-u)]
  change A ^ 2 + B ^ 2 ≤ 2 * S
  by_contra! hfail
  let δ := (A ^ 2 - B ^ 2) / 2
  have hmin : -S < δ := by dsimp [δ]; linarith
  have hmax : δ < S := by dsimp [δ]; linarith
  have hplus : Real.sqrt (S + δ) < A := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S + δ by linarith), show S + δ < A ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S + δ)]
  have hminus : Real.sqrt (S - δ) < B := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S - δ by linarith), show S - δ < B ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S - δ)]
  obtain ⟨p, hp⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hplus
  obtain ⟨m, hm⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hminus
  have hg' : HasFDerivAt (‖·‖) (-g) (-y) := by
    simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p) (by simpa using hp)
  have em := eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
    (by simpa [sub_eq_add_neg] using hm)
  obtain ⟨ε, h₁, h₂⟩ := (ep.and em).exists
  exact (not_lt_of_ge (cost x y hx hy t u δ ht hu hmin hmax (ε • p) (ε • m)))
    (max_lt h₁ h₂)
end
end
end
section
open Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def smoothNormDerivatives (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] ℝ) :=
  {f | ∃ x : E, ‖x‖ = 1 ∧ HasFDerivAt (fun z : E => ‖z‖) f x}
theorem smoothNormDerivatives_norm_le_one {f : E →L[ℝ] ℝ}
    (hf : f ∈ smoothNormDerivatives E) : ‖f‖ ≤ 1 := by
  obtain ⟨x, _, hx⟩ := hf
  rw [← hx.fderiv]
  exact NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E))
theorem exists_smoothNormDerivative_gt [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E) {r : ℝ} (hr : r < ‖v‖) :
    ∃ f ∈ smoothNormDerivatives E, r < f v := by
  obtain ⟨x, hxv, hx⟩ := Metric.dense_iff.mp (dense_differentiableAt_norm (E := E))
    v ((‖v‖ - r) / 2) (by linarith)
  change DifferentiableAt ℝ (fun z : E => ‖z‖) x at hx
  have hx0 : x ≠ 0 := fun h => not_differentiableAt_norm_zero E (h ▸ hx)
  let f := fderiv ℝ (fun z : E => ‖z‖) x
  have hmem : f ∈ smoothNormDerivatives E :=
    ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) hx0,
      hx.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx0))⟩
  refine ⟨f, hmem, ?_⟩
  have hdiff : f (x - v) ≤ ‖x - v‖ := calc
    f (x - v) ≤ ‖f (x - v)‖ := le_norm_self _
    _ ≤ ‖f‖ * ‖x - v‖ := f.le_opNorm _
    _ ≤ 1 * ‖x - v‖ := by gcongr; exact smoothNormDerivatives_norm_le_one hmem
    _ = ‖x - v‖ := one_mul _
  rw [map_sub, show f x = ‖x‖ from hx.fderiv_norm_self] at hdiff
  rw [Metric.mem_ball, dist_eq_norm] at hxv
  have htri := norm_sub_norm_le v x
  rw [norm_sub_rev] at htri
  linarith
end
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem mem_closure_convexHull_of_norming {S : Set (E →L[ℝ] ℝ)}
    (hS : ∀ x : E, ∀ r < ‖x‖, ∃ g ∈ S, r < g x) {f : E →L[ℝ] ℝ} (hf : ‖f‖ ≤ 1) :
    f ∈ closure (convexHull ℝ S) := by
  by_contra hout
  obtain ⟨L, r, hsep, hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S).closure isClosed_closure hout
  let L' : Module.Dual ℝ (Module.Dual ℝ E) :=
    L.toLinearMap.comp LinearMap.toContinuousLinearMap.toLinearMap
  let x := (Module.evalEquiv ℝ E).symm L'
  have heval (g : E →L[ℝ] ℝ) : g x = L g :=
    Module.apply_evalEquiv_symm_apply ℝ E g.toLinearMap L'
  have hfx : f x ≤ ‖x‖ := calc
    f x ≤ ‖f x‖ := le_abs_self _
    _ ≤ 1 * ‖x‖ := f.le_of_opNorm_le hf x
    _ = ‖x‖ := one_mul _
  rw [← heval f] at hr
  obtain ⟨g, hg, hrg⟩ := hS x r (hr.trans_le hfx)
  rw [heval g] at hrg
  exact (hsep g (subset_closure (subset_convexHull ℝ S hg))).not_gt hrg
end
section
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem crossingBound_closure_convexHull (S : Set E) (t u C : ℝ)
    (h : ∀ f ∈ S, ∀ g ∈ S, ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C)
    {f g : E} (hf : f ∈ closure (convexHull ℝ S)) (hg : g ∈ closure (convexHull ℝ S)) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ C := by
  let plus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E + u • LinearMap.snd ℝ E E
  let minus : E × E →ₗ[ℝ] E := t • LinearMap.fst ℝ E E - u • LinearMap.snd ℝ E E
  let A := {p : E × E | ‖t • p.1 + u • p.2‖ ^ 2 + ‖t • p.1 - u • p.2‖ ^ 2 ≤ C}
  have hsq : ConvexOn ℝ univ (fun x : E ↦ ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2
  have hplus : ConvexOn ℝ univ (fun p : E × E ↦ ‖plus p‖ ^ 2) := hsq.comp_linearMap plus
  have hminus : ConvexOn ℝ univ (fun p : E × E ↦ ‖minus p‖ ^ 2) := hsq.comp_linearMap minus
  have hc : Convex ℝ A := by
    simpa [A, plus, minus] using (hplus.add hminus).convex_le C
  have hclosed : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hp : (f, g) ∈ closure (convexHull ℝ (S ×ˢ S)) := by
    rw [convexHull_prod, closure_prod_eq]
    exact ⟨hf, hg⟩
  exact closure_minimal (convexHull_min (fun p hp ↦ h p.1 hp.1 p.2 hp.2) hc) hclosed hp
variable [FiniteDimensional ℝ E] [Nontrivial E]
theorem closure_convexHull_smoothNormDerivatives :
    closure (convexHull ℝ (smoothNormDerivatives E)) = Metric.closedBall 0 1 := by
  apply Subset.antisymm
  · apply closure_minimal _ Metric.isClosed_closedBall
    apply convexHull_min _ (convex_closedBall ..)
    intro f hf
    simpa using smoothNormDerivatives_norm_le_one hf
  · exact fun _ hf ↦ mem_closure_convexHull_of_norming
      (fun x _ hr ↦ exists_smoothNormDerivative_gt x hr) (by simpa using hf)
theorem dualBall_crossingBound_of_smooth (t u : ℝ)
    (h : ∀ (x y : E) (f g : E →L[ℝ] ℝ), ‖x‖ = 1 → ‖y‖ = 1 →
      HasFDerivAt (fun z : E ↦ ‖z‖) f x → HasFDerivAt (fun z : E ↦ ‖z‖) g y →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2))
    (f g : E →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  apply crossingBound_closure_convexHull (smoothNormDerivatives E) t u
  · rintro a ⟨x, hx, ha⟩ b ⟨y, hy, hb⟩
    exact h x y a b hx hy ha hb
  · simpa [closure_convexHull_smoothNormDerivatives] using hf
  · simpa [closure_convexHull_smoothNormDerivatives] using hg
end
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem parallelogram_eq_of_le (h : ∀ a b : V,
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) (x y : V) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine le_antisymm (h x y) ?_
  have h' := h (x + y) (x - y)
  have hp : x + y + (x - y) = (2 : ℝ) • x := by rw [two_smul]; abel
  have hm : x + y - (x - y) = (2 : ℝ) • y := by rw [two_smul]; abel
  rw [hp, hm, norm_smul, norm_smul, Real.norm_ofNat] at h'
  linarith
theorem innerProductSpace_of_dualParallelogramLe
    (h : ∀ a b : StrongDual ℝ V,
      ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  let : InnerProductSpace ℝ (StrongDual ℝ V) :=
    InnerProductSpace.ofNorm ℝ fun a b ↦ by simpa [sq] using parallelogram_eq_of_le h a b
  let j := NormedSpace.inclusionInDoubleDualLi (E := V) ℝ
  let r := (InnerProductSpace.toDual ℝ (StrongDual ℝ V)).symm
  refine ⟨InnerProductSpace.ofNorm ℝ fun x y ↦ ?_⟩
  simpa only [← r.map_add, ← r.map_sub, ← j.map_add, ← j.map_sub,
    LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
    using parallelogram_law_with_norm_mul ℝ (r (j x)) (r (j y))
theorem innerProductSpace_of_dualBallParallelogramLe
    (h : ∀ (t u : ℝ), 0 < t → 0 < u → ∀ f g : StrongDual ℝ V, ‖f‖ ≤ 1 → ‖g‖ ≤ 1 →
      ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2)) :
    Nonempty (InnerProductSpace ℝ V) := by
  apply innerProductSpace_of_dualParallelogramLe
  intro a b
  by_cases ha : a = 0
  · subst a; simp; linarith
  by_cases hb : b = 0
  · subst b; simp; linarith
  have normed (v : StrongDual ℝ V) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hv)]
  simpa [smul_smul, norm_ne_zero_iff.mpr ha, norm_ne_zero_iff.mpr hb] using
    h ‖a‖ ‖b‖ (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
      (‖a‖⁻¹ • a) (‖b‖⁻¹ • b) (normed a ha) (normed b hb)
end
section
theorem ShiftedCrossingCost.innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (cost : ShiftedCrossingCost E) :
    Nonempty (InnerProductSpace ℝ E) := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    refine ⟨InnerProductSpace.ofNorm ℝ (fun a b ↦ ?_)⟩
    simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
  | inr h =>
    apply innerProductSpace_of_dualBallParallelogramLe
    exact fun t u ht hu ↦ dualBall_crossingBound_of_smooth t u
      (fun _ _ _ _ hx hy hf hg ↦ cost.smooth_dual hx hy hf hg ht hu)
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Comparison ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Set Filter Topology OAI.NumberTheory.Transcendence.Shared.SpectralBooks
variable {F : Family}
public def HasPlane (F : Family) : Prop :=
  Local F (dist : Distance (EuclideanSpace ℝ (Fin 2)))
section Linear
variable {E : Type} [NormedAddCommGroup E]
theorem Local.shifted [NormedSpace ℝ E] (h : Local F (dist : Distance E)) :
    ShiftedCrossingCost E := by
  intro x y hx hy t u δ ht hu hl hr p m
  have ha (z : E) : dist z (-z) = 2 * ‖z‖ := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat]
  have hh := h.laws.crossing x (-x) y (-y) t u δ ht hu hl hr p (-p) m (-m)
  rw [ha, ha, ha, ha, hx, hy, dist_neg_neg, dist_neg_neg, dist_neg_neg,
    show dist y (-m) = dist (-y) m by simpa using dist_neg_neg (-y) m] at hh
  simp only [dist_eq_norm, le_max_iff] at hh
  rw [le_max_iff]
  rcases hh with h'|h'
  · left; linarith only [h']
  · right; linarith only [h']
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem isometry_of_dim {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (h : Module.finrank ℝ E ≤ Module.finrank ℝ E') :
    Nonempty (E →ₗᵢ[ℝ] E') := by
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp h
  let e := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ f.range)
    (finCongr (LinearMap.finrank_range_of_inj hf).symm)
  exact ⟨f.range.subtypeₗᵢ.comp e.toLinearIsometry⟩
theorem Local.line (h : Local F (dist : Distance E)) (hn : ¬HasPlane F) :
    Nonempty (E →ₗᵢ[ℝ] ℝ) := by
  apply isometry_of_dim
  rw [Module.finrank_self]
  by_contra! hdim
  have : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤ Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨e⟩ := isometry_of_dim this
  apply hn
  intro I _ _ p
  convert h (e ∘ p) using 1
  funext x y
  exact (e.dist_map _ _).symm
theorem Local.acute (h : Local F (dist : Distance E)) (hn : ¬HasPlane F) (x y : E)
    (hlt : ‖x-y‖ < ‖x‖ + ‖y‖) : ‖x-y‖^2 < ‖x‖^2 + ‖y‖^2 := by
  obtain ⟨e⟩ := h.line hn
  rw [← e.norm_map, ← e.norm_map x, ← e.norm_map y, map_sub] at *
  simp only [Real.norm_eq_abs] at *
  have hh := pow_lt_pow_left₀ hlt (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [sq_abs, add_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at hh
  have hp : 0 < e x * e y := by
    by_contra! hh'
    rw [abs_of_nonpos hh'] at hh
    linarith only [hh]
  simp only [sq_abs]
  linarith only [hp]
end Linear
public structure SectorLaws (F : Family) (a c d : ℝ) (D : ℝ → ℝ) : Prop where
  quadratic : ∀ t ∈ Icc (0 : ℝ) 1, D t ^2 = (1-t)*a^2 + t*d^2 - t*(1-t)*c^2
  acute : ¬HasPlane F → d < a+c → d^2 < a^2+c^2
theorem sector_E {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : Local F (dist : Distance E))
    (x y : E) {D : ℝ → ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) 1, D t = ‖x - t • y‖) :
    SectorLaws F ‖x‖ ‖y‖ ‖x-y‖ D := by
  let : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ (by
    obtain ⟨_⟩ := h.shifted.innerProductSpace
    exact parallelogram_law_with_norm_mul ℝ)
  refine ⟨?_, fun hn => h.acute hn x y⟩
  intro t ht
  rw [hD t ht, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1]
  ring
theorem sector_N {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (N : Seminorm ℝ E) (h : Local F (fun x y => N (x-y)))
    (x y : E) {D : ℝ → ℝ} (hD : ∀ t ∈ Icc (0 : ℝ) 1, D t = N (x - t • y)) :
    SectorLaws F (N x) (N y) (N (x-y)) D := by
  let := N.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := ⟨fun r z => (map_smul_eq_mul N r z).le⟩
  let π := (SeparationQuotient.mkCLM ℝ E).toLinearMap
  have hs : Function.Surjective π := SeparationQuotient.surjective_mk
  let := FiniteDimensional.of_surjective π hs
  have hn (z : E) : N z = ‖π z‖ := rfl
  rw [hn, hn y, hn (x-y), map_sub]
  refine sector_E ?_ _ _ fun t ht => ?_
  · intro I _ _ p
    choose q hq using fun i => hs (p i)
    convert h q using 1
    funext i j
    change dist _ _ = N _
    rw [hn, map_sub, hq, hq, dist_eq_norm]
  · rw [hD t ht, hn, map_sub, map_smul]
variable {X : Type} [MetricSpace X]
theorem patch (h : Local F (dist : Distance X))
    {C : Set (ℝ × ℝ)} (hc : (interior C).Nonempty)
    (H : ℝ × ℝ → X) (N : Seminorm ℝ (ℝ × ℝ))
    (hN : ∀ x ∈ C, ∀ y ∈ C, dist (H x) (H y) = N (x-y)) :
    Local F (fun x y => N (x-y)) := by
  intro I _ _ p
  obtain ⟨z, hz⟩ := hc
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, z + r • p i ∈ C := by
    apply eventually_all.mpr
    intro i
    have hh : ContinuousAt (fun r : ℝ => z + r • p i) 0 := by fun_prop
    apply hh.continuousWithinAt
    simpa using mem_interior_iff_mem_nhds.mp hz
  obtain ⟨r, hpos, hr⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hr0 : 0 < r := hpos
  convert F.smul (h (fun i => H (z + r • p i))) (r⁻¹) (inv_pos.mpr hr0) using 1
  funext i j
  change N _ = r⁻¹ * dist (H _) (H _)
  rw [hN _ (hr i) _ (hr j), add_sub_add_left_eq_sub, ← smul_sub, map_smul_eq_mul,
    Real.norm_of_nonneg hr0.le, inv_mul_cancel_left₀ hr0.ne']
theorem sector (h : Local F (dist : Distance X)) (g : IsGeodesic X)
    {o x z : X} {a b : ℝ → X} (ha : IsSegment a o x) (hb : IsSegment b o z)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, dist (a t) (b t) = dist x z * t) :
    SectorLaws F (dist o x) (dist o z) (dist x z) (fun t => dist x (b t)) := by
  obtain ⟨N, hN⟩ := sectorMap_triangle_seminorm g h.busemann zero_lt_one ha.2.2 hb.2.2 hs
  have haxes (s) (hs' : s ∈ Icc (0 : ℝ) 1) (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (a s) (b t) = N ((s,0)-(0,t)) := by
    rw [← (sectorMap_axes g hs hs'.1 hs').1, ← (sectorMap_axes g hs ht.1 ht).2, hN]
    · exact ⟨hs'.1, le_rfl, by simpa⟩
    · exact ⟨le_rfl, ht.1, by simpa⟩
  have hx : dist o x = N (1,0) := by
    rw [dist_comm]
    simpa [ha.2.1, hb.1, ← Prod.zero_eq_mk] using haxes 1 (by simp) 0 (by simp)
  have hz : dist o z = N (0,1) := by
    simpa only [ha.1, hb.2.1, ← Prod.zero_eq_mk, zero_sub, map_neg_eq_map] using haxes 0 (by simp) 1 (by simp)
  have hxz := haxes 1 (by simp) 1 (by simp)
  rw [ha.2.1, hb.2.1] at hxz
  rw [hx, hz, hxz]
  refine sector_N N (patch h (sectorDomain_Icc_interior_nonempty zero_lt_one) _ _ hN)
    _ _ fun t ht => ?_
  simpa [ha.2.1, Prod.smul_mk] using haxes 1 (by simp) t ht
variable {I : Type} [Fintype I] [Nonempty I] {d : Distance I}
public def Tight (F : Family) (o x y : I) (d : Distance I) : Prop :=
  ∀ e : Distance I, F.good e → e ≤ d → e o = d o → e x y = d x y → e = d
theorem tighten (hd : F.good d) (o x y : I) :
    ∃ e : Distance I, F.good e ∧ e ≤ d ∧ e o = d o ∧ e x y = d x y ∧ Tight F o x y e := by
  let K := Icc 0 d ∩ {e | F.good e ∧ e o = d o ∧ e x y = d x y}
  have hc : IsCompact K := isCompact_Icc.inter_right ((F.closed _).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)))
  have hk : d ∈ K := ⟨⟨(F.laws hd).nonneg, le_rfl⟩, hd, rfl, rfl⟩
  obtain ⟨e, ⟨⟨-, he⟩, hg, ho, hxy⟩, hm⟩ := hc.exists_isMinOn ⟨d, hk⟩
    (f := fun e => ∑ p : I × I, e p.1 p.2) (by fun_prop)
  refine ⟨e, hg, he, ho, hxy, ?_⟩
  intro b hb hle hbo hbxy
  funext i j
  by_contra hne
  refine not_lt_of_ge (isMinOn_iff.mp hm b
    ⟨⟨(F.laws hb).nonneg, hle.trans he⟩, hb, hbo.trans ho, hbxy.trans hxy⟩) ?_
  exact Finset.sum_lt_sum (fun _ _ => hle _ _) ⟨(i,j), Finset.mem_univ _, (hle i j).lt_of_ne hne⟩
variable {o x y : I}
theorem Tight.scaling (htg : Tight F o x y d) (hs : d o x + d o y = d x y)
    (h : Local F (dist : Distance X)) {p : I → X} (hp : ∀ i j, dist (p i) (p j) = d i j)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q : I → X}
    (hq : ∀ i, SectorFraction (p o) (p i) (q i) t) (i j : I) :
    dist (q i) (q j) = t * d i j := by
  have hle (a b) : dist (q a) (q b) ≤ t * d a b := by
    simpa [dist_self, ← hp] using h.busemann _ _ _ _ _ _ _ ht (hq a) (hq b)
  rcases ht.1.eq_or_lt with h0|ht0
  · exact (hle i j).antisymm (by rw [← h0, zero_mul]; exact dist_nonneg)
  let e : Distance I := fun a b => t⁻¹ * dist (q a) (q b)
  have hed : e ≤ d := fun a b => (inv_mul_le_iff₀ ht0).mpr (hle a b)
  have hor : e o = d o := by
    funext a
    have he : p o = q o := dist_eq_zero.mp (by simpa using (hq o).1)
    dsimp [e]
    rw [← he, (hq a).1, hp, inv_mul_cancel_left₀ ht0.ne']
  have hxy : e x y = d x y := by
    refine (hed x y).antisymm ((le_inv_mul_iff₀ ht0).mpr ?_)
    have hx := dist_triangle (p x) (q x) (p y)
    rw [hp, dist_comm (p x), (hq x).2, hp] at hx
    have hy := dist_triangle (q x) (q y) (p y)
    rw [(hq y).2, hp] at hy
    rw [← hs] at hx ⊢
    linarith only [hx, hy]
  rw [← htg e (F.smul (h q) _ (inv_pos.mpr ht0)) hed hor hxy]
  exact (mul_inv_cancel_left₀ ht0.ne' _).symm
theorem glue {t L c dx dy : ℝ} {D E : ℝ → ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hx : SectorLaws F (t*L) c dx D)
    (hy : SectorLaws F ((1-t)*L) c dy E)
    (hsum : ∀ s, L ≤ D s + E s) :
    c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 ∧
      (¬HasPlane F → t*L+c ≤ dx ∨ (1-t)*L+c ≤ dy) := by
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have he : c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (1-s)*c^2 ≤ (1-t)*dx^2 + t*dy^2 - t*(1-t)*L^2 := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      have hw : t*(1-t)*L^2 ≤ (1-t)*D s^2 + t*E s^2 := by
        linear_combination t*(1-t) * (pow_le_pow_left₀ hL (hsum s) 2)
          + sq_nonneg ((1-t)*D s - t*E s)
      rw [hx.quadratic s ⟨hs.1.le,hs.2⟩, hy.quadratic s ⟨hs.1.le,hs.2⟩] at hw
      apply le_of_mul_le_mul_left _ hs.1
      linear_combination hw
    have hcont : ContinuousAt (fun s : ℝ => (1-s)*c^2) 0 := by fun_prop
    simpa using le_of_tendsto hcont.continuousWithinAt hev
  refine ⟨he, fun hn => ?_⟩
  by_contra! hh
  have hxa := hx.acute hn hh.1
  have hya := hy.acute hn hh.2
  rcases h0.eq_or_lt with h | h
  · rw [← h] at he hxa
    linarith only [he, hxa]
  · linarith only [he, mul_le_mul_of_nonneg_left hxa.le h1, mul_lt_mul_of_pos_left hya h]
theorem comparisons (hd : F.good d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : Between d x y o t) (z : I) :
    d o z^2 ≤ (1-t)*d x z^2 + t*d y z^2 - t*(1-t)*d x y^2 ∧
      (¬HasPlane F → d o x + d o z ≤ d x z ∨ d o y + d o z ≤ d y z) := by
  obtain ⟨e, he, hle, hor, hxy, htg⟩ := tighten hd o x y
  have hx : d o x = t * d x y := ((F.laws hd).comm o x).trans ho.1
  have hs : e o x + e o y = e x y := by rw [hor, hx, ho.2, hxy]; ring
  obtain ⟨X, _, p, hX, hp, g⟩ := F.realize he
  let f (i : I) := sectorSegment g (p o) (p i)
  have hf (i : I) : IsSegment (f i) (p o) (p i) := (g (p o) (p i)).choose_spec
  have hlaws (i : I) : SectorLaws F (d o i) (d o z) (e i z)
      (fun s => dist (p i) (f z s)) := by
    rw [← hor, ← hp, ← hp o z, ← hp i z]
    apply sector hX g (hf i) (hf z)
    intro s hs'
    rw [hp, mul_comm]
    exact htg.scaling hs hX hp hs' (q := fun j => f j s)
      (fun _ => sectorSegment_fraction g _ _ hs') i z
  have hxl := hlaws x
  have hyl := hlaws y
  rw [hx] at hxl
  rw [ho.2] at hyl
  obtain ⟨hc, ha⟩ := glue ht ((F.laws hd).nonneg _ _) hxl hyl fun s => by
    rw [← hxy, ← hp]; exact dist_triangle_right ..
  have hsq (i : I) : e i z^2 ≤ d i z^2 :=
    pow_le_pow_left₀ ((F.laws he).nonneg ..) (hle i z) 2
  rw [hx, ho.2]
  exact ⟨hc.trans (sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (hsq x) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hsq y) ht.1)) le_rfl),
    fun hn => (ha hn).imp (·.trans (hle x z)) (·.trans (hle y z))⟩
theorem Family.cat (F : Family) (hd : F.good d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : Between d x y o t) (z : I) :
    d o z^2 ≤ (1-t)*d x z^2 + t*d y z^2 - t*(1-t)*d x y^2 :=
  (comparisons hd ht ho z).1
theorem Family.plane (F : Family) (hd : F.good d) (hnt : NonTree d)
    {J : Type} [Fintype J] [Nonempty J] (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y)) := by
  suffices h : HasPlane F from h p
  obtain ⟨x, y, z, w, h⟩ := hnt
  rw [max_lt_iff] at h
  have hL := F.laws hd
  have hp : 0 < d x y := by
    linarith only [h.1, hL.triangle z x w, hL.triangle x y w, hL.comm x z]
  let a := (d x z - d y z + d x y)/2
  have ha : a ∈ Icc 0 (d x y) := by
    unfold a
    constructor <;> linarith only [hL.triangle x y z, hL.triangle y x z, hL.comm x y]
  have ht : a / d x y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ha.1 hp.le, (div_le_one hp).mpr ha.2⟩
  obtain ⟨e, he, hef, ho⟩ := F.insert hd x y _ ht
  by_contra hn
  have heq := Distance.of_pull_eq hef
  have hLe := F.laws he
  have hx : e none (some x) = a := by
    rw [hLe.comm, ho.1, heq, div_mul_cancel₀ _ hp.ne']
  have hy : e none (some y) = d x y - a := by
    rw [ho.2, heq, sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
  have hz := (comparisons he ht ho (some z)).2 hn
  have hw := (comparisons he ht ho (some w)).2 hn
  rw [heq, heq, hx, hy] at hz hw
  have hzw := hLe.triangle (some z) none (some w)
  rw [heq, hLe.comm (some z)] at hzw
  unfold a at hz hw
  rcases hz with hz | hz <;> rcases hw with hw | hw <;>
    linarith only [hz, hw, hzw, h.1, h.2]
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

namespace OAI.ABC
end OAI.ABC

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
open Tensor Tensor.WireGeometry TensorPrice Set Filter Topology
open scoped Classical unitInterval
variable {K S T : Type} [Field K]
public class Geometry (K : Type) [Field K] : Prop where
  wirelaws {S : Type} (p : Price K S) : WireLaws p.d
  compact {S : Type} (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b}
  stretch {S T : Type} [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)
lemma geometry [Laws] (e : K →+* ℂ) : Geometry K where
  wirelaws := Laws.wirelaws e
  compact := Laws.compact
  stretch := Laws.stretch
lemma pull_id (p : Price K S) : p.pull id = p := by
  apply Subtype.ext; funext _; rw [Price.pull_apply, Obj.map_id]
lemma dist_pull (p : Price K T) (f : S → T) :
    (p.pull f).d = Distance.pull p.d f :=
  funext fun a => funext fun b => Price.d_pull _ _ a b
lemma lift_obj {A : Type} [Nonempty A] (x : Obj K S) (e : A → S)
    (h : x.supp ⊆ range e) : ∃ y : Obj K A, Obj.map e y = x := by
  use Obj.map (Function.invFun e) x
  rw [Obj.map_map, Obj.map_congr (f := e ∘ Function.invFun e) (g := id)
      (fun _ hi => Function.invFun_eq (h hi)), Obj.map_id]
lemma finite_source [Nonempty S] (x : Obj K S) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (e : A → S) (y : Obj K A), Obj.map e y = x := by
  let a := Classical.arbitrary S
  let s := insert a x.supp
  have : Nonempty s := ⟨⟨a, mem_insert ..⟩⟩
  exact ⟨s, x.finite_supp.insert _, this, Subtype.val,
    lift_obj x _ (fun _ hi => ⟨⟨_, Or.inr hi⟩, rfl⟩)⟩
variable [Geometry K]
theorem proper [Nonempty S] : IsProperMap (Price.d : Price K S → Distance S) := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨continuous_pi fun _ => continuous_pi fun _ => Price.continuous_d .., ?_⟩
  intro F d hd
  have lim (x : Obj K S) : ∃ r, Tendsto (fun p : Price K S => p x) F (𝓝 r) := by
    obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
    let P (p : Price K S) := p.pull e
    have bound : ∀ᶠ p in F, ∀ a b, (P p).d a b ≤ d (e a) (e b) + 1 := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      unfold P; simp only [Price.d_pull]
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd (e a)) (e b) (ge_mem_nhds (lt_add_one _))
    obtain ⟨q, _, h⟩ := (Geometry.compact (K := K) fun a b => d (e a) (e b) + 1)
      |>.ultrafilter_le_nhds (F.map P) (le_principal_iff.mpr bound)
    exact ⟨_, ((Price.continuous_eval y).tendsto q).comp (show Tendsto P F (𝓝 q) from h)⟩
  choose p hp using lim
  exact ⟨⟨p, Price.closed.mem_of_tendsto (tendsto_pi_nhds.mpr hp) (Eventually.of_forall Price.spec)⟩,
    tendsto_id'.mp (IsInducing.subtypeVal.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hp))⟩
theorem stretch [Finite S] [Nonempty S] [Finite T] [Nonempty T]
    (p : Price K S) (i : S → T) (f g : T → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q : Price K T, q.pull i = p ∧
      (∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x)) ∧
      ∀ z, Between q.d (i (f z)) (i (g z)) z t := by
  obtain ⟨q, eq, h⟩ := Geometry.stretch p i f g hf hg t ht
  refine ⟨q, eq, h, fun z => ?_⟩
  have d (x y) : q.d x y ≤ (1-t)*p.d (f x) (f y) + t*p.d (g x) (g y) := by
    rw [← Price.d_pull, ← Price.d_pull]
    exact h _
  have a := d (i (f z)) z
  have b := d z (i (g z))
  have e : q.d (i (f z)) (i (g z)) = p.d (f z) (g z) := by rw [← Price.d_pull, eq]
  rw [hf, hg, (Geometry.wirelaws p).self] at a b
  have c := (Geometry.wirelaws q).triangle (i (f z)) z (i (g z))
  unfold Between
  rw [e] at c ⊢
  constructor <;> linarith only [a, b, c]
theorem addSite [Finite S] [Nonempty S] (p : Price K S) (a b : S)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q : Price K (Option S), q.pull some = p ∧ Between q.d (some a) (some b) none t :=
  let ⟨q, e, _, h⟩ := stretch p some (·.getD a) (·.getD b) (fun _ => rfl) (fun _ => rfl) ht
  ⟨q, e, h none⟩
public def family (K : Type) [Field K] [Geometry K] : Family where
  good {S} _ _ d := ∃ p : Price K S, p.d = d
  closed _ _ _ := proper.isClosed_range
  pull := by
    rintro _ _ _ _ _ _ _ ⟨p, rfl⟩ f; exact ⟨_, dist_pull p f⟩
  smul := by
    rintro _ _ _ _ ⟨p, rfl⟩ s hs; exact ⟨p.scale s hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨p, rfl⟩ a b t ht
    obtain ⟨q, e, h⟩ := addSite p a b ht
    exact ⟨q.d, ⟨q, rfl⟩, by rw [← dist_pull, e], h⟩
  laws := by
    rintro _ _ _ _ ⟨p, rfl⟩; exact Geometry.wirelaws p
theorem plane [Finite S] [Nonempty S] (p : Price K S) (h : NonTree p.d) :
    ∃ q : Price K Plane, q.d = dist := by
  let := Fintype.ofFinite S
  let A := Finset Plane
  let site (s : A) : Option s → Plane := fun x => x.elim 0 Subtype.val
  let f (s : A) (x : Plane) : Option s := if hx : x ∈ s then some ⟨x, hx⟩ else none
  let d (s : A) (x y : Plane) := dist (site s (f s x)) (site s (f s y))
  have lim : Tendsto d atTop (𝓝 dist) := by
    refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y =>
      tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_finset_mem_atTop x, eventually_finset_mem_atTop y]
      with s (hx : x ∈ s) (hy : y ∈ s)
    simp [d, f, site, hx, hy]
  apply proper.isClosed_range.mem_of_tendsto lim
  refine Eventually.of_forall fun s => ?_
  obtain ⟨q, e⟩ := (family K).plane ⟨p, rfl⟩ h (site s)
  exact ⟨q.pull (f s), by rw [dist_pull, e]; rfl⟩
lemma space_of_segments [MetricSpace S] (p : Price K S) (e : p.d = dist)
    (h : ∀ (a b : S) (t : I), ∃ c, Between dist a b c t) : CAT.Space S where
  segment a b t := by
    obtain ⟨c, hc⟩ := h a b t
    refine ⟨c, fun z => ?_⟩
    let f : Fin 4 → S := ![a, b, c, z]
    have g : (family K).good (fun i j => dist (f i) (f j)) :=
      ⟨p.pull f, by rw [dist_pull, e]; rfl⟩
    rw [dist_comm z c, dist_comm z a, dist_comm z b,
      mul_comm (1 - (t : ℝ)) (t : ℝ)]
    exact (family K).cat (x := 0) (y := 1) (o := 2) g t.2 hc 3
public inductive Term (S : Type)
| leaf (s : S)
| join (a b : Term S) (t : I)
open Term
public def Term.height : Term S → ℕ
  | .leaf _ => 0
  | .join a b _ => max a.height b.height + 1
public def request (K : Type) [Field K] : Term S → Set (Price K (Term S))
  | .leaf _ => univ
  | .join a b t => {q | Between q.d a b (join a b t) t}
omit [Geometry K] in
lemma closed_request (v : Term S) : IsClosed (request K v) := by
  cases v with
  | leaf => exact isClosed_univ
  | join a b t =>
    exact (isClosed_eq (Price.continuous_d ..)
        (continuous_const.mul (Price.continuous_d ..))).inter
      (isClosed_eq (Price.continuous_d ..) (continuous_const.mul (Price.continuous_d ..)))
private lemma extension [Finite S] [Nonempty S] (p : Price K S) (a b : S) (t : I)
    {M : ℝ} (hd : ∀ x y, p.d x y ≤ M) :
    ∃ q : Price K (Option S), (∀ x y, q.d x y ≤ M) ∧
      q.pull some = p ∧ Between q.d (some a) (some b) none t := by
  let f (x : Option S) := x.getD a
  let g (x : Option S) := x.getD b
  obtain ⟨q, eq, h, h'⟩ := stretch p some f g (fun _ => rfl) (fun _ => rfl) t.2
  refine ⟨q, fun x y => ?_, eq, h' none⟩
  calc
    _ ≤ (1-(t:ℝ)) * (p.pull f).d x y + t * (p.pull g).d x y := h _
    _ ≤ (1-(t:ℝ)) * M + t * M := by
      rw [Price.d_pull, Price.d_pull]
      exact add_le_add (mul_le_mul_of_nonneg_left (hd ..) (sub_nonneg.mpr t.2.2))
        (mul_le_mul_of_nonneg_left (hd ..) t.2.1)
    _ = M := by ring
private lemma finiteRequests [Finite S] [Nonempty S] (p : Price K S) {M : ℝ}
    (hd : ∀ x y, p.d x y ≤ M) (s : Finset (Term S)) :
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (q : Price K A) (f : Term S → A),
      (∀ x y, q.d x y ≤ M) ∧ q.pull (f ∘ leaf) = p ∧
      ∀ v ∈ s, q.pull f ∈ request K v := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · let f : Term S → S
        | .leaf i => i
        | _ => Classical.arbitrary S
      exact ⟨S, inferInstance, inferInstance, p, f, hd, pull_id p, by simp⟩
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image Term.height hne
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := ih _ (Finset.erase_ssubset hv)
    cases v with
    | leaf i =>
      refine ⟨A, inferInstance, inferInstance, q, f, hq, he, fun w hw => ?_⟩
      rcases eq_or_ne w (leaf i) with rfl|ne
      · trivial
      · exact req _ (Finset.mem_erase.mpr ⟨ne, hw⟩)
    | join a b t =>
      let v := join a b t
      obtain ⟨q', hq', e, bet⟩ := extension q (f a) (f b) t hq
      let g (u : Term S) := if u = v then none else some (f u)
      refine ⟨Option A, inferInstance, inferInstance, q', g, hq', ?_, ?_⟩
      · rw [show g ∘ leaf = some ∘ (f ∘ leaf) by ext; simp [g, v], Price.pull_comp, e, he]
      intro w hw
      cases w with
      | leaf => trivial
      | join x y z =>
        have lt : max x.height y.height + 1 ≤ v.height := hmax _ hw
        have hx : x ≠ v := ne_of_apply_ne Term.height (by omega)
        have hy : y ≠ v := ne_of_apply_ne Term.height (by omega)
        change Between (q'.pull g).d x y (join x y z) z
        simp only [Between, Price.d_pull, g, if_neg hx, if_neg hy]
        split
        · rename_i hh
          obtain ⟨rfl, rfl, rfl⟩ := Term.join.inj hh
          exact bet
        · rename_i hh
          have r : Between (q.pull f).d x y (join x y z) z :=
            req _ (Finset.mem_erase.mpr ⟨hh, hw⟩)
          simpa only [← e, Between, Price.d_pull] using r
private lemma terms [Finite S] [Nonempty S] (p : Price K S) :
    ∃ q : Price K (Term S), q.pull leaf = p ∧ ∀ v, q ∈ request K v := by
  obtain ⟨M, hM⟩ := (finite_range (Function.uncurry p.d)).bddAbove
  have cmp := (Geometry.compact (fun _ _ => M)).inter_right
    (isClosed_eq (Price.continuous_pull Term.leaf) (continuous_const (y := p)))
  obtain ⟨r, ⟨-, hr⟩, h⟩ := cmp.inter_iInter_nonempty (request K) closed_request fun s => by
    obtain ⟨A, _, _, q, f, hq, he, req⟩ := finiteRequests p
      (fun x y => hM (mem_range_self (x, y))) s
    rw [Price.pull_comp] at he
    exact ⟨_, ⟨fun x y => (q.d_pull f x y).le.trans (hq ..), he⟩, mem_iInter₂.mpr req⟩
  exact ⟨r, hr, mem_iInter.mp h⟩
variable [Laws]
omit [Geometry K] in
private lemma pull_le (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0)
    (x : Obj K S) : p.pull f x ≤ p.pull g x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simpa [h] using Laws.move p r (r.lay.finite_supp.toFinset) (by simp) f g
lemma pull_eq (p : Price K T) (f g : S → T) (h : ∀ i, p.d (f i) (g i) = 0) :
    p.pull f = p.pull g :=
  Price.ext fun x => (pull_le p f g h x).antisymm (pull_le _ _ _
    (fun i => ((Geometry.wirelaws p).comm ..).trans (h i)) _)
theorem realize [Finite S] [Nonempty S] (p : Price K S) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT.Space X)
      (p' : Price K X) (f : S → X), p'.d = dist ∧ p'.pull f = p := by
  obtain ⟨q, he, req⟩ := terms p
  let := (Geometry.wirelaws q).space
  let X := SeparationQuotient (Term S)
  let π : Term S → X := SeparationQuotient.mk
  choose g hg using (show Function.Surjective π from SeparationQuotient.surjective_mk)
  have iso (x y) : q.d x y = dist (π x) (π y) := rfl
  have e : (q.pull g).d = dist := by
    funext x y
    rw [Price.d_pull, iso, hg, hg]
  have sp : CAT.Space X := space_of_segments _ e fun x y t => by
    rw [← hg x, ← hg y]
    refine ⟨π (join (g x) (g y) t), req (join (g x) (g y) t)⟩
  refine ⟨X, inferInstance, sp, q.pull g, π ∘ leaf, e, ?_⟩
  rw [← Price.pull_comp, ← he]
  apply pull_eq
  intro i; rw [iso, Function.comp_apply, hg]; exact dist_self _
private lemma joint_finite [Finite S] [Finite T] [Nonempty T]
    (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  obtain ⟨q, rfl, h, h'⟩ := stretch p Sum.inl (Sum.elim id a) (Sum.elim id b)
    (fun _ => rfl) (fun _ => rfl) ht
  have laws := Geometry.wirelaws q
  have eq : q.pull (Sum.inl ∘ c) = q.pull Sum.inr := by
    apply pull_eq
    intro i
    have bet : Between q.d (.inl (a i)) (.inl (b i)) (.inl (c i)) t := by
      simpa only [Between, Price.d_pull] using hb i
    have bet' : Between q.d (.inl (a i)) (.inl (b i)) (.inr i) t := h' (.inr i)
    exact le_antisymm
      ((laws.convex _ _ _ _ _ _ _ ht bet bet').trans (by simp [laws.self]))
      (q.d_nonneg ..)
  rw [← Price.pull_comp, eq]
  specialize h (Obj.map Sum.inr x)
  rw [Obj.map_map, Obj.map_map] at h
  exact h
theorem joint (p : Price K T) (a b c : S → T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hb : ∀ i, Between p.d (a i) (b i) (c i) t) (x : Obj K S) :
    p.pull c x ≤ (1-t)*p.pull a x + t*p.pull b x := by
  rcases isEmpty_or_nonempty S with he|hne
  · rw [Subsingleton.elim a c, Subsingleton.elim b c]
    exact le_of_eq (by ring)
  obtain ⟨A, _, _, e, y, rfl⟩ := finite_source x
  let f := Sum.elim (a ∘ e) (Sum.elim (b ∘ e) (c ∘ e))
  have h := joint_finite (p.pull f) Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr)
    ht (fun i => by simp only [Between, Price.d_pull]; exact hb (e i)) y
  simp only [Price.pull_apply, Obj.map_map] at h ⊢
  exact h
theorem chord [MetricSpace T] [CAT.Space T] (p : Price K T) (e : p.d = dist)
    (a b : S → T) (t : I) (x : Obj K S) :
    p.pull (fun i => CAT.chord (a i) (b i) t) x ≤
      (1-(t:ℝ))*p.pull a x + t*p.pull b x := by
  refine joint p a b _ t.2 (fun i => ?_) x
  rw [e]
  exact ⟨(dist_comm ..).trans (CAT.dist_chord_left ..), CAT.dist_chord_right ..⟩
end OAI.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Signs ===
section
public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
open Tensor
variable {S X Y : Type} [Fintype X] [Fintype Y]
public def SignExpansion (L : Layout S X) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (f : I → X → ℂ),
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = 1) ∧
      ∀ j, L.Pure (d j) ∧
        ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2
variable {I : Type} [Fintype I]
omit [Fintype X] in
private theorem tintSign (f : I → X → ℂ) (s : Finset X) :
    ∃ σ : X → ℤ, (∀ x, σ x = 1 ∨ σ x = -1) ∧
      ∑ i, ‖∑ x ∈ s, σ x * f i x‖ ^ 2 ≤ ∑ i, ∑ x ∈ s, ‖f i x‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    let z (i) := ∑ y ∈ s, σ y * f i y
    obtain ⟨e, he, h'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        ∑ i, ‖z i + e * f i x‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 + ∑ i, ‖f i x‖ ^ 2 := by
      by_contra! bad
      have p := bad 1 (Or.inl rfl)
      have m := bad (-1) (Or.inr rfl)
      simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at p m
      have a := Finset.sum_congr (s₁ := Finset.univ) rfl
        (fun i _ => parallelogram_law_with_norm ℂ (z i) (f i x))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at a
      linarith only [p, m, a]
    let τ (y) := if y = x then e else σ y
    refine ⟨τ, fun y => ?_, ?_⟩
    · unfold τ; split
      · exact he
      · exact hσ y
    have t (i) : ∑ y ∈ insert x s, τ y * f i y = z i + e * f i x := by
      rw [Finset.sum_insert hx, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        have : y ≠ x := by rintro rfl; exact hx hy
        simp [τ, this]
      · simp [τ]
    simp only [t, Finset.sum_insert hx, Finset.sum_add_distrib]
    rw [add_comm]
    exact h'.trans (add_le_add_left h _)
private theorem tintMask [DecidableEq X] (f : I → X → ℂ)
    (n : ℕ) (s : Finset X) (hs : s.card < 2 ^ n) :
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = if x ∈ s then 1 else 0) ∧
      ∀ j, ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff, Finset.card_eq_zero] at hs
    exact ⟨0, 0, by simp [hs], fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨σ, hσ, h⟩ := tintSign f s
    let d₀ (x) := if x ∈ s then σ x else 0
    obtain ⟨e, t, ht, ht'⟩ : ∃ (e : ℤ) (t : Finset X), t.card < 2 ^ n ∧ ∀ x,
        e * d₀ x + 2 * (if x ∈ t then 1 else 0) = (if x ∈ s then 1 else 0) := by
      rw [pow_succ] at hs
      have a := Finset.card_filter_add_card_filter_not (s := s) (fun x => σ x = 1)
      by_cases b : (s.filter fun x => σ x = 1).card < 2 ^ n
      · refine ⟨-1, _, b, fun x => ?_⟩
        by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
      refine ⟨1, s.filter fun x => ¬ σ x = 1, by omega, fun x => ?_⟩
      by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
    obtain ⟨c, d, hc, hd⟩ := ih t ht
    refine ⟨Fin.cons e (fun j => 2 * c j), Fin.cons d₀ d, fun x => ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, hc, ht']
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        have a (i) : ∑ x, d₀ x * f i x = ∑ x ∈ s, σ x * f i x := by
          simp [d₀, apply_ite Int.cast, ite_mul]
        simp only [a]
        refine h.trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
      · simpa only [Fin.cons_succ] using hd j
theorem tint_atom (s : S) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion (Layout.atom s X) n := by
  classical
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := tintMask f n Finset.univ h
  exact ⟨c, d, by simpa using hc, fun j => ⟨(Layout.at_atom s _).pure, hd j⟩⟩
variable {L : Layout S X} {M : Layout S Y}
theorem SignExpansion.prod {a b} (h : SignExpansion L a) (k : SignExpansion M b) :
    SignExpansion (L.prod M) (b * a) := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k (I × X) (fun z y => f z.1 (z.2, y))
  let g (j) (i) (x) := ∑ y, d j y * f i (x, y)
  choose u v hu hv using (fun j => h I (g j))
  let C (p : Fin b × Fin a) := c p.1 * u p.1 p.2
  let D (p : Fin b × Fin a) := tmul (v p.1 p.2) (d p.1)
  let e := finProdFinEquiv (m := b) (n := a)
  refine ⟨(fun j => C (e.symm j)), (fun j => D (e.symm j)), ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have row (m n) : C (m, n) * D (m, n) (x, y) =
        (c m * d m y) * (u m n * v m n x) := by
      unfold C D tmul
      ring
    simp_rw [row, ← Finset.mul_sum, hu, mul_one]
    exact hc y
  · intro j
    dsimp only
    rcases e.symm j with ⟨m, n⟩
    refine ⟨(hv m n).1.tmul (hd m).1, ?_⟩
    have row (i) : ∑ z, D (m, n) z * f i z = ∑ x, v m n x * g m i x := by
      rw [Fintype.sum_prod_type]
      simp [D, g, Int.cast_mul, mul_assoc, Finset.mul_sum]
    simp_rw [row, Fintype.sum_prod_type]
    refine (hv m n).2.trans ?_
    simpa only [Fintype.sum_prod_type] using (hd m).2
theorem SignExpansion.pull {b} (k : SignExpansion M b) (e : X ≃ Y) (he : L.Local M e) :
    SignExpansion L b := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k I (fun i y => f i (e.symm y))
  refine ⟨c, fun j x => d j (e x), fun x => hc _, fun j => ⟨(hd j).1.pull he, ?_⟩⟩
  simpa only [← e.sum_comp, Equiv.symm_apply_apply] using (hd j).2
theorem tint_subsingleton [Subsingleton X] : SignExpansion L 1 := by
  intro I _ f
  refine ⟨fun _ => 1, fun _ _ => 1, by simp, fun j => ⟨L.pure_const _, ?_⟩⟩
  rcases isEmpty_or_nonempty X with _|_
  · simp
  · let : Unique X := {default := Classical.ofNonempty, uniq := fun _ => Subsingleton.elim ..}
    simp
theorem tint_pi {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
    (D : ∀ i, Layout S (A i)) {b} (h : ∀ i, SignExpansion (D i) b) :
    SignExpansion (Layout.pi D) (b ^ Fintype.card I) := by
  generalize hn : Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [pow_zero]
    exact tint_subsingleton
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have hc : Fintype.card {j // j ≠ i} = n := by
      change Fintype.card {j // ¬ j = i} = n
      rw [Fintype.card_subtype_compl, hn]
      simp
    apply ((h i).prod (ih (fun j : {j // j ≠ i} => D j.val) (fun j => h _) hc)).pull
      (Equiv.piSplitAt i A)
    exact fun _ _ _ e => ⟨e i, fun j => e j.val⟩
theorem tint [Fintype S] [Nonempty X] (L : Layout S X) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion L (n ^ Fintype.card S) := by
  classical
  let (s : S) := Fintype.ofFinite (L.Leg s)
  have h' (s) : Fintype.card (L.Leg s) < 2 ^ n :=
    lt_of_le_of_lt (Fintype.card_le_of_surjective _ (L.coord_surjective s)) h
  exact (tint_pi _ (fun s => tint_atom s n (h' s))).pull L.legEquiv L.local_legEquiv
variable {K : Type} [Field K] [Fintype S]
theorem mask_pow {m : X → K} (hm : L.Pure m) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (n+1) ^ Fintype.card X ∧
    ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℤ,
      (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧
      (∀ i, (L.pow n).Pure (mask i)) ∧
      (∀ i z, mask i z = 0 ∨ mask i z = 1) := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : Fin n → X) (s : S) := ∏ j, f s (z j)
  have hpow (z) : tpow m n z = r ^ n * ∏ s, g z s := by
    rw [tpow_apply]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_comm]
  let B : Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z, z, rfl⟩
  let mask (i : B) (z) : ℤ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_,
    fun i => ?_, by intros; unfold mask; split <;> simp⟩
  · choose p hp using (fun i : B => i.property)
    have inj : Function.Injective (fun i => wordType (p i)) := by
      intro i j e
      obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
      apply Subtype.ext
      rw [← hp, ← hp]
      funext s
      exact Fintype.prod_equiv σ _ _ fun k => congrArg (f s) (hσ k).symm
    simpa using Fintype.card_le_of_injective _ inj
  · rw [hpow, Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask, hi])]
    simp [mask, hit]
  · let gate (s : S) (z) : ℤ := if i.val s = g z s then 1 else 0
    refine ⟨Finset.univ, 1, gate, ?_, fun z => ?_⟩
    · intro s x y e
      have hxy : g x s = g y s := Finset.prod_congr rfl fun j _ => hf s _ _ (e j)
      simp [gate, hxy]
    · rw [one_mul]
      unfold mask
      split
      · next he => subst i; simp [gate, hit]
      · next hne =>
        have hneq : ¬ ∀ s, i.val s = g z s := fun e => hne (Subtype.ext (funext e))
        obtain ⟨s, hs⟩ := not_forall.mp hneq
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)).symm
private theorem tint_pow [Nonempty X] (L : Layout S X) (n : ℕ) :
    SignExpansion (L.pow n) ((n + 1) ^ (Fintype.card X * Fintype.card S)) := by
  rw [pow_mul]
  apply tint
  rw [Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ 2 ^ (Fintype.card X * n) := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, add_comm _ 1, add_comm n 1]
      exact_mod_cast one_add_mul_le_pow (a := (n : ℤ)) (by omega) (Fintype.card X)
theorem benign_power [Nonempty X] {m : X × Y → K}
    (hm : (L.prod M).Pure m) (n : ℕ) (f : I → (Fin n → X) → ℂ) :
    ∃ (J : Type) (_ : Fintype J),
      Fintype.card J ≤ (n + 1) ^ (Fintype.card (X × Y) + Fintype.card X * Fintype.card S) ∧
      ∃ (c : J → K) (d : J → (Fin n → X) × (Fin n → Y) → ℤ),
        (∀ x y, ∏ j, m (x j, y j) = ∑ b, c b * d b (x, y)) ∧
        ∀ b, ((L.pow n).prod (M.pow n)).Pure (d b) ∧
          ∑ i, ∑ y, ‖∑ x, f i x * d b (x, y)‖ ^ 2 ≤
            Fintype.card (Fin n → Y) * ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  obtain ⟨B, tB, hB, r, mask, hmask, hpur, hd⟩ := mask_pow hm n
  let g (b : B) (z : I × (Fin n → Y)) (x) :=
    f z.1 x * mask b (fun j => (x j, z.2 j))
  choose c d hc h using (fun b => tint_pow L n _ (g b))
  let J := B × Fin ((n + 1) ^ (Fintype.card X * Fintype.card S))
  let D (a : J) (z : (Fin n → X) × (Fin n → Y)) :=
    d a.1 a.2 z.1 * mask a.1 (fun j => (z.1 j, z.2 j))
  refine ⟨J, inferInstance, ?_, (fun a => r a.1 * c a.1 a.2), D,
    fun x y => ?_, fun a => ⟨?_, ?_⟩⟩
  · simpa [J, pow_add] using Nat.mul_le_mul_right
      ((n+1) ^ (Fintype.card X * Fintype.card S)) hB
  · rw [Fintype.sum_prod_type]
    refine (hmask (fun j => (x j, y j))).trans (Finset.sum_congr rfl fun b _ => ?_)
    have one : (1 : K) = ↑(∑ t, c b t * d b t x) := by rw [hc, Int.cast_one]
    rw [← mul_one (r b), one, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [D, Int.cast_mul, mul_assoc]
  · exact ((h a.1 a.2).1.pull ((L.pow n).local_fst (M.pow n))).mul
      ((hpur a.1).pull (fun s _ _ e j => ⟨e.1 j, e.2 j⟩))
  · have act (i y x) : f i x * D a (x, y) = d a.1 a.2 x * g a.1 (i, y) x := by
      simp only [D, g, Int.cast_mul]; ring
    simp_rw [act]
    have cost := (h a.1 a.2).2
    simp only [Fintype.sum_prod_type] at cost
    refine cost.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun y _ =>
      (show ∑ x, ‖g a.1 (i, y) x‖ ^ 2 ≤ ∑ x, ‖f i x‖ ^ 2 from
        Finset.sum_le_sum fun x _ => ?_)).trans (by simp)
    rcases hd a.1 (fun j => (x j, y j)) with e|e
    · simp [g, e]
    · simp [g, e]
end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Duality ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
section ShortEntry
variable {x y : K} {a b : ℝ}
lemma ShortEntry.mono (h : ShortEntry a x) (g : a ≤ b) : ShortEntry b x :=
  fun k => ⟨(h k).1, fun σ => ((h k).2 σ).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) g)⟩
lemma ShortEntry.mul (h : ShortEntry a x) (g : ShortEntry b y) : ShortEntry (a+b) (x*y) :=
  fun k => ⟨(h k).1.mul (g k).1, fun σ => by
    rw [map_mul,norm_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul ((h k).2 σ) ((g k).2 σ) (norm_nonneg _) (by positivity)⟩
lemma ShortEntry.one : ShortEntry 0 (1 : K) := fun _ => ⟨isIntegral_one,by simp⟩
lemma ShortEntry.zero (a) : ShortEntry a (0 : K) :=
  fun _ => ⟨isIntegral_zero,fun _ => by simp only [map_zero,norm_zero]; positivity⟩
lemma ShortEntry.int (n : ℤ) (h : |(n:ℝ)| ≤ 2^a) : ShortEntry a (n : K) :=
  fun _ => ⟨isIntegral_intCast _,fun _ => by simpa using h⟩
lemma ShortEntry.sum [Fintype I] (f : I → K) (h : ∀ i, ShortEntry a (f i)) :
    ShortEntry (bits I + a) (∑ i, f i) := by
  intro k
  refine ⟨IsIntegral.sum _ (fun i _ => (h i k).1), fun σ => ?_⟩
  rw [map_sum,Real.rpow_add (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ∑ _ : I, (2:ℝ)^a :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (h i k).2 σ)
    _ = _ * _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits I) (by positivity)
end ShortEntry
section DualBound
variable {A B : Set (Obj K S)} {c b c' b' : ℝ}
variable {x : Obj K S}
lemma DualBound.tests (h : DualBound A c b x) (r : Raw K S) [Fintype r.X]
    (he : r.obj = x) : Tests A c b r.lay r.val :=
  h _ _ _ he
lemma Tests.zero (A : Set (Obj K S)) (c b : ℝ) [Fintype X] (L : Layout S X) :
    Tests A c b L (0 : X → K) :=
  ⟨∅,by simpa using Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) b,by simp,by simp⟩
lemma DualBound.zero (A : Set (Obj K S)) (c b : ℝ) : DualBound A c b 0 := by
  intro X _ L t e
  have : t = 0 := Raw.obj_zero.mp e
  rw [this]
  exact Tests.zero ..
lemma Tests.of_family {J : Type*} [Fintype X] {L : Layout S X} {t : X → K}
    (u : Finset J) (w : J → X → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (hw : ∀ i ∈ u, (Raw.of L (w i)).obj ∈ A)
    (h : ∀ f : X → K, (∀ x, ShortEntry c (f x)) →
      (∀ i ∈ u, ∑ x, f x * w i x = 0) → ∑ x, f x * t x = 0) :
    Tests A c b L t := by
  refine ⟨u.image w,(Nat.cast_le.mpr Finset.card_image_le).trans hb,
    ?_,fun f ht g => h f ht fun _ hi => g _ (Finset.mem_image_of_mem _ hi)⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact hw _ hi
lemma Tests.ticket [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) : DualBound A c b (Raw.of L t).obj := by
  intro Y fy M s he
  by_cases z : (Raw.of M s).obj = 0
  · exact DualBound.zero A c b _ M s z
  obtain ⟨e,hl,hv⟩ := Raw.iso_of he z
  change Y ≃ X at e
  change M.Local L e at hl
  change ∀ y, s y = t (e y) at hv
  obtain ⟨W,hb,hw,h⟩ := h
  refine Tests.of_family W (fun w y => w (e y)) hb ?_ ?_
  · intro w hwi
    have eq : (Raw.of M (fun y => w (e y))).obj = (Raw.of L w).obj :=
      Raw.obj_eq.mpr (.inl ⟨e,hl,fun _ => rfl⟩)
    rw [eq]
    exact hw _ hwi
  · intro f ht g
    simp_rw [hv]
    rw [← e.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    refine h _ (fun _ => ht _) ?_
    intro w hwi
    rw [← e.sum_comp]
    simpa using g _ hwi
lemma ticket_obj [Fintype X] (L : Layout S X) (t : X → K) :
    DualBound A c b (Raw.of L t).obj ↔ Tests A c b L t :=
  ⟨fun h => h _ _ _ rfl, Tests.ticket⟩
lemma DualBound.refl (h : x ∈ A) (c : ℝ) : DualBound A c 0 x :=
  fun _ _ _ t e => ⟨{t},by simp,by simpa [e],fun _ _ g => g _ (by simp)⟩
lemma DualBound.mono (h : DualBound A c b x)
    (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    DualBound B c' b' x := by
  intro X _ L t e
  obtain ⟨W,hw,hA,g⟩ := h _ _ _ e
  exact ⟨W,hw.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb),
    fun _ hw => hab (hA _ hw), fun f ht => g f (fun x => (ht x).mono hc)⟩
lemma DualBound.prune (h : DualBound A c b x)
    (g : ∀ y ∈ A, y ≠ 0 → y.supp ⊆ x.supp → y ∈ B) :
    DualBound B c b x := by
  by_cases z : x = 0
  · exact z.symm ▸ DualBound.zero B c b
  intro X _ L t e
  obtain ⟨W,hw,hA,h⟩ := h _ _ _ e
  refine ⟨W.filter (· ≠ 0),
    (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hw,
    ?_,fun f ht r => h f ht ?_⟩
  · intro w hwi
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hwi
    refine g _ (hA _ hm) (Raw.obj_ne.mpr hz) ?_
    subst x
    rw [Obj.supp_obj z]
    exact Obj.supp_obj_le _
  · intro w hm
    by_cases hz : w = 0
    · simp [hz]
    · exact r w (Finset.mem_filter.mpr ⟨hm,hz⟩)
lemma Tests.mono [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    Tests B c' b' L t :=
  (h.ticket.mono hab hc hb) _ _ _ rfl
lemma Tests.trans [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t)
    (g : ∀ w, (Raw.of L w).obj ∈ A → Tests B c b' L w) :
    Tests B c (b+b') L t := by
  obtain ⟨W,hw,hA,h⟩ := h
  choose W' hw' hB hg using fun w : W => g w (hA w w.prop)
  refine ⟨Finset.univ.biUnion W',?_, ?_,fun f ht r => h f ht ?_⟩
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    refine (Nat.cast_le.mpr Finset.card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun w _ => hw' w)).trans ?_
    simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hw
      (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) b')
  · intro z hz
    obtain ⟨w,_,h⟩ := Finset.mem_biUnion.mp hz
    exact hB w _ h
  · intro w hm
    exact hg ⟨w,hm⟩ f ht fun z hz => r z (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hz⟩)
lemma DualBound.trans (h : DualBound A c b x)
    (g : ∀ y ∈ A, DualBound B c b' y) :
    DualBound B c (b+b') x := by
  intro X _ L t e
  exact (h _ _ _ e).trans fun _ hw => g _ hw _ _ _ rfl
lemma Tests.of_sum {I : Type*} [Fintype X] (L : Layout S X) (t : X → K)
    (u : Finset I) (w : I → X → K) (d : I → K)
    (hb : (u.card : ℝ) ≤ 2^b)
    (e : ∀ i, t i = ∑ j ∈ u, d j * w j i)
    (h : ∀ j ∈ u, (Raw.of L (w j)).obj ∈ A) :
    Tests A c b L t := by
  refine Tests.of_family u w hb h ?_
  intro f _ g
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp_rw [mul_left_comm (f _) (d j)]
  rw [← Finset.mul_sum,g _ hj,mul_zero]
lemma DualBound.map (h : DualBound A c b x) (f : S → S') :
    DualBound (Obj.map f '' A) c b (Obj.map f x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  change DualBound _ _ _ (Raw.of (r.lay.map f) r.val).obj
  refine Tests.ticket ?_
  obtain ⟨W,hw,hA,hg⟩ := h.tests r rfl
  exact ⟨W,hw,fun w hm => ⟨_,hA w hm,rfl⟩,hg⟩
end DualBound
section
variable {A B : Alpha K S} {x y : Obj K S} {m n : ℕ}
lemma word_single (h : (m,x) ∈ A) (hm : 0 < m) : x ∈ Words A m :=
  ⟨Unit, inferInstance, fun _ => m, fun _ => x, fun _ => hm, fun _ => h, by simp, by simp⟩
lemma word_mul (h : x ∈ Words A m) (g : y ∈ Words A n) :
    x*y ∈ Words A (m+n) := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  obtain ⟨J,_,l',w',hl',hw',rfl,rfl⟩ := g
  exact ⟨I ⊕ J,inferInstance,Sum.elim l l',Sum.elim w w',
    Sum.rec hl hl',Sum.rec hw hw',by simp,by simp⟩
lemma word_one : (1 : Obj K S) ∈ Words A 0 :=
  ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim,fun i => i.elim,by simp,by simp⟩
lemma word_pow (h : x ∈ Words A m) (n : ℕ) : x^n ∈ Words A (m*n) := by
  induction n with
  | zero => rw [pow_zero,mul_zero]; exact word_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact word_mul ih h
lemma words_mul (A : Alpha K S) (m n : ℕ) :
    Words A m * Words A n ⊆ Words A (m+n) := by
  rintro _ ⟨_,h,_,g,rfl⟩; exact word_mul h g
lemma words_mono (h : A ⊆ B) : Words A n ⊆ Words B n :=
  fun _ ⟨I,_,l,w,hl,hw,h1,h2⟩ =>
    ⟨I,inferInstance,l,w,hl,fun i => h (hw i),h1,h2⟩
lemma word_induction {p : ℕ → Obj K S → Prop} (h : x ∈ Words A n)
    (one : p 0 1)
    (atom : ∀ m x, 0 < m → (m,x) ∈ A → p m x)
    (mul : ∀ m x n y, p m x → p n y → p (m+n) (x*y)) : p n x := by
  obtain ⟨I,_,l,w,hl,hw,rfl,rfl⟩ := h
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact mul _ _ _ _ (atom _ _ (hl i) (hw i)) ih
lemma word_prod {J : Type*} (s : Finset J) (l : J → ℕ) (w : J → Obj K S)
    (h : ∀ i ∈ s, w i ∈ Words A (l i)) :
    (∏ i ∈ s, w i) ∈ Words A (∑ i ∈ s, l i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact word_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact word_mul h.1 (ih h.2)
public def Alpha.generators (A : Alpha K S) : Set (Multiplicative ℕ × Obj K S) :=
  (fun p => (Multiplicative.ofAdd p.1,p.2)) '' (A ∩ {p | 0 < p.1})
lemma Alpha.generators_finite (h : A.Finite) : A.generators.Finite :=
  (h.inter_of_left _).image _
lemma words_iff :
    x ∈ Words A m ↔ (Multiplicative.ofAdd m,x) ∈ Submonoid.closure A.generators := by
  constructor
  · intro h
    refine word_induction (p := fun m x => (Multiplicative.ofAdd m, x) ∈ Submonoid.closure A.generators) h ?_ ?_ ?_
    · exact Submonoid.one_mem _
    · exact fun i x hi hx => Submonoid.subset_closure ⟨(i,x),⟨hx,hi⟩,rfl⟩
    · exact fun _ _ _ _ h g => Submonoid.mul_mem _ h g
  · intro h
    refine Submonoid.closure_induction (motive := fun i _ => i.2 ∈ Words A i.1.toAdd) ?_ ?_ ?_ h
    · rintro _ ⟨⟨i,x⟩,⟨hx,hi⟩,rfl⟩
      exact word_single hx hi
    · exact word_one
    · exact fun _ _ _ _ h g => word_mul h g
lemma words_zero (A : Alpha K S) : Words A 0 = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr word_one)
  rintro x ⟨I,_,l,w,hl,_,h,rfl⟩
  have : IsEmpty I :=
    ⟨fun i => (hl i).ne' (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)|>.mp h i (Finset.mem_univ _))⟩
  simp
lemma words_empty (hm : 0 < m) : Words (∅ : Alpha K S) m = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨I,_,l,w,_,hw,rfl,rfl⟩
  have : IsEmpty I := ⟨hw⟩
  simp at hm
lemma word_union (h : x ∈ Words (A ∪ B) m) :
    ∃ i j, i+j=m ∧ x ∈ Words A i * Words B j := by
  refine word_induction (p := fun m x => ∃ i j, i + j = m ∧ x ∈ Words A i * Words B j) h ?_ ?_ ?_
  · exact ⟨_,_,zero_add _,_,word_one,_,word_one,one_mul _⟩
  · rintro n x hn (g|g)
    · exact ⟨_,_,add_zero _,_,word_single g hn,_,word_one,mul_one _⟩
    · exact ⟨_,_,zero_add _,_,word_one,_,word_single g hn,one_mul _⟩
  · rintro _ _ _ _ ⟨i,j,rfl,a,ha,b,hb,rfl⟩ ⟨k,l,rfl,c,hc,d,hd,rfl⟩
    exact ⟨i+k,j+l,add_add_add_comm ..,_,word_mul ha hc,_,word_mul hb hd,mul_mul_mul_comm ..⟩
lemma word_singleton (h : x ∈ Words {(n,y)} m) :
    ∃ k ≤ m, m = n*k ∧ x = y^k := by
  refine word_induction (p := fun m x => ∃ k ≤ m, m = n * k ∧ x = y ^ k) h ?_ ?_ ?_
  · exact ⟨0,le_rfl,(mul_zero _).symm,(pow_zero _).symm⟩
  · intro m x hm hx
    have e := Prod.mk.inj (Set.mem_singleton_iff.mp hx)
    rw [e.1,e.2]
    exact ⟨1,e.1 ▸ hm,(mul_one _).symm,(pow_one _).symm⟩
  · rintro _ _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,rfl,rfl⟩
    exact ⟨i+j, Nat.add_le_add hi hj,(mul_add ..).symm,(pow_add ..).symm⟩
lemma goods_of_word {U : Set (Obj K S)} (h : x ∈ Words (Packets U) m) : (m,x) ∈ Packets U := by
  refine word_induction h ?_ (fun _ _ _ h => h) ?_
  · exact ⟨1,by simp,.refl _⟩
  · rintro m x n y ⟨a,ha,g⟩ ⟨b,hb,j⟩
    exact ⟨_,pow_add U m n ▸ Set.mul_mem_mul ha hb,g.mul j⟩
lemma Packets.mono {U V : Set (Obj K S)} (h : U ⊆ V) : Packets U ⊆ Packets V :=
  fun _ ⟨x,hx,g⟩ => ⟨x, Set.pow_subset_pow_left h hx,g⟩
end
section
public def Raw.Light (r : Raw K S) (c : ℝ) : Prop :=
  ∃ d : K, d ≠ 0 ∧ ∀ i, ShortEntry (c - bits r.X) (d * r.val i)
public def Obj.Light (x : Obj K S) (c : ℝ) : Prop :=
  ∃ r : Raw K S, r.obj = x ∧ r.Light c
variable {x y : Obj K S} {a b c : ℝ}
lemma Obj.light_obj {r : Raw K S} : r.obj.Light c ↔ r.Light c := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,e,d,hd,h⟩
  refine ⟨d,hd,fun i => ?_⟩
  rcases Raw.obj_eq.mp e.symm with ⟨f,_,hv⟩|⟨z,_⟩
  · rw [bits_congr f,hv]
    exact h _
  · rw [z,Pi.zero_apply,mul_zero]
    exact ShortEntry.zero _
lemma Obj.Light.mono (h : x.Light a) (hab : a ≤ b) : x.Light b :=
  let ⟨r,e,d,hd,g⟩ := h
  ⟨r,e,d,hd,fun i => (g i).mono (by gcongr)⟩
lemma Obj.Light.zero (a : ℝ) : (0 : Obj K S).Light a :=
  ⟨Raw.zero K S,rfl,1,one_ne_zero,fun i => by rw [one_mul]; exact ShortEntry.zero _⟩
lemma Obj.Light.one : (1 : Obj K S).Light 0 :=
  ⟨Raw.one K S,rfl,1,one_ne_zero,fun _ => by
    change ShortEntry (0 - bits Unit) (1 * (1 : K))
    rw [bits_subsingleton,sub_zero,one_mul]
    exact ShortEntry.one⟩
lemma Obj.Light.mul (h : x.Light a) (g : y.Light b) : (x*y).Light (a+b) := by
  obtain ⟨r,rfl,d,hd,u⟩ := h
  obtain ⟨s,rfl,e,he,v⟩ := g
  refine ⟨r.prod s,rfl,d*e,mul_ne_zero hd he,?_⟩
  rintro ⟨i,j⟩
  have : Nonempty r.X := ⟨i⟩
  have : Nonempty s.X := ⟨j⟩
  change ShortEntry (a+b - bits (r.X × s.X)) ((d*e)*(r.val i * s.val j))
  rw [bits_prod, add_sub_add_comm, mul_mul_mul_comm]
  exact (u i).mul (v j)
lemma Obj.Light.pow (h : x.Light a) (n : ℕ) : (x^n).Light (a*n) := by
  induction n with
  | zero => simpa using (Obj.Light.one (K:=K) (S:=S))
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h
open NumberField in
lemma Obj.exists_light (x : Obj K S) : ∃ a : ℝ, 0 ≤ a ∧ x.Light a := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases k : NumberField K
  swap
  · exact ⟨0,le_rfl,r,rfl,1,one_ne_zero,fun _ h => (k h).elim⟩
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) r.val
  let D := algebraMap (𝓞 K) K d.val
  have hd : D ≠ 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).not.mpr (nonZeroDivisors.ne_zero d.prop)
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun j : r.X × (K →+* ℂ) => ‖j.2 (D * r.val j.1)‖)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
  refine ⟨n + bits r.X, add_nonneg (by positivity) (bits_nonneg _), r, rfl, D, hd, ?_⟩
  intro i
  rw [add_sub_cancel_right]
  refine fun _ => ⟨?_,fun σ => ?_⟩
  · obtain ⟨z,hz⟩ := h i
    rw [Algebra.smul_def] at hz
    exact hz ▸ z.prop
  · rw [Real.rpow_natCast]
    exact (hC (Set.mem_range_self (i,σ))).trans hn.le
private lemma pierce [Fintype X] (t : X → K) (W : Finset (X → K))
    (h : ∀ f : X → K, (∀ x, ShortEntry (c+a) (f x)) →
      (∀ w ∈ W, ∑ x, f x * w x = 0) → ∑ x, f x * t x = 0)
    (r : Raw K S) [Fintype r.X] (hr : r.obj.Light a)
    (f : X → r.X → K) (hf : ∀ i j, ShortEntry c (f i j))
    (hw : ∀ w ∈ W, ∑ i, ∑ j, f i j * (w i * r.val j) = 0) :
    ∑ i, ∑ j, f i j * (t i * r.val j) = 0 := by
  obtain ⟨d,hd,g⟩ := Obj.light_obj.mp hr
  let F i := ∑ j, f i j * (d * r.val j)
  have eq (w : X → K) : ∑ i, F i * w i =
      d * ∑ i, ∑ j, f i j * (w i * r.val j) := by
    simp only [F,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
  rw [← eq]
  refine h F (fun i => ?_) (fun w hm => by rw [eq,hw _ hm,mul_zero])
  exact (ShortEntry.sum _ (fun j => (hf i j).mul (g j))).mono (by linarith)
lemma DualBound.mul {A B : Set (Obj K S)} {p q : ℝ}
    (h : DualBound A (c+a) p x) (g : DualBound B (c+b) q y)
    (ha : y.Light a) (hb : ∀ z ∈ A, z.Light b) :
    DualBound (A*B) c (p+q) (x*y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨U,hu,hm,H⟩ := h.tests r rfl
  obtain ⟨V,hv,hn,G⟩ := g.tests s rfl
  change DualBound _ _ _ (Raw.of (r.lay.prod s.lay) (tmul r.val s.val)).obj
  refine Tests.ticket (Tests.of_family (U ×ˢ V) (fun w => tmul w.1 w.2) ?_ ?_ ?_)
  · rw [Finset.card_product,Nat.cast_mul,Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hu hv (by positivity) (by positivity)
  · rintro ⟨u,v⟩ e
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp e
    exact Set.mul_mem_mul (hm _ hu) (hn _ hv)
  · intro f hf hw
    rw [Fintype.sum_prod_type]
    refine pierce _ _ H s ha (fun i j => f (i,j)) (fun _ _ => hf _) ?_
    intro u hu
    rw [Finset.sum_comm]
    simp_rw [mul_comm (u _) (s.val _)]
    refine pierce _ _ G (Raw.of r.lay u) (hb _ (hm _ hu))
      (fun j i => f (i,j)) (fun _ _ => hf _) ?_
    intro v hv
    have eq := hw (u,v) (Finset.mem_product.mpr ⟨hu,hv⟩)
    rw [Fintype.sum_prod_type] at eq
    rw [Finset.sum_comm]
    simp_rw [mul_comm (v _) _]
    exact eq
lemma words_light {A : Alpha K S} (h : A.Finite) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, ∀ x ∈ Words A n, x.Light (R*n) := by
  choose a _ ha using Obj.exists_light (K:=K) (S:=S)
  obtain ⟨C,hC⟩ := (h.image (fun p => a p.2)).bddAbove
  let R := max 0 C
  have hR : 0 ≤ R := le_max_left ..
  refine ⟨R,hR,fun n x g => ?_⟩
  refine word_induction (p := fun n x => x.Light (R * ↑n)) g ?_ ?_ ?_
  · simpa using (Obj.Light.one (K:=K) (S:=S))
  · intro m x hm hx
    exact (ha x).mono (((hC ⟨(m,x),hx,rfl⟩).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right hR (by exact_mod_cast hm)))
  · intro _ _ _ _ a b
    rw [Nat.cast_add,mul_add]
    exact a.mul b
end
public def Single (A : Alpha K S) (m : ℕ) (x : Obj K S) (p : ℝ) : Prop :=
  ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧ ∀ c, DualBound (Words D m) c p x
public def Complete (A : Alpha K S) : Prop :=
  ∀ m, 0 < m → ∀ x, ∃ p, 0 ≤ p ∧ Single A m x p
namespace Single
variable {A B : Alpha K S} {m n : ℕ} {x y : Obj K S} {p q : ℝ}
lemma mono (h : Single A m x p) (g : A ⊆ B) (l : p ≤ q) : Single B m x q :=
  let ⟨D,f,s,t⟩ := h
  ⟨D,f,s.trans g,fun c => (t c).mono (by rfl) le_rfl l⟩
lemma one (A : Alpha K S) : Single A 0 1 0 :=
  ⟨∅,Set.finite_empty,Set.empty_subset _,DualBound.refl word_one⟩
lemma zero (A : Alpha K S) (m : ℕ) (p : ℝ) : Single A m 0 p :=
  ⟨∅,Set.finite_empty,Set.empty_subset _, fun _ => DualBound.zero _ _ _⟩
lemma atom (h : (m,x) ∈ A) (hm : 0 < m) : Single A m x 0 :=
  ⟨{(m,x)},Set.finite_singleton _,Set.singleton_subset_iff.mpr h,
    DualBound.refl (word_single rfl hm)⟩
lemma mul (h : Single A m x p) (g : Single A n y q) :
    Single A (m+n) (x*y) (p+q) := by
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨E,f',s',t'⟩ := g
  obtain ⟨_,_,ha⟩ := y.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D ∪ E,f.union f',Set.union_subset s s',fun c =>
    ((t _).mul (c := c) (t' _) ha (hb m)).mono ?_ le_rfl le_rfl⟩
  rintro _ ⟨_,a,_,b,rfl⟩
  exact word_mul (words_mono Set.subset_union_left a)
    (words_mono Set.subset_union_right b)
lemma word (h : x ∈ Words A m) : Single A m x 0 := by
  refine word_induction h (one _) (fun _ _ hm h => atom h hm)
    (fun _ _ _ _ h g => ?_)
  simpa using h.mul g
lemma pow (h : Single A m x p) (n : ℕ) : Single A (m*n) (x^n) (p*n) := by
  induction n with
  | zero => simpa using one A
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h
lemma powers (h : Single A m x p) :
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ n c, DualBound (Words D (m*n)) c (p*n) (x^n) := by
  obtain ⟨D,f,s,t⟩ := h
  obtain ⟨_,_,ha⟩ := x.exists_light
  obtain ⟨_,_,hb⟩ := words_light f
  refine ⟨D,f,s,?_⟩
  intro n
  induction n with
  | zero =>
    rw [pow_zero,mul_zero,Nat.cast_zero,mul_zero]
    exact DualBound.refl word_one
  | succ n ih =>
    intro c
    rw [pow_succ,Nat.mul_succ,Nat.cast_succ,mul_add,mul_one]
    exact ((ih _).mul (t _) ha (hb _)).mono (words_mul ..) le_rfl le_rfl
lemma of_finite {U : Set (Obj K S)}
    (hf : U.Finite) (h : ∀ c, DualBound U c p x)
    (g : ∀ z ∈ U, Single A m z q) :
    Single A m x (p+q) := by
  choose D f s t using fun i : U => g i i.prop
  let : Finite U := hf
  refine ⟨⋃ i, D i, Set.finite_iUnion f, Set.iUnion_subset s,fun c =>
    (h c).trans fun z hz =>
      (t ⟨z,hz⟩ c).mono (words_mono (Set.subset_iUnion _ _)) le_rfl le_rfl⟩
lemma of_sum [Finite X] (L : Layout S X) (t : X → K)
    [Fintype I] (w : I → X → K) (d : I → K)
    (e : ∀ i, t i = ∑ j, d j * w j i)
    (h : ∀ j, Single A m (Raw.of L (w j)).obj q) :
    Single A m (Raw.of L t).obj (bits I + q) := by
  let := Fintype.ofFinite X
  exact of_finite (Set.finite_range (fun j => (Raw.of L (w j)).obj)) (fun c =>
    Tests.ticket (Tests.of_sum L t Finset.univ w d (by simpa using card_le_rpow_bits I)
      e (fun j _ => Set.mem_range_self j))) (by rintro _ ⟨j,rfl⟩; exact h j)
end Single
lemma complete_of_basis {A : Alpha K S}
    (h : ∀ m, 0 < m → ∀ {X} [Finite X] (L : Layout S X) i,
      ∃ d : K, d ≠ 0 ∧ (m, (Raw.of L (fun j => if j = i then d else 0)).obj) ∈ A) :
    Complete A := by
  intro m hm x
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  choose d hd hmem using h m hm r.lay
  refine ⟨bits r.X + 0,add_nonneg (bits_nonneg _) le_rfl,
    Single.of_sum r.lay r.val _ (fun i => r.val i / d i) ?_
      (fun i => Single.atom (hmem i) hm)⟩
  intro i
  simp [hd]
lemma Live.complete {V : Set (Obj K S)} (h : Live V) :
    Complete (Packets V) := by
  obtain ⟨x,hx,z⟩ := h
  refine complete_of_basis ?_
  intro m _ X _ L i
  exact ⟨1,one_ne_zero,x^m,Set.pow_mem_pow hx,
    Obj.Res.pure (pow_ne_zero _ z)
      (Layout.pure_eq (M := L) L.local_id (fun _ _ _ _ => L.refl _ _))⟩
lemma Obj.leftInverse_map {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (Obj.map (K:=K) g) (Obj.map f) :=
  fun x => by rw [Obj.map_map, h.id, Obj.map_id]
public def Alpha.pre (A : Alpha K S') (f : S → S') : Alpha K S :=
  {p | (p.1,Obj.map f p.2) ∈ A}
lemma Alpha.finite_pre {A : Alpha K S'} {f : S → S'} {g : S' → S}
    (ha : A.Finite) (h : Function.LeftInverse g f) : (A.pre f).Finite := by
  refine (ha.image (fun p => (p.1,Obj.map g p.2))).subset ?_
  rintro ⟨n,x⟩ hx
  exact ⟨(n,Obj.map f x),hx, Prod.ext rfl (Obj.leftInverse_map h _)⟩
lemma word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} (hx : x ≠ 0) {A : Alpha K S'} {m : ℕ}
    (w : Obj.map f x ∈ Words A m) : x ∈ Words (A.pre f) m := by
  obtain ⟨I,_,l,o,hl,ho,len,e⟩ := w
  refine ⟨I,inferInstance,l,fun i => Obj.map g (o i),hl,?_,len,
    by rw [← map_prod,e]; exact Obj.leftInverse_map h _⟩
  intro i
  have sup : (o i).supp ⊆ (Obj.map f x).supp :=
    Obj.supp_of_dvd (by simpa using hx)
      (by rw [← e]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  rw [Obj.supp_map] at sup
  have fi : Set.EqOn (f ∘ g) id (o i).supp := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := sup ha
    exact congrArg f (h _)
  change (l i,Obj.map f (Obj.map g (o i))) ∈ A
  rw [Obj.map_map,Obj.map_congr fi,Obj.map_id]
  exact ho _
lemma DualBound.unmap {A : Set (Obj K S')} {B : Set (Obj K S)}
    {x : Obj K S} {f : S → S'} {c b : ℝ}
    (t : DualBound A c b (Obj.map f x))
    (g : ∀ y : Obj K S, y ≠ 0 → Obj.map f y ∈ A → y ∈ B) :
    DualBound B c b x := by
  let D := {y | Obj.map f y ∈ A}
  have u : DualBound D c b x :=
    fun _ _ L w e => t _ (L.map f) w (congrArg (Obj.map f) e)
  exact u.prune fun y h z _ => g y z h
lemma DualBound.word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} {A : Alpha K S'} {m : ℕ} {c b : ℝ}
    (t : DualBound (Words A m) c b (Obj.map f x)) :
    DualBound (Words (A.pre f) m) c b x :=
  t.unmap (fun _ z => TensorPrice.word_unmap h z)
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Composition ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
variable {A B C : Alpha K S} {r : ℝ} {m : ℕ} {x : Obj K S}
public def Rate (A : Alpha K S) (m : ℕ) (x : Obj K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ n in atTop,
        DualBound (Words D (m*n)) (c * (m*n : ℕ)) ((r+ε) * (m*n : ℕ)) (x^n)
public def Elastic (A B : Alpha K S) (r : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
    ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
      ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∀ x ∈ Words B n,
        DualBound (Words D n) (c*N) (r*n + ε*N) x
lemma Elastic.empty (A : Alpha K S) (r : ℝ) : Elastic A ∅ r := by
  intro c _ ε he
  refine ⟨∅,Set.finite_empty,Set.empty_subset _,Eventually.of_forall ?_⟩
  intro N n _ x h
  cases n with
  | succ n =>
    rw [words_empty (Nat.succ_pos _)] at h
    exact h.elim
  | zero =>
    simp only [words_zero,Set.mem_singleton_iff] at h
    subst x
    rw [Nat.cast_zero,mul_zero,zero_add]
    exact (DualBound.refl word_one _).mono Set.Subset.rfl le_rfl (by positivity)
lemma Elastic.union (h : Elastic A B r) (g : Elastic A C r) (hf : C.Finite) :
    Elastic A (B ∪ C) r := by
  obtain ⟨a,ha,light⟩ := words_light hf
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h (c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,hb,l⟩ := words_light fd
  obtain ⟨E,fe,se,u⟩ := g (c+b) (by positivity) (ε/2) (by positivity)
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [t,u] with N t u
  intro n hn x hx
  obtain ⟨i,j,rfl,y,hy,z,hz,rfl⟩ := word_union hx
  have hi : i ≤ N := by omega
  have hj : j ≤ N := by omega
  specialize t i hi y hy
  specialize u j hj z hz
  rw [add_mul] at t u
  refine (t.mul u ((light _ _ hz).mono (by gcongr))
    (fun _ h => (l _ _ h).mono (by gcongr))).mono ?_ le_rfl ?_
  · rintro _ ⟨_,p,_,q,rfl⟩
    exact word_mul (words_mono Set.subset_union_left p)
      (words_mono Set.subset_union_right q)
  · rw [Nat.cast_add]
    apply le_of_eq; ring
lemma Rate.elastic (h : Rate A m x r) (hc : Complete A)
    (hm : 0 < m) (hr : 0 ≤ r) : Elastic A {(m,x)} r := by
  intro c hpos ε he
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,e⟩ := u.powers
  obtain ⟨M,hM⟩ := exists_nat_gt (p/ε)
  rw [div_lt_iff₀ he, mul_comm _ ε] at hM
  have hMp : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; simp at hM; linarith)
  obtain ⟨D,fd,sd,d⟩ := h (c*M) (by positivity) ε he
  obtain ⟨N₀,d'⟩ := eventually_atTop.1 d
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (M*N₀)] with N hN
  intro n hn y hy
  obtain ⟨k,hk,rfl,rfl⟩ := word_singleton hy
  rcases le_total (M*k) N with z|z
  · refine (e k _).mono (words_mono Set.subset_union_right) le_rfl ?_
    calc
      _ ≤ ε * M * k := by gcongr
      _ = ε * (M*k : ℕ) := by push_cast; ring
      _ ≤ ε * N := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have big := Nat.le_of_mul_le_mul_left (hN.trans z) hMp
    refine (d' k big).mono (words_mono Set.subset_union_left) ?_ ?_
    · rw [mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (z.trans (Nat.mul_le_mul_left _ hk))) hpos.le
    · rw [add_mul]
      gcongr
lemma elastic_of (hc : Complete A) (hr : 0 ≤ r)
    (hf : B.Finite) (h : ∀ m x, (m,x) ∈ B → 0 < m → Rate A m x r) :
    Elastic A B r := by
  induction B,hf using Set.Finite.induction_on with
  | empty => exact Elastic.empty A r
  | @insert p B _ hf ih =>
    obtain ⟨m,x⟩ := p
    specialize ih (fun m y hy => h m y (Set.mem_insert_of_mem _ hy))
    rcases Nat.eq_zero_or_pos m with z|hm
    · subst m
      intro c hc ε he
      obtain ⟨D,f,s,t⟩ := ih c hc ε he
      refine ⟨D,f,s,?_⟩
      filter_upwards [t] with N t
      rintro n hn y ⟨I,fi,l,w,hl,hw,rfl,rfl⟩
      refine t _ hn _ ⟨I,fi,l,w,hl,fun i => ?_,rfl,rfl⟩
      rcases hw i with e|e
      · exact ((hl i).ne' (Prod.mk.inj e).1).elim
      · exact e
    · rw [← Set.singleton_union]
      exact ((h _ _ (Set.mem_insert _ _) hm).elastic hc hm hr).union ih hf
lemma rate_multiples (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ D : Alpha K S, D.Finite ∧ D ⊆ A ∧
        ∀ᶠ n in atTop,
          DualBound (Words D (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  obtain ⟨p,hp,u⟩ := hc m hm x
  obtain ⟨E,fe,se,v⟩ := u.powers
  obtain ⟨a,ha,la⟩ := x.exists_light
  intro c hc ε he
  obtain ⟨J,hJ,D,fd,sd,t⟩ := h (2*c+a) (by positivity) (ε/2) (by positivity)
  obtain ⟨b,_,lb⟩ := words_light fd
  obtain ⟨n₀,t'⟩ := eventually_atTop.1 t
  obtain ⟨M,hM⟩ := exists_nat_gt ((p*J)/(ε/2))
  rw [div_lt_iff₀ (by positivity : 0 < ε/2), mul_comm _ (ε/2)] at hM
  refine ⟨D ∪ E,fd.union fe,Set.union_subset sd se,?_⟩
  filter_upwards [eventually_ge_atTop (n₀*J),eventually_ge_atTop J,eventually_ge_atTop M]
    with N hn hn' hm'
  obtain ⟨n,i,hni,hi,hmin,hpos⟩ :
      ∃ n i, N = J*n + i ∧ i < J ∧ n₀ ≤ n ∧ 0 < n :=
    ⟨N/J,N%J,(Nat.div_add_mod _ _).symm,Nat.mod_lt _ hJ,
      (Nat.le_div_iff_mul_le hJ).mpr hn, Nat.div_pos hn' hJ⟩
  subst N
  let L := m * (J*n+i)
  have bound : i ≤ J*n := le_trans hi.le (Nat.le_mul_of_pos_right _ hpos)
  rw [pow_add,zero_add]
  have prec :
      c * L + a * i ≤ (2*c+a) * (m * (J*n) : ℕ) := by
    rw [add_mul]
    apply add_le_add
    · have g : L ≤ 2 * (m * (J*n)) := by
        rw [two_mul, ← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)
      rw [mul_comm 2 c,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact_mod_cast g
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (bound.trans (Nat.le_mul_of_pos_left _ hm))) ha
  refine (((t' n hmin).mono Set.Subset.rfl prec le_rfl).mul (v i _)
    (la.pow i) (lb _)).mono ?_ le_rfl ?_
  · rw [Nat.mul_add]
    rintro _ ⟨_,g,_,k,rfl⟩
    exact word_mul (words_mono Set.subset_union_left g)
      (words_mono Set.subset_union_right k)
  · calc
      _ ≤ ε/2 * L + ε/2 * L := by
        apply add_le_add
        · unfold L
          gcongr; omega
        · refine le_trans (b := p*J) (by gcongr) (hM.le.trans ?_)
          have : M ≤ L := hm'.trans (Nat.le_mul_of_pos_left _ hm)
          gcongr
      _ = ε * L := by ring
lemma rate_splice (hc : Complete A) (hm : 0 < m)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ J : ℕ, 0 < J ∧ ∃ B : Alpha K S, B.Finite ∧
        (∀ n y, (n,y) ∈ B → 0 < n → Rate A n y ε) ∧
        ∀ᶠ n in atTop,
          DualBound (Words B (m*(J*n))) (c * (m*(J*n) : ℕ)) (ε * (m*(J*n) : ℕ)) (x^(J*n))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c hpos ε he
  obtain ⟨J,hJ,B,fb,g,t⟩ := h c hpos (ε/3) (by positivity)
  obtain ⟨D,fd,sd,u⟩ := elastic_of hc (by positivity : 0 ≤ ε/3) fb g
    c hpos (ε/3) (by positivity)
  obtain ⟨N,u'⟩ := eventually_atTop.mp u
  refine ⟨J,hJ,D,fd,sd,?_⟩
  filter_upwards [t,eventually_ge_atTop N] with n tn hn
  have hl : N ≤ m*(J*n) :=
    (hn.trans (Nat.le_mul_of_pos_left _ hJ)).trans (Nat.le_mul_of_pos_left _ hm)
  exact (tn.trans (u' _ hl _ le_rfl)).mono Set.Subset.rfl le_rfl (by apply le_of_eq; ring)
lemma Rate.mono {s : ℝ} (h : Rate A m x r) (f : A ⊆ B) (g : r ≤ s) :
    Rate B m x s := by
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨D,fd,sd.trans f,t.mono fun _ tn => tn.mono Set.Subset.rfl le_rfl (by gcongr)⟩
lemma Single.rate (h : Single A m x (r*m)) : Rate A m x r := by
  intro c _ ε he
  obtain ⟨D,fd,sd,t⟩ := h.powers
  refine ⟨D,fd,sd,Eventually.of_forall fun n =>
    (t _ _).mono Set.Subset.rfl le_rfl ?_⟩
  rw [mul_assoc,Nat.cast_mul]
  gcongr
  linarith
lemma rate_zero (A : Alpha K S) (m : ℕ) : Rate A m 0 0 :=
  (Single.zero _ _ _).rate
lemma rate_of_exact (hc : Complete A) (hm : 0 < m)
    (h : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, 0 < J ∧
      Single A (m*J) (x^J) (ε * (m*J : ℕ))) :
    Rate A m x 0 := by
  apply rate_multiples hc hm
  intro c _ ε he
  obtain ⟨J,hJ,g⟩ := h ε he
  obtain ⟨D,fd,sd,t⟩ := g.powers
  refine ⟨J,hJ,D,fd,sd,Eventually.of_forall fun n => ?_⟩
  rw [← Nat.mul_assoc, pow_mul]
  exact (t _ _).mono Set.Subset.rfl le_rfl (by rw [mul_assoc, ← Nat.cast_mul])
lemma Rate.substitute (h : Rate B m x 0) (hc : Complete A) (hm : 0 < m)
    (g : ∀ n y, (n,y) ∈ B → 0 < n → Rate A n y 0) :
    Rate A m x 0 := by
  apply rate_splice hc hm
  intro c hc ε he
  obtain ⟨D,fd,sd,t⟩ := h c hc ε he
  exact ⟨1,one_pos,D,fd,
    fun n y hy hn => (g n y (sd hy) hn).mono Set.Subset.rfl he.le,
    by simpa only [one_mul,zero_add] using t⟩
variable {U V W : Set (Obj K S)}
lemma buy_iff : AsymptoticSpan x V ↔ Rate (Packets V) 1 x 0 := by
  constructor
  · intro h c _ ε he
    simpa only [one_mul,zero_add] using h c ε he
  · intro h c ε he
    obtain ⟨D,fd,sd,t⟩ := h (max 1 c) (lt_of_lt_of_le one_pos (le_max_left ..)) ε he
    simp only [one_mul,zero_add] at t
    refine ⟨D,fd,sd,t.mono fun _ tn => tn.mono Set.Subset.rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) le_rfl⟩
lemma AsymptoticSpan.zero (V : Set (Obj K S)) : AsymptoticSpan 0 V := buy_iff.mpr (rate_zero _ _)
lemma AsymptoticSpan.mono (h : AsymptoticSpan x U) (g : U ⊆ V) : AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).mono (Packets.mono g) le_rfl)
lemma AsymptoticSpan.res (h : ∃ y ∈ V, y.Res x) : AsymptoticSpan x V := by
  rw [buy_iff]
  apply Single.rate
  rw [zero_mul]
  apply Single.atom _ one_pos
  exact show ∃ y ∈ V ^ 1, y.Res x by simpa
public def pad (k : ℕ) (A : Alpha K S) : Alpha K S :=
  (fun p => (k*p.1,p.2)) '' A
lemma words_pad {k : ℕ} (hk : 0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  rintro x ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  exact ⟨I,inferInstance,fun i => k*l i,w,fun i => Nat.mul_pos hk (hl i),
    fun i => ⟨_,hw i,rfl⟩,(Finset.mul_sum ..).symm,rfl⟩
lemma AsymptoticSpan.padded (h : AsymptoticSpan x (V ^ m)) (hm : 0 < m) :
    Rate (Packets V) m x 0 := by
  intro c _ ε he
  obtain ⟨D,f,g,t⟩ := h (c*m) (ε*m) (by positivity)
  refine ⟨pad m D, f.image _, ?_, t.mono fun _ tn =>
    tn.mono (words_pad hm) ?_ ?_⟩
  · rintro _ ⟨⟨n,y⟩,hy,rfl⟩
    obtain ⟨z,hz,r⟩ := g hy
    exact show ∃ w ∈ V ^ (m*n), w.Res y from
      ⟨z,by rw [pow_mul]; exact hz,r⟩
  · rw [Nat.cast_mul,mul_assoc]
  · rw [zero_add,mul_assoc,Nat.cast_mul]
lemma AsymptoticSpan.substitute (h : AsymptoticSpan x U) (hl : Live V)
    (g : ∀ m y, (m,y) ∈ Packets U → 0 < m → AsymptoticSpan y (V ^ m)) :
    AsymptoticSpan x V :=
  buy_iff.mpr ((buy_iff.mp h).substitute hl.complete one_pos
    fun _ _ hy hm => (g _ _ hy hm).padded hm)
lemma splice (x : Obj K S) (V : Set (Obj K S)) (hl : Live V)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε →
      ∃ (J : ℕ), 0 < J ∧
        ∃ (A : Alpha K S), A.Finite ∧
        (∀ m y, (m,y) ∈ A → 0 < m → AsymptoticSpan y (V^m)) ∧
        ∀ᶠ n in atTop,
          DualBound (Words A (J*n)) (c * (J*n : ℕ)) (ε * (J*n : ℕ)) (x^(J*n))) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  apply rate_splice hl.complete one_pos
  intro c hc ε he
  obtain ⟨J,hJ,D,f,g,t⟩ := h c hc ε he
  exact ⟨J,hJ,D,f,fun _ _ hy hm =>
    ((g _ _ hy hm).padded hm).mono Set.Subset.rfl he.le, by simpa only [one_mul]⟩
lemma Live.mono (h : Live U) (g : U ⊆ V) : Live V :=
  let ⟨_,a,b⟩ := h; ⟨_,g a,b⟩
lemma Live.one : Live (1 : Set (Obj K S)) := ⟨1,rfl,one_ne_zero⟩
lemma Live.singleton (h : x ≠ 0) : Live ({x} : Set (Obj K S)) := ⟨_,rfl,h⟩
lemma Live.mul (h : Live U) (g : Live V) : Live (U*V) :=
  let ⟨_,a,b⟩ := h; let ⟨_,c,d⟩ := g; ⟨_,Set.mul_mem_mul a c,mul_ne_zero b d⟩
lemma Live.pow (h : Live U) (n : ℕ) : Live (U^n) :=
  let ⟨_,a,b⟩ := h; ⟨_,Set.pow_mem_pow a,pow_ne_zero n b⟩
public def Dominated (U V : Set (Obj K S)) : Prop :=
  ∀ ⦃x⦄, x ∈ U → ∃ y ∈ V, y.Res x
lemma Dominated.map (h : Dominated U V) (f : S → S') :
    Dominated (Obj.map f '' U) (Obj.map f '' V) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,⟨_,hy,rfl⟩,g.map _⟩
lemma Dominated.of_sub (h : U ⊆ V) : Dominated U V :=
  fun _ a => ⟨_,h a,.refl _⟩
lemma Dominated.pow (h : Dominated U V) (n : ℕ) : Dominated (U^n) (V^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]; exact Dominated.of_sub Set.Subset.rfl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    rintro _ ⟨_,a,_,b,rfl⟩
    obtain ⟨_,p,g⟩ := ih a
    obtain ⟨_,q,j⟩ := h b
    exact ⟨_,Set.mul_mem_mul p q,g.mul j⟩
lemma Dominated.tx (h : Dominated U V) : AsymptoticOrder U V := by
  intro _ _ _ f m x hx s z g
  obtain ⟨y,hy,r⟩ := (h.map f).pow m hx
  exact AsymptoticSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _) hy,
    ((Obj.Res.refl _).mul r).trans g⟩
lemma AsymptoticOrder.of_sub (h : U ⊆ V) : AsymptoticOrder U V := (Dominated.of_sub h).tx
lemma AsymptoticOrder.smaller {U' : Set (Obj K S)} (h : AsymptoticOrder U V) (g : U' ⊆ U) : AsymptoticOrder U' V :=
  fun _ _ _ f n x hx => h _ f n x (Set.pow_subset_pow_left (Set.image_mono g) hx)
lemma AsymptoticOrder.pow (h : AsymptoticOrder U V) (n : ℕ) : AsymptoticOrder (U^n) (V^n) := by
  intro _ _ _ f m
  rw [Set.image_pow,Set.image_pow,← pow_mul,← pow_mul]
  exact h _ f _
lemma AsymptoticOrder.run (h : AsymptoticOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U)
    {s z : Obj K S} (g : (s*x).Res z) : AsymptoticSpan z ({s} * V) := by
  specialize h S id 1 x
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  rw [e, Set.image_id, pow_one] at h
  simpa using h hx _ _ g
lemma AsymptoticOrder.buy (h : AsymptoticOrder U V) [Finite S] [Nonempty S] (hx : x ∈ U) : AsymptoticSpan x V := by
  simpa using h.run hx (s := 1) (z := x) (by rw [one_mul]; exact .refl _)
lemma AsymptoticOrder.trans (h : AsymptoticOrder U V) (g : AsymptoticOrder V W) (l : Live W) : AsymptoticOrder U W := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  refine (h _ f m _ hx _ _ r).substitute
    ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul ((l.map f).pow m)) ?_
  rintro n y ⟨u,hu,q⟩ _
  change u ∈ ({s} * _) ^ n at hu
  rw [mul_pow, Set.singleton_pow] at hu ⊢
  obtain ⟨_,rfl,t,ht,rfl⟩ := hu
  exact (((g.map f).pow m).pow n).run ht q
lemma AsymptoticOrder.mul_left (h : AsymptoticOrder U V) (W : Set (Obj K S)) : AsymptoticOrder (W*U) (W*V) := by
  intro T _ _ f m
  rw [Set.image_mul,Set.image_mul,mul_pow,mul_pow]
  rintro _ ⟨x,hx,y,hy,rfl⟩ s z r
  rw [← mul_assoc] at r
  refine (h _ f m _ hy _ _ r).mono ?_
  rw [← mul_assoc]
  exact Set.mul_subset_mul
    (Set.singleton_subset_iff.mpr (Set.mul_mem_mul (Set.mem_singleton _) hx)) Set.Subset.rfl
lemma AsymptoticOrder.mul_right (h : AsymptoticOrder U V) (W : Set (Obj K S)) : AsymptoticOrder (U*W) (V*W) := by
  rw [mul_comm U,mul_comm V]; exact h.mul_left W
lemma AsymptoticOrder.mul {Z : Set (Obj K S)} (h : AsymptoticOrder U V) (g : AsymptoticOrder W Z) (l : Live (V*Z)) :
    AsymptoticOrder (U*W) (V*Z) :=
  (h.mul_right W).trans (g.mul_left V) l
lemma mem_union_pow (h : x ∈ (U ∪ V)^m) :
    ∃ i j, i+j=m ∧ x ∈ U^i * V^j := by
  induction m generalizing x with
  | zero => exact ⟨0,0,rfl,by simpa using h⟩
  | succ m ih =>
    rw [pow_succ] at h
    obtain ⟨_,a,y,b,rfl⟩ := h
    obtain ⟨i,j,rfl,u,hu,v,hv,rfl⟩ := ih a
    dsimp only
    rcases b with b|b
    · refine ⟨i+1,j,by omega,?_⟩
      rw [pow_succ,mul_right_comm u v y]
      exact Set.mul_mem_mul (Set.mul_mem_mul hu b) hv
    · refine ⟨i,j+1,by omega,?_⟩
      rw [pow_succ,mul_assoc u v y]
      exact Set.mul_mem_mul hu (Set.mul_mem_mul hv b)
lemma AsymptoticOrder.union (h : AsymptoticOrder U W) (g : AsymptoticOrder V W) (l : Live W) : AsymptoticOrder (U ∪ V) W := by
  intro T _ _ f m x hx s z r
  rw [Set.image_union] at hx
  obtain ⟨i,j,rfl,H⟩ := mem_union_pow hx
  rw [pow_add]
  exact (((h.map f).pow i).mul ((g.map f).pow j)
    (((l.map f).pow i).mul ((l.map f).pow j))).run H r
public def Supplied (x : Obj K S) (V : Set (Obj K S)) (p : ℝ) : Prop :=
  ∃ (r : Raw K S), r.obj = x ∧
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J), bits J ≤ p ∧
      ∃ t : J → r.X → K, (∀ i, r.val i = ∑ j, t j i) ∧
        ∀ j, ∃ y ∈ V, y.Res (Raw.of r.lay (t j)).obj
namespace Supplied
variable {p q : ℝ} {y : Obj K S}
lemma mono (h : Supplied x U p) (g : U ⊆ V) (l : p ≤ q) :
    Supplied x V q :=
  let ⟨r,e,J,f,n,b,t,j,z⟩ := h
  ⟨r,e,J,f,n,b.trans l,t,j,fun i =>
    let ⟨y,a,r⟩ := z i; ⟨y,g a,r⟩⟩
lemma of_mem (h : x ∈ U) : Supplied x U 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact ⟨r,rfl,Unit,inferInstance,inferInstance,(bits_subsingleton _).le,
    fun _ => r.val,by simp,fun _ => ⟨_,h,.refl _⟩⟩
lemma mul (h : Supplied x U p) (g : Supplied y V q) : Supplied (x*y) (U*V) (p+q) := by
  obtain ⟨r,rfl,I,_,_,a,t,e,f⟩ := h
  obtain ⟨s,rfl,J,_,_,b,w,d,g⟩ := g
  refine ⟨r.prod s,rfl,I×J,inferInstance,inferInstance,?_,
    fun ij => tmul (t ij.1) (w ij.2),?_,?_⟩
  · rw [bits_prod]; exact add_le_add a b
  · rintro ⟨i,j⟩
    change r.val i * s.val j = _
    rw [e,d,Fintype.sum_prod_type,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  · rintro ⟨i,j⟩
    obtain ⟨_,h,r⟩ := f i
    obtain ⟨_,k,s⟩ := g j
    exact ⟨_,Set.mul_mem_mul h k,r.mul s⟩
lemma pow (h : Supplied x U p) (m : ℕ) : Supplied (x^m) (U^m) (p*m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,mul_zero]
    exact of_mem rfl
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h
lemma map (h : Supplied x U p) (f : S → S') : Supplied (Obj.map f x) (Obj.map f '' U) p :=
  let ⟨r,e,I,i,n,b,t,d,g⟩ := h
  ⟨r.map f,congrArg (Obj.map f) e,I,i,n,b,t,d,fun j =>
    let ⟨_,m,z⟩ := g j; ⟨_,⟨_,m,rfl⟩,z.map f⟩⟩
lemma res (h : Supplied x U p) (z : x.Res y) : Supplied y U p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  obtain ⟨s,rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  rw [Obj.res_obj, Layout.res_iff] at z
  obtain ⟨a,ha,e⟩ := z
  refine ⟨s,rfl,I,inferInstance,inferInstance,b,
    fun j i => ∑ k, t j k * a (k,i),?_,?_⟩
  · intro i
    simp only [e,d,Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro j
    obtain ⟨_,h,z⟩ := g j
    exact ⟨_,h,z.trans (Obj.res_obj.mpr (Layout.res_kernel _ ha))⟩
lemma single (h : Supplied x (V^m) p) (hm : 0 < m) :
    Single (Packets V) m x p := by
  obtain ⟨r,rfl,I,_,_,b,t,d,g⟩ := h
  refine Single.mono
    (Single.of_sum r.lay r.val t (fun _ => 1) (by simpa using d)
      (fun j => Single.atom (A := Packets V) (g j) hm))
    Set.Subset.rfl ?_
  simpa using b
lemma overhead (x : Obj K S) : ∃ R : ℝ, 0 ≤ R ∧ Supplied x 1 R := by
  by_cases z : x = 0
  · subst x
    exact ⟨0,le_rfl,(of_mem (show (1 : Obj K S) ∈ (1 : Set _) from rfl)).res (.zero _)⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := let ⟨i,_⟩ := Raw.exists_ne z; ⟨i⟩
  exact ⟨bits r.X,bits_nonneg _,r,rfl,r.X,inferInstance,inferInstance,le_rfl,
    fun j i => r.val j * (if i = j then 1 else 0),by simp,
    fun j => ⟨1,rfl,Obj.Res.pure one_ne_zero
      ((r.lay.pure_const _).mul
        (Layout.pure_eq (M := r.lay) r.lay.local_id (fun _ _ _ _ => r.lay.refl _ _)))⟩⟩
end Supplied
lemma tx_of_exact {x : Obj K S} (l : Live V)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ Supplied (x^n) (V^n) (ε*n)) :
    AsymptoticOrder {x} V := by
  intro T _ _ f m
  rw [Set.image_singleton,Set.singleton_pow]
  rintro _ rfl s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  rw [buy_iff]
  apply rate_of_exact ((Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)).complete one_pos
  intro ε he
  obtain ⟨n,hn,a⟩ := h (ε/(m+1)) (by positivity)
  have b := (a.map f).pow m
  rw [Set.image_pow,map_pow,pow_right_comm _ n m,pow_right_comm _ n m] at b
  have c := (Supplied.of_mem (Set.pow_mem_pow (n := n)
    (show s ∈ ({s} : Set _) from rfl))).mul b
  rw [← mul_pow, ← mul_pow,zero_add] at c
  refine ⟨n,hn,?_⟩
  rw [one_mul]
  refine ((c.res (r.pow n)).single hn).mono Set.Subset.rfl ?_
  rw [mul_right_comm]
  have : ε / (m+1) * m ≤ ε := by
    field_simp
    linarith
  gcongr
lemma AsymptoticOrder.of_iterates {g : Obj K S} (l : Live V)
    (h : ∀ d : ℕ, 0 < d → ∃ j : ℕ, 0 < j ∧
      AsymptoticOrder (U ^ (d*j)) (V ^ (d*j) * ({g} : Set (Obj K S))^j)) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z r
  by_cases hz : z = 0
  · rw [hz]; exact AsymptoticSpan.zero _
  let W : Set (Obj K T) := {s} * (Obj.map f '' V)^m
  let g' := Obj.map f g
  have lw : Live W := (Live.singleton (left_ne_zero_of_mul (r.ne hz))).mul
    ((l.map f).pow m)
  obtain ⟨R,_,hr⟩ := Supplied.overhead g'
  change AsymptoticSpan z W
  rw [buy_iff]
  apply rate_splice lw.complete one_pos
  intro c hc ε he
  obtain ⟨d,hd,bd⟩ : ∃ d : ℕ, 0 < d ∧ R*m ≤ ε*d := by
    obtain ⟨d,g⟩ := exists_nat_gt (max 0 (R*m/ε))
    rw [max_lt_iff,div_lt_iff₀ he,mul_comm _ ε] at g
    exact ⟨d,by exact_mod_cast g.1,g.2.le⟩
  obtain ⟨j,hj,t⟩ := h d hd
  let k := d*j
  have hk : 0 < k := Nat.mul_pos hd hj
  have a : AsymptoticSpan (z^k) (W^k * ({g'} : Set _)^(j*m)) := by
    specialize t T f m
    rw [Set.image_pow,Set.image_mul,Set.image_pow,Set.image_pow,Set.image_singleton,
      mul_pow,pow_right_comm _ _ m,pow_right_comm (Obj.map f '' V) _ m] at t
    unfold W g'
    rw [mul_pow,Set.singleton_pow,pow_mul _ j, mul_assoc]
    exact t _ (Set.pow_mem_pow hx) _ _ (by rw [← mul_pow]; exact r.pow _)
  obtain ⟨D,fd,sd,t⟩ := a (c*k) (ε*k) (by positivity)
  refine ⟨k,hk,pad k D,fd.image _,?_,?_⟩
  · intro n y hy hn
    obtain ⟨⟨i,v⟩,hv,e⟩ := hy
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    dsimp only at e1 e2
    subst n v
    obtain ⟨u,hu,ru⟩ := sd hv
    change u ∈ (_ * _) ^ i at hu
    rw [mul_pow, ← pow_mul, ← pow_mul, Set.singleton_pow] at hu
    obtain ⟨x,hx,_,rfl,rfl⟩ := hu
    have b := ((Supplied.of_mem hx).mul (hr.pow (j*m*i))).res ru
    rw [one_pow,mul_one,zero_add] at b
    refine Single.rate ((b.single hn).mono Set.Subset.rfl ?_)
    unfold k
    push_cast
    calc
      _ = (R*m) * j * i := by ring
      _ ≤ (ε*d) * j * i := by gcongr
      _ = _ := by ring
  · filter_upwards [t] with n tn
    rw [one_mul,pow_mul]
    exact tn.mono (words_pad hk) (by rw [Nat.cast_mul,mul_assoc])
      (by rw [mul_assoc,← Nat.cast_mul])
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.WireGeometry.LogPrice ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
public structure LogPrice (S : Type) where
  val : ∀ {X : Type} [Finite X], Layout S X → (X → ℂ) → ℝ
  d : Distance S
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  restriction : ∀ {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T : X → ℂ} {U : Y → ℂ},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T + val M U
  pow : ∀ {X : Type} [Finite X] (L : Layout S X) {T : X → ℂ},
    T ≠ 0 → ∀ n, val (L.pow n) (tpow T n) = n * val L T
  wire : ∀ (s t : S) (X : Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X ℂ) = d s t * bits X
  add : ∀ {X : Type} [Finite X] (L : Layout S X) {T U : X → ℂ},
    T ≠ 0 → U ≠ 0 → T + U ≠ 0 → val L (T + U) ≤ max (val L T) (val L U) + penalty
public class PriceGeometry : Prop where
  laws {S : Type} [Finite S] [Nonempty S] (P : LogPrice S) : WireLaws P.d
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Separation ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
variable {A : Type*} [CommMonoid A] [SemilatticeSup A]
public class SupDistrib (A : Type*) [CommMonoid A] [SemilatticeSup A] : Prop where
  sup_mul (a b c : A) : (a ⊔ b) * c = a * c ⊔ b * c
lemma SupDistrib.mul_sup [SupDistrib A] (a b c : A) : a * (b ⊔ c) = a * b ⊔ a * c := by
  rw [mul_comm, SupDistrib.sup_mul, mul_comm b, mul_comm c]
public structure Compatible (R : A → A → Prop) : Prop where
  of_le {x y} : x ≤ y → R x y
  trans {x y z} : R x y → R y z → R x z
  mul_right {x y} (z) : R x y → R (x * z) (y * z)
  sup_le {x y z} : R x z → R y z → R (x ⊔ y) z
  one_le (x) : R 1 x
public structure IsPrice (R : A → A → Prop) (v : A → ℝ) : Prop where
  mono {x y} : R x y → v x ≤ v y
  mul (x y) : v (x * y) = v x + v y
  sup (x y) : v (x ⊔ y) = max (v x) (v y)
public def IsPowerUnit (R : A → A → Prop) (u : A) : Prop :=
  ∀ x, ∃ n : ℕ, R x (u ^ n)
public def catalytic (R : A → A → Prop) (x y : A) : Prop :=
  ∃ c, R (x * c) (y * c)
variable {R : A → A → Prop} {u x y z a b : A}
namespace Compatible
variable (hR : Compatible R)
include hR
lemma refl (x) : R x x := hR.of_le le_rfl
lemma mul_left (z) (h : R x y) : R (z * x) (z * y) := by
  rw [mul_comm z, mul_comm z]
  exact hR.mul_right _ h
lemma mul (h : R x a) (g : R y b) : R (x * y) (a * b) :=
  hR.trans (hR.mul_right _ h) (hR.mul_left _ g)
lemma sup (h : R x a) (g : R y b) : R (x ⊔ y) (a ⊔ b) :=
  hR.sup_le (hR.trans h (hR.of_le le_sup_left)) (hR.trans g (hR.of_le le_sup_right))
lemma le_mul_right (x y) : R x (x * y) := by
  simpa only [mul_one] using hR.mul_left x (hR.one_le y)
lemma pow (n : ℕ) (h : R x y) : R (x ^ n) (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih => rw [pow_succ, pow_succ]; exact hR.mul ih h
lemma pow_mono (x) {m n : ℕ} (h : m ≤ n) : R (x ^ m) (x ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact hR.le_mul_right _ _
lemma prod {ι : Type*} {s : Finset ι} {f g : ι → A} (h : ∀ i ∈ s, R (f i) (g i)) :
    R (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact hR.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact hR.mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
lemma reuse {c} (h : R (x * c) (y * c)) (n : ℕ) : R (x ^ n * c) (y ^ n * c) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hR.refl _
  | succ n ih =>
    rw [pow_succ', pow_succ, mul_assoc, mul_assoc]
    refine hR.trans (hR.mul_left _ ih) ?_
    rw [mul_left_comm]
    exact hR.mul_left _ h
lemma powers_of_catalytic (hu : IsPowerUnit R u) (h : catalytic R x y) :
    ∃ k : ℕ, ∀ n : ℕ, R (x ^ n) (y ^ n * u ^ k) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨k, hk⟩ := hu c
  exact ⟨k, fun n => hR.trans (hR.le_mul_right _ _) (hR.trans (hR.reuse hc n) (hR.mul_left _ hk))⟩
end Compatible
namespace IsPrice
variable {v : A → ℝ} (hv : IsPrice R v)
include hv
lemma one : v 1 = 0 := by
  simpa using (hv.mul 1 1).symm
lemma nonneg (hR : Compatible R) (x) : 0 ≤ v x :=
  hv.one ▸ hv.mono (hR.one_le x)
lemma pow (x) (n : ℕ) : v (x ^ n) = n * v x := by
  induction n with
  | zero => simp [hv.one]
  | succ n ih => rw [pow_succ, hv.mul, ih, Nat.cast_succ, add_mul, one_mul]
lemma prod {ι : Type*} (s : Finset ι) (f : ι → A) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, hv.mul, ih]
lemma weaken {S : A → A → Prop} (h : S ≤ R) : IsPrice S v :=
  ⟨fun g => hv.mono (h _ _ g), hv.mul, hv.sup⟩
lemma scale {c : ℝ} (hc : 0 ≤ c) : IsPrice R (fun x => c * v x) where
  mono h := mul_le_mul_of_nonneg_left (hv.mono h) hc
  mul x y := by rw [hv.mul, mul_add]
  sup x y := by rw [hv.sup, mul_max_of_nonneg _ _ hc]
end IsPrice
lemma isPrice_zero : IsPrice R (fun _ => 0) where
  mono _ := le_rfl
  mul _ _ := (add_zero _).symm
  sup _ _ := (max_self _).symm
lemma isClosed_price (R : A → A → Prop) : IsClosed {v | IsPrice R v} := by
  refine isClosed_of_closure_subset fun v hv => ?_
  have c (x : A) : Continuous (fun v : A → ℝ => v x) := continuous_apply x
  constructor
  · intro x y h
    exact closure_minimal (fun _ hw => IsPrice.mono hw h) (isClosed_le (c x) (c y)) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.mul hw x y)
      (isClosed_eq (c (x * y)) ((c x).add (c y))) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.sup hw x y)
      (isClosed_eq (c (x ⊔ y)) ((c x).max (c y))) hv
lemma Compatible.isCompact_price (hR : Compatible R) (hu : IsPowerUnit R u) (B : ℝ) :
    IsCompact {v | IsPrice R v ∧ v u ≤ B} := by
  choose n hn using hu
  have h : IsCompact {v : A → ℝ | ∀ x, v x ∈ Set.Icc 0 (n x * B)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · exact (isClosed_price R).inter (isClosed_le (continuous_apply _) continuous_const)
  rintro v ⟨hv, hB⟩ x
  refine ⟨hv.nonneg hR x, (hv.mono (hn x)).trans ?_⟩
  rw [hv.pow]
  exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
public structure CancelOrder (R : A → A → Prop) : Prop extends Compatible R where
  cancel {x y c : A} : R (x * c) (y * c) → R x y
public structure TotalOrder (R : A → A → Prop) : Prop extends CancelOrder R where
  total (x y : A) : R x y ∨ R y x
omit [SemilatticeSup A] in
lemma le_catalytic : R ≤ catalytic R :=
  fun _ _ h => ⟨1, by simpa⟩
lemma Compatible.catalytic_cancelOrder [SupDistrib A] (hR : Compatible R) :
    CancelOrder (catalytic R) where
  of_le h := le_catalytic _ _ (hR.of_le h)
  one_le x := le_catalytic _ _ (hR.one_le x)
  mul_right z := by
    rintro ⟨c, hc⟩
    exact ⟨c, by rw [mul_right_comm, mul_right_comm _ z c]; exact hR.mul_right z hc⟩
  cancel := by
    rintro x y c ⟨d, hd⟩
    exact ⟨c * d, by simpa only [mul_assoc] using hd⟩
  trans := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [← mul_assoc]
    refine hR.trans (hR.mul_right d hc) ?_
    rw [mul_right_comm, mul_comm c d, ← mul_assoc z]
    exact hR.mul_right c hd
  sup_le := by
    rintro x y z ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [SupDistrib.sup_mul]
    apply hR.sup_le
    · rw [← mul_assoc, ← mul_assoc]; exact hR.mul_right d hc
    · rw [mul_comm c d, ← mul_assoc, ← mul_assoc]; exact hR.mul_right c hd
public def impose (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ n : ℕ, R (x * b ^ n) (y * (a ⊔ b) ^ n)
lemma le_impose : R ≤ impose R a b :=
  fun _ _ h => ⟨0, by simpa⟩
lemma Compatible.impose_self (hR : Compatible R) (a b) : impose R a b a b := by
  refine ⟨1, ?_⟩
  rw [pow_one, pow_one, mul_comm]
  exact hR.mul_left _ (hR.of_le le_sup_left)
lemma Compatible.expand_impose (hR : Compatible R) {n : ℕ}
    (h : R (x * b ^ n) (y * (a ⊔ b) ^ n)) (m : ℕ) :
    R (x * b ^ (n + m)) (y * (a ⊔ b) ^ (n + m)) := by
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact hR.mul h (hR.pow _ (hR.of_le le_sup_right))
section Impose
variable [SupDistrib A]
lemma CancelOrder.imposed (hR : CancelOrder R) (a b) : CancelOrder (impose R a b) where
  of_le h := le_impose _ _ (hR.of_le h)
  one_le x := le_impose _ _ (hR.one_le x)
  cancel := by
    rintro x y c ⟨n, hn⟩
    rw [mul_right_comm, mul_right_comm _ c] at hn
    exact ⟨n, hR.cancel hn⟩
  mul_right z := by
    rintro ⟨n, hn⟩
    exact ⟨n, by rw [mul_right_comm, mul_right_comm _ z]; exact hR.mul_right z hn⟩
  trans := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [pow_add, ← mul_assoc]
    refine hR.trans (hR.mul_right _ hn) ?_
    rw [mul_right_comm, add_comm, pow_add, ← mul_assoc z]
    exact hR.mul_right _ hm
  sup_le := by
    rintro x y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [SupDistrib.sup_mul]
    refine hR.sup_le (hR.expand_impose hn _) ?_
    rw [add_comm]
    exact hR.expand_impose hm _
lemma Compatible.sup_pow_le (hR : Compatible R) {k : ℕ}
    (h : ∀ i j : ℕ, i + j = k → R (x * a ^ i * b ^ j) z) :
    R (x * (a ⊔ b) ^ k) z := by
  induction k generalizing x with
  | zero => simpa using h 0 0 rfl
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, SupDistrib.mul_sup, SupDistrib.sup_mul]
    apply hR.sup_le
    · refine ih fun i j hij => ?_
      rw [mul_assoc x, ← pow_succ']
      exact h _ _ (by omega)
    · refine ih fun i j hij => ?_
      rw [mul_right_comm x, mul_assoc _ b, ← pow_succ']
      exact h _ _ (by omega)
lemma CancelOrder.of_both (hR : CancelOrder R)
    (h : impose R a b x y) (g : impose R b a x y) : R x y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  refine hR.cancel (c := (a ⊔ b) ^ (n + m)) ?_
  refine hR.sup_pow_le fun i j hij => ?_
  by_cases hj : n ≤ j
  · rw [mul_right_comm, ← hij, add_comm, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hR.mul (hR.expand_impose hn k) (hR.pow _ (hR.of_le le_sup_left))
  · rw [sup_comm, ← hij, pow_add, ← mul_assoc y]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
    exact hR.mul (hR.expand_impose hm k) (hR.pow _ (hR.of_le le_sup_left))
end Impose
public def BadDirected (bad : A → A → Prop) : Prop :=
  ∀ ⦃x y a b⦄, bad x y → bad a b → ∃ p q, bad p q ∧
    ∀ S, Compatible S → (S x y ∨ S a b) → S p q
lemma CancelOrder.directedUnion {c : Set (A → A → Prop)}
    (hs : ∀ s ∈ c, CancelOrder s) (hne : c.Nonempty) (hd : DirectedOn (· ≤ ·) c) :
    CancelOrder (fun x y => ∃ s ∈ c, s x y) where
  of_le h :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).of_le h⟩
  one_le x :=
    let ⟨s, hsc⟩ := hne
    ⟨s, hsc, (hs s hsc).one_le x⟩
  cancel := by
    rintro x y z ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).cancel h⟩
  mul_right z := by
    rintro ⟨s, hsc, h⟩
    exact ⟨s, hsc, (hs s hsc).mul_right z h⟩
  trans := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).trans (hsr _ _ h) (htr _ _ g)⟩
  sup_le := by
    rintro x y z ⟨s, hsc, h⟩ ⟨t, htc, g⟩
    obtain ⟨r, hrc, hsr, htr⟩ := hd s hsc t htc
    exact ⟨r, hrc, (hs r hrc).sup_le (hsr _ _ h) (htr _ _ g)⟩
lemma Compatible.exists_total [SupDistrib A] (hR : Compatible R)
    {bad : A → A → Prop} (hd : BadDirected bad)
    (ha : ∀ x y, bad x y → ¬ catalytic R x y) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ ∀ x y, bad x y → ¬ S x y := by
  let good := {S | CancelOrder S ∧ ∀ x y, bad x y → ¬ S x y}
  obtain ⟨S, hRS, ⟨hS, hs⟩, hmax⟩ := zorn_le_nonempty₀ good (by
    intro c hc hchain t ht
    refine ⟨_, ⟨CancelOrder.directedUnion (fun s h => (hc h).1) ⟨t, ht⟩ hchain.directedOn,
      ?_⟩, fun s h _ _ p => ⟨s, h, p⟩⟩
    rintro x y h ⟨s, hsc, g⟩
    exact (hc hsc).2 _ _ h g) (catalytic R) ⟨hR.catalytic_cancelOrder, ha⟩
  have violation (a b) (hn : ¬ S a b) : ∃ x y, bad x y ∧ impose S a b x y := by
    by_contra! h
    exact hn (hmax ⟨hS.imposed a b, h⟩ le_impose _ _ (hS.impose_self a b))
  refine ⟨S, ⟨hS, fun a b => ?_⟩, le_catalytic.trans hRS, hs⟩
  by_contra! h
  obtain ⟨_, _, p, f⟩ := violation _ _ h.1
  obtain ⟨_, _, q, g⟩ := violation _ _ h.2
  obtain ⟨x, y, r, hu⟩ := hd p q
  refine hs _ _ r (hS.of_both (a := a) (b := b) ?_ ?_)
  · exact hu _ (hS.imposed a b).toCompatible (.inl f)
  · exact hu _ (hS.imposed b a).toCompatible (.inr g)
lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (x - y)))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt : c < n * (x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  rw [mul_sub] at hlt
  exact (not_le.mpr (lt_sub_iff_add_lt'.mp hlt)) (h n hpos)
omit [SemilatticeSup A] in
lemma IsPowerUnit.mono {S} (hu : IsPowerUnit R u) (h : R ≤ S) : IsPowerUnit S u :=
  fun x =>
    let ⟨n, hn⟩ := hu x
    ⟨n, h _ _ hn⟩
namespace TotalOrder
variable (hR : TotalOrder R) (hu : IsPowerUnit R u) (hn : ¬ R u 1)
include hR
lemma bracket (hu : IsPowerUnit R u) (x) :
    ∃ m : ℕ, R (u ^ m) x ∧ R x (u ^ (m + 1)) := by
  obtain ⟨k, hk⟩ := hu x
  induction k with
  | zero =>
    exact ⟨0, by rw [pow_zero]; exact hR.one_le _, hR.trans hk (hR.pow_mono _ (Nat.zero_le _))⟩
  | succ k ih =>
    rcases hR.total x (u ^ k) with h | h
    · exact ih h
    · exact ⟨k, h, hk⟩
include hn
lemma pow_reflect {m n : ℕ} (h : R (u ^ m) (u ^ n)) : m ≤ n := by
  by_contra! hnm
  have g := hR.trans (hR.pow_mono _ (show n + 1 ≤ m from hnm)) h
  refine hn (hR.cancel (c := u ^ n) ?_)
  rw [one_mul, ← pow_succ']
  exact g
include hu
lemma slope (x) : ∃ p : ℝ, ∀ n : ℕ, 0 < n → ∀ m : ℕ,
    (R (u ^ m) (x ^ n) → m ≤ n * p) ∧ (R (x ^ n) (u ^ m) → n * p ≤ m) := by
  let s := {a : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, R (u ^ m) (x ^ n) ∧ a = m / (n:ℝ)}
  have upper {n m : ℕ} (hn' : 0 < n) (h : R (x ^ n) (u ^ m)) : (m / (n:ℝ)) ∈ upperBounds s := by
    rintro _ ⟨k, hk, i, g, rfl⟩
    refine (div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn')).mpr ?_
    norm_cast
    apply hR.pow_reflect hn
    rw [pow_mul, pow_mul]
    refine hR.trans (hR.pow n g) ?_
    rw [← pow_mul, mul_comm k, pow_mul]
    exact hR.pow k h
  obtain ⟨i, hlo, hhi⟩ := hR.bracket hu (x ^ 1)
  have hs : s.Nonempty := ⟨_, 1, Nat.one_pos, i, hlo, rfl⟩
  have hb : BddAbove s := ⟨_, upper Nat.one_pos hhi⟩
  refine ⟨sSup s, fun n hpos m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (div_le_iff₀' (Nat.cast_pos.mpr hpos)).mp (le_csSup hb ⟨n, hpos, m, h, rfl⟩)
  · exact (le_div_iff₀' (Nat.cast_pos.mpr hpos)).mp (csSup_le hs (upper hpos h))
lemma normalize : ∃ v, IsPrice R v ∧ v u = 1 := by
  choose v hv using hR.slope hu hn
  have mono {x y} (h : R x y) : v x ≤ v y := by
    refine le_of_amortized 1 fun n hpos => ?_
    obtain ⟨m, hl, hr⟩ := hR.bracket hu (x ^ n)
    refine ((hv x n hpos _).2 hr).trans ?_
    rw [Nat.cast_succ]
    exact add_le_add_left ((hv y n hpos m).1 (hR.trans hl (hR.pow n h))) _
  refine ⟨v, ⟨mono, ?_, ?_⟩, ?_⟩
  · intro x y
    apply le_antisymm
    all_goals
      refine le_of_amortized (1 + 1) fun n hp => ?_
      obtain ⟨i, hil, hir⟩ := hR.bracket hu (x ^ n)
      obtain ⟨j, hjl, hjr⟩ := hR.bracket hu (y ^ n)
      rw [mul_add]
    · refine ((hv (x * y) n hp ((i + 1) + (j + 1))).2 ?_).trans ?_
      · rw [mul_pow, pow_add]; exact hR.mul hir hjr
      · rw [add_add_add_comm i, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        exact add_le_add_left (add_le_add ((hv x n hp i).1 hil) ((hv y n hp j).1 hjl)) _
    · refine (add_le_add ((hv x n hp _).2 hir) ((hv y n hp _).2 hjr)).trans ?_
      rw [Nat.cast_succ, Nat.cast_succ, add_add_add_comm, ← Nat.cast_add]
      refine add_le_add_left ((hv (x * y) n hp _).1 ?_) _
      rw [pow_add, mul_pow]
      exact hR.mul hil hjl
  · intro x y
    refine le_antisymm ?_
      (max_le (mono (hR.of_le le_sup_left)) (mono (hR.of_le le_sup_right)))
    rcases hR.total x y with h|h
    · exact le_max_of_le_right (mono (hR.sup_le h (hR.refl _)))
    · exact le_max_of_le_left (mono (hR.sup_le (hR.refl _) h))
  · obtain ⟨l, r⟩ := hv u 1 Nat.one_pos 1
    simpa using le_antisymm (r (hR.refl _)) (l (hR.refl _))
end TotalOrder
lemma Compatible.weak_separate [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ¬ catalytic R x y) : ∃ v, IsPrice R v ∧ v u = 1 ∧ v y ≤ v x := by
  let bad a b := a = x ∧ b = y
  have hd : BadDirected bad := by
    rintro a b c d ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, fun _ _ => or_self_iff.mp⟩
  obtain ⟨S, hs, hRS, hbad⟩ := hR.exists_total hd (by rintro _ _ ⟨rfl, rfl⟩; exact h)
  have hn := hbad x y ⟨rfl, rfl⟩
  have hns : ¬ S u 1 := by
    intro he
    obtain ⟨m, hm⟩ := hu x
    have g := hs.pow m he
    rw [one_pow] at g
    exact hn (hs.trans (hRS _ _ hm) (hs.trans g (hs.one_le _)))
  obtain ⟨v, hv, hvu⟩ := hs.normalize (hu.mono hRS) hns
  exact ⟨v, hv.weaken hRS, hvu, hv.mono ((hs.total x y).resolve_left hn)⟩
lemma Compatible.catalytic_comparison [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) : catalytic R (x ^ m) (y ^ m * u) := by
  by_contra hn
  obtain ⟨v, hv, hvu, hle⟩ := hR.weak_separate hu hn
  rw [hv.mul, hvu, hv.pow, hv.pow] at hle
  exact not_lt_of_ge hle (lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_left (h v hv) (Nat.cast_nonneg _)) zero_lt_one)
theorem Compatible.iterates [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu (hR.catalytic_comparison hu h (m * 2))
  have hi := hk (k + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc m, mul_assoc, ← pow_add] at hi
  exact ⟨2 * (k + 1), by omega, hR.trans hi (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩
public structure Constraints (L U : A → ℝ → Prop) : Prop where
  one : L 1 0
  upper {x : A} {p} : L x p → U x p
  mul {x y : A} {p q} : L x p → L y q → L (x * y) (p + q)
  mul_upper {x y : A} {p q} : U x p → U y q → U (x * y) (p + q)
  sup {x y : A} {p q} : U x p → U y q → U (x ⊔ y) (max p q)
public def Consistent (R : A → A → Prop) (L U : A → ℝ → Prop) : Prop :=
  ∀ ⦃x y p q⦄, L x p → U y q → R x y → p ≤ q
variable {L U : A → ℝ → Prop} {c p : ℝ}
lemma Constraints.pow (hC : Constraints L U) (h : L x p) (n : ℕ) : L (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using hC.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul ih h
lemma Constraints.pow_upper (hC : Constraints L U) (h : U x p) (n : ℕ) : U (x ^ n) (n * p) := by
  induction n with
  | zero => simpa using (hC.upper hC.one)
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hC.mul_upper ih h
lemma Compatible.total_consistent [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ Consistent S L U := by
  let bad x y := ∃ p q, L x p ∧ U y q ∧ q < p
  have hd : BadDirected bad := by
    rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
    refine ⟨x * a, y * a ⊔ x * b, ⟨_, _, hC.mul hx ha, hC.sup (hC.mul_upper hy (hC.upper ha))
      (hC.mul_upper (hC.upper hx) hb), max_lt (by gcongr) (by gcongr)⟩, ?_⟩
    rintro S hs (g|g)
    · exact hs.trans (hs.mul_right _ g) (hs.of_le le_sup_left)
    · exact hs.trans (hs.mul_left _ g) (hs.of_le le_sup_right)
  have hn : ∀ x y, bad x y → ¬ catalytic R x y := by
    rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
    obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
    refine not_le_of_gt hqp (le_of_amortized (k * c) fun n _ => ?_)
    exact h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)
  obtain ⟨S, hs, hRS, hall⟩ := hR.exists_total hd hn
  exact ⟨S, hs, hRS, fun _ _ _ _ hx hy hxy => le_of_not_gt fun g =>
    hall _ _ ⟨_, _, hx, hy, g⟩ hxy⟩
theorem Compatible.extend [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · have hn {x p} (hx : U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨_, isPrice_zero, fun _ _ hx => le_antisymm (hn (hC.upper hx))
      (le_of_not_gt fun hp => hex ⟨_, _, hx, hp⟩), fun _ _ => hn⟩
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨S, hs, hRS, g⟩ := hR.total_consistent hu hc hC h
  have hwu : IsPowerUnit S w := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c / d)
    have huv := (hs.total u (w ^ k)).resolve_right fun huv =>
      not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    intro x
    obtain ⟨n, hn⟩ := hu x
    exact ⟨k * n, by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  have hpos : ¬ S w 1 := fun hw1 => not_lt_of_ge (g hw (hC.upper hC.one) hw1) hd
  obtain ⟨v, hv, hvw⟩ : ∃ v, IsPrice S v ∧ v w = d := by
    obtain ⟨v, hv, hvw⟩ := hs.normalize hwu hpos
    exact ⟨_, hv.scale hd.le, by rw [hvw, mul_one]⟩
  have upper (x p) (hx : U x p) : v x ≤ p := by
    refine le_of_amortized d fun n _ => ?_
    obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
    rw [← hv.pow]
    refine (hv.mono hr).trans ?_
    rw [hv.pow, hvw, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (g (hC.pow hw m) (hC.pow_upper hx n) hl) _
  refine ⟨v, hv.weaken hRS, ?_, upper⟩
  intro x p hx
  refine le_antisymm (upper _ _ (hC.upper hx)) (le_of_amortized d fun n _ => ?_)
  obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
  refine (g (hC.pow hx n) (hC.upper (hC.pow hw _)) hr).trans ?_
  rw [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow, ← hv.pow]
  exact add_le_add_left (hv.mono hl) _
variable {B : Type*} [CommMonoid B] [SemilatticeSup B]
  {S : B → B → Prop} {v : B → ℝ}
theorem Compatible.extend_image [SupDistrib A] (hR : Compatible R)
    (hv : IsPrice S v) (f : B →* A)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (href : ∀ x y, R (f x) (f y) → S x y)
    {u : B} (hu : IsPowerUnit R (f u)) :
    ∃ w, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x * y) (p + q) := by
    rintro ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
    exact ⟨b * c, map_mul .., hv.mul ..⟩
  have hc : Constraints L L :=
    ⟨⟨1, map_one _, hv.one⟩, fun h => h, hm, hm, by
      rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b ⊔ c, hf .., hv.sup ..⟩⟩
  have h : Consistent R L L := by
    rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ g
    exact hv.mono (href b c g)
  obtain ⟨w, hw, he, _⟩ := hR.extend hu ⟨u, rfl, rfl⟩ hc h
  exact ⟨w, hw, fun x => he _ _ ⟨x, rfl, rfl⟩⟩
public inductive UpperJoin (r : A → ℝ) : A → ℝ → Prop
  | single (x : A) : UpperJoin r x (r x)
  | join {x y : A} {p q : ℝ} : UpperJoin r x p → UpperJoin r y q →
      UpperJoin r (x ⊔ y) (max p q)
lemma UpperJoin.mul [SupDistrib A] {r : A → ℝ} (hr : ∀ x y, r (x * y) = r x + r y)
    {q} (h : UpperJoin r x p) (g : UpperJoin r y q) : UpperJoin r (x * y) (p + q) := by
  induction h with
  | single x =>
    induction g with
    | single y => rw [← hr]; exact .single _
    | join _ _ ih ig => rw [SupDistrib.mul_sup, add_max]; exact .join ih ig
  | join _ _ ih ig => rw [SupDistrib.sup_mul, ← max_add_add_right]; exact .join ih ig
theorem Compatible.extend_move [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (hv : IsPrice S v) (f : B →* A)
    (r : A → ℝ) (hr : ∀ x y, r (x * y) = r x + r y) (he : ∀ b, r (f b) = v b)
    (M : A → B → Prop)
    (join : ∀ x y b c, M x b → M y c → M (x ⊔ y) (b ⊔ c))
    (transfer : ∀ b x c, R (f b) x → M x c → S b c)
    (cheap : ∀ x, ∃ b, M x b ∧ v b ≤ r x) :
    ∃ w, IsPrice R w ∧ (∀ b, w (f b) = v b) ∧ ∀ x, w x ≤ r x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hc : Constraints L (UpperJoin r) := by
    refine ⟨⟨1, map_one _, hv.one⟩, ?_, ?_, UpperJoin.mul hr, .join⟩
    · rintro _ _ ⟨b, rfl, rfl⟩
      rw [← he]
      exact .single _
    · rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b * c, map_mul .., hv.mul ..⟩
  have move {x p} (h : UpperJoin r x p) : ∃ b, M x b ∧ v b ≤ p := by
    induction h with
    | single x => exact cheap x
    | join _ _ ih ig =>
      obtain ⟨b, hb, hvb⟩ := ih
      obtain ⟨c, hc, hvc⟩ := ig
      exact ⟨_, join _ _ _ _ hb hc, by rw [hv.sup]; exact max_le_max hvb hvc⟩
  have h : Consistent R L (UpperJoin r) := by
    rintro _ y _ _ ⟨b, rfl, rfl⟩ g h
    obtain ⟨c, hc, hvc⟩ := move g
    exact (hv.mono (transfer b y c h hc)).trans hvc
  obtain ⟨w, hw, hl, hr⟩ := hR.extend hu (.single _) hc h
  exact ⟨w, hw, fun b => hl _ _ ⟨b, rfl, rfl⟩, fun x => hr _ _ (.single _)⟩
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
public structure Menu (K S : Type) [Field K] where
  carrier : Set (Obj K S)
  finite' : carrier.Finite
  live' : Live carrier
namespace Menu
variable {x y : Obj K S}
public instance : SetLike (Menu K S) (Obj K S) where
  coe := carrier
  coe_injective := by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl; rfl
lemma ext {m n : Menu K S} (h : ∀ x, x ∈ m ↔ x ∈ n) : m = n :=
  SetLike.ext h
lemma finite (m : Menu K S) : (m : Set (Obj K S)).Finite := m.2
lemma live (m : Menu K S) : Live (m : Set (Obj K S)) := m.3
lemma nonempty (m : Menu K S) : (m : Set (Obj K S)).Nonempty :=
  let ⟨_,h,_⟩ := m.live; ⟨_,h⟩
public instance (m : Menu K S) : Nonempty m := m.nonempty.to_subtype
public instance (m : Menu K S) : Fintype m := m.finite.fintype
public instance : PartialOrder (Menu K S) := PartialOrder.lift _ SetLike.coe_injective
public instance : Max (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.union n.finite, m.live.mono Set.subset_union_left⟩⟩
public instance : SemilatticeSup (Menu K S) :=
  SetLike.coe_injective.semilatticeSup _ Iff.rfl Iff.rfl (fun _ _ => rfl)
lemma le_iff {m n : Menu K S} : m ≤ n ↔ (m : Set (Obj K S)) ⊆ n := Iff.rfl
@[simp]
lemma coe_sup (m n : Menu K S) : ↑(m ⊔ n) = (m : Set (Obj K S)) ∪ ↑n := rfl
@[simp]
lemma mem_sup {m n : Menu K S} : x ∈ m ⊔ n ↔ x ∈ m ∨ x ∈ n := Iff.rfl
public def single (x : Obj K S) (h : x ≠ 0) : Menu K S :=
  ⟨{x},Set.finite_singleton _,Live.singleton h⟩
@[simp] lemma coe_single (hx : x ≠ 0) : (single x hx : Set (Obj K S)) = {x} := rfl
@[simp] lemma mem_single (hx : x ≠ 0) : y ∈ single x hx ↔ y = x := Iff.rfl
public instance : One (Menu K S) := ⟨single 1 one_ne_zero⟩
public instance : Mul (Menu K S) :=
  ⟨fun m n => ⟨_, m.finite.mul n.finite, m.live.mul n.live⟩⟩
lemma finite_pow {α : Type*} [Monoid α] {s : Set α} (hs : s.Finite) (n : ℕ) :
    (s ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_singleton _
  | succ n ih => rw [pow_succ]; exact ih.mul hs
public instance : Pow (Menu K S) ℕ :=
  ⟨fun m n => ⟨_, finite_pow m.finite n, m.live.pow n⟩⟩
public instance : CommMonoid (Menu K S) :=
  SetLike.coe_injective.commMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
public instance : Tropical.SupDistrib (Menu K S) :=
  ⟨fun _ _ _ => SetLike.coe_injective Set.union_mul⟩
public def coeHom : Menu K S →* Set (Obj K S) := ⟨⟨SetLike.coe,rfl⟩,fun _ _ => rfl⟩
@[simp] lemma coe_one : (↑(1 : Menu K S) : Set (Obj K S)) = 1 := rfl
@[simp] lemma mem_one : x ∈ (1 : Menu K S) ↔ x = 1 := Iff.rfl
@[simp] lemma coe_mul (m n : Menu K S) : ↑(m*n) = (m : Set (Obj K S)) * (n : Set (Obj K S)) := rfl
@[simp] lemma coe_pow (m : Menu K S) (n : ℕ) :
    (↑(m^n) : Set (Obj K S)) = (m : Set (Obj K S)) ^ n := rfl
lemma mul_mem {m n : Menu K S} (hx : x ∈ m) (hy : y ∈ n) : x*y ∈ m*n :=
  Set.mul_mem_mul hx hy
lemma pow_mem {m : Menu K S} (hx : x ∈ m) (n : ℕ) : x^n ∈ m^n :=
  Set.pow_mem_pow hx
@[simp] lemma coe_prod {J : Type*} (s : Finset J) (f : J → Menu K S) :
    (↑(∏ i ∈ s, f i) : Set (Obj K S)) = ∏ i ∈ s, (f i : Set (Obj K S)) :=
  map_prod coeHom _ _
lemma single_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    single (x*y) (mul_ne_zero hx hy) = single x hx * single y hy :=
  SetLike.coe_injective Set.singleton_mul_singleton.symm
public def map (f : S → S') : Menu K S →* Menu K S' where
  toFun m := ⟨_, m.finite.image _, m.live.map f⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one, map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)
@[simp] lemma coe_map (f : S → S') (m : Menu K S) :
    (map f m : Set (Obj K S')) = Obj.map f '' (m : Set (Obj K S)) := rfl
lemma mem_map {f : S → S'} {m : Menu K S} {y : Obj K S'} :
    y ∈ map f m ↔ ∃ x ∈ m, Obj.map f x = y := Iff.rfl
lemma map_sup (f : S → S') (m n : Menu K S) : map f (m ⊔ n) = map f m ⊔ map f n :=
  SetLike.coe_injective (Set.image_union ..)
lemma map_single (f : S → S') (hx : x ≠ 0) :
    map f (single x hx) = single (Obj.map f x) (by simpa using hx) :=
  SetLike.coe_injective Set.image_singleton
public def R (m n : Menu K S) := AsymptoticOrder (m : Set (Obj K S)) n
lemma compatible : Tropical.Compatible (R (K := K) (S := S)) where
  of_le := AsymptoticOrder.of_sub
  trans h g := AsymptoticOrder.trans h g (live _)
  mul_right z h := AsymptoticOrder.mul_right h z
  sup_le h g := AsymptoticOrder.union h g (live _)
  one_le m := by
    obtain ⟨x,h,z⟩ := m.live
    exact Dominated.tx (by rintro _ rfl; exact ⟨_,h,Obj.Res.one z⟩)
end Menu
namespace Price
public def pay (p : Price K S) (m : Menu K S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x : m => p x)
lemma pay_continuous (m : Menu K S) : Continuous (fun p : Price K S => p.pay m) :=
  Continuous.finset_sup'_apply _ fun _ _ => continuous_eval _
variable (p : Price K S) {x : Obj K S}
lemma pay_le {m : Menu K S} {a : ℝ} : p.pay m ≤ a ↔ ∀ x ∈ m, p x ≤ a := by
  simp [pay]
lemma le_pay {m : Menu K S} (hx : x ∈ m) : p x ≤ p.pay m :=
  p.pay_le.mp le_rfl x hx
lemma pay_achieve (m : Menu K S) : ∃ x ∈ m, x ≠ 0 ∧ p.pay m = p x := by
  obtain ⟨⟨x,hx⟩,hx'⟩ := Finite.exists_max (fun i : m => p i)
  have b : p.pay m ≤ p x := p.pay_le.mpr (fun _ h => hx' ⟨_,h⟩)
  by_cases z : x = 0
  · obtain ⟨y,hy,zy⟩ := m.live
    rw [z,p.zero] at b
    exact ⟨_,hy,zy,le_antisymm (b.trans (p.nonneg y)) (p.le_pay hy)⟩
  · exact ⟨_,hx,z,le_antisymm b (p.le_pay hx)⟩
@[simp]
lemma pay_single (h : x ≠ 0) : p.pay (Menu.single x h) = p x :=
  let ⟨_,h',_,e⟩ := p.pay_achieve (Menu.single x h)
  e.trans (congrArg p h')
lemma pay_nonneg (m : Menu K S) : 0 ≤ p.pay m :=
  let ⟨x,h⟩ := m.nonempty; (p.nonneg x).trans (p.le_pay h)
lemma pay_le_pay {m n : Menu K S} :
    p.pay m ≤ p.pay n ↔ ∀ x ∈ m, ∃ y ∈ n, p x ≤ p y := by
  obtain ⟨y,hy,_,e⟩ := p.pay_achieve n
  refine ⟨fun h _ hx => ⟨y,hy,(p.le_pay hx).trans (h.trans e.le)⟩, fun h =>
    p.pay_le.mpr (fun x hx => ?_)⟩
  obtain ⟨_,hz,k⟩ := h x hx
  exact k.trans (p.le_pay hz)
lemma pay_tx {m n : Menu K S} (h : AsymptoticOrder (m : Set (Obj K S)) n) : p.pay m ≤ p.pay n :=
  p.pay_le_pay.mpr (fun _ hx =>
    p.tx n.finite n.live (h.smaller (Set.singleton_subset_iff.mpr hx)))
lemma pay_mono : Monotone p.pay :=
  fun _ _ h => p.pay_tx (AsymptoticOrder.of_sub h)
@[simp] lemma pay_mul (m n : Menu K S) : p.pay (m*n) = p.pay m + p.pay n := by
  apply le_antisymm
  · rw [pay_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (p.mul_le x y).trans (add_le_add (p.le_pay hx) (p.le_pay hy))
  · obtain ⟨x,hx,zx,ex⟩ := p.pay_achieve m
    obtain ⟨y,hy,zy,ey⟩ := p.pay_achieve n
    rw [ex,ey,← p.mul zx zy]
    exact p.le_pay (Menu.mul_mem hx hy)
@[simp] lemma pay_sup (m n : Menu K S) : p.pay (m ⊔ n) = max (p.pay m) (p.pay n) := by
  refine le_antisymm (p.pay_le.mpr ?_)
    (max_le (p.pay_mono le_sup_left) (p.pay_mono le_sup_right))
  rintro x (h | h)
  · exact le_max_of_le_left (p.le_pay h)
  · exact le_max_of_le_right (p.le_pay h)
lemma tropical : Tropical.IsPrice Menu.R p.pay := ⟨p.pay_tx, p.pay_mul, p.pay_sup⟩
@[simp] lemma pay_one : p.pay 1 = 0 := p.tropical.one
@[simp] lemma pay_pow (m : Menu K S) (n : ℕ) : p.pay (m^n) = n * p.pay m :=
  p.tropical.pow _ _
lemma pay_prod {J : Type*} (s : Finset J) (f : J → Menu K S) :
    p.pay (∏ i ∈ s, f i) = ∑ i ∈ s, p.pay (f i) :=
  p.tropical.prod _ _
@[simp]
lemma pay_pull (f : S' → S) (m : Menu K S') :
    (p.pull f).pay m = p.pay (Menu.map f m) := by
  refine le_antisymm ((p.pull f).pay_le.mpr (fun x hx => ?_)) (p.pay_le.mpr ?_)
  · rw [pull_apply]
    exact p.le_pay (Menu.mem_map.mpr ⟨x,hx,rfl⟩)
  · rintro _ ⟨_,hx,rfl⟩
    exact (p.pull f).le_pay hx
@[simp]
lemma pay_scale (c : ℝ) (hc : 0 ≤ c) (m : Menu K S) : (p.scale c hc).pay m = c * p.pay m := by
  apply le_antisymm
  · exact (p.scale c hc).pay_le.mpr
      (fun _ hx => mul_le_mul_of_nonneg_left (p.le_pay hx) hc)
  · obtain ⟨x,hx,_,e⟩ := p.pay_achieve m
    rw [e]
    exact (p.scale c hc).le_pay hx
@[simp]
lemma pay_zero (m : Menu K S) : (0 : Price K S).pay m = 0 :=
  let ⟨_,_,_,e⟩ := (0 : Price K S).pay_achieve m; e
lemma ext_pay {p q : Price K S} (e : ∀ m, p.pay m = q.pay m) : p = q := by
  apply Subtype.ext; funext x
  by_cases h : x = 0
  · simp [h]
  · simpa using e (Menu.single x h)
end Price
namespace Menu
variable {v : Menu K S → ℝ} (hv : Tropical.IsPrice R v)
include hv
lemma single_le {x : Obj K S} {m : Menu K S} (hx : x ≠ 0) (h : x ∈ m) :
    v (single x hx) ≤ v m :=
  hv.mono (AsymptoticOrder.of_sub (Set.singleton_subset_iff.mpr h))
lemma achieve (m : Menu K S) :
    ∃ x ∈ m, ∃ hx, v m = v (single x hx) := by
  let T := {x : m // (x : Obj K S) ≠ 0}
  obtain ⟨y,hy,y0⟩ := m.live
  let y' : T := ⟨⟨_,hy⟩,y0⟩
  have : Nonempty T := ⟨y'⟩
  let f : T → Menu K S := fun x => single x.1 x.2
  let n := Finset.univ.sup' Finset.univ_nonempty f
  have mem (z : T) : (z.1 : Obj K S) ∈ n := by
    have le : f z ≤ n := Finset.le_sup' f (Finset.mem_univ _)
    exact le (Set.mem_singleton _)
  have r : R m n := Dominated.tx (by
    intro x hx
    by_cases z : x = 0
    · subst x; exact ⟨_,mem y', Obj.Res.zero _⟩
    · exact ⟨_,mem ⟨⟨_,hx⟩,z⟩,Obj.Res.refl _⟩)
  have k := hv.mono r
  dsimp only [n] at k
  rw [Finset.apply_sup'_eq_sup'_comp _ _ hv.sup] at k
  obtain ⟨x,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (v ∘ f)
  exact ⟨_, x.1.2, x.2, le_antisymm (k.trans e.le) (single_le hv _ x.1.2)⟩
end Menu
lemma Price.of_tropical {v : Menu K S → ℝ} (hv : Tropical.IsPrice Menu.R v) :
    ∃ p : Price K S, v = p.pay := by
  let f := fun x : Obj K S => if h : x ≠ 0 then v (Menu.single x h) else 0
  have z : f 0 = 0 := dif_neg (not_not.mpr rfl)
  have s {x} (h : x ≠ 0) : f x = v (Menu.single x h) := dif_pos h
  have nn (x) : 0 ≤ f x := by
    by_cases h : x = 0
    · rw [h,z]
    · rw [s h]
      exact hv.nonneg Menu.compatible _
  have hf : IsPrice f := {
    zero := z
    nonneg := nn
    mul := by
      intro x y hx hy
      rw [s hx,s hy,s (mul_ne_zero hx hy),Menu.single_mul,hv.mul]
    res := by
      intro x y h
      by_cases hy : y = 0
      · rw [hy,z]; exact nn x
      rw [s hy,s (h.ne hy)]
      exact hv.mono (Dominated.tx (by intro b hb; rw [show b = y from hb]; exact ⟨_,rfl,h⟩))
    tx := by
      intro x V hf hl t
      let n : Menu K S := ⟨V,hf,hl⟩
      obtain ⟨y,hy,zy,e⟩ := Menu.achieve hv n
      refine ⟨y,hy,?_⟩
      by_cases hx : x = 0
      · rw [hx,z]; exact nn y
      rw [s hx,s zy,←e]
      exact hv.mono t
  }
  let p : Price K S := ⟨f,hf⟩
  refine ⟨p, funext (fun m => ?_)⟩
  apply le_antisymm
  · obtain ⟨x,hx,zx,e⟩ := Menu.achieve hv m
    rw [e,← s zx]
    exact p.le_pay hx
  · obtain ⟨x,hx,zx,e⟩ := p.pay_achieve m
    exact e.le.trans ((s zx).le.trans (Menu.single_le hv zx hx))
lemma Menu.compare_of_unit {g : Obj K S} (hg : g ≠ 0)
    (hu : Tropical.IsPowerUnit Menu.R (Menu.single g hg))
    {m n : Menu K S} (h : ∀ p : Price K S, p.pay m ≤ p.pay n) :
    AsymptoticOrder (m : Set (Obj K S)) n := by
  refine AsymptoticOrder.of_iterates (g := g) n.live (fun d _ => ?_)
  exact Menu.compatible.iterates (x := m) (y := n) hu (fun v hv => by
    obtain ⟨p,rfl⟩ := Price.of_tropical hv
    exact h p) d
lemma Menu.tx_iff [Laws] [Finite S] [Nonempty S] (m n : Menu K S) :
    AsymptoticOrder (m : Set (Obj K S)) n ↔ ∀ p : Price K S, p.pay m ≤ p.pay n :=
  ⟨fun h p => p.pay_tx h, fun h =>
    Laws.compare _ _ m.finite m.live n.finite n.live
      (fun p => p.pay_le_pay.mp (h p))⟩
lemma Price.pay_sup' {J : Type*} (p : Price K S) {s : Finset J} (hs : s.Nonempty)
    (f : J → Menu K S) :
    p.pay (s.sup' hs f) = s.sup' hs (p.pay ∘ f) :=
  Finset.apply_sup'_eq_sup'_comp _ _ p.pay_sup
lemma Menu.mem_sup' {J : Type*} {s : Finset J} (hs : s.Nonempty)
    {f : J → Menu K S} {x : Obj K S} :
    x ∈ s.sup' hs f ↔ ∃ i ∈ s, x ∈ f i := by
  constructor
  · refine Finset.sup'_induction hs f (p := fun m => x ∈ m → ∃ i ∈ s, x ∈ f i) ?_ ?_
    · exact fun _ a _ b => Or.rec a b
    · exact fun i hi hx => ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact (Menu.le_iff.mp (Finset.le_sup' f hi)) hx
lemma Menu.motion [Laws] [Fintype S] (m : Menu K S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T} (p : Price K T) (f g : S → T),
      p.pay (Menu.map f m) ≤ p.pay (Menu.map g m) + (∑ i, p.d (f i) (g i)) * C := by
  choose C nn h using fun x : m => obj_motion (x : Obj K S)
  obtain ⟨x,hx⟩ := Finite.exists_max C
  refine ⟨_,nn x,fun p f g => p.pay_le.mpr ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (h ⟨y,hy⟩ p f g).trans (add_le_add
    (p.le_pay (mem_map.mpr ⟨_,hy,rfl⟩))
    (mul_le_mul_of_nonneg_left (hx _) (Finset.sum_nonneg (fun _ _ => p.d_nonneg ..))))
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
variable {Y J : Type}
section
variable [Finite I] [Finite J] [Finite X] [Finite Y]
namespace Raw
variable (K)
lemma label_drop {f : I → S} {g : J → S} (hs : Set.range g ⊆ Set.range f) [Nonempty X] :
    (label K f X).obj.Res (label K g X).obj := by
  rcases isEmpty_or_nonempty J with h|h
  · refine Obj.Res.pure (label_ne _ _ _) ?_
    exact ((Layout.shared g X).pure_const (1 : K)).congr (by
      intro x
      change _ = shared _ _ _ x
      simp [shared])
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply Obj.res_obj.mpr
  change (Layout.shared f X).Res (shared I X K) _ (shared J X K)
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : K) else 0)
lemma label_inj (f : I → S) (e : X ↪ Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  apply Obj.res_obj.mpr
  change (Layout.shared f Y).Res (shared I Y K) _ (shared I X K)
  have k : shared I X K = fun a => shared I Y K (fun i => e (a i)) := by
    ext; simp [shared]
  rw [k]
  exact Layout.res_pull _ hf
lemma label_le_bits (f : I → S) [Nonempty X] [Nonempty Y] (h : bits X ≤ bits Y) :
    (label K f Y).obj.Res (label K f X).obj := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact label_inj _ _ e
lemma edge_label (a b : S) :
    (edge K a b X).obj = (label K (fun i : Bool => if i then b else a) X).obj := by
  refine (obj_eq.mpr (.inl ⟨Equiv.boolArrowEquivProd X, ?_, ?_⟩)).symm
  · exact fun _ _ _ h => ⟨h false,h true⟩
  · intro x
    change shared Bool X K x = wire X K (x false,x true)
    simp [shared, wire, eq_comm]
lemma edge_symm (a b : S) :
    (edge K a b X).obj = (edge K b a X).obj := by
  refine obj_eq.mpr (.inl ⟨Equiv.prodComm _ _, fun _ _ _ h => ⟨h.2,h.1⟩, ?_⟩)
  rintro ⟨x,y⟩
  change wire X K (x,y) = wire X K (y,x)
  simp [wire, eq_comm]
end Raw
end
lemma bits_two : bits (Fin 2) = 1 := by norm_num [bits]
namespace Price
variable [Finite I] [Finite J] [Finite X] (p : Price K S)
lemma width_mono {f : I → S} {g : J → S} (h : Set.range f ⊆ Set.range g) :
    p.width f ≤ p.width g :=
  p.res (Raw.label_drop _ h)
lemma d_width (g : I → S) (i j : I) : p.d (g i) (g j) ≤ p.width g := by
  rw [d,Raw.edge_label]
  refine p.width_mono ?_
  rintro _ ⟨b,rfl⟩
  dsimp only
  split <;> exact Set.mem_range_self _
lemma d_symm (a b) : p.d a b = p.d b a := by
  rw [d,d,Raw.edge_symm]
lemma label [Nonempty X] (g : I → S) :
    p (Raw.label K g X).obj = p.width g * bits X := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt
    (p.width g / |p (Raw.label K g X).obj - p.width g * bits X|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits X⌋₊
  have lo : (m:ℝ) ≤ n * bits X :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits X ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * p.width g ≤ n * p (Raw.label K g X).obj := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  have h2 : n * p (Raw.label K g X).obj ≤ ↑(m + 1 : ℕ) * p.width g := by
    rw [width, ← p.pow, ← p.pow, Raw.label_pow, Raw.label_pow]
    apply p.res
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (p.width_nonneg g),
    mul_le_mul_of_nonneg_right hi (p.width_nonneg g)]
lemma edge [Nonempty X] (a b : S) :
    p (Raw.edge K a b X).obj = p.d a b * bits X := by
  rw [d,Raw.edge_label,Raw.edge_label,p.label]
  rfl
end Price
lemma Raw.select [Finite I] [Finite X] [Fintype J] [Nonempty J]
    (g : I → S) (r : Raw K S) (hr : r.lay.supp ⊆ Set.range g)
    (L : Layout S X) (hL : L.supp ⊆ Set.range g)
    (u : J → X → K) (hu : ∀ j, r.obj.Res (Raw.of L (u j)).obj) :
    (r.obj * (Raw.label K g J).obj).Res (Raw.of L (∑ j, u j)).obj := by
  let s := (Set.finite_range g).toFinset
  have e : (s : Set S) = Set.range g := Set.Finite.coe_toFinset _
  have sub : Set.range (fun i : s => (i : S)) ⊆ Set.range g := by
    rintro _ ⟨i,rfl⟩
    rw [← e]
    exact i.2
  refine ((Obj.Res.refl _).mul (Raw.label_drop _ sub)).trans ?_
  rw [← Raw.prod_obj, Obj.res_obj, show ∑ j, u j = fun x => ∑ j, u j x by ext; simp]
  exact Layout.res_sum_shared s (hr.trans (le_of_eq e.symm)) (hL.trans (le_of_eq e.symm))
    (fun j => Obj.res_obj.mp (hu j))
lemma Raw.format [Finite I] (g : I → S) (r : Raw K S) [Nonempty r.X]
    (hr : r.lay.supp ⊆ Set.range g) :
    (label K g r.X).obj.Res r.obj := by
  let := Fintype.ofFinite r.X
  let u (x y : r.X) := (if y = x then (1:K) else 0) * r.val x
  have h (x) : (Raw.one K S).obj.Res (Raw.of r.lay (u x)).obj :=
    Obj.Res.pure one_ne_zero ((Layout.pure_eq r.lay.local_id
      (r.lay.local_const _ x)).mul (r.lay.pure_const _))
  have e : ∑ x, u x = r.val := by ext; simp [u]
  have a := Raw.select g (Raw.one K S) (by
      rintro _ ⟨x,y,n⟩
      exact (n trivial).elim) r.lay hr u h
  rw [one_obj,one_mul,e] at a
  exact a
lemma Price.cost [Finite I] (p : Price K S) (r : Raw K S) (g : I → S)
    (hr : r.lay.supp ⊆ Set.range g) :
    p r.obj ≤ p.width g * bits r.X := by
  by_cases z : r.obj = 0
  · rw [z,p.zero]; exact mul_nonneg (p.width_nonneg g) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨x⟩
  rw [← p.label]
  exact p.res (r.format g hr)
public def coin (K S : Type) [Field K] [Finite S] : Obj K S :=
  (Raw.label K id (Fin 2)).obj
section Compare
variable [Finite S]
lemma coin_ne : coin K S ≠ 0 := Raw.label_ne _ _ _
lemma coin_large (x : Obj K S) :
    ∀ᶠ n in atTop, ((coin K S)^n).Res x := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · exact Eventually.of_forall (fun _ => by rw [z]; exact Obj.Res.zero _)
  obtain ⟨i,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨i⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (bits r.X))]
    with n hn
  rw [coin,Raw.label_pow]
  refine Obj.Res.trans ?_ (r.format id (by simp))
  apply Raw.label_le_bits
  simpa [bits_fun,bits_two]
lemma coin_unit : Tropical.IsPowerUnit Menu.R (Menu.single (coin K S) coin_ne) := by
  intro m
  obtain ⟨n,hn⟩ := (eventually_all.mpr (fun x : m => coin_large (x : Obj K S))).exists
  exact ⟨n,Dominated.tx (fun x hx => ⟨_,Set.pow_mem_pow (Set.mem_singleton _),hn ⟨x,hx⟩⟩)⟩
lemma AsymptoticOrder.of_prices (U V : Set (Obj K S)) (hu : U.Finite) (hu' : Live U)
    (hv : V.Finite) (hv' : Live V)
    (h : ∀ (p : Price K S) x, x ∈ U → ∃ y ∈ V, p x ≤ p y) :
    AsymptoticOrder U V :=
  Menu.compare_of_unit coin_ne coin_unit (m := ⟨U,hu,hu'⟩) (n := ⟨V,hv,hv'⟩)
    (fun p => p.pay_le_pay.mpr (h p))
end Compare
lemma relay [Finite X] [Fintype I] [Finite Y] (t : X → K)
    (L M : Layout S X)
    (c : I → X → Y) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    ((Raw.of L t).obj * ∏ i, (Raw.edge K (a i) (b i) Y).obj).Res
      (Raw.of M t).obj := by
  let := Fintype.ofFinite X
  let E := fun i => Raw.edge K (a i) (b i) Y
  let q := (Raw.of L t).prod (Raw.pi E)
  rw [← Raw.pi_obj E, ← Raw.prod_obj, Obj.res_obj]
  change q.lay.Res q.val M t
  let f : X × X → q.X := fun p => (p.2, fun i => (c i p.1,c i p.2))
  have hf : (M.prod L).Local q.lay f := by
    intro s x y e
    refine ⟨e.2,fun i => ⟨?_,?_⟩⟩
    · rintro rfl; exact hnew i _ _ e.1
    · rintro rfl; exact hold i _ _ e.2
  have k (x y : X) : q.val (f (x,y)) = t y * (if x = y then 1 else 0) := by
    change t y * ∏ i, (if c i x = c i y then (1:K) else 0) = _
    rw [Finset.prod_boole]
    simp [show (∀ i, c i x = c i y) ↔ x = y from ⟨hsep x y,by rintro rfl; simp⟩]
  simpa [k] using Layout.res_pull_contract q.val hf ((M.prod L).pure_const 1)
namespace Price
variable (p : Price K S)
lemma relay_cost [Finite X] [Fintype I] [Finite Y] [Nonempty Y]
    (t : X → K) (L M : Layout S X)
    (c : I → X → Y) (a b : I → S)
    (hold : ∀ i, L.At (b i) (c i)) (hnew : ∀ i, M.At (a i) (c i))
    (hsep : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    p (Raw.of M t).obj ≤ p (Raw.of L t).obj + (∑ i, p.d (a i) (b i)) * bits Y := by
  refine (p.res (relay t L M c a b hold hnew hsep)).trans ((p.mul_le _ _).trans ?_)
  gcongr
  exact (p.prod_le _ _).trans (by simp only [p.edge, Finset.sum_mul]; rfl)
lemma pure_cost (r : Raw K S) (h : r.lay.Pure r.val) : p r.obj = 0 :=
  le_antisymm ((p.res (Obj.Res.pure one_ne_zero h)).trans p.one.le) (p.nonneg _)
lemma colocate (x : Obj K S') (a : S) :
    p (Obj.map (fun _ => a) x) = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj]
  apply p.pure_cost
  have h : (r.lay.map (fun _ => a)).At a r.val :=
    fun _ _ e => congrArg r.val (r.lay.separate (fun i => e i rfl))
  exact h.pure
lemma width_star [Fintype I] (g : I → S) (a : S) :
    p.width g ≤ ∑ i, p.d a (g i) := by
  let r := Raw.label K g (Fin 2)
  let c (i : I) (x : I → Fin 2) := x i
  have h (i : I) : r.lay.At (g i) (c i) := fun _ _ e => e i rfl
  refine (p.relay_cost r.val (r.lay.map (fun _ => a)) r.lay c g (fun _ => a)
    (fun i => (h i).map _) h (fun _ _ e => funext e)).trans ?_
  change p (Obj.map (fun _ => a) r.obj) + _ ≤ _
  simp_rw [p.colocate, zero_add, bits_two, mul_one]
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => p.d_symm _ _))
lemma move (r : Raw K S') (s : Finset S') (hs : r.lay.supp ⊆ s) (f g : S' → S) :
    p (Obj.map f r.obj) ≤ p (Obj.map g r.obj) + (∑ i ∈ s, p.d (f i) (g i)) * bits r.X := by
  by_cases z : r.obj = 0
  · rw [z,map_zero,map_zero,p.zero,zero_add]
    exact mul_nonneg (Finset.sum_nonneg (fun _ _ => p.d_nonneg ..)) (bits_nonneg _)
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨x⟩
  let c (i : s) (x : r.X) := (r.lay.coord i x).out
  have h (i : s) : r.lay.At i (c i) := (r.lay.at_coord i).then_apply _
  have k (y z : r.X) (e : ∀ i, c i y = c i z) : y = z := by
    refine r.lay.separate (fun i => ?_)
    by_cases hi : i ∈ r.lay.supp
    · rw [← r.lay.coord_eq_iff]
      simpa only [c,Layout.coord_out] using congrArg (r.lay.coord i) (e ⟨i,hs hi⟩)
    exact r.lay.rel_of_notMem hi y z
  rw [← Finset.sum_attach]
  exact p.relay_cost r.val (r.lay.map g) (r.lay.map f) c (fun i => f i) (fun i => g i)
    (fun i => (h i).map g) (fun i => (h i).map f) k
lemma empty_sites [IsEmpty S] (x : Obj K S) : p x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · rw [z,p.zero]
  obtain ⟨i,_⟩ := r.exists_ne z
  exact p.pure_cost r ((r.lay.pure_const (r.val i)).congr (fun _ =>
    congrArg r.val (r.lay.separate (by simp))))
lemma bound (D : S → S → ℝ) (x : Obj K S) :
    ∃ (M : ℝ) (s : Finset S), ∀ p : Price K S,
      (∀ a ∈ s, ∀ b ∈ s, p.d a b ≤ D a b) → p x ≤ M := by
  rcases isEmpty_or_nonempty S with e | ⟨⟨a⟩⟩
  · exact ⟨0, ∅, fun p _ => (p.empty_sites _).le⟩
  obtain ⟨r,rfl⟩ := x.exists_rep
  let s := r.lay.finite_supp.toFinset
  refine ⟨(∑ i ∈ s, D i a) * bits r.X, insert a s, fun p h => ?_⟩
  have k := p.move r s (by simp [s]) id (fun _ => a)
  rw [Obj.map_id,p.colocate,zero_add] at k
  exact k.trans (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum (fun _ hi => h _ (Finset.mem_insert_of_mem hi) _ (by simp)))
    (bits_nonneg _))
lemma compact (D : S → S → ℝ) :
    IsCompact {p : Price K S | ∀ a b, p.d a b ≤ D a b} := by
  apply compact_of
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun a =>
      isClosed_iInter (fun b => isClosed_le (continuous_d a b) continuous_const))
  · intro x
    obtain ⟨_,_,h⟩ := bound D x
    exact ⟨_,fun p hp => h p (fun a _ b _ => hp a b)⟩
lemma ultralimit {A : Type*} (D : S → S → ℝ) (f : A → Price K S) (l : Ultrafilter A)
    (h : ∀ a b, ∀ᶠ i in (l : Filter A), (f i).d a b ≤ D a b) :
    ∃ p, Tendsto f (l : Filter A) (𝓝 p) := by
  have lim (x) : ∃ v, Tendsto (fun i => f i x) (l : Filter A) (𝓝 v) := by
    obtain ⟨M,s,hM⟩ := bound D x
    have ev : ∀ᶠ i in (l : Filter A), ∀ a ∈ s, ∀ b ∈ s, (f i).d a b ≤ D a b :=
      (eventually_all_finset _).mpr (fun a _ =>
        (eventually_all_finset _).mpr (fun b _ => h a b))
    obtain ⟨v,_,k⟩ := isCompact_Icc.ultrafilter_le_nhds
      (s := Set.Icc 0 M) (l.map (fun i => f i x))
      (le_principal_iff.mpr (ev.mono (fun i hi => ⟨(f i).nonneg _,hM _ hi⟩)))
    exact ⟨_,k⟩
  choose v hv using lim
  have t : Tendsto (fun i => (f i : Obj K S → ℝ)) (l : Filter A) (𝓝 v) :=
    tendsto_pi_nhds.mpr hv
  exact ⟨⟨v,closed.mem_of_tendsto t (Eventually.of_forall (fun i => (f i).spec))⟩,
    tendsto_subtype_rng.mpr t⟩
end Price
section Sum
variable [Finite I] [Finite X] [Fintype J] [Nonempty J]
lemma tx_sum (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (V : Set (Obj K S)) (hl : Live V)
    (hV : ∀ j, (Raw.of L (t j)).obj * (Raw.label K g J).obj ∈ V) :
    AsymptoticOrder {(Raw.of L (∑ j, t j)).obj} V := by
  apply tx_of_exact hl
  intro ε he
  obtain ⟨n,hn,hcard⟩ :=
    ((eventually_gt_atTop 0).and (eventually_bits_types J he)).exists
  let w (f : Fin n → J) := tpi (fun i => t (f i))
  have eq (f) : (Raw.of (L.pow n) (w f)).obj = ∏ i, (Raw.of L (t (f i))).obj :=
    Raw.pi_obj (fun i => Raw.of L (t (f i)))
  refine ⟨n,hn,(Raw.of L (∑ j, t j)).power n, Raw.power_obj ..,
    J → Fin (n+1), inferInstance, inferInstance, hcard,
    fun a => ∑ f, if wordType f = a then w f else 0, ?_, ?_⟩
  · intro x
    change ∏ i, (∑ j, t j) (x i) = ∑ _, _
    rw [show (∑ j, t j) = fun y => ∑ j, t j y by ext; simp, Fintype.prod_sum]
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp [w,ite_apply]
  intro a
  obtain ⟨f,hf⟩ : ∃ f : Fin n → J, ∀ b, wordType b = a → wordType f = a := by
    by_cases k : ∃ f : Fin n → J, wordType f = a
    · exact ⟨_,fun _ _ => k.choose_spec⟩
    · exact ⟨Classical.ofNonempty,fun _ q => (k ⟨_,q⟩).elim⟩
  have hs := (L.supp_pow n).trans h
  refine ⟨_,?_,Raw.select g (Raw.of (L.pow n) (w f)) hs (L.pow n) hs _ (fun b => ?_)⟩
  · rw [eq, ← Raw.label_pow]
    exact Set.mem_pow_iff_prod.mpr
      ⟨fun i => (Raw.of L (t (f i))).obj * (Raw.label K g J).obj, fun i => hV _,
        by simp [Finset.prod_mul_distrib]⟩
  · dsimp only
    split
    next hb =>
      obtain ⟨e,he⟩ := perm_of_wordType_eq ((hf b hb).trans hb.symm)
      rw [eq,eq,Fintype.prod_equiv e _ (fun i => (Raw.of L (t (b i))).obj)
        (fun i => by simp only [he])]
      exact .refl _
    next =>
      rw [(Raw.obj_zero (r := Raw.of _ 0)).mpr rfl]
      exact Obj.Res.zero _
namespace Price
variable (p : Price K S)
lemma sum_hit (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g)
    (z : (Raw.of L (∑ j, t j)).obj ≠ 0) :
    ∃ j, (Raw.of L (t j)).obj ≠ 0 ∧
      p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  have hn : ∃ j, t j ≠ 0 := by
    by_contra! k
    exact Raw.obj_ne.mp z (show ∑ j, t j = _ from Finset.sum_eq_zero (fun _ _ => k _))
  obtain ⟨i,hi⟩ := hn
  let y (j) := (Raw.of L (t j)).obj * (Raw.label K g J).obj
  let V : Menu K S := ⟨Set.range y, Set.finite_range _,
    y i, Set.mem_range_self _, mul_ne_zero (Raw.obj_ne.mpr hi) (Raw.label_ne _ _ _)⟩
  obtain ⟨_,⟨j,rfl⟩,hz,e⟩ := p.pay_achieve V
  obtain ⟨_,hx,k⟩ := p.tx V.finite V.live
    (tx_sum L t g h _ V.live (fun _ => Set.mem_range_self _))
  rw [← p.label]
  exact ⟨j,(mul_ne_zero_iff.mp hz).1,
    k.trans ((p.le_pay hx).trans (e.le.trans (p.mul_le _ _)))⟩
lemma summation (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p (Raw.of L (∑ j, t j)).obj ≤ p (Raw.of L (t j)).obj + p.width g * bits J := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.zero]
    exact ⟨Classical.ofNonempty,
      add_nonneg (p.nonneg _) (mul_nonneg (p.width_nonneg _) (bits_nonneg _))⟩
  obtain ⟨_,_,b⟩ := p.sum_hit L t g h z
  exact ⟨_,b⟩
lemma ρ_sum (L : Layout S X) (t : J → X → K)
    (g : I → S) (h : L.supp ⊆ Set.range g) :
    ∃ j, p.ρ (Raw.of L (∑ j, t j)).obj ≤
      p.ρ (Raw.of L (t j)).obj * 2 ^ (p.width g * bits J) := by
  by_cases z : (Raw.of L (∑ j, t j)).obj = 0
  · rw [z,p.ρ_zero]
    exact ⟨Classical.ofNonempty,mul_nonneg (p.nonneg_ρ _) (by positivity)⟩
  obtain ⟨j,hj,k⟩ := p.sum_hit L t g h z
  refine ⟨j,?_⟩
  rw [p.ρ_of z,p.ρ_of hj,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) k
end Price
end Sum
lemma profile (p : Price ℂ Plane) :
    ∃ v : Flat.Profile, ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) t,
      v.ρ L t = p.ρ (Raw.of L t).obj := by
  let r {X} (L : Layout Plane X) t :=
    if _ : Finite X then p.ρ (Raw.of L t).obj else 0
  have eq {X} [Finite X] (L : Layout Plane X) t : r L t = p.ρ (Raw.of L t).obj :=
    dif_pos (by assumption)
  let v : Flat.Profile := {
    ρ := r
    nonneg := by intros; rw [eq]; exact p.nonneg_ρ _
    zero := by intros; rw [eq,Raw.obj_zero.mpr, p.ρ_zero]; rfl
    mono := by intros; rw [eq,eq]; apply p.ρ_res; exact Obj.res_obj.mpr (by assumption)
    prod := by
      intro J _ X _ _ L t
      simp only [eq, ← p.ρ_prod]
      exact congrArg p.ρ (Raw.pi_obj (fun i => Raw.of (L i) (t i)))
    weak := by
      intro s
      let g (i : s) := (i : Plane)
      refine ⟨_,p.width_nonneg g,?_⟩
      intro X _ _ L h J _ _ t
      simp only [eq]
      exact p.ρ_sum L t g (fun _ hx => ⟨⟨_,h hx⟩,rfl⟩)
  }
  exact ⟨v,fun _ _ => eq ..⟩
open WireGeometry
public def Price.logPrice [Finite S] (p : Price ℂ S) : LogPrice S where
  val L T := p (Raw.of L T).obj
  d := p.d
  penalty := p.width id
  penalty_nonneg := p.width_nonneg _
  restriction _ h := p.res (Obj.res_obj.mpr h)
  prod L M T U h k := p.mul (x := (Raw.of L T).obj) (y := (Raw.of M U).obj) (Raw.obj_ne.mpr h) (Raw.obj_ne.mpr k)
  pow L T _ n := by
    change p ((Raw.of L T).power n).obj = _
    rw [Raw.power_obj,p.pow]
  wire _ _ _ _ _ := p.edge _ _
  add {X} _ L {T U} _ _ _ := by
    obtain ⟨j,b⟩ := p.summation L (fun b : Bool => if b then T else U) id (by simp)
    simp only [bits_bool,mul_one,Fintype.sum_bool,↓reduceIte,Bool.false_eq_true] at b
    apply b.trans
    split
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
lemma Price.complex_laws [PriceGeometry] (p : Price ℂ S) : WireLaws p.d := by
  have h {J : Type} [Finite J] [Nonempty J] (f : J → S) : WireLaws (Distance.pull p.d f) := by
    rw [show Distance.pull p.d f = (p.pull f).d from funext
      (fun _ => funext (fun _ => (p.d_pull ..).symm))]
    exact PriceGeometry.laws (p.pull f).logPrice
  exact {
    self := fun x => (h ![x]).self 0
    comm := p.d_symm
    triangle := fun x y z => (h ![x,y,z]).triangle 0 1 2
    convex := fun a b z a' b' z' => (h ![a,b,z,a',b',z']).convex 0 1 2 3 4 5
    crossing := fun x y z w t u δ ht hu hl hr a a' m m' =>
      (h ![x,y,z,w,a,a',m,m']).crossing 0 1 2 3 t u δ ht hu hl hr 4 5 6 7
  }
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Extension ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
lemma AsymptoticSpan.unmap {x : Obj K S} {i : S → S'} {f : S' → S}
    {Y : Set (Obj K S')} {Z : Set (Obj K S)}
    (h : AsymptoticSpan (Obj.map i x) Y) (hi : Function.LeftInverse f i)
    (g : (Packets Y).pre i ⊆ Packets Z) :
    AsymptoticSpan x Z := by
  intro c ε he
  obtain ⟨A,hf,ha,t⟩ := h c ε he
  refine ⟨A.pre i, Alpha.finite_pre hf hi, fun p hp => g (ha hp), ?_⟩
  filter_upwards [t] with n tn
  rw [← map_pow] at tn
  exact tn.word_unmap hi
lemma AsymptoticOrder.retract {i : S → S'}
    {A Z : Set (Obj K S)} {Y : Set (Obj K S')}
    (h : AsymptoticOrder (Obj.map i '' A) Y)
    [Finite I] [Nonempty I] (f : I → S' → S)
    (hf : ∀ j, Function.LeftInverse (f j) i)
    (g : ∀ (m : ℕ) y, y ∈ Y^m → ∃ j, Obj.map (f j) y ∈ Z^m) :
    AsymptoticOrder A Z := by
  intro T _ _ r m x hx s z hr
  let d : T → I → T := fun a _ => a
  let e : I → (I → T) → T := fun j u => u j
  have hed (j) : Function.LeftInverse (e j) d := fun _ => rfl
  let b : S' → I → T := fun s j => r (f j s)
  have hx' : Obj.map d x ∈ (Obj.map b '' (Obj.map i '' A)) ^ m := by
    rw [← Set.image_pow] at hx
    rw [← Set.image_pow, ← Set.image_pow]
    obtain ⟨x,hx,rfl⟩ := hx
    refine ⟨_, ⟨x,hx,rfl⟩,?_⟩
    rw [Obj.map_map,Obj.map_map,
      show b ∘ i = d ∘ r from funext (fun _ => funext (fun j => congrArg r (hf j _)))]
  have hr' := hr.map d
  rw [map_mul] at hr'
  refine (h _ b m _ hx' _ _ hr').unmap (hed Classical.ofNonempty) ?_
  rintro ⟨n,u⟩ ⟨w,hw,k⟩
  change w.Res (Obj.map d u) at k
  rw [mul_pow, Set.singleton_pow, ← pow_mul, ← Set.image_pow] at hw
  obtain ⟨_,rfl,_,⟨y,hy,rfl⟩,rfl⟩ := hw
  obtain ⟨j,hj⟩ := g _ _ hy
  have mvd : Obj.map (e j) (Obj.map b y) = Obj.map r (Obj.map (f j) y) := by
    rw [Obj.map_map,Obj.map_map]
    rfl
  have k' := k.map (e j)
  rw [map_mul,map_pow,mvd,Obj.leftInverse_map (hed j),Obj.leftInverse_map (hed j)] at k'
  refine ⟨_,?_,k'⟩
  rw [mul_pow,Set.singleton_pow, ← pow_mul, ← Set.image_pow]
  exact Set.mul_mem_mul rfl ⟨_,hj,rfl⟩
lemma balance {k m : ℕ} (hk : 0 < k) (w : Fin (k*m) → ℝ) (b M : ℝ)
    (hw : ∀ i, w i ∈ Set.Icc 0 M)
    (h : ∑ i, w i ≤ m*b) :
    ∃ e : Fin m × Fin k ≃ Fin (k*m), ∀ i, ∑ j, w (e (i,j)) ≤ b + M := by
  obtain _|k := k
  · cases hk
  let e := (Equiv.prodComm (Fin m) (Fin (k+1))).trans
    (finProdFinEquiv.trans (Tuple.sort w))
  refine ⟨e,fun i => ?_⟩
  have dif (i') : ∑ j, w (e (i,j)) ≤ ∑ j, w (e (i',j)) + M := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j => w (e (i',j)))]
    refine add_le_add ((Finset.sum_le_sum (fun j _ => ?_)).trans
      (le_add_of_nonneg_left (hw _).1)) (hw _).2
    refine Tuple.monotone_sort w (a := finProdFinEquiv (j.castSucc,i))
      (b := finProdFinEquiv (j.succ,i')) ?_
    change i.val + m*j.val ≤ i'.val + m*(j.val + 1)
    rw [Nat.mul_add,Nat.mul_one];omega
  have sum : ∑ i', ∑ j, w (e (i',j)) = ∑ a, w a :=
    (Fintype.sum_prod_type (fun p => w (e p))).symm.trans (e.sum_comp _)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  rw [← mul_le_mul_iff_right₀ hm,mul_add]
  have d := Finset.sum_le_sum (s := Finset.univ) (fun i' _ => dif i')
  simp only [Finset.sum_add_distrib, sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at d
  exact d.trans (add_le_add h le_rfl)
section
variable [Fintype I] [Nonempty I] (p : Price K S)
  (i : S → S') (f : I → S' → S)
  (hf : ∀ j, Function.LeftInverse (f j) i)
  (t : I → ℝ) (ht : ∀ j, 0 ≤ t j) (hone : ∑ j, t j = 1)
include ht hone in
lemma some_le_average (c : I → ℝ) :
    ∃ j, c j ≤ ∑ l, t l * c l := by
  obtain ⟨j,hj⟩ := Finite.exists_min c
  exact ⟨j, calc
    c j = ∑ l, t l * c j := by rw [← Finset.sum_mul,hone,one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (hj _) (ht _))⟩
include hf ht hone
lemma stretch_bound (A : Menu K S) (Y : Menu K S') (b : ℝ)
    (hb : ∀ y ∈ Y, ∑ j, t j * p (Obj.map (f j) y) ≤ b)
    (h : Menu.R (Menu.map i A) Y) :
    p.pay A ≤ b := by
  let W := Finset.univ.sup' Finset.univ_nonempty (fun j => Menu.map (f j) Y)
  have mem (j) (y) (hy : y ∈ Y) : Obj.map (f j) y ∈ W :=
    (Menu.mem_sup' _).mpr ⟨j,Finset.mem_univ _,Menu.mem_map.mpr ⟨y,hy,rfl⟩⟩
  let M := p.pay W
  apply Tropical.le_of_amortized M
  intro k hk
  let Z : Menu K S := ⟨{x | x ∈ W^k ∧ p x ≤ k*b+M}, ((W^k).finite).subset
    (fun _ hx => hx.1), by
      obtain ⟨y,hy,z⟩ := Y.live
      obtain ⟨j,hj⟩ := some_le_average t ht hone (fun j => p (Obj.map (f j) y))
      refine ⟨_, ⟨Menu.pow_mem (mem j y hy) k,?_⟩, pow_ne_zero k (by simpa using z)⟩
      rw [p.pow]
      exact (mul_le_mul_of_nonneg_left (hj.trans (hb y hy)) (by positivity)).trans
        (le_add_of_nonneg_right (p.pay_nonneg _))⟩
  rw [← p.pay_pow]
  suffices H : Menu.R (A^k) Z from
    (p.pay_tx H).trans (p.pay_le.mpr (fun _ hx => hx.2))
  have hk' : Menu.R (Menu.map i (A^k)) (Y^k) := by
    rw [map_pow]
    exact AsymptoticOrder.pow h _
  refine AsymptoticOrder.retract hk' f hf ?_
  intro m y hy
  rw [Menu.coe_pow, ← pow_mul] at hy
  obtain ⟨w,hw,rfl⟩ := Set.mem_pow_iff_prod.mp hy
  obtain ⟨j,hj⟩ := some_le_average t ht hone (fun j => ∑ l, p (Obj.map (f j) (w l)))
  simp_rw [Finset.mul_sum] at hj
  rw [Finset.sum_comm] at hj
  let x := fun l => Obj.map (f j) (w l)
  have hx (l) : x l ∈ W := mem _ _ (hw l)
  have tot : ∑ l, p (x l) ≤ m*(k*b) := by
    calc
      _ ≤ ∑ _l : Fin (k*m), b := hj.trans (Finset.sum_le_sum (fun _ _ => hb _ (hw _)))
      _ = _ := by simp; ring
  obtain ⟨e,he⟩ := balance hk (fun l => p (x l)) _ M
    (fun l => ⟨p.nonneg _,p.le_pay (hx l)⟩) tot
  refine ⟨j,Set.mem_pow_iff_prod.mpr ⟨fun u => ∏ l, x (e (u,l)), fun u =>
    ⟨Set.mem_pow_iff_prod.mpr ⟨_,fun _ => hx _,rfl⟩,
      (p.prod_le _ _).trans (he u)⟩,?_⟩⟩
  rw [map_prod]
  exact (Fintype.prod_prod_type (fun a => x (e a))).symm.trans (e.prod_comp _)
lemma stretch_finite [Finite S'] :
    ∃ q : Price K S', q.pull i = p ∧
      ∀ x, q x ≤ ∑ j, t j * p (Obj.map (f j) x) := by
  let r x := ∑ j, t j * p (Obj.map (f j) x)
  let L (m : Menu K S') b := ∃ A, Menu.map i A = m ∧ p.pay A = b
  let U (m : Menu K S') b := ∀ x ∈ m, r x ≤ b
  have c : Tropical.Constraints L U := {
    one := ⟨1,map_one _,p.pay_one⟩
    upper := by
      rintro _ _ ⟨A,rfl,rfl⟩ _ ⟨x,hx,rfl⟩
      have e (j) := Obj.leftInverse_map (hf j) x
      simp only [r,e,← Finset.sum_mul,hone,one_mul]
      exact p.le_pay hx
    mul := by
      rintro _ _ _ _ ⟨A,rfl,rfl⟩ ⟨B,rfl,rfl⟩
      exact ⟨_,map_mul _ _ _,p.pay_mul _ _⟩
    mul_upper := by
      rintro m n a b ha hb _ ⟨x,hx,y,hy,rfl⟩
      refine le_trans ?_ (add_le_add (ha x hx) (hb y hy))
      unfold r
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [map_mul,← mul_add]
      exact mul_le_mul_of_nonneg_left (p.mul_le _ _) (ht j)
    sup := by
      rintro _ _ _ _ ha hb x (h|h)
      · exact le_max_of_le_left (ha x h)
      · exact le_max_of_le_right (hb x h)
  }
  have up {x} (h : x ≠ 0) : U (Menu.single x h) (r x) := fun _ hy => (congrArg r hy).le
  obtain ⟨v,hv,he,hb⟩ := Menu.compatible.extend coin_unit (up coin_ne) c (by
    rintro _ Y _ b ⟨A,rfl,rfl⟩
    exact stretch_bound p i f hf t ht hone A Y b)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  refine ⟨q,Price.ext_pay (fun A => (q.pay_pull i A).trans (he _ _ ⟨_,rfl,rfl⟩)),
    fun x => ?_⟩
  by_cases z : x = 0
  · simp [z]
  rw [← q.pay_single z]
  exact hb _ _ (up z)
end
lemma stretch [Finite S'] (p : Price K S) (i : S → S') (f g : S' → S)
    (hf : Function.LeftInverse f i) (hg : Function.LeftInverse g i)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ q : Price K S', q.pull i = p ∧
      ∀ x, q x ≤ (1-t) * p (Obj.map f x) + t * p (Obj.map g x) := by
  simpa [Fintype.sum_bool] using stretch_finite p i (fun b : Bool => cond b f g)
    (by rintro (_|_); exact hg; exact hf) (fun b => cond b (1-t) t)
    (by rintro (_|_); exact ht.1; exact sub_nonneg.mpr ht.2) (by simp)
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
open Filter Topology
open scoped Pointwise
variable {K S S' I X : Type} [Field K]
variable {Y : Type}
public def Mask (r s : Raw K S) : Prop :=
  ∃ k : r.X × s.X → ℤ, (r.lay.prod s.lay).Pure k ∧
    (∀ p, k p = 0 ∨ k p = 1) ∧
    ∀ j, s.val j = ∑ᶠ i, r.val i * (k (i,j) : K)
lemma Mask.res {r s : Raw K S} (h : Mask r s) : r.obj.Res s.obj :=
  let ⟨_,hk,_,e⟩ := h
  Obj.res_obj.mpr ⟨_,hk.hom (Int.castRingHom K),e⟩
lemma mask_basis (r : Raw K S) (hz : r.obj ≠ 0) [Finite X] (L : Layout S X) (i : X) :
    ∃ d : K, d ≠ 0 ∧ Mask r (Raw.of L (fun j => if j = i then d else 0)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨x,z⟩ := r.exists_ne hz
  refine ⟨r.val x,z,_,Layout.pure_eq (r.lay.prod L).local_id
    ((r.lay.prod L).local_const _ (x,i)),?_,?_⟩
  · intro; split <;> simp
  · intro j
    change (if j = i then _ else _) = _
    simp [finsum_eq_sum_of_fintype, ite_and]
public def Receives (A : Alpha K S) (V : Set (Obj K S)) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ x ∈ V^m, ∃ r : Raw K S, r.obj = x ∧
    ∀ (n : ℕ), 0 < n → ∀ s : Raw K S, Mask (r.power n) s → (m*n,s.obj) ∈ A
section
variable {A : Alpha K S} {V : Set (Obj K S)}
lemma Receives.complete (h : Receives A V) (hl : Live V) : Complete A := by
  apply complete_of_basis
  intro m hm X _ L i
  obtain ⟨x,hx,z⟩ := hl.pow m
  obtain ⟨r,rfl,hr⟩ := h m hm x hx
  obtain ⟨d,hd,k⟩ := mask_basis (r.power 1) (by rwa [Raw.power_obj,pow_one]) L i
  exact ⟨d,hd,by simpa using hr _ Nat.one_pos _ k⟩
variable [Finite S]
lemma rate_mask (hc : Complete A) {m : ℕ} (hm : 0 < m)
    (r s : Raw K S) (h : r.obj.Res s.obj)
    (g : ∀ n : ℕ, 0 < n → ∀ z : Raw K S, Mask (r.power n) z → (m*n,z.obj) ∈ A) :
    Rate A m s.obj 0 := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨k,hk,e⟩ := (Layout.res_iff ..).mp (Obj.res_obj.mp h)
  apply rate_of_exact hc hm
  intro ε he
  obtain ⟨n,hn,np⟩ := ((eventually_gt_atTop 0).and
    (eventually_poly_le (Fintype.card (r.X × s.X))
      (show 0 < ε*m by positivity))).exists
  obtain ⟨B,_,hB,c,k',sync,pure,zeroone⟩ := TensorHeight.mask_pow hk n
  let mask (b : B) (z : (Fin n → r.X) × (Fin n → s.X)) :=
    k' b (fun i => (z.1 i,z.2 i))
  have sync' (x : Fin n → r.X) (y : Fin n → s.X) :
      ∏ i, k (x i,y i) = ∑ b, c b * mask b (x,y) :=
    sync (fun i => (x i,y i))
  let t b y := ∑ x, tpow r.val n x * (mask b (x,y) : K)
  have sum (y) : tpow s.val n y = ∑ b, c b * t b y := by
    simp_rw [tpow_apply,e,Fintype.prod_sum, Finset.prod_mul_distrib, sync', Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [t, Finset.mul_sum,mul_left_comm]
  have masks (b) : Mask (r.power n) (Raw.of (s.lay.pow n) (t b)) := by
    refine ⟨mask b,(pure b).pull (fun _ _ _ h i => ⟨h.1 i,h.2 i⟩),fun _ => zeroone b _,?_⟩
    intro y
    rw [finsum_eq_sum_of_fintype]
  refine ⟨n,hn,?_⟩
  rw [← Raw.power_obj]
  refine (Single.of_sum (s.lay.pow n) _ t c sum
    (fun b => Single.atom (g n hn _ (masks b)) (by positivity))).mono Set.Subset.rfl ?_
  rw [add_zero,Nat.cast_mul,← mul_assoc]
  rcases isEmpty_or_nonempty B with _|_
  · rw [bits_subsingleton]; positivity
  · rw [bits_le_iff]
    exact le_trans (by exact_mod_cast hB) np
lemma AsymptoticSpan.mask {x : Obj K S} (buy : AsymptoticSpan x V) (hl : Live V) (h : Receives A V) :
    Rate A 1 x 0 := by
  have hc := h.complete hl
  refine (buy_iff.mp buy).substitute hc Nat.one_pos ?_
  rintro m z ⟨y,hy,k⟩ hm
  obtain ⟨r,rfl,g⟩ := h m hm y hy
  obtain ⟨s,rfl⟩ := z.exists_rep
  exact rate_mask hc hm _ _ k g
end
variable {F : Type} [Field F] (σ : K →+* F)
lemma Raw.unbase [Finite X] (L : Layout S X) (t : X → F)
    (x : Obj K S) (h : (of L t).obj = Obj.base σ x) :
    ∃ u : X → K, (of L u).obj = x ∧ ∀ i, σ (u i) = t i := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← base_obj] at h
  rcases obj_eq.mp h with ⟨e,he,k⟩ | ⟨z,k⟩
  · exact ⟨fun i => r.val (e i),obj_eq.mpr (.inl ⟨e,he,fun _ => rfl⟩),fun i => (k i).symm⟩
  · refine ⟨0,(obj_zero.mpr rfl).trans ((base_obj_zero σ).mp (obj_zero.mpr k)).symm,?_⟩
    change t = 0 at z
    simp [z]
lemma ShortEntry.base {c : ℝ} {x : K} (h : ShortEntry c x) : ShortEntry c (σ x) := by
  intro hf
  obtain ⟨hx,g⟩ := h (NumberField.of_ringEquiv _ _ σ.rangeRestrictFieldEquiv.symm)
  exact ⟨hx.map σ.toIntAlgHom,fun τ => g (τ.comp σ)⟩
lemma DualBound.unbase {A : Set (Obj K S)} {B : Set (Obj F S)}
    {c b : ℝ} {x : Obj K S}
    (t : DualBound B c b (Obj.base σ x)) (g : B ⊆ Obj.base σ '' A) :
    DualBound A c b x := by
  rintro X _ L v rfl
  obtain ⟨W,n,m,h⟩ := t _ L (fun i => σ (v i)) rfl
  have lift (w) (hw : w ∈ W) : ∃ u : X → K, (Raw.of L u).obj ∈ A ∧ ∀ i, σ (u i) = w i := by
    obtain ⟨y,hy,e⟩ := g (m w hw)
    obtain ⟨u,rfl,k⟩ := Raw.unbase σ L w y e.symm
    exact ⟨_,hy,k⟩
  choose! u hu e using lift
  refine Tests.of_family W u n hu (fun f hf k => σ.injective ?_)
  rw [map_zero,map_sum]
  simp_rw [map_mul]
  refine h (fun i => σ (f i)) (fun i => (hf i).base _) (fun w hw => ?_)
  simpa [map_sum,e w hw] using congrArg σ (k w hw)
lemma Mask.unbase (r : Raw K S) (s : Raw F S) (h : Mask (r.base σ) s) :
    ∃ x : Obj K S, r.obj.Res x ∧ Obj.base σ x = s.obj := by
  let := Fintype.ofFinite r.X
  obtain ⟨k,hk,d,e⟩ := h
  let t (j : s.X) := ∑ i, r.val i * (k (i,j) : K)
  have m : Mask r (Raw.of s.lay t) :=
    ⟨k,hk,d,fun _ => by rw [finsum_eq_sum_of_fintype]⟩
  have eq : (fun j => σ (t j)) = s.val := by
    funext j
    rw [e,finsum_eq_sum_of_fintype]
    simp only [t,map_sum,map_mul,map_intCast]
  exact ⟨_,m.res,congrArg (fun v => (Raw.of s.lay v).obj) eq⟩
lemma Raw.base_power (r : Raw K S) (n : ℕ) :
    (r.power n).base σ = (r.base σ).power n :=
  congrArg (Raw.of (r.lay.pow n)) (funext (fun x => _root_.map_prod σ (fun i => r.val (x i)) Finset.univ))
variable {V : Set (Obj K S)}
public def basePkt (p : ℕ × Obj K S) : ℕ × Obj F S := (p.1,Obj.base σ p.2)
lemma receives_base :
    Receives (basePkt σ '' Packets V) (Obj.base σ '' V) := by
  intro m _ x hx
  rw [← Set.image_pow] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨r,rfl⟩ := y.exists_rep
  refine ⟨r.base σ, rfl, fun n _ s h => ?_⟩
  rw [← Raw.base_power] at h
  obtain ⟨z,hz,e⟩ := h.unbase σ _ _
  refine ⟨(m*n,z),⟨_,?_,hz⟩,Prod.ext rfl e⟩
  change _ ∈ V^(m*n)
  rw [pow_mul,Raw.power_obj]
  exact Set.pow_mem_pow hy
lemma words_base {A : Alpha K S} {B : Alpha F S} (h : B ⊆ basePkt σ '' A)
    (n : ℕ) :
    Words B n ⊆ Obj.base σ '' Words A n := by
  rintro _ ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  have e (i) : ∃ x, (l i,x) ∈ A ∧ Obj.base σ x = w i := by
    obtain ⟨⟨m,x⟩,hx,k⟩ := h (hw i)
    change (m,_) = _ at k
    obtain ⟨rfl,g⟩ := Prod.mk.inj k
    exact ⟨_,hx,g⟩
  choose x hx g using e
  exact ⟨_,⟨_,inferInstance,_,_,hl,hx,rfl,rfl⟩,by rw [map_prod]; simp [g]⟩
lemma Live.base (h : Live V) : Live (Obj.base σ '' V) :=
  let ⟨_,hx,z⟩ := h
  ⟨_,⟨_,hx,rfl⟩,by simpa using z⟩
lemma AsymptoticSpan.unbase [Finite S] {x : Obj K S}
    (buy : AsymptoticSpan (Obj.base σ x) (Obj.base σ '' V)) (hl : Live V) :
    AsymptoticSpan x V := by
  rw [buy_iff]
  intro c hc ε he
  obtain ⟨D,hD,h,t⟩ := buy.mask (hl.base σ) (receives_base σ) c hc ε he
  have := hD.fintype
  choose a ha e using fun d : D => h d.2
  refine ⟨Set.range a, Set.finite_range _,Set.range_subset_iff.mpr ha,?_⟩
  filter_upwards [t] with n tn
  rw [← map_pow] at tn
  exact tn.unbase σ (words_base σ (fun d hd => ⟨_,Set.mem_range_self ⟨d,hd⟩,e _⟩) _)
lemma AsymptoticOrder.unbase {U : Set (Obj K S)}
    (t : AsymptoticOrder (Obj.base σ '' U) (Obj.base σ '' V)) (hl : Live V) :
    AsymptoticOrder U V := by
  intro T _ _ f m x hx s z k
  by_cases z0 : z = 0
  · rw [z0]; exact AsymptoticSpan.zero _
  have sl := Live.singleton ((mul_ne_zero_iff.mp (k.ne z0)).1)
  refine AsymptoticSpan.unbase σ ?_ (sl.mul ((hl.map f).pow _))
  have eq (W : Set (Obj K S)) :
      (Obj.map f '' (Obj.base σ '' W))^m =
      Obj.base σ '' (Obj.map f '' W)^m := by
    rw [Set.image_pow,Set.image_image,Set.image_image]
    simp_rw [Obj.map_base]
  rw [Set.image_mul,Set.image_singleton,← eq]
  refine t _ f m (Obj.base σ x) (by rw [eq]; exact ⟨_,hx,rfl⟩) _ _ ?_
  rw [← map_mul]
  exact k.base σ
public def Menu.base : Menu K S →* Menu F S where
  toFun m := ⟨_,m.finite.image _,m.live.base σ⟩
  map_one' := SetLike.coe_injective (by
    change _ '' (1 : Set (Obj K S)) = 1
    rw [Set.image_one,map_one]
    rfl)
  map_mul' _ _ := SetLike.coe_injective (Set.image_mul _)
lemma Menu.base_single {x : Obj K S} (hx : x ≠ 0) :
    base σ (single x hx) = single (Obj.base σ x) (by simpa using hx) :=
  SetLike.coe_injective Set.image_singleton
lemma Raw.base_label [Finite I] (g : I → S) [Finite X] :
    (label K g X).base σ = label F g X := by
  refine congrArg (of (Layout.shared g X)) (funext (fun x => ?_))
  change σ (shared _ _ _ x) = shared _ _ _ x
  unfold shared
  split <;> simp
lemma Raw.base_edge (a b : S) [Finite X] :
    (edge K a b X).base σ = edge F a b X := by
  refine congrArg (of (Layout.wire a b X)) (funext (fun x => ?_))
  change σ (wire _ _ x) = wire _ _ x
  unfold wire
  split <;> simp
lemma Menu.base_coin [Finite S] :
    base σ (single (coin K S) coin_ne) = single (coin F S) coin_ne := by
  apply SetLike.coe_injective
  rw [base_single]
  simp only [coe_single,coin,← Raw.base_obj,Raw.base_label]
lemma extend_finite [Finite S] (p : Price K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x := by
  obtain ⟨v,hv,h⟩ := Menu.compatible.extend_image p.tropical (Menu.base σ)
    (fun _ _ => SetLike.coe_injective (Set.image_union ..))
    (fun _ m t => AsymptoticOrder.unbase σ t m.live) (by rw [Menu.base_coin]; exact coin_unit)
  obtain ⟨q,rfl⟩ := Price.of_tropical hv
  refine ⟨q,fun x => ?_⟩
  by_cases z : x = 0
  · simp [z]
  simpa [Menu.base_single] using h (Menu.single x z)
lemma glue [Nonempty S] (D : S → S → ℝ)
    (C : Finset S → Set (Price K S)) (hc : ∀ s, IsClosed (C s))
    (hm : Antitone C)
    (he : ∀ s : Finset S, [Nonempty s] → ∃ p ∈ C s, ∀ a ∈ s, ∀ b ∈ s, p.d a b = D a b) :
    ∃ p : Price K S, p.d = D ∧ ∀ s, p ∈ C s := by
  have h (s) : ∃ p ∈ C s, ∀ a ∈ s, ∀ b ∈ s, p.d a b = D a b := by
    let s' := insert (Classical.arbitrary S) s
    have : Nonempty s' := ⟨_,Finset.mem_insert_self _ _⟩
    have le : s ≤ s' := Finset.subset_insert _ _
    obtain ⟨p,hp,g⟩ := he s'
    exact ⟨_,hm le hp,fun _ ha _ hb => g _ (le ha) _ (le hb)⟩
  choose f hf hd using h
  obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter (Finset S))
  have ev (a b) : ∀ᶠ s in (l : Filter (Finset S)), (f s).d a b = D a b :=
    ((eventually_ge_atTop ({a,b} : Finset S)).filter_mono hl).mono (fun s hs =>
      hd s a (hs (by simp)) b (hs (by simp)))
  obtain ⟨p,hp⟩ := Price.ultralimit D f l (fun a b => (ev a b).mono (fun _ e => e.le))
  exact ⟨p, funext (fun a => funext (fun b =>
    (isClosed_eq (Price.continuous_d a b) continuous_const).mem_of_tendsto hp (ev a b))),
    fun s => (hc s).mem_of_tendsto hp
      (((eventually_ge_atTop s).filter_mono hl).mono (fun t h => hm h (hf t)))⟩
lemma extended_d (p : Price K S) (q : Price F S)
    (h : ∀ x, q (Obj.base σ x) = p x) :
    q.d = p.d := by
  funext a b
  rw [Price.d,Price.d,← h,← Raw.base_obj,Raw.base_edge]
lemma extend_field (p : Price K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x := by
  rcases isEmpty_or_nonempty S with _|_
  · exact extend_finite σ p
  let C (s : Finset S) : Set (Price F S) :=
    {q | ∀ x : Obj K S, x.supp ⊆ s → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (Price.continuous_eval _) continuous_const))
  have mono : Antitone C := fun _ _ h _ hq x hx => hq x (hx.trans h)
  obtain ⟨q,_,hq⟩ := glue p.d C closed mono (by
    intro s _
    let i : s → S := Subtype.val
    obtain ⟨v,hv⟩ := extend_finite σ (p.pull i)
    let f (a : S) : s := if h : a ∈ s then ⟨a,h⟩ else Classical.ofNonempty
    have eq : Set.EqOn (i ∘ f) id s := fun _ ha => by simp [i,f,Finset.mem_coe.mp ha]
    refine ⟨v.pull f, ?_, fun a ha b hb => ?_⟩
    · intro x hx
      rw [Price.pull_apply, Obj.map_base, hv, Price.pull_apply, Obj.map_map,
        Obj.map_congr (eq.mono hx), Obj.map_id]
    · rw [Price.d_pull, extended_d σ _ _ hv, Price.d_pull]
      exact congrArg₂ p.d (eq ha) (eq hb))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩
lemma wirelaws [WireGeometry.PriceGeometry] (f : K →+* ℂ) (p : Price K S) :
    WireGeometry.WireLaws p.d := by
  obtain ⟨q,hq⟩ := extend_field f p
  rw [← extended_d f p q hq]
  exact q.complex_laws
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ZariskiCurve ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {K ι : Type*} [Field K]
public def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}
theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx
@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)
theorem mapsTo_zcl_of_mul (s : ι → K) {S : Set (ι → K)}
    (hs : Set.MapsTo (fun x i ↦ s i * x i) S S) :
    Set.MapsTo (fun x i ↦ s i * x i) (zcl S) (zcl S) := by
  let f (i : ι) : MvPolynomial ι K := MvPolynomial.C (s i) * MvPolynomial.X i
  have heval (x : ι → K) (i : ι) : MvPolynomial.eval x (f i) = s i * x i := by simp [f]
  simpa only [heval] using mapsTo_zcl_of_polynomial f (S := S) (T := S)
    (by simpa only [heval] using hs)
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]
open MvPolynomial
theorem zcl_eq_zeroLocus (S : Set (ι → K)) :
    zcl S = zeroLocus K (vanishingIdeal K S) :=
  rfl
theorem zcl_mono {S T : Set (ι → K)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  fun _ hx p hp ↦ hx p fun _ hy ↦ hp _ (h hy)
theorem mem_zcl_iff {S : Set (ι → K)} {x : ι → K} :
    x ∈ zcl S ↔ ∀ p : MvPolynomial ι K, (∀ y ∈ S, eval y p = 0) → eval x p = 0 :=
  Iff.rfl
theorem zcl_subset_zcl {S T : Set (ι → K)} (h : S ⊆ zcl T) : zcl S ⊆ zcl T := by
  simpa using zcl_mono h
@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)
@[simp] theorem zcl_empty : zcl (∅ : Set (ι → K)) = ∅ := by
  simp [zcl_eq_zeroLocus, vanishingIdeal_empty]
theorem isClosed_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (S : Set (ι → K)) :
    IsClosed (zcl S) := by
  simp only [zcl, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval p)
theorem closure_subset_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (S : Set (ι → K)) : closure S ⊆ zcl S :=
  closure_minimal (subset_zcl _) (isClosed_zcl _)
theorem zcl_pi (s : ι → Set K) (hs : ∀ i, (s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ := by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp), map_zero]
theorem mem_zcl_of_grid {σ : Type*} {S : Set (ι → K)} (P : ι → MvPolynomial σ K)
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → (eval x ∘ P) ∈ S) (y : σ → K) :
    (eval y ∘ P) ∈ zcl S := by
  apply mapsTo_zcl_of_polynomial P (S := Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]
theorem mem_zcl_of_map_grid {k σ : Type*} [Field k] {S : Set (ι → K)} (φ : k →+* K)
    (P : ι → MvPolynomial σ k) (s : σ → Set k) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → k, (∀ i, x i ∈ s i) → (φ ∘ eval x ∘ P) ∈ S) (y : σ → K) :
    (eval₂Hom φ y ∘ P) ∈ zcl S := by
  have he : eval₂Hom φ y ∘ P = eval y ∘ (map φ ∘ P) :=
    funext fun i ↦ (eval_map φ y (P i)).symm
  rw [he]
  refine mem_zcl_of_grid _ (fun i ↦ φ '' s i)
    (fun i ↦ (hs i).image φ.injective.injOn) ?_ _
  rintro z hz
  choose x hx hxz using hz
  rw [← show φ ∘ x = z from funext hxz,
    ← show φ ∘ eval x ∘ P = eval (φ ∘ x) ∘ (map φ ∘ P) from
      funext fun i ↦ map_eval φ x (P i)]
  exact h x hx
variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x : K | IsOfFinOrder x} := by
  intro hc
  let := hc.fintype
  let S := {x : K | IsOfFinOrder x}
  let f (x : S) : S := ⟨x.val ^ 2, IsOfFinOrder.pow x.property⟩
  have hf : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x, IsOfFinOrder.of_pow hy (by decide)⟩, rfl⟩
  have hneg : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h : f ⟨-1, hneg⟩ = f ⟨1, IsOfFinOrder.one⟩ := by simp [f]
  have hn : (-1 : K) = 1 := congrArg Subtype.val (hf h)
  exact (by norm_num : (-1 : K) ≠ 1) hn
lemma isIntegral_root {x : K} (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  obtain ⟨n, hn, h⟩ := hx.exists_pow_eq_one
  exact IsIntegral.of_pow hn (h.symm ▸ isIntegral_one)
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PowerSpan ===
section
section
namespace OAI.NumberTheory.Transcendence
section
variable {K : Type*} [Field K]
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy
end
namespace Tensor
variable {ι K : Type} [Field K]
theorem tpow_mem_span_of_zcl [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ zcl S) (n : ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w := by
    simp [f, tpow]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule, heval] at hh
  exact hh
end Tensor
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchCrossing ===
section
section
noncomputable section
open Filter
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Crossing
public abbrev Label (w : ℕ) := Fin (2 ^ w)
public abbrev Table (w u v : ℕ) := Label w → Label u → Label v → ℤ
public structure Term (w : ℕ) where
  u : ℕ
  v : ℕ
  width : u + v ≤ w
  t₁ : Table w u v
  t₂ : Table w u v
  t₃ : Table w u v
  t₄ : Table w u v
  e : ℤ
public def Term.contract {w} (t : Term w) (x₁ x₂ x₃ x₄ : Label w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b
public def Term.Small {w} (t : Term w) (C : ℕ) : Prop :=
  |t.e| ≤ (C * w : ℕ) ∧
  (∀ x i a, |t.t₁ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₂ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₄ x i a| ≤ 2 ^ (C * w))
end Crossing
open Crossing
public def CrossingRule : Prop :=
  ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, (t i).Small C) ∧
      ∀ x₁ x₂ x₃ x₄ : Label w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (t i).e * ↑((t i).contract x₁ x₂ x₃ x₄))
         - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹
public class NoCrossing : Prop where
  impossible : ¬ CrossingRule
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Separation ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I : Type} [Fintype I]
section Arithmetic
open NumberField
variable {K : Type} [Field K] [NumberField K]
omit [Fintype I] in
lemma coeff_mem (S : Submodule ℂ (I → ℂ)) (x : I → 𝓞 K)
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (j : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) ∈ S := by
  classical
  let a := (integralBasis K).traceDual j
  have eq : (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) =
      ∑ σ : K →ₐ[ℚ] ℂ, σ a • (fun i => σ (x i)) := by
    funext i
    have h := (integralBasis K).traceDual.traceDual_repr_apply (algebraMap _ _ (x i)) j
    rw [Module.Basis.traceDual_traceDual, integralBasis_repr_apply,
      Algebra.traceForm_apply, mul_comm] at h
    have h' := congrArg (algebraMap ℚ ℂ) h
    rw [trace_eq_sum_embeddings] at h'
    simpa [a] using h'
  rw [eq]
  exact S.sum_mem fun σ _ => S.smul_mem _ (hx σ.toRingHom)
lemma annihilate_integral (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → K) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (small : ∀ σ : K →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    ∑ i, (f i : K) * x i = 0 := by
  let y (i) : 𝓞 K := ⟨x i, int i⟩
  have : ∃ b : 𝓞 K, ∑ i, f i • y i = m • b := by
    let e := (RingOfIntegers.basis K).equivFun
    have hd (j) : m ∣ e (∑ i, f i • y i) j := by
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      exact div (fun i => e (y i) j)
        (by simpa only [e, Module.Basis.equivFun_apply] using coeff_mem S y hx j)
    choose c hc using hd
    refine ⟨e.symm c, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    exact funext hc
  obtain ⟨b, hb⟩ := this
  have eq : ∑ i, (f i : K) * x i = (m : K) * b := by
    have h := congrArg (algebraMap (𝓞 K) K) hb
    simp only [zsmul_eq_mul, map_sum, map_mul, map_intCast] at h
    exact h
  suffices b = 0 by rw [eq, this]; simp
  by_contra hn
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hn
  apply (small σ).not_ge
  have agree : (∑ i, (f i : ℂ) * σ (x i)) = ∑ i, (g i : ℂ) * σ (x i) := by
    let B := RingOfIntegers.basis K
    have expn (i) : σ (x i) = ∑ j, (B.repr (y i) j : ℂ) * σ (B j) := by
      have h := congrArg (σ.comp (algebraMap (𝓞 K) K)) (B.sum_repr (y i)).symm
      simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at h
      exact h
    simp only [expn, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    have h := congrArg Complex.ofReal (dot (fun i => B.repr (y i) j) (coeff_mem S y hx j))
    simpa [dotProduct] using h
  rw [← agree]
  have e : (∑ i, (f i : ℂ) * σ (x i)) = (m : ℂ) * σ b := by
    simpa only [map_sum, map_mul, map_intCast] using congrArg σ eq
  rw [e, norm_mul, Complex.norm_intCast, abs_of_pos (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hσ
lemma annihilate_atom (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → qbar) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : qbar →+* ℂ, (σ ∘ x) ∈ S)
    (small : ∀ σ : qbar →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have fd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : NumberField E := @NumberField.mk _ _ _ fd
  let y : I → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have ext (σ : E →+* ℂ) : ∃ τ : qbar →+* ℂ, ∀ i, σ (y i) = τ (x i) := by
    have : Algebra.IsAlgebraic E qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E
    have htf : @Module.IsTorsionFree E ℂ _ _ σ.toAlgebra.toModule :=
      @Module.IsTorsionFree.mk E ℂ _ _ σ.toAlgebra.toModule fun _ ha _ _ h =>
        mul_left_cancel₀ ((map_ne_zero σ).mpr ha.ne_zero) h
    let g := @IsAlgClosed.lift ℂ _ _ E _ _ qbar _ _ _ σ.toAlgebra _ htf this
    obtain ⟨f, hc⟩ := g
    exact ⟨f, fun i => (hc (y i)).symm⟩
  have h : ∑ i, (f i : E) * y i = 0 := by
    apply annihilate_integral S f m hm div g dot
    · intro i
      exact (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective).mp (int i)
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact hx τ
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact small τ
  have h' := congrArg E.val h
  simp only [map_sum, map_mul, map_intCast, map_zero] at h'
  exact h'
end Arithmetic
omit [Fintype I] in
lemma points_zero (T : Submodule ℂ (I → ℂ)) :
    (fun i => ((0 : I → ℤ) i : ℂ)) ∈ T := by
  simp only [Pi.zero_apply, Int.cast_zero]
  exact T.zero_mem
lemma points_retract (T : Submodule ℂ (I → ℂ)) :
    ∃ p : (I → ℤ) →ₗ[ℤ] (I → ℤ), (∀ z, (fun i => (p z i : ℂ)) ∈ T) ∧
      ∀ z, (fun i => (z i : ℂ)) ∈ T → p z = z := by
  let c : (I → ℤ) →ₗ[ℤ] (I → ℂ) :=
    ⟨⟨fun z i => z i, by intros; ext; simp⟩, by intros; ext; simp⟩
  let q := T.mkQ.restrictScalars ℤ ∘ₗ c
  have : Module.IsTorsionFree ℤ ((I → ℂ) ⧸ T) := Module.IsTorsionFree.trans ℂ
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  have ker (z) : q.rangeRestrict z = 0 ↔ (fun i => (z i : ℂ)) ∈ T := by
    rw [Subtype.ext_iff]; exact Submodule.Quotient.mk_eq_zero _
  refine ⟨LinearMap.id - g ∘ₗ q.rangeRestrict, fun z => (ker _).mp ?_, fun z hz => ?_⟩
  · rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hg (q.rangeRestrict z)).symm
  · simp [(ker z).mpr hz]
lemma extend_integer (T : Submodule ℂ (I → ℂ)) (g : I → ℝ)
    (int : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ∃ a : ℤ, (g ⬝ᵥ fun i => (z i : ℝ)) = a) :
    ∃ f : I → ℤ, ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ) := by
  classical
  obtain ⟨p, hp, hp'⟩ := points_retract T
  choose f hf using fun i => int _ (hp (Pi.single i 1))
  refine ⟨f, fun z hz => ?_⟩
  have e : ∑ i, z i • p (Pi.single i 1) = z := by
    simp only [← map_smul, ← map_sum]
    rw [show ∑ i, z i • Pi.single i (1:ℤ) = z from by ext; simp [Pi.single_apply]]
    exact hp' z hz
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← hf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  nth_rw 2 [← e]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
public def mesh (S T : Submodule ℂ (I → ℂ)) (D Q : ℤ) : AddSubgroup (I → ℝ) where
  carrier := {x | ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
    ∀ i, x i = (z i : ℝ) / D + Q * d i}
  zero_mem' := ⟨0, 0, points_zero _, points_zero _, by simp⟩
  add_mem' := by
    rintro x y ⟨z, d, hz, hd, hx⟩ ⟨w, c, hw, hc, hy⟩
    refine ⟨z+w, d+c, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Int.cast_add]
      exact S.add_mem hz hw
    · simp only [Pi.add_apply, Int.cast_add]
      exact T.add_mem hd hc
    · intro i
      simp only [Pi.add_apply, Int.cast_add, hx, hy, add_div]
      ring
  neg_mem' := by
    rintro x ⟨z, d, hz, hd, hx⟩
    refine ⟨-z, -d, ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact S.neg_mem hz
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact T.neg_mem hd
    · intro i
      simp only [Pi.neg_apply, Int.cast_neg, hx]
      ring
theorem mesh_separate_restricted [Arith.TransferLaws]
    (S T : Submodule ℂ (I → ℂ)) (sub : S ≤ T) (Y : I → ℝ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
      ∀ i, |Y i - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ (f : I → ℤ) (g : I → ℝ), (∀ i, |g i| ≤ Q * H) ∧ g ⬝ᵥ Y ≠ 0 ∧
      (∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
        ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ)) ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  have Dpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have Qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  obtain ⟨y, hy, hdual, hnon⟩ : ∃ y : I → ℝ, (∀ i, |y i| ≤ H) ∧
      (∀ x ∈ mesh S T D Q, ∃ a : ℤ, y ⬝ᵥ x = a) ∧
      y ⬝ᵥ Y ≠ 0 := by
    by_contra! bad
    obtain ⟨x, ⟨z, d, hz, hd, heq⟩, hx⟩ :=
      Arith.TransferLaws.real (mesh S T D Q).toIntSubmodule
        Y H hH (fun y hy hd => ⟨0, by rw [bad y hy hd]; norm_num⟩)
    refine hfar ⟨z, d, hz, hd, fun i => ?_⟩
    rw [sub_sub, ← heq, abs_sub_comm]
    exact (norm_le_pi_norm (x - Y) i).trans hx
  let g := (Q : ℝ) • y
  have hsmall (i) : |g i| ≤ Q * H := by
    simp only [g, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos Qpos]
    exact mul_le_mul_of_nonneg_left (hy i) Qpos.le
  obtain ⟨f, dot⟩ := extend_integer T g fun z hz => by
    simp only [g, smul_dotProduct, ← dotProduct_smul]
    exact hdual _ ⟨0, z, points_zero _, hz, by simp⟩
  refine ⟨f, g, hsmall, ?_, dot, ?_⟩
  · unfold g
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero Qpos.ne' hnon
  intro x xint xhouse hx
  refine annihilate_atom S f (Q * D) (mul_pos hQ hD) ?_ g (fun z hz => dot z (sub hz)) x xint hx ?_
  · intro z hz
    have hm : (D : ℝ)⁻¹ • (fun i => (z i : ℝ)) ∈ mesh S T D Q :=
      ⟨z, 0, hz, points_zero _, by simp [div_eq_inv_mul]⟩
    obtain ⟨a, ha⟩ := hdual _ hm
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Dpos.ne'] at ha
    refine ⟨a, ?_⟩
    apply_fun (fun z : ℤ => (z : ℝ))
    · simp only [dot z (sub hz), g, smul_dotProduct, ha, smul_eq_mul, Int.cast_mul, mul_assoc]
    · exact Int.cast_injective
  · intro σ
    rw [Int.cast_mul]
    calc
      _ ≤ ∑ _i : I, Q * H * B := by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hsmall i) (xhouse σ i) (norm_nonneg _) (by positivity)
      _ = Q * ((Fintype.card I : ℝ) * H * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ < _ := mul_lt_mul_of_pos_left hgap Qpos
theorem mesh_separate [Arith.TransferLaws]
    (S : Submodule ℂ (I → ℂ)) (Y : I → ℤ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧
      ∀ i, |(Y i : ℝ) - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ Q * H) ∧ f ⬝ᵥ Y ≠ 0 ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  obtain ⟨f, g, hsmall, hnon, dot, ann⟩ := mesh_separate_restricted S ⊤ le_top
    (fun i => (Y i : ℝ)) D Q hD hQ H B hH hgap (by
      rintro ⟨z, d, hz, -, he⟩; exact hfar ⟨z, d, hz, he⟩)
  refine ⟨f, ?_, ?_, ann⟩
  · intro i
    have : (f i : ℝ) = g i := by
      simpa [dotProduct, Pi.single_apply] using dot (Pi.single i 1) trivial
    rw [this]; exact hsmall i
  · rw [← dot Y trivial] at hnon
    exact_mod_cast hnon
end OAI.NumberTheory.Transcendence.Tensor.Dual
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I K : Type} {n : ℕ}
public def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w
theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)
theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'
section Linear
variable [Field K]
public def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)
theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T
theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]
theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le
open MvPolynomial
theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨f, rfl⟩ := hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H := I → Fin (n+1)
  let e (h : H) (w) : K := if h = wordType w then 1 else 0
  have formula (g : H → K) :
      φ (g ∘ wordType) = ∑ h, φ (e h) * g h := by
    rw [show g ∘ wordType = ∑ h, g h • e h by ext; simp [e, H], map_sum]
    simp [mul_comm]
  let d (h : H) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => h i
  have inj : Function.Injective d := by
    intro h h' he
    exact _root_.funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq : ∑ h, monomial (d h) (φ (e h)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x, ?_⟩
    funext w
    simp only [tpow_apply, Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d, wordType, Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz : φ (e h) = 0 := by
    simpa [MvPolynomial.coeff_sum, coeff_monomial, inj.eq_iff, H] using congrArg (fun p : MvPolynomial I K => p.coeff (d h)) eq
  rw [hz, zero_mul]
end Linear
open Filter
variable [Finite I]
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk
variable {S : Type} [Dist S]
theorem eventually_tp_span {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (L : Layout S X), Width L.supp w →
      ∀ (f : ((Fin n → I) → ℂ) →ₗ[ℂ] (X → ℂ)) (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) → (∀ T ∈ A, TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP L (f U) (p + ε*n) := by
  filter_upwards [eventually_compress (I := I) (K := ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k, T, c, hk, hT, rfl⟩ := hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n := by field_simp
  · simp
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Width ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])
theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind
theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)
theorem width_empty : Width (∅ : Set S) 0 := by
  exact (width_range (f := Empty.elim (C := S)) le_rfl
    (by intro X _; rw [zero_mul]; exact (TP.const _ 1).congr (by simp [shared]))).subset (Set.empty_subset _)
theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]
namespace SharingCycle
variable {n q : ℕ}
public abbrev Label (q : ℕ) := Fin q × Fin q
public def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val
public abbrev Track (n q : ℕ) := Fin ((n+2)*q)
public def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩
public abbrev Scene (n q : ℕ) := Fin (n+1) → Label q
public def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring
public def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))
theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring
theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp
variable (f : Fin (n+1) → S)
theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)
theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]
public def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)
theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]
theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last
theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]
end SharingCycle
variable {n : ℕ}
public def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2
theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)
open SharingCycle in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)
  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))
  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]
theorem exists_width {A : Set S} (h : A.Finite) : ∃ w, Width A w := by
  rcases A.eq_empty_or_nonempty with e | hne
  · exact e.symm ▸ ⟨_, width_empty⟩
  let := h.fintype
  have : Nonempty A := hne.to_subtype
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.card A ≠ 0 from Nat.card_pos.ne')
  let e := (Finite.equivFinOfCardEq hn).symm
  let f (i : Fin (n+1)) := (e i).val
  refine ⟨_, (width_polygon f).subset (fun a ha => ?_)⟩
  exact ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem Layout.exists_width [Finite X] (L : Layout S X) : ∃ w, Width L.supp w :=
  Tensor.exists_width L.finite_supp
theorem width_singleton (a : S) : Width ({a} : Set S) 0 := by
  simpa [semiPerim] using width_polygon (n:=0) (fun _ => a)
theorem width_pair (a b : S) : Width ({a,b} : Set S) (dist a b) := by
  refine ((width_polygon (n:=1) ![a,b]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,dist_comm b]
theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]
theorem width_quad (a b c d : S) :
    Width ({a,b,c,d} : Set S) ((dist a b + dist b c + dist c d + dist d a)/2) := by
  refine ((width_polygon (n:=3) ![a,b,c,d]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,Fin.sum_univ_succ,add_assoc]
theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind
variable {A B : Type}
public def Band (L : Layout S X) (s : S) (a : X → A) (p : ℝ) : Prop :=
  TP (L.prod (Layout.atom s A)) (fun u => if a u.1 = u.2 then 1 else 0) p
variable {L : Layout S X} {s : S} {a : X → A} {p q : ℝ}
theorem Layout.At.band [Finite X] [Finite A] (h : L.At s a) :
    Band L s a 0 :=
  (Layout.pure_eq (h.local_atom.comp (L.local_fst _)) (L.local_snd _)).tp
theorem Layout.At.band_send [Finite A] (h : L.At s a) (t : S) :
    Band L t a (dist s t * bits A) :=
  (tp_wire s t A).pull ((h.local_atom.comp (L.local_fst _)).prod (L.local_snd _))
namespace Band
theorem mono (h : Band L s a p) (hp : p ≤ q) : Band L s a q := TP.mono h hp
theorem congr (h : Band L s a p) {a' : X → A} (he : ∀ x, a x = a' x) :
    Band L s a' p := (funext he : a = a') ▸ h
theorem const [Finite X] [Finite A] (v : A) :
    Band L s (fun _ => v) 0 :=
  Layout.At.band (fun _ _ _ => rfl)
theorem pull [Finite X] [Finite A] (h : Band L s a p)
    {M : Layout S Y} {f : Y → X} (hf : M.Local L f) :
    Band M s (fun y => a (f y)) p :=
  TP.pull h ((hf.comp (M.local_fst _)).prod (M.local_snd _))
theorem send [Finite X] [Finite A] (h : Band L s a p) (t : S) :
    Band L t a (p + dist s t * bits A) := by
  rw [dist_comm]
  exact TP.move h t
theorem sub [Finite X] [Finite A] (h : Band L s a p)
    {U : X × A → ℂ} (g : TP (L.prod (Layout.atom s A)) U q) :
    TP L (fun x => U (x, a x)) (p+q) := by
  let := Fintype.ofFinite A
  exact (TP.mul h g).contract.congr (by simp)
theorem tp [Finite X] [Finite A] (h : Band L s a p) (f : A → ℂ) :
    TP L (fun x => f (a x)) p := by
  have hat : (L.prod (Layout.atom s A)).At s (fun u => f u.2) :=
    fun _ _ e => congrArg f (e.2 rfl)
  exact (h.sub hat.tp).mono (add_zero p).le
theorem tp_of_factors [Finite X] [Finite A] (h : Band L s a p)
    {T : X → ℂ} (hf : Function.FactorsThrough T a) :
    TP L T p := by
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff T).mp hf
  exact h.tp f
theorem tp_any [Finite X] [Finite A] (h : Band L s a p)
    (ha : Function.Injective a) (T : X → ℂ) :
    TP L T p := h.tp_of_factors (fun _ _ e => congrArg T (ha e))
theorem map [Finite X] [Finite A] [Finite B] (h : Band L s a p) (f : A → B) :
    Band L s (fun x => f (a x)) p := by
  have hat : ((L.prod (Layout.atom s B)).prod (Layout.atom s A)).At s
      (fun u => if f u.2 = u.1.2 then (1:ℂ) else 0) := by
    intro u v e
    simp only [e.2 rfl, e.1.2 rfl]
  exact ((h.pull (L.local_fst _)).sub hat.tp).mono (add_zero p).le
theorem prod [Finite X] [Finite A] [Finite B] (h : Band L s a p)
    {b : X → B} (g : Band L s b q) :
    Band L s (fun x => (a x, b x)) (p+q) := by
  have hf : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s A)) (fun u => (u.1, u.2.1)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg Prod.fst (e.2 t)⟩
  have hg : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s B)) (fun u => (u.1, u.2.2)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg (@Prod.snd A B) (e.2 t)⟩
  refine ((TP.pull h hf).mul (TP.pull g hg)).congr ?_
  rintro ⟨x,u,v⟩
  by_cases ha : a x = u <;> simp [ha]
theorem pi [Finite X] [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    {a : ∀ i, X → A i} {p : I → ℝ} (h : ∀ i, Band L s (a i) (p i)) :
    Band L s (fun x i => a i x) (∑ i, p i) := by
  have hf (i) : (L.prod (Layout.atom s (∀ i, A i))).Local
      (L.prod (Layout.atom s (A i))) (fun u => (u.1, u.2 i)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrFun (e.2 t) i⟩
  exact (TP.prod (fun i _ => TP.pull (h i) (hf i))).congr (by
    intro
    rw [Finset.prod_boole]
    simp [funext_iff])
end Band
theorem tp_star [Fintype I] (f : I → S) (A : I → Type) [∀ i, Finite (A i)]
    (T : (∀ i, A i) → ℂ) (s : S) :
    TP (Layout.pi (fun i => Layout.atom (f i) (A i))) T
      (∑ i, dist (f i) s * bits (A i)) := by
  have h (i) : (Layout.pi (fun i => Layout.atom (f i) (A i))).At (f i)
      (fun x => x i) :=
    fun _ _ e => e i rfl
  exact (Band.pi (fun i => (h i).band_send s)).tp T
theorem ShortSupply.tp [Finite X] {T : X → ℂ}
    (h : ShortSupply L T p q) {w : ℝ} (hw : Width L.supp w) :
    TP L T (p + w*q) := by
  obtain ⟨I,inst,U,hc,hu,he⟩ := h
  rcases isEmpty_or_nonempty I with e | e
  · rw [he, Fintype.sum_empty]
    exact TP.zero _ _
  have hi := (bits_le_iff I q).mpr hc
  refine ((TP.sum hw (fun i => (hu i).tp)).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hw.nonneg))).congr ?_
  intro x; rw [he, Finset.sum_apply]
theorem tp_format [Finite X] {w : ℝ} (hw : Width L.supp w) (T : X → ℂ) :
    TP L T (w * bits X) := by
  simpa using (ShortSupply.format L T).tp hw
theorem exists_tp_format [Finite X] (L : Layout S X) :
    ∃ p, ∀ T, TP L T p := by
  obtain ⟨_,h⟩ := L.exists_width
  exact ⟨_, tp_format h⟩
theorem isClosed_tp [Finite X] (L : Layout S X) (p : ℝ) :
    IsClosed {T | TP L T p} :=
  closure_subset_iff_isClosed.mp fun _ hx =>
    TP.of_mem_zcl (fun _ ht => ht) (closure_subset_zcl _ hx)
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Spec ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
public inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w
public class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹
namespace IsTarget
variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
theorem pow (h : IsTarget L Y w) (n : ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n) := by
  simpa [mul_comm] using IsTarget.pi fun _ : Fin n => h
theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm
theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)
theorem exists_one (h : IsTarget L Y w) : ∃ x, Y x = 1 := by
  induction h with
  | wire _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a), by simp [Tensor.wire]⟩
  | triple _ _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a, a), by simp [Tensor.triple]⟩
  | prod _ _ iT iU =>
    obtain ⟨x, hx⟩ := iT
    obtain ⟨y, hy⟩ := iU
    exact ⟨(x, y), by simp [hx, hy]⟩
  | pi _ ih =>
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice ih
    exact ⟨x, by simp [hx]⟩
  | reindex _ e _ hU ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨e.symm x, by rw [hU, e.apply_symm_apply, hx]⟩
theorem nonempty (h : IsTarget L Y w) : Nonempty X := by
  obtain ⟨x, _⟩ := h.exists_one
  exact ⟨x⟩
theorem ne_zero (h : IsTarget L Y w) : Y ≠ 0 := by
  rintro rfl
  obtain ⟨_, h⟩ := h.exists_one
  exact zero_ne_one h
end IsTarget
theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifierSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
open Classical
variable {X Z : Type}
public def ind (P : Prop) : ℂ := if P then 1 else 0
@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]
theorem ind_of_true {P : Prop} (h : P) : ind P = 1 := by simp [h]
theorem ind_of_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [h]
theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h]
theorem ind_forall {I : Type} [Fintype I] (P : I → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_of_true h]
    exact (Finset.prod_eq_one fun i _ => ind_of_true (h i)).symm
  · rw [ind_of_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_false hi)).symm
theorem ind_exists [Fintype X] {P : X → Prop}
    (hu : ∀ x y, P x → P y → x = y) :
    ind (∃ x, P x) = ∑ x, ind (P x) := by
  by_cases h : ∃ x, P x
  · rw [ind_of_true h]
    obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact (ind_of_true hx).symm
    · exact fun y _ hne => ind_of_false fun hy => hne (hu _ _ hy hx)
  · rw [ind_of_false h]
    exact (Finset.sum_eq_zero fun x _ => ind_of_false (not_exists.mp h x)).symm
public def Confusable (P : X → Prop) (x x' : X) : Prop :=
  x = x' ∨ (P x ∧ P x')
public structure IsRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ)
    (ok : X × Z → Prop) : Prop where
  tp : TP (L.prod M) (fun p => ind (ok p)) c
  support (z) : Q z ↔ ∃ x, P x ∧ ok (x, z)
  sep (z) {x x'} : ok (x, z) → ok (x', z) → r x x' → x = x'
public def CanRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ) : Prop :=
  ∃ ok, IsRoute L P r M Q c ok
public structure Amplifier (L : Layout Plane X) (Y : X → ℂ)
    (r : X → X → Prop) (w : ℝ) (W : Wires Plane) (ε : ℝ) (R : ℕ) where
  U : Type
  H : Type
  [finU : Fintype U]
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  card : Fintype.card U = R * Fintype.card H
  place : U → Plane → Plane
  scale : ∀ u x y, dist (place u x) (place u y) = (R : ℝ)⁻¹ * dist x y
  route : CanRoute
    (Layout.pi fun u => L.map (place u))
    (fun x => ∀ u, Y (x u) ≠ 0)
    (fun x y => ∀ u, r (x u) (y u))
    (Layout.pi fun _ : H => W.layout)
    (fun x => ∀ h, W.tensor ℂ (x h) ≠ 0)
    ((W.cost - w + ε) * Fintype.card H)
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Robust_Amplifier_finU_0 : {X : Type} → {L : OAI.NumberTheory.Transcendence.Tensor.Layout OAI.NumberTheory.Transcendence.Tensor.Plane X} → {Y : X → ℂ} → {r : X → X → Prop} → {w : ℝ} → {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {ε : ℝ} → {R : ℕ} → (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier L Y r w W ε R) → Fintype self.U := @OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.finU
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Robust_Amplifier_finH_1 : {X : Type} → {L : OAI.NumberTheory.Transcendence.Tensor.Layout OAI.NumberTheory.Transcendence.Tensor.Plane X} → {Y : X → ℂ} → {r : X → X → Prop} → {w : ℝ} → {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {ε : ℝ} → {R : ℕ} → (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier L Y r w W ε R) → Fintype self.H := @OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.finH
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Robust_Amplifier_nonemptyH_2 : ∀ {X : Type} {L : OAI.NumberTheory.Transcendence.Tensor.Layout OAI.NumberTheory.Transcendence.Tensor.Plane X} {Y : X → ℂ} {r : X → X → Prop} {w : ℝ} {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} {ε : ℝ} {R : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier L Y r w W ε R), Nonempty self.H := @OAI.NumberTheory.Transcendence.Tensor.Robust.Amplifier.nonemptyH
public def Amplifies (L : Layout Plane X) (Y : X → ℂ) (r : X → X → Prop) (w : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ W, ∀ᶠ R in Filter.atTop, Nonempty (Amplifier L Y r w W ε R)
public def HasAmplifiers : Prop :=
  ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}, IsTarget L Y w →
    Amplifies L Y (Confusable fun x => Y x ≠ 0) w
end OAI.NumberTheory.Transcendence.Tensor.Robust
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.BlockSpec ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
public structure BlockDiscount (W : Wires Plane) (δ : ℝ) (p : ℕ) (η : ℝ) where
  H : Type
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  I : Type
  [finI : Fintype I]
  [nonemptyI : Nonempty I]
  card_le : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H)
  z : I → (H → W.Index) → ℂ
  price : I → ℝ
  tp : ∀ i, TP (Layout.pi fun _ : H => W.layout) (z i) (price i)
  expansion : ∀ k : ℕ, ∃ J : Finset (Fin k → I),
    (∀ f ∈ J, ∑ i, price (f i) ≤ (W.cost - δ) * k * Fintype.card H) ∧
    ∀ x : Fin k → H → W.Index, ∃ d : ℤ,
      ‖(∏ i, ∏ h, W.tensor ℂ (x i h)) -
        (∑ f ∈ J, ∏ i, z (f i) (x i)) -
        (2 : ℂ) ^ (p * k * Fintype.card H) * d‖ ≤
      ((2 : ℝ) ^ (p * k * Fintype.card H))⁻¹
public instance inst_OAI_NumberTheory_Transcendence_Tensor_BlockDiscount_finH_0 : {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {δ : ℝ} → {p : ℕ} → {η : ℝ} → (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η) → Fintype self.H := @OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.finH
public instance inst_OAI_NumberTheory_Transcendence_Tensor_BlockDiscount_nonemptyH_1 : ∀ {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η), Nonempty self.H := @OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.nonemptyH
public instance inst_BD_finI : {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} → {δ : ℝ} → {p : ℕ} → {η : ℝ} → (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η) → Fintype self.I := @OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.finI
public instance inst_BD_nonemptyI : ∀ {W : OAI.NumberTheory.Transcendence.Tensor.Wires OAI.NumberTheory.Transcendence.Tensor.Plane} {δ : ℝ} {p : ℕ} {η : ℝ} (self : OAI.NumberTheory.Transcendence.Tensor.BlockDiscount W δ p η), Nonempty self.I := @OAI.NumberTheory.Transcendence.Tensor.BlockDiscount.nonemptyI
public class BlockObstruction : Prop where
  forbid (W : Wires Plane) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ p η, 0 < η → Nonempty (BlockDiscount W δ p η)
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Table ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {ι : Type}
public def DivBy (z : ℂ) (d : ℤ) : Prop :=
  ∃ c : ℤ, z = (2 : ℂ) ^ d * c
namespace DivBy
variable {z w : ℂ} {d e : ℤ}
theorem zero (d : ℤ) : DivBy 0 d :=
  ⟨0, by simp⟩
theorem one : DivBy 1 0 :=
  ⟨1, by simp⟩
theorem neg (hz : DivBy z d) : DivBy (-z) d := by
  obtain ⟨c, rfl⟩ := hz
  exact ⟨-c, by rw [Int.cast_neg, mul_neg]⟩
theorem add (hz : DivBy z d) (hw : DivBy w d) : DivBy (z + w) d := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b + c, by rw [Int.cast_add, mul_add]⟩
theorem mul (hz : DivBy z d) (hw : DivBy w e) : DivBy (z * w) (d + e) := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b * c, by rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), Int.cast_mul]; ring⟩
theorem mono (hz : DivBy z d) (he : e ≤ d) : DivBy z e := by
  let n := (d - e).toNat
  have ed : d = e + n := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr he), add_sub_cancel]
  obtain ⟨c, rfl⟩ := hz
  refine ⟨2 ^ n * c, ?_⟩
  rw [ed, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast, mul_assoc]
  simp
theorem sum {s : Finset ι} {f : ι → ℂ} (hf : ∀ i ∈ s, DivBy (f i) d) :
    DivBy (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))
theorem prod {s : Finset ι} {f : ι → ℂ} {g : ι → ℤ}
    (hf : ∀ i ∈ s, DivBy (f i) (g i)) :
    DivBy (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))
end DivBy
public structure Table (I J X : Type) where
  z : I → J → X → ℂ
  a : I → ℝ
  d : J → ℤ
namespace Table
variable {I J X K : Type}
public def row (T : Table I J X) [Fintype J] (i : I) (x : X) : ℂ :=
  ∑ j, T.z i j x
public def total (T : Table I J X) [Fintype I] [Fintype J] (x : X) : ℂ :=
  ∑ i, T.row i x
public def Arch (T : Table I J X) [Fintype J] : Prop :=
  ∀ i x, ‖T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i)
public def Divisible (T : Table I J X) : Prop :=
  ∀ i j x, DivBy (T.z i j x) (T.d j)
public def power (T : Table I J X) (K : Type) [Fintype K] :
    Table (K → I) (K → J) (K → X) where
  z i j x := ∏ k, T.z (i k) (j k) (x k)
  a i := ∑ k, T.a (i k)
  d j := ∑ k, T.d (j k)
theorem Divisible.power {T : Table I J X} (h : T.Divisible)
    (K : Type) [Fintype K] : (T.power K).Divisible :=
  fun _ _ _ => DivBy.prod fun _ _ => h _ _ _
section
variable [Fintype K] [DecidableEq K] [Fintype J]
theorem power_row (T : Table I J X) (i : K → I) (x : K → X) :
    (T.power K).row i x = ∏ k, T.row (i k) (x k) :=
  (Fintype.prod_sum fun k j => T.z (i k) j (x k)).symm
theorem power_total [Fintype I] (T : Table I J X) (x : K → X) :
    (T.power K).total x = ∏ k, T.total (x k) := by
  simp_rw [total, power_row]
  exact (Fintype.prod_sum fun k i => T.row i (x k)).symm
theorem Arch.power {T : Table I J X} (h : T.Arch) :
    (T.power K).Arch := by
  intro i x
  rw [power_row, norm_prod]
  simp only [Table.power, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => h _ _
end
variable [Fintype I] [Fintype J]
theorem trim (T : Table I J X) (hA : T.Arch) (hD : T.Divisible)
    (p : ℕ) (b : ℝ) (hb : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b) :
    ∃ s : Finset (I × J), (∀ t ∈ s, T.a t.1 ≤ (p : ℝ) + b ∧ T.d t.2 ≤ p) ∧
      ∀ x, ∃ c : ℤ,
        ‖T.total x - (∑ t ∈ s, T.z t.1 t.2 x) - (2 : ℂ) ^ p * c‖ ≤
          ((2 : ℝ) ^ p)⁻¹ := by
  classical
  let R := Finset.univ.filter fun i => T.a i ≤ (p : ℝ) + b
  let C := Finset.univ.filter fun j => T.d j ≤ p
  refine ⟨R ×ˢ C, ?_, ?_⟩
  · simp [R, C]
  intro x
  have hdiv : DivBy (∑ i ∈ R, ∑ j ∈ Cᶜ, T.z i j x) p := by
    apply DivBy.sum
    intro i _
    apply DivBy.sum
    intro j hj
    exact (hD i j x).mono (le_of_lt (by simpa [C] using hj))
  obtain ⟨c, hc⟩ := hdiv
  rw [zpow_natCast] at hc
  refine ⟨c, ?_⟩
  rw [← hc, Finset.sum_product, sub_sub, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_add_sum_compl]
  change ‖(∑ i, T.row i x) - ∑ i ∈ R, T.row i x‖ ≤ _
  rw [← Finset.sum_compl_add_sum R, add_sub_cancel_right]
  let r := (2 : ℝ) ^ (-((p : ℝ) + b))
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  calc
    _ ≤ ∑ i ∈ Rᶜ, ‖T.row i x‖ := norm_sum_le _ _
    _ ≤ Rᶜ.card • r := by
      apply Finset.sum_le_card_nsmul
      intro i hi
      apply (hA i x).trans
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact neg_le_neg (le_of_lt (by simpa [R] using hi))
    _ ≤ (2 : ℝ) ^ b * r := by
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) hr
      exact_mod_cast Finset.card_le_univ _
    _ = _ := by
      dsimp [r]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show b + (-((p : ℝ) + b)) = -(p : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
end Table
namespace Table
variable {I J X : Type}
public def price (T : Table I J X) (c α β : ℝ) (i : I) (j : J) : ℝ :=
  c + α * T.a i + β * T.d j
theorem price_sum {K : Type} [Fintype K] (T : Table I J X)
    (c α β : ℝ) (i : K → I) (j : K → J) :
    ∑ k, T.price c α β (i k) (j k) =
      (T.power K).price (Fintype.card K * c) α β i j := by
  simp [price, Finset.sum_add_distrib, ← Finset.mul_sum, power]
public def Priced (T : Table I J X) (L : Layout Plane X) (c α β : ℝ) : Prop :=
  ∀ i j, TP L (T.z i j) (T.price c α β i j)
variable [Fintype I] [Fintype J]
private theorem card_rows_power [Nonempty J] (r : ℝ)
    (hc : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ r) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ (2 : ℝ) ^ (r * n) := by
  have hI : Fintype.card I ≤ Fintype.card (I × J) := by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    exact Fintype.card_le_of_injective (fun i => (i, j)) (fun _ _ => congrArg Prod.fst)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.rpow_mul_natCast (by norm_num)]
  exact pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hI).trans hc) n
variable {H : Type} [Fintype H] [Nonempty H]
variable [Nonempty I] [Nonempty J]
theorem discount {W : Wires Plane} {δ η c α β : ℝ} {p : ℕ}
    (T : Table I J (H → W.Index))
    (htotal : ∀ x, T.total x = ∏ h, W.tensor ℂ (x h))
    (hA : T.Arch) (hD : T.Divisible)
    (hprice : T.Priced (Layout.pi fun _ => W.layout) c α β)
    (hcard : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H))
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbudget : c + (α * (p + η) + β * p) * Fintype.card H ≤
      (W.cost - δ) * Fintype.card H) :
    Nonempty (BlockDiscount W δ p η) := by
  refine ⟨{
    H := H
    I := I × J
    card_le := hcard
    z := fun t => T.z t.1 t.2
    price := fun t => T.price c α β t.1 t.2
    tp := fun t => hprice t.1 t.2
    expansion := ?_
  }⟩
  intro k
  let N := Fintype.card H
  let P := T.power (Fin k)
  obtain ⟨s, hs, hx⟩ := P.trim hA.power (hD.power _)
    (p * k * N) (η * N * k) (card_rows_power _ hcard k)
  let e := (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => I) (fun _ => J)).symm
  refine ⟨s.map e.toEmbedding, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hf
    change ∑ l, T.price c α β (t.1 l) (t.2 l) ≤ (W.cost - δ) * k * N
    rw [price_sum, Fintype.card_fin]
    obtain ⟨ha, hd⟩ := hs t ht
    have hd' : (P.d t.2 : ℝ) ≤ (p : ℝ) * k * N := by exact_mod_cast hd
    rw [Nat.cast_mul, Nat.cast_mul] at ha
    calc
      _ ≤ (k : ℝ) * c + α * ((p : ℝ) * k * N + η * N * k) + β * ((p : ℝ) * k * N) :=
        add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hα))
          (mul_le_mul_of_nonneg_left hd' hβ)
      _ = (k : ℝ) * (c + (α * (p + η) + β * p) * N) := by ring
      _ ≤ (k : ℝ) * ((W.cost - δ) * N) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  · intro x
    have ex : P.total x = ∏ i, ∏ h, W.tensor ℂ (x i h) := by
      rw [power_total]
      simp_rw [htotal]
    obtain ⟨d, hd⟩ := hx x
    refine ⟨d, ?_⟩
    rw [← ex, Finset.sum_map]
    exact hd
end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.TablePush ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Table
variable {I J X Z : Type}
public def Controlled [Fintype J] (T : Table I J X) (r : X → X → Prop) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (code : X → C) (w : I → C → ℝ),
    (∀ x y, code x = code y → r x y) ∧
    (∀ i c, 0 ≤ w i c) ∧
    (∀ i x, ‖T.row i x‖ ≤ w i (code x)) ∧
    ∀ i, ∑ c, w i c ≤ (2 : ℝ) ^ (-T.a i)
section
variable [Fintype J] {T : Table I J X} {r : X → X → Prop}
theorem Controlled.power (h : T.Controlled r)
    (K : Type) [Fintype K] [DecidableEq K] :
    (T.power K).Controlled (fun x y => ∀ k, r (x k) (y k)) := by
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  refine ⟨K → C, inferInstance, fun x k => code (x k),
    fun i c => ∏ k, w (i k) (c k), ?_, ?_, ?_, ?_⟩
  · exact fun _ _ he k => hcode _ _ (congrFun he k)
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => hnonneg _ _
  · intro i x
    rw [power_row, norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hnorm _ _
  · intro i
    rw [← Fintype.prod_sum fun k c => w (i k) c]
    simp only [Table.power, ← Finset.sum_neg_distrib,
      Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Finset.prod_le_prod
      (fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _)
      fun _ _ => hsum _
theorem Controlled.norm_sum_le (h : T.Controlled r) (i : I) (s : Finset X)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, r x y → x = y) :
    ‖∑ x ∈ s, T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i) := by
  classical
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  calc
    _ ≤ ∑ x ∈ s, ‖T.row i x‖ := _root_.norm_sum_le _ _
    _ ≤ ∑ x ∈ s, w i (code x) := Finset.sum_le_sum fun _ _ => hnorm _ _
    _ = ∑ c ∈ s.image code, w i c := by
      rw [Finset.sum_image]
      exact fun _ hx _ hy he => hsep _ hx _ hy (hcode _ _ he)
    _ ≤ ∑ c, w i c :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => hnonneg _ _
    _ ≤ _ := hsum i
end
section
variable [Fintype X]
public def push (T : Table I J X) (ok : X × Z → Prop) : Table I J Z where
  z i j y := ∑ x, T.z i j x * ind (ok (x, y))
  a := T.a
  d := T.d
variable {T : Table I J X}
theorem Divisible.push (h : T.Divisible) (ok : X × Z → Prop) :
    (T.push ok).Divisible := by
  intro i j y
  apply DivBy.sum
  intro x _
  by_cases e : ok (x, y)
  · rw [ind_of_true e, mul_one]
    exact h i j x
  · rw [ind_of_false e, mul_zero]
    exact DivBy.zero _
variable [Fintype J]
theorem push_row (T : Table I J X) (ok : X × Z → Prop) (i : I) (y : Z) :
    (T.push ok).row i y = ∑ x, T.row i x * ind (ok (x, y)) := by
  simp only [row, push, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem push_total [Fintype I] (T : Table I J X) (ok : X × Z → Prop) (y : Z) :
    (T.push ok).total y = ∑ x, T.total x * ind (ok (x, y)) := by
  simp only [total, push_row, Finset.sum_mul]
  rw [Finset.sum_comm]
variable {L : Layout Plane X} {P : X → Prop} {r : X → X → Prop}
  {M : Layout Plane Z} {Q : Z → Prop} {c : ℝ} {ok : X × Z → Prop}
theorem Controlled.push_arch (h : T.Controlled r)
    (hk : IsRoute L P r M Q c ok) :
    (T.push ok).Arch := by
  classical
  intro i y
  rw [push_row]
  let s := Finset.univ.filter fun x => ok (x, y)
  have e : ∑ x, T.row i x * ind (ok (x, y)) = ∑ x ∈ s, T.row i x := by
    simp [ind, s, Finset.sum_filter]
  rw [e]
  apply h.norm_sum_le
  exact fun _ hx _ hx' =>
    hk.sep y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2
theorem push_total_route [Fintype I]
    (hT : ∀ x, T.total x = ind (P x))
    (hk : IsRoute L P r M Q c ok) (hr : ∀ x y, P x → P y → r x y)
    (z : Z) :
    (T.push ok).total z = ind (Q z) := by
  rw [push_total, hk.support z, ind_exists]
  · simp_rw [ind_and, hT]
  · exact fun _ _ hx hy => hk.sep z hx.2 hy.2 (hr _ _ hx.1 hy.1)
end
public def splitTable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ) :
    Table Bool (Option Bool) X where
  z
    | false, none => 0
    | false, some false => Z
    | false, some true => D
    | true, none => Y
    | true, some false => -Z
    | true, some true => -D
  a
    | false => -2
    | true => n - 2
  d
    | none => 0
    | some false => b
    | some true => d
section
variable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ)
theorem splitTable_marked (x : X) :
    (splitTable Y Z D n b d).row true x = Y x - Z x - D x := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change Y x + (-D x + -Z x) = _
  ring
theorem splitTable_unmarked (x : X) :
    (splitTable Y Z D n b d).row false x = Y x - (Y x - Z x - D x) := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change 0 + (D x + Z x) = _
  ring
theorem splitTable_total (x : X) :
    (splitTable Y Z D n b d).total x = Y x := by
  rw [total, Fintype.sum_bool, splitTable_marked, splitTable_unmarked]
  ring
theorem splitTable_divisible (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (hZ : ∀ x, DivBy (Z x) b) (hD : ∀ x, DivBy (D x) d) :
    (splitTable Y Z D n b d).Divisible := by
  rintro (_ | _) (_ | (_ | _)) x
  · exact DivBy.zero _
  · exact hZ _
  · exact hD _
  · change DivBy (Y x) 0
    rcases hY x with e | e
    · rw [e]; exact DivBy.zero _
    · rw [e]; exact DivBy.one
  · exact (hZ x).neg
  · exact (hD x).neg
theorem splitTable_controlled [Fintype X]
    (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (herr : ∑ x, ‖Y x - Z x - D x‖ ≤ ((2 : ℝ) ^ n)⁻¹) :
    (splitTable Y Z D n b d).Controlled (Confusable fun x => Y x ≠ 0) := by
  classical
  let δ := ((2 : ℝ) ^ n)⁻¹
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let E := fun x => Y x - Z x - D x
  change ∑ x, ‖E x‖ ≤ δ at herr
  have hE (x : X) : ‖E x‖ ≤ δ := le_trans
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) herr
  let code (x : X) := if Y x = 0 then some x else none
  let weight (mark : Bool) : Option X → ℝ :=
    fun c => Option.elim c (if mark then δ else 1 + δ) (fun x => ‖E x‖)
  refine ⟨Option X, inferInstance, code, weight, ?_, ?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : Y x = 0 <;> by_cases hy : Y y = 0 <;> simp [code, hx, hy] at he
    · exact .inl he
    · exact .inr ⟨hx, hy⟩
  · intro mark c
    cases c with
    | some _ => exact norm_nonneg _
    | none =>
      cases mark
      · exact add_nonneg zero_le_one hδ
      · exact hδ
  · intro mark x
    cases mark
    · rw [splitTable_unmarked]
      change ‖Y x - E x‖ ≤ _
      dsimp only [code]
      split
      next hx =>
        rw [hx, zero_sub, norm_neg]
        exact le_rfl
      next hx =>
        apply (norm_sub_le _ _).trans
        rw [(hY x).resolve_left hx, norm_one]
        exact add_le_add le_rfl (hE x)
    · rw [splitTable_marked]
      dsimp only [code]
      split
      · exact le_rfl
      · exact hE x
  · intro mark
    rw [Fintype.sum_option]
    cases mark
    · change 1 + δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-(-2 : ℝ))
      norm_num
      linarith only [herr, hδ']
    · change δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-((n : ℝ) - 2))
      rw [show -((n : ℝ) - 2) = 2 + -(n : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      change _ ≤ (2 : ℝ) ^ (2 : ℝ) * δ
      norm_num
      linarith only [herr, hδ]
end
end OAI.NumberTheory.Transcendence.Tensor.Robust.Table
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Routes ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}
public def Pays (L : Layout Plane X) (P : X → Prop) (c : ℝ) : Prop :=
  TP L (fun x => ind (P x)) c
namespace Pays
theorem tp (h : Pays L P c) : TP L (fun x => ind (P x)) c := h
theorem mono (h : Pays L P c) (hc : c ≤ c') : Pays L P c' :=
  h.tp.mono hc
theorem congr {Q : X → Prop} (h : Pays L P c) (hQ : ∀ x, P x ↔ Q x) :
    Pays L Q c := by
  simpa only [show P = Q from funext fun x => propext (hQ x)] using h
variable [Finite X]
theorem both {Q : X → Prop} (h : Pays L P c) (k : Pays L Q c') :
    Pays L (fun x => P x ∧ Q x) (c + c') :=
  (h.tp.mul k.tp).congr fun _ => (ind_and ..).symm
theorem all {I : Type} [Fintype I] {P : I → X → Prop} {c : I → ℝ}
    (h : ∀ i, Pays L (P i) (c i)) :
    Pays L (fun x => ∀ i, P i x) (∑ i, c i) :=
  (TP.prod fun i _ => (h i).tp).congr fun _ => (ind_forall _).symm
theorem both_zero {Q : X → Prop} (h : Pays L P 0) (k : Pays L Q 0) :
    Pays L (fun x => P x ∧ Q x) 0 := by
  simpa using h.both k
theorem all_zero {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, Pays L (P i) 0) :
    Pays L (fun x => ∀ i, P i x) 0 := by
  let := Fintype.ofFinite I
  simpa using all h
theorem pull (h : Pays L P c) {f : X' → X} (hf : L'.Local L f) :
    Pays L' (fun x => P (f x)) c :=
  h.tp.pull hf
theorem site (s : Plane) (h : L.At s P) : Pays L P 0 :=
  (h.then_apply ind).tp
omit [Finite X] in
theorem eq {A : Type} [Finite A] {f g : X → A} {s t : Plane}
    (hf : L.At s f) (hg : L.At t g) :
    Pays L (fun x => f x = g x) (dist s t * bits A) :=
  (tp_wire s t A).pull (hf.local_atom.prod hg.local_atom)
theorem projected [Finite Z] {P : X × Z → Prop}
    (h : Pays (L.prod M) P c)
    (hu : ∀ x z z', P (x, z) → P (x, z') → z = z') :
    Pays L (fun x => ∃ z, P (x, z)) c := by
  let := Fintype.ofFinite Z
  exact h.tp.contract.congr fun x => (ind_exists (hu x)).symm
end Pays
namespace CanRoute
theorem mono (h : CanRoute L P r M Q c) (hc : c ≤ c') :
    CanRoute L P r M Q c' := by
  obtain ⟨ok, hk⟩ := h
  exact ⟨ok, { hk with tp := hk.tp.mono hc }⟩
theorem pi {I : Type} [Fintype I] {X Z : I → Type}
    [∀ i, Finite (X i)] [∀ i, Finite (Z i)]
    {L : ∀ i, Layout Plane (X i)} {M : ∀ i, Layout Plane (Z i)}
    {P : ∀ i, X i → Prop} {r : ∀ i, X i → X i → Prop} {Q : ∀ i, Z i → Prop}
    {c : I → ℝ}
    (h : ∀ i, CanRoute (L i) (P i) (r i) (M i) (Q i) (c i)) :
    CanRoute (Layout.pi L)
      (fun x => ∀ i, P i (x i)) (fun x y => ∀ i, r i (x i) (y i))
      (Layout.pi M) (fun z => ∀ i, Q i (z i)) (∑ i, c i) := by
  choose ok hk using h
  refine ⟨fun p => ∀ i, ok i (p.1 i, p.2 i), ?_, ?_, ?_⟩
  · apply Pays.tp
    apply Pays.all
    intro i
    exact (hk i).tp.pull fun _ _ _ hp => ⟨hp.1 i, hp.2 i⟩
  · intro z
    constructor
    · intro hz
      choose x hx hzx using fun i => (hk i).support _ |>.mp (hz i)
      exact ⟨x, hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩ i
      exact ((hk i).support _).mpr ⟨x i, hx i, hzx i⟩
  · intro z x x' hx hx' hxx'
    exact funext fun i => (hk i).sep (z i) (hx i) (hx' i) (hxx' i)
theorem pull [Finite X] [Finite Z]
    (h : CanRoute L P r M Q c)
    (f : X' → X) (g : Z' → Z)
    (hf : Function.Injective f) (hL : L'.Local L f) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (f x)) (him : ∀ x, P x → x ∈ Set.range f)
    (hr : ∀ x y, r' x y → r (f x) (f y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c := by
  obtain ⟨ok, hk⟩ := h
  refine ⟨fun p => ok (f p.1, g p.2), ?_, ?_, ?_⟩
  · exact hk.tp.pull fun s _ _ hp => ⟨hL s hp.1, hM s hp.2⟩
  · intro z
    rw [hQ, hk.support]
    constructor
    · rintro ⟨x, hx, hzx⟩
      obtain ⟨x, rfl⟩ := him x hx
      exact ⟨x, (hP x).mpr hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩
      exact ⟨f x, (hP x).mp hx, hzx⟩
  · intro z x y hx hy hxy
    exact hf (hk.sep _ hx hy (hr x y hxy))
theorem reindex [Finite X] [Finite Z] (h : CanRoute L P r M Q c)
    (e : X' ≃ X) (g : Z' → Z)
    (hL : L'.Local L e) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (e x))
    (hr : ∀ x y, r' x y → r (e x) (e y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c :=
  h.pull e g e.injective hL hM hP (fun x _ => e.surjective x) hr hQ
variable {A : Type} {N : Layout Plane A}
theorem additive [Finite X] [Finite Z] [Finite A]
    [AddGroup X] [AddGroup Z] [AddGroup A]
    (S : (X × Z) × A → Prop)
    (hp : Pays ((L.prod M).prod N) S c)
    (hsub : ∀ u v, S u → S v → S (u - v))
    (hsound : ∀ x z a, P x → S ((x, z), a) → Q z)
    (hcomplete : ∀ z, Q z → ∃ x a, P x ∧ S ((x, z), a))
    (hker : ∀ x a, P x → S ((x, 0), a) → x = 0 ∧ a = 0)
    (hp₀ : P 0) (hr : ∀ x y, r x y → P (x - y)) :
    CanRoute L P r M Q c := by
  have un (z x y a b) (hx : S ((x, z), a)) (hy : S ((y, z), b)) (hxy : P (x - y)) :
      x = y ∧ a = b := by
    have hk : S ((x - y, z - z), a - b) := hsub _ _ hx hy
    rw [sub_self] at hk
    obtain ⟨h₁, h₂⟩ := hker _ _ hxy hk
    exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩
  refine ⟨fun p => ∃ a, S (p, a), ?_, ?_, ?_⟩
  · apply Pays.tp
    exact hp.projected fun _ _ _ ha hb => (un _ _ _ _ _ ha hb (by simpa)).2
  · intro z
    constructor
    · intro hz
      obtain ⟨x, a, hx, ha⟩ := hcomplete z hz
      exact ⟨x, hx, a, ha⟩
    · rintro ⟨x, hx, a, ha⟩
      exact hsound x z a hx ha
  · rintro z x y ⟨a, ha⟩ ⟨b, hb⟩ hxy
    exact (un z x y a b ha hb (hr x y hxy)).1
end CanRoute
theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]
namespace Amplifier
variable {Y : X → ℂ} {w ε : ℝ} {R : ℕ} {W : Wires Plane}
theorem pow_route [Finite X] (a : Amplifier L Y r w W ε R) (n : ℕ) :
    CanRoute (Layout.pi fun u => (L.pow n).map (a.place u))
      (fun x => ∀ u, tpow Y n (x u) ≠ 0)
      (fun x y => ∀ u k, r (x u k) (y u k))
      (Layout.pi fun _ : Fin n × a.H => W.layout)
      (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
      (n * ((W.cost - w + ε) * Fintype.card a.H)) := by
  let e : (a.U → Fin n → X) ≃ (Fin n → a.U → X) :=
    ⟨fun x k u => x u k, fun x u k => x k u, fun _ => rfl, fun _ => rfl⟩
  have h := CanRoute.pi fun _ : Fin n => a.route
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.reindex e (fun z k h => z (k, h))
  · exact fun _ _ _ hx k u _ he => hx u _ he k
  · exact fun _ _ _ hz k h => hz (k, h)
  · intro x
    simp only [tpow, tpi_ne_zero]
    exact forall_comm
  · exact fun _ _ hxy k u => hxy u k
  · intro z
    simp only [Prod.forall]
end Amplifier
end OAI.NumberTheory.Transcendence.Tensor.Robust
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.AmplifyPrice ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {I J X Z : Type}
variable {L : Layout Plane X} {M : Layout Plane Z}
variable {c α β : ℝ}
namespace Table
theorem Priced.map_power [Finite X] {T : Table I J X}
    (h : T.Priced L c α β)
    {U : Type} [Fintype U] (f : U → Plane → Plane) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ u x y, dist (f u x) (f u y) = r * dist x y) :
    (T.power U).Priced (Layout.pi fun u => L.map (f u))
      (r * (Fintype.card U * c)) (r * α) (r * β) := by
  intro i j
  refine (TP.tpi (fun u =>
    (h (i u) (j u)).map (f u) hr (fun x y => (hf u x y).le))).mono ?_
  rw [← Finset.mul_sum, price_sum]
  unfold price
  exact le_of_eq (by ring)
theorem Priced.push [Fintype X] [Finite Z] {T : Table I J X}
    (h : T.Priced L c α β)
    {ok : X × Z → Prop} {d : ℝ} (hk : Pays (L.prod M) ok d) :
    (T.push ok).Priced M (c + d) α β := by
  intro i j
  have hs : (M.prod L).Local (L.prod M) Prod.swap :=
    fun _ _ _ he => ⟨he.2, he.1⟩
  refine (((h i j).pull (M.local_snd L)).mul (hk.pull hs).tp).contract.mono ?_
  change T.price c α β i j + d ≤ T.price (c + d) α β i j
  unfold price
  exact le_of_eq (by ring)
theorem splitTable_priced [Finite X] {Y Z D : X → ℂ}
    {w g h : ℝ} {n u v : ℕ}
    (hY : TP L Y (w * n)) (hZ : TP L Z ((w - g) * n))
    (hD : TP L D ((w + h) * n))
    (hα : 0 ≤ α) (hg : g = α + β * u) (hh : h = β * v - α) :
    (splitTable Y Z D n (-↑(u * n)) (v * n)).Priced L
      ((w - α) * n + 2 * α) α β := by
  have neg {T : X → ℂ} {p : ℝ} (hT : TP L T p) : TP L (-T) p := by
    simpa using hT.smul (-1)
  have := mul_nonneg hα (Nat.cast_nonneg (α := ℝ) n)
  subst g
  subst h
  rintro (_|_) (_|(_|_)) <;>
    simp only [price, splitTable] <;> push_cast
  · exact TP.zero L _
  · exact hZ.mono (le_of_eq (by ring))
  · exact hD.mono (le_of_eq (by ring))
  · exact hY.mono (le_of_eq (by ring))
  · exact (neg hZ).mono (by linarith only [this])
  · exact (neg hD).mono (by linarith only [this])
theorem Priced.mono {T : Table I J X} (h : T.Priced L c α β)
    {c' : ℝ} (hc : c ≤ c') : T.Priced L c' α β :=
  fun i j => (h i j).mono <| by unfold price; gcongr
variable [Fintype I] [Fintype J]
public structure Plan (T : Table I J X) (L : Layout Plane X) (P : X → Prop)
    (c α β : ℝ) : Prop where
  total : ∀ x, T.total x = ind (P x)
  divisible : T.Divisible
  priced : T.Priced L c α β
public def Survives [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] {M : Layout Plane Z} {Q d ok},
    IsRoute L P r M Q d ok → ∀ {c α β}, T.Plan L P c α β →
      ∃ S : Table I J X, S.Plan L P c α β ∧
        ∀ i z, ‖(S.push ok).row i z‖ ≤ (2 : ℝ) ^ (-S.a i + (bits I + bits Z))
public def Ready [Fintype X] (T : Table I J X)
    (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (f : U → Plane → Plane),
    (T.power U).Survives (Layout.pi fun u => L.map (f u))
      (fun x => ∀ u, P (x u)) (fun x y => ∀ u, r (x u) (y u))
variable [Fintype X] {T : Table I J X} {r : X → X → Prop} {P : X → Prop}
theorem Plan.power (h : T.Plan L P c α β)
    {U : Type} [Fintype U] [DecidableEq U] (f : U → Plane → Plane) {s : ℝ}
    (hs : 0 ≤ s) (hf : ∀ u x y, dist (f u x) (f u y) = s * dist x y) :
    (T.power U).Plan (Layout.pi fun u => L.map (f u)) (fun x => ∀ u, P (x u))
      (s * (Fintype.card U * c)) (s * α) (s * β) where
  total x := by simp_rw [power_total, h.total, ind_forall]
  divisible := h.divisible.power _
  priced := h.priced.map_power f hs hf
theorem Plan.push (h : T.Plan L P c α β) (hs : T.Survives L P r)
    [Fintype Z] [Nonempty Z] {Q d} (hk : CanRoute L P r M Q d)
    (hr : ∀ x y, P x → P y → r x y) :
    ∃ A : Table I J Z, A.Arch ∧ A.Plan M Q (c + d + α * (bits I + bits Z)) α β := by
  obtain ⟨ok, hok⟩ := hk
  obtain ⟨S, hp, hrow⟩ := hs hok h
  let A := { S.push ok with a := fun i => S.a i - (bits I + bits Z) }
  refine ⟨A, ?_, push_total_route hp.total hok hr, hp.divisible.push _, ?_⟩
  · intro i z
    simpa only [row, A, sub_eq_add_neg, neg_add, neg_neg] using hrow i z
  · intro i j
    refine ((hp.priced.push hok.tp) i j).mono ?_
    simp only [price, A, Table.push]
    exact le_of_eq (by ring)
theorem Controlled.ready (h : T.Controlled r) : T.Ready L P r := by
  intro U _ _ _ Z _ _ _ _ _ _ hk _ _ _ hp
  exact ⟨_, hp, fun i z =>
    ((h.power U).push_arch hk i z).trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right (add_nonneg (bits_nonneg _) (bits_nonneg _)))⟩
end Table
open Filter
private theorem target_ind {Y : X → ℂ} {w : ℝ}
    (hY : IsTarget L Y w) (x : X) :
    ind (Y x ≠ 0) = Y x := by
  rcases hY.zero_or_one x with e|e <;> simp [e]
variable [BlockObstruction]
theorem forbid_tile_table (I J : Type) [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J]
    {Y : X → ℂ} {w : ℝ} [Fintype X] {r : X → X → Prop}
    (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Table I J (Fin n → X),
      T.Ready (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) →
      ¬ T.Plan (L.pow n) (fun x => tpow Y n x ≠ 0) ((w - 3 * δ) * n) α β := by
  classical
  obtain ⟨W, hW⟩ := h hδ
  obtain ⟨p, η, hη, hno⟩ : ∃ p η, 0 < η ∧ ¬ Nonempty (BlockDiscount W δ p η) := by
    by_contra! h
    apply BlockObstruction.forbid W δ hδ
    exact h
  have large (C s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, C ≤ n * s := by
    obtain ⟨k, hk⟩ := exists_nat_gt (C / s)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (div_le_iff₀ hs).mp (hk.le.trans (by exact_mod_cast hn))
  obtain ⟨R, ⟨a⟩, hR, hb⟩ := (hW.and ((eventually_gt_atTop 0).and
    (large (α * (p + 2 * η + bits W.Index) + β * p) δ hδ))).exists
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hcopies : 0 < Fintype.card a.H := Fintype.card_pos
  filter_upwards [eventually_gt_atTop 0, large
      (bits ((a.U → I) × (a.U → J))) (η * Fintype.card a.H) (by positivity)]
    with n hn hsize
  intro T hready hplan
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite W.Index
  have hp := hplan.power a.place (by positivity) a.scale
  obtain ⟨A, ha, ht⟩ := hp.push (hready _ _) (a.pow_route n)
    (fun _ _ hx hy u i => hr _ _ (tpi_ne_zero.mp (hx u) i) (tpi_ne_zero.mp (hy u) i))
  apply hno
  refine A.discount ?_ ha ht.divisible ht.priced ?_ (by positivity) (by positivity) ?_
  · intro z
    rw [ht.total, ind_forall]
    exact Finset.prod_congr rfl fun _ _ => target_ind W.isTarget _
  · rw [← bits_le_iff, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact hsize.trans (le_of_eq (by ring))
  ·
    rw [bits_fun _ W.Index, Nat.card_eq_fintype_card, a.card, Fintype.card_prod, Fintype.card_fin]
    simp only [Nat.cast_mul]
    rw [mul_assoc (R : ℝ), inv_mul_cancel_left₀ hR'.ne']
    rw [bits_prod] at hsize
    have he := (inv_mul_le_iff₀ hR').mpr hb
    have hi := (le_add_of_nonneg_right (bits_nonneg (a.U → J))).trans hsize
    apply (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by positivity))) le_rfl).trans
    linear_combination ((n : ℝ) * (Fintype.card a.H : ℝ)) * he
omit [BlockObstruction] in
private theorem slope {g h u v : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h) (hu : 0 ≤ u) (hgap : u * h < v * g) :
    ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧ g = α + β * u ∧ h = β * v - α := by
  have hv : 0 < v := pos_of_mul_pos_left
    ((mul_nonneg hu hh).trans_lt hgap) hg.le
  refine ⟨(v * g - u * h) / (u + v), (g + h) / (u + v),
    div_pos (sub_pos.mpr hgap) (by positivity), by positivity, ?_, ?_⟩ <;>
    field_simp <;> ring
theorem not_ready_of_discount [Fintype X]
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) (htp : TP L Y w)
    {r : X → X → Prop} (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    {u v : ℕ} {g h' : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h') (hgap : u * h' < v * g) :
    ∀ᶠ n : ℕ in atTop, ∀ Z D,
      TP (L.pow n) Z ((w - g) * n) →
      TP (L.pow n) D ((w + h') * n) →
      (∀ x, DivBy (Z x) (-↑(u * n))) →
      (∀ x, DivBy (D x) (v * n)) →
      ¬ (Table.splitTable (tpow Y n) Z D n (-↑(u * n)) (v * n)).Ready
        (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) := by
  obtain ⟨a, b, ha, hb, hlow, hhigh⟩ := slope hg hh (by positivity) hgap
  filter_upwards [eventually_ge_atTop 8,
    forbid_tile_table Bool (Option Bool) h hr ha.le hb
      (show 0 < a / 4 by positivity)] with n hn hno
  intro Z D hZ hD hdZ hdD hready
  apply hno _ hready
  refine ⟨fun x => ?_, Table.splitTable_divisible _ _ _ _ _ _
    (hY.pow n).zero_or_one hdZ hdD, ?_⟩
  · rw [Table.splitTable_total, target_ind (hY.pow n)]
  · have hy := htp.tpow n
    rw [mul_comm] at hy
    apply (Table.splitTable_priced hy hZ hD ha.le hlow hhigh).mono
    have h8 : 8 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left h8 ha.le]
theorem robustPrice (ha : HasAmplifiers)
    (tp : ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w},
      IsTarget L Y w → TP L Y w) :
    RobustPrice := by
  constructor
  intro X _ L Y w hY u v g h hg hh hgap
  filter_upwards [not_ready_of_discount hY (tp hY) (ha hY)
    (fun _ _ hx hy => .inr ⟨hx, hy⟩) hg hh hgap] with n hno
  rintro ⟨Z, D, hZ, hD, hdZ, hdD, herr⟩
  refine hno Z D hZ hD ?_ ?_ (Table.Controlled.ready ?_)
  · intro x
    obtain ⟨c, hc⟩ := hdZ x
    exact ⟨c, by rw [hc, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]⟩
  · intro x
    rw [DivBy, ← Nat.cast_mul, zpow_natCast]
    exact hdD x
  · obtain ⟨C, fin, code, m, hc, hm⟩ := Table.splitTable_controlled _ _ _ _
      (-↑(u * n)) (v * n) (hY.pow n).zero_or_one herr
    refine ⟨C, fin, code, m, ?_, hm⟩
    intro x y he i
    rcases hc x y he with rfl | ⟨hx, hy⟩
    · exact .inl rfl
    · exact .inr ⟨tpi_ne_zero.mp hx i, tpi_ne_zero.mp hy i⟩
end OAI.NumberTheory.Transcendence.Tensor.Robust
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Labels ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust
variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}
public structure Embedding (L : Layout Plane X) (T : X → ℂ)
    (M : Layout Plane Y) (U : Y → ℂ) where
  f : X → Y
  inj : Function.Injective f
  loc : L.Local M f
  good : ∀ x, T x ≠ 0 ↔ U (f x) ≠ 0
  covers : ∀ y, U y ≠ 0 → y ∈ Set.range f
public def Embedding.trans (e : Embedding L T M U) (d : Embedding M U N V) :
    Embedding L T N V where
  f := d.f ∘ e.f
  inj := d.inj.comp e.inj
  loc := d.loc.comp e.loc
  good _ := (e.good _).trans (d.good _)
  covers z hz := by
    obtain ⟨y, rfl⟩ := d.covers z hz
    obtain ⟨x, rfl⟩ := e.covers y ((d.good y).mpr hz)
    exact ⟨x, rfl⟩
public def Amplifier.pull [Finite Y] {W : Wires Plane} {w ε : ℝ} {R : ℕ}
    {r : Y → Y → Prop}
    (a : Amplifier M U r w W ε R) (e : Embedding L T M U)
    (hr : ∀ x y, Confusable (fun z => U z ≠ 0) x y → r x y) :
    Amplifier L T (Confusable fun x => T x ≠ 0) w W ε R where
  U := a.U
  H := a.H
  card := a.card
  place := a.place
  scale := a.scale
  route := by
    refine a.route.pull (fun x u => e.f (x u)) id ?_ ?_ (Layout.local_id _) ?_ ?_ ?_
      (fun _ => .rfl)
    · exact fun x x' he => funext fun u => e.inj (congrFun he u)
    · exact fun s _ _ h u => e.loc.map (a.place u) s (h u)
    · exact fun _ => forall_congr' fun _ => e.good _
    · intro y hy
      choose x hx using fun u => e.covers _ (hy u)
      exact ⟨x, funext hx⟩
    · intro x x' h u
      apply hr
      rcases h u with h | ⟨h, h'⟩
      · exact .inl (congrArg e.f h)
      · exact .inr ⟨(e.good _).mp h, (e.good _).mp h'⟩
public structure Label where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  x : Plane
  y : Plane
  z : Plane
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Robust_Label_fin_0 : (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Label) → Fintype self.A := @OAI.NumberTheory.Transcendence.Tensor.Robust.Label.fin
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Robust_Label_add_1 : (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Label) → AddCommGroup self.A := @OAI.NumberTheory.Transcendence.Tensor.Robust.Label.add
namespace Label
variable (t : Label)
public abbrev Index := t.A × t.A × t.A
public def layout : Layout Plane t.Index := Layout.triple t.x t.y t.z t.A
public def tensor : t.Index → ℂ := triple t.A ℂ
public def cost : ℝ := perim3 t.x t.y t.z * bits t.A
end Label
public structure Book where
  I : Type
  [fin : Fintype I]
  lab : I → Label
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Robust_Book_fin_0 : (self : OAI.NumberTheory.Transcendence.Tensor.Robust.Book) → Fintype self.I := @OAI.NumberTheory.Transcendence.Tensor.Robust.Book.fin
namespace Book
variable (b : Book)
public abbrev Index := ∀ i, (b.lab i).Index
public def layout : Layout Plane b.Index := Layout.pi fun i => (b.lab i).layout
public def tensor : b.Index → ℂ := tpi fun i => (b.lab i).tensor
public def cost : ℝ := ∑ i, (b.lab i).cost
theorem tensor_ne_zero (x : b.Index) :
    b.tensor x ≠ 0 ↔ ∀ i, (b.lab i).tensor (x i) ≠ 0 :=
  tpi_ne_zero
public def Representable (L : Layout Plane X) (T : X → ℂ) (w : ℝ) : Prop :=
  ∃ b : Book, w = b.cost ∧ Nonempty (Embedding L T b.layout b.tensor)
namespace Representable
theorem pull {w : ℝ} (h : Representable M U w) (e : Embedding L T M U) :
    Representable L T w := by
  obtain ⟨b, rfl, ⟨d⟩⟩ := h
  exact ⟨b, rfl, ⟨e.trans d⟩⟩
theorem single (t : Label) : Representable t.layout t.tensor t.cost := by
  let a : Book := { I := Unit, lab := fun _ => t }
  refine ⟨a, by simp [cost, a], ⟨?_⟩⟩
  exact
    { f := fun x _ => x
      inj := fun _ _ h => congrFun h ()
      loc := fun _ _ _ h _ => h
      good := by simp [tensor_ne_zero, a]
      covers := fun y _ => ⟨y (), rfl⟩ }
theorem of_triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A) := by
  let := Fintype.ofFinite A
  have : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin A).addCommGroup
  exact single { A := A, x := a, y := b, z := c }
theorem of_wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.wire a b A) (wire A ℂ) (dist a b * bits A) := by
  have e : dist a b = perim3 a b b := by
    rw [perim3, dist_self, dist_comm b a]
    ring
  rw [e]
  apply (of_triple a b b A).pull
  refine
    { f := fun p => (p.1, p.2, p.2)
      inj := ?_
      loc := fun _ _ _ h => ⟨h.1, h.2, h.2⟩
      good := by simp [wire, triple]
      covers := ?_ }
  · simp [Function.Injective]
  · rintro ⟨x, y, z⟩ h
    simp [triple] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨(_, _), rfl⟩
theorem pi {K : Type} [Fintype K] {X : K → Type}
    {L : ∀ k, Layout Plane (X k)} {T : ∀ k, X k → ℂ} {w : K → ℝ}
    (h : ∀ k, Representable (L k) (T k) (w k)) :
    Representable (Layout.pi L) (tpi T) (∑ k, w k) := by
  choose b hw he using h
  let e := fun k => (he k).some
  let a : Book := { I := Σ k, (b k).I, lab := fun i => (b i.1).lab i.2 }
  refine ⟨a, by simp [cost, a, hw, Fintype.sum_sigma], ⟨?_⟩⟩
  refine
    { f := fun x i => (e i.1).f (x i.1) i.2
      inj := ?_
      loc := fun s _ _ hx i => (e i.1).loc s (hx i.1) i.2
      good := ?_
      covers := ?_ }
  · intro x x' hh
    exact funext fun k => (e k).inj (funext fun j => congrFun hh ⟨k, j⟩)
  · intro x
    rw [tpi_ne_zero, tensor_ne_zero]
    constructor
    · intro hx i
      have hg := ((e i.1).good _).mp (hx i.1)
      exact ((b i.1).tensor_ne_zero _).mp hg i.2
    · intro hx k
      rw [(e k).good, tensor_ne_zero]
      exact fun j => hx ⟨k, j⟩
  · intro y hy
    rw [tensor_ne_zero] at hy
    choose x hx using fun k => (e k).covers (fun j => y ⟨k, j⟩)
      (((b k).tensor_ne_zero _).mpr fun j => hy ⟨k, j⟩)
    exact ⟨x, funext fun i => congrFun (hx i.1) i.2⟩
theorem prod {p q : ℝ} (hx : Representable L T p) (hy : Representable M U q) :
    Representable (L.prod M) (tmul T U) (p + q) := by
  let A : Bool → Type := Bool.rec X Y
  let B : ∀ i, Layout Plane (A i) := Bool.rec L M
  let S : ∀ i, A i → ℂ := Bool.rec T U
  let w : Bool → ℝ := Bool.rec p q
  have h : ∀ i, Representable (B i) (S i) (w i) := Bool.rec hx hy
  have e : p + q = ∑ i, w i := by simpa [w] using add_comm p q
  rw [e]
  apply (pi h).pull
  refine
    { f := fun x => Bool.rec x.1 x.2
      inj := fun _ _ he => Prod.ext (congrFun he false) (congrFun he true)
      loc := fun _ _ _ hh => Bool.rec hh.1 hh.2
      good := ?_
      covers := fun y _ => ⟨(y false, y true), by funext i; cases i <;> rfl⟩ }
  intro x
  rw [tmul_apply, mul_ne_zero_iff, tpi_ne_zero, Bool.forall_bool]
theorem of_target {w : ℝ} (h : IsTarget L T w) : Representable L T w := by
  induction h with
  | wire => exact of_wire ..
  | triple => exact of_triple ..
  | prod _ _ ix iy => exact ix.prod iy
  | pi _ ih => exact pi ih
  | reindex _ e he hT ih =>
    exact ih.pull
      { f := e
        inj := e.injective
        loc := fun s x y => (he s x y).mp
        good := fun _ => by rw [hT]
        covers := fun y _ => e.surjective y }
end Representable
public def diag : AddSubgroup b.Index := AddSubgroup.ofSub {x | b.tensor x ≠ 0}
  ⟨0, by
    simp [tensor_ne_zero, Label.tensor, triple]⟩
  (by
    simp [tensor_ne_zero, Label.tensor, triple]
    intro x hx y hy i
    simp [← (hx i).1, ← (hy i).1, ← (hx i).2, ← (hy i).2])
theorem mem_diag (x : b.Index) : x ∈ b.diag ↔ b.tensor x ≠ 0 := .rfl
public def Similar (x y : b.Index) : Prop := x - y ∈ b.diag
theorem similar_of_confusable (x y : b.Index)
    (h : Confusable (fun z => b.tensor z ≠ 0) x y) : b.Similar x y := by
  rcases h with rfl | ⟨hx, hy⟩
  · simp [Similar]
  · exact b.diag.sub_mem hx hy
theorem sufficient
    (h : ∀ b : Book, Amplifies b.layout b.tensor b.Similar b.cost) :
    HasAmplifiers := by
  intro X L T w hY ε hε
  obtain ⟨b, rfl, ⟨e⟩⟩ := Representable.of_target hY
  obtain ⟨W, hW⟩ := h b hε
  refine ⟨W, ?_⟩
  filter_upwards [hW] with R ha
  exact ⟨ha.some.pull e b.similar_of_confusable⟩
end Book
public abbrev Cell (R : ℕ) := Fin R × Fin R
namespace Label
variable (t : Label)
public def u : Plane := t.y - t.x
public def v : Plane := t.z - t.y
public def offset (R : ℕ) (i j : ℕ) : Plane :=
  (R : ℝ)⁻¹ • ((i : ℝ) • t.u + (j : ℝ) • t.v)
theorem norm_offset_le {R i j : ℕ} (hR : 0 < R) (hi : i ≤ R) (hj : j ≤ R) :
    ‖t.offset R i j‖ ≤ ‖t.u‖ + ‖t.v‖ := by
  rw [offset, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity : 0 < (R : ℝ)), mul_add]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr
public def place {R : ℕ} (o : Plane) (c : Cell R) (z : Plane) : Plane :=
  t.offset R c.1 c.2 + o + (R : ℝ)⁻¹ • z
public def Extract (W : Wires Plane) (δ : ℝ)
    {U : Type} (f : U → Plane → Plane) (H : Type) [Fintype H] : Prop :=
  CanRoute (Layout.pi fun u => t.layout.map (f u))
    (fun x => ∀ u, t.tensor (x u) ≠ 0)
    (fun x y => ∀ u, t.tensor (x u - y u) ≠ 0)
    (Layout.pi fun _ : H => W.layout)
    (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
    ((W.cost - t.cost + δ) * Fintype.card H)
theorem extract_slices {W : Wires Plane} {δ : ℝ}
    {U H S A B : Type} [Fintype H] [Fintype S] [Finite A] [Fintype B]
    (e : S × A ≃ U) (d : S × B ≃ H) {f : U → Plane → Plane}
    (h : ∀ s, t.Extract W δ (fun a => f (e (s, a))) B) :
    t.Extract W δ f H := by
  unfold Extract at *
  have hs := CanRoute.pi h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm] at hs
  rw [← Fintype.card_congr d, Fintype.card_prod, Nat.cast_mul]
  let p := (e.symm.arrowCongr (Equiv.refl t.Index)).trans (Equiv.curry ..)
  apply hs.reindex p (fun z s b => z (d (s, b)))
  · exact fun _ _ _ hx s a => hx (e (s, a))
  · exact fun _ _ _ hz s b => hz (d (s, b))
  · intro x
    rw [← e.forall_congr_right, Prod.forall]
    rfl
  · exact fun _ _ hx s a => hx (e (s, a))
  · intro z
    rw [← d.forall_congr_right, Prod.forall]
public def HasGrid : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, 0 ≤ C →
    ∃ W, ∀ᶠ R in Filter.atTop, ∀ o, ‖o‖ ≤ C →
      t.Extract W δ (t.place (R := R) o) (Fin R)
end Label
namespace Book
variable (b : Book)
public abbrev Copies (R : ℕ) := b.I → Cell R
public abbrev Tiles (R : ℕ) := Fin R × b.Copies R
public def place {R : ℕ} (u : b.Tiles R) (z : Plane) : Plane :=
  (∑ i, (b.lab i).offset R (u.2 i).1 (u.2 i).2) + (R : ℝ)⁻¹ • z
theorem scale {R : ℕ} (u : b.Tiles R) (x y : Plane) :
    dist (b.place u x) (b.place u y) = (R : ℝ)⁻¹ * dist x y := by
  rw [place, place, dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity)]
open Filter
theorem packed_label [DecidableEq b.I] (i : b.I) (h : (b.lab i).HasGrid)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W, ∀ᶠ R in atTop, (b.lab i).Extract W δ (b.place (R := R)) (b.Copies R) := by
  let J := {j // j ≠ i}
  let C := ∑ j : J, (‖(b.lab j.val).u‖ + ‖(b.lab j.val).v‖)
  obtain ⟨W, hW⟩ := h δ hδ C (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨W, ?_⟩
  filter_upwards [hW, eventually_gt_atTop 0] with R hslice hR
  let V := J → Cell R
  let S := V × Fin R
  let cut := Equiv.piSplitAt i (fun _ => Cell R)
  let join : V × Cell R ≃ b.Copies R := (Equiv.prodComm ..).trans cut.symm
  let e : S × Cell R ≃ b.Tiles R :=
    (Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)).trans
      ((Equiv.prodAssoc ..).trans (Equiv.prodCongr (Equiv.refl _) join))
  let d : S × Fin R ≃ b.Copies R := (Equiv.prodAssoc ..).trans join
  apply Label.extract_slices _ e d
  intro s
  let o := ∑ j : J, (b.lab j.val).offset R (s.1 j).1 (s.1 j).2
  have ho : (fun c => b.place (e (s, c))) = (b.lab i).place o := by
    funext c z
    have hc : cut (e (s, c)).2 = (c, s.1) := cut.apply_symm_apply _
    have hi : (e (s, c)).2 i = c := congrArg Prod.fst hc
    rw [place, Fintype.sum_eq_add_sum_subtype_ne _ i, Label.place, hi]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hj : (e (s, c)).2 j.val = s.1 j := congrFun (congrArg Prod.snd hc) j
    rw [hj]
  rw [ho]
  apply hslice
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
    Label.norm_offset_le _ hR (s.1 j).1.isLt.le (s.1 j).2.isLt.le)
public def bundle (W : b.I → Wires Plane) : Wires Plane where
  E := Σ i, (W i).E
  src p := (W p.1).src p.2
  dst p := (W p.1).dst p.2
  alphabet p := (W p.1).alphabet p.2
theorem bundle_cost (W : b.I → Wires Plane) :
    (b.bundle W).cost = ∑ i, (W i).cost := by
  exact Fintype.sum_sigma' (fun i e => dist ((W i).src e) ((W i).dst e) * bits ((W i).alphabet e))
theorem bundle_good (W : b.I → Wires Plane) (z : (b.bundle W).Index) :
    (b.bundle W).tensor ℂ z ≠ 0 ↔
      ∀ i, (W i).tensor ℂ (fun e => z ⟨i, e⟩) ≠ 0 := by
  constructor
  · intro h i
    apply tpi_ne_zero.mpr
    intro e
    exact tpi_ne_zero.mp h ⟨i,e⟩
  · intro h
    apply tpi_ne_zero.mpr
    rintro ⟨i,e⟩
    exact tpi_ne_zero.mp (h i) e
theorem combine [DecidableEq b.I] (W : b.I → Wires Plane) (R : ℕ) [NeZero R]
    {ε δ : ℝ} (hδε : Fintype.card b.I * δ ≤ ε)
    (h : ∀ i, (b.lab i).Extract (W i) δ (b.place (R := R)) (b.Copies R)) :
    Nonempty (Amplifier b.layout b.tensor b.Similar b.cost (b.bundle W) ε R) := by
  refine ⟨{
    U := b.Tiles R
    H := b.Copies R
    card := by simp [Tiles]
    place := b.place
    scale := b.scale
    route := ?_ }⟩
  unfold Label.Extract at h
  have hp := CanRoute.pi h
  have hc :
      (∑ i, ((W i).cost - (b.lab i).cost + δ) * Fintype.card (b.Copies R)) ≤
      ((b.bundle W).cost - b.cost + ε) * Fintype.card (b.Copies R) := by
    rw [bundle_cost, cost, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  let e := Equiv.piComm fun (_ : b.Tiles R) i => (b.lab i).Index
  apply (hp.mono hc).reindex e (fun z i h j => z h ⟨i, j⟩)
  · exact fun _ _ _ hx i u _ he => hx u _ he i
  · exact fun _ _ _ hz i h j => hz h ⟨i, j⟩
  · intro x
    simp only [tensor_ne_zero]
    exact forall_comm
  · intro x y hx i u
    exact (b.tensor_ne_zero (x u - y u)).mp (hx u) i
  · intro z
    simp only [bundle_good]
    exact forall_comm
theorem amplifies_of_hasGrid (h : ∀ t : Label, t.HasGrid) :
    Amplifies b.layout b.tensor b.Similar b.cost := by
  classical
  intro ε hε
  let δ := ε / (Fintype.card b.I + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : Fintype.card b.I * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]
  choose W hW using fun i => b.packed_label i (h _) hδ
  refine ⟨b.bundle W, ?_⟩
  filter_upwards [eventually_all.mpr hW, eventually_gt_atTop 0] with R hh hR
  have : NeZero R := ⟨hR.ne'⟩
  exact b.combine W R hδε hh
end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Grid ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
variable {R : ℕ}
public inductive Leg
  | a | b | c
public inductive Side
  | h | v | d
public inductive Tag
  | h | v | upper | lower
  deriving DecidableEq
public instance : Fintype Tag where
  elems := {.h, .v, .upper, .lower}
  complete x := by cases x <;> decide
public abbrev Point := ℕ × ℕ
public def shift (p : Point) : Point := (p.1, p.2 + 1)
public def up (c : Cell R) : Leg → Point
  | .a => (c.1.val, c.2.val + 1)
  | .b => (c.1.val + 1, c.2.val + 1)
  | .c => (c.1.val + 1, c.2.val + 2)
public def neighbor (c : Cell R) : Side → Cell (R+1)
  | .h => (c.1.castSucc, c.2.castSucc)
  | .v => (c.1.succ, c.2.succ)
  | .d => (c.1.castSucc, c.2.succ)
public abbrev Down (R : ℕ) := { d : Cell (R+1) // ∃ c s, neighbor c s = d }
public def opp (c : Cell R) (s : Side) : Down R := ⟨_, c, s, rfl⟩
public def down (d : Down R) : Leg → Point
  | .a => (d.val.1.val, d.val.2.val)
  | .b => (d.val.1.val, d.val.2.val + 1)
  | .c => (d.val.1.val + 1, d.val.2.val + 1)
public def Side.pos : Side → Bool → Leg
  | .h => fun b => if b then .b else .a
  | .v => fun b => if b then .c else .b
  | .d => fun b => if b then .c else .a
public def Side.neg : Side → Bool → Leg
  | .h => fun b => if b then .c else .b
  | .v => fun b => if b then .b else .a
  | .d => fun b => if b then .c else .a
theorem edge (c : Cell R) (s : Side) (b : Bool) :
    up c (s.pos b) = down (opp c s) (s.neg b) := by
  cases s <;> cases b <;> rfl
public def Tag.side : Tag → Side
  | .h => .h
  | .v => .v
  | .upper | .lower => .d
public abbrev Line (R : ℕ) := Fin R × Tag
namespace Line
public def side (p : Line R) := p.2.side
public def len : Line R → ℕ
  | (_, .h) | (_, .v) => R
  | (k, .upper) => R - k.val
  | (k, .lower) => k.val
public def coord : Line R → ℕ → Point
  | (k, .h), n => (n, k.val)
  | (k, .v), n => (k.val + 1, n)
  | (k, .upper), n => (n, k.val + n)
  | (k, .lower), n => (R - k.val + n, n)
theorem bounds (p : Line R) {n : ℕ} (hn : n ≤ p.len) :
    (p.coord n).1 ≤ R ∧ (p.coord n).2 ≤ R := by
  rcases p with ⟨k, _|_|_|_⟩ <;> simp only [len, coord] at * <;> omega
public def cell : (p : Line R) → Fin p.len → Cell R
  | (k, .h), i => (i, k)
  | (k, .v), i => (k, i)
  | (k, .upper), i =>
      have : i.val < R - k.val := i.isLt
      (⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩)
  | (k, .lower), i =>
      have : i.val < k.val := i.isLt
      (⟨R - k.val + i.val, by omega⟩, ⟨i.val, by omega⟩)
public def endpoint {n : ℕ} (i : Fin n) : Bool → Fin (n + 1)
  | false => i.castSucc
  | true => i.succ
theorem step (p : Line R) (i : Fin p.len) (b : Bool) :
    shift (p.coord (endpoint i b)) = up (p.cell i) (p.side.pos b) := by
  rcases p with ⟨k, _|_|_|_⟩ <;> cases b <;> rfl
theorem cover (c : Cell R) (s : Side) :
    ∃ (p : Line R) (i : Fin p.len), p.cell i = c ∧ p.side = s := by
  rcases c with ⟨a, b⟩
  cases s with
  | h => exact ⟨(b, .h), a, rfl, rfl⟩
  | v => exact ⟨(a, .v), b, rfl, rfl⟩
  | d =>
    by_cases h : a.val ≤ b.val
    · let k : Fin R := ⟨b.val - a.val, by omega⟩
      refine ⟨(k, .upper), ⟨a.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
    · let k : Fin R := ⟨R + b.val - a.val, by omega⟩
      refine ⟨(k, .lower), ⟨b.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
public def idx : Line R → ℕ
  | (k, .h) | (k, .v) | (k, .lower) => k.val
  | (k, .upper) => R + k.val
theorem key_injective : Function.Injective (fun p : Line R => (p.side, p.idx)) := by
  rintro ⟨k, _|_|_|_⟩ ⟨j, _|_|_|_⟩ <;>
    simp [side, idx, Tag.side] <;> omega
end Line
public def intercept (c : Cell R) : Side → ℕ
  | .h => c.2.val
  | .v => c.1.val
  | .d => R + c.2.val - c.1.val
theorem Line.intercept_cell (p : Line R) (i : Fin p.len) :
    intercept (p.cell i) p.side = p.idx := by
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp [cell, side, Tag.side, intercept, idx] <;> omega
variable {A : Type}
public def origin [NeZero R] : Cell R := (0, 0)
theorem integrate [NeZero R] [AddCommGroup A] (w : Line R → A) :
    ∃ (u : Cell R → A) (v : Down R → A), u origin = 0 ∧
      ∀ (p : Line R) (i : Fin p.len),
        u (p.cell i) - v (opp (p.cell i) p.side) = w p := by
  let f := Function.extend (fun p : Line R => (p.side, p.idx)) w (fun _ => 0)
  let F (s : Side) (n : ℕ) := ∑ i ∈ Finset.range n, f (s, i)
  have shiftF (s n) : F s (n + 1) = F s n + f (s, n) :=
    Finset.sum_range_succ _ _
  let u (c : Cell R) :=
    F .h (c.2.val + 1) - F .v c.1.val - F .d (intercept c .d)
  let v (d : Down R) :=
    F .h d.val.2.val - F .v d.val.1.val -
      F .d (R + d.val.2.val - d.val.1.val)
  have huv (c : Cell R) (s : Side) :
      u c - v (opp c s) = f (s, intercept c s) := by
    cases s <;> simp only [u, v, opp, neighbor, intercept, Fin.val_castSucc, Fin.val_succ]
    · rw [shiftF]
      abel
    · rw [shiftF .v, ← add_assoc R, Nat.add_sub_add_right]
      abel
    · rw [show R + (c.2.val + 1) - c.1.val = R + c.2.val - c.1.val + 1 by omega, shiftF .d]
      abel
  refine ⟨fun c => u c - u origin, fun d => v d - u origin, sub_self _, ?_⟩
  intro p i
  rw [sub_sub_sub_cancel_right, huv, Line.intercept_cell]
  exact Line.key_injective.extend_apply ..
theorem rigid [NeZero R] (u : Cell R → A) (v : Down R → A)
    (he : ∀ (p : Line R) (i : Fin p.len),
      u (p.cell i) = v (opp (p.cell i) p.side)) :
    (∀ c, u c = u origin) ∧ (∀ d, v d = u origin) := by
  have h (c s) : u c = v (opp c s) := by
    obtain ⟨p, i, rfl, rfl⟩ := Line.cover c s
    exact he p i
  suffices hu : ∀ c, u c = u origin by
    refine ⟨hu, ?_⟩
    rintro ⟨d, c, s, rfl⟩
    exact (h c s).symm.trans (hu c)
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    rintro ⟨i, j⟩
    induction i using Fin.induction with
    | succ i ih =>
      rw [← ih, h _ .d, h (_, _) .v]
      rfl
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        rw [← ih, h _ .h, h (_, _) .d]
        rfl
public abbrev Tri (A : Type) := A × A × A
public def Leg.read : Leg → Tri A → A
  | .a => Prod.fst
  | .b => fun t => t.2.1
  | .c => fun t => t.2.2
public def diag (x : A) : Tri A := (x, x, x)
theorem read_diag (l : Leg) (x : A) : l.read (diag x) = x := by cases l <;> rfl
theorem Leg.read_sub [Sub A] (l : Leg) (x y : Tri A) :
    l.read (x - y) = l.read x - l.read y := by cases l <;> rfl
public def Diagonal (t : Tri A) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2
theorem Diagonal.diag_fst {t : Tri A} (h : Diagonal t) : diag t.1 = t :=
  Prod.ext rfl (Prod.ext h.1 h.2)
theorem Diagonal.read {t : Tri A} (h : Diagonal t) (l : Leg) :
    l.read t = t.1 :=
  (congrArg l.read h.diag_fst).symm.trans (read_diag l _)
theorem Diagonal.sub [Sub A] {t t' : Tri A} (h : Diagonal t) (h' : Diagonal t') :
    Diagonal (t - t') :=
  ⟨congrArg₂ _ h.1 h'.1, congrArg₂ _ h.2 h'.2⟩
public abbrev Input (R : ℕ) (A : Type) := Cell R → Tri A
public abbrev Output (R : ℕ) (A : Type) := Fin R → Tag → A × A
public abbrev Aux (R : ℕ) (A : Type) :=
  (Down R → Tri A) × (∀ p : Line R, Fin (p.len + 1) → A)
public def Ideal (x : Input R A) : Prop := ∀ c, Diagonal (x c)
public def Paired (z : Output R A) : Prop := ∀ k t, (z k t).1 = (z k t).2
variable [AddCommGroup A] [NeZero R]
public def Match (x : Input R A) (a : Aux R A) (p : Line R) (i : Fin p.len) (b : Bool) :
    Prop :=
  a.2 p (Line.endpoint i b) =
    (p.side.pos b).read (x (p.cell i)) -
      (p.side.neg b).read (a.1 (opp (p.cell i) p.side))
public def Valid (x : Input R A) (z : Output R A) (a : Aux R A) : Prop :=
  ((x origin).1 = 0 ∧ ∀ p i b, Match x a p i b) ∧
  (∀ d, Diagonal (a.1 d)) ∧
  ∀ p : Line R, (z p.1 p.2).1 = a.2 p 0 ∧ (z p.1 p.2).2 = a.2 p (Fin.last _)
namespace Valid
variable {x x' : Input R A} {z z' : Output R A} {a a' : Aux R A}
theorem sub (h : Valid x z a) (h' : Valid x' z' a') :
    Valid (x - x') (z - z') (a - a') := by
  refine ⟨⟨?_, ?_⟩, fun d => (h.2.1 d).sub (h'.2.1 d), fun p =>
    ⟨congrArg₂ _ (h.2.2 p).1 (h'.2.2 p).1, congrArg₂ _ (h.2.2 p).2 (h'.2.2 p).2⟩⟩
  · exact sub_eq_zero.mpr (h.1.1.trans h'.1.1.symm)
  · intro p i b
    have m := h.1.2 p i b
    have m' := h'.1.2 p i b
    unfold Match at *
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Leg.read_sub, m, m']
    abel
theorem step (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (i : Fin p.len) (b : Bool) :
    a.2 p (Line.endpoint i b) =
      (x (p.cell i)).1 - (a.1 (opp (p.cell i) p.side)).1 := by
  have m := h.1.2 p i b
  rw [Match, (hx _).read, (h.2.1 _).read] at m
  exact m
theorem signal (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (j : Fin (p.len + 1)) :
    a.2 p j = (z p.1 p.2).1 :=
  Fin.induction (h.2.2 p).1.symm
    (fun i ih => (h.step hx p i true).trans ((h.step hx p i false).symm.trans ih))
    j
theorem sound (h : Valid x z a) (hx : Ideal x) : Paired z :=
  fun k t => ((h.2.2 (k, t)).2.trans (h.signal hx _ _)).symm
theorem ker (h : Valid x 0 a) (hx : Ideal x) : x = 0 ∧ a = 0 := by
  obtain ⟨hu, hv⟩ := rigid (fun c => (x c).1) (fun d => (a.1 d).1) fun p i =>
    sub_eq_zero.mp ((h.step hx p i false).symm.trans (h.signal hx p _))
  refine ⟨?_, Prod.ext ?_ (funext fun p => funext fun j => h.signal hx p j)⟩
  · funext c
    rw [← (hx c).diag_fst, hu, h.1.1]
    rfl
  · funext d
    rw [← (h.2.1 d).diag_fst, hv, h.1.1]
    rfl
theorem complete (hz : Paired z) : ∃ x a, Ideal x ∧ Valid x z a := by
  let w (p : Line R) := (z p.1 p.2).1
  obtain ⟨u, v, hpin, huv⟩ := integrate w
  refine ⟨fun c => diag (u c), (fun d => diag (v d), fun p _ => w p),
    (fun _ => ⟨rfl, rfl⟩), ⟨hpin, ?_⟩, (fun _ => ⟨rfl, rfl⟩),
    fun p => ⟨rfl, (hz p.1 p.2).symm⟩⟩
  intro p i b
  simp only [Match, read_diag, huv]
end Valid
end OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.TargetPrice ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
theorem IsTarget.tp {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
    (h : IsTarget L Y w) : TP L Y w := by
  induction h with
  | wire => exact tp_wire _ _ _
  | triple => exact tp_triple _ _ _ _
  | prod h₁ h₂ i₁ i₂ =>
    have := h₁.finite
    have := h₂.finite
    exact i₁.tmul i₂
  | pi h ih =>
    have := fun i => (h i).finite
    exact TP.tpi ih
  | reindex h e he hU ih =>
    have := h.finite
    exact (ih.pull (f := e) (fun _ _ _ => (he ..).mp)).congr fun _ => (hU _).symm
end OAI.NumberTheory.Transcendence.Tensor
end

namespace OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing

def H2 : Prop :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing →
    OAI.NumberTheory.Transcendence.Tensor.RobustPrice ∧
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry

def H3 : Prop :=
  OAI.NumberTheory.Transcendence.Tensor.RobustPrice →
    OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry →
    OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws

def H4 : Prop :=
  OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws →
    OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.HeightObstruction

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 :=
  fun h1 h2 h3 h4 =>
    let ⟨hR, hG⟩ := h2 h1
    h4 (h3 hR hG)

end OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
