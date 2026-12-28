import OMAReductions.R_wp_szpiro_s_conjecture_R2_H1_R1
import Mathlib

/-!
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC
-- Credit: OpenAI (openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0)
Adapted under Apache License 2.0 into a shallow 4-ary reduction tree (4 levels below H1).
-/

-- === MOD: OAI.LinearAlgebra.Determinant.Jacobi ===
section
namespace OAI.LinearAlgebra.Determinant
variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]
variable [Algebra S R] (D : Derivation S R R)
private lemma derive_prod {J : Type*} [DecidableEq J] (s : Finset J) (x : J → R) :
    D (∏ i ∈ s, x i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (x i) else x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert hi, Finset.prod_insert hi, if_pos rfl, add_comm, Finset.mul_sum]
    congr 1
    · rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => (if_neg (by rintro rfl; contradiction)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hi, if_neg (by rintro rfl; contradiction)]
lemma jacobi (A : Matrix I I R) :
    D A.det = (A.adjugate * A.map D).trace := by
  change _ = ∑ i, A.adjugate.mulVec (fun j => D (A j i)) i
  simp_rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply,
    Matrix.updateCol_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derive_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  split <;> simp_all
end OAI.LinearAlgebra.Determinant
end

-- === MOD: OAI.NumberTheory.ABC.Basic ===
section
section
namespace OAI.NumberTheory.ABC
public def radical (n : ℕ) : ℕ := n.primeFactors.prod id
public def Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.ABC.Count.Statement ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} {R : Type*} [CommRing R]
public def xWt (p : ℕ) (i : Fin 2 × Fin s) : ℝ :=
  if i.1 = 0 then wt p i else 0
public def xBase [NeZero s] (i : Fin 2 × Fin s) : ℝ :=
  if i = (0, 0) then 1 else 0
variable [Fact p.Prime]
public def pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) :
    WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval <| (c.map (W.map C)).mulVec wx
variable (p)
public def powX (e : ℕ) : WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval (p := p) ![wx 0 ^ e, wx 1]
public def Strong [NeZero s] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4) * D) f ∧ ∀ e : ℕ, 0 < e →
    Low xBase ((((e : ℝ) - 1)/2 - ε * e) * D) (powX p e f)
public def AuxBound : Prop :=
  ∀ {p s T : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K] [CharP K p]
    {ι : Type} [Fintype ι] {ε D : ℝ}, D = T * (p:ℝ)^(s-1) →
    12 + 8 * (Fintype.card ι : ℝ) ≤ ε * Real.log s → 2 ≤ s → s^6 ≤ T →
    0 < ε → ε ≤ 1/100 →
    ∀ c : ι → Matrix (Fin 2) (Fin 2) (W p s K),
      ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Homog (wt p) D f ∧ ∀ i, Strong p ε D (pull (c i) f)
end OAI.NumberTheory.ABC.Count
end

-- === MOD: OAI.NumberTheory.ABC.Count.Tilt ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count.Tilt
open Finset
open Finsupp (weight single)
variable {σ : Type*}
lemma exists_slice (s : Finset σ) (f v : σ → ℝ) (hv : ∀ x ∈ s, 0 ≤ v x)
    (hs : 0 < ∑ x ∈ s, v x * f x) :
    ∃ a ∈ s, 0 < ∑ x ∈ s with v a ≤ v x, f x := by
  induction s using Finset.strongInductionOn generalizing v with | _ s ih =>
  obtain ⟨b, hb, hmin⟩ := exists_min_image s v <| nonempty_iff_ne_empty.mpr <| by
    rintro rfl; simp at hs
  by_cases h : 0 < ∑ x ∈ s, f x
  · exact ⟨b, hb, by rwa [filter_true_of_mem hmin]⟩
  let t := s.filter fun x => v b < v x
  have hts : t ⊂ s :=
    ⟨filter_subset .., fun h' => lt_irrefl _ <| (mem_filter.mp <| h' hb).2⟩
  have hpos : 0 < ∑ x ∈ t, (v x - v b) * f x := by
    rw [sum_subset hts.1]
    · simpa only [sub_mul, sum_sub_distrib, ← mul_sum] using
        sub_pos.mpr <| lt_of_le_of_lt
          (mul_nonpos_of_nonneg_of_nonpos (hv b hb) (not_lt.mp h)) hs
    · intro x hx hxt
      have hxb : v x = v b := le_antisymm
        (le_of_not_gt fun hl => hxt (mem_filter.mpr ⟨hx, hl⟩)) (hmin x hx)
      simp [hxb]
  obtain ⟨a, ha, ha'⟩ := ih t hts (fun x => v x - v b)
    (fun x hx => sub_nonneg.mpr (hmin x (hts.1 hx))) hpos
  simp only [sub_le_sub_iff_right] at ha'
  have hsli : s.filter (fun x => v a ≤ v x) = t.filter (fun x => v a ≤ v x) := by
    have := (mem_filter.mp ha).2
    ext; simp only [mem_filter, t]; grind
  exact ⟨a, hts.1 ha, by rwa [hsli]⟩
section
public def mass (energy : σ → ℝ) (R : ℝ) (x : σ →₀ ℕ) := Real.exp (-(weight energy x / R))
public def μ (R e : ℝ) := (Real.exp (e / R) - 1)⁻¹
public def center (t : Finset σ) (energy w : σ → ℝ) (R : ℝ) :=
  ∑ i ∈ t, μ R (energy i) * w i
public def varianceProxy (t : Finset σ) (energy w : σ → ℝ) (R : ℝ) :=
  ∑ i ∈ t, μ R (energy i) * (μ R (energy i) + 1) * w i ^ 2
end
variable {energy w : σ → ℝ} {R : ℝ}
theorem sublevel {box : Finset (σ →₀ ℕ)} {f : (σ →₀ ℕ) → ℝ} (hR : 0 < R)
    (h : 0 < ∑ x ∈ box, mass energy R x * f x) :
    ∃ L, 0 < ∑ x ∈ box with weight energy x ≤ L, f x := by
  obtain ⟨a, -, ha⟩ := exists_slice box f (mass energy R) (fun _ _ => (Real.exp_pos _).le) h
  exact ⟨weight energy a, by simpa only [mass, Real.exp_le_exp, neg_le_neg_iff,
    div_le_div_iff_of_pos_right hR] using ha⟩
lemma μ_pos {e : ℝ} (hR : 0 < R) (he : 0 < e) : 0 < μ R e :=
  inv_pos.mpr <| sub_pos.mpr <| Real.one_lt_exp_iff.mpr <| div_pos he hR
lemma one_add {e : ℝ} (hR : 0 < R) (he : 0 < e) :
    μ R e + 1 = μ R e * Real.exp (e / R) := by
  have h : 0 < Real.exp (e / R) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos he hR))
  unfold μ
  linear_combination - inv_mul_cancel₀ h.ne'
lemma μ_le {e : ℝ} (hR : 0 < R) (he : 0 < e) : μ R e ≤ R / e := by
  rw [← inv_div]
  exact inv_anti₀ (div_pos he hR) (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))
lemma le_μ {e : ℝ} (hR : 0 < R) (he : 0 < e) : R / e ≤ μ R e + 1 := by
  have hpos := μ_pos hR he
  rw [← inv_div, inv_le_iff_one_le_mul₀' (div_pos he hR)]
  have hr : (μ R e + 1) * Real.exp (-(e / R)) = μ R e := by
    rw [one_add hR he, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (μ R e + 1) * Real.add_one_le_exp (-(e / R)) + hr
lemma μ_var_le {e : ℝ} (hR : 0 < R) (he : 0 < e) :
    μ R e * (μ R e + 1) ≤ 3 * (R / e) ^ 2 := by
  have he' := div_pos he hR
  have h : μ R e ≤ ((e / R) ^ 2 / 2)⁻¹ :=
    inv_anti₀ (by positivity) <| by
      linear_combination Real.quadratic_le_exp_of_nonneg he'.le + he'.le
  rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_div] at h
  linear_combination h + pow_le_pow_left₀ (μ_pos hR he).le (μ_le hR he) 2
lemma mass_step {i : σ} (x : σ →₀ ℕ) (hR : 0 < R) (he : 0 < energy i) :
    mass energy R (x + single i 1) * (μ R (energy i) + 1)
      = mass energy R x * μ R (energy i) := by
  rw [one_add hR he, mul_left_comm, mul_comm _ (μ R (energy i))]
  simp [mass, ← Real.exp_add, Finsupp.weight_single, add_div]
variable [DecidableEq σ] {N : σ →₀ ℕ}
lemma flux (i : σ) (g : (σ →₀ ℕ) → ℝ)
    (h0 : ∀ x, x i = 0 → g x = 0) (h1 : ∀ x, N i < x i → 0 ≤ g x) :
    ∑ x ∈ Iic N, g x ≤ ∑ x ∈ Iic N, g (x + single i 1) := by
  calc ∑ x ∈ Iic N, g x
    _ = ∑ x ∈ Iic N with x i ≠ 0, g x :=
      (sum_subset (filter_subset ..) fun x hx hx' => h0 x
        (not_ne_iff.mp fun h => hx' (mem_filter.mpr ⟨hx, h⟩))).symm
    _ = ∑ x ∈ Iic N with x + single i 1 ≤ N, g (x + single i 1) := by
      refine sum_bij' (fun x _ => x - single i 1) (fun x _ => x + single i 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx, hix⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (tsub_le_self.trans (mem_Iic.mp hx)),
          by simpa [Finsupp.sub_add_single_one_cancel hix] using hx⟩
      · intro x hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (mem_filter.mp hx).2, by simp⟩
      · exact fun x hx => Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2
      · exact fun x _ => add_tsub_cancel_right x _
      · exact fun x hx => congrArg g (Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x hx hx' =>
        h1 _ <| lt_of_not_ge fun hi => hx' <| mem_filter.mpr ⟨hx, fun j => ?_⟩
      by_cases h : i = j
      · subst j; exact hi
      · simpa [h] using mem_Iic.mp hx j
lemma stein_at {i : σ} (hR : 0 < R) (he : 0 < energy i)
    (f : (σ →₀ ℕ) → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hadd : ∀ x, f (x + single i 1) = f x + d)
    (htop : ∀ x : σ →₀ ℕ, N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N, mass energy R x *
      (((x i : ℝ) - μ R (energy i)) * f x - d * μ R (energy i) * (μ R (energy i) + 1)) ≤ 0 := by
  set m := μ R (energy i)
  have hm : 0 < m := μ_pos hR he
  let g (x : σ →₀ ℕ) := (mass energy R x * (m + 1)) * x i * (f x + d * m)
  have hg : ∑ x ∈ Iic N, (g x - g (x + single i 1)) ≤ 0 := by
    rw [sum_sub_distrib, sub_nonpos]
    refine flux i g (fun x hx => by simp [g, hx]) ?_
    intro x hx
    have := htop x hx
    unfold g mass
    positivity
  refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) hg
  dsimp only [g, m]
  rw [hadd, mass_step x hR he, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.cast_add, Nat.cast_one]
  ring
variable {t : Finset σ}
variable (hN : N.support ⊆ t) (hR : 0 < R) (he : ∀ i ∈ t, 0 < energy i) (hw : ∀ i, 0 ≤ w i)
include hN hR he hw
lemma stein (f : (σ →₀ ℕ) → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hadd : ∀ i x, f (x + single i 1) = f x + d * w i)
    (htop : ∀ i ∈ t, 0 < w i → ∀ x : σ →₀ ℕ, N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N, mass energy R x *
      ((weight w x - center t energy w R) * f x - d * varianceProxy t energy w R) ≤ 0 := by
  let I x i := mass energy R x *
      (((x i : ℝ) - μ R (energy i)) * f x - d * w i * μ R (energy i) * (μ R (energy i) + 1))
  suffices ∑ x ∈ Iic N, ∑ i ∈ t, w i * I x i ≤ 0 by
    refine le_of_eq_of_le (sum_congr rfl fun x hx => ?_) this
    have hxt := (Finsupp.support_mono (mem_Iic.mp hx)).trans hN
    have hxw : weight w x = ∑ i ∈ t, (x i : ℝ) * w i := by
      simp [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ hxt]
    unfold center varianceProxy I
    rw [hxw, ← sum_sub_distrib, sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intros; ring
  rw [sum_comm]
  apply sum_nonpos
  intro i hi
  rw [← mul_sum]
  rcases (hw i).eq_or_lt with h | h
  · simp [← h]
  exact mul_nonpos_of_nonneg_of_nonpos h.le (stein_at hR (he i hi) f
    (mul_nonneg hd h.le) (hadd i) (htop i hi h))
theorem mean :
    ∑ x ∈ Iic N, mass energy R x * (weight w x - center t energy w R) ≤ 0 := by
  simpa using stein hN hR he hw (fun _ => 1) (le_refl 0) (by simp) (by simp)
theorem variance (hbox : ∀ i ∈ t, 0 < w i → center t energy w R ≤ N i * w i) :
    ∑ x ∈ Iic N, mass energy R x *
      ((weight w x - center t energy w R) ^ 2 - varianceProxy t energy w R) ≤ 0 := by
  have htop (i) (hi : i ∈ t) (hw' : 0 < w i) (x : σ →₀ ℕ) (hx : N i < x i) :
      0 ≤ weight w x - center t energy w R := by
    rw [Finsupp.weight_apply, sub_nonneg]
    refine (hbox i hi hw').trans ?_
    simp only [Finsupp.sum, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hx.le) hw'.le) (single_le_sum (f := fun j => (x j : ℝ) * w j) (a := i) ?_ ?_)
    · exact fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)
    · exact Finsupp.mem_support_iff.mpr (by omega)
  simpa only [one_mul, pow_two] using stein hN hR he hw
    (fun x => weight w x - center t energy w R) zero_le_one
    (by simp [Finsupp.weight_single]; intros; ring) htop
end OAI.NumberTheory.ABC.Count.Tilt
end

-- === MOD: OAI.NumberTheory.ABC.Count.Concentration ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Tilt Finset
open Finsupp (weight)
section
public abbrev Slot (s : ℕ) := Fin 2 × Fin s
public abbrev Exps (s : ℕ) := Slot s →₀ ℕ
public def box (s D : ℕ) : Exps s :=
  Finsupp.equivFunOnFinite.symm fun i => if i.2.val = 0 then 0 else s * D
public def grid (p s D : ℕ) (L : ℝ) : Finset (Exps s) :=
  (Iic (box s D)).filter fun m => weight (energy p) m ≤ L
lemma box_apply {s D : ℕ} (i : Slot s) :
    box s D i = if i.2.val = 0 then 0 else s * D := rfl
public structure Budget (p s D : ℕ) (ε K L M : ℝ) : Prop where
  big : 100 ≤ ε * D
  cutoff : L ≤ s * (D:ℝ)
  slack : (1/2 - ε/8) * D ≤ M
  half : M ≤ D / 2
  gain : 0 < ∑ x ∈ grid p s D L,
    (ε * D * (D - weight (wt p) x) - K * (16 * (weight (xWt p) x - M)^2))
end
public def slots (s : ℕ) := univ.filter fun i : Fin s => 0 < i.val
public def both (s : ℕ) : Finset (Slot s) := univ ×ˢ slots s
variable {s p D : ℕ} {ε R K : ℝ}
lemma slot_pos {j : Fin s} (hj : j ∈ slots s) : 0 < (j.val : ℝ) :=
  Nat.cast_pos.mpr (mem_filter.mp hj).2
lemma mem_both {i : Slot s} : i ∈ both s ↔ 0 < i.2.val := by
  simp [both, slots]
lemma support_box : (box s D).support ⊆ both s := by
  intro i hi
  rw [mem_both, Nat.pos_iff_ne_zero]
  intro he
  exact Finsupp.mem_support_iff.mp hi (by simp [box_apply, he])
lemma wt_one_le (hp : 0 < p) (i : Slot s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr hp)
lemma wt_nonneg (i : Slot s) : 0 ≤ wt p i := by
  unfold wt
  positivity
lemma xWt_nonneg (i : Slot s) : 0 ≤ xWt p i :=
  ite_nonneg (wt_nonneg i) le_rfl
lemma energy_pos (hp : 0 < p) (i : Slot s) (hi : i ∈ both s) : 0 < energy p i :=
  mul_pos (Nat.cast_pos.mpr (mem_both.mp hi)) (lt_of_lt_of_le zero_lt_one (wt_one_le hp i))
lemma weight_energy_le (x : Exps s) :
    weight (energy p) x ≤ s * weight (wt p) x := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, energy]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (s:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.2.isLt.le) (wt_nonneg i)) (Nat.cast_nonneg _)
public def H (s : ℕ) := ∑ j ∈ slots s, (j.val : ℝ)⁻¹
lemma sum_slots (s : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ slots s, f j.val = ∑ j ∈ Ioo 0 s, f j := by
  refine sum_bij' (fun j _ => j.val) (fun j hj => ⟨j, (mem_Ioo.mp hj).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_Ioo.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_Ioo.mp hj).1⟩
  all_goals intros; rfl
lemma log_le_H (hs : 2 ≤ s) : Real.log s ≤ H s := by
  have h := log_add_one_le_harmonic (s-1)
  have hset : Icc 1 (s-1) = Ioo 0 s := by
    ext
    rw [mem_Icc, mem_Ioo]
    omega
  rw [harmonic_eq_sum_Icc, Nat.sub_add_cancel (by omega), hset] at h
  push_cast at h
  simpa only [H, sum_slots s (fun j => (j:ℝ)⁻¹)] using h
lemma squares_le (s : ℕ) : ∑ j ∈ slots s, ((j.val:ℝ)^2)⁻¹ ≤ 2 := by
  rw [sum_slots s (fun j => ((j:ℝ)^2)⁻¹)]
  simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 s)
lemma center_X :
    center (both s) (energy p) (xWt p) R =
      ∑ j ∈ slots s, μ R (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val := by
  simp [center, both, sum_product, xWt, energy, wt]
lemma center_twice :
    center (both s) (energy p) (wt p) R = 2 * center (both s) (energy p) (xWt p) R := by
  rw [center_X]
  simp [center, both, sum_product, energy, wt, two_mul]
lemma center_upper (hp : 0 < p) (hR : 0 < R) :
    center (both s) (energy p) (xWt p) R ≤ R * H s := by
  rw [center_X, H, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ R / (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (μ_le hR (mul_pos (slot_pos hj) hw)) hw.le
    _ = _ := by rw [← div_div, div_mul_cancel₀ _ hw.ne', div_eq_mul_inv]
lemma center_lower (hp : 0 < p) (hR : 0 < R) :
    R * H s ≤ center (both s) (energy p) (xWt p) R + s * (p:ℝ)^(s-1) := by
  rw [center_X, H, mul_sum]
  have hcard : ((slots s).card:ℝ) ≤ s := by
    exact_mod_cast (card_le_univ (slots s)).trans_eq (Fintype.card_fin _)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hcard (by positivity)))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ = R / (j.val * (p:ℝ)^j.val) * (p:ℝ)^j.val :=
      by rw [← div_div, div_mul_cancel₀ _ hw.ne', div_eq_mul_inv]
    _ ≤ (μ R (j.val * (p:ℝ)^j.val) + 1) * (p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (le_μ hR (mul_pos (slot_pos hj) hw)) hw.le
    _ ≤ _ := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (pow_le_pow_right₀ (Nat.one_le_cast.mpr hp) (by omega))
lemma variance_upper (hp : 0 < p) (hR : 0 < R) :
    varianceProxy (both s) (energy p) (xWt p) R ≤ 6 * R^2 := by
  rw [varianceProxy, both, sum_product, Fin.sum_univ_two]
  simp only [xWt, energy, wt, ite_true, Fin.isValue, one_ne_zero, ite_false,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sum_const_zero, add_zero]
  rw [show 6 * R^2 = 3 * R^2 * 2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (squares_le s) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw : 0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ 3 * (R / (j.val * (p:ℝ)^j.val))^2 * ((p:ℝ)^j.val)^2 :=
      mul_le_mul_of_nonneg_right (μ_var_le hR (mul_pos (slot_pos hj) hw)) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, ← div_div, div_mul_cancel₀ _ hw.ne']; ring
lemma of_temperature {M : ℝ} (hp : 0 < p) (hs : 2 ≤ s) (hR : 0 < R) (_hε : 0 < ε) (hK : 0 ≤ K)
    (hbig : 100 ≤ ε * D)
    (hM : M = center (both s) (energy p) (xWt p) R)
    (hlo : (1/2 - ε/8) * D ≤ M)
    (hhi : M ≤ D / 2)
    (hmargin : K * (16 * varianceProxy (both s) (energy p) (xWt p) R)
      < ε * D * (D - 2*M)) :
    ∃ L, Budget p s D ε K L M := by
  let V := varianceProxy (both s) (energy p) (xWt p) R
  change K * (16 * V) < _ at hmargin
  have hb (i : Slot s) (hi : i ∈ both s) (hp' : 0 < xWt p i) :
      center (both s) (energy p) (xWt p) R ≤ box s D i * xWt p i := by
    have hwi : 1 ≤ xWt p i := by
      unfold xWt at *
      split
      · exact wt_one_le hp i
      · rename_i hne; simp [hne] at hp'
    rw [← hM, box_apply, if_neg (mem_both.mp hi).ne', Nat.cast_mul]
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from by omega)
    calc
      M ≤ D := hhi.trans (half_le_self (by positivity))
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) hs').trans
        (le_mul_of_one_le_right (by positivity) hwi)
  have hm := Tilt.mean (support_box (D:=D)) hR (energy_pos hp)
    (wt_nonneg (p:=p) (s:=s))
  rw [center_twice, ← hM] at hm
  have hv := Tilt.variance support_box hR (energy_pos hp) xWt_nonneg hb
  rw [← hM] at hv
  change ∑ x ∈ _, _ * (_ - V) ≤ _ at hv
  let g (x : Exps s) :=
    ε * D * (D - weight (wt p) x) - K * (16 * (weight (xWt p) x - M)^2)
  have hg : 0 < ∑ x ∈ Iic (box s D), mass (energy p) R x * g x := by
    have herr := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ε * D) hm)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ K * 16) hv)
    apply lt_of_le_of_lt (neg_nonneg.mpr herr)
    rw [neg_lt_iff_pos_add]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_pos ?_ ⟨_, mem_Iic.mpr le_rfl⟩
    intro x hx
    have hmx : 0 < mass (energy p) R x := Real.exp_pos _
    dsimp only [g]
    linear_combination mass (energy p) R x * hmargin
  obtain ⟨L, hL⟩ := Tilt.sublevel hR hg
  refine ⟨min L (s * (D:ℝ)), ⟨hbig, min_le_right .., hlo, hhi, ?_⟩⟩
  apply hL.trans_le
  change ∑ x ∈ grid p s D L, g x ≤ ∑ x ∈ grid p s D _, g x
  have hsub : grid p s D (min L (s * (D : ℝ))) ⊆ grid p s D L := fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, (le_min_iff.mp (mem_filter.mp hx).2).1⟩
  rw [← Finset.sum_sdiff hsub]
  have hnp : ∑ x ∈ grid p s D L \ grid p s D (min L (s * (D : ℝ))), g x ≤ 0 :=
    Finset.sum_nonpos fun x hx => by
      have ⟨hxt, hnot⟩ := Finset.mem_sdiff.mp hx
      have hdeg : D < weight (wt p) x := lt_of_not_ge fun hw => hnot (mem_filter.mpr
        ⟨(mem_filter.mp hxt).1, le_min (mem_filter.mp hxt).2 ((weight_energy_le x).trans
          (mul_le_mul_of_nonneg_left hw (by positivity)))⟩)
      exact sub_nonpos.mpr <| le_trans
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdeg.le))
        (by positivity)
  linarith
theorem exists_budget (hp : 0 < p) (hs : 2 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K)
    (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ L M, Budget p s D ε K L M := by
  have hs' : 1 < (s : ℝ) := by exact_mod_cast hs
  have hp' : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hD)
  have hround : 1000 * (s * (p:ℝ)^(s-1)) ≤ ε * D := by
    have hmin : 1000 ≤ ε * s := by
      have hl := Real.log_pos hs'
      have h := Real.quadratic_le_exp_of_nonneg hl.le
      rw [Real.exp_log (by positivity)] at h
      apply le_of_mul_le_mul_left _ hε
      linear_combination
        ε^2 * h + ε^2 * hl.le + sq_nonneg ε + hscale / 2 + 60 * hK + 1000 * hε'
    have hDr : (s:ℝ)^2 * (p:ℝ)^(s-1) ≤ (D:ℝ) := by exact_mod_cast hD
    linear_combination (s * (p:ℝ)^(s-1)) * hmin + ε * hDr
  have hbig : 100 ≤ ε * D :=
    (le_trans (by norm_num : (100:ℝ) ≤ 1000)
      (le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hs'.le
        (one_le_pow₀ hp')))).trans hround
  have hH : 0 < H s := (Real.log_pos hs').trans_le (log_le_H hs)
  let R := (1/2 - ε/10) * D / H s
  have hR : 0 < R := div_pos (mul_pos (by linarith only [hε']) hD') hH
  have hRH : R * H s = (1/2 - ε/10) * D := div_mul_cancel₀ _ hH.ne'
  let M := center (both s) (energy p) (xWt p) R
  have hMu : M ≤ (1/2 - ε/10) * D := hRH ▸ center_upper hp hR
  have hεD := mul_pos hε hD'
  have hlo : (1/2 - ε/8) * D ≤ M := by
    have hl : (1/2 - ε/10) * D ≤ M + s * (p:ℝ)^(s-1) := hRH ▸ center_lower hp hR
    linear_combination hl + hround / 1000 + 24 * hεD.le / 1000
  have hhi : M ≤ D / 2 := by linear_combination hMu + hεD.le / 10
  have hsmall : (ε * Real.log s) * R < ε * ((D : ℝ) / 2) := by
    calc
      _ ≤ ε * H s * R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_le_H hs) hε.le) hR.le
      _ = ε * ((1/2 - ε/10) * D) := by rw [mul_assoc, mul_comm _ R, hRH]
      _ < _ := mul_lt_mul_of_pos_left (by linear_combination hεD / 10) hε
  have hmargin : K * (16 * varianceProxy (both s) (energy p) (xWt p) R)
      < ε * D * (D - 2 * M) := by
    calc
      _ ≤ K * (16 * (6 * R^2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (variance_upper hp hR) (by norm_num)) hK'.le
      _ < _ := by
        have := Real.log_pos hs'
        have hsquare := pow_lt_pow_left₀ hsmall (by positivity) (by decide : 2 ≠ 0)
        linear_combination
          4 * R^2 * hscale / 5 + 4 * hsquare / 5 + 2 * (ε * D) * hMu
  obtain ⟨L, h⟩ := of_temperature hp hs hR hε hK'.le hbig rfl hlo hhi hmargin
  exact ⟨L, M, h⟩
end OAI.NumberTheory.ABC.Count
end

namespace OAI.ABC
end OAI.ABC

-- === MOD: OAI.NumberTheory.ABC.Count.Encoding ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt Finset
open Finsupp (weight single)
variable {s p : ℕ}
section
public def powWt (p e : ℕ) (i : Slot s) : ℝ := if i.1 = 0 then wt p i else e * wt p i
public def target (ε D : ℝ) := (1/2 - ε/4) * D
public def charge (ε D : ℝ) (e : ℕ) := (((e:ℝ) - 1)/2 - ε * e) * D
public def Input (p : ℕ) (D L : ℝ) (m : Exps s) : Prop :=
  weight (wt p) m = D ∧ weight (energy p) m ≤ L
public structure Violation [NeZero s] (p : ℕ) (ε D L : ℝ) (e : ℕ) (m : Exps s) : Prop where
  pos : 0 < e
  exactWeight : weight (powWt p e) m = e * D
  energy_le : weight (energy p) m ≤ L
  issue :
    if e = 1 then weight (xWt p) m < target ε D
    else e * target ε D ≤ weight (xWt p) m ∧ (m (0, 0) : ℝ) < charge ε D e
end
variable [NeZero s]
public def tailPart (m : Exps s) := m.filter fun i => i.2 ≠ 0
public def extendTerm (x : Exps s) (i j : ℕ) : Exps s :=
  x + single (0, 0) i + single (1, 0) j
lemma reconstruct (m : Exps s) : extendTerm (tailPart m) (m (0, 0)) (m (1, 0)) = m := by
  ext ⟨i, j⟩
  by_cases hj : j = 0
  · subst j
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      simp [extendTerm, tailPart]
  simp [extendTerm, tailPart, hj]
lemma extend_energy (x : Exps s) (i j : ℕ) :
    weight (energy p) (extendTerm x i j) = weight (energy p) x := by
  simp [extendTerm, Finsupp.weight_single, energy]
lemma weight_x (m : Exps s) :
    weight (xWt p) m = weight (xWt p) (tailPart m) + (m (0, 0):ℝ) := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm, Finsupp.weight_single, xWt, wt]
lemma weight_pow (m : Exps s) (e : ℕ) :
    weight (powWt p e) m =
      weight (powWt p e) (tailPart m) + m (0, 0) + (m (1, 0):ℝ) * e := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm, Finsupp.weight_single, powWt, wt]
variable {D : ℕ} {L ε M K : ℝ}
lemma no_base {x : Exps s} (hx : x ∈ grid p s D L) (i : Fin 2) : x (i, 0) = 0 := by
  have hxbox := mem_Iic.mp (mem_filter.mp hx).1
  simpa [box_apply] using hxbox (i, 0)
lemma recover {x : Exps s} (hx : x ∈ grid p s D L) (i j : ℕ) :
    tailPart (extendTerm x i j) = x ∧ extendTerm x i j (0, 0) = i := by
  constructor
  · ext ⟨a, b⟩
    by_cases hb : b = 0
    · subst b; simp [tailPart, no_base hx]
    simp [tailPart, extendTerm, hb]
  · simp [extendTerm, no_base hx]
lemma tail_in_grid (hp : 0 < p) (hb : Budget p s D ε K L M) {m : Exps s}
    (hm : weight (energy p) m ≤ L) :
    tailPart m ∈ grid p s D L := by
  have he : weight (energy p) (tailPart m) ≤ L := by
    rwa [← extend_energy (tailPart m) (m (0, 0)) (m (1, 0)), reconstruct]
  refine mem_filter.mpr ⟨mem_Iic.mpr (fun i => ?_), he⟩
  rw [box_apply]
  split
  · rename_i hi
    have hi' : i.2 = 0 := by simpa using hi
    simp [tailPart, hi']
  · rename_i hi
    suffices ((tailPart m) i : ℝ) ≤ s * D by exact_mod_cast this
    have hlow : 1 ≤ energy p i := one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi))
      (one_le_pow₀ (Nat.one_le_cast.mpr hp))
    have hcoord : ((tailPart m) i : ℝ) * energy p i ≤ weight (energy p) (tailPart m) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp only [nsmul_eq_mul]
        apply single_le_sum _ (mem_univ i)
        intro j _
        unfold energy wt
        positivity
      · simp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hlow).trans
      (hcoord.trans (he.trans hb.cutoff))
lemma inputs (p s D : ℕ) [NeZero s] (L : ℝ) :
    ∃ U : Finset (Exps s),
      (∀ m ∈ U, Input p D L m) ∧
      (∑ x ∈ grid p s D L, ((D:ℝ) - weight (wt p) x)) ≤ U.card := by
  let d (x : Exps s) := weight (fun i : Slot s => p^i.2.val) x
  have hd (x) : (d x : ℝ) = weight (wt p) x := by
    simp [d, Finsupp.weight_apply, Finsupp.sum, wt]
  let pool := (grid p s D L).sigma fun x => range (D - d x)
  let mk (q : (_ : Exps s) × ℕ) := extendTerm q.1 q.2 (D - d q.1 - q.2)
  refine ⟨pool.image mk, ?_, ?_⟩
  · intro m hm
    obtain ⟨⟨x, i⟩, hxi, rfl⟩ := mem_image.mp hm
    obtain ⟨hx, hi⟩ := mem_sigma.mp hxi
    have hi' : i < D - d x := mem_range.mp hi
    refine ⟨?_, ?_⟩
    · simp only [mk, extendTerm, map_add, Finsupp.weight_single]
      rw [← hd]
      simp only [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one]
      exact_mod_cast (show d x + i + (D - d x - i) = D from by omega)
    · dsimp only [mk]
      rw [extend_energy]
      exact (mem_filter.mp hx).2
  · have decode (q) (hq : q ∈ pool) : tailPart (mk q) = q.1 ∧ mk q (0, 0) = q.2 :=
      recover (mem_sigma.mp hq).1 _ _
    have hinj : Set.InjOn mk pool := by
      intro q hq q' hq' heq
      apply Sigma.ext
      · rw [← (decode q hq).1, heq, (decode q' hq').1]
      · rw [← (decode q hq).2, heq, (decode q' hq').2]
    rw [card_image_of_injOn hinj]
    unfold pool
    rw [card_sigma, Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    rw [card_range, ← hd, sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
public def deviation (p : ℕ) (M : ℝ) (x : Exps s) := |weight (xWt p) x - M|
public def mark (ε : ℝ) (D e : ℕ) (m : Exps s) : ℕ :=
  (if e = 1 then m (0, 0) else ⌊charge ε D e⌋₊ - m (0, 0)) + 1
variable {e : ℕ} {m m' : Exps s}
lemma mark_sub (h : Violation p ε D L e m) (he : e ≠ 1) :
    m (0, 0) ≤ ⌊charge ε D e⌋₊ :=
  Nat.le_floor ((if_neg he ▸ h.issue).2.le)
lemma mark_inj (h : Violation p ε D L e m) (h' : Violation p ε D L e m')
    (ht : tailPart m = tailPart m') (heq : mark ε D e m = mark ε D e m') :
    m = m' := by
  have h0 : m (0, 0) = m' (0, 0) := by
    by_cases he : e = 1
    · simpa [mark, he] using heq
    · simp [mark, he] at heq
      have := mark_sub h he
      have := mark_sub h' he
      omega
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [weight_pow m, weight_pow m', ht, h0] at hw
  have h1 : m (1, 0) = m' (1, 0) :=
    Nat.cast_injective (mul_right_cancel₀ (Nat.cast_pos.mpr h.pos).ne'
      (add_left_cancel hw))
  nth_rw 1 [← reconstruct m, ← reconstruct m']
  rw [ht, h0, h1]
lemma mark_bound (hb : Budget p s D ε K L M) (h : Violation p ε D L e m) :
    mark ε D e m + ε * D * e / 16 ≤ deviation p M (tailPart m) := by
  have hi := h.issue
  rw [weight_x] at hi
  split at hi
  · rename_i he
    subst e
    unfold target at hi
    simp only [mark, ite_true, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (neg_le_abs _)
    linear_combination hi.le + hb.slack + hb.big / 16
  · rename_i he
    have hbig : 100 ≤ ε * D * e :=
      hb.big.trans (le_mul_of_one_le_right (by linarith only [hb.big])
        (Nat.one_le_cast.mpr h.pos))
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hi.2.le)
    have hx := hi.1
    unfold target at hx
    rw [mark, if_neg he, Nat.cast_add, Nat.cast_one, Nat.cast_sub (mark_sub h he)]
    refine le_trans ?_ (le_abs_self _)
    unfold charge at hf ⊢
    linear_combination hf + hx + hb.half + 11 * hbig / 16
public def rectangle (ε : ℝ) (D : ℕ) (z : ℝ) :=
  (Ioc 0 ⌊16 * z / (ε * D)⌋₊) ×ˢ (Ioc 0 ⌊z⌋₊)
lemma mark_mem (hb : Budget p s D ε K L M) (h : Violation p ε D L e m) :
    (e, mark ε D e m) ∈ rectangle ε D (deviation p M (tailPart m)) := by
  have hm := mark_bound hb h
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) hb.big
  refine mem_product.mpr ⟨mem_Ioc.mpr ⟨h.pos, Nat.le_floor ((le_div_iff₀ hεD).mpr ?_)⟩,
    mem_Ioc.mpr ⟨Nat.succ_pos _, Nat.le_floor ?_⟩⟩
  · linarith only [hm, Nat.cast_nonneg (α:=ℝ) (mark ε D e m)]
  · exact (le_add_of_nonneg_right (by positivity)).trans hm
lemma rectangle_card (hεD : 0 < ε * D) {z : ℝ} (hz : 0 ≤ z) :
    ε * D * (rectangle ε D z).card ≤ 16 * z^2 := by
  rw [rectangle, card_product, Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero, Nat.sub_zero, Nat.cast_mul]
  have ha := (le_div_iff₀ hεD).mp (Nat.floor_le (by positivity : 0 ≤ 16 * z / (ε * D)))
  rw [← mul_assoc, mul_comm (ε * D), pow_two, ← mul_assoc 16]
  exact mul_le_mul ha (Nat.floor_le hz) (by positivity) (by positivity)
lemma violations (hp : 0 < p) (hb : Budget p s D ε K L M) :
    ∃ B : Finset (ℕ × Exps s),
      (∀ e m, Violation p ε D L e m ↔ (e, m) ∈ B) ∧
      ε * D * B.card ≤ ∑ x ∈ grid p s D L, (16 * (deviation p M x)^2) := by
  let S := {q : ℕ × Exps s | Violation p ε D L q.1 q.2}
  let codes := (grid p s D L).sigma fun x => rectangle ε D (deviation p M x)
  let enc (q : ℕ × Exps s) : (_ : Exps s) × (ℕ × ℕ) :=
    ⟨tailPart q.2, q.1, mark ε D q.1 q.2⟩
  have henc : Set.MapsTo enc S codes := by
    rintro ⟨e, m⟩ (h : Violation p ε D L e m)
    exact mem_sigma.mpr ⟨tail_in_grid hp hb h.energy_le, mark_mem hb h⟩
  have hinj : Set.InjOn enc S := by
    rintro ⟨e, m⟩ (h : Violation p ε D L e m) ⟨e', m'⟩ (h' : Violation p ε D L e' m') heq
    simp only [enc, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at heq
    obtain ⟨ht, rfl, hmark⟩ := heq
    rw [mark_inj h h' ht hmark]
  have hf : S.Finite := codes.finite_toSet.of_injOn henc hinj
  refine ⟨hf.toFinset, fun e m => by simp [S], ?_⟩
  have hc : hf.toFinset.card ≤ codes.card := by
    apply card_le_card_of_injOn enc
    · rwa [hf.coe_toFinset]
    · rwa [hf.coe_toFinset]
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) hb.big
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hεD.le) ?_
  unfold codes
  rw [card_sigma, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun _ _ => rectangle_card hεD (abs_nonneg _)
theorem packing (hp : 0 < p) (hs : 2 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K)
    (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ (L : ℝ) (U : Finset (Exps s)) (B : Finset (ℕ × Exps s)),
      K * B.card < U.card ∧
      (∀ m ∈ U, Input p D L m) ∧
      (∀ e m, Violation p ε D L e m ↔ (e, m) ∈ B) := by
  obtain ⟨L, M, h⟩ := exists_budget hp hs hε hε' hK hscale hD
  obtain ⟨U, hU, huc⟩ := inputs p s D L
  obtain ⟨B, hB, hbc⟩ := violations hp h
  refine ⟨L, U, B, ?_, hU, hB⟩
  have hεD : 0 < ε * D := lt_of_lt_of_le (by norm_num) h.big
  have hk : 0 < K := zero_lt_one.trans_le hK
  apply lt_of_mul_lt_mul_left _ hεD.le
  simp only [deviation, sq_abs] at hbc
  have hg := h.gain
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hg
  linear_combination K * hbc + (ε * D) * huc + hg
end OAI.NumberTheory.ABC.Count
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Eval ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R A B : Type*}
variable [CommRing R] [CommRing A] [CommRing B]
@[simp] theorem slot_wx (i : σ) (j : Fin s) :
    (wx (p := p) (R := R) i).slot j = X (i, j) := rfl
@[simp] theorem waeval_wx (f : WP σ s R) :
    waeval (p := p) wx f = f := aeval_X_left_apply f
section
variable [Algebra R A]
@[simp] theorem waeval_X (x : σ → W p s A) (i : σ × Fin s) :
    waeval (R := R) x (X i) = (x i.1).slot i.2 :=
  aeval_X ..
@[simp] theorem waeval_C (x : σ → W p s A) (a : R) :
    waeval x (C a) = algebraMap R A a :=
  aeval_C ..
theorem waeval_monomial (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (a : R) :
    waeval x (monomial m a) =
      algebraMap R A a * m.prod fun i k => (x i.1).slot i.2 ^ k :=
  aeval_monomial ..
theorem waeval_congr {x y : σ → W p s A} (h : ∀ i, x i = y i) (f : WP σ s R) :
    waeval x f = waeval y f := by rw [funext h]
end
variable [Fact p.Prime]
@[simp] theorem waeval_zero [Algebra R A] (f : WP σ s R) :
    waeval (0 : σ → W p s A) f = algebraMap R A (constantCoeff f) := by
  simp [waeval]
@[simp] theorem waeval_zero' [Algebra R A] (f : WP σ s R) :
    waeval (fun _ => (0 : W p s A)) f = algebraMap R A (constantCoeff f) :=
  waeval_zero f
namespace W
@[simp] theorem map_id (x : W p s R) : map (RingHom.id R) x = x := rfl
theorem map_map {F G : Type*} [FunLike F R A] [RingHomClass F R A]
    [FunLike G A B] [RingHomClass G A B] (g : G) (f : F) (x : W p s R) :
    map g (map f x) = map ((g : A →+* B).comp (f : R →+* A)) x := rfl
theorem map_injective {F : Type*} [FunLike F R A] [RingHomClass F R A] {f : F}
    (h : Function.Injective f) :
    Function.Injective (map (p := p) (s := s) f) := by
  intro _ _ he
  apply ext
  intro j
  apply h
  rw [← slot_map, ← slot_map, he]
@[simp] theorem base_map [NeZero s] {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : W p s R) :
    base (map f x) = f (base x) := rfl
@[simp] theorem map_teich {F : Type*} [FunLike F R A] [RingHomClass F R A]
    (f : F) (x : R) :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  apply W.ext; intro j; simp only [slot_map, slot_teich]; split
  · rfl
  · exact map_zero _
@[simp] theorem algHom_map_C [Algebra R A] (g : MvPolynomial τ R →ₐ[R] A)
    (x : W p s R) :
    map g (map C x) = map (algebraMap R A) x := by
  apply W.ext; intro j
  simp only [slot_map]
  exact g.commutes _
end W
@[simp] theorem map_waeval_wx [Algebra R A] (x : σ → W p s A) (i : σ) :
    W.map (waeval (R := R) x) (wx i) = x i := by apply W.ext; intro _; simp
@[simp] theorem map_map_wx (g : R →+* A) (i : σ) :
    W.map (p := p) (s := s) (map g) (wx i) = wx i := by apply W.ext; intro _; simp
@[simp] theorem map_map_map_C (g : R →+* A) (x : W p s R) :
    W.map (map (σ := σ) g) (W.map C x) = W.map C (W.map g x) := by apply W.ext; intro _; simp
theorem algHom_waeval [Algebra R A] [Algebra R B] (g : A →ₐ[R] B)
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) f :=
  comp_aeval_apply ..
theorem ringHom_waeval [Algebra R A] {S : Type*} [CommRing S] [Algebra S B]
    (g : A →+* B) (g₀ : R →+* S)
    (hg : ∀ r, g (algebraMap R A r) = algebraMap S B (g₀ r))
    (x : σ → W p s A) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g₀ f) := by
  simp only [waeval, aeval_eq_eval₂Hom, map_eval₂Hom, W.slot_map, eval₂Hom_map_hom]
  rw [show g.comp (algebraMap R A) = (algebraMap S B).comp g₀ from RingHom.ext hg]
theorem ringHom_waeval_self (g : R →+* A) (x : σ → W p s R) (f : WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g f) :=
  ringHom_waeval g g (fun _ => rfl) x f
theorem map_waeval (g : R →+* A) (x : σ → W p s (MvPolynomial τ R)) (f : WP σ s R) :
    map g (waeval x f) = waeval (fun i => W.map (map g) (x i)) (map g f) :=
  ringHom_waeval (map g) g (by simp) x f
variable (p) in
theorem algHom_eq_waeval [Algebra R A] (g : WP σ s R →ₐ[R] A) (f : WP σ s R) :
    g f = waeval (fun i => W.map g (wx (p := p) i)) f := by
  rw [← algHom_waeval, waeval_wx]
variable (p) in
theorem algHom_ext_wx [Algebra R A] {g h : WP σ s R →ₐ[R] A}
    (he : ∀ i, W.map g (wx (p := p) i) = W.map h (wx i)) :
    g = h :=
  AlgHom.ext fun f => by rw [algHom_eq_waeval p g, algHom_eq_waeval p h, waeval_congr he]
@[simp] theorem shift_C (z : σ → W p s R) (a : R) :
    shift z (C a) = C a := waeval_C ..
theorem shift_X (z : σ → W p s R) (i : σ × Fin s) :
    shift z (X i) = (W.map C (z i.1) + wx i.1).slot i.2 := waeval_X ..
@[simp] theorem map_shift_wx (z : σ → W p s R) (i : σ) :
    W.map (shift z) (wx i) = W.map C (z i) + wx i := map_waeval_wx ..
@[simp] theorem shift_zero (f : WP σ s R) : shift (p := p) 0 f = f := by
  simp [shift]
theorem algHom_shift [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (z : σ → W p s R) (f : WP σ s R) :
    g (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + W.map g (wx i)) f := by
  simp [shift, algHom_waeval]
theorem waeval_shift [Algebra R A] (x : σ → W p s A)
    (z : σ → W p s R) (f : WP σ s R) :
    waeval x (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i) + x i) f := by
  simp [algHom_shift]
theorem waeval_shift_self (x z : σ → W p s R) (f : WP σ s R) :
    waeval x (shift z f) = waeval (z + x) f :=
  waeval_shift x z f
theorem shift_shift (y z : σ → W p s R) (f : WP σ s R) :
    shift y (shift z f) = shift (z + y) f := by
  rw [algHom_shift]
  conv_rhs => rw [shift]
  simp only [map_shift_wx, Pi.add_apply, map_add, add_assoc, algebraMap_eq]
@[simp] theorem shift_neg_shift (z : σ → W p s R) (f : WP σ s R) :
    shift (-z) (shift z f) = f := by rw [shift_shift, add_neg_cancel, shift_zero]
@[simp] theorem shift_shift_neg (z : σ → W p s R) (f : WP σ s R) :
    shift z (shift (-z) f) = f := by rw [shift_shift, neg_add_cancel, shift_zero]
theorem shift_injective (z : σ → W p s R) : Function.Injective (shift z) :=
  Function.LeftInverse.injective (shift_neg_shift z)
@[simp] theorem constantCoeff_shift (z : σ → W p s R) (f : WP σ s R) :
    constantCoeff (shift z f) = waeval z f := by
  simpa using waeval_shift_self 0 z f
theorem map_shift (g : R →+* A) (z : σ → W p s R) (f : WP σ s R) :
    map g (shift z f) = shift (fun i => W.map g (z i)) (map g f) := by
  simp [shift, map_waeval]
@[simp] theorem expandW_C (a : W p s R) :
    expandW (σ := σ) (C a) = W.map C a := eval₂Hom_C ..
@[simp] theorem expandW_X (i : σ) :
    expandW (p := p) (s := s) (R := R) (X i) = wx i := eval₂Hom_X' ..
theorem map_algHom_expandW [Algebra R A] (g : WP σ s R →ₐ[R] A)
    (f : MvPolynomial σ (W p s R)) :
    W.map g (expandW f) =
      eval₂Hom (W.map (algebraMap R A)) (fun i => W.map g (wx i)) f := by
  rw [expandW, map_eval₂Hom]
  rw [show (W.map g).comp (W.map C) = W.map (algebraMap R A)
        from RingHom.ext (W.algHom_map_C g)]
theorem map_waeval_expandW [Algebra R A] (x : σ → W p s A)
    (f : MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval₂Hom (W.map (algebraMap R A)) x f := by
  simp [map_algHom_expandW]
theorem map_waeval_expandW_self (x : σ → W p s R) (f : MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval x f := by
  rw [map_waeval_expandW]
  rw [show W.map (algebraMap R R) = RingHom.id (W p s R) from RingHom.ext fun _ => rfl]
  rfl
theorem map_map_expandW (g : R →+* A) (f : MvPolynomial σ (W p s R)) :
    W.map (map g) (expandW f) = expandW (map (W.map g) f) := by
  rw [expandW, expandW, map_eval₂Hom, eval₂Hom_map_hom]
  rw [show (W.map (map g)).comp (W.map C) = (W.map C).comp (W.map g)
        from RingHom.ext (map_map_map_C (σ := σ × Fin s) g)]
  simp only [map_map_wx]
@[simp] theorem base_wx [NeZero s] (i : σ) :
    W.base (wx (p := p) (s := s) (R := R) i) = X (i, 0) := rfl
theorem base_expandW [NeZero s] (f : MvPolynomial σ (W p s R)) :
    W.base (expandW f) = rename (fun i => (i, (0 : Fin s))) (map W.base f) := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha => simp [ha]
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Count.Pull ===
section
section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]
theorem waeval_pull [Algebra R A] (x : Fin 2 → W p s A) (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (f : WP (Fin 2) s R) :
    waeval x (pull c f) = waeval ((c.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull, algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, map_waeval_wx]
theorem waeval_pull_self (x : Fin 2 → W p s R) (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (f : WP (Fin 2) s R) :
    waeval x (pull c f) = waeval (c.mulVec x) f :=
  waeval_pull ..
theorem pull_pull (c c' : Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) :
    pull c (pull c' f) = pull (c' * c) f := by
  rw [pull, waeval_pull, Matrix.mulVec_mulVec, pull, Matrix.map_mul]
  rfl
@[simp] theorem pull_one (f : WP (Fin 2) s R) : pull (p := p) 1 f = f := by
  rw [pull, Matrix.map_one, Matrix.one_mulVec, waeval_wx]
  · exact map_zero _
  · exact map_one _
theorem waeval_powX [Algebra R A] (x : Fin 2 → W p s A) (e : ℕ) (f : WP (Fin 2) s R) :
    waeval x (powX p e f) = waeval ![x 0 ^ e, x 1] f := by
  rw [powX, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
@[simp] theorem powX_one (f : WP (Fin 2) s R) : powX p 1 f = f := by
  rw [powX, pow_one]
  have hx (x : Fin 2 → W p s (WP (Fin 2) s R)) : ![x 0, x 1] = x :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [hx, waeval_wx]
theorem map_pull (g : R →+* A) (c : Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) :
    map g (pull c f) = pull (c.map (W.map g)) (map g f) := by
  rw [pull, map_waeval, pull]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    map_map_map_C, map_map_wx]
theorem map_powX (g : R →+* A) (e : ℕ) (f : WP (Fin 2) s R) :
    map g (powX p e f) = powX p e (map g f) := by
  rw [powX, map_waeval, powX]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
end OAI.NumberTheory.ABC.Count
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt.W
variable {p s : ℕ} {R : Type*} [CommRing R]
public def single (i : ℕ) (r : R) : W p s R :=
  mk fun j => if j.val = i then r else 0
@[simp] theorem slot_single (i : ℕ) (r : R) (j : Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl
variable [Fact p.Prime]
section
open WittVector MvPolynomial
private theorem teich_pow_isPoly (k : ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp
private theorem frob_teich (r : R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply, ghostComponent_frobenius, ghostComponent_teichmuller,
      pow_one, pow_succ' p n, pow_mul]) R (teichmuller p r)
  simpa using this
private theorem iterate_frob_teich (r : R) (n : ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, frob_teich, pow_succ, pow_mul]
private theorem single_eq_full (i : ℕ) (r : R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  apply W.ext; intro j
  rw [slot_single, slot_ofFull]
  generalize j.val = n
  by_cases h : n < i
  · rw [if_neg (ne_of_lt h), iterate_verschiebung_coeff_eq_zero _ h]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
  rw [iterate_verschiebung_coeff]
  cases k with
  | zero => simp
  | succ k => rw [if_neg (by omega), teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ k)]
end
private theorem ofFull_full (x : W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  apply W.ext; intro _; rw [slot_ofFull, TruncatedWittVector.coeff_out]; rfl
theorem slot_add_of_disjoint (x y : W p s R)
    (h : ∀ j, x.slot j = 0 ∨ y.slot j = 0) (i : Fin s) :
    (x + y).slot i = x.slot i + y.slot i := by
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl
private theorem slot_sum_single (t : Finset (Fin s)) (f : Fin s → R) (i : Fin s) :
    (∑ j ∈ t, single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  induction t using Finset.induction_on generalizing i with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, slot_add_of_disjoint]
    · by_cases h : i = j
      · subst i; simp [ih, hj]
      · simp [ih, h, (mt Fin.ext h)]
    intro k
    rw [slot_single, ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (if_neg hj)
    · exact Or.inl rfl
theorem sum_single (x : W p s R) :
    (∑ j : Fin s, single j.val (x.slot j)) = x := by
  apply W.ext; intro _; simp [slot_sum_single]
@[simp] theorem single_zero (i : ℕ) :
    single (p := p) (s := s) i (0 : R) = 0 := by apply W.ext; intro _; simp
theorem teich_mul_single (r : R) (i : ℕ) (t : R) :
    teich (p := p) (s := s) r * single i t = single i (r^(p^i) * t) := by
  change ofFull (WittVector.teichmuller p r) * _ = _
  rw [mul_comm, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left, iterate_frob_teich, ← map_mul,
    mul_comm t]
theorem slot_teich_mul (r : R) (x : W p s R) (j : Fin s) :
    (teich r * x).slot j = r^(p^j.val) * x.slot j := by
  conv_lhs => rw [← sum_single x, Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single, if_pos (Finset.mem_univ _)]
theorem single_mul_single [CharP R p] (i j : ℕ) (r t : R) :
    single (p := p) (s := s) i r * single j t =
      single (i+j) (r^(p^j) * t^(p^i)) := by
  rw [single_eq_full, single_eq_full, single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul, iterate_frob_teich, iterate_frob_teich, ← map_mul]
variable {m n : ℕ} {x y : W p s R}
public def ideal (n : ℕ) : Ideal (W p s R) :=
  RingHom.ker (trunc (min_le_right n s))
theorem mem_ideal : x ∈ ideal n ↔ Starts n x := by
  rw [ideal, RingHom.mem_ker]
  constructor
  · intro h j hj
    have := congrArg (fun z => z.slot ⟨j.val, lt_min hj j.isLt⟩) h
    rw [slot_trunc, slot_zero] at this
    exact this
  · intro h
    apply W.ext; intro j
    rw [slot_trunc, slot_zero]
    exact h _ (lt_of_lt_of_le j.isLt (min_le_left _ _))
theorem starts_one_iff [NeZero s] : Starts 1 x ↔ base x = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h j hj; have : j = 0 := Fin.ext (by simpa using hj)
    rw [this]; exact h
omit [Fact p.Prime] in
theorem starts_zero : Starts 0 x := fun _ hj => absurd hj (Nat.not_lt_zero _)
namespace Starts
theorem zero : Starts n (0 : W p s R) :=
  mem_ideal.mp (Ideal.zero_mem _)
omit [Fact p.Prime] in
theorem mono (hx : Starts n x) (h : m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)
theorem eq_zero (hx : Starts n x) (h : s ≤ n) : x = 0 := by
  apply W.ext; intro j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)
theorem add (hx : Starts n x) (hy : Starts n y) : Starts n (x + y) :=
  mem_ideal.mp (add_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
theorem neg (hx : Starts n x) : Starts n (-x) :=
  mem_ideal.mp (neg_mem (mem_ideal.mpr hx))
theorem sub (hx : Starts n x) (hy : Starts n y) : Starts n (x - y) :=
  mem_ideal.mp (sub_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
theorem sum {ι : Type*} {t : Finset ι} {f : ι → W p s R}
    (h : ∀ i ∈ t, Starts n (f i)) : Starts n (∑ i ∈ t, f i) :=
  mem_ideal.mp (sum_mem fun i hi => mem_ideal.mpr (h i hi))
theorem mul_right (hx : Starts n x) (y : W p s R) : Starts n (x * y) :=
  mem_ideal.mp (Ideal.mul_mem_right y _ (mem_ideal.mpr hx))
open WittVector in
private theorem iff_v : Starts n x ↔
    ∃ z, x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine ⟨⟨fun k => (mathEquiv x).out.coeff (k+n)⟩, ?_⟩
    apply W.ext; intro ⟨j, hj⟩
    rw [slot_ofFull]
    by_cases hj' : j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk, iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull, iterate_verschiebung_coeff_eq_zero _ hi]
theorem mul [CharP R p] (hx : Starts m x) (hy : Starts n y) : Starts (m+n) (x*y) := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  rw [← map_mul, WittVector.iterate_verschiebung_mul]
  exact iff_v.mpr ⟨_,rfl⟩
theorem pow [CharP R p] (hx : Starts m x) (k : ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hx
open WittVector in
private theorem slot_add (i : Fin s) (hx : Starts i.val x) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z : WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add, slot_ofFull, slot_ofFull, slot_ofFull, h, h, h,
    add_coeff_zero]
end Starts
theorem ideal_mul [CharP R p] (m n : ℕ) :
    (ideal m : Ideal (W p s R)) * ideal n ≤ ideal (m + n) := by
  rw [Ideal.mul_le]
  intro a ha b hb
  exact mem_ideal.mpr ((mem_ideal.mp ha).mul (mem_ideal.mp hb))
theorem slot_add_of_starts (x : W p s R) (i : Fin s) (hy : Starts i.val y) :
    (x+y).slot i = x.slot i + y.slot i := by
  let a : W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b : W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb : Starts i.val b := by intro j hj; simp [b,hj]
  have he {c : W p s R} (hc : Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h : j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx : a + b = x := by
    apply W.ext; intro j
    rw [he hb]
    by_cases h : j.val < i.val <;> simp [a,b,h]
  rw [← hx, add_assoc, he (hb.add hy), he hb, hb.slot_add i hy, add_assoc]
section
variable [CharP R p]
theorem pow_s_eq_zero [NeZero s] (h : base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)
theorem ideal_one_pow : (ideal 1 : Ideal (W p s R)) ^ s = 0 := by
  have h (n : ℕ) : (ideal 1 : Ideal (W p s R)) ^ n ≤ ideal n := by
    induction n with
    | zero => intro x _; exact mem_ideal.mpr starts_zero
    | succ n ih => rw [pow_succ]; exact le_trans (Ideal.mul_mono_left ih) (ideal_mul n 1)
  exact bot_unique fun x hx => (mem_ideal.mp (h _ hx)).eq_zero le_rfl
omit [CharP R p] in
@[simp] theorem base_teich [NeZero s] (r : R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply]
theorem isUnit_iff [NeZero s] (x : W p s R) : IsUnit x ↔ IsUnit (base x) := by
  refine ⟨IsUnit.map base, fun h => ?_⟩
  have ht : IsUnit (teich (p := p) (s := s) (base x)) := h.map teich
  have hn : IsNilpotent (x - teich (base x)) :=
    ⟨s, pow_s_eq_zero (by simp)⟩
  simpa [add_comm] using hn.isUnit_add_left_of_commute ht (Commute.all ..)
theorem slot_p_mul (x : W p s R) (i : Fin s) :
    ((p : W p s R) * x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1, by omega⟩)^p else 0 := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  rw [mul_comm, ← map_natCast ofFull, ← map_mul]
  simp only [slot_ofFull]
  cases i with
  | mk i hi =>
    cases i with
    | zero =>
      rw [WittVector.mul_charP_coeff_zero]
      simp
    | succ i =>
      rw [if_pos (Nat.zero_lt_succ _)]
      exact WittVector.mul_charP_coeff_succ x i
theorem p_dvd_iff [NeZero s] [PerfectRing R p] (x : W p s R) :
    (p : W p s R) ∣ x ↔ base x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply, slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h : i.val + 1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  apply W.ext; intro ⟨i,hi⟩
  rw [slot_p_mul]
  cases i with
  | zero => rw [if_neg (lt_irrefl _)]; exact hx
  | succ i =>
    rw [if_pos (Nat.zero_lt_succ _)]
    simp [hi]
end
end OAI.NumberTheory.ABC.Witt.W
end

-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsSupport ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
section
open Finsupp
variable {σ τ M : Type*}
section
variable [AddCommMonoid M]
theorem weight_mapDomain (v : τ → M) (φ : σ → τ) (m : σ →₀ ℕ) :
    weight v (mapDomain φ m) = weight (v ∘ φ) m := by
  rw [weight_apply, sum_mapDomain_index]
  · rfl
  · intro; rw [zero_nsmul]
  · intros; rw [add_nsmul]
theorem weight_zero (m : σ →₀ ℕ) : weight (0 : σ → M) m = 0 := by
  simp [weight_apply]
theorem weight_add (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w + v) m = weight w m + weight v m := by
  simp only [weight_apply, Pi.add_apply, smul_add, sum_add]
variable [Preorder M] [IsOrderedAddMonoid M] {w v : σ → M}
theorem weight_nonneg (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) : 0 ≤ weight w m :=
  sum_nonneg fun i _ => nsmul_nonneg (hw i) _
theorem weight_mono (h : ∀ i, w i ≤ v i) (m : σ →₀ ℕ) : weight w m ≤ weight v m :=
  Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (h i) _
theorem weight_monotone (hw : ∀ i, 0 ≤ w i) :
    Monotone (fun m : σ →₀ ℕ => weight w m) := by
  intro m n h
  obtain ⟨k, rfl⟩ := le_iff_exists_add.mp h
  simp only [map_add]
  exact le_add_of_nonneg_right (weight_nonneg hw k)
theorem nsmul_le_weight (hw : ∀ i, 0 ≤ w i) (m : σ →₀ ℕ) (i : σ) :
    m i • w i ≤ weight w m := by
  rw [← weight_single]
  exact weight_monotone hw (single_le_iff.mpr le_rfl)
end
theorem weight_neg [AddCommGroup M] (w : σ → M) (m : σ →₀ ℕ) :
    weight (-w) m = - weight w m := by
  simp only [weight_apply, Pi.neg_apply, smul_neg, sum_neg]
theorem weight_sub [AddCommGroup M] (w v : σ → M) (m : σ →₀ ℕ) :
    weight (w - v) m = weight w m - weight v m := by
  rw [sub_eq_add_neg, weight_add, weight_neg, sub_eq_add_neg]
theorem weight_natCast [Semiring M] (w : σ → ℕ) (m : σ →₀ ℕ) :
    weight (fun i => (w i : M)) m = (weight w m : M) := by
  simp [weight_apply, sum, nsmul_eq_mul]
theorem weight_smul [Semiring M] (c : M) (w : σ → M) (m : σ →₀ ℕ) :
    weight (c • w) m = c * weight w m := by
  simp only [weight_apply, sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_smul_comm]
theorem weight_one [Semiring M] (m : σ →₀ ℕ) :
    weight (1 : σ → M) m = (↑(degree m) : M) := by
  simp [weight_apply, sum, degree_apply]
end
open MvPolynomial
variable {σ R S K ι : Type*}
theorem finite_weight_le [Finite σ] {w : σ → ℝ} (hw : ∀ i, 0 < w i) (d : ℝ) :
    Finite {m : σ →₀ ℕ // Finsupp.weight w m ≤ d} := by
  let φ (m : {m : σ →₀ ℕ // Finsupp.weight w m ≤ d}) (i : σ) : Fin (⌊d / w i⌋₊ + 1) :=
    ⟨m.val i, Nat.lt_succ_of_le (Nat.le_floor <| (le_div_iff₀ (hw i)).mpr <| by
      rw [← nsmul_eq_mul]
      exact (nsmul_le_weight (fun j => (hw j).le) _ i).trans m.property)⟩
  refine Finite.of_injective φ fun m n h => Subtype.ext ?_
  ext i
  exact congrArg Fin.val (congrFun h i)
variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q : (σ →₀ ℕ) → Prop} {f g : MvPolynomial σ R}
theorem coeff_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) (m : σ →₀ ℕ)
    [Decidable (P m)] :
    (keep P f).coeff m = if P m then f.coeff m else 0 := by
  classical
  have hfl := Finsupp.filter_apply P (AddMonoidAlgebra.coeffLinearEquiv R f) m
  change (Finsupp.filter P (AddMonoidAlgebra.coeffLinearEquiv R f)) m = _
  rw [hfl]
  by_cases h : P m <;> simp only [h, if_true, if_false]; rfl
@[simp] theorem mem_support_keep {m : σ →₀ ℕ} :
    m ∈ (keep P f).support ↔ m ∈ f.support ∧ P m := by
  classical
  simp [mem_support_iff, coeff_keep, and_comm]
theorem onSupp_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) :
    OnSupp P (keep P f) :=
  fun _ h => (mem_support_keep.mp h).2
theorem onSupp_sub_keep (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ K) :
    OnSupp (fun m => ¬P m) (f - keep P f) := by
  classical
  intro m h hm
  exact mem_support_iff.mp h (by rw [coeff_sub, coeff_keep, if_pos hm, sub_self])
theorem OnSupp.iff_mem :
    OnSupp P f ↔ f ∈ restrictSupport R {m | P m} := Iff.rfl
@[simp] theorem OnSupp.zero : OnSupp P (0 : MvPolynomial σ R) :=
  (restrictSupport R {m | P m}).zero_mem
theorem OnSupp.add (hf : OnSupp P f) (hg : OnSupp P g) : OnSupp P (f + g) :=
  (restrictSupport R {m | P m}).add_mem hf hg
theorem OnSupp.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, OnSupp P (p i)) :
    OnSupp P (∑ i ∈ s, p i) :=
  (restrictSupport R {m | P m}).sum_mem h
theorem OnSupp.neg {f : MvPolynomial σ K} (hf : OnSupp P f) : OnSupp P (-f) :=
  (restrictSupport K {m | P m}).neg_mem hf
theorem OnSupp.sub {f g : MvPolynomial σ K} (hf : OnSupp P f) (hg : OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg
theorem OnSupp.smul {M : Type*} [SMulZeroClass M R] (hf : OnSupp P f) (r : M) :
    OnSupp P (r • f) :=
  fun _ h => hf _ (support_smul h)
theorem OnSupp.C_mul (hf : OnSupp P f) (r : R) : OnSupp P (C r * f) :=
  by rw [C_mul']; exact hf.smul r
theorem OnSupp.map (hf : OnSupp P f) (φ : R →+* S) : OnSupp P (map φ f) :=
  fun _ h => hf _ (support_map_subset _ _ h)
theorem OnSupp.keep (hf : OnSupp P f) (Q : (σ →₀ ℕ) → Prop) : OnSupp P (keep Q f) :=
  fun _ h => hf _ (mem_support_keep.mp h).1
theorem OnSupp.monomial {m : σ →₀ ℕ} {r : R} (h : P m) : OnSupp P (monomial m r) :=
  fun _ hn => (Finset.mem_singleton.mp (support_monomial_subset hn)).symm ▸ h
theorem OnSupp.mul {U : (σ →₀ ℕ) → Prop} (hf : OnSupp P f) (hg : OnSupp Q g)
    (h : ∀ m n, P m → Q n → U (m + n)) :
    OnSupp U (f * g) := by
  classical
  intro i hi
  obtain ⟨m, hm, n, hn, rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  exact h _ _ (hf _ hm) (hg _ hn)
theorem OnSupp.coeff_eq_zero {m : σ →₀ ℕ} (hf : OnSupp P f) (h : ¬P m) :
    f.coeff m = 0 :=
  notMem_support_iff.mp (fun hm => h (hf _ hm))
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsBasic ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w v : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
@[simp] theorem Deg.zero : Deg w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem Deg.add (hf : Deg w d f) (hg : Deg w d g) : Deg w d (f + g) :=
  OnSupp.add hf hg
theorem Deg.neg {f : MvPolynomial σ K} (hf : Deg w d f) : Deg w d (-f) :=
  OnSupp.neg hf
theorem Deg.sub {f g : MvPolynomial σ K} (hf : Deg w d f) (hg : Deg w d g) :
    Deg w d (f - g) := OnSupp.sub hf hg
theorem Deg.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Deg w d (p i)) :
    Deg w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem Deg.smul {M : Type*} [SMulZeroClass M R] (hf : Deg w d f) (c : M) :
    Deg w d (c • f) := OnSupp.smul hf c
theorem Deg.C_mul (hf : Deg w d f) (r : R) : Deg w d (C r * f) := OnSupp.C_mul hf r
theorem Deg.map (hf : Deg w d f) (φ : R →+* S) : Deg w d (map φ f) := OnSupp.map hf φ
theorem Deg.keep (hf : Deg w d f) (P : (σ →₀ ℕ) → Prop) : Deg w d (keep P f) :=
  OnSupp.keep hf P
theorem Deg.monomial {r : R} (h : Finsupp.weight w m ≤ d) :
    Deg w d (monomial m r) := OnSupp.monomial h
theorem Deg.C {r : R} (h : 0 ≤ d) : Deg w d (C r) :=
  Deg.monomial (by rw [map_zero]; exact h)
theorem Deg.one (h : 0 ≤ d) : Deg w d (1 : MvPolynomial σ R) := Deg.C h
theorem Deg.X {i : σ} (h : w i ≤ d) : Deg w d (X i : MvPolynomial σ R) :=
  Deg.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem Deg.coeff_eq_zero (hf : Deg w d f) (h : d < Finsupp.weight w m) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
theorem Deg.constantCoeff_eq_zero (hf : Deg w d f) (h : d < 0) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem Deg.mul (hf : Deg w d f) (hg : Deg w e g) : Deg w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
theorem Deg.add_weight (hf : Deg w d f) (hg : Deg v e f) : Deg (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)
theorem Deg.scaled (hf : Deg w d f) {c : ℝ} (hc : 0 ≤ c) :
    Deg (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
theorem Deg.pow (hf : Deg w d f) (n : ℕ) : Deg w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Deg.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
theorem Deg.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Deg w (d i) (p i)) : Deg w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Deg.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem Deg.mono (hf : Deg w d f) (h : d ≤ e) : Deg w e f :=
  fun m hm => (hf m hm).trans h
theorem Deg.mono_weight (hf : Deg w d f) (h : ∀ i, v i ≤ w i) : Deg v d f :=
  fun m hm => (weight_mono h m).trans (hf m hm)
@[simp] theorem Low.zero : Low w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem Low.add (hf : Low w d f) (hg : Low w d g) : Low w d (f + g) :=
  OnSupp.add hf hg
theorem Low.neg {f : MvPolynomial σ K} (hf : Low w d f) : Low w d (-f) :=
  OnSupp.neg hf
theorem Low.sub {f g : MvPolynomial σ K} (hf : Low w d f) (hg : Low w d g) :
    Low w d (f - g) := OnSupp.sub hf hg
theorem Low.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Low w d (p i)) :
    Low w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem Low.smul {M : Type*} [SMulZeroClass M R] (hf : Low w d f) (c : M) :
    Low w d (c • f) := OnSupp.smul hf c
theorem Low.C_mul (hf : Low w d f) (r : R) : Low w d (C r * f) := OnSupp.C_mul hf r
theorem Low.map (hf : Low w d f) (φ : R →+* S) : Low w d (map φ f) := OnSupp.map hf φ
theorem Low.keep (hf : Low w d f) (P : (σ →₀ ℕ) → Prop) : Low w d (keep P f) :=
  OnSupp.keep hf P
theorem Low.monomial {r : R} (h : d ≤ Finsupp.weight w m) :
    Low w d (monomial m r) := OnSupp.monomial h
theorem Low.C {r : R} (h : d ≤ 0) : Low w d (C r) :=
  Low.monomial (by rw [map_zero]; exact h)
theorem Low.one (h : d ≤ 0) : Low w d (1 : MvPolynomial σ R) := Low.C h
theorem Low.X {i : σ} (h : d ≤ w i) : Low w d (X i : MvPolynomial σ R) :=
  Low.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem Low.coeff_eq_zero (hf : Low w d f) (h : Finsupp.weight w m < d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
theorem Low.constantCoeff_eq_zero (hf : Low w d f) (h : 0 < d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem Low.mul (hf : Low w d f) (hg : Low w e g) : Low w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
theorem Low.add_weight (hf : Low w d f) (hg : Low v e f) : Low (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)
theorem Low.scaled (hf : Low w d f) {c : ℝ} (hc : 0 ≤ c) :
    Low (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
theorem Low.pow (hf : Low w d f) (n : ℕ) : Low w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Low.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
theorem Low.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Low w (d i) (p i)) : Low w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Low.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem Low.mono (hf : Low w d f) (h : e ≤ d) : Low w e f :=
  fun m hm => h.trans (hf m hm)
theorem Low.mono_weight (hf : Low w d f) (h : ∀ i, w i ≤ v i) : Low v d f :=
  fun m hm => (hf m hm).trans (weight_mono h m)
@[simp] theorem High.zero : High w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem High.add (hf : High w d f) (hg : High w d g) : High w d (f + g) :=
  OnSupp.add hf hg
theorem High.neg {f : MvPolynomial σ K} (hf : High w d f) : High w d (-f) :=
  OnSupp.neg hf
theorem High.sub {f g : MvPolynomial σ K} (hf : High w d f) (hg : High w d g) :
    High w d (f - g) := OnSupp.sub hf hg
theorem High.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, High w d (p i)) :
    High w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem High.smul {M : Type*} [SMulZeroClass M R] (hf : High w d f) (c : M) :
    High w d (c • f) := OnSupp.smul hf c
theorem High.C_mul (hf : High w d f) (r : R) : High w d (C r * f) := OnSupp.C_mul hf r
theorem High.map (hf : High w d f) (φ : R →+* S) : High w d (map φ f) := OnSupp.map hf φ
theorem High.keep (hf : High w d f) (P : (σ →₀ ℕ) → Prop) : High w d (keep P f) :=
  OnSupp.keep hf P
theorem High.monomial {r : R} (h : d < Finsupp.weight w m) :
    High w d (monomial m r) := OnSupp.monomial h
theorem High.C {r : R} (h : d < 0) : High w d (C r) :=
  High.monomial (by rw [map_zero]; exact h)
theorem High.one (h : d < 0) : High w d (1 : MvPolynomial σ R) := High.C h
theorem High.X {i : σ} (h : d < w i) : High w d (X i : MvPolynomial σ R) :=
  High.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem High.coeff_eq_zero (hf : High w d f) (h : Finsupp.weight w m ≤ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_lt.mpr h)
theorem High.constantCoeff_eq_zero (hf : High w d f) (h : 0 ≤ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem High.mul (hf : High w d f) (hg : High w e g) : High w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add hm hn
theorem High.add_weight (hf : High w d f) (hg : High v e f) : High (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact add_lt_add (hf m hm) (hg m hm)
theorem High.scaled (hf : High w d f) {c : ℝ} (hc : 0 < c) :
    High (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
theorem High.mono (hf : High w d f) (h : e ≤ d) : High w e f :=
  fun m hm => h.trans_lt (hf m hm)
theorem High.mono_weight (hf : High w d f) (h : ∀ i, w i ≤ v i) : High v d f :=
  fun m hm => (hf m hm).trans_le (weight_mono h m)
@[simp] theorem Homog.zero : Homog w d (0 : MvPolynomial σ R) := OnSupp.zero
theorem Homog.add (hf : Homog w d f) (hg : Homog w d g) : Homog w d (f + g) :=
  OnSupp.add hf hg
theorem Homog.neg {f : MvPolynomial σ K} (hf : Homog w d f) : Homog w d (-f) :=
  OnSupp.neg hf
theorem Homog.sub {f g : MvPolynomial σ K} (hf : Homog w d f) (hg : Homog w d g) :
    Homog w d (f - g) := OnSupp.sub hf hg
theorem Homog.sum {s : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Homog w d (p i)) :
    Homog w d (∑ i ∈ s, p i) := OnSupp.sum h
theorem Homog.smul {M : Type*} [SMulZeroClass M R] (hf : Homog w d f) (c : M) :
    Homog w d (c • f) := OnSupp.smul hf c
theorem Homog.C_mul (hf : Homog w d f) (r : R) : Homog w d (C r * f) := OnSupp.C_mul hf r
theorem Homog.map (hf : Homog w d f) (φ : R →+* S) : Homog w d (map φ f) := OnSupp.map hf φ
theorem Homog.keep (hf : Homog w d f) (P : (σ →₀ ℕ) → Prop) : Homog w d (keep P f) :=
  OnSupp.keep hf P
theorem Homog.monomial {r : R} (h : Finsupp.weight w m = d) :
    Homog w d (monomial m r) := OnSupp.monomial h
theorem Homog.C {r : R} (h : 0 = d) : Homog w d (C r) :=
  Homog.monomial (by rw [map_zero]; exact h)
theorem Homog.one (h : 0 = d) : Homog w d (1 : MvPolynomial σ R) := Homog.C h
theorem Homog.X {i : σ} (h : w i = d) : Homog w d (X i : MvPolynomial σ R) :=
  Homog.monomial (by rw [Finsupp.weight_single, one_smul]; exact h)
theorem Homog.coeff_eq_zero (hf : Homog w d f) (h : Finsupp.weight w m ≠ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf h
theorem Homog.constantCoeff_eq_zero (hf : Homog w d f) (h : 0 ≠ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
theorem Homog.mul (hf : Homog w d f) (hg : Homog w e g) : Homog w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact congrArg₂ (· + ·) hm hn
theorem Homog.add_weight (hf : Homog w d f) (hg : Homog v e f) : Homog (w + v) (d + e) f := by
  intro m hm
  rw [weight_add]
  exact congrArg₂ (· + ·) (hf m hm) (hg m hm)
theorem Homog.scaled (hf : Homog w d f) (c : ℝ) :
    Homog (c • w) (c * d) f := by
  intro m hm
  rw [weight_smul]
  rw [hf m hm]
theorem Homog.pow (hf : Homog w d f) (n : ℕ) : Homog w (n * d) (f ^ n) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, pow_zero]; exact Homog.one rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact ih.mul hf
theorem Homog.prod {s : Finset ι} {p : ι → MvPolynomial σ R} {d : ι → ℝ}
    (h : ∀ i ∈ s, Homog w (d i) (p i)) : Homog w (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using Homog.one rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
theorem Homog.deg (hf : Homog w d f) : Deg w d f :=
  fun m hm => (hf m hm).le
theorem Homog.low (hf : Homog w d f) : Low w d f :=
  fun m hm => (hf m hm).ge
theorem Homog.of (hg : Deg w d f) (hl : Low w d f) : Homog w d f :=
  fun m hm => le_antisymm (hg m hm) (hl m hm)
theorem High.low (hf : High w d f) : Low w d f :=
  fun m hm => (hf m hm).le
theorem Low.high (hf : Low w d f) (h : e < d) : High w e f :=
  fun m hm => h.trans_le (hf m hm)
theorem High.eq_zero (hf : High w d f) (hd : Deg w d f) : f = 0 := by
  by_contra h
  obtain ⟨m, hm⟩ := support_nonempty.mpr h
  exact (hf m hm).not_ge (hd m hm)
theorem Low.any (hw : ∀ i, 0 ≤ w i) : Low w 0 f :=
  fun m _ => weight_nonneg hw m
theorem High.mul_low (hf : High w d f) (hg : Low w e g) : High w (d + e) (f * g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add_of_lt_of_le hm hn
theorem Low.mul_high (hf : Low w d f) (hg : High w e g) : High w (d + e) (f * g) := by
  rw [mul_comm, add_comm]
  exact hg.mul_low hf
theorem High.mul_right (hf : High w d f) (hw : ∀ i, 0 ≤ w i) : High w d (f * g) := by
  rw [← add_zero d]
  exact hf.mul_low (Low.any hw)
theorem High.mul_left (hg : High w d g) (hw : ∀ i, 0 ≤ w i) : High w d (f * g) := by
  rw [mul_comm]
  exact hg.mul_right hw
theorem Low.mul_right (hf : Low w d f) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [← add_zero d]
  exact hf.mul (Low.any hw)
theorem Low.mul_left (hg : Low w d g) (hw : ∀ i, 0 ≤ w i) : Low w d (f * g) := by
  rw [mul_comm]
  exact hg.mul_right hw
theorem Deg.sub_weight (hf : Deg w d f) (hg : Low v e f) : Deg (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)
theorem Low.sub_weight (hf : Low w d f) (hg : Deg v e f) : Low (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)
theorem High.pow (hf : High w d f) {n : ℕ} (hn : 0 < n) : High w (n * d) (f ^ n) := by
  cases n with
  | zero => simp at hn
  | succ n =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ]
    exact (hf.low.pow n).mul_high hf
theorem deg_one_nat_iff (n : ℕ) : Deg 1 n f ↔ f.totalDegree ≤ n := by
  simp only [Deg, OnSupp, weight_one, Nat.cast_le, totalDegree, Finset.sup_le_iff]
  rfl
theorem Deg.total (f : MvPolynomial σ R) : Deg 1 f.totalDegree f :=
  (deg_one_nat_iff _).mpr le_rfl
theorem deg_one_iff (hd : 0 ≤ d) : Deg 1 d f ↔ (f.totalDegree : ℝ) ≤ d := by
  refine ⟨fun h => ?_, fun h => (Deg.total f).mono h⟩
  rw [← Nat.le_floor_iff hd, ← deg_one_nat_iff]
  intro m hm
  have hm' := h m hm
  rwa [weight_one, Nat.cast_le, Nat.le_floor_iff hd, ← weight_one]
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsSubst ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι : Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e : ℝ} {w : σ → ℝ} {m : σ →₀ ℕ} {f g : MvPolynomial σ R}
variable {v : τ → ℝ}
variable {c : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S} {j : σ → τ}
section
variable {F : Type*} [FunLike F (MvPolynomial σ R) (MvPolynomial τ S)]
  [RingHomClass F (MvPolynomial σ R) (MvPolynomial τ S)] {φ : F}
private theorem Deg.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Deg.prod fun i _ => (hx i).pow _
theorem Deg.subst_of_coeff
    (hc : ∀ m ∈ f.support, Deg v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Deg.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Deg.finsuppPow m hx)
theorem Deg.subst (hf : Deg w d f)
    (hc : ∀ r, Deg v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  refine Deg.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonneg.mpr (hf m hm))
private theorem Low.finsuppPow (m : σ →₀ ℕ)
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i ^ n)) := by
  rw [Finsupp.prod, map_prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, map_pow]
  exact Low.prod fun i _ => (hx i).pow _
theorem Low.subst_of_coeff
    (hc : ∀ m ∈ f.support, Low v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  rw [as_sum f, map_sum]
  refine Low.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Low.finsuppPow m hx)
theorem Low.subst (hf : Low w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  refine Low.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonpos.mpr (hf m hm))
theorem High.subst_of_coeff
    (hc : ∀ m ∈ f.support, High v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  rw [as_sum f, map_sum]
  refine High.sum fun m hm => ?_
  rw [monomial_eq, map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul_low (Low.finsuppPow m hx)
theorem High.subst (hf : High w d f)
    (hc : ∀ r, Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  refine High.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).high (sub_neg.mpr (hf m hm))
theorem Homog.subst_of_coeff
    (hc : ∀ m ∈ f.support, Homog v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) :=
  Homog.of (Deg.subst_of_coeff (fun m hm => (hc m hm).deg) (fun i => (hx i).deg))
    (Low.subst_of_coeff (fun m hm => (hc m hm).low) (fun i => (hx i).low))
theorem Homog.subst (hf : Homog w d f)
    (hc : ∀ r, Homog v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i, Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) := by
  refine Homog.subst_of_coeff (fun m hm => ?_) hx
  rw [hf m hm, sub_self]
  exact hc _
end
theorem Deg.eval₂Hom (hf : Deg w d f)
    (hc : ∀ r, Deg v 0 (c r)) (hx : ∀ i, Deg v (w i) (x i)) :
    Deg v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem Deg.aeval [Algebra R S] (hf : Deg w d f) (hx : ∀ i, Deg v (w i) (x i)) :
    Deg v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Deg.C le_rfl
  · simpa only [aeval_X]
theorem Deg.rename (hf : Deg w d f) (hj : ∀ i, v (j i) ≤ w i) :
    Deg v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Deg.C le_rfl
  · intro i; rw [rename_X]; exact Deg.X (hj i)
theorem Low.eval₂Hom (hf : Low w d f)
    (hc : ∀ r, Low v 0 (c r)) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem Low.aeval [Algebra R S] (hf : Low w d f) (hx : ∀ i, Low v (w i) (x i)) :
    Low v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]
theorem Low.rename (hf : Low w d f) (hj : ∀ i, w i ≤ v (j i)) :
    Low v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)
theorem High.eval₂Hom (hf : High w d f)
    (hc : ∀ r, Low v 0 (c r)) (hx : ∀ i, Low v (w i) (x i)) :
    High v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem High.aeval [Algebra R S] (hf : High w d f) (hx : ∀ i, Low v (w i) (x i)) :
    High v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]
theorem High.rename (hf : High w d f) (hj : ∀ i, w i ≤ v (j i)) :
    High v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)
theorem Homog.eval₂Hom (hf : Homog w d f)
    (hc : ∀ r, Homog v 0 (c r)) (hx : ∀ i, Homog v (w i) (x i)) :
    Homog v d (eval₂Hom c x f) := by
  apply hf.subst
  · simpa only [eval₂Hom_C]
  · simpa only [eval₂Hom_X']
theorem Homog.aeval [Algebra R S] (hf : Homog w d f) (hx : ∀ i, Homog v (w i) (x i)) :
    Homog v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C, MvPolynomial.algebraMap_apply]
    exact Homog.C rfl
  · simpa only [aeval_X]
theorem Homog.rename (hf : Homog w d f) (hj : ∀ i, v (j i) = w i) :
    Homog v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Homog.C rfl
  · intro i; rw [rename_X]; exact Homog.X (hj i)
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Ops ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}
section
open AddMonoidAlgebra
private theorem single_rees (f : MvPolynomial τ R) :
    (∀ a, Deg w a ((single d f).coeff a)) ↔ Deg w d f := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact Deg.zero
private def rees (w : τ → ℝ) :
    Subring (AddMonoidAlgebra (MvPolynomial τ R) ℝ) where
  carrier := {F | ∀ a, Deg w a (F.coeff a)}
  zero_mem' := fun _ => Deg.zero
  one_mem' := (single_rees (d := 0) 1).mpr (Deg.one le_rfl)
  add_mem' hx hy a := (hx a).add (hy a)
  neg_mem' hx a := (hx a).neg
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine Deg.sum fun b _ => ?_
    simpa using (hx b).mul (hy (-b+a))
variable [Fact p.Prime]
private theorem mem_witt_subring {A : Type*} [CommRing A] (S : Subring A) (z : W p s A) :
    z ∈ (W.map S.subtype).range ↔ ∀ j, z.slot j ∈ S := by
  constructor
  · rintro ⟨x,rfl⟩ j; exact (x.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨z.slot j, h j⟩, rfl⟩
private theorem wdeg_iff_rees : WDeg w d x ↔
    W.teich (single d (1 : MvPolynomial τ R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map (p := p) (s := s) (rees (R := R) w).subtype).range := by
  rw [mem_witt_subring]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (single_rees _).symm
theorem WDeg.add (hx : WDeg w d x) (hy : WDeg w d y) :
    WDeg w d (x + y) := by
  simp only [wdeg_iff_rees] at *
  rw [map_add, mul_add]
  exact add_mem hx hy
theorem WDeg.neg (hx : WDeg w d x) : WDeg w d (-x) := by
  simp only [wdeg_iff_rees] at *
  rw [map_neg, mul_neg _ (W.map (singleZeroRingHom (M := ℝ)) x)]
  exact neg_mem hx
theorem WDeg.mul (hx : WDeg w d x) (hy : WDeg w e y) :
    WDeg w (d+e) (x * y) := by
  simp only [wdeg_iff_rees] at *
  have h : single (d+e) (1 : MvPolynomial τ R) = single d 1 * single e 1 := by
    rw [single_mul_single, one_mul]
  rw [map_mul, h, map_mul, mul_mul_mul_comm]
  exact mul_mem hx hy
end
theorem wlow_iff_wdeg_neg : WLow w d x ↔ WDeg (-w) (-d) x := by
  simp only [WLow, Low, WDeg, Deg, OnSupp, weight_neg, neg_mul, neg_le_neg_iff]
theorem WHomog.deg (hx : WHomog w d x) : WDeg w d x := fun j => (hx j).deg
theorem WHomog.low (hx : WHomog w d x) : WLow w d x := fun j => (hx j).low
theorem WHomog.of (hx : WDeg w d x) (hl : WLow w d x) : WHomog w d x :=
  fun j => .of (hx j) (hl j)
theorem WDeg.mono (hx : WDeg w d x) (h : d ≤ e) : WDeg w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))
theorem WLow.mono (hx : WLow w d x) (h : e ≤ d) : WLow w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))
theorem WLow.any (hw : ∀ i, 0 ≤ w i) : WLow w 0 x := by
  intro j
  rw [zero_mul]
  exact Low.any hw
variable [Fact p.Prime]
theorem WLow.add (hx : WLow w d x) (hy : WLow w d y) : WLow w d (x + y) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.add hy
theorem WLow.neg (hx : WLow w d x) : WLow w d (-x) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.neg
theorem WLow.mul (hx : WLow w d x) (hy : WLow w e y) : WLow w (d+e) (x * y) := by
  simp only [wlow_iff_wdeg_neg] at *
  rw [neg_add]
  exact hx.mul hy
theorem WHomog.add (hx : WHomog w d x) (hy : WHomog w d y) : WHomog w d (x + y) :=
  .of (hx.deg.add hy.deg) (hx.low.add hy.low)
theorem WHomog.neg (hx : WHomog w d x) : WHomog w d (-x) :=
  .of hx.deg.neg hx.low.neg
theorem WHomog.mul (hx : WHomog w d x) (hy : WHomog w e y) : WHomog w (d+e) (x * y) :=
  .of (hx.deg.mul hy.deg) (hx.low.mul hy.low)
variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}
private theorem prod_aux {M : Type*} [CommMonoid M] {f : ι → M} {c : ι → ℝ}
    {B : ℝ → M → Prop} (hmul : ∀ {x y d e}, B d x → B e y → B (d+e) (x * y))
    (hone : B 0 1) (h : ∀ i ∈ t, B (c i) (f i)) :
    B (∑ i ∈ t, c i) (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hone
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact hmul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
@[simp] theorem WDeg.zero : WDeg w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Deg.zero
theorem WDeg.sub (hx : WDeg w d x) (hy : WDeg w d y) : WDeg w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem WDeg.sum (h : ∀ i ∈ t, WDeg w d (z i)) : WDeg w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WDeg.add) WDeg.zero h
theorem WDeg.map_C {x : W p s R} : WDeg w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Deg.C le_rfl
theorem WDeg.one : WDeg w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WDeg.map_C
theorem WDeg.prod {c : ι → ℝ} (h : ∀ i ∈ t, WDeg w (c i) (z i)) :
    WDeg w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WDeg.mul WDeg.one h
theorem WDeg.pow (hx : WDeg w d x) (n : ℕ) : WDeg w (n * d) (x ^ n) := by
  simpa using WDeg.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
@[simp] theorem WLow.zero : WLow w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Low.zero
theorem WLow.sub (hx : WLow w d x) (hy : WLow w d y) : WLow w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem WLow.sum (h : ∀ i ∈ t, WLow w d (z i)) : WLow w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WLow.add) WLow.zero h
theorem WLow.map_C {x : W p s R} : WLow w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Low.C le_rfl
theorem WLow.one : WLow w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WLow.map_C
theorem WLow.prod {c : ι → ℝ} (h : ∀ i ∈ t, WLow w (c i) (z i)) :
    WLow w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WLow.mul WLow.one h
theorem WLow.pow (hx : WLow w d x) (n : ℕ) : WLow w (n * d) (x ^ n) := by
  simpa using WLow.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
@[simp] theorem WHomog.zero : WHomog w d (0 : W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Homog.zero
theorem WHomog.sub (hx : WHomog w d x) (hy : WHomog w d y) : WHomog w d (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
theorem WHomog.sum (h : ∀ i ∈ t, WHomog w d (z i)) : WHomog w d (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => WHomog.add) WHomog.zero h
theorem WHomog.map_C {x : W p s R} : WHomog w 0 (W.map C x) := by
  intro j; rw [zero_mul, W.slot_map]; exact Homog.C rfl
theorem WHomog.one : WHomog w 0 (1 : W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WHomog.map_C
theorem WHomog.prod {c : ι → ℝ} (h : ∀ i ∈ t, WHomog w (c i) (z i)) :
    WHomog w (∑ i ∈ t, c i) (∏ i ∈ t, z i) :=
  prod_aux WHomog.mul WHomog.one h
theorem WHomog.pow (hx : WHomog w d x) (n : ℕ) : WHomog w (n * d) (x ^ n) := by
  simpa using WHomog.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
theorem WDeg.teich {f : MvPolynomial τ R} (hf : Deg w d f) :
    WDeg w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Deg.zero
omit [Fact p.Prime] in
theorem WDeg.slot_zero [NeZero s] (hx : WDeg w d x) :
    Deg w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
theorem WDeg.add_weight {w' : τ → ℝ} (hx : WDeg w d x) (hx' : WDeg w' e x) :
    WDeg (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
theorem WDeg.scaled (hx : WDeg w d x) {c : ℝ} (hc : 0 ≤ c) :
    WDeg (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc
theorem WLow.teich {f : MvPolynomial τ R} (hf : Low w d f) :
    WLow w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Low.zero
omit [Fact p.Prime] in
theorem WLow.slot_zero [NeZero s] (hx : WLow w d x) :
    Low w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
theorem WLow.add_weight {w' : τ → ℝ} (hx : WLow w d x) (hx' : WLow w' e x) :
    WLow (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
theorem WLow.scaled (hx : WLow w d x) {c : ℝ} (hc : 0 ≤ c) :
    WLow (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc
theorem WHomog.teich {f : MvPolynomial τ R} (hf : Homog w d f) :
    WHomog w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Homog.zero
omit [Fact p.Prime] in
theorem WHomog.slot_zero [NeZero s] (hx : WHomog w d x) :
    Homog w d (x.slot 0) := by simpa using hx 0
omit [Fact p.Prime] in
theorem WHomog.add_weight {w' : τ → ℝ} (hx : WHomog w d x) (hx' : WHomog w' e x) :
    WHomog (w + w') (d + e) x := by
  intro j; rw [add_mul]; exact (hx j).add_weight (hx' j)
omit [Fact p.Prime] in
theorem WHomog.scaled (hx : WHomog w d x) (c : ℝ) :
    WHomog (c • w) (c * d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled c
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Energy ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R ι : Type*} [CommRing R]
variable {w : τ → ℝ} {d e : ℝ}
variable {x y : W p s (MvPolynomial τ R)}
namespace WEnergy
variable [Fact p.Prime]
theorem trunc (hx : WEnergy w x) (j : Fin s) :
    WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x) := by
  intro i
  rw [W.slot_trunc]
  refine (hx _).mono ?_
  rw [Fin.val_castLE]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
    (pow_nonneg (Nat.cast_nonneg _) _)
theorem of_trunc (h : ∀ j : Fin s, WDeg w j.val (W.trunc (t := j.val + 1) j.isLt x)) :
    WEnergy w x :=
  fun j => h j (Fin.last _)
theorem add (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x + y) := by
  refine of_trunc fun j => ?_
  rw [map_add]; exact (hx.trunc j).add (hy.trunc j)
theorem neg (hx : WEnergy w x) : WEnergy w (-x) := by
  refine of_trunc fun j => ?_
  rw [map_neg]; exact (hx.trunc j).neg
theorem sub (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg
omit [Fact p.Prime] in
theorem of_deg_zero (h : WDeg w 0 x) : WEnergy w x :=
  fun j => h.mono (Nat.cast_nonneg j.val) j
@[simp] theorem zero : WEnergy w (0 : W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.zero
theorem map_C {x : W p s R} : WEnergy w (W.map C x) :=
  of_deg_zero WDeg.map_C
theorem one : WEnergy w (1 : W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.one
variable {t : Finset ι} {z : ι → W p s (MvPolynomial τ R)}
theorem sum (h : ∀ i ∈ t, WEnergy w (z i)) : WEnergy w (∑ i ∈ t, z i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h
omit [Fact p.Prime] in
theorem single {i : ℕ} {f : MvPolynomial τ R} (hf : Deg w (i * (p:ℝ)^i) f) :
    WEnergy w (W.single (p := p) (s := s) i f) := by
  intro j; rw [W.slot_single]
  split
  · subst i; exact hf
  · exact Deg.zero
variable [CharP R p]
theorem mul (hx : WEnergy w x) (hy : WEnergy w y) : WEnergy w (x * y) := by
  rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
  refine sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum fun j _ => ?_
  rw [W.single_mul_single]
  apply single
  rw [Nat.cast_add, pow_add, add_mul]
  refine Deg.mul ?_ ?_
  · convert (hx i).pow (p^j.val) using 1
    rw [Nat.cast_pow]
    ring
  · convert (hy j).pow (p^i.val) using 1
    rw [Nat.cast_pow]
    ring
theorem prod (h : ∀ i ∈ t, WEnergy w (z i)) : WEnergy w (∏ i ∈ t, z i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h
theorem pow (hx : WEnergy w x) (n : ℕ) : WEnergy w (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hx
end WEnergy
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} {σ τ R S : Type*} [CommRing R] [CommRing S]
variable {v : σ → ℝ} {w : τ → ℝ} {d : ℝ}
theorem wt_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ wt p i :=
  pow_nonneg (Nat.cast_nonneg _) _
theorem wt_pos (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 0 < wt p i :=
  pow_pos (Nat.cast_pos.mpr (Fact.out (p := p.Prime)).pos) _
theorem one_le_wt (p : ℕ) [Fact p.Prime] (i : σ × Fin s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out (p := p.Prime)).one_lt.le)
theorem energy_nonneg (p : ℕ) (i : σ × Fin s) : 0 ≤ energy p i :=
  mul_nonneg (Nat.cast_nonneg _) (wt_nonneg p i)
theorem scaledWt_nonneg (p : ℕ) (hv : ∀ i, 0 ≤ v i) (i : σ × Fin s) :
    0 ≤ scaledWt p v i :=
  mul_nonneg (hv _) (wt_nonneg p i)
section
variable [Algebra R S]
variable {i : σ} {f : WP σ s R} {v' : σ × Fin s → ℝ}
variable {x : σ → W p s (MvPolynomial τ S)}
theorem WDeg.wx_scaled :
    WDeg (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl
protected theorem WDeg.wx :
    WDeg (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Deg.X le_rfl
protected theorem Deg.waeval (hf : Deg v' d f)
    (hx : ∀ i j, Deg w (v' (i, j)) ((x i).slot j)) :
    Deg w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem Deg.waeval_scaled (hf : Deg (scaledWt p v) d f)
    (hx : ∀ i, WDeg w (v i) (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx
theorem Deg.waeval_wt (hf : Deg (wt p) d f)
    (hx : ∀ i, WDeg w 1 (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
theorem WLow.wx_scaled :
    WLow (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Low.X le_rfl
protected theorem WLow.wx :
    WLow (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Low.X le_rfl
protected theorem Low.waeval (hf : Low v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    Low w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem Low.waeval_scaled (hf : Low (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval hx
theorem Low.waeval_wt (hf : Low (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
protected theorem High.waeval (hf : High v' d f)
    (hx : ∀ i j, Low w (v' (i, j)) ((x i).slot j)) :
    High w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem High.waeval_scaled (hf : High (scaledWt p v) d f)
    (hx : ∀ i, WLow w (v i) (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval hx
theorem High.waeval_wt (hf : High (wt p) d f)
    (hx : ∀ i, WLow w 1 (x i)) :
    High w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
theorem WHomog.wx_scaled :
    WHomog (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Homog.X rfl
protected theorem WHomog.wx :
    WHomog (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Homog.X rfl
protected theorem Homog.waeval (hf : Homog v' d f)
    (hx : ∀ i j, Homog w (v' (i, j)) ((x i).slot j)) :
    Homog w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
theorem Homog.waeval_scaled (hf : Homog (scaledWt p v) d f)
    (hx : ∀ i, WHomog w (v i) (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval hx
theorem Homog.waeval_wt (hf : Homog (wt p) d f)
    (hx : ∀ i, WHomog w 1 (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt, one_mul] using hx i j
protected theorem WEnergy.wx :
    WEnergy (energy p) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl
theorem Deg.waeval_energy (hf : Deg (energy p) d f)
    (hx : ∀ i, WEnergy w (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx
end
variable [Fact p.Prime] {f : WP σ s R}
protected theorem Deg.shift (hf : Deg (wt p) d f) (z : σ → W p s R) :
    Deg (wt p) d (Witt.shift z f) :=
  hf.waeval_wt fun _ => (WDeg.map_C.mono zero_le_one).add WDeg.wx
theorem Deg.shift_scaled (hf : Deg (scaledWt p v) d f)
    (hv : ∀ i, 0 ≤ v i) (z : σ → W p s R) :
    Deg (scaledWt p v) d (Witt.shift z f) :=
  hf.waeval_scaled fun _ => (WDeg.map_C.mono (hv _)).add WDeg.wx_scaled
theorem Deg.shift_energy (hf : Deg (energy p) d f) (z : σ → W p s R) :
    Deg (energy p) d (Witt.shift z f) :=
  hf.waeval_energy fun _ => WEnergy.map_C.add WEnergy.wx
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Count.PullBounds ===
section
section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
  {f : WP (Fin 2) s R} {d : ℝ}
lemma slotwise_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (i : Fin 2) :
    WHomog (wt p) 1 ((c.map (W.map C)).mulVec wx i) := by
  rw [← zero_add (1 : ℝ)]
  exact WHomog.sum fun _ _ => WHomog.map_C.mul WHomog.wx
lemma deg_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (hf : Deg (wt p) d f) :
    Deg (wt p) d (pull c f) :=
  hf.waeval_wt fun i => (slotwise_pull c i).deg
lemma homog_pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) (hf : Homog (wt p) d f) :
    Homog (wt p) d (pull c f) :=
  hf.waeval_wt (slotwise_pull c)
lemma energy_pull [CharP R p] (c : Matrix (Fin 2) (Fin 2) (W p s R))
    (hf : Deg (energy p) d f) :
    Deg (energy p) d (pull c f) :=
  hf.waeval_energy fun _ => WEnergy.sum fun _ _ => WEnergy.map_C.mul WEnergy.wx
end OAI.NumberTheory.ABC.Count
end

-- === MOD: OAI.NumberTheory.ABC.Count.Recipe ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] {f : WP (Fin 2) s R} {ε D L : ℝ}
lemma homog_pow (hf : Homog (wt p) D f) (e : ℕ) :
    Homog (powWt p e) (e * D) (powX p e f) := by
  have h0 : WHomog (powWt p e) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Homog.X (by simp [powWt, wt])
  refine (hf.scaled (e:ℝ)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Homog.X (by simp [powWt])
lemma low_pow (hf : Low (xWt p) D f) (e : ℕ) :
    Low (xWt p) (e * D) (powX p e f) := by
  have h0 : WLow (xWt p) 1
      (wx 0 : W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul, slot_wx]
    exact Low.X (by simp [xWt, wt])
  refine (hf.scaled (Nat.cast_nonneg e)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [xWt, wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, slot_wx]
    exact Low.X (by simp [xWt])
variable [CharP R p]
lemma energy_pow (hf : Deg (energy p) D f) (e : ℕ) :
    Deg (energy p) D (powX p e f) :=
  hf.waeval_energy (Fin.forall_fin_two.mpr ⟨WEnergy.wx.pow e, WEnergy.wx⟩)
variable [NeZero s]
omit [Fact p.Prime] in
lemma xBase_eq (m : Exps s) :
    Finsupp.weight xBase m = (m (0, 0) : ℝ) := by
  have hw : (xBase : Slot s → ℝ) = Pi.single (0, 0) 1 := by
    ext i; simp [xBase, Pi.single_apply]
  rw [hw, Finsupp.weight_single_index, nsmul_eq_mul, mul_one]
lemma strong_of_vanish (hε : 0 < ε) (hD : 0 ≤ D)
    (hd : Homog (wt p) D f) (henergy : Deg (energy p) L f)
    (h : ∀ e m, Violation p ε D L e m → (powX p e f).coeff m = 0) :
    Strong p ε D f := by
  have hok (e) (he : 0 < e) (m) (hm : m ∈ (powX p e f).support) :
      ¬ (if e = 1 then Finsupp.weight (xWt p) m < target ε D
        else e * target ε D ≤ Finsupp.weight (xWt p) m ∧ (m (0, 0):ℝ) < charge ε D e) :=
    fun hbad => (mem_support_iff.mp hm) (h e m
      ⟨he, homog_pow hd e m hm, energy_pow henergy e m hm, hbad⟩)
  have hx : Low (xWt p) (target ε D) f := by
    intro m hm
    exact le_of_not_gt fun hbad => hok 1 zero_lt_one m (by simpa using hm) (by simpa using hbad)
  refine ⟨hx, fun e he m hm => ?_⟩
  change charge ε D e ≤ Finsupp.weight xBase m
  rw [xBase_eq]
  by_cases he' : e = 1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    simpa [charge] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hD
  · have := hok e he m hm
    rw [if_neg he'] at this
    exact le_of_not_gt fun hbad => this ⟨low_pow hx e m hm, hbad⟩
universe u
theorem recipe {K : ℝ} {T : ℕ}
    (hD : D = T * (p:ℝ)^(s-1)) (hscale : 120 * K ≤ (ε * Real.log s)^2)
    (hs : 2 ≤ s) (hT : s^6 ≤ T) (hε : 0 < ε) (hε' : ε ≤ 1/100) (hK : 1 ≤ K) :
    ∃ (U : Finset (Fin 2 × Fin s →₀ ℕ)) (B : Finset (ℕ × (Fin 2 × Fin s →₀ ℕ))),
      K * B.card < U.card ∧
      (∀ m ∈ U, Finsupp.weight (wt p) m = D) ∧
      ∀ {R : Type u} [CommRing R] [CharP R p] (f : WP (Fin 2) s R), f.support ⊆ U →
        ∀ c : Matrix (Fin 2) (Fin 2) (W p s R),
          (∀ q ∈ B, (powX p q.1 (pull c f)).coeff q.2 = 0) →
          Strong p ε D (pull c f) := by
  let d := T * p^(s-1)
  have hDd : D = (d:ℝ) := by simp [d, hD]
  rw [hDd]
  have hd : s^2 * p^(s-1) ≤ d := Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 2 ≤ 6)).trans hT)
  obtain ⟨L, U, B, hcount, hU, hB⟩ := packing (Fact.out (p := p.Prime)).pos hs hε hε' hK hscale hd
  refine ⟨U, B, hcount, fun m hm => (hU m hm).1, ?_⟩
  intro R _ _ f hf c h
  apply strong_of_vanish (L:=L) hε (Nat.cast_nonneg _)
  · exact homog_pull c (fun m hm => (hU m (hf hm)).1)
  · exact energy_pull c (fun m hm => (hU m (hf hm)).2)
  · exact fun e m hbad => h (e, m) ((hB e m).mp hbad)
end OAI.NumberTheory.ABC.Count
end

-- === MOD: OAI.NumberTheory.ABC.Count.Main ===
section
section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial
theorem solve {σ ι K : Type*} [Field K] [Fintype ι] {U : Finset (σ →₀ ℕ)}
    (h : Fintype.card ι < U.card) (ℓ : ι → MvPolynomial σ K →ₗ[K] K) :
    ∃ f, f ≠ 0 ∧ f.support ⊆ U ∧ ∀ i, ℓ i f = 0 := by
  let b : Module.Basis U K _ := basisRestrictSupport K (U : Set (σ →₀ ℕ))
  have := Module.Finite.of_basis b
  let T := (LinearMap.pi ℓ).domRestrict (restrictSupport K (U : Set (σ →₀ ℕ)))
  have hker : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_eq_card_basis b,
      Fintype.card_coe]
  obtain ⟨f, hf, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨f, fun he => hne (Subtype.ext he), f.property,
    fun i => congrFun (LinearMap.mem_ker.mp hf) i⟩
theorem auxBound : AuxBound := by
  intro p s T _ _ K _ _ ι _ ε D hD hscale hs hT hε hε' c
  have hsq : 120 * (1 + (Fintype.card ι : ℝ)) ≤ (ε * Real.log s)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hscale 2)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  obtain ⟨U, B, hcard, hU, hB⟩ := recipe.{0} hD hsq hs hT hε hε'
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h : Fintype.card (ι × B) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe]
    rw [add_mul] at hcard
    exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hcard
  let ℓ : ι × B → WP (Fin 2) s K →ₗ[K] K := fun (i, q) =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (c i)).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := solve h ℓ
  exact ⟨f, hf, fun m hm => hU m (hsupp hm),
    fun i => hB f hsupp (c i) fun q hq => hkill (i, ⟨q, hq⟩)⟩
end OAI.NumberTheory.ABC.Count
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

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction
public structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d
variable {σ τ : Type*} {d : ℕ}
namespace Mon
public instance : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩
@[simp] lemma val_zero : (0 : Mon σ d).val = 0 := rfl
theorem ext {x y : Mon σ d} (h : x.val = y.val) : x = y := by cases x; cases y; cases h; rfl
theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext
public def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩
public instance [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm
public instance [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq
public instance : Inhabited (Mon σ d) := ⟨0⟩
theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le
theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; apply Mon.ext; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf
end Mon
public def evalVec {R : Type*} [CommMonoid R] (d : ℕ) (x : σ → R) : Mon σ d → R :=
  fun m => m.val.prod (fun i n => x i ^ n)
open MvPolynomial
variable {R : Type*} [CommSemiring R]
public def subMat {I J : Type*} (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    (f : τ → MvPolynomial σ R) : Matrix I J R :=
  .of fun i j => coeff (inp j) ((out i).prod fun k n => f k ^ n)
variable [Fintype σ]
public def affine (M : Matrix τ σ R) (b : τ → R) (i : τ) : MvPolynomial σ R :=
  (∑ j, C (M i j) * X j) + C (b i)
public def affMat (d : ℕ) (M : Matrix τ σ R) (b : τ → R) : Matrix (Mon τ d) (Mon σ d) R :=
  subMat Mon.val Mon.val (affine M b)
end OAI.NumberTheory.Transcendence.PolyAction
end

-- === MOD: OAI.NumberTheory.Transcendence.PolyAction.Defs ===
section

end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse ===
section
section
noncomputable section
variable {σ : Type*}
namespace Finsupp
 theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm
public def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose
variable (n k : σ →₀ ℕ)
theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _
theorem choose_fintype [Fintype σ] : n.choose k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)
@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]
theorem choose_single (i : σ) (m : ℕ) : n.choose (single i m) = (n i).choose m := by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp
variable {n k}
theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi
@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)
theorem choose_symm (h : k ≤ n) : n.choose (n - k) = n.choose k := by
  rw [choose_of_support_subset _ _ support_tsub, choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)
theorem choose_symm_add : (n + k).choose n = (n + k).choose k := by
  rw [← choose_symm (show k ≤ n + k from le_add_self), add_tsub_cancel_right]
theorem choose_mul {s : σ →₀ ℕ} (hs : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs), choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply, tsub_apply, Nat.choose_mul (hs i)]
variable (n k)
theorem choose_le_two_pow : n.choose k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]
theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]
end Finsupp
namespace MvPolynomial
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)
public def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i
@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..
@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..
public def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap
@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl
@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff
theorem hasse_mul [DecidableEq σ] :
    hasse k (p * q) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, hasse ij.1 p * hasse ij.2 q := by
  rw [← coeff_hasseSeries, map_mul, coeff_mul_apply]
  rfl
theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]
theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]
theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]
theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]
theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [if_neg hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]
@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]
@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]
theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply
theorem hasse_hasse :
    hasse k (hasse n p) = (k + n).choose n • hasse (k + n) p := by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((k + n).choose n • hasse (k + n) p)
  rw [coeff_hasse, coeff_hasse, coeff_smul_apply, coeff_hasse, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, add_assoc, mul_comm ((k + n).choose n),
    Finsupp.choose_mul le_add_self, ← add_assoc, add_tsub_cancel_right, add_tsub_cancel_right,
    mul_comm ((i + k).choose k)]
theorem hasse_comm : hasse k (hasse n p) = hasse n (hasse k p) := by
  rw [hasse_hasse, hasse_hasse, add_comm k n, Finsupp.choose_symm_add]
theorem hasse_map (f : R →+* S) :
    hasse k (map f p) = map f (hasse k p) := by
  ext; simp [coeff_hasse, coeff_map_apply]
theorem hasseSeries_map (f : R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p) := by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries, hasse_map, coeff_map_apply, coeff_hasseSeries]
section Support
variable {k n p}
theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)
theorem exists_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : ∃ n ∈ p.support, k ≤ n := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  exact ⟨_, mem_support_of_mem_support_hasse hn, le_add_self⟩
theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem hasse_eq_zero_of_lt (h : p.totalDegree < k.degree) : hasse k p = 0 := by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)
variable (k p)
theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem degreeOf_hasse_le (i : σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))
theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)
end Support
section Taylor
theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp
  exact RingHom.congr_fun this p
theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]
theorem eval_add_vars (a b : σ → R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b
theorem aeval_add_vars [Algebra R S] (a b : σ → S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b
theorem bind₁_add {τ : Type*} (a b : σ → MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support, bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b
theorem bind₁_X_add (b : σ → MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support, hasse k p * k.prod fun i n => b i ^ n := by
  rw [bind₁_add, bind₁_X_left]; rfl
end Taylor
section Translate
public def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i
variable (a b : σ → R)
@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..
@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..
@[simp] theorem MvPolynomial.translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp
theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]
theorem MvPolynomial.translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl
theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl
theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b
theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]
theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]
@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]
theorem hasse_translate : hasse k (translate a p) = translate a (hasse k p) := by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse, coeff_translate, coeff_translate, hasse_hasse, map_nsmul, nsmul_eq_mul]
theorem translate_eq_sum : translate a p =
    ∑ k ∈ (hasseSeries p).support, (k.prod fun i n => a i ^ n) • hasse k p := by
  rw [translate, show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm, bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    exact mul_comm ..
theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]
theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)
end Translate
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Form ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.Transcendence.PolyAction MvPolynomial
variable {σ : Type} {E : ℕ}
public def powIdx (x : Fin E) : ℕ := x.val + 1
lemma powIdx_pos (x : Fin E) : 0 < powIdx x := Nat.succ_pos _
lemma powIdx_le (x : Fin E) : powIdx x ≤ E := x.isLt
public structure Form (σ : Type) (E : ℕ) where
  g : Fin 3 → Fin E → MvPolynomial σ ℤ
  n : Fin 3 → Fin E → ℕ
  K : ℕ
  deg : ∀ ℓ x, (g ℓ x).totalDegree ≤ n ℓ x
  bound : ∀ ℓ, ∑ x, powIdx x * n ℓ x ≤ K
public def quota (ε : ℝ) (T : ℕ) (x : Fin E) : ℕ :=
  ⌊T * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x)⌋₊
public def quota' (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota ε T x - 2 * J
namespace Form
variable (F : Form σ E) (ε : ℝ) (T J : ℕ)
public def a (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ powIdx x
public def k (ℓ : Fin 3) : ℕ :=
  ∑ x, powIdx x * F.n ℓ x
lemma k_le (ℓ : Fin 3) : F.k ℓ ≤ F.K := F.bound ℓ
public def mu (ε : ℝ) (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.K - ((F.K : ℝ) - F.k 0) * (1/2 - ε)
  else F.K
public def h (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : MvPolynomial σ ℤ :=
  ∏ x, F.g ℓ x ^ quota' ε T J x
public def degH (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ∑ x, quota' ε T J x * F.n ℓ x
public def L (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : ℕ :=
  ⌈F.mu ε ℓ * T - F.degH ε T J ℓ⌉₊ + T
lemma T_le_L (ℓ : Fin 3) : T ≤ F.L ε T J ℓ := Nat.le_add_left _ _
public abbrev Row (ε : ℝ) (T J : ℕ) : Type := Σ ℓ : Fin 3, Mon σ (F.L ε T J ℓ)
public def S (ε : ℝ) (T J : ℕ) (z : σ → ℤ) (ℓ : Fin 3) :
    Matrix (F.Row ε T J) (Mon σ J) ℤ :=
  .of fun r j =>
    if r.1 = ℓ then
      (MvPolynomial.translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
    else 0
lemma S_apply (z : σ → ℤ) (ℓ : Fin 3) (r : F.Row ε T J) (j : Mon σ J) :
    F.S ε T J z ℓ r j =
      if r.1 = ℓ then
        (MvPolynomial.translate z (F.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
      else 0 := rfl
end Form
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ResidualCondition ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial OAI.NumberTheory.ABC.Witt
public def evalU (p s : ℕ) [NeZero s] {σ : Type} :
    MvPolynomial σ ℤ →+* WP σ s (ZMod p) :=
  eval₂Hom (Int.castRingHom _) fun j => X (j, 0) ^ (p ^ (s - 1))
public def HasResidual (p s : ℕ) [Fact p.Prime] [NeZero s] {σ ι : Type} {E : ℕ}
    (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (z : ι → σ → ℤ) (iStar : ι) : Prop :=
  let P := (p : ℝ) ^ (s - 1)
  let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
  ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ : Fin 3, ∃ R : WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ * T - ∑ e, (quota ε T e : ℝ) * F.n ℓ e) * P) R ∧
      Deg (energy p) (((s : ℝ) - 1) * (T * P)) R ∧
      ∀ i, Jet (zw i) (ρ * (T * P))
        Φ ((∏ e, evalU p s (F.g ℓ e) ^ quota ε T e) * R)
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Directions ===
section
section
namespace OAI.NumberTheory.ABC.Rational
variable {R : Type*} [Ring R]
public def fromDir : Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, -1; 0, 1]]
theorem fromDir_rightInverse (ℓ : Fin 3) : ∃ d, fromDir (R := R) ℓ * d = 1 := by
  refine ⟨![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 1]] ℓ, ?_⟩
  fin_cases ℓ <;> simp [fromDir, Matrix.one_fin_two]
public def complementCoord : Fin 3 → Fin 3 := ![1, 0, 1]
public def discrepancy (a : Fin 3 → R) (ℓ : Fin 3) : R :=
  if ℓ = 2 then (a 0 + a 1) - a 2 else 0
variable {S T : Type*} [Ring S] [Ring T]
theorem fromDir_corrected (ℓ : Fin 3) (f : R →+* T) (g : S →+* T) (a : Fin 3 → S) :
    ((fromDir ℓ).map f).mulVec
      ![g (a ℓ) + g (discrepancy a ℓ), g (a (complementCoord ℓ))] =
      ![g (a 0), g (a 1)] := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fromDir, complementCoord, discrepancy]
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Vanishing.Statement ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial Filter
public def StabilityLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {R σ : Type} [CommRing R] [CharP R p]
    {w : σ → ℝ}, (∀ i, 0 ≤ w i) →
    ∀ {e : ℕ}, 0 < e → e < p →
    ∀ {b : ℝ} {f : WP (Fin 2) s R}, Low xBase b (powX p e f) →
    ∀ {G Z Δ Y : W p s (MvPolynomial σ R)}, Low w 1 (W.base G) → WLow w (e*s) Δ →
    Low w b (waeval ![G^e * Z + Δ, Y] f)
section
variable {s : ℕ} [NeZero s] {R ι : Type*} [CommRing R]
public def DirGood (p : ℕ) [Fact p.Prime] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε) * D) f ∧ ∀ e : ℕ, 0 < e → e < p →
    Low xBase ((((e : ℝ) - 1)/2 - (3/2) * ε * e) * D) (powX p e f)
public def TargetGood {p : ℕ} [Fact p.Prime] (ε D : ℝ)
    (c : ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f : WP (Fin 2) s R) : Prop :=
  Deg (wt p) D f ∧ ∀ i, DirGood p ε D (pull (c i) f)
end
public def zBad (s T₀ : ℕ) : ℕ := (8*T₀)^(2^s)
public def TargetLemma : Prop :=
  ∀ {s T₀ : ℕ} [NeZero s] {ε : ℝ} {ι : Type} [Fintype ι],
    12 + 8 * (Fintype.card ι : ℝ) ≤ ε * Real.log s → 2 ≤ s → s^6 ≤ T₀ →
    0 < ε → ε ≤ 1/100 → 2 * (s : ℝ) ≤ ε * T₀ →
    ∀ᶠ p : ℕ in atTop,
      ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
        (c : ι → Matrix (Fin 2) (Fin 2) (W p s K)),
        (∀ i, ∃ d : Matrix (Fin 2) (Fin 2) (W p s K), c i * d = 1) →
        ∃ S : Finset K, S.card ≤ zBad s T₀ ∧
          ∀ x y : W p s K, y.slot 0 ≠ 0 → x.slot 0 / y.slot 0 ∉ S →
          ∀ T : ℕ, T₀ ∣ T →
            ∃ f, TargetGood ε (T * (p:ℝ)^(s-1)) c f ∧ waeval ![x,y] f ≠ 0
end OAI.NumberTheory.ABC.Vanishing
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ResidualLemma ===
section
section
namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial OAI.NumberTheory.ABC.Witt Vanishing
public def ResidualLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {ε ρ : ℝ}, (s : ℝ) * ρ ≤ ε / 2 →
    ∀ {σ ι : Type} {E T : ℕ} (F : Form σ E), E < p →
    ∀ {z : ι → σ → ℤ} {iStar : ι},
      (∀ i, eval (z i) (F.a 0) + eval (z i) (F.a 1) = eval (z i) (F.a 2)) →
    ∀ {f : WP (Fin 2) s (ZMod p)},
      TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f →
      waeval (p := p) (A := ZMod p)
        ![eval (z iStar) (F.a 0), eval (z iStar) (F.a 1)] f ≠ 0 →
      HasResidual p s F ε ρ T z iStar
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Witt.AxisPowers ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem Deg.divMonomial {w : σ → ℝ} {d : ℝ} {f : MvPolynomial σ R} (hf : Deg w d f)
    (m : σ →₀ ℕ) :
    Deg w (d - Finsupp.weight w m) (divMonomial f m) := by
  intro n hn
  rw [support_divMonomial, Finset.mem_preimage] at hn
  rw [le_sub_iff_add_le, add_comm, ← map_add]
  exact hf _ hn
variable {ι : Type*} [Fintype ι]
public def divAxes (f : MvPolynomial σ R) (v : ι → σ) (b : ι → ℕ) : MvPolynomial σ R :=
  divMonomial f (∑ i, Finsupp.single (v i) (b i))
theorem Deg.divAxes {w : σ → ℝ} {d : ℝ} {f : MvPolynomial σ R} (hf : Deg w d f)
    (v : ι → σ) (b : ι → ℕ) :
    Deg w (d - ∑ i, b i * w (v i)) (divAxes f v b) := by
  simpa only [Witt.divAxes, map_sum, Finsupp.weight_single, nsmul_eq_mul] using
    hf.divMonomial (∑ i, Finsupp.single (v i) (b i))
theorem prod_mul_divAxes {f : MvPolynomial σ R} {v : ι → σ} {b : ι → ℕ}
    (hv : Function.Injective v) (hb : ∀ m ∈ f.support, ∀ i, b i ≤ m (v i)) :
    (∏ i, X (v i) ^ b i) * divAxes f v b = f := by
  classical
  let e : σ →₀ ℕ := ∑ i, Finsupp.single (v i) (b i)
  have he (m : σ →₀ ℕ) (hm : m ∈ f.support) : e ≤ m := by
    intro j
    simp only [e, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases h : ∃ i, v i = j
    · obtain ⟨i, rfl⟩ := h
      simpa [hv.eq_iff] using hb _ hm i
    · simp [not_exists.mp h]
  have hz : modMonomial f e = 0 := by
    ext m
    rw [coeff_zero]
    by_cases h : e ≤ m
    · exact coeff_modMonomial_of_le f h
    · rw [coeff_modMonomial_of_not_le f h]
      exact not_not.mp (mt mem_support_iff.mpr (mt (he m) h))
  simpa only [hz, add_zero, e, monomial_sum_one, divAxes, X_pow_eq_monomial] using
    divMonomial_add_modMonomial f e
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Residual.Formal ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Residual
open OAI.NumberTheory.ABC.Witt MvPolynomial
public inductive Var (ι : Type*)
  | factor (i : ι)
  | inc
  | other
variable {s : ℕ} {ι R : Type*}
namespace Var
public def assign (g : ι → R) (inc other : R) : Var ι → R
  | .factor i => g i
  | .inc => inc
  | .other => other
public def base [NeZero s] (i : ι) : Var ι × Fin s := (.factor i, 0)
end Var
public def incWt (p : ℕ) : Var ι × Fin s → ℝ :=
  scaledWt p (Var.assign 0 1 0)
variable (p : ℕ) [Fact p.Prime] [Fintype ι] [CommRing R]
public def formal (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  waeval (p := p)
    ![(∏ i, wx (.factor i) ^ e i) + wx .inc, wx .other] f
public def kept (r : ℝ) (e : ι → ℕ) (f : WP (Fin 2) s R) : WP (Var ι) s R :=
  keep (fun m => Finsupp.weight (incWt p) m ≤ r) (formal p e f)
public def residual [NeZero s] (r : ℝ) (e b : ι → ℕ) (f : WP (Fin 2) s R) :
    WP (Var ι) s R :=
  divAxes (kept p r e f) Var.base b
end OAI.NumberTheory.ABC.Residual
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Representatives ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Representatives
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Residual MvPolynomial
variable {σ : Type} {E : ℕ}
public def digitW (p s : ℕ) [Fact p.Prime] :
    MvPolynomial σ ℤ →+* W p s (WP σ s (ZMod p)) :=
  expandW.comp (map (Int.castRingHom _))
public def powers (p s : ℕ) (ε : ℝ) (T : ℕ) (i : Fin E) : ℕ :=
  p ^ (s - 1) * quota ε T i
variable (p s : ℕ) [Fact p.Prime]
public def inputs (F : Form σ E) (ℓ : Fin 3) : Var (Fin E) → W p s (WP σ s (ZMod p)) :=
  Var.assign (fun i => digitW p s (F.g ℓ i))
    (digitW p s (discrepancy F.a ℓ)) (digitW p s (F.a (complementCoord ℓ)))
variable {p s}
public def common (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) : WP σ s (ZMod p) :=
  waeval ![digitW p s (F.a 0), digitW p s (F.a 1)] f
public def rep [NeZero s] (F : Form σ E) (ε ρ : ℝ) (T : ℕ) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    WP σ s (ZMod p) :=
  waeval (inputs p s F ℓ)
    (residual p (ρ * (T * (p : ℝ) ^ (s - 1))) powIdx (powers p s ε T)
      (pull (p := p) (fromDir ℓ) f))
end OAI.NumberTheory.ABC.Rational.Representatives
end

-- === MOD: OAI.NumberTheory.ABC.Residual.Extract ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Residual
open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Count Vanishing
variable {p s : ℕ} {R ι : Type} [CommRing R]
variable [NeZero s] [DecidableEq (Var ι)]
private def penalized (p : ℕ) (pen : ℝ) (i : ι) : Var ι × Fin s → ℝ :=
  Pi.single (Var.base i) 1 + pen • incWt p
private theorem penalized_nonneg (p : ℕ) (i : ι) {pen : ℝ} (hpen : 0 ≤ pen)
    (j : Var ι × Fin s) :
    0 ≤ penalized p pen i j := by
  apply add_nonneg
  · rw [Pi.single_apply]
    split <;> simp
  · apply mul_nonneg hpen
    apply mul_nonneg
    · rcases j with ⟨_ | _ | _, _⟩ <;> simp [Var.assign]
    · unfold wt
      positivity
variable [Fact p.Prime] [Fintype ι] [CharP R p]
private theorem low_penalized (stability : StabilityLemma)
    (e : ι → ℕ) {f : WP (Fin 2) s R}
    (i : ι) (he : 0 < e i) (hp : e i < p)
    {d : ℝ} (hf : Low xBase d (powX p (e i) f)) :
    Low (penalized p (e i * s) i) d (formal p e f) := by
  classical
  unfold formal
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply stability (penalized_nonneg p i (by positivity)) he hp hf
  · exact Low.X (by simp [penalized, Var.base, incWt, scaledWt, Var.assign])
  · intro j
    exact Low.X (by simp [penalized, Var.base, incWt, scaledWt, Var.assign, wt])
omit [DecidableEq (Var ι)] in
theorem extract (stability : StabilityLemma)
    {e : ι → ℕ} (he : ∀ i, 0 < e i) (hp : ∀ i, e i < p)
    {f : WP (Fin 2) s R} {ord : ι → ℝ}
    (hf : ∀ i, Low xBase (ord i) (powX p (e i) f))
    {r : ℝ} {b : ι → ℕ}
    (hb : ∀ i, (b i : ℝ) ≤ max 0 (ord i - (e i * (s : ℝ)) * r)) :
    (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f := by
  classical
  apply prod_mul_divAxes
  · intro i j h
    exact Var.factor.inj (congrArg Prod.fst h)
  intro m hm i
  obtain ⟨mh, mh'⟩ := mem_support_keep.mp hm
  have hm' := low_penalized stability e i (he i) (hp i) (hf i) m mh
  rw [penalized, Witt.weight_add, Finsupp.weight_single_index,
    nsmul_eq_mul, mul_one, Witt.weight_smul] at hm'
  rw [← Nat.cast_le (α := ℝ)]
  refine (hb i).trans (max_le (by positivity) (sub_le_iff_le_add.mpr ?_))
  exact hm'.trans (by gcongr)
end OAI.NumberTheory.ABC.Residual
end

-- === MOD: OAI.NumberTheory.ABC.Residual.Substitute ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Residual
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime]
theorem high_formal_sub_kept [Fintype ι] (r : ℝ)
    (e : ι → ℕ) (f : WP (Fin 2) s R) :
    High (incWt p) r (formal p e f - kept p r e f) :=
  fun m hm => lt_of_not_ge (onSupp_sub_keep _ _ m hm)
theorem waeval_formal [Fintype ι] {A : Type*} [CommRing A] [Algebra R A]
    (e : ι → ℕ) (f : WP (Fin 2) s R) (g : ι → W p s A) (Δ y : W p s A) :
    waeval (Var.assign g Δ y) (formal p e f) =
      waeval ![(∏ i, g i ^ e i) + Δ, y] f := by
  rw [formal, algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp [Var.assign], by simp [Var.assign]⟩
variable [Fintype ι] {σ : Type*}
theorem jet_substitute [NeZero s]
    {e b : ι → ℕ} {f : WP (Fin 2) s R} {r : ℝ}
    (hextract : (∏ i, X (Var.base i) ^ b i) * residual p r e b f = kept p r e f)
    {z : σ → W p s R}
    (g : ι → W p s (WP σ s R)) (Δ y : W p s (WP σ s R))
    (hΔ : WLow (wt p) 1 (W.map (shift z) Δ)) :
    Jet z r (waeval ![(∏ i, g i ^ e i) + Δ, y] f)
      ((∏ i, W.base (g i) ^ b i) *
       waeval (Var.assign g Δ y) (residual p r e b f)) := by
  have eq : (∏ i, W.base (g i) ^ b i) *
      waeval (Var.assign g Δ y) (residual p r e b f) =
      waeval (Var.assign g Δ y) (kept p r e f) := by
    simp [← hextract, Var.base, Var.assign, W.base_apply]
  rw [eq, ← waeval_formal, Jet, ← map_sub, algHom_waeval]
  apply (high_formal_sub_kept r e f).aeval
  have hw (i : σ × Fin s) : 0 ≤ wt p i := by unfold wt; positivity
  rintro ⟨v, j⟩
  cases v
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw
  · exact hΔ j
  · simp [incWt, scaledWt, Var.assign]
    exact Low.any hw
end OAI.NumberTheory.ABC.Residual
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Agreement ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Representatives
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Vanishing Residual MvPolynomial
variable {p s T : ℕ} {ε ρ : ℝ} {σ : Type} {E : ℕ}
private theorem powers_le (h : s * ρ ≤ ε / 2) (i : Fin E) :
    let D := T * (p : ℝ) ^ (s - 1)
    (powers p s ε T i : ℝ) ≤
      max 0 ((((powIdx i : ℝ) - 1)/2 - (3/2) * ε * powIdx i) * D -
        (powIdx i * (s : ℝ)) * (ρ * D)) := by
  intro D
  unfold powers quota
  let rate := ((powIdx i : ℝ) - 1)/2 - 2 * ε * powIdx i
  by_cases hrate : 0 ≤ T * rate
  · apply le_max_of_le_right
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (p : ℝ) ^ (s - 1) * (T * rate) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hrate) (by positivity)
      _ = rate * D := by dsimp only [D]; ring
      _ ≤ _ := by
        have e := mul_le_mul_of_nonneg_left h
          (show 0 ≤ powIdx i * D by unfold D; positivity)
        dsimp only [rate]
        linarith only [e]
  · rw [Nat.floor_eq_zero.mpr ((not_le.mp hrate).trans zero_lt_one), mul_zero, Nat.cast_zero]
    exact le_max_left _ _
variable [Fact p.Prime]
theorem common_eval (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) (z : σ → ℤ) :
    waeval (p := p) (A := ZMod p) (fun i => z i) (common F f) =
      waeval (p := p) ![eval z (F.a 0), eval z (F.a 1)] f := by
  have hd (g : MvPolynomial σ ℤ) :
      W.map (waeval (p := p) (A := ZMod p) (fun i => z i)) (digitW p s g) = eval z g := by
    rw [digitW, RingHom.comp_apply, map_waeval_expandW_self]
    exact (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z g).symm
  rw [common, algHom_waeval]
  exact waeval_congr (Fin.forall_fin_two.mpr ⟨hd _, hd _⟩) _
variable [NeZero s]
private theorem base_digitW_pow (g : MvPolynomial σ ℤ) :
    W.base (digitW p s g) ^ (p ^ (s - 1)) = evalU p s g := by
  let q := (iterateFrobenius (WP σ s (ZMod p)) p (s-1)).comp (W.base.comp (digitW p s))
  have h : q = evalU p s := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim ..) ?_
    intro j
    simp [q, iterateFrobenius_def, digitW, evalU]
  rw [← h]
  simp [q, iterateFrobenius_def]
omit [NeZero s] in
private theorem adapted_eq (F : Form σ E) (f : WP (Fin 2) s (ZMod p)) (ℓ : Fin 3) :
    waeval ![
        (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) + digitW p s (discrepancy F.a ℓ),
        digitW p s (F.a (complementCoord ℓ))]
        (pull (p := p) (fromDir ℓ) f) = common F f := by
  have he : (∏ i, digitW p s (F.g ℓ i) ^ powIdx i) = digitW p s (F.a ℓ) := by
    simp [Form.a]
  rw [waeval_pull, he, fromDir_corrected]
  rfl
theorem jet_rep (stability : StabilityLemma)
    (F : Form σ E) (hp : E < p) (h : s * ρ ≤ ε / 2)
    {f : WP (Fin 2) s (ZMod p)}
    (hf : TargetGood (p := p) ε (T * (p : ℝ) ^ (s - 1)) fromDir f)
    (ℓ : Fin 3) (z : σ → W p s (ZMod p))
    (hz : WLow (wt p) 1 (W.map (shift z) (digitW p s (discrepancy F.a ℓ)))) :
    Jet z (ρ * (T * (p : ℝ) ^ (s - 1)))
      (common F f)
      ((∏ i, evalU p s (F.g ℓ i) ^ quota ε T i) * rep F ε ρ T f ℓ) := by
  have eq (i : Fin E) :
      evalU p s (F.g ℓ i) ^ quota ε T i =
        (W.base (digitW p s (F.g ℓ i))) ^ powers p s ε T i := by
    rw [powers, pow_mul, base_digitW_pow]
  rw [Finset.prod_congr rfl (fun i _ => eq i), ← adapted_eq F f ℓ, rep, inputs]
  refine jet_substitute ?_ _ _ _ hz
  have less (i : Fin E) : powIdx i < p := (powIdx_le i).trans_lt hp
  exact extract stability powIdx_pos less
    (fun i => (hf.2 ℓ).2 _ (powIdx_pos i) (less i)) (powers_le h)
end OAI.NumberTheory.ABC.Rational.Representatives
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Base ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
public structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  apos : 0 < a
  ab : a ≤ b
  add : a + b = c
  cop : a.Coprime b
namespace Triple
variable (t : Triple)
public def val : Fin 3 → ℕ := ![t.a, t.b, t.c]
public def H : ℝ := Real.log t.c
public def R : ℝ := Real.log (radical (t.a * t.b * t.c))
theorem bpos : 0 < t.b := t.apos.trans_le t.ab
theorem bc : t.b < t.c := by rw [← t.add]; exact Nat.lt_add_of_pos_left t.apos
theorem cpos : 0 < t.c := t.bpos.trans t.bc
theorem one_lt_c : 1 < t.c := lt_of_le_of_lt t.bpos t.bc
theorem H_pos : 0 < t.H := Real.log_pos (by exact_mod_cast t.one_lt_c)
end Triple
public structure Param where
  eps : ℝ
  s : ℕ
  k : ℕ
  epos : 0 < eps
  ele : eps ≤ 1 / 100
  sbig : 40 ≤ eps * Real.log s
  klim : (s : ℝ) ^ 10 ≤ k
namespace Param
variable (P : Param)
public def rho : ℝ := 1 / (P.s : ℝ) ^ 3
public def E : ℕ := ⌈3 / P.eps⌉₊
public def Bad (t : Triple) : Prop :=
  (P.k : ℝ) ^ 3 ≤ t.H ∧ t.R ≤ (1 - 100 * P.eps) * t.H
end Param
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.BaseBounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
namespace Param
variable (P : Param)
theorem s_pos : 0 < (P.s : ℝ) := by
  have h := P.sbig.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) P.epos.le)
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) P.epos.le
private theorem large : 10 ^ 10 ≤ P.eps * P.s := by
  have h := Real.log_le_self (show 0 ≤ (P.s : ℝ) / 10 ^ 10 by positivity)
  rw [Real.log_div P.s_pos.ne' (by positivity), Real.log_pow] at h
  have hc : Real.log (P.s : ℝ) ≤ 100 + P.s / 10 ^ 10 := by
    linarith only [h, Real.log_le_self (show (0 : ℝ) ≤ 10 by norm_num)]
  linarith only [P.sbig, P.ele, mul_le_mul_of_nonneg_left hc P.epos.le]
theorem s_mul : 10 ^ 6 ≤ P.eps * P.s :=
  (by norm_num : (10 : ℝ) ^ 6 ≤ 10 ^ 10).trans P.large
theorem s_lower : 10 ^ 10 ≤ (P.s : ℝ) :=
  P.large.trans (mul_le_of_le_one_left P.s_pos.le (by linarith only [P.ele]))
theorem one_le_s : 1 ≤ (P.s : ℝ) := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans P.s_lower
theorem k_lower : (P.s : ℝ) ≤ P.k := by
  apply le_trans _ P.klim
  simpa using pow_le_pow_right₀ P.one_le_s (by decide : 1 ≤ (10 : ℕ))
theorem one_le_k : 1 ≤ (P.k : ℝ) := P.one_le_s.trans P.k_lower
theorem E_le : P.E ≤ P.s :=
  Nat.ceil_le.mpr <| (div_le_iff₀' P.epos).mpr ((by norm_num : (3 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
theorem rho_pos : 0 < P.rho := one_div_pos.mpr (pow_pos P.s_pos _)
theorem rho_small : P.s * P.rho ≤ P.eps / 1000 := by
  unfold rho
  rw [mul_one_div, div_le_div_iff₀ (pow_pos P.s_pos _) (by norm_num)]
  calc
    _ ≤ (P.s : ℝ) ^ 2 * (10 ^ 6) := by
      gcongr
      · nlinarith [P.one_le_s]
      · norm_num
    _ ≤ (P.s : ℝ) ^ 2 * (P.eps * P.s) := mul_le_mul_of_nonneg_left P.s_mul (by positivity)
    _ = _ := by ring
theorem rho_le : P.rho ≤ P.eps / 1000 :=
  (le_mul_of_one_le_left P.rho_pos.le P.one_le_s).trans P.rho_small
end Param
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ListBound ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
namespace Param
variable (P : Param)
public def InScale : Prop :=
  Real.exp ((P.s : ℝ) ^ 225) ≤ P.k ∧ ∃ l : ℕ, P.k = 2 ^ l
public def scale : Scale where
  S := P.s
  hS := P.s_lower
  n := P.k ^ 6
  hn := one_le_pow₀ (by exact_mod_cast P.one_le_k)
public def exclusions : ℕ :=
  (8 * P.s ^ 6) ^ (2 ^ P.s)
public def length : ℕ :=
  (P.k + 1) ^ (3 * P.E) * (P.scale.N + P.exclusions)
public def Spaced {n : ℕ} (t : Fin n → Triple) : Prop :=
  ∀ i j, i < j → P.scale.separation * (t i).H ≤ (t j).H
end Param
public def Forbidden : Prop :=
  ∀ P : Param, P.InScale →
    ∀ t : Fin P.length → Triple,
      (∀ i, P.Bad (t i)) → ¬ P.Spaced t
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.ScaleBounds ===
section
section
namespace OAI.NumberTheory.ABC.Scale
variable (σ : Scale)
theorem S_pos : 0 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem n_pos : 0 < σ.n := σ.hn
theorem Cstar_pos : 0 < σ.Cstar := pow_pos σ.S_pos _
theorem rho_pos : 0 < σ.rho := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem zeta_pos : 0 < σ.zeta := one_div_pos.mpr σ.S_pos
theorem zeta_lt_one : σ.zeta < 1 := (div_lt_one σ.S_pos).mpr σ.S_gt_one
theorem zeta_le_one : σ.zeta ≤ 1 := σ.zeta_lt_one.le
theorem B_pos : 0 < σ.B := pow_pos σ.S_pos _
theorem mstar_pos : 0 < σ.mstar := Nat.ceil_pos.mpr (Real.exp_pos _)
theorem N_pos : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
public instance : NeZero σ.n := ⟨σ.n_pos.ne'⟩
public instance : NeZero σ.mstar := ⟨σ.mstar_pos.ne'⟩
public instance : NeZero σ.N := ⟨σ.N_pos.ne'⟩
theorem separation_gt_one : 1 < σ.separation :=
  lt_add_of_pos_right _ (div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.mstar_pos)) σ.zeta_pos)
theorem separation_pos : 0 < σ.separation := zero_lt_one.trans σ.separation_gt_one
theorem gamma_pos : 0 < σ.gamma := σ.rho_pos
theorem a_pos : 0 < σ.a := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem beta_pos : 0 < σ.beta := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem lam_pos : 0 < σ.lam := one_div_pos.mpr (pow_pos σ.S_pos _)
theorem cmask_pos : 0 < σ.cmask := pow_pos σ.S_pos _
theorem N_gt_one : 1 < σ.N := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos
theorem mstar_gt_one : 1 < σ.mstar := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos
end OAI.NumberTheory.ABC.Scale
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ListAux ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
namespace Param
theorem Spaced.strictMono {P : Param} {n : ℕ} {t : Fin n → Triple}
    (h : P.Spaced t) : StrictMono (fun i => (t i).H) := by
  intro i j hij
  apply lt_of_lt_of_le _ (h i j hij)
  exact lt_mul_of_one_lt_left (t i).H_pos P.scale.separation_gt_one
theorem choose {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ P : Param, P.InScale ∧ 100 * P.eps = η ∧
      P.s = ⌈Real.exp (10 ^ 9 / η)⌉₊ ∧
      (P.k : ℝ) ≤ 2 * Real.exp ((P.s : ℝ) ^ 225) := by
  let s := ⌈Real.exp (10 ^ 9 / η)⌉₊
  have hs : Real.exp (10 ^ 9 / η) ≤ (s : ℝ) := Nat.le_ceil _
  have hs' : 1 ≤ (s : ℝ) := (Real.one_le_exp (by positivity)).trans hs
  have hlog : 10 ^ 9 / η ≤ Real.log s := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hs
  obtain ⟨l, hlo, hhi⟩ := exists_nat_pow_near
    (Real.one_le_exp (by positivity : 0 ≤ (s : ℝ) ^ 225)) (by norm_num : (1 : ℝ) < 2)
  let k := 2 ^ (l + 1)
  have hk : Real.exp ((s : ℝ) ^ 225) ≤ (k : ℝ) := by
    simpa only [k, Nat.cast_pow, Nat.cast_ofNat] using hhi.le
  let P : Param :=
    { eps := η / 100, s := s, k := k
      epos := by positivity
      ele := by gcongr
      sbig := calc
        _ ≤ 10 ^ 7 := by norm_num
        _ = η / 100 * (10 ^ 9 / η) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
      klim := calc
        _ ≤ (s : ℝ) ^ 225 := pow_le_pow_right₀ hs' (by decide)
        _ ≤ Real.exp _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
        _ ≤ _ := hk }
  refine ⟨P, ⟨hk, l + 1, rfl⟩, ?_, rfl, ?_⟩
  · change 100 * (η / 100) = η
    ring
  · calc
      _ = 2 * 2 ^ l := by
        change (((2 ^ (l + 1)) : ℕ) : ℝ) = _
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by norm_num)
end Param
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Selection ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open Filter OAI.NumberTheory.ABC.Witt Vanishing
theorem const_sublist {α : Type*} [Fintype α] [Nonempty α] {m n : ℕ}
    (f : Fin m → α) (h : Fintype.card α * n ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∃ a, ∀ i, f (e i) = a := by
  classical
  obtain ⟨a, ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (show Fintype.card α * n ≤ Fintype.card (Fin m) by rwa [Fintype.card_fin])
  exact ⟨Finset.orderEmbOfCardLe _ ha, a,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ ha i)).2⟩
private theorem exclude {α : Type*} {m n : ℕ}
    {f : Fin m → α} (hf : Function.Injective f)
    (s : Finset α) (h : n + s.card ≤ m) :
    ∃ e : Fin n ↪o Fin m, ∀ i, f (e i) ∉ s := by
  classical
  let bad (i) := f i ∈ s
  have hl : (Finset.univ.filter bad).card ≤ s.card :=
    Finset.card_le_card_of_injOn f (fun _ hi => (Finset.mem_filter.mp hi).2) hf.injOn
  have hu : n ≤ (Finset.univ.filter (fun i => ¬ bad i)).card := by
    have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ) bad
    rw [Finset.card_univ, Fintype.card_fin] at ht
    omega
  exact ⟨Finset.orderEmbOfCardLe _ hu,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ hu i)).2⟩
private theorem height_eq {x y : Triple} (h : x.a * y.b = y.a * x.b) : x.H = y.H := by
  have ha : x.a = y.a := by
    apply Nat.dvd_antisymm
    · apply x.cop.dvd_of_dvd_mul_right
      rw [← h]
      exact dvd_mul_right ..
    · apply y.cop.dvd_of_dvd_mul_right
      rw [h]
      exact dvd_mul_right ..
  rw [ha] at h
  have hb := Nat.eq_of_mul_eq_mul_left y.apos h
  unfold Triple.H
  rw [← x.add, ← y.add, ha, hb]
private theorem ratios_distinct {ι : Type*} [Finite ι] {t : ι → Triple}
    (ht : Function.Injective (fun i => (t i).H)) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, ((t i).b : ZMod p) ≠ 0) ∧
      Function.Injective (fun i => ((t i).a : ZMod p) / (t i).b) := by
  have h₁ : ∀ᶠ p : ℕ in atTop, ∀ i, (t i).b < p :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  have h₂ : ∀ᶠ p : ℕ in atTop, ∀ i j, (t i).a * (t j).b < p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [h₁, h₂] with p hp hb
  intro inst
  have hnon : ∀ i, ((t i).b : ZMod p) ≠ 0 := by
    intro i hi
    exact (Nat.not_le_of_gt (hp i)) (Nat.le_of_dvd (t i).bpos ((ZMod.natCast_eq_zero_iff ..).mp hi))
  refine ⟨hnon, ?_⟩
  intro i j hij
  apply ht
  apply height_eq
  apply Nat.ModEq.eq_of_lt_of_lt _ (hb i j) (hb j i)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul]
  exact (div_eq_div_iff (hnon i) (hnon j)).mp hij
namespace Param
variable (P : Param) [NeZero P.s]
public def Ready {p : ℕ} [Fact p.Prime]
    (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (t : Triple) : Prop :=
  ∀ T : ℕ, P.s ^ 6 ∣ T →
    ∃ f, TargetGood P.eps (T * (p : ℝ) ^ (P.s - 1)) c f ∧
      waeval ![(t.a : W p P.s (ZMod p)), (t.b : W p P.s (ZMod p))] f ≠ 0
theorem selectTargets
    (htarget : TargetLemma)
    {n : ℕ} {t : Fin (n + P.exclusions) → Triple} (ht : P.Spaced t)
    (c : ∀ p [Fact (Nat.Prime p)], Fin 3 → Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)))
    (hinv : ∀ p [Fact (Nat.Prime p)] i, ∃ d : Matrix (Fin 2) (Fin 2) (W p P.s (ZMod p)),
      c p i * d = 1) :
    ∃ e : Fin n ↪o Fin (n + P.exclusions),
      ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ i, P.Ready (c p) (t (e i)) := by
  have hε : 2 * (P.s : ℝ) ≤ P.eps * ((P.s ^ 6 : ℕ) : ℝ) := calc
    _ ≤ (P.eps * P.s) * P.s :=
      mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
        P.s_pos.le
    _ ≤ _ := by
      rw [mul_assoc, ← pow_two, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ P.one_le_s (by decide)) P.epos.le
  have hs : 2 ≤ P.s := by
    exact_mod_cast (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 10) P.s_lower)
  have haux := htarget (ι := Fin 3)
    (by apply le_trans _ P.sbig; norm_num) hs le_rfl P.epos (P.ele.trans (by norm_num)) hε
  have hprime : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  apply frequently_exists.mp
  refine (hprime.and_eventually (haux.and (ratios_distinct ht.strictMono.injective))).mono ?_
  rintro p ⟨hp, hgood, hratios⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, hs, h⟩ := hgood (c p) (hinv p)
  obtain ⟨e, he⟩ := exclude hratios.2 s (Nat.add_le_add_left hs n)
  refine ⟨e, inferInstance, fun i => h _ _ ?_ ?_⟩
  · rw [← W.base_apply, map_natCast]; exact hratios.1 _
  · rw [← W.base_apply, ← W.base_apply, map_natCast, map_natCast]; exact he i
end Param
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Saving ===
section
section
namespace OAI.NumberTheory.ABC.Rational
variable {Row Col : Type*}
public def Saving (s : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d : Fin 3 → ℕ, (∀ i, 0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c, (d i : ℤ) ∣ M i r c) ∧
    (∀ r c, |(M 0 r c : ℝ)| ≤ Real.exp ((∑ i, Real.log (d i : ℝ)) - s))
public def GoodProbe (saving height : ℝ) (M : Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c : ℝ)| ≤ Real.exp (3 * height)) ∧
  Saving saving M ∧
  (∀ i ≠ 0, ∀ r c c', M 0 r c * M i r c' = 0)
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Probe ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
namespace Param
variable (P : Param)
public abbrev Code : Type := Fin 3 → Fin P.E → Fin (P.k + 1)
public abbrev Axis : Type := Option (Fin 3 × Fin P.E × Fin (P.k + 1))
public def J (T : ℕ) : ℕ := ⌊P.rho * T⌋₊
public structure Fits (F : Form P.Axis P.E) (T : ℕ) : Prop where
  row : Fintype.card (F.Row P.eps T (P.J T)) ≤ T ^ (P.k ^ 5)
  col : Fintype.card (Mon P.Axis (P.J T)) ≤ T ^ (P.k ^ 5)
  aspect : Real.log (Fintype.card (F.Row P.eps T (P.J T))) ≤
    (P.k : ℝ)^5 + Real.log (Fintype.card (Mon P.Axis (P.J T)))
public structure Encodes (F : Form P.Axis P.E) (z : P.Axis → ℤ) (t : Triple) : Prop where
  small : ∀ x, |(z x : ℝ)| ≤ Real.exp (2 * t.H / P.k)
  eval_entry : ∀ ℓ, eval z (F.a ℓ) = t.val ℓ
  good : ∀ T : ℕ, P.k ^ 2 ≤ T →
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      (F.S P.eps T (P.J T) z)
end Param
public def ProbeLemma : Prop :=
  ∀ P : Param, Fintype.card P.Axis ≤ P.k ^ 2 ∧
    ∃ F : P.Code → Form P.Axis P.E,
      (∀ c (T : ℕ), P.k ^ 2 ≤ T → P.Fits (F c) T) ∧
      ∀ t, P.Bad t → ∃ c z, P.Encodes (F c) z t
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.IntegerObstruction ===
section
section
namespace OAI.NumberTheory.ABC.Rational
open Filter OAI.NumberTheory.ABC.Witt
public def IntegerObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ), ¬ ∃ growth : ℕ,
    ∃ᶠ T : ℕ in atTop,
      ∃ (Row Col : Type) (_ : Fintype Row) (_ : Fintype Col)
        (_ : DecidableEq Col) (_ : Nonempty Row) (_ : Nonempty Col)
        (M : Fin σ.N → Fin 3 → Matrix Row Col ℤ),
        Fintype.card Row ≤ T ^ growth ∧
        Fintype.card Col ≤ T ^ growth ∧
        Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col) ∧
        (∀ i, GoodProbe (σ.zeta * (T * seed.H i)) (T * seed.H i) (M i)) ∧
        ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, ∀ target,
          HasCert (fun i x => (seed.z i x : W p seed.s (ZMod p)))
            (fun i ℓ => (M i ℓ).map Int.cast)
            0 target
            (σ.Cstar * (T * (p : ℝ) ^ (seed.s - 1)))
            (σ.rho * (T * (p : ℝ) ^ (seed.s - 1)))
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Splitting ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Witt
public def SplitLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {σ ι : Type}
    [Fintype σ] [DecidableEq σ] {E : ℕ}
    {F : Form σ E} {ε ρ : ℝ} {T : ℕ} {z : ι → σ → ℤ} {iStar : ι},
    HasResidual p s F ε ρ T z iStar →
    3 ≤ s → 0 ≤ ρ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ * T⌋₊
    let D := T * (p : ℝ) ^ (s - 1)
    HasCert
      (fun i j => (z i j : W p s (ZMod p)))
      (fun i ℓ => (F.S ε T J (z i) ℓ).map Int.cast)
      0 iStar ((s : ℝ)^2 * D) (ρ * D)
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Assembly ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open Vanishing OAI.NumberTheory.ABC.Witt Filter OAI.NumberTheory.Transcendence.PolyAction
namespace Param
variable {P : Param}
private theorem certificate (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] {p : ℕ} [Fact p.Prime] (hp : P.E < p)
    {ι : Type} {t : ι → Triple} {z : ι → P.Axis → ℤ} {F : Form P.Axis P.E}
    (he : ∀ i, P.Encodes F (z i) (t i))
    {i₀ : ι} (hready : P.Ready (p := p) fromDir (t i₀))
    {T : ℕ} (hT : Fintype.card P.Axis ≤ T) (hm : P.s ^ 6 ∣ T) :
    HasCert
      (fun i j => (z i j : W p P.s (ZMod p)))
      (fun i ℓ => (F.S P.eps T (P.J T) (z i) ℓ).map Int.cast)
      0 i₀
      (P.scale.Cstar * (T * (p : ℝ) ^ (P.s - 1)))
      (P.rho * (T * (p : ℝ) ^ (P.s - 1))) := by
  obtain ⟨f, hf, hhit⟩ := hready T hm
  have hres : HasResidual p P.s F P.eps P.rho T z i₀ := by
    refine hr ?_ F hp ?_ hf ?_
    · exact P.rho_small.trans (by linarith [P.epos])
    · intro i
      simp only [(he i).eval_entry, ← Nat.cast_add]
      exact congrArg Nat.cast (t i).add
    · simp only [(he i₀).eval_entry, Int.cast_natCast]
      exact hhit
  refine hs hres ?_ P.rho_pos.le (P.rho_le.trans ?_) hT
  · exact_mod_cast ((by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  · linarith [P.ele]
private def asSeed (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {F : Form P.Axis P.E}
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ} (he : ∀ i, P.Encodes F (z i) (t i)) :
    Seed P.scale where
  s := P.s
  s_lo := by exact_mod_cast ((by norm_num : (10 ^ 6 : ℝ) ≤ 10 ^ 10).trans P.s_lower)
  s_hi := le_rfl
  Axis := P.Axis
  Q := P.k ^ 3
  two_le_Q := by
    have hk : (2 : ℝ) ≤ P.k :=
      (by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)
    have hk' : 2 ≤ P.k := by exact_mod_cast hk
    exact (by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hk' _)
  power_two := by
    obtain ⟨l, hk⟩ := hP.2
    exact ⟨l * 3, by rw [hk, pow_mul]⟩
  card_le_Q := ha.trans (pow_le_pow_right₀ (by exact_mod_cast P.one_le_k) (by decide))
  n_mult := dvd_of_eq (pow_mul P.k 3 2).symm
  k := P.k
  k_lo := hP.1
  z := z
  H i := (t i).H
  H_ge_sq i := (pow_le_pow_right₀ P.one_le_k (by decide : 2 ≤ 3)).trans (hb i).1
  H_ge_log i := calc
    _ ≤ (P.k : ℝ) * P.k ^ 2 := mul_le_mul_of_nonneg_left
      ((Real.log_le_self (by positivity)).trans (by exact_mod_cast ha)) (by positivity)
    _ = _ ^ 3 := (pow_succ' (P.k : ℝ) 2).symm
    _ ≤ _ := (hb i).1
  H_sep := hspace
  small i := (he i).small
private theorem selected_impossible
    (ho : IntegerObstruction) (hr : ResidualLemma) (hs : SplitLemma)
    [NeZero P.s] (hP : P.InScale) (ha : Fintype.card P.Axis ≤ P.k ^ 2)
    {t : Fin P.scale.N → Triple} (hb : ∀ i, P.Bad (t i)) (hspace : P.Spaced t)
    {z : Fin P.scale.N → P.Axis → ℤ}
    {F : Form P.Axis P.E}
    (hfit : ∀ T : ℕ, P.k ^ 2 ≤ T → P.Fits F T) (he : ∀ i, P.Encodes F (z i) (t i))
    (hfreq : ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      ∀ i, P.Ready (p := p) fromDir (t i)) :
    False := by
  have hmult : ∃ᶠ T : ℕ in atTop, P.s ^ 6 ∣ T :=
    frequently_atTop.mpr fun n =>
      ⟨P.s ^ 6 * n, Nat.le_mul_of_pos_left n (pow_pos (NeZero.pos _) _), dvd_mul_right ..⟩
  apply ho P.scale (asSeed hP ha hb hspace he)
  refine ⟨P.k ^ 5, (hmult.and_eventually (eventually_ge_atTop (P.k ^ 2))).mono ?_⟩
  rintro T ⟨hm, hT⟩
  have hfit' := hfit T hT
  refine ⟨F.Row P.eps T (P.J T), Mon P.Axis (P.J T),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun i => F.S P.eps T (P.J T) (z i), hfit'.row, hfit'.col, ?_,
    fun i => (he i).good T hT, ?_⟩
  · have : (P.k : ℝ) ^ 5 ≤ P.scale.n := by
      change (P.k : ℝ) ^ 5 ≤ ((P.k ^ 6 : ℕ) : ℝ)
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ P.one_le_k (by decide)
    exact hfit'.aspect.trans (add_le_add_left this _)
  · refine (hfreq.and_eventually (eventually_gt_atTop P.E)).mono ?_
    rintro p ⟨⟨hp, hready⟩, hpE⟩
    exact ⟨hp, fun i => certificate hr hs hpE he (hready i) (ha.trans hT) hm⟩
end Param
theorem assemble (ho : IntegerObstruction) (htarget : TargetLemma)
    (hp : ProbeLemma) (hr : ResidualLemma) (hs : SplitLemma) :
    Forbidden := by
  intro P hP t hb hspace
  let : NeZero P.s := ⟨by exact_mod_cast P.s_pos.ne'⟩
  obtain ⟨ha, F, hfit, he⟩ := hp P
  choose code z henc using fun i => he (t i) (hb i)
  have hlen : Fintype.card P.Code * (P.scale.N + P.exclusions) ≤ P.length := by
    unfold Param.Code Param.length
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm P.E 3, le_refl]
  obtain ⟨e, c, hcode⟩ := const_sublist code hlen
  obtain ⟨g, hfreq⟩ := P.selectTargets htarget
    (t := fun i => t (e i))
    (fun _ _ hij => hspace _ _ (e.strictMono hij))
    (fun _ _ => fromDir) (fun _ _ => fromDir_rightInverse)
  refine Param.selected_impossible ho hr hs hP ha
    (fun i => hb (e (g i)))
    (fun _ _ hij => hspace _ _ (e.strictMono (g.strictMono hij)))
    (z := fun i => z (e (g i)))
    (hfit c) (fun i => ?_) hfreq
  rw [← hcode (g i)]
  exact henc _
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Deduction ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
theorem reorder {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = c) (hcop : a.Coprime b) :
    ∃ t : Triple, t.c = c ∧ t.a * t.b = a * b := by
  rcases le_total a b with h | h
  · exact ⟨⟨a, b, c, ha, h, hab, hcop⟩, rfl, rfl⟩
  · exact ⟨⟨b, a, c, hb, h, (add_comm ..).trans hab, hcop.symm⟩, rfl, mul_comm ..⟩
private theorem one_le_radical (n : ℕ) : 1 ≤ radical n :=
  Nat.succ_le_of_lt (Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos)
private theorem exceptional_bound (hf : Forbidden) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ B : ℝ, ∀ t : Triple, t.R ≤ (1 - η) * t.H → t.H ≤ B := by
  obtain ⟨P, hP, rfl, _⟩ := Param.choose hη hη'
  by_contra! hu
  have h : ∀ s : Finset Triple, (∀ t ∈ s, P.Bad t) →
      ∃ y : Triple, P.Bad y ∧ ∀ t ∈ s, P.scale.separation * t.H ≤ y.H := by
    intro s _
    obtain ⟨B, hB⟩ := (s.finite_toSet.image (fun t => P.scale.separation * t.H)).bddAbove
    obtain ⟨y, hyR, hyH⟩ := hu (max ((P.k : ℝ) ^ 3) B)
    exact ⟨y, ⟨le_trans (le_max_left ..) hyH.le, hyR⟩, fun t ht =>
      le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hyH.le)⟩
  obtain ⟨t, hbad, hspace⟩ := exists_seq_of_forall_finset_exists P.Bad
    (fun x y => P.scale.separation * x.H ≤ y.H) h
  exact hf P hP (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)
theorem of_forbidden (hf : Forbidden) : Conjecture := by
  intro ε hε
  have hd : 0 < 1 + ε := by positivity
  let η := ε / (1 + ε)
  obtain ⟨B, hB⟩ := exceptional_bound hf (η := η)
    (div_pos hε hd) ((div_le_one hd).mpr (by linarith))
  refine ⟨Real.exp (max B 0), Real.exp_pos _, ?_⟩
  intro a b c ha hb hc hab hcop
  have hr : 1 ≤ (radical (a * b * c) : ℝ) := by exact_mod_cast one_le_radical _
  have hr' : 0 < (radical (a * b * c) : ℝ) := zero_lt_one.trans_le hr
  have hp := Real.rpow_pos_of_pos hr' (1 + ε)
  rw [← Real.log_le_log_iff (by exact_mod_cast hc) (mul_pos (Real.exp_pos _) hp),
      Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, Real.log_rpow hr']
  obtain ⟨t, rfl, ht⟩ := reorder ha hb hab hcop
  rw [← ht] at hr ⊢
  change t.H ≤ max B 0 + (1 + ε) * t.R
  rcases le_total t.R ((1 - η) * t.H) with h | h
  · exact ((hB t h).trans (le_max_left ..)).trans
      (le_add_of_nonneg_right (mul_nonneg hd.le (Real.log_nonneg hr)))
  · calc
      _ = (1 + ε) * ((1 - η) * t.H) := by unfold η; field_simp; ring
      _ ≤ (1 + ε) * t.R := mul_le_mul_of_nonneg_left h hd.le
      _ ≤ _ := le_add_of_nonneg_left (le_max_right ..)
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm ===
section
section
noncomputable section
open scoped NNReal
namespace MvPolynomial
variable {σ R : Type*}
public def radiusWeight (r : σ → ℝ≥0) (d : σ →₀ ℕ) : ℝ := d.prod fun i n => (r i : ℝ) ^ n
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
public def addNorm : AddGroupSeminorm (MvPolynomial σ R) where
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
public def l1 : RingSeminorm (MvPolynomial σ R) where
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

-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesDigits ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
namespace Digits
open MvPolynomial Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ : Type*} {n : ℕ}
public def poly (b : σ) (d : Fin n → σ) : MvPolynomial σ ℤ :=
  ∑ j, X (d j) * X b ^ j.val
lemma degree (b : σ) (d : Fin n → σ) :
    (poly b d).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul ..).trans
    ((add_le_add le_rfl (totalDegree_pow ..)).trans ?_)
  rw [totalDegree_X, totalDegree_X, mul_one, add_comm]
  exact j.isLt
lemma norm_le (b : σ) (d : Fin n → σ) :
    ‖poly b d‖ ≤ n := by
  refine (norm_sum_le_of_le _ (n := fun _ => 1) ?_).trans (by simp)
  intro j _
  exact (norm_mul_le ..).trans (by
    rw [norm_X, one_mul]
    exact (norm_pow_le ..).trans (by simp))
public def base (h : ℝ) : ℕ := ⌈exp h⌉₊
lemma base_le (h : ℝ) : (base h : ℝ) ≤ exp h + 1 :=
  (Nat.ceil_lt_add_one (exp_pos h).le).le
lemma write (b : σ) (d : Fin n → σ) {h : ℝ} {m : ℕ}
    (hm : m < exp (n * h)) :
    ∃ c : Fin n → Fin (base h), ∀ z : σ → ℤ,
      z b = base h → (∀ j, z (d j) = (c j).val) → eval z (poly b d) = m := by
  have hm' : m < base h ^ n := by
    apply (Nat.cast_lt (α := ℝ)).mp
    refine hm.trans_le ?_
    rw [exp_nat_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (exp_pos h).le (Nat.le_ceil _) _
  obtain ⟨c, hc⟩ := finFunctionFinEquiv.surjective (⟨m, hm'⟩ : Fin (base h ^ n))
  have hc' := congr_arg Fin.val hc
  rw [finFunctionFinEquiv_apply] at hc'
  refine ⟨c, fun z hb hd => ?_⟩
  simp only [poly, map_sum, map_mul, map_pow, eval_X, hb, hd]
  exact_mod_cast hc'
end Digits
end OAI.NumberTheory.ABC.Rational.Probes
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesCodes ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
variable (P : Param)
lemma ten_le_k : 10 ≤ (P.k : ℝ) :=
  (by norm_num : (10 : ℝ) ≤ 10 ^ 10).trans (P.s_lower.trans P.k_lower)
lemma k_pos : 0 < (P.k : ℝ) := zero_lt_one.trans_le P.one_le_k
lemma eps_le_half : P.eps ≤ 1 / 2 := P.ele.trans (by norm_num)
lemma s_cube_le : (P.s : ℝ) ^ 3 ≤ P.k :=
  (pow_le_pow_right₀ P.one_le_s (by decide : 3 ≤ (10 : ℕ))).trans P.klim
lemma headroom : 100 * (P.s : ℝ) ^ 2 ≤ P.eps * P.k := by
  have hp := P.epos
  linear_combination (P.s : ℝ) ^ 2 * ((by norm_num : (100 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
    + P.eps * s_cube_le P
lemma hundred_le_eps_mul_k : 100 ≤ P.eps * P.k :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ P.one_le_s)).trans (headroom P)
lemma k_le_T {T : ℕ} (h : P.k ^ 2 ≤ T) : P.k ≤ T :=
  (Nat.le_self_pow (by decide) P.k).trans h
lemma T_pos {T : ℕ} (h : P.k ^ 2 ≤ T) : 0 < T :=
  (Nat.cast_pos.mp (k_pos P)).trans_le (k_le_T P h)
lemma rough_product : 3 * (P.s ^ 2 * (P.k + 1)) + 3 ≤ P.k ^ 2 := by
  have h : 100 * (P.s : ℝ) ^ 2 ≤ P.k :=
    (headroom P).trans (mul_le_of_le_one_left (by positivity) ((eps_le_half P).trans (by norm_num)))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  calc
    _ ≤ 3 * ((P.k / 100 : ℝ) * (2 * P.k)) + 3 := by
      gcongr
      · exact (le_div_iff₀' (by norm_num)).mpr h
      · linarith only [P.one_le_k]
    _ ≤ _ := by nlinarith only [ten_le_k P, sq_nonneg ((P.k : ℝ) - 10)]
lemma sum_powIdx : ∑ x : Fin P.E, powIdx x ≤ P.s ^ 2 := by
  calc
    _ ≤ ∑ _x : Fin P.E, P.s :=
      Finset.sum_le_sum (fun x _ => (powIdx_le x).trans P.E_le)
    _ = P.E * P.s := by simp
    _ ≤ P.s ^ 2 := by rw [sq]; gcongr; exact P.E_le
lemma axis_le : Fintype.card P.Axis ≤ P.k ^ 2 := by
  simp only [Param.Axis, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  refine le_trans ?_ (rough_product P)
  gcongr
  · exact P.E_le.trans (Nat.le_self_pow (by decide) _)
  · norm_num
variable {P} (c : P.Code)
public def len (ℓ : Fin 3) (x : Fin P.E) : ℕ :=
  (c ℓ x).val + 1
lemma len_le (ℓ) (x) : len c ℓ x ≤ P.k + 1 := (c ℓ x).isLt
public def coord (ℓ) (x) (j : Fin (len c ℓ x)) : P.Axis :=
  some (ℓ, x, Fin.castLE (len_le c ℓ x) j)
public def digitForm : Form P.Axis P.E where
  g ℓ x := Digits.poly none (coord c ℓ x)
  n := len c
  K := Finset.univ.sup' Finset.univ_nonempty (fun ℓ => ∑ x, powIdx x * len c ℓ x)
  deg _ _ := Digits.degree _ _
  bound ℓ := Finset.le_sup' (fun i => ∑ x, powIdx x * len c i x) (Finset.mem_univ ℓ)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
lemma norm_g (ℓ) (x) :
    ‖(digitForm c).g ℓ x‖ ≤ Real.exp ((digitForm c).n ℓ x) :=
  (Digits.norm_le _ _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
lemma K_eq : ∃ ℓ, (digitForm c).K = (digitForm c).k ℓ := by
  obtain ⟨ℓ, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty ((digitForm c).k)
  exact ⟨ℓ, h⟩
lemma K_rough : (digitForm c).K + 3 ≤ P.k ^ 2 := by
  obtain ⟨ℓ, he⟩ := K_eq c
  rw [he]
  refine le_trans (Nat.add_le_add_right ?_ 3) (rough_product P)
  calc
    _ ≤ ∑ x : Fin P.E, powIdx x * (P.k + 1) :=
      Finset.sum_le_sum (fun x _ => Nat.mul_le_mul_left _ (len_le c ℓ x))
    _ ≤ P.s ^ 2 * (P.k + 1) := by rw [← Finset.sum_mul]; gcongr; exact sum_powIdx P
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
end OAI.NumberTheory.ABC.Rational.Probes
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesGrouping ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open Finset
variable {E : ℕ}
private lemma split_mult (hE : 0 < E) (k : ℕ) :
    ∃ m : Fin E → ℕ, ∑ x, m x * powIdx x = k ∧
      (∑ x, m x) * E ≤ E + k := by
  cases k with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ k =>
    let q := k / E
    let L : Fin E := ⟨E - 1, Nat.sub_lt hE Nat.one_pos⟩
    let r : Fin E := ⟨k % E, k.mod_lt hE⟩
    have hL : powIdx L = E := Nat.sub_add_cancel hE
    refine ⟨fun x => (if x = L then q else 0) + (if x = r then 1 else 0), ?_, ?_⟩
    · simp [add_mul, ite_mul, sum_add_distrib, hL]
      change q * E + (k % E + 1) = k + 1
      rw [mul_comm q, ← add_assoc, Nat.div_add_mod]
    · simp [sum_add_distrib, add_mul]
      have : q * E ≤ k := k.div_mul_le_self E
      omega
lemma group_powers {M ι : Type*} [CommMonoid M]
    (hE : 0 < E) (s : Finset ι) (p : ι → M) (k : ι → ℕ) :
    ∃ g : Fin E → M,
      ∏ x, g x ^ powIdx x = ∏ i ∈ s, p i ^ k i ∧
      (∏ x, g x) ^ E ∣ (∏ i ∈ s, p i) ^ E * ∏ i ∈ s, p i ^ k i := by
  choose m hm bm using fun i => split_mult hE (k i)
  refine ⟨fun x => ∏ i ∈ s, p i ^ m i x, ?_, ?_⟩
  · simp_rw [← prod_pow, ← pow_mul]
    rw [prod_comm]
    simp_rw [prod_pow_eq_pow_sum, hm]
  · rw [prod_comm, ← prod_pow s, ← prod_pow s, ← prod_mul_distrib]
    refine prod_dvd_prod_of_dvd _ _ (fun i _ => ?_)
    rw [prod_pow_eq_pow_sum, ← pow_mul, ← pow_add]
    exact pow_dvd_pow _ (bm i)
open Real (log)
lemma radical_pos (n : ℕ) : 0 < radical n :=
  prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
lemma log_radical_mul {m n : ℕ} (h : m.Coprime n) :
    log (radical (m * n)) = log (radical m) + log (radical n) := by
  unfold radical
  rw [h.primeFactors_mul, prod_union h.disjoint_primeFactors, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr (radical_pos m).ne')
    (Nat.cast_ne_zero.mpr (radical_pos n).ne')
public structure Factors (E n : ℕ) where
  g : Fin E → ℕ
  pos : ∀ x, 0 < g x
  prod_pow : ∏ x, g x ^ powIdx x = n
  overhead : ∑ x, log (g x) ≤ log (radical n) + log n / E
lemma exists_factors (hE : 0 < E) {n : ℕ} (hn : 0 < n) :
    Nonempty (Factors E n) := by
  obtain ⟨g, hg, hd⟩ := group_powers hE n.primeFactors id n.factorization
  dsimp only [id_eq] at hg hd
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at hg hd
  have hp (x) : 0 < g x := by
    have h := prod_ne_zero_iff.mp (hg.symm ▸ hn.ne' :
      ∏ x, g x ^ powIdx x ≠ 0) x (mem_univ x)
    exact Nat.pos_of_ne_zero ((pow_ne_zero_iff (powIdx_pos x).ne').mp h)
  refine ⟨⟨g, hp, hg, ?_⟩⟩
  have hrad := radical_pos n
  have hd' := Nat.le_of_dvd (by positivity : 0 < radical n ^ E * n) hd
  have hp' : 0 < (∏ x, g x) ^ E := pow_pos (prod_pos (fun x _ => hp x)) _
  have hl := Real.log_le_log (Nat.cast_pos.mpr hp') (Nat.cast_le.mpr hd')
  push_cast at hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (hp x).ne')] at hl
  rw [← sub_le_iff_le_add', le_div_iff₀' (Nat.cast_pos.mpr hE), mul_sub]
  exact sub_le_iff_le_add'.mpr hl
namespace Factors
variable {n : ℕ} (G : Factors E n)
lemma log_nonneg (x : Fin E) : 0 ≤ log (G.g x) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (G.pos x))
lemma log_prod (v : Fin E → ℕ) :
    log ((∏ x, G.g x ^ v x : ℕ) : ℝ) = ∑ x, v x * log (G.g x) := by
  push_cast
  have h x : (G.g x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos x).ne'
  rw [Real.log_prod (fun x _ => pow_ne_zero _ (h x))]
  simp_rw [Real.log_pow]
lemma sum_log : ∑ x, powIdx x * log (G.g x) = log n := by
  rw [← log_prod, G.prod_pow]
lemma log_le (x : Fin E) : log (G.g x) ≤ log n := by
  rw [← G.sum_log]
  exact (le_mul_of_one_le_left (G.log_nonneg x)
      (Nat.one_le_cast.mpr (powIdx_pos x))).trans
    (single_le_sum (f := fun y => powIdx y * log (G.g y))
      (fun y _ => mul_nonneg (by positivity) (G.log_nonneg y)) (mem_univ x))
end Factors
end OAI.NumberTheory.ABC.Rational.Probes
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesRecord ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial Real
variable (P : Param) (t : Triple)
lemma E_pos : 0 < P.E :=
  Nat.ceil_pos.mpr (div_pos (by norm_num) P.epos)
lemma entry_pos (ℓ) : 0 < t.val ℓ := by
  fin_cases ℓ
  · exact t.apos
  · exact t.bpos
  · exact t.cpos
lemma entry_le (ℓ) : log (t.val ℓ) ≤ t.H := by
  apply log_le_log (Nat.cast_pos.mpr (entry_pos t ℓ)) (Nat.cast_le.mpr _)
  fin_cases ℓ
  · exact t.ab.trans t.bc.le
  · exact t.bc.le
  · exact le_rfl
public def step : ℝ := t.H / P.k
lemma step_pos : 0 < step P t := div_pos t.H_pos (k_pos P)
lemma k_step : P.k * step P t = t.H := mul_div_cancel₀ _ (k_pos P).ne'
public structure Record where
  c : P.Code
  z : P.Axis → ℤ
  factor : ∀ ℓ, Factors P.E (t.val ℓ)
  eval_g : ∀ ℓ x, eval z ((digitForm c).g ℓ x) = (factor ℓ).g x
  z_bound : ∀ i, |(z i : ℝ)| ≤ exp (step P t) + 1
  cost : ∀ ℓ x,
    (digitForm c).n ℓ x * step P t ≤ log ((factor ℓ).g x) + step P t
private lemma choose_count {g : ℕ} (gp : 0 < g) (gle : log g ≤ t.H) :
    ∃ i : Fin (P.k + 1),
      (↑(i.val + 1) : ℝ) * step P t ≤ log g + step P t ∧
      g < exp ((↑(i.val + 1) : ℝ) * step P t) := by
  have hs := step_pos P t
  have hlog : 0 ≤ log g := log_nonneg (Nat.one_le_cast.mpr gp)
  let q := log g / step P t
  have hq : q ≤ P.k := (div_le_iff₀ hs).mpr ((k_step P t).symm ▸ gle)
  refine ⟨⟨⌊q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hq)⟩, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hlog hs.le))) le_rfl
  · rw [← log_lt_iff_lt_exp (Nat.cast_pos.mpr gp), ← div_lt_iff₀ hs, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one q
lemma exists_record : Nonempty (Record P t) := by
  let G (ℓ) := Classical.choice (exists_factors (E_pos P) (entry_pos t ℓ))
  choose c low high using fun ℓ x =>
    choose_count P t ((G ℓ).pos x) (((G ℓ).log_le x).trans (entry_le t ℓ))
  change P.Code at c
  choose d hd using fun ℓ x => Digits.write none (coord c ℓ x) (high ℓ x)
  let b := Digits.base (step P t)
  let z : P.Axis → ℤ
    | none => b
    | some (ℓ, x, j) =>
      if h : j.val < len c ℓ x then (d ℓ x ⟨j.val, h⟩).val else 0
  refine ⟨⟨c, z, G, ?_, ?_, low⟩⟩
  · intro ℓ x
    apply hd ℓ x z rfl
    intro j
    simp [coord, z]
  · rintro (_ | ⟨ℓ, x, j⟩)
    · simpa [z, b] using Digits.base_le (step P t)
    · dsimp [z]
      split
      next h =>
        push_cast
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Nat.cast_le.mpr (d ℓ x ⟨j.val, h⟩).isLt.le).trans (Digits.base_le _)
      next =>
        simp only [Int.cast_zero, abs_zero]
        positivity
lemma step_big (bad : P.Bad t) : P.k ≤ step P t := by
  apply (le_div_iff₀ (k_pos P)).mpr
  rw [← sq]
  exact (pow_le_pow_right₀ P.one_le_k (by decide : 2 ≤ (3 : ℕ))).trans bad.1
lemma eps_step (bad : P.Bad t) : 100 ≤ P.eps * step P t :=
  (hundred_le_eps_mul_k P).trans (mul_le_mul_of_nonneg_left (step_big P t bad) P.epos.le)
lemma step_le : step P t ≤ t.H := by
  conv_rhs => rw [← k_step P t]
  exact le_mul_of_one_le_left (step_pos P t).le P.one_le_k
namespace Record
variable {P t} (r : Record P t)
lemma small (bad : P.Bad t) (i) :
    |(r.z i : ℝ)| ≤ exp (2 * t.H / P.k) := by
  have hs : 1 ≤ step P t := P.one_le_k.trans (step_big P t bad)
  have he : 2 ≤ exp (step P t) := by linarith only [hs, add_one_le_exp (step P t)]
  refine (r.z_bound i).trans ?_
  rw [mul_div_assoc, ← step, two_mul, exp_add]
  nlinarith only [he]
lemma eval_entry (ℓ) : eval r.z ((digitForm r.c).a ℓ) = t.val ℓ := by
  conv_rhs => rw [← (r.factor ℓ).prod_pow]
  simp only [Form.a, map_prod, map_pow, r.eval_g, Nat.cast_prod, Nat.cast_pow]
end Record
end OAI.NumberTheory.ABC.Rational.Probes
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesBounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {E : ℕ} {ε : ℝ} {T J : ℕ}
lemma quota'_le (hε : 0 ≤ ε) (x : Fin E) :
    quota' ε T J x ≤ powIdx x * T := by
  refine (Nat.sub_le ..).trans (Nat.floor_le_of_le ?_)
  rw [Nat.cast_mul, mul_comm _ (T : ℝ)]
  gcongr
  have : 0 ≤ 2 * ε * powIdx x := by positivity
  linarith
variable {σ : Type} (F : Form σ E)
lemma k_le_mu (hε : 0 ≤ ε) (ℓ) : F.k ℓ ≤ F.mu ε ℓ := by
  have hk : (F.k ℓ : ℝ) ≤ F.K := Nat.cast_le.mpr (F.k_le ℓ)
  unfold Form.mu
  split
  · subst ℓ
    have := mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ 1 / 2 + ε by positivity)
    linarith
  · exact hk
lemma mu_le (hε : ε ≤ 1 / 2) (ℓ) : F.mu ε ℓ ≤ F.K := by
  unfold Form.mu
  split
  · exact sub_le_self _ (mul_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr (F.k_le 0))) (sub_nonneg.mpr hε))
  · rfl
lemma budget (hε : 0 ≤ ε) (hT : 0 < T) (ℓ) :
    (F.degH ε T J ℓ : ℝ) + F.L ε T J ℓ ≤
      (F.mu ε ℓ + 2) * T := by
  have hd : F.degH ε T J ℓ ≤ F.k ℓ * T := by
    unfold Form.degH Form.k
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [mul_right_comm (powIdx x)]
    exact Nat.mul_le_mul_right _ (quota'_le hε x)
  have hd' : (F.degH ε T J ℓ : ℝ) ≤ F.mu ε ℓ * T := by
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (k_le_mu F hε _) (by positivity)
  unfold Form.L
  rw [Nat.cast_add]
  linarith only [Nat.ceil_lt_add_one (sub_nonneg.mpr hd'),
    (Nat.one_le_cast (α := ℝ)).mpr hT]
lemma degree_h (ℓ) :
    (F.h ε T J ℓ).totalDegree ≤ F.degH ε T J ℓ := by
  refine (totalDegree_finsetProd ..).trans ?_
  exact Finset.sum_le_sum (fun x _ =>
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (F.deg ℓ x)))
lemma norm_h (ℓ) (hg : ∀ x, ‖F.g ℓ x‖ ≤ exp (F.n ℓ x)) :
    ‖F.h ε T J ℓ‖ ≤ exp (F.degH ε T J ℓ) := by
  unfold Form.degH
  rw [Nat.cast_sum, exp_sum]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod (by intros; positivity) ?_)
  intro x _
  rw [Nat.cast_mul, exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (hg x) _)
private lemma norm_translate {w d : ℝ} {z : σ → ℤ} (hw : 0 ≤ w)
    (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (P : MvPolynomial σ ℤ) (hn : ‖P‖ ≤ exp d) (hd : P.totalDegree ≤ d) :
    ‖MvPolynomial.translate z P‖ ≤ exp ((w + 3) * d) := by
  have hX (i : σ) : ‖C (z i) + X i‖ ≤ exp (w + 2) := by
    refine (norm_add_le ..).trans ?_
    rw [norm_C, Int.norm_eq_abs, norm_X, exp_add]
    linarith only [hz i, one_le_exp hw,
      mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos w).le]
  refine (norm_bind₁_le_pow (one_le_exp (by positivity)) hX P).trans ?_
  rw [← exp_nat_mul, show (w + 3) * d = d + d * (w + 2) by ring, exp_add]
  gcongr
lemma abs_S_le (hε : 0 ≤ ε) (hT : 0 < T)
    {w : ℝ} {z : σ → ℤ} (hw : 0 ≤ w) (hz : ∀ i, |(z i : ℝ)| ≤ exp w + 1)
    (ℓ) (hg : ∀ x, ‖F.g ℓ x‖ ≤ exp (F.n ℓ x)) (r c) :
    |(F.S ε T J z ℓ r c : ℝ)| ≤
      exp (((w + 3) * (F.mu ε ℓ + 2)) * T) := by
  rcases r with ⟨ℓ', m⟩
  rw [← Int.norm_eq_abs, Form.S_apply]
  split
  case isFalse => rw [norm_zero]; exact (exp_pos _).le
  case isTrue h =>
    change ℓ' = ℓ at h
    subst ℓ'
    rw [mul_assoc (w + 3)]
    have hb := budget (J := J) F hε hT ℓ
    refine (norm_coeff_le ..).trans (norm_translate hw hz _ ?_ ?_)
    · refine (norm_mul_le ..).trans ?_
      rw [norm_monomial, norm_one, mul_one]
      exact (norm_h F ℓ hg).trans (exp_le_exp.mpr
        ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hb))
    · refine le_trans ?_ hb
      rw [← Nat.cast_add, Nat.cast_le]
      exact (totalDegree_mul ..).trans (add_le_add (degree_h F ℓ)
        ((totalDegree_monomial_le ..).trans m.le))
end OAI.NumberTheory.ABC.Rational.Probes
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesArch ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
namespace Record
open Real
variable {P : Param} {t : Triple} (r : Record P t)
private lemma cost_entry (ℓ) :
    ((digitForm r.c).k ℓ : ℝ) * step P t ≤ log (t.val ℓ) + P.eps * t.H := by
  calc
    _ ≤ ∑ x, powIdx x * (log ((r.factor ℓ).g x) + step P t) := by
      rw [Form.k, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_le_sum (fun x _ => ?_)
      rw [Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (r.cost ℓ x) (by positivity)
    _ ≤ _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, (r.factor ℓ).sum_log, ← Finset.sum_mul]
      conv_rhs => rw [← k_step P t, ← mul_assoc]
      have hs : (∑ x : Fin P.E, (powIdx x : ℝ)) ≤ (P.s : ℝ) ^ 2 := by
        exact_mod_cast sum_powIdx P
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        ((hs.trans (le_mul_of_one_le_left (by positivity) (by norm_num))).trans (headroom P))
        (step_pos P t).le)
private lemma cost_global :
    ((digitForm r.c).K : ℝ) * step P t ≤ t.H + P.eps * t.H := by
  obtain ⟨ℓ, he⟩ := K_eq r.c
  rw [he]
  exact (r.cost_entry ℓ).trans (add_le_add (entry_le t ℓ) le_rfl)
private lemma cost_all (ℓ) :
    (digitForm r.c).mu P.eps ℓ * step P t ≤ t.H + P.eps * t.H :=
  (mul_le_mul_of_nonneg_right (mu_le _ (eps_le_half P) ℓ) (step_pos P t).le).trans r.cost_global
private lemma cost_first :
    (digitForm r.c).mu P.eps 0 * step P t ≤
      (t.H + log t.a) / 2 + 2 * P.eps * t.H := by
  have ha := r.cost_entry 0
  change _ ≤ log t.a + _ at ha
  have hp := P.epos
  have hp' : 0 ≤ 1 / 2 - P.eps := sub_nonneg.mpr (eps_le_half P)
  rw [Form.mu, if_pos rfl]
  linear_combination
    (1 / 2 + P.eps) * r.cost_global + (1 / 2 - P.eps) * ha +
    P.eps * Real.log_nonneg (Nat.one_le_cast.mpr t.apos)
private lemma pay_errors (bad : P.Bad t) (ℓ) :
    (step P t + 3) * ((digitForm r.c).mu P.eps ℓ + 2) ≤
      (digitForm r.c).mu P.eps ℓ * step P t + 3 * P.eps * t.H := by
  have hp := P.epos
  have h₁ : 2 * step P t ≤ P.eps * t.H := by
    conv_rhs => rw [← k_step P t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 100).trans (hundred_le_eps_mul_k P))
      (step_pos P t).le
  have h₂ : 6 ≤ P.eps * t.H :=
    ((by norm_num : (6 : ℝ) ≤ 100).trans (eps_step P t bad)).trans
      (mul_le_mul_of_nonneg_left (step_le P t) hp.le)
  have h₃ : 3 * (digitForm r.c).mu P.eps ℓ ≤ P.eps * t.H := by
    have hm := (Nat.cast_nonneg _).trans (k_le_mu (digitForm r.c) hp.le ℓ)
    have hH := t.H_pos
    linear_combination
      P.eps / 2 * r.cost_all ℓ +
      (digitForm r.c).mu P.eps ℓ / 2 * ((by norm_num : (6 : ℝ) ≤ 100).trans (eps_step P t bad)) +
      P.eps * t.H / 2 * ((eps_le_half P).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  linear_combination h₁ + h₂ + h₃
lemma arch_all (bad : P.Bad t) {T J : ℕ} (hT : 0 < T) (ℓ i j) :
    |((digitForm r.c).S P.eps T J r.z ℓ i j : ℝ)| ≤ exp (3 * (T * t.H)) := by
  refine (abs_S_le _ P.epos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c ℓ) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad ℓ).trans ?_) (by positivity)
  have hH := t.H_pos
  linear_combination r.cost_all ℓ + 4 * t.H * eps_le_half P
lemma arch_first (bad : P.Bad t) {T J : ℕ} (hT : 0 < T) (i j) :
    |((digitForm r.c).S P.eps T J r.z 0 i j : ℝ)| ≤
      exp (T * ((t.H + log t.a) / 2 + 5 * P.eps * t.H)) := by
  refine (abs_S_le _ P.epos.le hT (step_pos P t).le r.z_bound _ (norm_g r.c 0) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ)]
  refine mul_le_mul_of_nonneg_right ((r.pay_errors bad 0).trans ?_) (by positivity)
  linear_combination r.cost_first
end Record
end OAI.NumberTheory.ABC.Rational.Probes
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

-- === MOD: OAI.NumberTheory.Transcendence.PolyAction.Coords ===
section

end

-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesDimensions ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.Transcendence.PolyAction
open Fintype (card)
private lemma ascFactorial_bound {a b k : ℕ} (hk : 0 < k)
    (h : a ≤ k * b) (n : ℕ) :
    a.ascFactorial n ≤ k ^ n * b.ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.ascFactorial_succ, pow_succ', Nat.ascFactorial_succ, mul_mul_mul_comm k]
    refine Nat.mul_le_mul ?_ ih
    rw [mul_add]
    exact Nat.add_le_add h (Nat.le_mul_of_pos_left _ hk)
lemma compare_card (σ : Type*) [Fintype σ] {a b k : ℕ}
    (hk : 0 < k) (h : a + 1 ≤ k * (b + 1)) :
    card (Mon σ a) ≤ k ^ card σ * card (Mon σ b) := by
  refine Nat.le_of_mul_le_mul_left ?_ (card σ).factorial_pos
  rw [Mon.card, Mon.card,
    ← Nat.ascFactorial_eq_factorial_mul_choose, mul_left_comm,
    ← Nat.ascFactorial_eq_factorial_mul_choose]
  exact ascFactorial_bound hk h _
variable (P : Param)
private lemma J_lo (T : ℕ) : T ≤ P.k * (P.J T + 1) := by
  have h := (Nat.lt_floor_add_one (P.rho * T)).le
  change 1 / (P.s : ℝ) ^ 3 * T ≤ (P.J T : ℝ) + 1 at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' (pow_pos P.s_pos _)] at h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_right (s_cube_le P) (by positivity))
private lemma J_hi (T : ℕ) : P.J T ≤ T := by
  refine Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) ?_)
  linarith only [P.rho_le, P.ele]
private lemma k_bound : 10 ≤ P.k := by exact_mod_cast ten_le_k P
private lemma axis_margin : 1 + 3 * card P.Axis + 2 * card P.Axis ≤ P.k ^ 3 := by
  rw [pow_succ]
  have := k_bound P
  have sq : 1 ≤ P.k ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith only [sq, axis_le P, Nat.mul_le_mul_left (P.k ^ 2) (k_bound P)]
variable {P} (c : P.Code) {T : ℕ}
private lemma L_hi (hT : P.k ^ 2 ≤ T) (ℓ) :
    (digitForm c).L P.eps T (P.J T) ℓ + 1 ≤ P.k ^ 2 * T := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hb := budget (J := P.J T) (digitForm c) P.epos.le (T_pos P hT) ℓ
  calc
    _ ≤ ((digitForm c).mu P.eps ℓ + 3) * T := by
      linarith only [hb, (Nat.one_le_cast (α := ℝ)).mpr (T_pos P hT),
        Nat.cast_nonneg (α := ℝ) ((digitForm c).degH P.eps T (P.J T) ℓ)]
    _ ≤ _ := by
      gcongr
      exact (add_le_add_left (mu_le (digitForm c) (eps_le_half P) ℓ) _).trans
        (by exact_mod_cast K_rough c)
private lemma ratio (hT : P.k ^ 2 ≤ T) :
    card ((digitForm c).Row P.eps T (P.J T)) ≤
      P.k ^ (1 + 3 * card P.Axis) * card (Mon P.Axis (P.J T)) := by
  rw [Fintype.card_sigma]
  have hk := k_bound P
  calc
    _ ≤ ∑ _ : Fin 3,
          (P.k ^ 3) ^ (card P.Axis) * card (Mon P.Axis (P.J T)) := by
      refine Finset.sum_le_sum (fun ℓ _ => compare_card _ (by positivity) ?_)
      rw [pow_succ, mul_assoc]
      exact (L_hi c hT ℓ).trans (Nat.mul_le_mul_left _ (J_lo P T))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        pow_add, pow_one, pow_mul, mul_assoc P.k]
      gcongr
      omega
open Real
lemma fits (hT : P.k ^ 2 ≤ T) : P.Fits (digitForm c) T := by
  have hk := k_bound P
  have hk' := k_pos P
  have hkt := k_le_T P hT
  have hd := axis_margin P
  have he : P.k ^ 3 ≤ P.k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have col : card (Mon P.Axis (P.J T)) ≤ T ^ (2 * card P.Axis) := by
    rw [pow_mul]
    apply (Mon.card_le ..).trans
    gcongr
    have : 2 ≤ T := by omega
    nlinarith only [this, J_hi P T]
  have rat := ratio c hT
  constructor
  · apply rat.trans
    calc
      _ ≤ T ^ (1 + 3 * card P.Axis) * T ^ (2 * card P.Axis) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hkt _) col
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (hd.trans he)
  · exact col.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr rat)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow,
      log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne'), log_pow]
    gcongr
    calc
      _ ≤ (1 + 3 * card P.Axis : ℕ) * (P.k : ℝ) := by
        gcongr; exact log_le_self hk'.le
      _ ≤ _ := by
        norm_cast
        rw [pow_succ]
        gcongr
        exact (le_trans (by omega) hd).trans (Nat.pow_le_pow_right (by omega) (by decide))
end OAI.NumberTheory.ABC.Rational.Probes
end

-- === MOD: OAI.NumberTheory.ABC.Residual.HassePower ===
section
section
namespace OAI.NumberTheory.ABC.Residual
open MvPolynomial
variable {R σ ι : Type*} [CommSemiring R]
theorem dvd_coeff_pow (g : MvPolynomial σ R) (b : ℕ) (k : σ →₀ ℕ) :
    constantCoeff g ^ (b - k.degree) ∣ (g ^ b).coeff k := by
  classical
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change _ ∣ AddMonoidAlgebra.coeff _ i * AddMonoidAlgebra.coeff _ j
    rw [map_add]
    by_cases hj : j = 0
    · subst j
      rw [map_zero]
      have h0 : AddMonoidAlgebra.coeff g 0 = constantCoeff g := rfl
      rw [h0]
      have hm := mul_dvd_mul (ih i) (dvd_refl (constantCoeff g))
      rw [← pow_succ] at hm
      exact dvd_trans (pow_dvd_pow _ (by omega)) hm
    · have hj' : j.degree ≠ 0 := mt j.degree_eq_zero_iff.mp hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (ih i) _)
theorem dvd_coeff_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, constantCoeff (g i) ^ (b i - n)) ∣ ((∏ i ∈ s, g i ^ b i) * r).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_assoc, coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i, j⟩ hij
    obtain rfl : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_add] at hk
    exact mul_dvd_mul
      (dvd_trans (pow_dvd_pow _ (by omega)) (dvd_coeff_pow _ _ i))
      (ih j (by omega))
theorem dvd_hasse_prod_pow_mul (s : Finset ι) (g : ι → MvPolynomial σ R)
    (b : ι → ℕ) (r : MvPolynomial σ R) (k : σ →₀ ℕ) {n : ℕ} (hk : k.degree ≤ n) :
    (∏ i ∈ s, g i ^ (b i - n)) ∣ hasse k ((∏ i ∈ s, g i ^ b i) * r) := by
  simp only [← coeff_hasseSeries, map_mul, map_prod, map_pow]
  simpa only [constantCoeff_eq, coeff_hasseSeries, hasse_zero, LinearMap.id_coe, id_eq]
    using dvd_coeff_prod_pow_mul s (fun i => hasseSeries (g i)) b (hasseSeries r) k hk
end OAI.NumberTheory.ABC.Residual
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesDivisor ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Probes
open MvPolynomial Real
variable {E : ℕ}
public def remain (ε : ℝ) (T J : ℕ) (x : Fin E) : ℕ :=
  quota' ε T J x - J
variable {ε : ℝ} {T J : ℕ}
lemma remain_lb (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T) (x : Fin E) :
    T * (((1 / 2) - 3 * ε) * powIdx x - (1 / 2)) ≤ remain ε T J x := by
  have hu : (quota ε T x : ℝ) ≤ (remain ε T J x : ℝ) + 3 * J := by
    exact_mod_cast (by unfold remain quota'; omega :
      quota ε T x ≤ remain ε T J x + 3 * J)
  unfold quota at hu
  linear_combination hu + hJ + ε * T * ((Nat.one_le_cast (α := ℝ)).mpr (powIdx_pos x))
    + (Nat.lt_floor_add_one ((T : ℝ) * (((powIdx x : ℝ) - 1) / 2 - 2 * ε * powIdx x))).le
namespace Factors
variable {n : ℕ} (G : Factors E n)
public def divisor (ε : ℝ) (T J : ℕ) : ℕ :=
  ∏ x, G.g x ^ remain ε T J x
lemma divisor_pos : 0 < G.divisor ε T J :=
  Finset.prod_pos (fun x _ => pow_pos (G.pos x) _)
lemma divisor_dvd_pow (hε : 0 ≤ ε) :
    G.divisor ε T J ∣ n ^ T := by
  conv_rhs => rw [← G.prod_pow, ← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro x _
  rw [← pow_mul]
  exact pow_dvd_pow _ ((Nat.sub_le ..).trans (quota'_le hε x))
lemma divisor_dvd_probe {σ : Type} (F : Form σ E)
    (z : σ → ℤ) (ℓ) (hg : ∀ x, eval z (F.g ℓ x) = G.g x) (r c) :
    (G.divisor ε T J : ℤ) ∣ F.S ε T J z ℓ r c := by
  rw [Form.S_apply]
  split
  case isFalse => exact dvd_zero _
  unfold Form.h divisor remain
  rw [coeff_translate, Nat.cast_prod]
  simp_rw [Nat.cast_pow, ← hg, ← map_pow, ← map_prod]
  exact map_dvd _ (Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ c.le)
lemma log_divisor_lb (hε : 0 ≤ ε) (hJ : 3 * (J : ℝ) + 1 ≤ ε * T)
    (hn : 0 < n) (hE : 1 / (E : ℝ) ≤ 2 * ε) :
    T * ((log n - log (radical n)) / 2 - 4 * ε * log n)
      ≤ log (G.divisor ε T J) := by
  have hover : ∑ x, log (G.g x) ≤ log (radical n) + log n * (2 * ε) :=
    G.overhead.trans (by
      rw [div_eq_mul_one_div (log (n : ℝ))]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hE (Real.log_nonneg (Nat.one_le_cast.mpr hn))))
  calc
    _ ≤ T * ((1 / 2 - 3 * ε) * log n - 1 / 2 * ∑ x, log (G.g x)) := by
      linear_combination (T : ℝ) / 2 * hover
    _ = ∑ x, (T * ((1 / 2 - 3 * ε) * powIdx x - 1 / 2)) * log (G.g x) := by
      rw [← G.sum_log, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      rw [divisor, G.log_prod]
      exact Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_right (remain_lb hε hJ x) (G.log_nonneg x))
end Factors
end OAI.NumberTheory.ABC.Rational.Probes
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ProbesMain ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open Real Probes
variable (t : Triple)
private lemma entries_pairwise :
    Pairwise (fun i j => (t.val i).Coprime (t.val j)) := by
  have hac : t.a.Coprime t.c := by rw [← t.add]; exact Nat.coprime_self_add_right.mpr t.cop
  have hbc : t.b.Coprime t.c := by rw [← t.add]; exact Nat.coprime_add_self_right.mpr t.cop.symm
  intro i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact t.cop
  · exact hac
  · exact t.cop.symm
  · exact (h rfl).elim
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · exact (h rfl).elim
private lemma sum_log_rad : ∑ ℓ, log (radical (t.val ℓ)) = t.R := by
  have habc : (t.a * t.b).Coprime t.c :=
    (entries_pairwise t (by decide : (0 : Fin 3) ≠ 2)).mul_left
      (entries_pairwise t (by decide : (1 : Fin 3) ≠ 2))
  rw [Fin.sum_univ_three, Triple.R, log_radical_mul habc, log_radical_mul t.cop]
  rfl
variable {t} {P : Param}
private lemma second_large (bad : P.Bad t) : t.H ≤ log t.b + P.eps * t.H := by
  calc
    _ ≤ log (t.b * 2) := by
      have hab : t.c ≤ t.b * 2 := by rw [← t.add, mul_two]; gcongr; exact t.ab
      exact log_le_log (Nat.cast_pos.mpr t.cpos) (by exact_mod_cast hab)
    _ = log t.b + log 2 := log_mul (Nat.cast_ne_zero.mpr t.bpos.ne') (by norm_num)
    _ ≤ _ := by
      have h : 100 ≤ P.eps * t.H :=
        (eps_step P t bad).trans (mul_le_mul_of_nonneg_left (step_le P t) P.epos.le)
      exact add_le_add le_rfl
        ((log_le_self (by norm_num : (0 : ℝ) ≤ 2)).trans ((by norm_num : (2 : ℝ) ≤ 100).trans h))
private lemma gain (bad : P.Bad t) :
    (t.H + log t.a) / 2 + 5 * P.eps * t.H + 1 / P.s * t.H ≤
      ((∑ ℓ, log (t.val ℓ)) - t.R) / 2 - 12 * P.eps * t.H := by
  rw [Fin.sum_univ_three]
  change _ ≤ ((log t.a + log t.b + t.H) - t.R) / 2 - 12 * P.eps * t.H
  have hs : 1 / P.s ≤ P.eps := (div_le_iff₀ P.s_pos).mpr
    ((by norm_num : (1 : ℝ) ≤ 10 ^ 6).trans P.s_mul)
  have hH := t.H_pos
  have hp := P.epos
  linear_combination second_large bad / 2 + bad.2 / 2 + t.H * hs +
    (63 / 2) * (mul_nonneg hp.le hH.le)
variable (r : Record P t) {T : ℕ}
private lemma per_entry (hT : P.k ^ 2 ≤ T) (ℓ) :
    T * ((log (t.val ℓ) - log (radical (t.val ℓ))) / 2 - 4 * P.eps * t.H) ≤
      log ((r.factor ℓ).divisor P.eps T (P.J T)) := by
  have hp := P.epos
  have hJ : 3 * (P.J T : ℝ) + 1 ≤ P.eps * T := by
    have j : (P.J T : ℝ) ≤ P.rho * T := Nat.floor_le (mul_nonneg P.rho_pos.le (by positivity))
    have jt : 100 ≤ P.eps * T :=
      (hundred_le_eps_mul_k P).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (k_le_T P hT)) hp.le)
    linarith only [j, jt, mul_le_mul_of_nonneg_right P.rho_le (Nat.cast_nonneg T)]
  have hE : 1 / (P.E : ℝ) ≤ 2 * P.eps := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (E_pos P))]
    have h : 3 ≤ P.eps * P.E := (div_le_iff₀' hp).mp (Nat.le_ceil _)
    linarith only [h]
  apply le_trans _ ((r.factor ℓ).log_divisor_lb hp.le hJ (entry_pos t ℓ) hE)
  gcongr
  exact entry_le t ℓ
lemma Probes.Record.good (bad : P.Bad t) (hT : P.k ^ 2 ≤ T) :
    GoodProbe (1 / (P.s : ℝ) * (T * t.H)) (T * t.H)
      ((digitForm r.c).S P.eps T (P.J T) r.z) := by
  refine ⟨r.arch_all bad (T_pos P hT), ?_, ?_⟩
  ·
    refine ⟨fun ℓ => (r.factor ℓ).divisor P.eps T (P.J T),
      fun ℓ => (r.factor ℓ).divisor_pos, ?_, ?_, ?_⟩
    · intro i j h
      exact Nat.Coprime.of_dvd ((r.factor i).divisor_dvd_pow P.epos.le)
        ((r.factor j).divisor_dvd_pow P.epos.le) ((entries_pairwise t h).pow _ _)
    · exact fun ℓ => (r.factor ℓ).divisor_dvd_probe (digitForm r.c) r.z ℓ (r.eval_g ℓ)
    · intro i j
      apply (r.arch_first bad (T_pos P hT) i j).trans
      rw [exp_le_exp, le_sub_iff_add_le]
      apply le_trans _ (Finset.sum_le_sum (fun ℓ _ => per_entry r hT ℓ))
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, sum_log_rad, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linear_combination (T : ℝ) * gain bad
  ·
    intro ℓ h i j k
    rw [Form.S_apply, Form.S_apply]
    split
    · next hi => rw [if_neg (hi.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]
theorem probeLemma : ProbeLemma := by
  intro P
  refine ⟨axis_le P, digitForm, fun c _ h => fits c h, ?_⟩
  intro t bad
  obtain ⟨r⟩ := exists_record P t
  exact ⟨r.c, r.z, r.small bad, r.eval_entry, fun _ h => r.good bad h⟩
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}
lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := if_pos h
lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := if_neg h
@[simp] lemma arch_zero (v : P) : arch v 0 = 0 := by simp [arch]
lemma arch_add (v : P) (a b : ℝ) : arch v (a + b) = arch v a + arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_neg (v : P) (a : ℝ) : arch v (-a) = - arch v a := by
  by_cases h : IsArch v <;> simp [arch, h]
lemma arch_sub (v : P) (a b : ℝ) : arch v (a - b) = arch v a - arch v b := by
  rw [sub_eq_add_neg, arch_add, arch_neg, ← sub_eq_add_neg]
lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]
 lemma arch_mono (v : P) {a b : ℝ} (h : a ≤ b) : arch v a ≤ arch v b := by
  unfold arch
  split <;> [exact h; exact le_rfl]
lemma arch_nonneg (v : P) {a : ℝ} (h : 0 ≤ a) : 0 ≤ arch v a :=
  (arch_zero _).symm.trans_le (arch_mono v h)
export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)
section
variable [Laws P] {f g : P → ℝ}
lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)
lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h
lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg
lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf
lemma Light.abs (hf : Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)
lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)
lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg
lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩
lemma Light.max (hf : Light f) (hg : Light g) : Light fun v => max (f v) (g v) := by
  refine light_squeeze hf (hf.abs.add hg.abs) (fun _ => le_max_left ..) fun v => ?_
  exact max_le
    ((le_abs_self _).trans <| le_add_of_nonneg_right (abs_nonneg _))
    ((le_abs_self _).trans <| le_add_of_nonneg_left (abs_nonneg _))
lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)
lemma mean_nonneg (hf : Light f) (h : ∀ v, 0 ≤ f v) : 0 ≤ mean f :=
  mean_zero.symm.trans_le (mean_mono light_zero hf h)
lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf
lemma mean_sub (hf : Light f) (hg : Light g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg, mean_neg hg]
end
public structure HasMean (f : P → ℝ) (m : ℝ) : Prop where
  light : Light f
  eq : mean f = m
theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩
section
variable [Laws P] {f g : P → ℝ} {a b : ℝ}
theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h
theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩
theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩
theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩
theorem HasMean.neg (hf : HasMean f a) : HasMean (fun v => -f v) (-a) :=
  ⟨hf.light.neg, by rw [mean_neg hf.light, hf.eq]⟩
theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩
theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light, by rw [mean_sub hf.light hg.light, hf.eq, hg.eq]⟩
theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩
theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))
lemma light_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) : Light (fun v => ∑ i ∈ s, f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light
lemma mean_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) :
    mean (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, mean (f i) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).eq
lemma exists_light_bound [Finite ι] {f : ι → P → ℝ}
    (h : ∀ i, Light (f i)) :
    ∃ g, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ v i, f i v ≤ g v := by
  cases nonempty_fintype ι
  refine ⟨_, light_sum (s := Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
end
theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v
theorem isSeminorm_zero (v : P) : IsSeminorm v (fun _ : V => 0) where
  nonneg _ := le_rfl
  add_le := by simp
  smul := by simp
  nonarch _ _ _ := le_max_left ..
variable {v : P}
namespace IsSeminorm
variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg
theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0
theorem map_neg (x : V) : g (-x) = g x := by simpa using hg.smul (-1) x
theorem sub_le (x y : V) : g (x - y) ≤ g x + g y := by
  simpa only [sub_eq_add_neg, hg.map_neg] using hg.add_le x (-y)
theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _
theorem scale {c : ℝ} (hc : 0 ≤ c) : IsSeminorm v (fun x => c * g x) where
  nonneg x := mul_nonneg hc (hg.nonneg x)
  add_le x y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x := by rw [hg.smul, mul_left_comm]
  nonarch hv x y := by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc
theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)
theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)
theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h
theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)
end IsSeminorm
theorem isSeminorm_iSup {g : ι → V → ℝ} (hg : ∀ i, IsSeminorm v (g i))
    (hb : ∀ x, BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i, g i x) := by
  have h0 (x : V) : 0 ≤ ⨆ i, g i x := iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0, fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_, fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc
theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)
theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩
theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)
theorem submodule (S : Submodule K V) : IsGauge v (fun x : S => g x) :=
  hg.comp S.subtype_injective
theorem of_le {h : V → ℝ} (hh : IsSeminorm v h) (C : ℝ)
    (hC : ∀ x, g x ≤ C * h x) : IsGauge v h := by
  refine ⟨hh, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp f
  refine ⟨exp c * C, fun x => (hc x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le
theorem scale {c : ℝ} (hc : 0 < c) : IsGauge v (fun x => c * g x) :=
  hg.of_le (hg.toIsSeminorm.scale hc.le) (c⁻¹) (fun _ => (inv_mul_cancel_left₀ hc.ne' _).symm.le)
end IsGauge
namespace Good
variable {g : P → V → ℝ} (hg : Good g)
include hg
theorem isGauge (v) : IsGauge v (g v) := by
  refine ⟨hg.seminorm v, fun f => ?_⟩
  obtain ⟨E, -, h⟩ := hg.lower f
  exact ⟨_, h v⟩
theorem nonneg (v) (x) : 0 ≤ g v x := (hg.seminorm v).nonneg x
theorem pos (v) {x} (hx : x ≠ 0) : 0 < g v x := (hg.isGauge v).pos hx
theorem map_zero (v) : g v 0 = 0 := (hg.seminorm v).map_zero
theorem smul (v) (a : K) (x) : g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..
theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    Good (fun v x => g v (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _, fun _ => hg.upper _, fun l => ?_⟩
  obtain ⟨E, hE, h⟩ := hg.lower (l.comp r)
  refine ⟨E, hE, fun v x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h v (f x)
theorem submodule (S : Submodule K V) : Good (fun v (x : S) => g v x) :=
  hg.comp S.subtype_injective
variable [Laws P]
theorem upper_finite [Finite ι] (x : ι → V) :
    ∃ E, Light E ∧ ∀ v i, g v (x i) ≤ exp (E v) := by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩
theorem lower_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x i, abv v (f i x) ≤ exp (E v) * g v x := by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩
theorem of_compare {h : P → V → ℝ} (hs : ∀ v, IsSeminorm v (h v))
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v x, g v x ≤ exp (E v) * h v x)
    (hf : ∀ v x, h v x ≤ exp (F v) * g v x) : Good h := by
  refine ⟨hs, fun x => ?_, fun f => ?_⟩
  · obtain ⟨A, hA, ha⟩ := hg.upper x
    refine ⟨_, hF.add hA, fun v => (hf _ _).trans ?_⟩
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (ha _) (exp_pos _).le
  · obtain ⟨A, hA, ha⟩ := hg.lower f
    refine ⟨_, hA.add hE, fun v x => (ha _ _).trans ?_⟩
    rw [exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (he _ _) (exp_pos _).le
theorem scale {E : P → ℝ} (hE : Light E) :
    Good (fun v x => exp (E v) * g v x) := by
  refine hg.of_compare (fun v => (hg.seminorm v).scale (exp_pos _).le) hE.neg hE
    (fun v x => ?_) (fun _ _ => le_rfl)
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
theorem light_log (x : V) : Light fun v => log (g v x) := by
  by_cases hx : x = 0
  · simpa only [hx, hg.map_zero, log_zero] using (light_zero (P := P))
  obtain ⟨A, hA, ha⟩ := hg.upper x
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B, hB, hb⟩ := hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp, exp_log (hg.pos v hx), exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_comm]
  simpa [hf] using hb v x
theorem hasMean_height (x : V) : HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean
theorem height_zero : height g 0 = 0 := by simp [height, hg.map_zero, mean_zero]
theorem height_smul {a : K} (ha : a ≠ 0) (x : V) :
    height g (a • x) = height g x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have e v : log (g v (a • x)) = log (abv v a) + log (g v x) := by
    rw [hg.smul, log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)
theorem height_le {x : V} (hx : x ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, g v x ≤ exp (E v)) :
    height g x ≤ mean E :=
  (hg.hasMean_height x).le hE.hasMean (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (h v))
theorem neg_le_height {x : V} {a : K} (ha : a ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, abv v a ≤ exp (E v) * g v x) :
    - mean E ≤ height g x := by
  rw [neg_le_iff_add_nonneg']
  refine (hasMean_log a).le (hE.hasMean.add (hg.hasMean_height _)) (fun v => ?_)
  exact (log_le_iff_le_exp ((abv v).pos ha)).mpr ((h v).trans (by
    rw [exp_add]; exact mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le))
end Good
theorem isGauge_abv (v : P) : IsGauge v (abv v) where
  toIsSeminorm := isSeminorm_abv v
  bound f := by
    refine ⟨abv v (f 1), fun x => ?_⟩
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
theorem good_abv [Laws P] : Good (fun v : P => abv v) where
  seminorm := isSeminorm_abv
  upper x := ⟨_, light_log x, fun _ => le_exp_log _⟩
  lower f := by
    refine ⟨_, light_log (f 1), fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
omit [AddCommGroup V] [Module K V] in
theorem copies_le {g : V → ℝ} {x : ι → V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (x i) ≤ c) : copies g x ≤ c := Real.iSup_le h hc
omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g : V → ℝ) (x : ι → V) (i : ι) :
    g (x i) ≤ copies g x := le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i
theorem IsSeminorm.copies [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g) :
    IsSeminorm v (copies (ι := ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ := fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)
theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) (i : ι) (x : V) : Gauge.copies g (Pi.single i x) = g x := by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i
theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) {h : W → ℝ} (hh : IsSeminorm v h)
    (f : (ι → V) →ₗ[K] W) {c : ℝ}
    (hf : ∀ y i, h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [exp_add, mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)
theorem IsGauge.copies [Finite ι] {g : V → ℝ} (hg : IsGauge v g) :
    IsGauge v (copies (ι := ι) g) := by
  refine ⟨hg.toIsSeminorm.copies, fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c, hc⟩ := hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_, hg.bound_on_copies (isSeminorm_abv _) f (c := c) hc⟩
theorem Good.copies [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => copies (ι := ι) (g v)) := by
  refine ⟨fun v => (hg.seminorm v).copies, fun x => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.upper_finite x
    exact ⟨E, hE, fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E, hE, h⟩ := hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_, (light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c := E v) (h v)⟩
theorem sup_nonneg (v : P) (x : ι → K) : 0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)
theorem sup_le {x : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, abv v (x i) ≤ c) :
    sup v x ≤ c := Real.iSup_le h hc
theorem le_sup [Finite ι] (v : P) (x : ι → K) (i : ι) :
    abv v (x i) ≤ sup v x := le_copies _ _ _
theorem isGauge_sup [Finite ι] (v : P) : IsGauge v (sup (ι := ι) v) :=
  (isGauge_abv v).copies
theorem good_sup [Laws P] [Finite ι] : Good (sup (P := P) (ι := ι)) :=
  good_abv.copies
@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v : P) (i : ι) (x : K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x
theorem le_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) (x : V) (i : ι) :
    abv v (f x i) ≤ test v f x := le_sup v (f x) i
theorem test_le {f : V →ₗ[K] (ι → K)} {x : V} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, abv v (f x i) ≤ c) : test v f x ≤ c :=
  sup_le hc h
theorem test_nonneg (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : 0 ≤ test v f x :=
  sup_nonneg v (f x)
theorem isSeminorm_test [Finite ι] (v : P) (f : V →ₗ[K] (ι → K)) :
    IsSeminorm v (test v f) :=
  (isGauge_sup v).toIsSeminorm.comp f
theorem isGauge_test [Finite ι] (v : P) {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : IsGauge v (test v f) :=
  (isGauge_sup v).comp hf
theorem good_test [Laws P] [Finite ι] {f : V →ₗ[K] (ι → K)}
    (hf : Function.Injective f) : Good (fun v : P => test v f) :=
  good_sup.comp hf
theorem height_sup_nonneg [Laws P] [Finite ι] (x : ι → K) :
    0 ≤ height (sup (P := P)) x := by
  by_cases hx : x = 0
  · rw [hx, good_sup.height_zero]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  have := (good_sup (P := P)).neg_le_height (x := x) hi light_zero
    (fun v => by simpa using le_sup v x i)
  simpa [mean_zero] using this
theorem height_test_nonneg [Laws P] [Finite ι] (f : V →ₗ[K] (ι → K)) (x : V) :
    0 ≤ height (fun v : P => test v f) x :=
  height_sup_nonneg (f x)
theorem isGauge_repr [Finite ι] (v : P) (b : Basis ι K V) :
    IsGauge v (fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (isGauge_sup v).comp (f := b.equivFun.toLinearMap) b.equivFun.injective
theorem good_repr [Laws P] [Finite ι] (b : Basis ι K V) :
    Good (fun v : P => fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (good_sup (P := P)).comp (f := b.equivFun.toLinearMap) b.equivFun.injective
@[simp]
theorem sup_repr_self [Finite ι] (v : P) (b : Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1 := by simp [Finsupp.single_eq_pi_single]
theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)
theorem IsSeminorm.le_repr [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {c : ℝ} (h : ∀ i, g (b i) ≤ exp c) (x : V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x) := by
  rw [exp_add, mul_assoc, mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))
theorem isGauge_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) (c : ℝ) (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) : IsGauge v g :=
  (isGauge_repr v b).of_le hg (exp c) fun x =>
    sup_le (mul_nonneg (exp_pos _).le (hg.nonneg _)) (h x)
theorem good_of_basis [Laws P] [Finite ι] {g : P → V → ℝ}
    (hg : ∀ v, IsSeminorm v (g v)) (b : Basis ι K V)
    {E F : P → ℝ} (hE : Light E) (hF : Light F)
    (he : ∀ v i, g v (b i) ≤ exp (E v))
    (hf : ∀ v x i, abv v (b.repr x i) ≤ exp (F v) * g v x) : Good g :=
  (good_repr b).of_compare hg hF ((light_arch _).add hE)
    (fun v x => sup_le (mul_nonneg (exp_pos _).le ((hg v).nonneg _)) (hf v x))
    (fun v x => (hg v).le_repr b (he v) x)
theorem exists_exp_upper [Finite ι] (x : ι → ℝ) :
    ∃ c : ℝ, ∀ i, x i ≤ exp c := by
  obtain ⟨C, hC⟩ := (Set.finite_range x).bddAbove
  exact ⟨_, fun i => (hC (Set.mem_range_self i)).trans (le_exp_log _)⟩
theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord
theorem Good.lower_basis [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) (b : Basis ι K V) :
    ∃ E, Light E ∧ ∀ v x i, abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord
theorem IsSeminorm.compare_basis [Finite ι]
    {g h : V → ℝ} (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    (b : Basis ι K V) {c d : ℝ} (hc : ∀ i, g (b i) ≤ exp c)
    (hd : ∀ x i, abv v (b.repr x i) ≤ exp d * h x) (x) :
    g x ≤ exp (arch v (log (finrank K V)) + c + d) * h x := by
  refine (hg.le_repr b hc x).trans ?_
  rw [exp_add _ d, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sup_le (mul_nonneg (exp_pos _).le (hh.nonneg _)) (hd x)) (exp_pos _).le
theorem IsGauge.bound_map [FiniteDimensional K V]
    {g : V → ℝ} {h : W → ℝ} (hg : IsGauge v g) (hh : IsSeminorm v h) (f : V →ₗ[K] W) :
    ∃ c : ℝ, ∀ x, h (f x) ≤ exp c * g x := by
  let b := Module.finBasis K V
  obtain ⟨c, hc⟩ := exists_exp_upper (fun i => h (f (b i)))
  obtain ⟨d, hd⟩ := hg.lower_basis b
  exact ⟨_, (hh.comp f).compare_basis hg.toIsSeminorm b hc hd⟩
theorem Good.bound_map [Laws P] [FiniteDimensional K V]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) (f : V →ₗ[K] W) :
    ∃ E, Light E ∧ ∀ v x, h v (f x) ≤ exp (E v) * g v x := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, he⟩ := hh.upper_finite (fun i => f (b i))
  obtain ⟨F, hF, hf⟩ := hg.lower_basis b
  exact ⟨_, ((light_arch _).add hE).add hF,
    fun v => ((hh.seminorm v).comp f).compare_basis (hg.seminorm v) b (he v) (hf v)⟩
end OAI.NumberTheory.Transcendence.Arith.Gauge
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Det ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}
public def evalMatrix {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) : Matrix ι κ L :=
  Matrix.of fun i j => f i (x j)
@[simp]
theorem evalMatrix_apply {L : Type*} [AddCommMonoid L] [Module K L]
    (f : ι → V →ₗ[K] L) (x : κ → V) (i j) :
    evalMatrix f x i j = f i (x j) := rfl
theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]
section
variable {L : Type*} [Field L] [Algebra K L]
omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]
theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl
private theorem log_factorial_le (n : ℕ) : log n.factorial ≤ n * log n := by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos), exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)
variable {α : AbsoluteValue L ℝ}
theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1
theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))
end
theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h
theorem exists_frame (v : P) (g : V → ℝ) (b : Basis ι K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, frameCost v g b a ≤ logDet v g b + ε := by
  by_contra! h
  exact (le_logDet fun a => (h a).le).not_gt (lt_add_of_pos_right _ hε)
theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero
section
variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}
theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H
theorem tests_le_logDet (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (tests_le_frameCost hα f w hf b hd)
theorem det_tests_le (hα : IsSeminorm v α) (f : ι → V →ₗ[K] L)
    (hf : ∀ x i, α (f i x) ≤ g x) (b : Basis ι K V) :
    α (evalMatrix f b).det ≤
      exp (logDet v g b + finrank K V * arch v (log (finrank K V))) := by
  by_cases hd : (evalMatrix f b).det = 0
  · rw [hd, map_zero]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp (α.pos hd), ← sub_le_iff_le_add]
  simpa using tests_le_logDet (g := g) hα f (fun _ => 0) (by simpa) b hd
end
section
variable {g : V → ℝ}
theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a
theorem le_logDet_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (le_frameCost_of_repr b w h)
theorem le_logDet_of_repr_const (b : Basis ι K V) (c : ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) :
    - (finrank K V * (c + arch v (log (finrank K V)))) ≤ logDet v g b := by
  have H := le_logDet_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  rw [Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, nsmul_eq_mul] at H
  linear_combination H
@[simp]
theorem frameCost_self (v : P) (g : V → ℝ) (b : Basis ι K V) :
    frameCost v g b b = ∑ i, log (g (b i)) := by simp [frameCost, Basis.det_self]
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩
theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a
theorem logDet_le_sum (b : Basis ι K V) : logDet v g b ≤ ∑ i, log (g (b i)) := by
  rw [← frameCost_self v]
  exact hg.logDet_le_frameCost ..
theorem logDet_le_of_basis (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ i, g (b i) ≤ exp (w i)) : logDet v g b ≤ ∑ i, w i :=
  (hg.logDet_le_sum b).trans <| Finset.sum_le_sum
    fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)
theorem logDet_le_zero (b : Basis ι K V) (h : ∀ i, g (b i) ≤ 1) : logDet v g b ≤ 0 := by
  simpa using hg.logDet_le_of_basis b (fun _ => 0) (by simpa)
end IsGauge
end
section
variable (v : P) (g : V → ℝ) (h : W → ℝ)
theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring
theorem frameCost_map (f : V ≃ₗ[K] W) (b a : Basis ι K V) :
    frameCost v h (b.map f) (a.map f) = frameCost v (fun x => h (f x)) b a := by
  unfold frameCost
  rw [Basis.det_map, show f.symm ∘ (a.map f) = ⇑a from funext (by simp)]
  simp
theorem logDet_map (f : V ≃ₗ[K] W) (b : Basis ι K V) :
    logDet v h (b.map f) = logDet v (fun x => h (f x)) b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.map f) :=
    fun a => ⟨a.map f.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_map v h f b)
variable [Fintype κ] [DecidableEq κ]
theorem frameCost_reindex (e : ι ≃ κ) (b a : Basis ι K V) :
    frameCost v g (b.reindex e) (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.det_reindex, show a.reindex e ∘ e = ⇑a from funext (by simp)]
  rw [← Equiv.sum_comp e]
  simp
theorem logDet_reindex (e : ι ≃ κ) (b : Basis ι K V) :
    logDet v g (b.reindex e) = logDet v g b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.reindex e) :=
    fun a => ⟨a.reindex e.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_reindex v g e b)
end
theorem IsGauge.logDet_change {g : V → ℝ} (hg : IsGauge v g) (b b' : Basis ι K V) :
    logDet v g b' = logDet v g b + log (abv v (b.det b')) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_logDet (fun a => sub_le_iff_le_add.mpr
      ((hg.logDet_le_frameCost b' a).trans_eq (frameCost_change v g b b' a)))
  exact le_logDet (fun a => (add_le_add_left (hg.logDet_le_frameCost b a) _).trans_eq
    (frameCost_change v g b b' a).symm)
section
variable {g h : V → ℝ}
lemma log_le_of_le_exp_mul {x y c : ℝ} (hx : 0 < x) (h : x ≤ exp c * y) :
    log x ≤ log y + c := by
  rw [log_le_iff_le_exp hx, add_comm, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
namespace IsGauge
variable (hg : IsGauge v g)
include hg
theorem logDet_le_add (c : ℝ) (hle : ∀ x, g x ≤ exp c * h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b + finrank K V * c := by
  rw [← sub_le_iff_le_add]
  refine le_logDet fun a => sub_le_iff_le_add.mpr ((hg.logDet_le_frameCost b a).trans ?_)
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_le_of_le_exp_mul (hg.pos (a.ne_zero i)) (hle _))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
  unfold frameCost
  rw [Module.finrank_eq_card_basis a]
  linear_combination hf
theorem logDet_mono (hle : ∀ x, g x ≤ h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b := by
  simpa using hg.logDet_le_add (h := h) 0 (by simpa) b
theorem logDet_scale (c : ℝ) (b : Basis ι K V) :
    logDet v (fun x => exp c * g x) b = logDet v g b + finrank K V * c := by
  apply le_antisymm
  · exact (hg.scale (exp_pos _)).logDet_le_add c (fun _ => le_rfl) b
  · rw [← le_sub_iff_add_le, sub_eq_add_neg, ← mul_neg]
    exact hg.logDet_le_add _ (fun _ => by rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]) b
end IsGauge
end
namespace Good
variable [Laws P] {g h : P → V → ℝ} (hg : Good g)
include hg
theorem light_logDet (b : Basis ι K V) : Light fun v => logDet v (g v) b := by
  obtain ⟨E, hE, he⟩ := hg.lower_basis b
  refine light_squeeze ((hE.add (light_arch _)).const_mul _).neg
    (light_sum (s := Finset.univ) (fun i _ => hg.light_log (b i)))
    (fun v => le_logDet_of_repr_const b (E v) (he v)) ?_
  exact fun v => (hg.isGauge v).logDet_le_sum b
theorem cost_eq (b : Basis ι K V) : cost g = mean (fun v => logDet v (g v) b) := by
  have : FiniteDimensional K V := b.equivFun.symm.finiteDimensional
  rw [cost, dif_pos this]
  let a := Module.finBasis K V
  let b' := b.reindex (b.indexEquiv a)
  have e v : logDet v (g v) b = logDet v (g v) a + log (abv v (a.det b')) :=
    (logDet_reindex ..).symm.trans ((hg.isGauge v).logDet_change a b')
  simp_rw [e]
  rw [mean_add (hg.light_logDet a) (Laws.light_log _), product_formula, add_zero]
theorem hasMean_logDet (b : Basis ι K V) :
    HasMean (fun v => logDet v (g v) b) (cost g) :=
  ⟨hg.light_logDet b, (hg.cost_eq b).symm⟩
omit [DecidableEq ι] in
theorem cost_le_sum_height (b : Basis ι K V) : cost g ≤ ∑ i, height g (b i) :=
  (hg.hasMean_logDet b).le (hasMean_sum (fun i _ => hg.hasMean_height (b i)))
    (fun v => (hg.isGauge v).logDet_le_sum b)
variable [FiniteDimensional K V]
theorem cost_le_add (hh : Good h) {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v x ≤ exp (E v) * h v x) : cost g ≤ cost h + finrank K V * mean E :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    ((hh.hasMean_logDet (Module.finBasis K V)).add (hE.hasMean.const_mul _))
    (fun v => (hg.isGauge v).logDet_le_add _ (hle v) _)
theorem cost_mono (hh : Good h) (hle : ∀ v x, g v x ≤ h v x) : cost g ≤ cost h :=
  (hg.hasMean_logDet (Module.finBasis K V)).le
    (hh.hasMean_logDet (Module.finBasis K V)) (fun v => (hg.isGauge v).logDet_mono (hle v) _)
theorem cost_scale {E : P → ℝ} (hE : Light E) :
    cost (fun v x => exp (E v) * g v x) = cost g + finrank K V * mean E := by
  let b := Module.finBasis K V
  rw [(hg.scale hE).cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_scale (E v) b]
  exact ((hg.hasMean_logDet b).add (hE.hasMean.const_mul _)).eq
theorem cost_equiv (f : W ≃ₗ[K] V) :
    cost (fun v x => g v (f x)) = cost g := by
  have := f.symm.finiteDimensional
  let b := Module.finBasis K W
  have h : Good (fun v x => g v (f x)) := hg.comp (f := f.toLinearMap) f.injective
  rw [h.cost_eq b, hg.cost_eq (b.map f)]
  simp_rw [logDet_map]
theorem cost_le_of_equiv {h : P → W → ℝ} (hh : Good h) (f : W ≃ₗ[K] V)
    {E : P → ℝ} (hE : Light E)
    (hle : ∀ v x, g v (f x) ≤ exp (E v) * h v x) :
    cost g ≤ cost h + finrank K V * mean E := by
  rw [← hg.cost_equiv f, ← f.finrank_eq]
  have := f.symm.finiteDimensional
  exact (hg.comp (f := f.toLinearMap) f.injective).cost_le_add hh hE hle
theorem cost_eq_of_equiv {h : P → W → ℝ} (f : W ≃ₗ[K] V)
    (heq : ∀ v x, g v (f x) = h v x) : cost g = cost h := by
  rw [← hg.cost_equiv f, show (fun v x => g v (f x)) = h from funext fun v => funext (heq v)]
end Good
theorem logDet_subsingleton [Subsingleton V] (v : P) (g : V → ℝ) (b : Basis ι K V) :
    logDet v g b = 0 := by
  have : IsEmpty ι := ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
  have : Nonempty (Basis ι K V) := ⟨b⟩
  simp [logDet, frameCost]
theorem cost_subsingleton [Laws P] [Subsingleton V] (g : P → V → ℝ) : cost g = 0 := by
  simp [cost, logDet_subsingleton, mean_zero]
theorem IsGauge.logDet_line [Unique ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    logDet v g b = log (g (b default)) := by
  have : Nonempty (Basis ι K V) := ⟨b⟩
  refine (iInf_congr (fun a => ?_)).trans ciInf_const
  have he := b.sum_repr (a default)
  have he' : (b.det a) • b default = a default := by
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rwa [Fintype.sum_unique] at he
  unfold frameCost
  rw [Fintype.sum_unique, ← he', hg.smul, log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
  ring
theorem Good.cost_line [Laws P] {g : P → V → ℝ} (hg : Good g) (hr : finrank K V = 1)
    {x : V} (hx : x ≠ 0) : cost g = height g x := by
  have : FiniteDimensional K V := .of_finrank_pos (by rw [hr]; decide)
  let b := Module.finBasisOfFinrankEq K V hr
  have h := b.sum_repr x
  rw [Fintype.sum_unique] at h
  have hne : b.repr x default ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at h
    exact hx h.symm
  conv_rhs => rw [← h]
  rw [hg.height_smul hne, hg.cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_line b]
  rfl
theorem cost_abv [Laws P] : cost (fun v : P => abv v) = 0 :=
  (good_abv.cost_line (by simp) (one_ne_zero (α := K))).trans (product_formula 1)
theorem logDet_sup_le_zero (v : P) :
    logDet v (sup v) (Pi.basisFun K ι) ≤ 0 :=
  (isGauge_sup v).logDet_le_zero _ (fun _ => by simp)
theorem le_logDet_sup (v : P) :
    - (Fintype.card ι * arch v (log (Fintype.card ι))) ≤
      logDet v (sup v) (Pi.basisFun K ι) := by
  have h (x : ι → K) (i) :
      abv v ((Pi.basisFun K ι).repr x i) ≤ exp 0 * sup v x := by
    rw [Pi.basisFun_repr, exp_zero, one_mul]
    exact le_sup ..
  simpa only [Module.finrank_pi, zero_add] using le_logDet_of_repr_const _ 0 h
omit [Fintype ι] [DecidableEq ι] in
theorem cost_sup_le_zero [Finite ι] [Laws P] :
    cost (sup (P := P) (ι := ι)) ≤ 0 := by
  cases nonempty_fintype ι
  exact (good_sup.hasMean_logDet _).le hasMean_zero logDet_sup_le_zero
omit [DecidableEq ι] in
theorem le_cost_sup [Laws P] :
    - (Fintype.card ι * log (Fintype.card ι)) ≤ cost (sup (P := P) (ι := ι)) :=
  ((hasMean_arch _).const_mul _).neg.le (good_sup.hasMean_logDet _) le_logDet_sup
open Function (update)
theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]
theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩
theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))
theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e
public def Auerbach (v : P) (g : V → ℝ) (a : Basis ι K V) (ε : ℝ) : Prop :=
  ∀ x i, abv v (a.repr x i) * g (a i) ≤ exp ε * g x
namespace IsGauge
variable {g : V → ℝ} (hg : IsGauge v g)
include hg
theorem auerbach {b a : Basis ι K V} {ε : ℝ}
    (h : frameCost v g b a ≤ logDet v g b + ε) :
    Auerbach v g a ε := by
  intro x i
  by_cases hx : x = 0
  · simp [hx, hg.map_zero]
  by_cases hd : a.repr x i = 0
  · rw [hd, map_zero, zero_mul]
    exact mul_nonneg (exp_pos _).le (hg.nonneg _)
  obtain ⟨a', -, e⟩ := frame_update v g b a hd
  have h' := hg.logDet_le_frameCost b a'
  suffices log (abv v (a.repr x i)) + log (g (a i)) ≤ ε + log (g x) by
    rwa [← exp_le_exp, exp_add, exp_add, exp_log ((abv v).pos hd),
      exp_log (hg.pos (a.ne_zero _)), exp_log (hg.pos hx)] at this
  rw [e] at h'
  linear_combination h + h'
theorem exists_auerbach [FiniteDimensional K V] {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis (Fin (finrank K V)) K V, Auerbach v g a ε := by
  obtain ⟨a, ha⟩ := exists_frame v g (Module.finBasis K V) hε
  exact ⟨a, hg.auerbach ha⟩
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl
end IsGauge
omit [Fintype ι] [DecidableEq ι] in
theorem Auerbach.repr_le {g : V → ℝ} {a : Basis ι K V} {ε : ℝ}
    (h : Auerbach v g a ε) (hg : IsGauge v g) (x i) :
    abv v (a.repr x i) ≤ exp (ε - log (g (a i))) * g x := by
  rw [exp_sub, exp_log (hg.pos (a.ne_zero _)), div_mul_eq_mul_div,
    le_div_iff₀ (hg.pos (a.ne_zero _))]
  exact h x i
end OAI.NumberTheory.Transcendence.Arith.Gauge
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Value ===
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}
namespace FinPlace
variable (v : FinPlace K)
public def step : ℝ := (v.resPrime.val : ℝ) ^ (v.e : ℝ)⁻¹
lemma one_lt_step : 1 < v.step :=
  Real.one_lt_rpow (by exact_mod_cast v.resPrime.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.e_pos))
lemma step_pos : 0 < v.step := zero_lt_one.trans v.one_lt_step
lemma step_pow_e : v.step ^ v.e = v.resPrime.val :=
  Real.rpow_inv_natCast_pow (by positivity) v.e_pos.ne'
lemma step_pow_deg : v.step ^ v.deg = v.asIdeal.absNorm := by
  rw [deg, pow_mul, step_pow_e, absNorm_eq, Nat.cast_pow]
lemma one_lt_step_nn : (1 : ℝ≥0) < ⟨v.step, v.step_pos.le⟩ := v.one_lt_step
public def valToReal : ℤᵐ⁰ → ℝ :=
  fun z => (WithZeroMulInt.toNNReal v.one_lt_step_nn.ne_zero z : ℝ≥0)
lemma valToReal_nonneg (z) : 0 ≤ v.valToReal z := NNReal.coe_nonneg _
lemma valToReal_strictMono : StrictMono v.valToReal :=
  fun _ _ h => WithZeroMulInt.toNNReal_strictMono v.one_lt_step_nn h
private lemma toNNReal_exp {b : ℝ≥0} (hb : b ≠ 0) (n : ℤ) :
    (WithZeroMulInt.toNNReal hb (exp n) : ℝ) = (b : ℝ) ^ n := by
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp), NNReal.coe_zpow]
  simp [WithZero.exp]
@[simp] lemma valToReal_zero : v.valToReal 0 = 0 := rfl
@[simp] lemma valToReal_one : v.valToReal 1 = 1 := by simp [valToReal]
@[simp] lemma valToReal_exp (n : ℤ) : v.valToReal (exp n) = v.step ^ n :=
  toNNReal_exp v.one_lt_step_nn.ne_zero n
lemma abv_eq_val (x : K) : v.abv x = v.valToReal (v.valuation K x) := by
  apply (pow_left_inj₀ (v.abv.nonneg _) (v.valToReal_nonneg _) v.deg_pos.ne').mp
  rw [abv_pow_deg, mathlib, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding']
  generalize v.valuation K x = z
  by_cases hz : z = 0
  · simp [hz, zero_pow v.deg_pos.ne']
  rw [← exp_log hz, toNNReal_exp, valToReal_exp, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, step_pow_deg, NNReal.coe_natCast]
lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]
lemma abv_eq_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x = v.step ^ n ↔ v.valuation K x = exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.injective.eq_iff]
lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]
lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _
lemma abv_le_iff (x y : K) : v.abv x ≤ v.abv y ↔ v.valuation K x ≤ v.valuation K y := by
  rw [abv_eq_val, abv_eq_val, v.valToReal_strictMono.le_iff_le]
lemma abv_le_one_iff (x : K) : v.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  simpa using v.abv_le_iff x 1
lemma abv_le_one (x : 𝓞 K) : v.abv (x:K) ≤ 1 :=
  (v.abv_le_one_iff _).mpr (v.valuation_le_one x)
lemma abv_eq_one_iff (x : 𝓞 K) : v.abv (x:K) = 1 ↔ x ∉ v.asIdeal := by
  rw [← abv_lt_one_iff, not_lt, (v.abv_le_one x).ge_iff_eq]
lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property
lemma valuation_resPrime :
    v.valuation K v.resPrime.val = exp (-(v.e : ℤ)) := by
  have hp := v.resPrime.property.ne_zero
  have he : v.e = multiplicity v.asIdeal (Ideal.span {(v.resPrime.val : 𝓞 K)}) := by
    rw [e, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ),
      under_int, Ideal.map_span, Set.image_singleton, map_natCast]
    apply Ideal.map_ne_bot_of_ne_bot
    rw [under_int]
    simpa
  rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity (by exact_mod_cast hp), he]
lemma abv_resPrime :
    v.abv v.resPrime.val = (v.resPrime.val : ℝ)⁻¹ := by
  rw [abv_eq_val, valuation_resPrime, valToReal_exp, zpow_neg, zpow_natCast, step_pow_e]
lemma abv_resPrime_lt_one : v.abv v.resPrime.val < 1 := by
  rw [abv_resPrime]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.resPrime.property.one_lt)
lemma isNontrivial : v.abv.IsNontrivial :=
  ⟨_, by exact_mod_cast v.resPrime.property.ne_zero, v.abv_resPrime_lt_one.ne⟩
end FinPlace
lemma abv_le_one_of_isIntegral {R : Type*} [CommRing R] [Nontrivial R]
    {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w)
    {x : R} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  let u : Valuation R ℝ≥0 :=
    { toFun := fun x => ⟨w x, w.nonneg x⟩
      map_zero' := Subtype.ext (map_zero w)
      map_one' := Subtype.ext (map_one w)
      map_mul' := fun x y => Subtype.ext (map_mul w x y)
      map_add_le_max' := fun x y => by
        rcases le_max_iff.mp (hw x y) with h | h
        · exact le_max_iff.mpr (Or.inl (NNReal.coe_le_coe.mp h))
        · exact le_max_iff.mpr (Or.inr (NNReal.coe_le_coe.mp h)) }
  exact (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp hx.tower_top
namespace FinPlace
variable (v : FinPlace K)
lemma isEquiv_iff {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) :
    v.abv.IsEquiv w ↔ ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ w x < 1 := by
  refine ⟨fun h x => (v.abv_lt_one_iff x).symm.trans h.lt_one_iff, ?_⟩
  intro h
  refine AbsoluteValue.isEquiv_of_lt_one_imp v.isNontrivial ?_
  intro x hx
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer x ((v.abv_le_one_iff x).mp hx.le)
  change x * (b.val:K) = a at e
  have hb : b.val ∉ v.asIdeal := b.property
  have ha : a ∈ v.asIdeal := by
    rw [← abv_lt_one_iff, ← e, map_mul, (v.abv_eq_one_iff _).mpr hb, mul_one]
    exact hx
  have bw : w (b.val:K) = 1 :=
    (abv_le_one_of_isIntegral hw b.val.property).antisymm
      (not_lt.mp ((h _).not.mp hb))
  have aw := (h _).mp ha
  rw [← e, map_mul, bw, mul_one] at aw
  exact aw
lemma eq_of_equiv {v v' : FinPlace K} (h : v.abv.IsEquiv v'.abv) : v = v' := by
  apply HeightOneSpectrum.ext
  exact Ideal.ext fun x =>
    (v.abv_lt_one_iff x).symm.trans (h.lt_one_iff.trans (v'.abv_lt_one_iff x))
lemma abv_injective : Function.Injective (abv (K := K)) := fun _ _ h =>
  eq_of_equiv (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma exists_equiv {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w) (hn : w.IsNontrivial) :
    ∃ v : FinPlace K, v.abv.IsEquiv w := by
  have hle (x : 𝓞 K) := abv_le_one_of_isIntegral hw x.property
  let I : Ideal (𝓞 K) :=
    { carrier := {x | w x < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change w _ < 1
        exact (hw x y).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro a x hx
        change w (↑a * ↑x) < 1
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.nonneg _) (hle a)).trans_lt hx }
  have prime : I.IsPrime := by
    constructor
    · exact ((Ideal.eq_top_iff_one I).not).mpr (show ¬w ((1:𝓞 K) : K) < 1 by simp)
    · intro x y h
      change w (↑x * ↑y) < 1 at h
      rw [map_mul] at h
      by_contra! e
      exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp e.1) (not_lt.mp e.2))
  have bot : I ≠ ⊥ := by
    intro he
    have aux (x : 𝓞 K) (hx : x ≠ 0) : w x = 1 := by
      refine (hle x).antisymm (not_lt.mp ?_)
      change x ∉ I
      rwa [he, Ideal.mem_bot]
    obtain ⟨z, hz, wz⟩ := hn
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) z
    rw [map_div₀, ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap,
      aux, aux, div_one] at wz
    · exact wz rfl
    · rintro rfl; simp at hz
    · rintro rfl; simp at hz
  let v : FinPlace K := ⟨I, prime, bot⟩
  exact ⟨v, (v.isEquiv_iff hw).mpr fun _ => Iff.rfl⟩
lemma abv_eq_of_equiv {w : AbsoluteValue K ℝ} (h : v.abv.IsEquiv w)
    (hp : w v.resPrime.val = (v.resPrime.val : ℝ)⁻¹) : v.abv = w := by
  obtain ⟨r, _, e⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have hr : r = 1 := by
    apply (Real.rpow_right_inj
      (v.abv.pos (by exact_mod_cast v.resPrime.property.ne_zero)) v.abv_resPrime_lt_one.ne).mp
    rw [Real.rpow_one]
    exact (congrFun e _).trans (hp.trans v.abv_resPrime.symm)
  subst r
  ext x
  simpa using congrFun e x
@[simp] lemma abv_comap (f : K →+* L) (w : FinPlace L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  let u := w.abv.comp f.injective
  have hu : IsNonarchimedean u := by
    intro x y
    change w.abv (f (x+y)) ≤ _
    rw [map_add]
    exact w.isNonarchimedean ..
  have e : (w.comap f).abv = u := by
    apply abv_eq_of_equiv
    · rw [isEquiv_iff _ hu]
      intro y
      rw [mem_comap_asIdeal, ← abv_lt_one_iff]
      rfl
    · rw [resPrime_comap]
      change w.abv (f _) = _
      rw [map_natCast, abv_resPrime]
  rw [e]
  rfl
end FinPlace
namespace PPlace
lemma abv_p (v : PPlace K p) : v.val.abv p = (p : ℝ)⁻¹ := by
  simpa only [v.property] using v.val.abv_resPrime
@[simp] lemma abv_comap (f : K →+* L) (w : PPlace L p) (x : K) :
    (w.comap f).val.abv x = w.val.abv (f x) :=
  FinPlace.abv_comap ..
lemma exists_abv_eq {w : AbsoluteValue K ℝ} (hw : IsNonarchimedean w)
    (h : p.Prime) (hp : w p = (p : ℝ)⁻¹) :
    ∃ v : PPlace K p, v.val.abv = w := by
  have hl : w p < 1 := by rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  obtain ⟨v, hv⟩ := FinPlace.exists_equiv hw ⟨p, by exact_mod_cast h.ne_zero, hl.ne⟩
  have e : v.resPrime.val = p := by
    rw [← v.prime_mem_iff p h, ← FinPlace.abv_lt_one_iff, hv.lt_one_iff]
    simpa
  exact ⟨⟨v, e⟩, v.abv_eq_of_equiv hv (by rwa [e])⟩
lemma abv_injective :
    Function.Injective (fun v : PPlace K p => v.val.abv) :=
  FinPlace.abv_injective.comp Subtype.val_injective
end PPlace
lemma FinPlace.rat_resPrime_injective : Function.Injective (resPrime (K := ℚ)) := by
  intro v w h
  apply HeightOneSpectrum.ext
  refine Ideal.ext fun x => ?_
  let n := Rat.ringOfIntegersEquiv x
  have e : x = (n : 𝓞 ℚ) := Rat.ringOfIntegersEquiv.injective (by rw [map_intCast]; rfl)
  rw [e, intCast_mem, intCast_mem, h]
public instance : Subsingleton (PPlace ℚ p) :=
  ⟨fun v w => Subtype.ext (FinPlace.rat_resPrime_injective
    (Subtype.ext (v.property.trans w.property.symm)))⟩
namespace Place
variable (v : Place K)
@[simp] lemma abv_comap (f : K →+* L) (w : Place L) (x : K) :
    (w.comap f).abv x = w.abv (f x) := by
  cases w with
  | inf _ => rfl
  | fin _ => exact FinPlace.abv_comap ..
lemma isNontrivial : v.abv.IsNontrivial := by
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  exact ⟨x, v.abv.pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩
lemma not_isEquiv_fin_inf (w : FinPlace K) (z : InfinitePlace K) :
    ¬w.abv.IsEquiv z.val := by
  intro h
  have hp : z w.resPrime.val < 1 := h.lt_one_iff.mp w.abv_resPrime_lt_one
  rw [InfinitePlace.map_natCast] at hp
  exact hp.not_ge (by exact_mod_cast w.resPrime.property.one_lt.le)
lemma isEquiv_iff_eq (w : Place K) : v.abv.IsEquiv w.abv ↔ v = w := by
  refine ⟨fun h => ?_, by rintro rfl; exact AbsoluteValue.IsEquiv.rfl⟩
  cases v <;> cases w
  · exact congrArg inf (InfinitePlace.eq_iff_isEquiv.mpr h)
  · exact False.elim (not_isEquiv_fin_inf _ _ h.symm)
  · exact False.elim (not_isEquiv_fin_inf _ _ h)
  · exact congrArg fin (FinPlace.eq_of_equiv h)
lemma abv_injective : Function.Injective (abv (K := K)) :=
  fun v w h => (v.isEquiv_iff_eq w).mp (h ▸ AbsoluteValue.IsEquiv.rfl)
lemma ext {v w : Place K} (h : ∀ x, v.abv x = w.abv x) : v = w :=
  abv_injective (AbsoluteValue.ext h)
@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  ext (by simp)
lemma comap_comp {M : Type*} [Field M] [NumberField M]
    (f : L →+* K) (g : M →+* L) : v.comap (f.comp g) = (v.comap f).comap g :=
  ext (by simp)
lemma rat_base_injective : Function.Injective (base (K := ℚ)) := by
  intro v w h
  cases v <;> cases w <;> simp at h
  · exact congrArg inf (Subsingleton.elim ..)
  · exact congrArg fin (FinPlace.rat_resPrime_injective h)
lemma finite_isInf : {v : Place K | v.IsInf}.Finite := by
  apply (Set.finite_range (inf (K := K))).subset
  intro v h
  cases v
  · exact ⟨_,rfl⟩
  · exact False.elim (not_isInf_fin _ h)
open Filter
lemma eventually_not_isInf : ∀ᶠ v : Place K in cofinite, ¬v.IsInf := by
  simpa [eventually_cofinite] using finite_isInf (K := K)
lemma eventually_iff_fin {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ w in cofinite, P (fin w) := by
  rw [eventually_cofinite, eventually_cofinite]
  refine ⟨fun h => h.preimage (f := fin) (fun _ _ _ _ => fin.inj), fun h => ?_⟩
  apply (finite_isInf.union (h.image fin)).subset
  intro v hv
  cases v
  · exact Or.inl (isInf_inf _)
  · exact Or.inr ⟨_, hv, rfl⟩
lemma eventually_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  rw [eventually_iff_fin]
  have h : ∀ᶠ w : FinPlace K in cofinite, w.mathlib x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace K | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with w hw
  apply (pow_left_inj₀ ((fin w).abv.nonneg _) zero_le_one w.deg_pos.ne').mp
  rwa [abv_fin, w.abv_pow_deg, one_pow]
lemma hasFiniteMulSupport {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : Place K => v.abv x) :=
  eventually_cofinite.mp (eventually_one hx)
lemma eventually_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abv x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (eventually_one hx).mono fun _ h => h.le
lemma eventually_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [eventually_one hx] with v hv
  rw [hv, Real.log_one]
lemma hasFiniteSupport_log (x : K) :
    Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv x)) :=
  eventually_cofinite.mp (eventually_log x)
end Place
lemma FinPlace.abv_lt_step_iff (v : FinPlace K) (x : K) :
    v.abv x < v.step ↔ v.abv x ≤ 1 := by
  refine ⟨?_, fun h => h.trans_lt v.one_lt_step⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [v.abv_eq_step hx]
  generalize log (v.valuation K x) = n
  intro h
  rw [← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  exact Int.le_of_lt_add_one ((zpow_lt_zpow_iff_right₀ v.one_lt_step).mp (by simpa using h))
lemma FinPlace.finite_resPrime (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    {v : FinPlace K | v.resPrime.val = p}.Finite := by
  by_cases h : p.Prime
  · have hf := Place.eventually_iff_fin.mp
      (Place.eventually_one (x := (p : K)) (by exact_mod_cast h.ne_zero))
    apply (Filter.eventually_cofinite.mp hf).subset
    rintro v rfl
    exact v.abv_resPrime_lt_one.ne
  · apply Set.finite_empty.subset
    rintro v rfl
    exact (h v.resPrime.property).elim
public instance : Fintype (PPlace K p) :=
  (FinPlace.finite_resPrime K p).fintype
lemma Place.finite_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    {v : Place K | v.base = b}.Finite := by
  cases b with
  | none => exact finite_isInf
  | some p =>
    apply ((FinPlace.finite_resPrime K p.val).image fin).subset
    rintro (_ | w) h
    · cases h
    · exact ⟨w, congrArg Subtype.val (Option.some.inj h), rfl⟩
public instance (b : Option Nat.Primes) : Finite {v : Place K // v.base = b} :=
  (Place.finite_base K b).to_subtype
lemma Place.finite_comap (f : K →+* L) (v : Place K) :
    {w : Place L | w.comap f = v}.Finite := by
  apply (finite_base L v.base).subset
  rintro w rfl
  exact (w.base_comap f).symm
public instance : Countable (Place K) :=
  Countable.of_equiv _ (Equiv.sigmaFiberEquiv Place.base)
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Padic ===
section
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace PPlace
variable (p : ℕ) [Fact p.Prime]
variable {F : Type*} [NormedField F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F]
lemma exists_place (σ : K →+* F) :
    ∃ v : PPlace K p, v.val.abv = NumberField.place σ := by
  refine exists_abv_eq ?_ Fact.out ?_
  · intro x y
    change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max ..
  · change ‖σ p‖ = _
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
public def ofHom (σ : K →+* F) : PPlace K p :=
  (exists_place p σ).choose
@[simp] lemma abv_ofHom (σ : K →+* F) (x) :
    (ofHom p σ).val.abv x = ‖σ x‖ := by
  change _ = NumberField.place σ x
  rw [ofHom, (exists_place p σ).choose_spec]
variable {p}
lemma ofHom_eq_iff (σ : K →+* F) (v : PPlace K p) :
    ofHom p σ = v ↔ ∀ x, ‖σ x‖ = v.val.abv x := by
  refine ⟨?_, fun h => abv_injective (AbsoluteValue.ext (by simpa))⟩
  rintro rfl
  simp
@[simp] lemma comap_ofHom (σ : L →+* F) (f : K →+* L) :
    (ofHom p σ).comap f = ofHom p (σ.comp f) :=
  ((ofHom_eq_iff _ _).mpr (by simp)).symm
public abbrev ofEmb (σ : K →+* PadicAlgCl p) := ofHom p σ
public instance : Nonempty (PPlace K p) := ⟨ofEmb (Classical.arbitrary _)⟩
variable (v : PPlace K p)
lemma abv_ratCast (x : ℚ) : v.val.abv x = ‖(x : ℚ_[p])‖ := by
  have h : v.comap (Rat.castHom K) = ofHom p (Rat.castHom ℚ_[p]) := Subsingleton.elim ..
  simpa using ((ofHom_eq_iff _ _).mp h.symm x).symm
lemma exists_padicMap :
    ∃ f : ℚ_[p] →+* v.place.Completion, ∀ x, ‖f x‖ = ‖x‖ := by
  let w := v.comap (Rat.castHom K)
  let f := Rat.castHom ℚ_[p]
  let g := (algebraMap K v.place.Completion).comp (Rat.castHom K)
  have hf (x : ℚ) : ‖f x‖ = w.place.abv x := (v.abv_ratCast x).symm.trans
    (v.abv_comap (Rat.castHom K) x).symm
  have hg (x : ℚ) : ‖g x‖ = w.place.abv x := by simp only [w, g, RingHom.comp_apply,
    Place.norm_algebraMap, abv_place, abv_comap]
  have surj : Function.Surjective (w.place.extend f hf) := by
    intro x
    apply (w.place.extend_isometry f hf).isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (Padic.denseRange_ratCast p x)
    rintro _ ⟨q, rfl⟩
    exact ⟨_, w.place.extend_apply f hf q⟩
  let e := RingEquiv.ofBijective _ ⟨(w.place.extend f hf).injective, surj⟩
  refine ⟨(w.place.extend g hg).comp e.symm.toRingHom, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  change ‖w.place.extend g hg (e.symm (e y))‖ = _
  rw [RingEquiv.symm_apply_apply, Place.norm_extend]
  exact (w.place.norm_extend f hf y).symm
public instance : NormedAlgebra ℚ_[p] v.place.Completion where
  toAlgebra := v.exists_padicMap.choose.toAlgebra
  norm_smul_le x y := by
    change ‖v.exists_padicMap.choose x * y‖ ≤ _
    rw [norm_mul, v.exists_padicMap.choose_spec]
variable (p) in
open IntermediateField in
omit [IsUltrametricDist F] in
lemma exists_intermediate (σ : K →+* F) :
    ∃ E : IntermediateField ℚ_[p] F, FiniteDimensional ℚ_[p] E ∧ ∀ x, σ x ∈ E := by
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have h : IsIntegral ℚ_[p] (σ α) :=
    ((Algebra.IsIntegral.isIntegral (R := ℚ) α).map σ.toRatAlgHom).tower_top
  let E := ℚ_[p]⟮σ α⟯
  refine ⟨E, adjoin.finiteDimensional h, fun x => ?_⟩
  have he : ⊤ ≤ (E.restrictScalars ℚ).comap σ.toRatAlgHom := by
    rw [← hα, adjoin_le_iff, Set.singleton_subset_iff]
    exact mem_adjoin_simple_self _ _
  exact he (show x ∈ (⊤ : IntermediateField ℚ K) from mem_top)
public instance : FiniteDimensional ℚ_[p] v.place.Completion := by
  obtain ⟨E, fd, h⟩ := exists_intermediate p (algebraMap K v.place.Completion)
  let ι := E.val.toLinearMap
  apply FiniteDimensional.of_surjective ι
  intro x
  refine v.place.denseRange_algebraMap.induction_on (p := fun x => x ∈ ι.range) x ?_ ?_
  · exact ι.range.closed_of_finiteDimensional
  · intro y
    exact ⟨⟨_, h y⟩, rfl⟩
public instance proper : ProperSpace v.place.Completion :=
  FiniteDimensional.proper ℚ_[p] _
lemma continuous_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) : Continuous τ :=
  τ.toLinearMap.continuous_of_finiteDimensional
lemma exists_extension (σ : K →+* F) (h : ofHom p σ = v) :
    ∃ τ : v.place.Completion →ₐ[ℚ_[p]] F, ∀ x, τ (algebraMap K _ x) = σ x := by
  obtain ⟨E, fd, hE⟩ := exists_intermediate p σ
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] _
  let f := σ.codRestrict E hE
  have hf (x) : ‖f x‖ = v.place.abv x := ((ofHom_eq_iff σ v).mp h x)
  let g := E.val.toRingHom.comp (v.place.extend f hf)
  have hg : Continuous g :=
    continuous_subtype_val.comp (v.place.extend_isometry f hf).continuous
  have : CharZero F := (RingHom.charZero_iff σ.injective).mp inferInstance
  have comm (r : ℚ_[p]) : g (algebraMap ℚ_[p] _ r) = algebraMap ℚ_[p] F r := by
    refine (Padic.denseRange_ratCast p).induction_on r ?_ ?_
    · exact isClosed_eq (hg.comp (continuous_algebraMap ..)) (continuous_algebraMap ..)
    · intro q
      simp
  refine ⟨{ g with commutes' := comm }, fun x => ?_⟩
  exact congrArg Subtype.val (v.place.extend_apply f hf x)
lemma ofHom_restrict (τ : v.place.Completion →ₐ[ℚ_[p]] F) :
    ofHom p (τ.toRingHom.comp (algebraMap K _)) = v := by
  symm
  apply Subtype.ext
  apply FinPlace.eq_of_equiv
  apply AbsoluteValue.isEquiv_of_lt_one_imp v.val.isNontrivial
  intro x hx
  have hy : ‖algebraMap K v.place.Completion x‖ < 1 := by simpa
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hy
  rw [abv_ofHom, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using ((v.continuous_algHom τ).tendsto 0).comp hy
lemma norm_algHom (τ : v.place.Completion →ₐ[ℚ_[p]] F) (y) : ‖τ y‖ = ‖y‖ := by
  refine v.place.denseRange_algebraMap.induction_on y ?_ ?_
  · exact isClosed_eq (v.continuous_algHom τ).norm continuous_norm
  · intro x
    rw [Place.norm_algebraMap]
    exact (ofHom_eq_iff _ _).mp (v.ofHom_restrict τ) x
lemma algHom_ext {τ₁ τ₂ : v.place.Completion →ₐ[ℚ_[p]] F}
    (h : ∀ x : K, τ₁ (algebraMap K _ x) = τ₂ (algebraMap K _ x)) :
    τ₁ = τ₂ :=
  DFunLike.coe_injective <| v.place.denseRange_algebraMap.equalizer
    (v.continuous_algHom _) (v.continuous_algHom _) (funext h)
public def extension (σ : K →+* F) (h : ofHom p σ = v) :
    v.place.Completion →ₐ[ℚ_[p]] F :=
  (v.exists_extension σ h).choose
@[simp] lemma extension_apply (σ : K →+* F) (h : ofHom p σ = v) (x) :
    v.extension σ h (algebraMap K _ x) = σ x :=
  (v.exists_extension σ h).choose_spec x
variable (F) in
public def extensionEquiv :
    {σ : K →+* F // ofHom p σ = v} ≃ (v.place.Completion →ₐ[ℚ_[p]] F) where
  toFun σ := v.extension σ.val σ.property
  invFun τ := ⟨_, v.ofHom_restrict τ⟩
  left_inv _ := Subtype.ext (RingHom.ext (v.extension_apply _ _))
  right_inv _ := v.algHom_ext (v.extension_apply _ _)
public def embedding : K →+* PadicAlgCl p :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).val
@[simp] lemma ofHom_embedding : ofHom p v.embedding = v :=
  ((v.extensionEquiv _).symm IsAlgClosed.lift).property
@[simp] lemma ofEmb_embedding : ofEmb v.embedding = v := v.ofHom_embedding
@[simp] lemma norm_embedding (x : K) : ‖v.embedding x‖ = v.val.abv x :=
  (ofHom_eq_iff _ _).mp v.ofHom_embedding x
lemma ofHom_postcomp {F' : Type*} [NormedField F'] [NormedAlgebra ℚ_[p] F']
    [IsUltrametricDist F'] (σ : K →+* F) (f : F →ₐ[ℚ_[p]] F') :
    ofHom p (f.toRingHom.comp σ) = ofHom p σ := by
  let u := ofHom p σ
  let τ := f.comp (u.extension σ rfl)
  have : f.toRingHom.comp σ = τ.toRingHom.comp (algebraMap K _) := by
    ext x
    change f (σ x) = f (u.extension σ _ _)
    rw [extension_apply]
  rw [this]
  exact u.ofHom_restrict τ
lemma ofHom_eq_iff_exists_aut [Normal ℚ_[p] F] (σ τ : K →+* F) :
    ofHom p σ = ofHom p τ ↔ ∃ g : Gal(F/ℚ_[p]), ∀ x, g (σ x) = τ x := by
  refine ⟨fun h => ?_, ?_⟩
  · let u := ofHom p τ
    let a := u.extension σ h
    let b := u.extension τ rfl
    let : Algebra u.place.Completion F := a.toRingHom.toAlgebra
    let : IsScalarTower ℚ_[p] u.place.Completion F :=
      IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
    let f := b.liftNormal F
    refine ⟨AlgEquiv.ofBijective f (AlgHom.normal_bijective _ _ _ _), fun x => ?_⟩
    have e := b.liftNormal_commutes F (algebraMap K _ x)
    change f (a _) = b _ at e
    rw [show a _ = σ x from u.extension_apply .., show b _ = τ x from u.extension_apply ..] at e
    exact e
  · rintro ⟨g,h⟩
    rw [show τ = g.toAlgHom.toRingHom.comp σ from (RingHom.ext h).symm,
      ofHom_postcomp]
end PPlace
namespace FinPlace
open scoped nonZeroDivisors
theorem exists_common_principal_pow (K : Type*) [Field K] [NumberField K] :
    ∃ n : ℕ, 0 < n ∧ ∀ w : FinPlace K, ∃ x : 𝓞 K, Ideal.span {x} = w.asIdeal ^ n := by
  let : Fintype (ClassGroup (𝓞 K)) :=
    ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
  let n := Fintype.card (ClassGroup (𝓞 K))
  refine ⟨n, Fintype.card_pos, fun w => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩
  have : Submodule.IsPrincipal (w.asIdeal ^ n) := by
    apply (ClassGroup.mk0_eq_one_iff (I ^ n).property).mp
    change ClassGroup.mk0 (I ^ n) = 1
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,h⟩ := Submodule.IsPrincipal.principal (w.asIdeal ^ n)
  exact ⟨x,h.symm⟩
open IsDedekindDomain
lemma abv_of_span_eq_pow (v : FinPlace K) {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) :
    v.abv x = (v.step ^ n)⁻¹ := by
  have hx : x ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (h.symm ▸ pow_ne_zero _ v.ne_bot)
  rw [← zpow_natCast, ← zpow_neg, abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity hx,
    h, multiplicity_pow_self v.ne_bot v.irreducible.not_isUnit]
lemma abv_of_span_eq_pow_ne {v w : FinPlace K} {x : 𝓞 K} {n : ℕ}
    (h : Ideal.span {x} = v.asIdeal ^ n) (hw : w ≠ v) :
    w.abv x = 1 := by
  rw [abv_eq_one_iff, ← Ideal.span_singleton_le_iff_mem, h]
  exact fun hle => hw.symm (HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))
end FinPlace
namespace PPlace
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
lemma card_fiber (F : Type*) [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] :
    Nat.card {σ : K →+* F // ofHom p σ = v} = v.val.deg := by
  have : CharZero F :=
    (RingHom.charZero_iff (algebraMap ℚ_[p] F).injective).mp inferInstance
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨x, hx⟩ := h v.val
  have hp : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]
  have hq : ‖(v.val.asIdeal.absNorm : F)‖ = (v.val.asIdeal.absNorm : ℝ)⁻¹ := by
    rw [v.val.absNorm_eq, v.property, Nat.cast_pow, Nat.cast_pow, norm_pow, hp, inv_pow]
  have hz (z : ℤ) : ‖(z : F)‖ = ‖(z.natAbs : F)‖ := by
    rcases Int.natAbs_eq z with h | h
    · exact congrArg norm (by conv => lhs; rw [h, Int.cast_natCast])
    · calc ‖(z : F)‖ = ‖-(z.natAbs : F)‖ := congrArg norm (by
              conv => lhs; rw [h, Int.cast_neg, Int.cast_natCast])
           _ = _ := norm_neg _
  rw [Nat.card_eq_fintype_card]
  refine (pow_right_strictAnti₀ (a := v.val.abv x) ?_ ?_).injective ?_
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_pos.mpr (pow_pos v.val.step_pos n)
  · rw [v.val.abv_of_span_eq_pow hx]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.val.one_lt_step hn.ne')
  calc
    _ = ∏ _ : {σ : K →+* F // ofHom p σ = v}, v.val.abv x := by simp
    _ = ∏ σ : K →+* F, ‖σ x‖ := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun σ => ofHom p σ = v)]
      have h1 (σ : {σ : K →+* F // ofHom p σ = v}) : ‖σ.val x‖ = v.val.abv x :=
        (ofHom_eq_iff _ _).mp σ.property x
      have h2 (σ : {σ : K →+* F // ¬ofHom p σ = v}) : ‖σ.val x‖ = 1 := by
        rw [← abv_ofHom p]
        exact FinPlace.abv_of_span_eq_pow_ne hx fun h => σ.property (Subtype.ext h)
      simp_rw [h1, h2, Finset.prod_const_one, mul_one]
    _ = ‖algebraMap ℚ F (Algebra.norm ℚ (x:K))‖ := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod,
        ← Equiv.prod_comp (RingHom.equivRatAlgHom K F)]
      rfl
    _ = _ := by
      rw [← Algebra.coe_norm_int, map_intCast, hz, ← Ideal.absNorm_span_singleton, hx, map_pow,
        Nat.cast_pow, norm_pow, hq, v.val.abv_of_span_eq_pow hx, inv_pow, inv_pow,
        ← v.val.step_pow_deg, ← pow_mul, ← pow_mul, mul_comm]
lemma finrank : Module.finrank ℚ_[p] v.place.Completion = v.val.deg := by
  rw [← v.card_fiber (PadicAlgCl p), Nat.card_congr (v.extensionEquiv _),
    Nat.card_eq_fintype_card, AlgHom.card]
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
public abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
public abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
public instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
public instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
public instance : CharZero (closureAt p) := by cases p <;> infer_instance
public instance : CharZero (completedAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
public instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
public instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma closureAt.denseRange_algebraMap : DenseRange (algebraMap (closureAt p) (completedAt p)) := by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe
end
public structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
public def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
public def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
public def arch (c : ℝ) : ℝ := if v.base = none then c else 0
@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]
lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl
lemma arch_le {c : ℝ} (h : 0 ≤ c) : v.arch c ≤ c := by
  unfold arch
  split
  · exact le_rfl
  · exact h
lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp
lemma arch_mono : Monotone v.arch := by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl
public def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl
lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
public def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base
end Emb
end
namespace Emb
open Filter Topology
section
variable {ι : Type*} (l : Filter ι) [l.NeBot]
lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)
public def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h
lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx
end
open scoped BigOperators
section
variable {E F A : Type*} [Field E] [Field F] [Field A]
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩
lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]
end
variable (K : Type*) [Field K] [CharZero K]
public structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
public instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
public instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
public instance : Preorder (Stage K) := Preorder.lift field
public instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩
lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)
variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]
public def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
public def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm
lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩
lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)
end Stage
variable [Algebra.IsAlgebraic ℚ K]
public def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))
variable {K} {p : Option Nat.Primes}
lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm
public def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
public def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))
lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)
end Emb
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Product ===
section
section
noncomputable section
open NumberField
open scoped Classical BigOperators
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place
omit [NumberField K] in
lemma inf_injective : Function.Injective (inf (K := K)) := fun _ _ => inf.inj
omit [NumberField K] in
lemma fin_injective : Function.Injective (fin (K := K)) := fun _ _ => fin.inj
lemma finprod_split {M : Type*} [CommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ w : InfinitePlace K, f (inf w)) * ∏ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (_ | _)
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w,rfl⟩ ⟨u,h⟩
    cases h
  rw [← finprod_mem_univ f, ← he, finprod_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range inf_injective, finprod_mem_range fin_injective,
    finprod_eq_prod_of_fintype]
lemma finsum_split {M : Type*} [AddCommMonoid M] {f : Place K → M}
    (hf : Function.HasFiniteSupport f) :
    ∑ᶠ v, f v = (∑ w : InfinitePlace K, f (inf w)) + ∑ᶠ w : FinPlace K, f (fin w) := by
  have he : Set.range (inf (K := K)) ∪ Set.range fin = Set.univ := by
    apply Set.eq_univ_of_forall; rintro (_ | _)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hd : Disjoint (Set.range (inf (K := K))) (Set.range fin) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  rw [← finsum_mem_univ f, ← he, finsum_mem_union' hd (hf.inter_of_right _)
    (hf.inter_of_right _), finsum_mem_range inf_injective, finsum_mem_range fin_injective,
    finsum_eq_sum_of_fintype]
lemma finprod_abv_pow_deg {x : K} (hx : x ≠ 0) :
    ∏ᶠ v : Place K, v.abv x ^ v.deg = 1 := by
  have h : Function.HasFiniteMulSupport (fun v : Place K => v.abv x ^ v.deg) := by
    refine (hasFiniteMulSupport hx).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by change v.abv x ^ _ = _; rw [e, one_pow])
  have hf : (∏ᶠ v : FinPlace K, v.mathlib x) = ∏ᶠ v : FinitePlace K, v x :=
    finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  rw [finprod_split h]
  simp_rw [abv_fin, deg_fin, FinPlace.abv_pow_deg]
  rw [hf]
  exact prod_abs_eq_one hx
lemma product_formula (x : K) :
    ∑ᶠ v : Place K, v.weight * Real.log (v.abv x) = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg Real.log (finprod_abv_pow_deg hx)
  rw [Real.log_one, Real.log_finprod (fun v => pow_pos (v.abv.pos hx) _)] at h
  calc
    _ = (∑ᶠ v : Place K, Real.log (v.abv x ^ v.deg)) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]
end Place
open Function
section
variable {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
variable (p : α → β) {f : α → M}
lemma finsum_fiber (hf : HasFiniteSupport f) :
    ∑ᶠ b, ∑ᶠ a, (if p a = b then f a else 0) = ∑ᶠ a, f a := by
  rw [finsum_eq_sum f hf, ← finsum_sum_filter p]
  refine finsum_congr fun b => ?_
  rw [Finset.sum_filter]
  apply finsum_eq_sum_of_support_subset
  intro a h
  change (if p a = b then f a else 0) ≠ 0 at h
  exact (Set.Finite.mem_toFinset hf).mpr (fun h0 => h (by simp [h0]))
lemma hasFiniteSupport_fiber (hf : HasFiniteSupport f) :
    HasFiniteSupport fun b => ∑ᶠ a, if p a = b then f a else 0 := by
  refine (hf.image p).subset ?_
  intro b h
  by_contra! hb
  apply h
  refine finsum_eq_zero_of_forall_eq_zero ?_
  intro a
  split
  · exact not_not.mp fun h0 => hb ⟨a,h0,by assumption⟩
  · rfl
lemma hasSum_finsum [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum f (∑ᶠ a, f a) := by
  rw [finsum_eq_sum f hf]
  apply hasSum_sum_of_ne_finset_zero
  intro b h
  exact notMem_support.mp (fun hb => h ((Set.Finite.mem_toFinset hf).mpr hb))
lemma hasSum_fiber [TopologicalSpace M] (hf : HasFiniteSupport f) :
    HasSum (fun b => ∑ᶠ a, if p a = b then f a else 0) (∑ᶠ a, f a) := by
  rw [← finsum_fiber p hf]
  exact hasSum_finsum (hasFiniteSupport_fiber p hf)
end
namespace Emb
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
public def place : Emb K → Place K
  | ⟨none, σ⟩ => .inf (.mk σ)
  | ⟨some _, σ⟩ => (PPlace.ofEmb σ).place
lemma place_none (σ : K →+* ℂ) : place ⟨none, σ⟩ = .inf (.mk σ) := rfl
lemma place_some (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val) :
    place ⟨some p, σ⟩ = (PPlace.ofEmb σ).place := rfl
@[simp] lemma base_place (σ : Emb K) : σ.place.base = σ.base := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact congrArg some (Subtype.ext (PPlace.ofEmb σ).property)
@[simp] lemma place_abv (σ : Emb K) : σ.place.abv = σ.abv := by
  rcases σ with ⟨(_ | p), σ⟩
  · rfl
  · exact AbsoluteValue.ext (PPlace.abv_ofHom p.val σ)
lemma place_comap (f : K →+* L) (σ : Emb L) :
    (σ.comap f).place = σ.place.comap f :=
  Place.ext (by simp)
lemma card_place_fiber (v : Place K) :
    Nat.card {σ : K →+* closureAt v.base // place ⟨v.base,σ⟩ = v} = v.deg := by
  cases v with
  | inf w =>
    have h : Nat.card {σ : K →+* ℂ // InfinitePlace.mk σ = w} = w.mult := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact w.card_filter_mk_eq
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun σ => Place.inf.injEq _ _ |>.to_iff)).trans h
  | fin w =>
    let u : PPlace K w.resPrime.val := ⟨w,rfl⟩
    refine Eq.trans ?_ (u.card_fiber (PadicAlgCl w.resPrime.val))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
    rw [Subtype.ext_iff]
    exact (Place.fin.injEq _ _).to_iff
lemma place_surjective : Surjective (place (K := K)) := by
  intro v
  have h := card_place_fiber v
  have : 0 < _ := h.symm ▸ v.deg_pos
  obtain ⟨σ⟩ := (Nat.card_pos_iff.mp this).1
  exact ⟨_, σ.property⟩
lemma expect_place (b : Option Nat.Primes) (f : Place K → ℝ) :
    (𝔼 σ : K →+* closureAt b, f (place ⟨b,σ⟩)) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card,
    div_eq_mul_inv, ← finsum_sum_filter (fun σ => place ⟨b,σ⟩), finsum_mul]
  refine finsum_congr fun v => ?_
  split
  · rename_i h
    subst b
    have h := card_place_fiber v
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [Finset.sum_congr rfl (g := fun _ => f v), Finset.sum_const, h, nsmul_eq_mul,
      Place.weight]
    · ring
    · intro σ hσ
      rw [(Finset.mem_filter.mp hσ).2]
  · rename_i h
    rw [Finset.sum_eq_zero, zero_mul]
    intro σ hσ
    exact (h ((congrArg Place.base (Finset.mem_filter.mp hσ).2.symm).trans
      (base_place _))).elim
variable {E : Type*} [Field E]
lemma light_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ : Emb E => f (σ.comap i).place := by
  have h : HasFiniteSupport fun v => |f v| :=
    hf.subset fun v hv h0 => hv (by simp [h0])
  refine ⟨_, (hasSum_fiber Place.base h).summable, fun σ => ?_⟩
  refine le_trans ?_ (single_le_finsum (σ.comap i).place ?_ ?_)
  · simp
  · exact hf.subset fun v hv h0 => hv (by simp [h0])
  · intro v
    split <;> simp
lemma light_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    light fun σ => f σ.place :=
  light_comp_place (RingHom.id K) f hf
variable [CharZero E] [Algebra.IsAlgebraic ℚ E]
lemma contribution_comp_place (i : K →+* E) (f : Place K → ℝ) (b) :
    contribution b (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, if v.base = b then v.weight * f v else 0 :=
  (localMean_comp i (fun σ => f (place ⟨b,σ⟩))).trans (expect_place b f)
lemma mean_comp_place (i : K →+* E) (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean E (fun σ => f (σ.comap i).place) =
      ∑ᶠ v : Place K, v.weight * f v := by
  apply mean_eq_of_hasSum
  simp_rw [contribution_comp_place]
  exact hasSum_fiber Place.base (hf.mul_right Place.weight)
lemma mean_place (f : Place K → ℝ) (hf : HasFiniteSupport f) :
    mean K (fun σ => f σ.place) = ∑ᶠ v, v.weight * f v :=
  mean_comp_place (RingHom.id K) f hf
end Emb
namespace Place
lemma hasFiniteSupport_comap (i : K →+* L) {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun w : Place L => f (w.comap i)) :=
  hf.preimage' fun v _ => finite_comap i v
lemma weighted_comap (i : K →+* L) {f : Place K → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ w : Place L, w.weight * f (w.comap i)) = ∑ᶠ v, v.weight * f v := by
  rw [← Emb.mean_comp_place i f hf]
  simp_rw [Emb.place_comap]
  exact (Emb.mean_place _ (hasFiniteSupport_comap i hf)).symm
lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (if_neg (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh
lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)
lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm
lemma base_surjective : Surjective (base (K := K)) := by
  intro b
  by_contra! h
  simpa [h] using sum_weight_base K b
lemma hasFiniteSupport_base {M : Type*} [Zero M] {f : Option Nat.Primes → M}
    (hf : HasFiniteSupport f) : HasFiniteSupport (fun v : Place K => f v.base) :=
  hf.preimage' fun b _ => finite_base K b
lemma weighted_base (K : Type*) [Field K] [NumberField K]
    {f : Option Nat.Primes → ℝ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : Place K, v.weight * f v.base) = ∑ᶠ b, f b := by
  rw [← finsum_fiber (f := fun v : Place K => v.weight * f v.base) base
    ((hasFiniteSupport_base (K := K) hf).mul_right weight)]
  refine finsum_congr fun b => ?_
  calc _ = (∑ᶠ v : Place K, if v.base = b then v.weight else 0) * f b := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          change (if _ then v.weight * _ else _) = _
          split <;> simp_all
       _ = _ := by rw [sum_weight_base, one_mul]
lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (if_neg h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl
lemma inv_finrank_le_weight (v : Place K) : (Module.finrank ℚ K : ℝ)⁻¹ ≤ v.weight := by
  rw [weight, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast v.deg_pos) (by positivity)
lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one
@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos
@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]
lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (if_neg h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp
end Place
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
theorem Good.height_scale [Laws P] {g : P → V → ℝ} (hg : Good g)
    {E : P → ℝ} (hE : Light E) {x : V} (hx : x ≠ 0) :
    height (fun v x => exp (E v) * g v x) x = height g x + mean E := by
  have h v : log (exp (E v) * g v x) = log (g v x) + E v := by
    rw [log_mul (exp_pos _).ne' (hg.pos v hx).ne', log_exp, add_comm]
  unfold height
  simp_rw [h]
  exact mean_add (hg.light_log x) hE
theorem Good.height_le_add [Laws P] {g : P → V → ℝ} {h : P → W → ℝ}
    (hg : Good g) (hh : Good h)
    {E : P → ℝ} (hE : Light E) {x : V} (hx : x ≠ 0) {y : W}
    (hle : ∀ v, g v x ≤ exp (E v) * h v y) :
    height g x ≤ height h y + mean E :=
  (hg.hasMean_height x).le ((hh.hasMean_height y).add hE.hasMean)
    (fun v => log_le_of_le_exp_mul (hg.pos v hx) (hle v))
open Filter
variable [NumberField K]
theorem light_iff_eventually {f : Place K → ℝ} :
    Light f ↔ ∀ᶠ v in cofinite, f v = 0 := Iff.rfl
theorem Light.hasFiniteSupport {f : Place K → ℝ} (hf : Light f) :
    Function.HasFiniteSupport f := hf
theorem Light.hasSum {f : Place K → ℝ} (hf : Light f) :
    HasSum (fun v => v.weight * f v) (mean f) :=
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)
public instance : Laws (Place K) where
  light_arch c := Place.finite_isInf.subset fun v hv =>
    of_not_not fun h => hv (arch_eq_zero h c)
  light_log x := Place.hasFiniteSupport_log x
  light_of_le {f g} hg h := light_iff_eventually.mpr
    ((light_iff_eventually.mp hg).mono fun v hv =>
      abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv, abs_zero])))
  light_add hf hg := hf.hasFiniteSupport.add hg.hasFiniteSupport
  light_mul c {_} hf := hf.hasFiniteSupport.mul_right (fun _ => c)
  mean_arch c := by
    rw [mean_place]
    refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
    rw [finsum_mul]
    apply finsum_congr
    intro v
    by_cases h : v.base = none
    · rw [if_pos h, arch_eq h]
    · rw [if_neg h, arch_eq_zero h, mul_zero, zero_mul]
  product_formula := Place.product_formula
  mean_mono hf hg h := hasSum_le
    (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
  mean_add hf hg := by
    simp only [mean_place, mul_add]
    exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
  mean_mul c {_} _ := by
    rw [mean_place, mean_place, mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..
theorem Light.eventually {f : Place K → ℝ} (hf : Light f) :
    ∀ᶠ v in cofinite, f v = 0 := hf
theorem exists_light_of_eventually {R : Place K → ℝ → Prop}
    (h : ∀ v, ∃ c, R v c) (he : ∀ᶠ v in cofinite, R v 0) :
    ∃ E, Light E ∧ ∀ v, R v (E v) := by
  choose c hc using h
  exact ⟨fun v => if R v 0 then 0 else c v, light_iff_eventually.mpr
    (he.mono fun v hv => if_pos hv), fun v => by beta_reduce; split <;> [assumption; exact hc v]⟩
theorem good_of_eventuallyEq {g h : Place K → V → ℝ}
    (hg : ∀ v, IsGauge v (g v)) (hh : Good h) (he : g =ᶠ[cofinite] h) : Good g where
  seminorm v := (hg v).toIsSeminorm
  upper x := by
    apply exists_light_of_eventually (R := fun v c => g v x ≤ exp c)
      (fun _ => ⟨_, le_exp_log _⟩)
    obtain ⟨E, hE, hbound⟩ := hh.upper x
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _
  lower f := by
    apply exists_light_of_eventually (R := fun v c => ∀ x, abv v (f x) ≤ exp c * g v x)
      (fun v => (hg v).bound_exp _)
    obtain ⟨E, hE, hbound⟩ := hh.lower f
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _
theorem Good.eventuallyEq [FiniteDimensional K V] {g h : Place K → V → ℝ}
    (hg : Good g) (hh : Good h) : g =ᶠ[cofinite] h := by
  obtain ⟨E, hE, he⟩ := hg.bound_map hh LinearMap.id
  obtain ⟨F, hF, hf⟩ := hh.bound_map hg LinearMap.id
  filter_upwards [hE.eventually, hF.eventually] with v he' hf'
  funext x
  exact le_antisymm (by simpa [hf'] using hf v x) (by simpa [he'] using he v x)
variable {ι : Type*} {v : Place K}
theorem isSeminorm_completion (v : Place K) : IsSeminorm v (fun x : v.Completion => ‖x‖) where
  nonneg := norm_nonneg
  add_le := norm_add_le
  smul a x := by rw [Algebra.smul_def, norm_mul, Place.norm_algebraMap, abv_place]
  nonarch hv := by
    have := v.isUltrametricDist hv
    exact IsUltrametricDist.isNonarchimedean_norm
variable [Fintype ι] [DecidableEq ι]
variable {g : V → ℝ}
theorem denseRange_evalMatrix (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) :
    DenseRange (evalMatrix (κ := ι) f) := by
  have h₁ : Function.Surjective (evalMatrix f b * ·) :=
    fun M => ⟨_, Matrix.mul_nonsing_inv_cancel_left _ M (isUnit_iff_ne_zero.mpr hd)⟩
  have h₂ : DenseRange (fun M : Matrix ι ι K => M.map (algebraMap K v.Completion)) := by
    exact DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => v.denseRange_algebraMap))
  have h := h₁.denseRange.comp h₂ (continuous_const.mul continuous_id)
  apply Dense.mono ?_ h
  rintro _ ⟨M, rfl⟩
  obtain ⟨x, rfl⟩ := b.toMatrixEquiv.surjective M
  exact ⟨x, (evalMatrix_mul b f x).symm⟩
theorem exists_basis_evalMatrix (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis ι K V, exp (-ε) < ‖(evalMatrix f a).det‖ ∧
      ∀ i j, ‖f i (a j)‖ ≤ exp (-w i) * exp (w j + ε) := by
  let U : Set (Matrix ι ι v.Completion) :=
    {M | exp (-ε) < ‖M.det‖ ∧ ∀ i j, ‖M i j‖ < exp (-w i) * exp (w j + ε)}
  have hop : IsOpen U := by
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_lt continuous_const continuous_id.matrix_det.norm).inter ?_
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_id.matrix_elem i j).norm continuous_const
  have hm : (1 : Matrix ι ι v.Completion) ∈ U := by
    refine ⟨by simpa, fun i j => ?_⟩
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, norm_one, ← exp_add, neg_add_cancel_left, one_lt_exp_iff]
      exact hε
    · rw [Matrix.one_apply_ne hij, norm_zero]
      positivity
  obtain ⟨x, hxdet, hx⟩ := (denseRange_evalMatrix b f hd).exists_mem_open hop ⟨1, hm⟩
  have hb : b.det x ≠ 0 := by
    intro h
    rw [← det_evalMatrix_mul b, h, map_zero, mul_zero, norm_zero] at hxdet
    exact (exp_pos _).not_gt hxdet
  obtain ⟨a, rfl⟩ := exists_basis_det b hb
  exact ⟨a, hxdet, fun i j => (hx i j).le⟩
theorem le_logDet_weighted
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x) :
    log ‖(evalMatrix f b).det‖ + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  tests_le_logDet (α := NormedField.toAbsoluteValue _)
    (isSeminorm_completion v) f w h b hd
theorem IsGauge.logDet_le_weighted (hg : IsGauge v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ t) :
    logDet v g b ≤ log ‖(evalMatrix f b).det‖ + (∑ i, w i) := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let δ := ε / (1 + Fintype.card ι)
  have hδ : 0 < δ := by unfold δ; positivity
  have eδ : δ * (1 + Fintype.card ι) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨a, ha, hf⟩ := exists_basis_evalMatrix b f hd w hδ
  have hdet := (le_log_iff_exp_le ((exp_pos _).trans ha)).mpr ha.le
  rw [← det_evalMatrix_mul b f a, norm_mul, Place.norm_algebraMap, ← abv_place,
    log_mul (norm_ne_zero_iff.mpr hd) (det_pos ..).ne'] at hdet
  have hu := hg.logDet_le_of_basis a (fun i => w i + δ)
    (fun i => h _ _ (exp_pos _) (fun j => hf j i))
  rw [hg.logDet_change b a, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hu
  linear_combination hu + hdet + eδ
theorem isGauge_of_weighted (hg : IsSeminorm v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x) : IsGauge v g := by
  let M := evalMatrix f b
  obtain ⟨c, hc⟩ := exists_exp_upper (fun ij : ι × ι => ‖M⁻¹ ij.1 ij.2‖ * exp (-w ij.2))
  refine isGauge_of_basis hg b (arch v (log (Fintype.card ι)) + c) (fun x i => ?_)
  have e : algebraMap K v.Completion (b.repr x i) = ∑ j, M⁻¹ i j * f j x := by
    have hmat := Matrix.nonsing_inv_mul_cancel_left M
      ((b.toMatrix (fun _ : Unit => x)).map (algebraMap K v.Completion))
      (isUnit_iff_ne_zero.mpr hd)
    unfold M at hmat
    rw [evalMatrix_mul] at hmat
    exact congrArg (fun N => N i ()) hmat.symm
  rw [abv_place, ← Place.norm_algebraMap, e, exp_add, mul_assoc]
  refine (isSeminorm_completion v).sum_bound' (mul_nonneg (exp_pos _).le (hg.nonneg _))
    (fun j => ?_)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (h x j) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc (i,j)) (hg.nonneg _)
theorem IsGauge.logDet_weighted (hg : IsGauge v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ) (c : ℝ)
    (hl : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x)
    (hu : ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ exp c * t) :
    logDet v g b - (log ‖(evalMatrix f b).det‖ + (∑ i, w i)) ∈
      Set.Icc (-(finrank K V * arch v (log (finrank K V)))) (finrank K V * c) := by
  constructor
  · linear_combination le_logDet_weighted b f hd w hl
  have h := (hg.scale (exp_pos (-c))).logDet_le_weighted b f hd w (by
    intro x t ht hx
    rw [exp_neg]
    exact (inv_mul_le_iff₀ (exp_pos _)).mpr (hu _ _ ht hx))
  rw [hg.logDet_scale] at h
  linear_combination h
universe u
theorem exists_roundBudget
    (s : Set (Place K)) (hs : s.Finite) :
    ∃ E, Light E ∧ (∀ v, 0 ≤ E v) ∧
      ∀ {X : Type u} (g : Place K → X → ℝ), (∀ v x, 0 ≤ g v x) →
        (∀ v ∉ s, ¬ v.IsInf → ∀ x, ∃ a : K, v.abv a = g v x) → Rounds g E := by
  let step : Place K → ℝ
    | .inf _ => 0
    | .fin w => log w.step
  let E := s.indicator step
  have hE : Light E := hs.subset (Set.support_indicator_subset ..)
  have hEn (v) : 0 ≤ E v := by
    by_cases hv : v ∈ s
    · rw [show E v = step v from Set.indicator_of_mem hv _]
      cases v with
      | inf => exact le_rfl
      | fin w => exact log_nonneg w.one_lt_step.le
    · simp [E, hv]
  refine ⟨E, hE, hEn, fun {_} g h0 hg => ⟨hE, hEn, fun v hv x => ?_⟩⟩
  by_cases hm : v ∈ s
  · rcases (h0 v x).eq_or_lt with e | e
    · exact ⟨0, by simp [← e]⟩
    cases v with
    | inf => exact (hv rfl).elim
    | fin w =>
      rw [show E _ = log w.step from Set.indicator_of_mem hm step, exp_log w.step_pos]
      obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow e w.one_lt_step
      obtain ⟨a, ha⟩ := w.exists_abv_eq_step_zpow (n+1)
      refine ⟨a, ?_⟩
      rw [Place.abv_fin, ha]
      refine ⟨h2.le, ?_⟩
      rw [zpow_add_one₀ w.step_pos.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left h1 w.step_pos.le
  · obtain ⟨a, ha⟩ := hg v hm hv x
    exact ⟨a, by simp [ha, E, hm]⟩
omit [Fintype ι] [DecidableEq ι] in
theorem sup_mem_value [Finite ι] (v : Place K) (x : ι → K) :
    ∃ a : K, v.abv a = sup v x := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, by simp [sup]⟩
  | inr h =>
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j => v.abv (x j))
    exact ⟨x i, le_antisymm (le_sup v x i) (sup_le (v.abv.nonneg _) hi)⟩
theorem Good.eventually_mem_value [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) :
    ∀ᶠ v in cofinite, ∀ x, ∃ a : K, v.abv a = g v x := by
  filter_upwards [hg.eventuallyEq (good_repr (Module.finBasis K V))] with v hv x
  rw [hv]
  exact sup_mem_value _ _
theorem Good.exists_rounds [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) : ∃ E, Rounds g E := by
  obtain ⟨E, -, -, h⟩ := exists_roundBudget _ (eventually_cofinite.mp hg.eventually_mem_value)
  refine ⟨E, h g hg.nonneg (fun v hv _ => ?_)⟩
  exact of_not_not hv
end OAI.NumberTheory.Transcendence.Arith.Gauge
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Transfer ===
section
namespace OAI.NumberTheory.ABC.Rational
open Real NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable {K : Type} [Field K] [NumberField K]
private lemma choose_divisor {d : Fin 3 → ℕ}
    (hc : Pairwise fun i j => (d i).Coprime (d j)) (v : FinPlace K) :
    ∃ i, ∀ j ≠ i, v.abv (d j) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ j ≠ i, ¬ v.resPrime.val ∣ d j := by
    by_cases h : ∃ i, v.resPrime.val ∣ d i
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j hji hj => ?_⟩
      exact Nat.not_coprime_of_dvd_of_dvd v.resPrime.property.one_lt hj hi (hc hji)
    · exact ⟨0, fun j _ hj => h ⟨j, hj⟩⟩
  refine ⟨i, fun j hji => ?_⟩
  have hn : (d j : 𝓞 K) ∉ v.asIdeal := mt (v.natCast_mem _).mp (hi j hji)
  simpa only [map_natCast] using (v.abv_eq_one_iff _).mpr hn
private lemma inf_abv_int (v : InfinitePlace K) (n : ℤ) :
    (Place.inf v).abv n = |(n : ℝ)| :=
  (v.map_intCast n).trans (Int.norm_eq_abs n)
private lemma fin_abv_le_one (v : FinPlace K) (n : ℤ) : v.abv n ≤ 1 := by
  simpa only [map_intCast] using v.abv_le_one (n : 𝓞 K)
section
variable {Row Col : Type} {M : Fin 3 → Matrix Row Col ℤ} {s h : ℝ}
lemma Saving.place (hs : Saving s M) :
    ∃ f : Place K → ℝ, HasMean f (-s) ∧
      ∀ v, ∃ i, ∀ r c, v.abv (M i r c) ≤ exp (f v) := by
  obtain ⟨d, -, hc, hdiv, hbound⟩ := hs
  have hm : HasMean (fun v : Place K => ∑ i, log (v.abv (d i))) 0 := by
    simpa only [Finset.sum_const_zero] using
      hasMean_sum (s := Finset.univ)
        (f := fun i (v : Place K) => log (v.abv (d i)))
        (m := fun _ => 0) (fun i _ => hasMean_log _)
  refine ⟨fun v => (∑ i, log (v.abv (d i))) - arch v s, ?_, ?_⟩
  · simpa only [zero_sub] using hm.sub (hasMean_arch s)
  intro v
  cases v with
  | inf w =>
    refine ⟨0, fun r c => ?_⟩
    have he (i) : (Place.inf w).abv (d i) = d i := w.map_natCast _
    simpa only [he, arch_eq (v := Place.inf w) rfl, inf_abv_int] using hbound r c
  | fin w =>
    obtain ⟨i, hi⟩ := choose_divisor hc w
    refine ⟨i, fun r c => ?_⟩
    dsimp only
    rw [Place.abv_fin, arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w), sub_zero,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · obtain ⟨k, hk⟩ := hdiv i r c
      refine le_trans ?_ (le_exp_log _)
      rw [hk, Int.cast_mul, Int.cast_natCast, map_mul]
      exact mul_le_of_le_one_right (w.abv.nonneg _) (fin_abv_le_one w k)
    · intro j _ hji
      rw [hi j hji, log_one]
lemma place_upper {b : ℝ} {n : ℤ} (h : |(n : ℝ)| ≤ exp b) (v : Place K) :
    v.abv n ≤ exp (arch v b) := by
  cases v with
  | inf w =>
    rw [inf_abv_int, arch_eq (v := Place.inf w) rfl]
    exact h
  | fin w =>
    rw [arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w), exp_zero]
    exact fin_abv_le_one w _
private lemma GoodProbe.upper (hs : GoodProbe s h M) (v : Place K) (i r c) :
    v.abv (M i r c) ≤ exp (arch v (3 * h)) :=
  place_upper (hs.1 i r c) v
end
private noncomputable def mkData (K : Type) [Field K] [NumberField K]
    {σ : Scale} (seed : Seed σ) {T : ℕ} (hT : 0 < T)
    {Row Col : Type} [Fintype Row] [Fintype Col] [DecidableEq Col]
    [Nonempty Row] [Nonempty Col]
    (M : Fin σ.N → Fin 3 → Matrix Row Col ℤ)
    (aspect : log (Fintype.card Row) ≤ σ.n + log (Fintype.card Col))
    (hM : ∀ i, GoodProbe (σ.zeta * (T * seed.H i)) (T * seed.H i) (M i)) :
    ProbeData K σ where
  Row := Row
  Col := Col
  Alt := Fin 3
  rowDec := Classical.typeDecidableEq Row
  first := 0
  another := ⟨1, by decide⟩
  halt := le_trans (by norm_num) σ.hS
  h i := T * seed.H i
  h_pos i :=
    have hk : 0 < seed.k := (exp_pos _).trans_le seed.k_lo
    mul_pos (Nat.cast_pos.mpr hT) ((pow_pos hk _).trans_le (seed.H_ge_sq i))
  h_sep i j hij := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (seed.H_sep i j hij) (Nat.cast_nonneg _)
  probe i l := (M i l).map Int.cast
  upper i l v r c := by simpa only [Matrix.map_apply, map_intCast] using (hM i).upper v l r c
  saving i := by
    obtain ⟨f, hf, h⟩ := (hM i).2.1.place (K := K)
    refine ⟨f, hf.light, ?_, ?_⟩
    · rw [hf.eq, neg_mul]
    · simpa only [Matrix.map_apply, map_intCast] using h
  disjoint i l hl r c h c' := by
    apply (mul_eq_zero.mp ?_).resolve_left h
    rw [Matrix.map_apply, Matrix.map_apply, ← Int.cast_mul,
      (hM i).2.2 l hl r c c', Int.cast_zero]
  aspect := aspect
open Filter
theorem integerObstruction_of_finiteObstruction :
    FiniteObstruction → IntegerObstruction := by
  rintro h σ seed ⟨growth, hT⟩
  apply h σ seed ℚ
  refine ⟨growth, (hT.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro T ⟨⟨Row, Col, _, _, _, _, _, M, hr, hc, ha, hM, hp⟩, hTpos⟩
  let d := mkData ℚ seed hTpos M ha hM
  refine ⟨d, fun _ => rfl, hr, hc, hp.mono ?_⟩
  rintro p ⟨hp, hcert⟩
  let red : 𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  refine ⟨hp, red, fun target => ?_⟩
  have hprobe : (fun i l => (d.probe i l).map red) =
      fun i l => (M i l).map Int.cast := by
    funext i l r c
    exact map_intCast red _
  rw [hprobe, mul_assoc, mul_assoc]
  exact hcert target
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Vanishing.Shear ===
section
section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial
noncomputable section
namespace Shear
variable {σ R : Type*} [CommSemiring R] (b : σ) (r : σ → ℕ)
public def move (m : σ →₀ ℕ) : σ →₀ ℕ :=
  m + Finsupp.single b (Finsupp.weight r m)
lemma move_injective : Function.Injective (move b r) := by
  intro m n h
  unfold move at h
  have h' := congrArg (Finsupp.weight r) h
  rw [map_add, map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul,
    ← mul_one_add, ← mul_one_add] at h'
  have hm := mul_right_cancel₀ (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)) h'
  rw [hm] at h
  exact add_right_cancel h
public def send : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X b ^ r i * X i
@[simp] lemma send_X (i : σ) : send b r (X i : MvPolynomial σ R) = X b ^ r i * X i :=
  aeval_X _ _
lemma send_monomial (m : σ →₀ ℕ) (x : R) :
    send b r (monomial m x) = monomial (move b r m) x := by
  rw [send, aeval_monomial]
  simp_rw [mul_pow, ← pow_mul']
  rw [Finsupp.prod_mul, mul_comm _ (m.prod (fun i k => X i ^ k)),
    ← mul_assoc, algebraMap_eq, ← monomial_eq]
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, X_pow_eq_monomial, monomial_mul, mul_one]
  rfl
lemma coeff_move_send (f : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (send b r f).coeff (move b r m) = f.coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n x =>
    simp only [send_monomial, coeff_monomial, (move_injective b r).eq_iff]
  | add _ _ hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]
end Shear
end
end OAI.NumberTheory.ABC.Vanishing
end

-- === MOD: OAI.NumberTheory.ABC.Vanishing.Stability ===
section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
noncomputable section
namespace Stability
variable {p s e k : ℕ} {R : Type*} [Fact p.Prime] [NeZero s] [CommRing R]
section
variable [CharP R p]
lemma root (he : ¬ p ∣ e) (x : W p s R) (hx : W.base x = 1) :
    ∃ u, u ^ e = x := by
  let P := Polynomial.X ^ e - Polynomial.C x
  have hi : IsNilpotent (Polynomial.aeval (1 : W p s R) P) :=
    ⟨s, W.pow_s_eq_zero (by simp [P, hx])⟩
  have hd : IsUnit (Polynomial.aeval (1 : W p s R) (Polynomial.derivative P)) := by
    rw [W.isUnit_iff]
    simpa [P, Polynomial.derivative_X_pow] using
      (CharP.isUnit_natCast_iff (R := R) Fact.out).mpr he
  obtain ⟨r, ⟨_, hr⟩, _⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hi hd
  exact ⟨r, by simpa [P, sub_eq_zero] using hr⟩
lemma dvd_teich_power (G : W p s R) (hk : s + e ≤ k + 1) :
    G ^ e ∣ W.teich (W.base G) ^ k := by
  apply (Commute.all _ _).pow_dvd_pow_of_sub_pow_eq_zero hk
  exact W.pow_s_eq_zero (by simp)
end
variable {σ : Type*}
lemma low_of_shear {r : σ → ℕ} {w v : σ → ℝ} {b : σ} {P : MvPolynomial σ R} {d : ℝ}
    (hw : ∀ i, w i = v i + r i * v b) (h : Low v d (Shear.send b r P)) :
    Low w d P := by
  intro m hm
  have hmove : Shear.move b r m ∈ (Shear.send b r P).support := by
    rwa [mem_support_iff, Shear.coeff_move_send, ← mem_support_iff]
  refine (h _ hmove).trans_eq ?_
  rw [Shear.move, map_add, Finsupp.weight_single, nsmul_eq_mul,
    show w = v + (v b) • fun i => (r i : ℝ) from funext fun i => (hw i).trans (by
      rw [mul_comm]; rfl),
    Witt.weight_add, Witt.weight_smul, Witt.weight_natCast, mul_comm]
omit [NeZero s] in
lemma map_wx_same (b : σ × Fin s) {r : σ × Fin s → ℕ}
    (i : σ) (h : ∀ j, r (i, j) = 0) :
    W.map (Shear.send (R := R) b r) (wx (p := p) i) = wx i :=
  W.ext fun j => by rw [W.slot_map, slot_wx, Shear.send_X, h, pow_zero, one_mul]
omit [NeZero s] in
lemma algHom_binary {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (g : A →ₐ[R] B) (x y : W p s A) (f : WP (Fin 2) s R) :
    g (waeval ![x, y] f) = waeval ![W.map g x, W.map g y] f := by
  rw [algHom_waeval]
  exact waeval_congr (fun i => by fin_cases i <;> rfl) f
variable {w : σ → ℝ} {b : ℝ} {f : WP (Fin 2) s R}
lemma on_power (hw : ∀ i, 0 ≤ w i) (hf : Low xBase b (powX p e f))
    (G Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e, Y] f) := by
  have h : Low w b (waeval ![G, Y] (powX p e f)) := by
    refine Low.aeval hf ?_
    intro i
    unfold xBase
    split
    · subst i
      exact hG
    · exact Low.any hw
  rwa [waeval_powX] at h
public inductive Var | g | z | δ | y
open Var
public def cost (p k : ℕ) : Var × Fin s → ℝ
  | (g, j) => if j.val = 0 then 1 else 0
  | (δ, j) => k * (p:ℝ)^j.val
  | _ => 0
omit [NeZero s] in
lemma cost_nonneg (p k : ℕ) (i : Var × Fin s) : 0 ≤ cost p k i := by
  unfold cost
  split <;> positivity
public def pack {A : Type*} (G Z Δ Y : A) : Var → A
  | g => G
  | z => Z
  | δ => Δ
  | y => Y
lemma specialize (hw : ∀ i, 0 ≤ w i)
    {P : WP Var s R} (hP : Low (cost p k) b P)
    (G Z Δ Y : W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval (pack G Z Δ Y) P) := by
  refine Low.aeval hP ?_
  rintro ⟨i, j⟩
  cases i with
  | g =>
    change Low w (if j.val = 0 then 1 else 0) (G.slot j)
    split
    · rw [show j = 0 from Fin.ext (by assumption)]
      exact hG
    · exact Low.any hw
  | δ => exact hΔ j
  | _ => exact Low.any hw
lemma low_g : Low (cost p k) 1 (W.base (wx (p := p) (s := s) (R := R) g)) := by
  rw [base_wx]
  exact Low.X (by simp [cost])
public def rZ (p e : ℕ) : Var × Fin s → ℕ
  | (z, j) => if j.val = 0 then e - 1 else e*p^j.val
  | _ => 0
variable [CharP R p]
lemma z_root (he : ¬ p ∣ e) :
    ∃ v : W p s (WP Var s R),
      W.map (Shear.send (z, 0) (rZ p e)) (wx z) = v ^ e := by
  let U : W p s (WP Var s R) := W.mk fun j => if j.val = 0 then 1 else X (z, j)
  obtain ⟨u, hu⟩ := root he U (by simp [W.base_apply, U])
  refine ⟨W.teich (X (z, 0)) * u, ?_⟩
  rw [mul_pow, ← map_pow, hu]
  refine W.ext fun j => ?_
  rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
  by_cases hj : j.val = 0
  · have he' : 0 < e := Nat.pos_of_ne_zero fun hz => he (hz ▸ dvd_zero p)
    rw [show j = 0 from Fin.ext hj]
    simp [rZ, U, ← pow_succ, Nat.sub_add_cancel he']
  · simp [rZ, U, hj]
lemma formal_factor (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p 0) b (waeval (p := p) ![wx (R := R) g ^ e * wx z, wx y] f) := by
  apply low_of_shear (r := rZ p e) (b := (z, 0)) (v := cost p 0)
  · intro i
    rw [show cost p 0 (z, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv⟩ := z_root (s := s) (R := R) he
  rw [algHom_binary, map_mul, map_pow, hv, ← mul_pow, map_wx_same _ g (fun _ => rfl)]
  apply on_power (cost_nonneg _ _) hf
  rw [map_mul]
  exact low_g.mul_right (cost_nonneg _ _)
lemma on_product (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    (hw : ∀ i, 0 ≤ w i) (G Z Y : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G^e * Z, Y] f) := by
  have h := specialize hw (formal_factor he hf) G Z 0 Y hG
    (fun j => by rw [W.slot_zero]; exact Low.zero)
  rwa [algHom_binary, map_mul, map_pow, map_waeval_wx, map_waeval_wx, map_waeval_wx] at h
public def rΔ (p k : ℕ) : Var × Fin s → ℕ
  | (δ, j) => k*p^j.val
  | _ => 0
lemma shear_dvd (hk : s + e ≤ k + 1) :
    wx (p := p) (s := s) (R := R) g ^ e ∣
      W.map (Shear.send (g, 0) (rΔ p k)) (wx δ) := by
  have h : W.map (Shear.send (g, 0) (rΔ p k)) (wx (p := p) (s := s) (R := R) δ) =
      W.teich (W.base (wx (p := p) (s := s) (R := R) g)) ^ k * wx δ := by
    rw [← map_pow]
    refine W.ext fun j => ?_
    rw [W.slot_map, slot_wx, Shear.send_X, W.slot_teich_mul, ← pow_mul]
    rfl
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_teich_power _ hk) _
lemma formal_translation (hk : s + e ≤ k + 1)
    (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f)) :
    Low (cost p k) b (waeval (p := p) ![wx (R := R) g ^ e * wx z + wx δ, wx y] f) := by
  apply low_of_shear (r := rΔ p k) (b := (g, 0)) (v := cost p 0)
  · rintro ⟨i, j⟩
    cases i <;> simp [cost, rΔ]
  obtain ⟨v, hv⟩ := shear_dvd (p := p) (R := R) hk
  rw [algHom_binary, map_add, map_mul, map_pow, map_wx_same _ g (fun _ => rfl), hv,
    ← mul_add]
  exact on_product he hf (cost_nonneg _ _) _ _ _ low_g
theorem translation (hw : ∀ i, 0 ≤ w i)
    (hk : s + e ≤ k + 1) (he : ¬ p ∣ e) (hf : Low xBase b (powX p e f))
    {G Z Δ Y : W p s (MvPolynomial σ R)} (hG : Low w 1 (W.base G)) (hΔ : WLow w k Δ) :
    Low w b (waeval ![G ^ e * Z + Δ, Y] f) := by
  have h := specialize hw (formal_translation hk he hf) G Z Δ Y hG hΔ
  rwa [algHom_binary, map_add, map_mul, map_pow, map_waeval_wx, map_waeval_wx,
    map_waeval_wx, map_waeval_wx] at h
end Stability
theorem stability : StabilityLemma := by
  intro p s _ _ R σ _ _ w hw e he hep b f hf G Z Δ Y hG hΔ
  have hk : s + e ≤ e*s + 1 := by
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    simp only [Nat.succ_eq_add_one, add_mul, mul_add, mul_one, one_mul]
    omega
  exact Stability.translation hw hk (Nat.not_dvd_of_pos_of_lt he hep) hf hG
    (by rwa [Nat.cast_mul])
end
end OAI.NumberTheory.ABC.Vanishing
end

-- === MOD: OAI.NumberTheory.ABC.Zero.Statement ===
section
section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt Filter
public def jump (a : ℕ) := (a + 1) * a
public def rise (b a : ℕ) := 2 * (b + 1) * jump^[b] a
public def Projection : Prop :=
  ∀ (s : ℕ) [NeZero s] (σ : Type) [Fintype σ] (A : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type}
      [Field K] [CharP K p] [PerfectRing K p] (f : WP σ s K),
      f ≠ 0 → Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f →
        ∃ g : MvPolynomial σ K, g ≠ 0 ∧
          g.totalDegree ≤ (rise (Fintype.card σ))^[s - 1] A ∧
          ∀ z : σ → W p s K, Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f) →
            MvPolynomial.eval (fun i => (z i).slot 0) g = 0
public def BadBound : Prop :=
  ∀ (s : ℕ) [NeZero s] (A : ℕ),
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {K : Type}
      [Field K] [CharP K p] [PerfectRing K p] (f : WP Unit s K),
      f ≠ 0 → Deg (wt p) (A * (p : ℝ) ^ (s - 1)) f →
        ∃ S : Finset K, S.card ≤ (8 * A) ^ (2 ^ s) ∧
          ∀ z : Unit → W p s K, Low (wt p) ((p : ℝ) ^ (s - 1)) (shift z f) →
            (z ()).slot 0 ∈ S
end OAI.NumberTheory.ABC.Zero
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring ===
section
section
noncomputable section
namespace MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]
public def coeffsSubring (σ : Type*) (s : Subring R) : Subring (MvPolynomial σ R) where
  carrier := {p | ∀ d, coeff d p ∈ s}
  zero_mem' d := by simp
  add_mem' hp hq d := by rw [coeff_add_apply]; exact s.add_mem (hp _) (hq _)
  neg_mem' hp d := by rw [coeff_neg_apply]; exact s.neg_mem (hp _)
  one_mem' d := by
    classical
    rw [coeff_one_apply]
    split <;> simp
  mul_mem' hp hq d := by
    classical
    rw [coeff_mul_apply]
    exact s.sum_mem fun _ _ => s.mul_mem (hp _) (hq _)
variable {σ τ : Type*} {s : Subring R} {t : Subring S} {p : MvPolynomial σ R}
lemma mem_coeffsSubring : p ∈ coeffsSubring σ s ↔ ∀ d, coeff d p ∈ s := Iff.rfl
@[simp]
lemma monomial_mem_coeffsSubring {d : σ →₀ ℕ} {a : R} :
    monomial d a ∈ coeffsSubring σ s ↔ a ∈ s := by
  classical
  rw [mem_coeffsSubring]
  constructor
  · intro h; simpa using h d
  · intro h e
    rw [coeff_monomial_apply]
    split <;> simp [h]
@[simp]
lemma C_mem_coeffsSubring {a : R} : C a ∈ coeffsSubring σ s ↔ a ∈ s :=
  monomial_mem_coeffsSubring (d := 0)
@[simp]
lemma X_mem_coeffsSubring (i : σ) : X i ∈ coeffsSubring σ s :=
  monomial_mem_coeffsSubring.mpr s.one_mem
lemma mem_coeffsSubring_iff_coeffs_subset :
    p ∈ coeffsSubring σ s ↔ (p.coeffs : Set R) ⊆ s :=
  mem_coeffsIn_iff_coeffs_subset (M := s.toAddSubgroup.toIntSubmodule)
lemma range_map_eq_coeffsSubring (φ : R →+* S) : (map (σ := σ) φ).range = coeffsSubring σ φ.range := by
  ext q
  rw [mem_coeffsSubring_iff_coeffs_subset]
  exact mem_range_map_iff_coeffs_subset
lemma range_map_subtype (s : Subring R) :
    (map (σ := σ) s.subtype).range = coeffsSubring σ s := by
  rw [range_map_eq_coeffsSubring, Subring.range_subtype]
lemma coeffsSubring_bot :
    coeffsSubring σ (⊥ : Subring R) = (map (Int.castRingHom R)).range :=
  (range_map_eq_coeffsSubring (Int.castRingHom R)).symm
lemma map_mem_coeffsSubring {φ : R →+* S} (hp : p ∈ coeffsSubring σ s)
    (hφ : ∀ a ∈ s, φ a ∈ t) : map φ p ∈ coeffsSubring σ t := by
  intro d
  rw [coeff_map_apply]
  exact hφ _ (hp d)
lemma eval₂Hom_mem_of_coeffsSubring {φ : R →+* S} {x : σ → S}
    (hp : p ∈ coeffsSubring σ s) (hφ : ∀ a ∈ s, φ a ∈ t) (hx : ∀ i, x i ∈ t) :
    eval₂Hom φ x p ∈ t := by
  change eval₂ φ x p ∈ t
  rw [← eval_map]
  exact eval_mem (fun d _ => map_mem_coeffsSubring hp hφ d) hx
lemma bind₁_mem_coeffsSubring {x : σ → MvPolynomial τ R}
    (hp : p ∈ coeffsSubring σ s) (hx : ∀ i, x i ∈ coeffsSubring τ s) :
    bind₁ x p ∈ coeffsSubring τ s :=
  eval₂Hom_mem_of_coeffsSubring (φ := C) hp (fun _ => C_mem_coeffsSubring.mpr) hx
end MvPolynomial
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support ===
section
section
namespace MvPolynomial
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
lemma eq_of_mem_support_monomial {d e : σ →₀ ℕ} {a : R}
    (h : e ∈ (monomial d a).support) : e = d :=
  Finset.mem_singleton.mp (support_monomial_subset h)
lemma eq_zero_of_mem_support_C {a : R} {e : σ →₀ ℕ}
    (h : e ∈ (C a).support) : e = 0 :=
  eq_of_mem_support_monomial h
lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h
lemma mem_support_add {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p + q).support) : e ∈ p.support ∨ e ∈ q.support := by
  classical
  exact Finset.mem_union.mp (support_add h)
lemma mem_support_sum {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∑ i ∈ s, p i).support) : ∃ i ∈ s, e ∈ (p i).support := by
  classical
  exact Finset.mem_biUnion.mp (support_sum h)
lemma mem_support_mul {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p * q).support) :
    ∃ d ∈ p.support, ∃ d' ∈ q.support, d + d' = e := by
  classical
  exact Finset.mem_add.mp (support_mul p q h)
open scoped Pointwise in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩
lemma mem_support_pow {p : MvPolynomial σ R} {n : ℕ} {e}
    (h : e ∈ (p ^ n).support) :
    ∃ d : Fin n → σ →₀ ℕ, (∀ i, d i ∈ p.support) ∧ ∑ i, d i = e := by
  rw [show p ^ n = ∏ _ : Fin n, p by simp] at h
  simpa using mem_support_prod h
theorem _root_.Finsupp.induction_single_one {motive : (σ →₀ ℕ) → Prop} (d : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (d : σ →₀ ℕ) (i : σ), motive d → motive (d + Finsupp.single i 1)) :
    motive d := by
  induction d using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n d _ _hn ih =>
    clear _hn
    induction n with
    | zero => simpa
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h
lemma mem_support_eval₂Hom_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {φ : R →+* MvPolynomial τ S} {x : σ → MvPolynomial τ S}
    (hφ : ∀ a, ∀ e ∈ (φ a).support, r 0 e)
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (eval₂Hom φ x p).support) :
    ∃ d ∈ p.support, r d e := by
  rw [p.as_sum, map_sum] at h
  obtain ⟨d, hd, h⟩ := mem_support_sum h
  refine ⟨d, hd, ?_⟩
  revert h
  clear hd h
  generalize coeff d p = a
  induction d using Finsupp.induction_single_one generalizing e with
  | zero =>
    rw [monomial_zero', eval₂Hom_C]
    exact hφ _ _
  | step d i ih =>
    rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
    intro h
    obtain ⟨e₁, h₁, e₂, h₂, rfl⟩ := mem_support_mul h
    exact hadd (ih h₁) (hx i _ h₂)
lemma mem_support_bind₁_rel
    (r : (σ →₀ ℕ) → (τ →₀ ℕ) → Prop)
    (h0 : r 0 0)
    (hadd : ∀ {a b c d}, r a c → r b d → r (a + b) (c + d))
    {x : σ → MvPolynomial τ R}
    (hx : ∀ i, ∀ e ∈ (x i).support, r (Finsupp.single i 1) e)
    {p : MvPolynomial σ R} {e} (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, r d e :=
  mem_support_eval₂Hom_rel (φ := C) r hadd
    (fun _ _ he => by rw [eq_zero_of_mem_support_C he]; exact h0) hx h
section Weight
variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}
lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h
lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h
end Weight
lemma totalDegree_le_iff {p : MvPolynomial σ R} {n : ℕ} :
    p.totalDegree ≤ n ↔ ∀ d ∈ p.support, d.degree ≤ n :=
  Finset.sup_le_iff
lemma degree_le_totalDegree {p : MvPolynomial σ R} {d : σ →₀ ℕ}
    (h : d ∈ p.support) : d.degree ≤ p.totalDegree :=
  le_totalDegree h
lemma totalDegree_bind₁_le {x : σ → MvPolynomial τ R} {n : ℕ}
    (hx : ∀ i, (x i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (bind₁ x p).totalDegree ≤ p.totalDegree * n := by
  refine totalDegree_le_iff.mpr fun e he => ?_
  obtain ⟨d, hd, hb⟩ := mem_support_bind₁_rel (fun d e => e.degree ≤ d.degree * n)
    (by simp) (fun h h' => by rw [map_add, map_add, add_mul]; exact add_le_add h h')
    (fun i _ h => by simpa using (degree_le_totalDegree h).trans (hx i)) he
  exact hb.trans (Nat.mul_le_mul_right n (degree_le_totalDegree hd))
lemma as_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : p = ∑ d ∈ s, monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [notMem_support_iff.mp hd]
lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf
lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))
lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree
end MvPolynomial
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

-- === MOD: OAI.NumberTheory.ABC.Witt.WeightsCoeffL ===
section
section
noncomputable section
variable {σ τ υ R S : Type*}
namespace OAI.NumberTheory.ABC.Witt
open Finsupp in
theorem weight_sumElim {M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    weight (Sum.elim w v) (m.sumElim n) = weight w m + weight v n := by
  rw [weight_apply, sum_sumElim]
  rfl
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m : σ →₀ ℕ) (n : τ →₀ ℕ) (f g : MvPolynomial (σ ⊕ τ) R)
theorem coeffL_apply : coeffL m f = (sumAlgEquiv R σ τ f).coeff m := rfl
theorem coeffL_ne_zero : coeffL m f ≠ 0 ↔ m ∈ (sumAlgEquiv R σ τ f).support := by
  rw [coeffL_apply, mem_support_iff]
@[simp] theorem coeff_coeffL :
    (coeffL m f).coeff n = f.coeff (m.sumElim n) :=
  coeff_coeff_sumAlgEquiv m n f
theorem mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support :=
  mem_support_coeff_sumAlgEquiv m n f
theorem coeffL_mul [DecidableEq σ] :
    coeffL m (f * g) =
      ∑ k ∈ Finset.HasAntidiagonal.antidiagonal m, coeffL k.1 f * coeffL k.2 g := by
  simp only [coeffL_apply, map_mul, coeff_mul]
@[simp] theorem coeffL_map (φ : R →+* S) :
    coeffL m (map φ f) = map φ (coeffL m f) := by
  simp only [coeffL_apply, sumAlgEquiv_map, coeff_map]
theorem coeffL_rename_inl (p : MvPolynomial σ R) :
    coeffL m (rename Sum.inl p) = (C (p.coeff m) : MvPolynomial τ R) := by
  rw [coeffL_apply, sumAlgEquiv_rename_inl, coeff_map]
theorem coeffL_rename_inr [DecidableEq σ] (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p) = if m = 0 then p else 0 := by
  rw [coeffL_apply, sumAlgEquiv_rename_inr, coeff_C]
  simp only [@eq_comm _ 0 m]
theorem coeffL_rename_inr_mul (p : MvPolynomial τ R) :
    coeffL m (rename Sum.inr p * f) = p * coeffL m f := by
  rw [coeffL_apply, map_mul, sumAlgEquiv_rename_inr, coeff_C_mul]
  rfl
theorem as_sum_coeffL :
    f = ∑ m ∈ (sumAlgEquiv R σ τ f).support,
      rename Sum.inr (coeffL m f) * rename Sum.inl (monomial m (1 : R)) := by
  apply (sumAlgEquiv R σ τ).injective
  simp only [map_sum, map_mul, sumAlgEquiv_rename_inr, sumAlgEquiv_rename_inl, map_monomial,
    map_one, C_mul_monomial, mul_one]
  exact as_sum _
variable {m n f g}
theorem ext_coeffL (h : ∀ m, coeffL m f = coeffL m g) : f = g :=
  (sumAlgEquiv R σ τ).injective (MvPolynomial.ext _ _ h)
variable {w : σ → ℝ} {v : τ → ℝ} {d : ℝ}
theorem Deg.coeffL (hf : Deg (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Deg.of_coeffL (hf : ∀ m, Deg v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Deg (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← le_sub_iff_add_le', ← mem_support_coeffL]
    exact hf m n
theorem Low.coeffL (hf : Low (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Low.of_coeffL (hf : ∀ m, Low v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Low (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_le_iff_le_add', ← mem_support_coeffL]
    exact hf m n
theorem High.coeffL (hf : High (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    High v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_lt_iff_lt_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem High.of_coeffL (hf : ∀ m, High v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    High (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← sub_lt_iff_lt_add', ← mem_support_coeffL]
    exact hf m n
theorem Homog.coeffL (hf : Homog (Sum.elim w v) d f) (m : σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
theorem Homog.of_coeffL (hf : ∀ m, Homog v (d - Finsupp.weight w m) (Witt.coeffL m f)) :
    Homog (Sum.elim w v) d f := by
  intro k
  induction k using Finsupp.induction_sumElim with
  | sumElim m n =>
    dsimp only
    rw [weight_sumElim, ← eq_sub_iff_add_eq', ← mem_support_coeffL]
    exact hf m n
theorem hom_coeffL_coeff {F G : Type*}
    [FunLike F (MvPolynomial τ R) S] [RingHomClass F (MvPolynomial τ R) S]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = C (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X i)
    (hr : ∀ i, ψ (X (Sum.inr i)) = C (φ (X i))) :
    φ (coeffL m f) = (ψ f).coeff m := by
  suffices ψ f = map (φ : MvPolynomial τ R →+* S) (sumAlgEquiv R σ τ f) by
    rw [this, coeff_map]; rfl
  induction f using MvPolynomial.induction_on with
  | C r => rw [hc]; simp
  | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    cases i with
    | inl => rw [hl, sumAlgEquiv_X_inl, map_X]
    | inr => rw [hr, sumAlgEquiv_X_inr, map_C]; rfl
theorem hom_coeffL {F G : Type*}
    [FunLike F (MvPolynomial τ R) (MvPolynomial υ S)]
    [RingHomClass F (MvPolynomial τ R) (MvPolynomial υ S)]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    {φ : F} {ψ : G}
    (hc : ∀ r, ψ (C r) = rename Sum.inr (φ (C r)))
    (hl : ∀ i, ψ (X (Sum.inl i)) = X (Sum.inl i))
    (hr : ∀ i, ψ (X (Sum.inr i)) = rename Sum.inr (φ (X i))) :
    φ (coeffL m f) = coeffL m (ψ f) := by
  refine hom_coeffL_coeff
    (ψ := (sumAlgEquiv S σ υ).toRingEquiv.toRingHom.comp
      (ψ : MvPolynomial (σ ⊕ τ) R →+* MvPolynomial (σ ⊕ υ) S)) ?_ ?_ ?_
  · intro r; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hc, sumAlgEquiv_rename_inr]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hl, sumAlgEquiv_X_inl]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hr, sumAlgEquiv_rename_inr]
variable [Algebra R S]
theorem algHom_coeffL (g : MvPolynomial τ R →ₐ[R] S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    g (coeffL m f) = (aeval (Sum.elim X (fun i => C (g (X i)))) f).coeff m := by
  apply hom_coeffL_coeff
  · intro r
    have hc : g (C r) = algebraMap R S r := g.commutes r
    rw [aeval_C, MvPolynomial.algebraMap_apply, hc]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X]; rfl
theorem aeval_coeffL_coeff (x : τ → S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) = (aeval (Sum.elim X (fun i => C (x i))) f).coeff m := by
  rw [algHom_coeffL]
  simp only [aeval_X]
theorem aeval_coeffL (x : τ → MvPolynomial υ S)
    (m : σ →₀ ℕ) (f : MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) =
      coeffL m (aeval (Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (x i))) f) := by
  apply hom_coeffL
  · intro r
    rw [aeval_C, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, rename_C]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X, aeval_X]; rfl
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Vanishing.Extract ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
variable {p s : ℕ} [Fact p.Prime] {σ ι τ R : Type*} [CommRing R]
variable (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R))
variable (m : σ →₀ ℕ) (f : WP ι s R)
public def extract : WP ι s R :=
  coeffL m (waeval (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (wx i) +
    W.map (rename Sum.inl) (δ i)) f)
lemma waeval_extract (x : ι → W p s R) :
    waeval x (extract u δ m f) =
      (waeval (fun i => u * W.map C (x i) + δ i) f).coeff m := by
  let g := aeval (R := R) (Sum.elim (X (σ := σ)) (fun i : ι × Fin s => C ((x i.1).slot i.2)))
  conv_lhs => rw [extract, waeval, aeval_coeffL_coeff, algHom_waeval]
  have h (y : W p s (MvPolynomial σ R)) : W.map g (W.map (rename Sum.inl) y) = y := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, aeval_rename]
    exact aeval_X_left_apply _
  refine congrArg (fun q => AddMonoidAlgebra.coeff q m) (waeval_congr (fun i => ?_) f)
  rw [map_add, map_mul, h, h, show W.map g (W.map (rename Sum.inr) (wx i)) = W.map C (x i) from
    W.ext fun j => by rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]; rfl]
lemma waeval_extract_poly (x : ι → W p s (MvPolynomial τ R)) :
    waeval x (extract u δ m f) =
      coeffL m (waeval
        (fun i => W.map (rename Sum.inl) u * W.map (rename Sum.inr) (x i) +
          W.map (rename Sum.inl) (δ i)) f) := by
  let g := aeval (R := R) (Sum.elim (X ∘ Sum.inl)
    (fun i : ι × Fin s => rename (Sum.inr (α := σ)) ((x i.1).slot i.2)))
  conv_lhs => rw [extract, waeval, aeval_coeffL, algHom_waeval]
  have h (y : W p s (MvPolynomial σ R)) :
      W.map g (W.map (rename Sum.inl) y) = W.map (rename Sum.inl) y := by
    apply W.ext
    intro j
    rw [W.slot_map, W.slot_map, aeval_rename]
    conv_rhs => rw [W.slot_map, rename_eq_aeval]
    rfl
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  rw [map_add, map_mul, h, h, show
    W.map g (W.map (rename Sum.inr) (wx i)) = W.map (rename Sum.inr) (x i) from
      W.ext fun j => by rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]; rfl]
lemma pull_extract (c : Matrix (Fin 2) (Fin 2) (W p s R))
    {δ η : Fin 2 → W p s (MvPolynomial σ R)}
    (h : (c.map (W.map C)).mulVec η = δ) (f : WP (Fin 2) s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull, waeval_extract_poly]
  rw [extract, waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]
variable (p)
public def affine : WP (Fin 2) s R →ₐ[R] WP Unit s R :=
  waeval (p := p) ![wx (), 1]
public def slice (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) : WP (Fin 2) s R :=
  extract (wx (p := p) ()) 0 n f
lemma pull_slice (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R)
    (c : Matrix (Fin 2) (Fin 2) (W p s R)) :
    pull c (slice p n f) = slice p n (pull c f) :=
  pull_extract _ _ _ (Matrix.mulVec_zero _) f
private abbrev Split (s : ℕ) (R : Type*) [CommRing R] :=
  MvPolynomial ((Unit × Fin s) ⊕ (Unit × Fin s)) R
lemma exists_slice [NeZero s] [IsDomain R] [CharP R p]
    {f : WP (Fin 2) s R} (hf : f ≠ 0) :
    ∃ n, affine p (slice p n f) ≠ 0 := by
  let U : W p s (Split s R) := W.map (rename Sum.inl) (wx ())
  let T : W p s (Split s R) := W.map (rename Sum.inr) (wx ())
  let P := waeval ![U * T, U] f
  have hP : P ≠ 0 := by
    let L := FractionRing (WP (Fin 2) s R)
    let g := IsScalarTower.toAlgHom R (WP (Fin 2) s R) L
    have inj : Function.Injective g := IsFractionRing.injective _ _
    let y := W.map g (wx (p := p) 1)
    have hy : IsUnit y := by
      rw [W.isUnit_iff, W.base_map, base_wx]
      exact (inj.ne (X_ne_zero _)).trans_eq (map_zero g) |>.isUnit
    obtain ⟨t, ht⟩ := hy.dvd (a := W.map g (wx 0))
    let φ : Split s R →ₐ[R] L := aeval (Sum.elim (fun i => y.slot i.2) (fun i => t.slot i.2))
    have hu : W.map φ U = y := W.ext fun j => by
      rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]
      rfl
    have ht' : W.map φ T = t := W.ext fun j => by
      rw [W.slot_map, W.slot_map, slot_wx, rename_X, aeval_X]
      rfl
    have he : φ P = g f := by
      unfold P
      rw [algHom_waeval, algHom_eq_waeval p g]
      refine waeval_congr (Fin.forall_fin_two.mpr ⟨?_, hu⟩) f
      rw [Matrix.cons_val_zero, map_mul, hu, ht', ht]
    intro h
    apply inj.ne hf
    rw [← he, h, map_zero, map_zero]
  by_contra! h
  apply hP
  refine ext_coeffL fun n => ?_
  rw [map_zero, ← h n, affine, slice, waeval_extract_poly]
  refine congrArg (coeffL n) (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp [U, T]
  · simp [U]
variable {p}
public def scaledDiff (v : W p s R) (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) :
    WP (Fin 2) s R :=
  extract (W.map C v) ![wx (), 0] n f
lemma waeval_scaledDiff (v x y : W p s R) (hy : v * y = 1)
    (n : Unit × Fin s →₀ ℕ) (f : WP (Fin 2) s R) :
    waeval ![x, y] (scaledDiff v n f) =
      (shift (fun _ => v*x) (affine p f)).coeff n := by
  rw [scaledDiff, waeval_extract, affine, algHom_waeval]
  refine congrArg (fun q => AddMonoidAlgebra.coeff q n)
    (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp
  · simp [← map_mul, hy]
end OAI.NumberTheory.ABC.Vanishing
end

-- === MOD: OAI.NumberTheory.ABC.Vanishing.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Vanishing
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
variable {p s : ℕ} [Fact p.Prime] {σ R : Type} [CommRing R]
variable {d : ℝ} {f : WP (Fin 2) s R}
private lemma degree_left {τ : Type} (w : τ → ℝ) (x : W p s (MvPolynomial σ R)) :
    WDeg (Sum.elim 0 w) 0 (W.map (rename Sum.inl) x) := by
  intro j
  rw [zero_mul, W.slot_map]
  have h : Deg 0 0 (x.slot j) := fun m _ => (Witt.weight_zero m).le
  exact h.rename fun _ => le_rfl
lemma deg_extract {ι : Type} {f : WP ι s R} (hf : Deg (wt p) d f)
    (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R)) (m : σ →₀ ℕ) :
    Deg (wt p) d (extract u δ m f) := by
  rw [extract, ← sub_zero d, ← Witt.weight_zero m]
  refine (hf.waeval_wt (fun i => ?_)).coeffL m
  refine WDeg.add ?_ ((degree_left _ _).mono zero_le_one)
  rw [← zero_add (1 : ℝ)]
  refine (degree_left _ _).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Deg.X le_rfl
lemma deg_affine (hf : Deg (wt p) d f) : Deg (wt p) d (affine p f) :=
  hf.waeval_wt (Fin.forall_fin_two.mpr ⟨WDeg.wx, WDeg.one.mono zero_le_one⟩)
variable {w : σ → ℝ}
omit [Fact p.Prime] in
lemma low_waeval (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} (hx : WLow w 1 (x 0)) :
    Low w d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  by_cases h : i = 0
  · subst i
    simpa [xWt, wt] using hx j
  · rw [xWt, if_neg h]
    exact Low.any hw
private lemma low_left {τ : Type} {x : W p s (MvPolynomial σ R)}
    {v : τ → ℝ} (hx : WLow w d x) :
    WLow (Sum.elim w v) d (W.map (rename Sum.inl) x) := by
  intro j
  rw [W.slot_map]
  exact (hx j).rename fun _ => le_rfl
section
variable {u : W p s (MvPolynomial σ R)} {δ : Fin 2 → W p s (MvPolynomial σ R)}
variable {m : σ →₀ ℕ}
lemma low_extract (hf : Low (xWt p) d f) (hw : ∀ i, 0 ≤ w i)
    (hδ : WLow w 1 (δ 0)) :
    Low (xWt p) (d - Finsupp.weight w m) (extract u δ m f) := by
  have h : ∀ i, 0 ≤ Sum.elim w (xWt (s := s) p) i := by
    rintro (i | i)
    · exact hw i
    · change 0 ≤ xWt p i
      unfold xWt
      split
      · exact wt_nonneg _ _
      · exact le_rfl
  refine (low_waeval hf h ?_).coeffL m
  refine WLow.add ?_ (low_left hδ)
  rw [← zero_add (1 : ℝ)]
  refine (WLow.any h).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Low.X (by simp [xWt, wt])
variable [NeZero s] [CharP R p]
private lemma low_product_waeval {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i)
    {x : Fin 2 → W p s (MvPolynomial σ R)} {g z Δ : W p s (MvPolynomial σ R)}
    (hx : x 0 = g^e * z + Δ) (hg : Low w 1 (W.base g)) (hΔ : WLow w (e*s) Δ) :
    Low w d (waeval x f) := by
  rw [show x = ![g^e * z + Δ, x 1] from funext (Fin.forall_fin_two.mpr ⟨hx, rfl⟩)]
  exact stability hw he hep hf hg hΔ
lemma low_powX_extract {e : ℕ} (he : 0 < e) (hep : e < p)
    (hf : Low xBase d (powX p e f)) (hw : ∀ i, 0 ≤ w i) (hδ : WLow w 1 (δ 0)) :
    Low xBase (d - e*s * Finsupp.weight w m) (powX p e (extract u δ m f)) := by
  have hes : 0 ≤ (e:ℝ)*s := by positivity
  have h : ∀ i, 0 ≤ Sum.elim (((e:ℝ)*s) • w) (xBase (s := s)) i := by
    rintro (i | i)
    · exact mul_nonneg hes (hw i)
    · change 0 ≤ xBase i
      unfold xBase
      split <;> positivity
  rw [powX, waeval_extract_poly, ← Witt.weight_smul]
  refine (low_product_waeval he hep hf h (g := W.map (rename Sum.inr) (wx 0))
    (z := W.map (rename Sum.inl) u) (Δ := W.map (rename Sum.inl) (δ 0)) ?_ ?_ ?_).coeffL m
  · rw [Matrix.cons_val_zero, map_pow, mul_comm]
  · rw [W.base_map, base_wx, rename_X]
    exact Low.X (by simp [xBase])
  · exact low_left (by simpa using hδ.scaled hes)
end
variable [NeZero s] {ε D L : ℝ}
variable (p) in
public def WithLoss (ε D L : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4)*D - L) f ∧
    ∀ e : ℕ, 0 < e → e < p →
      Low xBase ((((e:ℝ) - 1)/2 - ε*e)*D - e*s*L) (powX p e f)
lemma start_loss (hf : Strong p ε D f) : WithLoss p ε D 0 f :=
  ⟨by rw [sub_zero]; exact hf.1, fun e he _ => by rw [mul_zero, sub_zero]; exact hf.2 e he⟩
lemma end_loss (hf : WithLoss p ε D L f)
    (hL : 0 ≤ L) (h : 2 * (s:ℝ) * L ≤ ε * D) :
    DirGood p ε D f := by
  refine ⟨hf.1.mono ?_, fun e he hep => (hf.2 e he hep).mono ?_⟩
  · have hs : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    linarith only [h, hL, mul_le_mul_of_nonneg_right hs hL]
  · linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) e)]
variable [CharP R p]
lemma loss_extract (hf : WithLoss p ε D L f) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : WLow w 1 (δ 0)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (extract u δ m f) := by
  constructor
  · rw [← sub_sub]
    exact low_extract hf.1 hw hδ
  intro e he hep
  rw [mul_add, ← sub_sub]
  exact low_powX_extract he hep (hf.2 e he hep) hw hδ
lemma loss_slice (hf : WithLoss p ε D L f) (n : Unit × Fin s →₀ ℕ) :
    WithLoss p ε D L (slice p n f) := by
  rw [← add_zero L, ← Witt.weight_zero n]
  exact loss_extract hf (fun _ => le_rfl) _ WLow.zero n
lemma loss_pull_extract {c : Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c * d = 1)
    (hf : WithLoss p ε D L (pull c f)) (hw : ∀ i, 0 ≤ w i)
    (u : W p s (MvPolynomial σ R)) {δ : Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : ∀ i, WLow w 1 (δ i)) (m : σ →₀ ℕ) :
    WithLoss p ε D (L + Finsupp.weight w m) (pull c (extract u δ m f)) := by
  obtain ⟨d, hd⟩ := hc
  let η := (d.map (W.map C)).mulVec δ
  have hη : (c.map (W.map C)).mulVec η = δ := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hd,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  rw [pull_extract _ _ _ hη]
  refine loss_extract hf hw u ?_ m
  unfold η Matrix.mulVec dotProduct
  refine WLow.sum fun i _ => ?_
  change WLow w 1 (W.map C (d 0 i) * δ i)
  rw [← zero_add (1 : ℝ)]
  exact WLow.map_C.mul (hδ i)
lemma loss_pull_scaledDiff {c : Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d : Matrix (Fin 2) (Fin 2) (W p s R), c * d = 1)
    (hf : WithLoss p ε D 0 (pull c f))
    (v : W p s R) (n : Unit × Fin s →₀ ℕ) :
    WithLoss p ε D (Finsupp.weight (wt p) n) (pull c (scaledDiff v n f)) := by
  rw [scaledDiff, ← zero_add (Finsupp.weight ..)]
  refine loss_pull_extract hc hf (wt_nonneg p) _ ?_ n
  exact Fin.forall_fin_two.mpr ⟨WLow.wx, WLow.zero⟩
end OAI.NumberTheory.ABC.Vanishing
end

-- === MOD: OAI.NumberTheory.ABC.Vanishing.Target ===
section
section
namespace OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count MvPolynomial
section Powers
variable {p s : ℕ} [Fact p.Prime] [NeZero s] {R ι : Type*} [CommRing R]
variable {ε D : ℝ} {f : WP (Fin 2) s R}
lemma DirGood.pow (hf : DirGood p ε D f) (n : ℕ) : DirGood p ε (n*D) (f ^ n) := by
  constructor
  · rw [mul_left_comm]; exact hf.1.pow n
  intro e he hep
  rw [mul_left_comm, map_pow]
  exact (hf.2 e he hep).pow n
lemma TargetGood.pow {c : ι → Matrix (Fin 2) (Fin 2) (W p s R)}
    (hf : TargetGood ε D c f) (n : ℕ) :
    TargetGood ε (n*D) c (f ^ n) :=
  ⟨hf.1.pow n, fun i => by rw [map_pow]; exact (hf.2 i).pow n⟩
end Powers
theorem target_of_aux_bad (aux : AuxBound) (bad : Zero.BadBound) :
    TargetLemma := by
  intro s T₀ _ ε ι _ hs hs' hT₀ hε hε' hbudget
  filter_upwards [bad s T₀] with p hp
  intro _ K _ _ _ c hc
  let P := (p:ℝ)^(s-1)
  let D : ℝ := T₀ * P
  obtain ⟨f₀, hne, hd, hstrong⟩ :=
    aux (show D = _ from rfl) hs hs' hT₀ hε hε' c
  obtain ⟨n, hn⟩ := exists_slice p hne
  let f := slice p n f₀
  have hd' : Deg (wt p) D f := deg_extract hd.deg _ _ _
  have hf i : WithLoss p ε D 0 (pull (c i) f) := by
    rw [pull_slice]
    exact loss_slice (start_loss (hstrong i)) n
  obtain ⟨S, hcard, hS⟩ := hp (affine p f) hn (deg_affine hd')
  refine ⟨S, hcard, ?_⟩
  intro x y hy hxy
  obtain ⟨v, hv⟩ := ((W.isUnit_iff y).mpr hy.isUnit).exists_left_inv
  let z : Unit → W p s K := fun _ => v*x
  have hr : x.slot 0 / y.slot 0 = (z ()).slot 0 := by
    rw [div_eq_iff hy, ← W.base_apply, ← W.base_apply, ← W.base_apply, ← map_mul]
    dsimp only [z]
    rw [mul_right_comm, hv, one_mul]
  have hnot : ¬ Low (wt p) P (shift z (affine p f)) := by
    intro h
    apply hxy
    rw [hr]
    exact hS z h
  simp only [Low, OnSupp, mem_support_iff, not_forall, not_le] at hnot
  obtain ⟨m, hm, hw⟩ := hnot
  let f₁ := scaledDiff v m f
  have htarget : waeval ![x,y] f₁ ≠ 0 := by
    rw [waeval_scaledDiff _ _ _ hv]
    exact hm
  have hgood : TargetGood ε D c f₁ := by
    refine ⟨deg_extract hd' _ _ _, fun i =>
      end_loss (loss_pull_scaledDiff (hc i) (hf i) v m) (Witt.weight_nonneg (wt_nonneg p) m) ?_⟩
    unfold D
    rw [← mul_assoc ε]
    exact mul_le_mul hbudget hw.le (Witt.weight_nonneg (wt_nonneg p) m) (by positivity)
  rintro T ⟨k, rfl⟩
  refine ⟨f₁ ^ k, ?_, ?_⟩
  · rw [mul_comm T₀, Nat.cast_mul, mul_assoc]
    exact hgood.pow k
  · rw [map_pow]
    exact pow_ne_zero k htarget
end OAI.NumberTheory.ABC.Vanishing
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Translate ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]
section
variable (p)
public def invSupport (f : WP σ s R) : Finset (σ × Fin s →₀ ℕ) :=
  (sumAlgEquiv R _ _ (coadd p f)).support
variable {p} in
@[simp] theorem mem_invSupport_iff {m : σ × Fin s →₀ ℕ} {f : WP σ s R} :
    m ∈ invSupport p f ↔ invDeriv p m f ≠ 0 := mem_support_iff
theorem invDeriv_apply (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m f = coeff m (sumAlgEquiv R _ _ (coadd p f)) := rfl
theorem invDeriv_mul [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (f g : WP σ s R) :
    invDeriv p m (f * g) =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m, invDeriv p i.1 f * invDeriv p i.2 g := by
  rw [invDeriv_apply, map_mul, map_mul, coeff_mul_apply]; rfl
theorem coeff_invDeriv (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff (n.sumElim m) (coadd p f) :=
  coeff_coeff_sumAlgEquiv n m _
theorem swap_coadd (f : WP σ s R) :
    rename Sum.swap (coadd p f) = coadd p f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, add_comm]
  congr 1 <;> exact W.ext fun _ => by simp
theorem coeff_invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    coeff m (invDeriv p n f) = coeff n (invDeriv p m f) := by
  rw [invDeriv_apply, invDeriv_apply, ← coeff_coeff_commAlgEquiv,
    commAlgEquiv_sumAlgEquiv, swap_coadd]
theorem map_coadd (g : R →+* A) (f : WP σ s R) :
    map g (coadd p f) = coadd p (map g f) := by
  rw [coadd, coadd, map_waeval]
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> exact W.ext fun _ => by simp
theorem map_invDeriv (g : R →+* A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    map g (invDeriv p m f) = invDeriv p m (map g f) := by
  ext i
  change coeff i (map g (invDeriv p m f)) = coeff i (invDeriv p m (map g f))
  rw [coeff_map_apply, coeff_invDeriv, coeff_invDeriv, ← map_coadd, coeff_map_apply]
theorem invDeriv_C [DecidableEq σ] (m : σ × Fin s →₀ ℕ) (r : R) :
    invDeriv p m (C r) = if 0 = m then C r else 0 := by
  simp [invDeriv_apply, coadd, coeff_C]
end
section Evaluation
variable [Algebra R A]
theorem aeval_coadd (x y : σ → W p s A) (f : WP σ s R) :
    aeval (Sum.elim (fun i => (y i.1).slot i.2) (fun i => (x i.1).slot i.2)) (coadd p f) =
      waeval (x + y) f := by
  rw [coadd, algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add, Pi.add_apply]
  congr 1 <;> exact W.ext fun _ => by simp
theorem waeval_add (x y : σ → W p s A) (f : WP σ s R) :
    waeval (x + y) f =
      ∑ m ∈ invSupport p f, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [← aeval_coadd, aeval_eq_eval₂Hom, ← eval₂Hom_sumAlgEquiv]
  simp only [waeval_monomial, map_one, one_mul]
  exact eval₂_eq ..
theorem waeval_add_of_subset (x y : σ → W p s A) (f : WP σ s R)
    {t : Finset (σ × Fin s →₀ ℕ)} (h : invSupport p f ⊆ t) :
    waeval (x + y) f =
      ∑ m ∈ t, waeval x (invDeriv p m f) * waeval y (monomial m (1 : R)) := by
  rw [waeval_add]
  refine Finset.sum_subset h fun m _ hm => ?_
  simp only [mem_invSupport_iff, not_not] at hm
  rw [hm, map_zero, zero_mul]
theorem waeval_invDeriv_self (x : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) = coeff m (shift x f) := by
  classical
  have h (g : WP σ s R) :
      waeval (fun i => W.map (C (σ := σ × Fin s)) (x i)) g = C (waeval x g) :=
    (algHom_waeval (Algebra.ofId ..) x g).symm
  rw [shift, show (fun i => W.map C (x i) + wx i) = (fun i => W.map C (x i)) + wx
    from funext fun i => by rw [Pi.add_apply]]
  rw [waeval_add_of_subset _ _ _ (Finset.subset_insert m _), coeff_sum_apply]
  simp [h]
theorem waeval_invDeriv (x : σ → W p s A) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    waeval x (invDeriv p m f) =
      coeff m (waeval (fun i => W.map C (x i) + wx i) f) := by
  have h := waeval_invDeriv_self x m (map (algebraMap R A) f)
  rwa [← map_invDeriv, waeval, aeval_map_algebraMap, shift,
    waeval, aeval_map_algebraMap] at h
theorem algHom_invDeriv (p : ℕ) [Fact p.Prime] (g : WP σ s R →ₐ[R] A)
    (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    g (invDeriv p m f) =
      coeff m (waeval (p := p) (fun i => W.map C (W.map g (wx i)) + wx i) f) := by
  rw [algHom_eq_waeval p, waeval_invDeriv]
end Evaluation
variable (p)
@[simp] theorem constantCoeff_invDeriv (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    constantCoeff (invDeriv p m f) = coeff m f := by
  simpa using waeval_invDeriv_self (p := p) 0 m f
@[simp] theorem invDeriv_zero (f : WP σ s R) : invDeriv p 0 f = f := by
  ext i
  exact (coeff_invDeriv_comm p i 0 f).trans (constantCoeff_invDeriv p i f)
variable {p} in
theorem shift_invDeriv (z : σ → W p s R) (m : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    shift z (invDeriv p m f) = invDeriv p m (shift z f) := by
  rw [← waeval_wx (p := p) (invDeriv _ _ (shift z f)), waeval_invDeriv, waeval_shift,
    algHom_invDeriv]
  simp only [map_shift_wx, map_add, add_assoc]
  rfl
theorem invDeriv_comm (m n : σ × Fin s →₀ ℕ) (f : WP σ s R) :
    invDeriv p m (invDeriv p n f) = invDeriv p n (invDeriv p m f) := by
  let A := WP σ s R
  have h : waeval (wx (R := R) (p := p)) (invDeriv p m (invDeriv p n (map (algebraMap R A) f))) =
      waeval (wx (R := R) (p := p)) (invDeriv p n (invDeriv p m (map (algebraMap R A) f))) := by
    rw [waeval_invDeriv_self, waeval_invDeriv_self, shift_invDeriv, shift_invDeriv,
      coeff_invDeriv_comm]
  simpa only [← map_invDeriv, waeval, aeval_map_algebraMap, slot_wx, Prod.mk.eta,
    aeval_X_left_apply] using h
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Zero.Root ===
section
section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial
variable {σ K : Type*} [Fintype σ] [Field K]
theorem root_of_pderiv (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (f : (MvPolynomial σ K)) (h : ∀ i : σ, pderiv i f = 0) :
    ∃ g : (MvPolynomial σ K), g ^ p = f := by
  apply RingHom.mem_range (f := frobenius (MvPolynomial σ K) p) |>.mp
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have dvd (i : σ) : p ∣ m i := by
    by_cases rz : m i = 0
    · rw [rz]; exact dvd_zero p
    have t := congrArg (fun q => MvPolynomial.coeff (m - Finsupp.single i 1) q) (h i)
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel rz,
      coeff_zero, ← Nat.cast_add_one]
      at t
    have val : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [val] at t
    exact (CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp t).resolve_left (mem_support_iff.mp hm))
  choose u hu using dvd
  let n := Finsupp.equivFunOnFinite.symm u
  have he : p • n = m := by
    ext i
    simpa [n] using (hu i).symm
  obtain ⟨c, hc⟩ := (frobeniusEquiv K p).surjective (f.coeff m)
  change c ^ p = _ at hc
  exact RingHom.mem_range.mpr ⟨monomial n c, by rw [frobenius_def, monomial_pow, he, hc]⟩
theorem root_of_frame [DecidableEq σ]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (D : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (hD : ∀ i j, constantCoeff (D i (X j)) = if i = j then 1 else 0)
    (f : (MvPolynomial σ K)) (h : ∀ i : σ, D i f = 0) :
    ∃ g : (MvPolynomial σ K), g ^ p = f := by
  apply root_of_pderiv
  let M := Matrix.of (fun i j => D i (X j))
  have hn : M.det ≠ 0 := by
    have e : constantCoeff.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hD i j
    apply mt (congrArg constantCoeff)
    rw [map_zero, RingHom.map_det, e, Matrix.det_one]
    exact one_ne_zero
  intro i
  let L := ∑ j, M.adjugate i j • D j
  have hap (g : (MvPolynomial σ K)) : L g = ∑ j, M.adjugate i j * D j g := by
    dsimp [L]
    induction Finset.univ (α := σ) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih => rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
        Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
  have he : L = M.det • pderiv i := by
    apply derivation_ext
    intro j
    rw [hap]
    change (M.adjugate * M) i j = _
    rw [M.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, Derivation.smul_apply,
      pderiv_X, Pi.single_apply]
    simp [eq_comm]
  have hz : L f = 0 := by simp [hap, h]
  rw [he, Derivation.smul_apply, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn
end OAI.NumberTheory.ABC.Zero
end

-- === MOD: OAI.NumberTheory.ABC.Zero.Difference ===
section
section
namespace OAI.NumberTheory.ABC.Zero
open Polynomial fwdDiff
variable {A M R : Type*} [AddCommMonoid M] [CommRing R]
theorem iterate_diff_p (p : ℕ) [Fact p.Prime] [CharP R p] (h : M)
    (f : M → R) (x : M) :
    (Δ_[h])^[p] f x = f (x + p • h) - f x := by
  have hp : p.Prime := Fact.out
  rw [shift_eq_sum_fwdDiff_iter h f, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp
  · intro k hk hk'
    rw [nsmul_eq_mul,
      (CharP.cast_eq_zero_iff R p _).mpr
        (hp.dvd_choose_self hk' (Finset.mem_range.mp hk)),
      zero_mul]
  · intro bad; exact (bad (Finset.mem_range.mpr hp.pos)).elim
theorem iterate_diff_coeff (F : A → M → R[X]) (h : M) (D : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (x : M) (n : ℕ) (f : A) (m : ℕ) (hm : m ≤ n) :
    ((Δ_[h])^[n] (F f) x).coeff m =
      if m = n then (F ((D 1)^[n] f) x).coeff 0 else 0 := by
  induction n generalizing f m with
  | zero =>
    have : m = 0 := Nat.eq_zero_of_le_zero hm
    simp [this]
  | succ n ih =>
    obtain ⟨S, h0, h1, hS⟩ := step f
    have e : Δ_[h] (F f) = ∑ j ∈ S, (X ^ j : R[X]) • F (D j f) := by
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hS y
    rw [Function.iterate_succ_apply, e, fwdDiff_iter_finsetSum, Finset.sum_apply,
      finsetSum_coeff]
    simp only [fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, coeff_X_pow_mul']
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · split_ifs with a b
      · subst m
        rw [ih _ _ (by omega), if_pos (by omega), Function.iterate_succ_apply]
      · rw [ih _ _ (by omega), if_neg (by omega)]
      · omega
      · rfl
    · intro j hj jne
      have : j ≠ 0 := by rintro rfl; exact h0 hj
      split
      · rw [ih _ _ (by omega), if_neg (by omega)]
      · rfl
theorem iterate_infinitesimal (p : ℕ) [Fact p.Prime] [CharP R p]
    (F : A → M → R[X]) (h : M) (D E : ℕ → A → A)
    (step : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + h) - F f x = ∑ j ∈ S, X ^ j * F (D j f) x)
    (step' : ∀ f, ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧
      ∀ x, F f (x + p • h) - F f x = ∑ j ∈ S, (X ^ p) ^ j * F (E j f) x)
    (x : M) (f : A) :
    (F ((D 1)^[p] f) x).coeff 0 = (F (E 1 f) x).coeff 0 := by
  obtain ⟨S, h0, h1, hS⟩ := step' f
  have aux := iterate_diff_coeff F h D step x p f p le_rfl
  rw [if_pos rfl, iterate_diff_p, hS, finsetSum_coeff] at aux
  rw [← aux, Finset.sum_eq_single_of_mem 1 h1]
  · rw [pow_one, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
  · intro j hj jne
    have : j ≠ 0 := by rintro rfl; exact h0 hj
    have hp := (Fact.out (p := p.Prime)).pos
    have : p < p * j := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) hp
    rw [← pow_mul, coeff_X_pow_mul', if_neg this.not_ge]
end OAI.NumberTheory.ABC.Zero
end

-- === MOD: OAI.NumberTheory.ABC.Zero.Tangent ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R A : Type*} [CommRing R] [CommRing A]
variable {p s : ℕ} [Fact p.Prime]
variable (p) in
public def D (i : σ) (k : Fin s) : Derivation R (WP σ s R) (WP σ s R) :=
  Derivation.mk' (invDeriv p (Finsupp.single (i, k) 1)) (by
    classical
    intro f g
    rw [invDeriv_mul, Finsupp.antidiagonal_single]
    rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
    simp [mul_comm])
variable (p) in
lemma D_apply (i : σ) (k : Fin s) (f : WP σ s R) :
    D p i k f = invDeriv p (Finsupp.single (i, k) 1) f := rfl
variable (p) in
lemma commute_D (i j : σ) (k l : Fin s) :
    Function.Commute (D (R := R) p i k) (D p j l) :=
  fun f => invDeriv_comm p _ _ f
section
variable [DecidableEq σ]
private def pulse (i : σ × Fin s) (a : A) (j : σ) : W p s A :=
  W.mk fun k => if (j, k) = i then a else 0
omit [Fact p.Prime] in
private lemma slot_pulse (i j : σ × Fin s) (a : A) :
    (pulse (p := p) i a j.1).slot j.2 = if j = i then a else 0 := rfl
private lemma pulse_p [CharP A p] (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) (a : A) :
    p • pulse (p := p) (i, k) a = pulse (i, l) (a ^ p) := by
  funext j; apply W.ext; intro m
  rw [Pi.smul_apply, nsmul_eq_mul, W.slot_p_mul]
  simp only [pulse, Prod.mk.injEq, ite_pow, zero_pow (Fact.out (p := p.Prime)).ne_zero]
  by_cases e : j = i
  · subst j
    simp only [Fin.ext_iff, true_and]
    split_ifs <;> first | rfl | omega
  · simp [e]
private lemma pulse_step [Algebra R A] (i : σ × Fin s) (a : A) (f : WP σ s R) :
    ∃ S : Finset ℕ, 0 ∉ S ∧ 1 ∈ S ∧ ∀ x : σ → W p s A,
      waeval (x + pulse i a) f - waeval x f =
        ∑ j ∈ S, a ^ j * waeval x (invDeriv p (Finsupp.single i j) f) := by
  let t := insert 0 (insert (Finsupp.single i 1) (invSupport p f))
  let u := t.preimage (Finsupp.single i) (Finsupp.single_injective i).injOn
  refine ⟨u.erase 0, by simp, by simp [u, t], fun x => ?_⟩
  rw [Finset.sum_erase_eq_sub (h := by simp [u, t]), pow_zero, one_mul,
    Finsupp.single_zero, invDeriv_zero]
  have h : invSupport p f ⊆ t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  rw [waeval_add_of_subset _ _ _ h]
  congr 1
  symm
  refine Finset.sum_of_injOn _ (Finsupp.single_injective i).injOn
    (fun _ hj => Finset.mem_preimage.mp hj) ?_ ?_
  · intro m hm hn
    have ne : Finsupp.single i (m i) ≠ m := by
      intro e
      exact hn ⟨_, Finset.mem_preimage.mpr (by rwa [e]), e⟩
    simp only [Ne, Finsupp.ext_iff, not_forall] at ne
    obtain ⟨j, hj⟩ := ne
    have ji : j ≠ i := by rintro rfl; simp at hj
    simp [ji.symm] at hj
    simp only [waeval_monomial, map_one, one_mul, slot_pulse]
    rw [Finsupp.prod, Finset.prod_eq_zero (i := j), mul_zero]
    · simpa using Ne.symm hj
    · simp [ji, Ne.symm hj]
  · intro j _
    simp [waeval_monomial, slot_pulse, mul_comm]
end
variable (p) [CharP R p]
theorem iterate_D (i : σ) (k l : Fin s) (hl : l.val = k.val + 1) :
    (D (R := R) p i k)^[p] = D p i l := by
  classical
  let A := WP σ s R
  let x (j : σ) : W p s (Polynomial A) := W.map Polynomial.C (wx j)
  have hx (f : A) : waeval x f = Polynomial.C f :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom R A (Polynomial A)) f).symm
  let op (n : Fin s) (j : ℕ) : A → A := invDeriv p (Finsupp.single (i, n) j)
  funext f
  have h := iterate_infinitesimal p (fun (g : A) (z : σ → W p s (Polynomial A)) => waeval z g)
    (pulse (i, k) Polynomial.X) (op k) (op l)
    (pulse_step _ _) (by rw [pulse_p i k l hl]; exact pulse_step _ _) x f
  rw [hx, hx, Polynomial.coeff_C_zero, Polynomial.coeff_C_zero] at h
  exact h
variable [NeZero s]
theorem iterate_D_base (i : σ) (k : Fin s) :
    (D (R := R) p i 0)^[p ^ k.val] = D p i k := by
  obtain (_ | s) := s
  · exact Fin.elim0 k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, pow_succ, Function.iterate_mul, ih]
    exact iterate_D _ _ _ _ rfl
theorem root_of_D [Fintype σ] {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : WP σ s K) (h : ∀ i, D p i 0 f = 0) :
    ∃ g : WP σ s K, g ^ p = f := by
  classical
  refine root_of_frame p (fun i => D p i.1 i.2) ?_ f ?_
  · intro i j
    simp [D_apply, coeff_X, eq_comm, Finsupp.single_eq_single_iff]
  · rintro ⟨i, k⟩
    rw [← iterate_D_base p i k]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero k.val (Fact.out (p := p.Prime)).ne_zero)
    rw [hn, Function.iterate_succ_apply, h]
    exact Function.iterate_fixed (map_zero _) _
end OAI.NumberTheory.ABC.Zero
end

-- === MOD: OAI.NumberTheory.ABC.Witt.TranslateBounds ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
variable {f g : WP σ s R} {d : ℝ}
omit [Fact p.Prime] in
private theorem scaledWt_one_tb : scaledWt (σ := σ) (s := s) p 1 = wt p := by
  funext i; simp [scaledWt]
section
variable {v : σ → ℝ}
private theorem coadd_aux (i : σ) :
    WHomog (Sum.elim (scaledWt p v) (scaledWt p v)) (v i)
      (W.map (rename Sum.inr) (wx (p := p) (s := s) (R := R) i) +
        W.map (rename Sum.inl) (wx i)) := by
  apply WHomog.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Homog.X rfl
theorem Deg.coadd_scaled (hf : Deg (scaledWt p v) d f) :
    Deg (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).deg
theorem Low.coadd_scaled (hf : Low (scaledWt p v) d f) :
    Low (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low
theorem High.coadd_scaled (hf : High (scaledWt p v) d f) :
    High (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low
theorem Homog.coadd_scaled (hf : Homog (scaledWt p v) d f) :
    Homog (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => coadd_aux i
theorem Deg.invDeriv_scaled (hf : Deg (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem Low.invDeriv_scaled (hf : Low (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Low (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem High.invDeriv_scaled (hf : High (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    High (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
theorem Homog.invDeriv_scaled (hf : Homog (scaledWt p v) d f) (m : σ × Fin s →₀ ℕ) :
    Homog (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
end
protected theorem Deg.invDeriv (hf : Deg (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Low.invDeriv (hf : Low (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Low (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem High.invDeriv (hf : High (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    High (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Homog.invDeriv (hf : Homog (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Homog (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_tb] at hf ⊢
  exact hf.invDeriv_scaled m
protected theorem Jet.invDeriv {z : σ → W p s R} (h : Jet z d f g)
    (m : σ × Fin s →₀ ℕ) :
    Jet z (d - Finsupp.weight (wt p) m) (invDeriv p m f) (invDeriv p m g) := by
  rw [Jet, ← map_sub, shift_invDeriv]
  exact High.invDeriv h m
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Determinant ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ ι R : Type*} [CommRing R] {p s : ℕ}
variable {w : σ → ℝ} {f : MvPolynomial σ R} {d : ℝ}
section
variable [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ R)} {c : ι → ℝ}
theorem Deg.det (h : ∀ i j, Deg w (c j) (M i j)) : Deg w (∑ j, c j) M.det := by
  rw [Matrix.det_apply]
  exact Deg.sum fun _ _ => (Deg.prod (fun _ _ => h _ _)).smul _
theorem Low.det (h : ∀ i j, Low w (c j) (M i j)) : Low w (∑ j, c j) M.det := by
  rw [Matrix.det_apply]
  exact Low.sum fun _ _ => (Low.prod (fun _ _ => h _ _)).smul _
theorem Low.det_col (hw : ∀ i, 0 ≤ w i) (j : ι) (h : ∀ i, Low w d (M i j)) :
    Low w d M.det := by
  rw [show d = ∑ k : ι, if k = j then d else 0 by simp]
  apply Low.det
  intro i k
  split
  · subst k; exact h i
  · exact Low.any hw
end
section
variable [Fact p.Prime] [CharP R p] [IsDomain R]
theorem smul_mem_support_frobenius {m : σ →₀ ℕ} :
    p • m ∈ (f ^ p).support ↔ m ∈ f.support := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  rw [← map_frobenius_expand, mem_support_iff, coeff_map,
    coeff_expand_smul _ hp, frobenius_def, pow_ne_zero_iff hp, mem_support_iff]
theorem Deg.of_frobenius (hf : Deg w (p * d) (f ^ p)) : Deg w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)
theorem Low.of_frobenius (hf : Low w (p * d) (f ^ p)) : Low w d f := by
  intro m hm
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul, nsmul_eq_mul, mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)
end
theorem Deg.le_of_mem_vars (hw : ∀ i, 0 ≤ w i) (hf : Deg w d f)
    {i : σ} (hi : i ∈ f.vars) : w i ≤ d := by
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support _).mp hi
  rw [← one_smul ℕ (w i)]
  exact le_trans (nsmul_le_nsmul_left (hw i)
    (show 1 ≤ m i from Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)))
    ((Witt.nsmul_le_weight hw m i).trans (hf m hm))
theorem Deg.exists_base [NeZero s] [Fact p.Prime] {f : WP σ s R}
    (hf : Deg (wt p) d f) (hd : d < p) :
    ∃ g : MvPolynomial σ R, MvPolynomial.rename (fun i => (i, 0)) g = f ∧ Deg 1 d g := by
  have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have he (i : σ × Fin s) : 1 ≤ wt p i := one_le_pow₀ hp
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i, 0))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i, k⟩ hik
      by_cases hk : k = 0
      · exact ⟨i, by rw [hk]⟩
      · have h : 1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have le := hf.le_of_mem_vars (fun j => zero_le_one.trans (he j)) hik
        exact ((le.trans_lt hd).not_ge
          ((pow_one _).symm.le.trans (pow_le_pow_right₀ hp h))).elim)
  refine ⟨g, rfl, ?_⟩
  have h := hf.rename (v := 1) (j := Prod.fst) he
  rw [rename_rename, show Prod.fst ∘ (fun i => (i, (0 : Fin s))) = id from rfl, rename_id] at h
  exact h
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Zero.Wronskian ===
section
section
namespace OAI.NumberTheory.ABC.Zero
open Matrix
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
theorem wronskian_kernel [IsDomain S] (D : Derivation R S S) {n : ℕ}
    (v : ℕ → Fin n → S) (hv : ∀ i j, D (v i j) = v (i + 1) j)
    (hzero : (Matrix.of (fun i : Fin n => v i.val)).det = 0) :
    ∃ x : Fin n → S, x ≠ 0 ∧ ∀ i : ℕ, v i ⬝ᵥ x = 0 := by
  classical
  let M := Matrix.of (fun i : Fin n => v i.val)
  obtain ⟨y, hy, hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => y i ≠ 0))
    Fin.val (by simpa [Function.ne_iff, Finset.Nonempty] using hy)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
  let ann (x : Fin n → S) := ∀ i : ℕ, i ≤ k.val → v i ⬝ᵥ x = 0
  have dep (x : Fin n → S) (h : ∀ i : ℕ, i < k.val → v i ⬝ᵥ x = 0) : ann x := by
    have t : y ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_mulVec, hyM, zero_dotProduct]
    change ∑ i : Fin n, y i * (v i.val ⬝ᵥ x) = 0 at t
    rw [Finset.sum_eq_single k] at t
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact (mul_eq_zero.mp t).resolve_left hk
      · exact h i lt
    · intro i _ hi
      by_cases hz : y i = 0
      · rw [hz, zero_mul]
      · rw [h i.val (lt_of_le_of_ne (hmax i hz) (by omega)), mul_zero]
    · simp
  have leib (i : ℕ) (x : Fin n → S) :
      D (v i ⬝ᵥ x) = v i ⬝ᵥ (D ∘ x) + v (i + 1) ⬝ᵥ x := by
    simp only [dotProduct, map_sum, D.leibniz, smul_eq_mul, hv, Finset.sum_add_distrib,
      Function.comp_apply]
    simp [mul_comm]
  have stable (x : Fin n → S) (h : ann x) : ann (D ∘ x) := by
    apply dep
    intro i hi
    have e := leib i x
    rwa [h i hi.le, map_zero, h (i + 1) hi, add_zero, eq_comm] at e
  have all (i : ℕ) (x : Fin n → S) (h : ann x) : v i ⬝ᵥ x = 0 := by
    induction i generalizing x with
    | zero => exact h 0 (Nat.zero_le _)
    | succ i ih =>
      have e := leib i x
      rwa [ih x h, map_zero, ih _ (stable x h), zero_add, eq_comm] at e
  obtain ⟨x, hx, hxM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  exact ⟨x, hx, fun i => all i x (fun j hj => congrFun hxM ⟨j, lt_of_le_of_lt hj k.isLt⟩)⟩
theorem killed_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Derivation R S S) (M : Matrix ι ι S) (h : ∀ i j, D (M i j) = 0) :
    D M.det = 0 := by
  have : M.map D = 0 := by ext i j; exact h i j
  rw [OAI.LinearAlgebra.Determinant.jacobi, this, mul_zero, trace_zero]
theorem wronskian_kill [IsDomain S] (D Q : Derivation R S S) (p : ℕ)
    (hD : D^[p] = (Q : S → S)) (f : S) (d : ℕ)
    (hd : Q^[d] f ≠ 0) (hkill : ∀ j : ℕ, d < j → Q^[j] f = 0) :
    let w := (Matrix.of (fun i j : Fin (d + 1) => D^[i.val] (Q^[j.val] f))).det
    w ≠ 0 ∧ Q w = 0 := by
  let v (i : ℕ) (j : Fin (d + 1)) := D^[i] (Q^[j.val] f)
  let M := Matrix.of (fun i : Fin (d + 1) => v i.val)
  change M.det ≠ 0 ∧ Q M.det = 0
  constructor
  · intro h
    obtain ⟨x, hx, hann⟩ := wronskian_kernel D v
      (fun i j => (Function.iterate_succ_apply' _ i _).symm) h
    apply hx
    ext i
    change x i = 0
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      specialize hann (p * (d - i.val))
      simp only [dotProduct, v, Function.iterate_mul, hD, ← Function.iterate_add_apply] at hann
      rw [Finset.sum_eq_single i] at hann
      · rw [show d - i.val + i.val = d by omega] at hann
        exact (mul_eq_zero.mp hann).resolve_left hd
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with lt | lt
        · rw [ih j lt, mul_zero]
        · rw [hkill _ (by omega), zero_mul]
      · simp
  · rw [OAI.LinearAlgebra.Determinant.jacobi]
    change ∑ j, (M.adjugate *ᵥ fun i => Q (M i j)) j = 0
    have step (i j) : Q (M i j) = D^[i.val] (Q^[j.val + 1] f) := by
      rw [Function.iterate_succ_apply']
      have : Function.Commute Q (D^[i.val]) := by
        rw [← hD]
        exact (Function.Commute.refl _).iterate_iterate _ _
      exact this _
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← cramer_eq_adjugate_mulVec, cramer_apply]
    by_cases h : j.val < d
    · let k : Fin (d + 1) := ⟨j.val + 1, by omega⟩
      have ne : j ≠ k := by simp [k, Fin.ext_iff]
      refine Matrix.det_zero_of_column_eq ne (fun i => ?_)
      rw [updateCol_self, step, updateCol_apply, if_neg ne.symm]
      rfl
    · refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
      rw [updateCol_self, step, hkill _ (by omega)]
      exact Function.iterate_fixed (map_zero D) _
end OAI.NumberTheory.ABC.Zero
end

-- === MOD: OAI.NumberTheory.ABC.Zero.Eliminate ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt
variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {S : Set (σ → W p s K)} {f : WP σ s K} {d r : ℝ}
public structure Good (S : Set (σ → W p s K)) (d r : ℝ) (f : WP σ s K) : Prop where
  ne : f ≠ 0
  deg : Deg (wt p) d f
  low : ∀ z ∈ S, Low (wt p) r (shift z f)
theorem Good.mono (hf : Good S d r f) {d' r' : ℝ} (hd : d ≤ d') (hr : r' ≤ r) :
    Good S d' r' f :=
  ⟨hf.ne, hf.deg.mono hd, fun z hz => (hf.low z hz).mono hr⟩
theorem Good.pow (hf : Good S d r f) (n : ℕ) : Good S (n * d) (n * r) (f ^ n) :=
  ⟨pow_ne_zero _ hf.ne, hf.deg.pow n, by
    intro z hz; rw [map_pow]; exact (hf.low z hz).pow n⟩
theorem Good.root [CharP K p] (hf : Good S (p * d) (p * r) (f ^ p)) :
    Good S d r f := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  refine ⟨(pow_ne_zero_iff hp).mp hf.ne, hf.deg.of_frobenius, fun z hz => ?_⟩
  have h := hf.low z hz
  rw [map_pow] at h
  exact h.of_frobenius
section
variable (i : σ) (k : Fin s)
private theorem degD (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) (d - n * ((p : ℝ) ^ Fin.val (k : Fin s))) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)
private theorem degD' (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) d ((D p i k)^[n] f) :=
  (degD i k hf n).mono (sub_le_self _ (by positivity))
private theorem lowD {z : σ → W p s K} (hf : Low (wt p) r (shift z f)) (n : ℕ) :
    Low (wt p) (r - n * ((p : ℝ) ^ Fin.val (k : Fin s))) (shift z ((D p i k)^[n] f)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply, shift_invDeriv]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)
private theorem preserve {j : σ} {l : Fin s} (hf : D p j l f = 0) (n : ℕ) :
    D p j l ((D p i k)^[n] f) = 0 := by
  rw [(commute_D p j i l k).iterate_right n f, hf]
  exact Function.iterate_fixed (map_zero _) _
private theorem lastD (hf : f ≠ 0) {a : ℕ} (ha : (D p i k)^[a] f = 0) :
    ∃ n < a, (D p i k)^[n] f ≠ 0 ∧ ∀ m > n, (D p i k)^[m] f = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz : (D p i k)^[a] f = 0
    · obtain ⟨n, hn, h⟩ := ih hz
      exact ⟨n, by omega, h⟩
    refine ⟨a, by omega, hz, ?_⟩
    intro m hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (map_zero _) _
private theorem vanishD {a : ℕ} (hf : Deg (wt p) (a * ((p : ℝ) ^ Fin.val (k : Fin s))) f) :
    (D p i k)^[a + 1] f = 0 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (degD i k hf (a + 1))
  rw [sub_neg]
  gcongr
  simp
end
variable [CharP K p] {k l : Fin s} {a : ℕ}
theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) r f) :
    ∃ g, Good S (jump a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r - a * ((p : ℝ) ^ Fin.val (l : Fin s))) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf.ne (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, ⟨hne', ?_, ?_⟩, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * ((p : ℝ) ^ Fin.val (k : Fin s))) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    refine (Deg.det (c := fun _ => _) hM).mono ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro z hz
    rw [AlgHom.map_det]
    refine Low.det_col (wt_nonneg p) 0 (fun x => (lowD i l (hf.low z hz) x.val).mono ?_)
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)
theorem double_le_jump (a : ℕ) : a + a ≤ jump a := by
  cases a with
  | zero => simp [jump]
  | succ a =>
    rw [jump, ← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)
private theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) r f) (t : Finset σ) :
    ∃ g, Good S (jump^[t.card] a * ((p : ℝ) ^ Fin.val (k : Fin s))) (r - jump^[t.card] a * ((p : ℝ) ^ Fin.val (l : Fin s))) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, hkill⟩ := ih
    obtain ⟨q, hq, hqi, hpres⟩ := eliminate hkl i hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)
theorem double_iterate_le_rise (n a : ℕ) : 2 * jump^[n] a ≤ rise n a :=
  Nat.mul_le_mul_right _ (by omega)
theorem eliminate_all [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) ((p : ℝ) ^ Fin.val (k : Fin s)) f) :
    ∃ g, Good S (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val (k : Fin s))) (((Fintype.card σ) + 1 : ℝ) * ((p : ℝ) ^ Fin.val (k : Fin s))) g ∧
      ∀ i, D p i k g = 0 := by
  obtain ⟨q, hq, hkill⟩ := eliminate_set hkl hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_, (hq.pow (2 * ((Fintype.card σ) + 1))).mono ?_ ?_, ?_⟩
  · simp [rise, mul_assoc]
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one, mul_comm 2, mul_assoc]
    gcongr
    rw [mul_sub, two_mul (((p : ℝ) ^ Fin.val (k : Fin s))), le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc, hkl, pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise (Fintype.card σ) a).trans ha
  · intro i
    rw [Derivation.leibniz_pow, hkill i (Finset.mem_univ i), smul_zero, smul_zero]
variable [NeZero s]
theorem kill_base (hf : Good S d r f) (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, Good S d (r - t.card * ((p : ℝ) ^ Fin.val (k : Fin s))) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg.ne he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, ⟨hne, degD' i 0 hg.deg _, ?_⟩,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · intro z hz
      refine (lowD i 0 (hg.low z hz) n).mono ?_
      rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one,
        add_mul, one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n
theorem descend [PerfectRing K p] [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise (Fintype.card σ) a ≤ p) (hf : Good S (a * ((p : ℝ) ^ Fin.val (k : Fin s))) ((p : ℝ) ^ Fin.val (k : Fin s)) f) :
    ∃ g, Good S (rise (Fintype.card σ) a * ((p : ℝ) ^ Fin.val (l : Fin s))) ((p : ℝ) ^ Fin.val (l : Fin s)) g := by
  obtain ⟨q, hq, hkill⟩ := eliminate_all hkl ha hf
  obtain ⟨u, hu, _, hbase⟩ := kill_base hq hkill Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ, add_mul, add_sub_cancel_left, one_mul, hkl,
    pow_succ', mul_left_comm] at hu
  exact ⟨g, hu.root⟩
end OAI.NumberTheory.ABC.Zero
end

-- === MOD: OAI.NumberTheory.ABC.Zero.Main ===
section
section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
variable {σ K : Type*} [Fintype σ] [Field K]
variable {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]
private theorem le_jump_iter (n a : ℕ) : a ≤ jump^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))
theorem le_rise_iter (b n a : ℕ) : a ≤ (rise b)^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans (le_trans (le_jump_iter b _) (le_trans ?_ (double_iterate_le_rise ..)))
    omega
theorem project {S : Set (σ → W p s K)} {f : WP σ s K}
    (k a : ℕ) (hk : k < s) (ha : (rise (Fintype.card σ))^[k] a < p)
    (hf : Good S (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧
      g.totalDegree ≤ (rise (Fintype.card σ))^[k] a ∧
      ∀ z ∈ S, eval (fun i => (z i).slot 0) g = 0 := by
  induction k generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    refine ⟨g, fun h => hf.ne (by rw [h, map_zero]), (deg_one_nat_iff _).mp hd, ?_⟩
    intro z hz
    have he := (hf.low z hz).constantCoeff_eq_zero zero_lt_one
    rw [constantCoeff_shift, waeval, aeval_rename] at he
    exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf
    exact ih _ (by omega) ha hq
theorem projection : Projection := by
  intro s _ σ _ A
  filter_upwards [eventually_gt_atTop ((rise (Fintype.card σ))^[s - 1] A)] with p hp
  intro _ K _ _ _ f hn hd
  exact project (S := {z | Low (wt p) _ (shift z f)}) (s - 1) A
    (Nat.sub_lt (NeZero.pos s) (by decide)) hp ⟨hn, hd, fun _ h => h⟩
private theorem rise_one (a : ℕ) : 8 * rise 1 a ≤ (8 * a) ^ 2 := by
  cases a with
  | zero => decide
  | succ n =>
    rw [rise, Function.iterate_one, jump]
    calc 8 * (2 * (1 + 1) * (((n + 1) + 1) * (n + 1)))
      _ ≤ 8 * (2 * (1 + 1) * (((n + 1) + (n + 1)) * (n + 1))) := by
        gcongr
        omega
      _ = _ := by ring
private theorem rise_iter_one (a k : ℕ) :
    8 * (rise 1)^[k] a ≤ (8 * a) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ 2, pow_mul]
    exact (rise_one _).trans (Nat.pow_le_pow_left ih _)
omit [Fintype σ] in
private theorem root_bound [Unique σ] (f : MvPolynomial σ K) (hn : f ≠ 0) :
    ∃ T : Finset K, T.card ≤ f.totalDegree ∧
      ∀ x : σ → K, eval x f = 0 → x default ∈ T := by
  classical
  let g := uniqueAlgEquiv K σ f
  have h : g ≠ 0 := map_ne_zero_iff _ (uniqueAlgEquiv ..).injective |>.mpr hn
  refine ⟨g.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans ?_), ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_uniqueAlgEquiv]
    exact (Deg.total f).coeff_eq_zero (by simpa [Finsupp.weight_single])
  · intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h]
    exact (eval₂_uniqueAlgEquiv (φ := RingHom.id K) (a := x)).trans hx
theorem badBound : BadBound := by
  intro s _ A
  filter_upwards [projection s Unit A] with p hp
  intro _ K _ _ _ f hn hd
  obtain ⟨g, hg, dg, hz⟩ := hp f hn hd
  obtain ⟨T, hT, hroot⟩ := root_bound g hg
  refine ⟨T, hT.trans (dg.trans ?_), fun z h => hroot _ (hz z h)⟩
  simp only [Fintype.card_unit]
  apply le_trans _ (rise_iter_one A s)
  obtain (_ | s) := s
  · exact False.elim (NeZero.ne (0 : ℕ) rfl)
  rw [Function.iterate_succ_apply', Nat.add_sub_cancel]
  have h : ∀ a, a ≤ rise 1 a := fun a => le_rise_iter 1 1 a
  exact (h _).trans (by omega)
end OAI.NumberTheory.ABC.Zero
end

-- === MOD: OAI.NumberTheory.ABC.Residual.CutCost ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Residual
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} {ι R : Type*} [CommRing R] [Fact p.Prime] [NeZero s] [Fintype ι]
theorem deg_residual {e : ι → ℕ} {f : WP (Fin 2) s R}
    {w : Var ι × Fin s → ℝ} {d : ℝ}
    (hf : Deg w d (formal p e f)) (r : ℝ) (b : ι → ℕ) :
    Deg w (d - ∑ i, b i * w (Var.base i)) (residual p r e b f) :=
  (hf.keep _).divAxes _ _
theorem deg_residual_scaled {e : ι → ℕ} {f : WP (Fin 2) s R}
    {g : ι → ℝ} {c c' y d : ℝ}
    (hf : Deg (scaledWt p (Var.assign g c y)) d (formal p e f))
    (hc : c ≤ c') (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r - ∑ i, b i * g i)
      (residual p r e b f) := by
  have hd : Deg (incWt p) r (kept p r e f) := onSupp_keep _ _
  have h : Deg (scaledWt p (Var.assign g c' y)) (d + (c' - c) * r) (kept p r e f) := by
    rw [show scaledWt p (s := s) (Var.assign g c' y) =
      scaledWt p (Var.assign g c y) + (c' - c) • incWt p by
        funext ⟨v, j⟩
        cases v <;> simp [incWt, scaledWt, Var.assign]
        ring]
    exact (hf.keep _).add_weight (hd.scaled (sub_nonneg.mpr hc))
  simpa [residual, scaledWt, Var.base, Var.assign, wt] using h.divAxes Var.base b
end OAI.NumberTheory.ABC.Residual
end

-- === MOD: OAI.NumberTheory.ABC.Residual.Budget ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Residual
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count
variable {p s : ℕ} {R ι : Type*} [CommRing R] [Fintype ι]
  {e : ι → ℕ} {f : WP (Fin 2) s R} {D : ℝ}
theorem deg_cheaper {x y d : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ y)
    (hf : Deg (wt p) D f) (hf' : Low (xWt p) d f) :
    Deg (scaledWt p ![x, y]) (y * D - (y - x) * d) f := by
  rw [show scaledWt p (s := s) ![x, y] =
    y • wt p - (y - x) • xWt p by
      funext ⟨i, j⟩
      fin_cases i <;> simp [scaledWt, xWt]
      ring]
  exact (hf.scaled hy).sub_weight (hf'.scaled (sub_nonneg.mpr hx))
variable [Fact p.Prime]
theorem deg_formal {g : ι → ℝ} {x y : ℝ}
    (hf : Deg (scaledWt p ![x, y]) D f)
    (hg : ∑ i, e i * g i ≤ x) :
    Deg (scaledWt p (Var.assign g x y)) D (formal p e f) := by
  apply hf.waeval_scaled
  refine Fin.forall_fin_two.mpr ⟨?_, WDeg.wx_scaled⟩
  refine WDeg.add (WDeg.mono ?_ hg) WDeg.wx_scaled
  exact WDeg.prod fun i _ => WDeg.wx_scaled.pow _
theorem deg_formal_energy [CharP R p]
    (hf : Deg (energy p) D f) :
    Deg (energy p) D (formal p e f) := by
  apply hf.waeval_energy
  refine Fin.forall_fin_two.mpr ⟨?_, WEnergy.wx⟩
  refine WEnergy.add ?_ WEnergy.wx
  exact WEnergy.prod fun i _ => WEnergy.wx.pow _
variable [NeZero s]
theorem deg_residual_cheaper {g : ι → ℝ} {x y d c : ℝ}
    (hy : 0 ≤ y) (hx : x ≤ y) (hc : x ≤ c)
    (hf : Deg (wt p) D f) (hf' : Low (xWt p) d f)
    (hg : ∑ i, e i * g i ≤ x) (r : ℝ) (b : ι → ℕ) :
    Deg (scaledWt p (Var.assign g c y))
      (y * D - (y - x) * d + (c - x) * r - ∑ i, b i * g i)
      (residual p r e b f) :=
  deg_residual_scaled (deg_formal (deg_cheaper hy hx hf hf') hg) hc _ _
theorem deg_residual_energy [CharP R p]
    (hf : Deg (energy p) D f) (r : ℝ) (b : ι → ℕ) :
    Deg (energy p) D (residual p r e b f) := by
  simpa [Var.base, energy] using
    deg_residual (deg_formal_energy (e := e) hf) r b
end OAI.NumberTheory.ABC.Residual
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Expand ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {σ τ R : Type*} [CommRing R]
variable {w : σ → ℝ} {d : ℝ}
private theorem expandW_monomial_scaled
    (m : σ →₀ ℕ) (r : W p s R) :
    WHomog (scaledWt p w) (Finsupp.weight w m)
      (expandW (monomial m r)) := by
  rw [monomial_eq, map_mul, expandW_C, ← zero_add (Finsupp.weight w m)]
  apply WHomog.map_C.mul
  simp only [Finsupp.prod, map_prod, map_pow, expandW_X,
    Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  exact WHomog.prod fun i _ => WHomog.wx_scaled.pow _
section
variable {f : MvPolynomial σ (W p s R)}
theorem Deg.expandW_scaled (hf : Deg w d f) :
    WDeg (scaledWt p w) d (expandW f) := by
  rw [as_sum f, map_sum]
  exact WDeg.sum fun m hm => (expandW_monomial_scaled m _).deg.mono (hf _ hm)
theorem Low.expandW_scaled (hf : Low w d f) :
    WLow (scaledWt p w) d (expandW f) := by
  rw [as_sum f, map_sum]
  exact WLow.sum fun m hm => (expandW_monomial_scaled m _).low.mono (hf _ hm)
theorem Homog.expandW_scaled (hf : Homog w d f) :
    WHomog (scaledWt p w) d (expandW f) :=
  WHomog.of hf.deg.expandW_scaled hf.low.expandW_scaled
omit [Fact p.Prime] in
private theorem scaledWt_one : scaledWt p (σ := σ) (s := s) 1 = wt p := by
  funext; simp [scaledWt]
protected theorem Deg.expandW (hf : Deg 1 d f) :
    WDeg (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled
protected theorem Low.expandW (hf : Low 1 d f) :
    WLow (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled
protected theorem Homog.expandW (hf : Homog 1 d f) :
    WHomog (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled
end
protected theorem WEnergy.expandW [CharP R p] (f : MvPolynomial σ (W p s R)) :
    WEnergy (energy p) (expandW f) := by
  induction f using MvPolynomial.induction_on with
  | C => rw [expandW_C]; exact WEnergy.map_C
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf => rw [map_mul, expandW_X]; exact hf.mul WEnergy.wx
omit [Fact p.Prime] in
theorem Deg.to_energy [NeZero s] {f : WP σ s R} (hf : Deg (wt p) d f) :
    Deg (energy p) (((s : ℝ) - 1) * d) f := by
  have hs : 0 ≤ (s : ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (NeZero.one_le (n := s)))
  refine (hf.scaled hs).mono_weight fun i =>
    mul_le_mul_of_nonneg_right ?_ (wt_nonneg p i)
  rw [le_sub_iff_add_le]
  exact_mod_cast i.2.isLt
theorem WLow.expandW_shift_sub (f : MvPolynomial σ (W p s R))
    (z : σ → W p s R) :
    WLow (wt p) 1 (W.map (shift z) (expandW f) - W.map C (eval z f)) := by
  induction f using MvPolynomial.induction_on with
  | C =>
    rw [expandW_C, W.algHom_map_C, algebraMap_eq, eval_C, sub_self]
    exact WLow.zero
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
    exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul, expandW_X, map_mul, map_shift_wx, map_mul, eval_X, map_mul,
      mul_add, add_sub_right_comm, ← sub_mul]
    apply WLow.add
    · rw [← add_zero (1 : ℝ)]
      exact hf.mul WLow.map_C
    · rw [← zero_add (1 : ℝ)]
      exact (WLow.any (wt_nonneg p)).mul WLow.wx
theorem WLow.expandW_shift {f : MvPolynomial σ (W p s R)}
    {z : σ → W p s R} (h : eval z f = 0) :
    WLow (wt p) 1 (W.map (shift z) (expandW f)) := by
  simpa [h] using WLow.expandW_shift_sub f z
variable {z : σ → W p s R} {F : τ → MvPolynomial σ (W p s R)}
  {f g : WP τ s R}
theorem shift_waeval_centered (x : τ → W p s R)
    (z : σ → W p s R) (Y : τ → W p s (WP σ s R)) (f : WP τ s R) :
    shift z (waeval Y f) =
      waeval (fun i => W.map (shift z) (Y i) - W.map C (x i)) (shift x f) := by
  simp [waeval_shift, algHom_waeval]
theorem Low.waeval_expandW
    (h : Low (wt p) d (shift (fun i => eval z (F i)) f)) :
    Low (wt p) d (shift z (waeval (fun i => Witt.expandW (F i)) f)) := by
  rw [shift_waeval_centered (fun i => eval z (F i))]
  exact h.waeval_wt fun i => WLow.expandW_shift_sub (F i) z
protected theorem Jet.expandW
    (h : Jet (fun i => eval z (F i)) d f g) :
    Jet z d (waeval (fun i => expandW (F i)) f)
      (waeval (fun i => expandW (F i)) g) := by
  unfold Jet at *
  rw [← map_sub, shift_waeval_centered (fun i => eval z (F i))]
  exact h.waeval_wt fun i => WLow.expandW_shift_sub (F i) z
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Rational.ResidualBounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational.Representatives
open OAI.NumberTheory.ABC.Witt Residual Vanishing OAI.NumberTheory.ABC.Count MvPolynomial
variable {σ : Type} {E : ℕ}
variable (F : Form σ E)
private def rate (ℓ : Fin 3) : ℝ :=
  if ℓ = 0 then F.k ℓ else F.K
private theorem rate_le (ℓ : Fin 3) : rate F ℓ ≤ F.K := by
  unfold rate
  split
  · exact_mod_cast F.k_le ℓ
  · exact le_rfl
private theorem k_le_rate (ℓ : Fin 3) :
    ∑ i, powIdx i * (F.n ℓ i : ℝ) ≤ rate F ℓ := by
  unfold rate
  split
  · simp [Form.k]
  · exact_mod_cast F.bound ℓ
private theorem deg_a (ℓ : Fin 3) : Deg 1 F.K (F.a ℓ) := by
  refine Deg.mono ?_ ((k_le_rate F ℓ).trans (rate_le F ℓ))
  exact Deg.prod fun i _ => ((deg_one_nat_iff _).mpr (F.deg ℓ i)).pow _
private theorem deg_discrepancy (ℓ : Fin 3) :
    Deg 1 (rate F ℓ) (discrepancy F.a ℓ) := by
  unfold discrepancy
  split
  · subst ℓ
    rw [rate, if_neg (by decide)]
    exact ((deg_a F 0).add (deg_a F 1)).sub (deg_a F 2)
  · exact Deg.zero
private theorem mu_eq (ℓ : Fin 3) (ε : ℝ) :
    F.mu ε ℓ = F.K - ((F.K : ℝ) - rate F ℓ) * (1/2 - ε) := by
  unfold Form.mu rate
  split
  · subst ℓ; rfl
  · ring
variable {p s : ℕ} [Fact p.Prime]
private theorem deg_digitW {a : MvPolynomial σ ℤ} {d : ℝ} (ha : Deg 1 d a) :
    WDeg (wt p) d (digitW p s a) :=
  (ha.map _).expandW
private theorem deg_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WDeg (wt p) (Var.assign (fun j => (F.n ℓ j : ℝ)) (rate F ℓ) F.K i)
      (inputs p s F ℓ i) := by
  cases i
  · exact deg_digitW ((deg_one_nat_iff _).mpr (F.deg ℓ _))
  · exact deg_digitW (deg_discrepancy F ℓ)
  · exact deg_digitW (deg_a F _)
private theorem energy_digitW (a : MvPolynomial σ ℤ) :
    WEnergy (energy p) (digitW p s a) :=
  WEnergy.expandW _
private theorem energy_inputs (ℓ : Fin 3) (i : Var (Fin E)) :
    WEnergy (energy p) (inputs p s F ℓ i) := by
  cases i <;> exact energy_digitW _
variable [NeZero s] {f : WP (Fin 2) s (ZMod p)} {ε ρ : ℝ} {T : ℕ}
theorem deg_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f))
    (hf' : Low (xWt p) ((1/2 - ε) * (T * (p : ℝ) ^ (s - 1)))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) ((F.mu ε ℓ * T - ∑ i, (quota ε T i : ℝ) * F.n ℓ i) *
      (p : ℝ) ^ (s - 1)) (rep F ε ρ T f ℓ) := by
  unfold rep
  refine Deg.waeval_scaled ?_ (deg_inputs F ℓ)
  refine Deg.mono (deg_residual_cheaper (by positivity) (rate_le F ℓ) le_rfl hf hf'
    (k_le_rate F ℓ) _ _) ?_
  apply le_of_eq
  conv_rhs => rw [mu_eq, sub_mul, Finset.sum_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [powers, Nat.cast_mul, Nat.cast_pow]
    ring
theorem energy_rep (ℓ : Fin 3)
    (hf : Deg (wt p) (T * (p : ℝ) ^ (s - 1))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (energy p) (((s : ℝ) - 1) * (T * (p : ℝ) ^ (s - 1)))
      (rep F ε ρ T f ℓ) := by
  unfold rep
  exact (deg_residual_energy hf.to_energy _ _).waeval_energy (energy_inputs F ℓ)
end OAI.NumberTheory.ABC.Rational.Representatives
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Residual ===
section
section
namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count Vanishing Representatives
private theorem low_inc {p s : ℕ} [Fact p.Prime]
    {σ : Type} {E : ℕ} (F : Form σ E) (ℓ : Fin 3)
    (z : σ → ℤ) (h : eval z (F.a 0) + eval z (F.a 1) = eval z (F.a 2)) :
    WLow (wt p) 1 (W.map (shift (p := p) (fun i => z i))
      (digitW p s (discrepancy F.a ℓ))) := by
  have hd : eval z (discrepancy F.a ℓ) = 0 := by
    unfold discrepancy
    split <;> simp [h]
  rw [digitW, RingHom.comp_apply]
  apply WLow.expandW_shift
  simpa [hd, Function.comp_def] using
    (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z (discrepancy F.a ℓ)).symm
theorem residual_of_stability (stability : StabilityLemma) :
    ResidualLemma := by
  intro p s _ _ ε ρ h σ ι E T F hp z iStar hz f hf htarget
  refine ⟨common F f, ?_, fun ℓ => ?_⟩
  · rwa [common_eval]
  · have hd := deg_pull (p := p) (fromDir ℓ) hf.1
    exact ⟨rep F ε ρ T f ℓ,
      deg_rep F ℓ hd (hf.2 ℓ).1,
      energy_rep F ℓ hd,
      fun i => jet_rep stability F hp h hf ℓ _ (low_inc F ℓ _ (hz i))⟩
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Split.Core ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
public abbrev Mixed (σ : Type*) (s : ℕ) (K : Type*) [CommRing K] :=
  MvPolynomial σ (WP σ s K)
variable {p s : ℕ} {σ K : Type*} [CommRing K]
public def ordinary : MvPolynomial σ K →+* Mixed σ s K := map C
public def ordShift (x : σ → K) : Mixed σ s K →ₐ[WP σ s K] Mixed σ s K :=
  MvPolynomial.translate (C ∘ x)
public def WittDeg (p : ℕ) (D : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m, Deg (wt p) D (f.coeff m)
public def Rect [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ)
    (f g : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, m.degree ≤ J → Jet z d (f.coeff m) (g.coeff m)
theorem coeff_ordinary (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (ordinary f : Mixed σ s K).coeff m = C (f.coeff m) :=
  coeff_map ..
theorem ordinary_monomial (m : σ →₀ ℕ) (a : K) :
    (ordinary (monomial m a) : Mixed σ s K) = monomial m (C a) :=
  map_monomial ..
theorem ordinary_translate (f : MvPolynomial σ K) (x : σ → K) :
    (ordinary (MvPolynomial.translate x f) : Mixed σ s K) = ordShift x (ordinary f) :=
  map_translate ..
theorem totalDegree_ordinary (f : MvPolynomial σ K) :
    (ordinary f : Mixed σ s K).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset ..)
theorem ordShift_C (x : σ → K) (f : WP σ s K) :
    ordShift x (C f) = C f :=
  translate_C ..
theorem ordShift_X (x : σ → K) (i : σ) :
    ordShift x (X i : Mixed σ s K) = C (C (x i)) + X i :=
  translate_X ..
end OAI.NumberTheory.ABC.Split
end

-- === MOD: OAI.NumberTheory.ABC.Witt.JetBasic ===
section
section
namespace OAI.NumberTheory.ABC.Witt.Jet
open MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R]
variable {z : σ → W p s R} {d e : ℝ} {f g u v : WP σ s R}
theorem high (h : Jet z d f g) : High (wt p) d (shift z (f - g)) := h
theorem mono (h : Jet z d f g) (he : e ≤ d) : Jet z e f g :=
  h.high.mono he
@[simp] theorem refl (f : WP σ s R) : Jet z d f f := by
  simp [Jet]
theorem coeff (h : Jet z d f g) {m : σ × Fin s →₀ ℕ}
    (hm : Finsupp.weight (wt p) m ≤ d) :
    (shift z f).coeff m = (shift z g).coeff m := by
  simpa only [map_sub, coeff_sub, sub_eq_zero] using h.high.coeff_eq_zero hm
theorem iff_coeff :
    Jet z d f g ↔ ∀ m : σ × Fin s →₀ ℕ, Finsupp.weight (wt p) m ≤ d →
      (shift z f).coeff m = (shift z g).coeff m := by
  refine ⟨fun h _ => h.coeff, fun h m hm => lt_of_not_ge fun hw => ?_⟩
  exact mem_support_iff.mp hm (by rw [map_sub, coeff_sub, h m hw, sub_self])
theorem waeval (h : Jet z d f g) (hd : 0 ≤ d) :
    waeval z f = waeval z g := by
  rw [← constantCoeff_shift, ← constantCoeff_shift]
  exact h.coeff (m := 0) (by simpa)
 theorem symm (h : Jet z d f g) : Jet z d g f :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).symm
theorem trans (h : Jet z d f g) (h' : Jet z d g u) : Jet z d f u :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).trans (h'.coeff hm)
theorem of_eq (h : f = g) : Jet z d f g := h ▸ refl _
theorem add (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f + u) (g + v) := by
  rw [Jet, add_sub_add_comm, map_add]
  exact h.high.add h'.high
theorem neg (h : Jet z d f g) : Jet z d (-f) (-g) := by
  simpa only [Jet, neg_sub_neg] using h.symm
theorem sub (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f - u) (g - v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem sub_zero_iff : Jet z d (f - g) 0 ↔ Jet z d f g := by
  rw [Jet, Jet, sub_zero]
theorem mul_left (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (u * f) (u * g) := by
  rw [Jet, ← mul_sub, map_mul]
  exact h.high.mul_left fun i => pow_nonneg (Nat.cast_nonneg _) _
theorem mul_right (h : Jet z d f g) (u : WP σ s R) :
    Jet z d (f * u) (g * u) := by
  rw [mul_comm f, mul_comm g]
  exact h.mul_left u
theorem mul (h : Jet z d f g) (h' : Jet z d u v) :
    Jet z d (f * u) (g * v) :=
  (h.mul_right u).trans (h'.mul_left g)
theorem smul (h : Jet z d f g) (r : R) :
    Jet z d (r • f) (r • g) := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact h.mul_left _
theorem pow (h : Jet z d f g) (n : ℕ) : Jet z d (f ^ n) (g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h
theorem sum {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∑ i ∈ t, a i) (∑ i ∈ t, b i) := by
  rw [Jet, ← Finset.sum_sub_distrib, map_sum]
  exact High.sum fun i hi => (h i hi).high
theorem prod {ι : Type*} {t : Finset ι} {a b : ι → WP σ s R}
    (h : ∀ i ∈ t, Jet z d (a i) (b i)) :
    Jet z d (∏ i ∈ t, a i) (∏ i ∈ t, b i) := by
  rw [← Finset.prod_attach, ← Finset.prod_attach _ b]
  exact Finset.prod_hom_rel (refl _) fun i _ _ => (h i i.property).mul
theorem map (h : Jet z d f g) {S : Type*} [CommRing S] (φ : R →+* S) :
    Jet (fun i => W.map φ (z i)) d (map φ f) (map φ g) := by
  rw [Jet, ← map_sub, ← map_shift]
  exact h.high.map φ
end OAI.NumberTheory.ABC.Witt.Jet
end

-- === MOD: OAI.NumberTheory.ABC.Split.Rect ===
section
section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K ι : Type*} {p s : ℕ} [CommRing K]
variable {f g u v : Mixed σ s K} {d e : ℝ} {a b : WP σ s K}
theorem WittDeg.mono (hf : WittDeg p d f) (h : d ≤ e) : WittDeg p e f :=
  fun m => (hf m).mono h
theorem WittDeg.zero : WittDeg p d (0 : Mixed σ s K) := by
  intro m; rw [coeff_zero_apply]; exact Deg.zero
theorem WittDeg.add (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f + g) := by
  intro m; rw [coeff_add_apply]; exact (hf m).add (hg m)
theorem WittDeg.sub (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f - g) := by
  intro m; rw [coeff_sub_apply]; exact (hf m).sub (hg m)
theorem WittDeg.mul (hf : WittDeg p d f) (hg : WittDeg p e g) :
    WittDeg p (d + e) (f * g) := by
  classical
  intro m
  rw [coeff_mul_apply]
  exact Deg.sum fun _ _ => (hf _).mul (hg _)
theorem WittDeg.C (ha : Deg (wt p) d a) : WittDeg p d (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · exact ha
  · exact Deg.zero
theorem WittDeg.one : WittDeg p 0 (1 : Mixed σ s K) :=
  WittDeg.C (Deg.one le_rfl)
theorem WittDeg.X (i : σ) : WittDeg p 0 (X i : Mixed σ s K) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · exact Deg.one le_rfl
  · exact Deg.zero
theorem WittDeg.ordinary (q : MvPolynomial σ K) :
    WittDeg p 0 (ordinary q : Mixed σ s K) := by
  intro m; rw [coeff_ordinary]; exact Deg.C le_rfl
variable [Fact p.Prime] {z : σ → W p s K} {J : ℕ}
 theorem Rect.refl (f : Mixed σ s K) : Rect z d J f f :=
  fun _ _ => .refl _
 theorem Rect.symm (h : Rect z d J f g) : Rect z d J g f :=
  fun m hm => (h m hm).symm
theorem Rect.trans (h : Rect z d J f g) (h' : Rect z d J g u) :
    Rect z d J f u :=
  fun m hm => (h m hm).trans (h' m hm)
theorem Rect.C (h : Jet z d a b) : Rect z d J (C a) (C b) := by
  classical
  intro m _
  rw [coeff_C_apply, coeff_C_apply]
  split
  · exact h
  · exact .refl _
theorem Rect.add (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f + u) (g + v) := by
  intro m hm
  rw [coeff_add_apply, coeff_add_apply]
  exact (h m hm).add (h' m hm)
theorem Rect.mul (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f * u) (g * v) := by
  classical
  intro m hm
  rw [coeff_mul_apply, coeff_mul_apply]
  apply Jet.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_add] at hm
  exact (h k (by omega)).mul (h' l (by omega))
theorem Rect.mul_left (h : Rect z d J f g) (u : Mixed σ s K) :
    Rect z d J (u * f) (u * g) :=
  (Rect.refl u).mul h
theorem Rect.mul_right (h : Rect z d J f g) (u : Mixed σ s K) :
    Rect z d J (f * u) (g * u) :=
  h.mul (.refl u)
end OAI.NumberTheory.ABC.Split
end

-- === MOD: OAI.NumberTheory.ABC.Split.Taylor ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K : Type*} {s : ℕ} [CommRing K]
public def disp (U : σ → WP σ s K) (k : σ →₀ ℕ) : Mixed σ s K :=
  k.prod fun i n => (C (U i) - X i) ^ n
theorem taylor (U : σ → WP σ s K) (Q : MvPolynomial σ K) :
    (C (aeval U Q) : Mixed σ s K) =
      ∑ k ∈ (hasseSeries Q).support, ordinary (hasse k Q) * disp U k := by
  let b : σ → Mixed σ s K := fun i => C (U i) - X i
  let f : K →+* Mixed σ s K := C.comp C
  have h : C.comp (aeval U).toRingHom = eval₂Hom f (X + b) := by
    ext : 2 <;> simp [f, b]
  have h' : eval₂Hom f X = ordinary := by
    ext : 2 <;> simp [f, ordinary]
  change (C.comp (aeval U).toRingHom) Q = _
  rw [h, eval₂Hom_add_vars, h']
  rfl
theorem totalDegree_disp [Nontrivial K] (U : σ → WP σ s K) (k : σ →₀ ℕ) :
    (disp U k).totalDegree ≤ k.degree := by
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h : totalDegree (C (U i) - X i) ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ h).trans (Nat.mul_one _).le)
theorem totalDegree_hasse_quot [IsDomain K]
    {h r q : MvPolynomial σ K} {k : σ →₀ ℕ}
    (hk : k ∈ (hasseSeries (h*r)).support)
    (hq : hasse k (h*r) = h*q) :
    q.totalDegree + k.degree ≤ r.totalDegree := by
  have hn : hasse k (h*r) ≠ 0 := (mem_support_hasseSeries ..).mp hk
  have ha := degree_le_of_hasse_ne_zero hn
  have hb := totalDegree_hasse_le k (h*r)
  have hc := totalDegree_mul h r
  rw [hq] at hn hb
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hb
  omega
theorem disp_induction (U : σ → WP σ s K)
    (r : ℝ) (P : ℝ → Mixed σ s K → Prop)
    (one : P 0 1) (atom : ∀ i, P r (C (U i) - X i))
    (mul : ∀ {x y f g}, P x f → P y g → P (x + y) (f * g))
    (k : σ →₀ ℕ) :
    P (r * k.degree) (disp U k) := by
  unfold disp
  induction k using Finsupp.induction_linear with
  | zero => simpa using one
  | add k l hk hl =>
    rw [map_add, Nat.cast_add, mul_add,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
    exact mul hk hl
  | single i n =>
    rw [Finsupp.degree_single, Finsupp.prod_single_index (by simp)]
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, pow_succ]
      exact mul ih (atom i)
end OAI.NumberTheory.ABC.Split
end

-- === MOD: OAI.NumberTheory.ABC.Split.Displacement ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} {K σ : Type*} [CommRing K]
public def P (p s : ℕ) : ℝ := (p : ℝ) ^ (s-1)
theorem P_nonneg : 0 ≤ P p s := pow_nonneg (Nat.cast_nonneg _) _
theorem P_pos [Fact p.Prime] : 0 < P p s :=
  pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
public def basePow (p s : ℕ) [NeZero s] (i : σ) : WP σ s K :=
  X (i, 0) ^ (p ^ (s-1))
public def displacement (p s : ℕ) [NeZero s] (k : σ →₀ ℕ) : Mixed σ s K :=
  disp (basePow p s) k
theorem homog_basePow [NeZero s] (i : σ) :
    Homog (wt p) (P p s) (basePow p s i : WP σ s K) := by
  simpa only [Nat.cast_pow, mul_one, P, basePow] using
    (Homog.X (w := wt p) (R := K) (i := (i, (0 : Fin s))) (d := 1) (by simp [wt])).pow
      (p ^ (s-1))
theorem degree_displacement [NeZero s] (k : σ →₀ ℕ) :
    WittDeg p (P p s * k.degree) (displacement p s k : Mixed σ s K) :=
  disp_induction _ _ (WittDeg p) WittDeg.one
    (fun i => (WittDeg.C (homog_basePow i).deg).sub ((WittDeg.X i).mono P_nonneg))
    WittDeg.mul k
variable [Fact p.Prime]
public def JointLow (z : σ → W p s K) (r : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, Low (wt p) (r - P p s * m.degree) (shift z (f.coeff m))
variable {z : σ → W p s K} {r r' : ℝ} {f g : Mixed σ s K}
theorem JointLow.sub (hf : JointLow z r f) (hg : JointLow z r g) :
    JointLow z r (f - g) := by
  intro m; rw [coeff_sub_apply, map_sub]; exact (hf m).sub (hg m)
theorem JointLow.mul (hf : JointLow z r f) (hg : JointLow z r' g) :
    JointLow z (r + r') (f * g) := by
  classical
  intro m
  rw [coeff_mul_apply, map_sum]
  apply Low.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_mul, map_add, Nat.cast_add, mul_add, add_sub_add_comm]
  exact (hf k).mul (hg l)
theorem JointLow.C {a : WP σ s K} (ha : Low (wt p) r (shift z a)) :
    JointLow z r (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · subst m; simpa using ha
  · rw [map_zero]; exact Low.zero
theorem JointLow.one : JointLow z 0 1 := by
  refine JointLow.C (a := 1) ?_
  rw [map_one]; exact Low.one le_rfl
theorem JointLow.X (i : σ) : JointLow z (P p s) (X i) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · subst m
    rw [map_one]
    exact Low.one (by simp)
  · rw [map_zero]; exact Low.zero
theorem JointLow.rect (hf : JointLow z r f) {d : ℝ} {J : ℕ}
    (h : d + P p s * J < r) : Rect z d J f 0 := by
  intro m hm
  rw [coeff_zero_apply, Jet, sub_zero]
  exact (hf m).high (lt_sub_iff_add_lt.mpr <| lt_of_le_of_lt
    (by gcongr; exact P_nonneg) h)
variable [NeZero s]
public def center (z : σ → W p s K) (i : σ) : K :=
  W.base (z i) ^ (p ^ (s-1))
variable [CharP K p]
theorem shift_basePow (z : σ → W p s K) (i : σ) :
    shift z (basePow p s i) = C (center z i) + basePow p s i := by
  unfold center basePow
  rw [map_pow, shift_X, ← W.base_apply, map_add, W.base_map, base_wx,
    add_pow_char_pow, map_pow]
theorem jointLow_atom (z : σ → W p s K) (i : σ) :
    JointLow z (P p s) (ordShift (center z) (C (basePow p s i) - X i)) := by
  rw [map_sub, ordShift_C, ordShift_X, ← sub_sub, ← map_sub]
  refine (JointLow.C ?_).sub (.X i)
  rw [map_sub, shift_basePow, shift_C, add_sub_cancel_left]
  exact (homog_basePow i).low
theorem jointLow_displacement (z : σ → W p s K) (k : σ →₀ ℕ) :
    JointLow z (P p s * k.degree) (ordShift (center z) (displacement p s k)) := by
  refine disp_induction _ _ (fun r f => JointLow z r (ordShift (center z) f))
    ?_ (jointLow_atom z) ?_ k
  · rw [map_one]
    exact JointLow.one
  · intro _ _ _ _ hf hg
    rw [map_mul]; exact hf.mul hg
theorem rect_displacement (z : σ → W p s K)
    {d : ℝ} {J : ℕ} (hd : d < P p s * (J + 1))
    {k : σ →₀ ℕ} (hk : 2 * J < k.degree) :
    Rect z d J (ordShift (center z) (displacement p s k)) 0 := by
  apply (jointLow_displacement z k).rect
  have kn : J + 1 + J ≤ k.degree := by omega
  calc
    _ < P p s * (J + 1) + P p s * J := by gcongr
    _ ≤ P p s * k.degree := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast kn) P_nonneg
end OAI.NumberTheory.ABC.Split
end

-- === MOD: OAI.NumberTheory.ABC.Split.Factor ===
section
section
open MvPolynomial
namespace OAI.NumberTheory.ABC.Split
theorem factor_base {σ τ R : Type*} [Fintype σ] [Fintype τ] [Zero τ]
    [CommSemiring R] {P : ℕ} (hP : 0 < P)
    (w e : σ × τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbase : ∀ i, w (i, 0) = 1)
    (he : ∀ i, e (i, 0) = 0) (hed : ∀ i j, j ≠ 0 → w (i, j) ≤ e (i, j))
    (m : σ × τ →₀ ℕ) (a : R) :
    ∃ (d : σ →₀ ℕ) (r : σ × τ →₀ ℕ),
      Finsupp.weight w r ≤ Finsupp.weight e m + Fintype.card σ * (P : ℝ) ∧
      (P : ℝ) * d.degree ≤ Finsupp.weight w m ∧
      monomial m a = monomial r a *
        aeval (fun i => X (i, 0) ^ P) (monomial d (1 : R)) := by
  classical
  let d := Finsupp.equivFunOnFinite.symm fun i => m (i, 0) / P
  let r := Finsupp.equivFunOnFinite.symm fun x => if x.2 = 0 then m x % P else m x
  have tail (i : σ) (j : τ) (hj : j ∈ Finset.univ.erase 0) : r (i, j) = m (i, j) :=
    if_neg (Finset.mem_erase.mp hj).1
  refine ⟨d, r, ?_, ?_, ?_⟩
  · rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type, Fintype.sum_prod_type,
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : τ)), he, smul_zero, add_zero, hbase]
    refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
    · rw [tail _ _ hj]
      exact nsmul_le_nsmul_right (hed _ _ (Finset.mem_erase.mp hj).1) _
    · simpa [r] using (Nat.mod_lt (m (i, 0)) hP).le
  · rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_trans ?_
      (Finset.single_le_sum (fun j _ => smul_nonneg (Nat.zero_le _) (hw (i, j)))
        (Finset.mem_univ 0))
    rw [hbase, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.mul_div_le (m (i, 0)) P
  · rw [aeval_monomial, map_one, one_mul, monomial_eq, monomial_eq, mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, Fintype.prod_prod_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : τ)), mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [tail i j hj]
    · rw [← pow_mul, ← pow_add]
      simp [r, d, Nat.mod_add_div]
end OAI.NumberTheory.ABC.Split
end

-- === MOD: OAI.NumberTheory.ABC.Split.Encode ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]
public def Encoded (p : ℕ) [Fact p.Prime] (d : ℝ) (J : ℕ)
    (h : MvPolynomial σ K) (wd : ℝ) (td : ℕ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    ∀ z : σ → W p s K, Rect z d J
      (ordShift (center z) (ordinary h * B)) (ordShift (center z) Φ)
variable {p : ℕ} [Fact p.Prime] {h : MvPolynomial σ K} {d wd : ℝ} {J td : ℕ}
  {Φ Φ' : Mixed σ s K}
theorem Encoded.of_rect_zero
    (hΦ : ∀ z : σ → W p s K, Rect z d J (ordShift (center z) Φ) 0) :
    Encoded p d J h wd td Φ :=
  ⟨0, .zero, by simp, fun z => by rw [mul_zero, map_zero]; exact (hΦ z).symm⟩
theorem Encoded.zero : Encoded p d J h wd td (0 : Mixed σ s K) :=
  Encoded.of_rect_zero fun _ => by rw [map_zero]; exact Rect.refl (p := p) _
theorem Encoded.add (hΦ : Encoded p d J h wd td Φ)
    (hΦ' : Encoded p d J h wd td Φ') :
    Encoded p d J h wd td (Φ + Φ') := by
  obtain ⟨B, hw, ht, hz⟩ := hΦ
  obtain ⟨B', hw', ht', hz'⟩ := hΦ'
  refine ⟨B + B', hw.add hw', (totalDegree_add ..).trans (max_le ht ht'), fun z => ?_⟩
  rw [mul_add, map_add, map_add]
  exact (hz z).add (hz' z)
theorem Encoded.sum {ι : Type*} {t : Finset ι} {a : ι → Mixed σ s K}
    (ha : ∀ i ∈ t, Encoded p d J h wd td (a i)) :
    Encoded p d J h wd td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => Encoded.add) Encoded.zero ha
variable [CharP K p]
theorem encoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hd : d < P p s * (J + 1))
    (hm : Deg (wt p) w m)
    (hw : w + P p s * (2 * J) ≤ wd)
    (hr : r.totalDegree ≤ td)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ 2 * J → h ∣ hasse k (h * r)) :
    Encoded p d J h wd td (C (m * aeval (basePow p s) (h * r))) := by
  rw [map_mul, taylor, Finset.mul_sum]
  refine Encoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree (2 * J) with hk' | hk'
  · obtain ⟨q, hq⟩ := hdiv k hk'
    rw [hq, map_mul, mul_left_comm, mul_assoc]
    refine ⟨_, ?_, ?_, fun _ => .refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · refine (totalDegree_mul ..).trans ?_
      refine le_trans (add_le_add ?_ (totalDegree_disp _ k))
        ((totalDegree_hasse_quot hk hq).trans hr)
      exact (totalDegree_mul ..).trans (by simpa using totalDegree_ordinary (s := s) q)
  · refine Encoded.of_rect_zero fun z => ?_
    rw [map_mul]
    exact ((rect_displacement z hd hk').mul_left _).trans (by rw [mul_zero]; exact Rect.refl (p := p) _)
theorem encoded_residual [Fintype σ]
    {M E : ℝ} {a : MvPolynomial σ K} {R : WP σ s K}
    (hd : d < P p s * (J + 1))
    (hM : Deg (wt p) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (ht : a.totalDegree + M ≤ (td : ℝ))
    (hw : E + Fintype.card σ * P p s + P p s * (2 * J) ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ 2 * J →
      h ∣ hasse k (h * a * q)) :
    Encoded p d J h wd td (C (aeval (basePow p s) (h * a) * R)) := by
  rw [R.as_sum, Finset.mul_sum, map_sum]
  refine Encoded.sum fun m hm => ?_
  have wn (i : σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i : σ) (j : Fin s) (hj : j ≠ 0) :
      wt p (i,j) ≤ energy p (i,j) := by
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k, r, hr, hk, heq⟩ := factor_base (P := p ^ (s-1))
    (pow_pos (Fact.out : p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we m (R.coeff m)
  rw [heq]
  change Encoded _ _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul, mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine encoded_term hd (Deg.monomial ?_) hw ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk' : (k.degree : ℝ) ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    have ht' : (a.totalDegree : ℝ) + k.degree ≤ td := (add_le_add le_rfl hk').trans ht
    exact (totalDegree_mul ..).trans
      ((add_le_add le_rfl (totalDegree_monomial_le ..)).trans (by exact_mod_cast ht'))
  · simpa only [← mul_assoc] using hdiv (monomial k 1)
end OAI.NumberTheory.ABC.Split
end

-- === MOD: OAI.NumberTheory.ABC.Split.Pairing ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction
section
variable {σ τ A : Type*} [Finite σ] [Fintype τ] [CommSemiring A]
theorem pairing_coeff {L : τ → ℕ} (z : σ → A) (R B : τ → MvPolynomial σ A)
    (hB : ∀ t, (B t).totalDegree ≤ L t)
    (J : σ →₀ ℕ)
    (S : (Σ t, Mon σ (L t)) → A)
    (hS : ∀ t I, S ⟨t, I⟩ = (R t * translate z (monomial I.val 1)).coeff J) :
    ∑ r : Σ t, Mon σ (L t), (B r.1).coeff r.2.val * S r =
      (∑ t, R t * translate z (B t)).coeff J := by
  rw [Fintype.sum_sigma, coeff_sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← fromCoeffs_coeffVec (hB t), fromCoeffs_apply, map_sum,
    Finset.mul_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hS, ← coeff_C_mul_apply, mul_left_comm, ← translate_C z, ← map_mul,
    C_mul_monomial, mul_one]
  rfl
end
variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {J : ℕ} {d : ℝ}
public def Normalizes (z : σ → W p s K) (d : ℝ) (J : ℕ) (x : σ → K) (Ω : Mixed σ s K) : Prop :=
  ∀ m : Mon σ J, ∃ V : Mixed σ s K,
    WittDeg p d V ∧ V.totalDegree ≤ J ∧
    Rect z d J (Ω * ordShift x V) (monomial m.val 1)
theorem normalizes_witt {z : σ → W p s K} {Φ A : WP σ s K}
    (hdeg : Deg (wt p) d A) (hinv : Jet z d (Φ * A) 1) (x : σ → K) :
    Normalizes z d J x (C Φ) := by
  intro m
  refine ⟨C A * ordinary (translate (-x) (monomial m.val 1)), ?_, ?_, ?_⟩
  · exact ((WittDeg.C hdeg).mul (.ordinary _)).mono (add_zero d).le
  · refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_ordinary _).trans ((totalDegree_translate_le ..).trans
      ((totalDegree_monomial_le ..).trans m.le))
  · rw [map_mul, ordShift_C, ← mul_assoc, ← map_mul, ← ordinary_translate,
      MvPolynomial.translate_translate, add_neg_cancel, MvPolynomial.translate_zero, AlgHom.id_apply,
      ordinary_monomial, map_one]
    refine ((Rect.C hinv).mul_right _).trans ?_
    rw [map_one, one_mul]
    exact Rect.refl (p := p) _
variable {ι Alt τ : Type*} [Finite σ] [DecidableEq σ] [Fintype τ]
theorem hasCert_pairing
    {L : τ → ℕ} {z : ι → σ → W p s K} {D bound : ℝ}
    {probe : ι → Alt → Matrix (Σ t, Mon σ (L t)) (Mon σ J) K}
    {first : Alt} {target : ι}
    (x : ι → σ → K)
    (R : ι → Alt → τ → Mixed σ s K)
    (B : τ → Mixed σ s K)
    (Ω : ι → Mixed σ s K)
    (hprobe : ∀ i ℓ t I m, C (probe i ℓ ⟨t, I⟩ m) =
      (R i ℓ t * ordShift (x i) (monomial I.val 1)).coeff m.val)
    (hW : ∀ t, WittDeg p D (B t))
    (hL : ∀ t, (B t).totalDegree + J ≤ L t)
    (hΩ : ∀ i ℓ, Rect (z i) d J (∑ t, R i ℓ t * ordShift (x i) (B t)) (Ω i))
    (hn : Normalizes (z target) d J (x target) (Ω target))
    (hbound : D + d ≤ bound) :
    HasCert z probe first target bound d := by
  choose V hw hl hv using hn
  let G : Matrix (Mon σ J) (Σ t, Mon σ (L t)) (WP σ s K) :=
    .of fun m r => (B r.1 * V m).coeff r.2.val
  have product (i : ι) (ℓ : Alt) (m k : Mon σ J) :
      Jet (z i) d
        ((G * (probe i ℓ).map (C (σ := σ × Fin s))) m k)
        ((Ω i * ordShift (x i) (V m)).coeff k.val) := by
    have hb (t : τ) : (B t * V m).totalDegree ≤ L t :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left (hl m) _).trans (hL t))
    have he := pairing_coeff (C ∘ x i) (R i ℓ) (fun t => B t * V m) hb k.val
      (fun r => C (probe i ℓ r k)) (fun t I => hprobe i ℓ t I k)
    simp only [map_mul, ← mul_assoc, ← Finset.sum_mul] at he
    exact (Jet.of_eq he).trans ((hΩ i ℓ).mul_right _ k.val k.le)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact fun m r => (((hW r.1).mul (hw m)) r.2.val).mono hbound
  · exact fun i ℓ m k => (product i first m k).trans (product i ℓ m k).symm
  · intro m k
    refine (product target first m k).trans ?_
    simpa only [Matrix.one_apply, coeff_monomial_apply, Mon.val_injective.eq_iff]
      using hv m k.val k.le
end OAI.NumberTheory.ABC.Split
end

-- === MOD: OAI.NumberTheory.ABC.Witt.JetInverse ===
section
section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
theorem exists_jet_rep (z : σ → W p s R) (d : ℝ) (f : WP σ s R) :
    ∃ g, Deg (wt p) d g ∧ Jet z d g f := by
  let P := fun m : σ × Fin s →₀ ℕ => Finsupp.weight (wt p) m ≤ d
  refine ⟨shift (-z) (keep P (shift z f)), Deg.shift (onSupp_keep P _) _, ?_⟩
  classical
  refine Jet.iff_coeff.mpr fun m hm => ?_
  rw [shift_shift_neg, coeff_keep, if_pos (show P m from hm)]
variable {z : σ → W p s R} {d : ℝ} {f : WP σ s R}
theorem jet_pow_zero (hf : waeval z f = 0) {n : ℕ} (hn : d < n) :
    Jet z d (f ^ n) 0 := by
  rw [Jet, sub_zero, map_pow]
  have hl : Low (wt p) 1 (shift z f) := by
    intro m hm
    have hm' : m.degree ≠ 0 := fun h => mem_support_iff.mp hm
      (by rw [m.degree_eq_zero_iff.mp h, ← constantCoeff_eq, constantCoeff_shift, hf])
    refine le_trans ?_ (weight_mono (w := 1) (one_le_wt p) m)
    rw [weight_one, Nat.one_le_cast]
    exact Nat.pos_of_ne_zero hm'
  exact (hl.pow n).high (by simpa using hn)
theorem exists_jet_inverse (hf : IsUnit (waeval z f)) (d : ℝ) :
    ∃ g, Deg (wt p) d g ∧ Jet z d (f * g) 1 := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hf
  obtain ⟨n, hn⟩ := exists_nat_gt d
  let r := 1 - f * C a
  have hr : waeval z r = 0 := by simp [r, ha]
  obtain ⟨g, hdeg, hg⟩ := exists_jet_rep z d
    (C a * ∑ i ∈ Finset.range n, r ^ i)
  refine ⟨g, hdeg, (hg.mul_left f).trans ?_⟩
  rw [← mul_assoc, show f * C a = 1 - r by rw [sub_sub_cancel], mul_neg_geom_sum]
  simpa only [sub_zero] using (Jet.refl 1).sub (jet_pow_zero hr hn)
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Split ===
section
namespace OAI.NumberTheory.ABC.Rational
open OAI.NumberTheory.ABC.Witt MvPolynomial Split
variable {σ : Type} {p s : ℕ} [Fact p.Prime] [NeZero s]
private theorem encoded_prod [Fintype σ] {K τ : Type} [Field K] [CharP K p] [Fintype τ]
    {g : τ → MvPolynomial σ K} {b n : τ → ℕ} {R : WP σ s K}
    {J : ℕ} {d M E wd : ℝ}
    (hg : ∀ e, (g e).totalDegree ≤ n e)
    (hd : d < P p s * (J + 1))
    (hM : Deg (wt p) ((M - ∑ e, (b e : ℝ) * n e) * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * (2 * J) ≤ wd) :
    let b' (e : τ) := b e - 2 * J
    let H : ℕ := ∑ e, b' e * n e
    Encoded p d J (∏ e, g e ^ b' e) wd ⌈M - H⌉₊
      (C ((∏ e, aeval (basePow p s) (g e) ^ b e) * R)) := by
  intro b' H
  let h := ∏ e, g e ^ b' e
  let a := ∏ e, g e ^ (b e - b' e)
  have hb (e : τ) : b' e ≤ b e := Nat.sub_le ..
  have ha : h * a = ∏ e, g e ^ b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.add_sub_cancel' (hb _)]
  have ht : H + a.totalDegree ≤ ∑ e, b e * n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul, Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine encoded_residual hd hM hE ?_ hw ?_
  · have ht' : (H : ℝ) + a.totalDegree ≤ ∑ e, (b e : ℝ) * n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk
private theorem evalU_eq (q : MvPolynomial σ ℤ) :
    evalU p s q =
      aeval (basePow p s) (map (Int.castRingHom (ZMod p)) q) := by
  rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom,
    show (algebraMap _ _).comp _ = Int.castRingHom _ from Subsingleton.elim ..]
  rfl
variable {ι : Type} {E T : ℕ} {F : Form σ E} {ε ρ : ℝ}
  {z : ι → σ → ℤ} {iStar : ι}
private theorem factors [Fintype σ]
    (res : HasResidual p s F ε ρ T z iStar)
    (hρ : ρ ≤ 1) (hf : Fintype.card σ ≤ T) :
    let J := ⌊ρ * T⌋₊
    let D := T * P p s
    let zw (i : ι) (j : σ) : W p s (ZMod p) := z i j
    ∃ Φ : WP σ s (ZMod p), waeval (zw iStar) Φ ≠ 0 ∧
      ∀ ℓ, ∃ B : Mixed σ s (ZMod p),
        WittDeg p ((s + 2) * D) B ∧
        B.totalDegree + J ≤ F.L ε T J ℓ ∧
        ∀ i, Rect (zw i) (ρ * D) J
          (ordShift (center (zw i))
            (ordinary (map (Int.castRingHom _) (F.h ε T J ℓ)) * B))
          (C Φ) := by
  intro J D zw
  have hp : 0 < P p s := P_pos
  have hd : ρ * D < P p s * (J + 1) := by
    unfold D
    rw [← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  have hw : ((s : ℝ) - 1) * D + Fintype.card σ * P p s + P p s * (2 * J) ≤
      (s + 2) * D := by
    calc
      _ ≤ ((s : ℝ) - 1) * D + T * P p s + P p s * (2 * T) := by gcongr
      _ = _ := by unfold D; ring
  obtain ⟨Φ, hΦ, hall⟩ := res
  refine ⟨Φ, hΦ, fun ℓ => ?_⟩
  obtain ⟨R, hM, hE, hz⟩ := hall ℓ
  simp only [evalU_eq] at hz
  have hg (e : Fin E) :
      (map (Int.castRingHom (ZMod p)) (F.g ℓ e)).totalDegree ≤ F.n ℓ e :=
    le_trans (Finset.sup_mono (support_map_subset ..)) (F.deg ℓ e)
  obtain ⟨B, hW, ht, hrect⟩ := encoded_prod hg hd hM hE hw
  refine ⟨B, hW, Nat.add_le_add ht hJ, fun i => ?_⟩
  conv => enter [4, 2, 1, 2]; simp only [Form.h, map_prod, map_pow]
  refine (hrect (zw i)).trans ?_
  rw [ordShift_C]
  exact Rect.C (hz i).symm
private theorem pair_cast (u : σ → ℤ) (h : MvPolynomial σ ℤ)
    (I m : σ →₀ ℕ) :
    let zw (j : σ) : W p s (ZMod p) := u j
    let x := center zw
    let h' := map (Int.castRingHom (ZMod p)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (ZMod p) ((MvPolynomial.translate u (h * monomial I 1)).coeff m)) =
      (ordShift x (ordinary h') * ordShift x (monomial I 1)).coeff m := by
  intro zw x h'
  have hx : Int.castRingHom (ZMod p) ∘ u = x := by
    funext j
    simp only [Function.comp_apply, Int.coe_castRingHom, x, center, zw, map_intCast,
      ZMod.pow_card_pow]
  rw [← coeff_map, ← coeff_ordinary, map_translate, hx, ordinary_translate]
  rw [map_mul (map (Int.castRingHom (ZMod p))), map_monomial, map_one,
    map_mul ordinary, ordinary_monomial, map_one, map_mul]
private theorem degree_slack {n D ρ : ℝ} (hn : 3 ≤ n) (hρ : ρ ≤ 1) (hD : 0 ≤ D) :
    (n + 2) * D + ρ * D ≤ n^2 * D := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hD
theorem splitLemma : SplitLemma := by
  intro p s hp hne σ ι hσ hdec E F ε ρ T z iStar res hs _ hρ hf J D
  obtain ⟨Φ, hΦ, hall⟩ := factors res hρ hf
  choose B hw ht hrect using hall
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) (ρ * D)
  let x (i : ι) := center fun j => (z i j : W p s (ZMod p))
  let H (ℓ : Fin 3) : Mixed σ s (ZMod p) :=
    ordinary (map (Int.castRingHom _) (F.h ε T J ℓ))
  refine hasCert_pairing x
    (fun i ℓ t => if t = ℓ then ordShift (x i) (H ℓ) else 0)
    B (fun _ => C Φ) ?_ hw ht ?_ (normalizes_witt ha hinv _) ?_
  · intro i ℓ t I m
    rw [Matrix.map_apply, Form.S_apply]
    by_cases h : t = ℓ
    · rw [if_pos h, if_pos h]
      exact pair_cast (z i) (F.h ε T J ℓ) I.val m.val
    · rw [if_neg h, if_neg h, zero_mul, coeff_zero_apply, Int.cast_zero, map_zero]
  · intro i ℓ
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect ℓ i
  · exact degree_slack (by exact_mod_cast hs) hρ
      (mul_nonneg (Nat.cast_nonneg _) P_nonneg)
end OAI.NumberTheory.ABC.Rational
end

-- === MOD: OAI.NumberTheory.ABC.Rational.Reduction ===
section
namespace OAI.NumberTheory.ABC.Rational
theorem forbidden (h : FiniteObstruction) : Forbidden :=
  assemble (integerObstruction_of_finiteObstruction h)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma
end OAI.NumberTheory.ABC.Rational
end
namespace OAI.NumberTheory.ABC.Rational
theorem reduction (h : FiniteObstruction) : Conjecture :=
  of_forbidden (forbidden h)
end OAI.NumberTheory.ABC.Rational


theorem OMA.solution : OMA.R_wp_szpiro_s_conjecture_R2_H1_R1.H2 := by
  intro hFO ε hε
  obtain ⟨K, _, bound⟩ := OAI.NumberTheory.ABC.Rational.reduction hFO ε hε
  refine ⟨K + 1, ?_⟩
  intro a b c ha hb hc hp hs
  have hac : Nat.Coprime a c := hp (by simp) (by simp) (by omega)
  rw [← hs, Nat.coprime_self_add_right] at hac
  have hR : 0 < (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) :=
    Nat.cast_pos.mpr (OAI.NumberTheory.ABC.Rational.Probes.radical_pos _)
  have hlt := lt_of_le_of_lt (bound a b c ha hb hc hs hac)
    (mul_lt_mul_of_pos_right (lt_add_one K) (Real.rpow_pos_of_pos hR _))
  simpa [OAI.NumberTheory.ABC.radical] using hlt
