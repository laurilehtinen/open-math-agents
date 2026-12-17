import OMAStatements.S_mo_122200

namespace MO122200

open OMA.S_mo_122200 Cardinal
open scoped BigOperators Topology InnerProductSpace Classical

noncomputable section

-- === Cantor ===
/-- Cantor ternary map `b ↦ ∑_{k ≥ 0} (if b k then 2 else 0) / 3^{k+1}`. -/
def cantorReal (b : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, (if b k then (2 : ℝ) else 0) / (3 : ℝ) ^ (k + 1)

private lemma summable_two_div_three_pow :
    Summable (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + 1)) := by
  have h1 : Summable (fun k : ℕ => ((3 : ℝ)⁻¹ ^ k)) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine (h1.mul_left (2 / 3 : ℝ)).congr fun k => ?_
  rw [inv_pow, pow_succ']
  field_simp

private lemma summable_cantorTerm (b : ℕ → Bool) :
    Summable (fun k : ℕ => (if b k then (2 : ℝ) else 0) / (3 : ℝ) ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
    summable_two_div_three_pow
  split_ifs
  · exact le_rfl
  · rw [zero_div]; positivity

lemma continuous_cantorReal : Continuous cantorReal := by
  refine continuous_tsum (fun k => ?_) summable_two_div_three_pow fun k b => ?_
  · have hdisc : Continuous (fun b : ℕ → Bool => if b k then (2 : ℝ) else 0) :=
      (continuous_of_discreteTopology (f := fun x : Bool => if x then (2 : ℝ) else 0)).comp
        (continuous_apply k)
    exact hdisc.div_const _
  · rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs
    · exact le_rfl
    · rw [zero_div]; positivity

lemma injective_cantorReal : Function.Injective cantorReal := by
  intro b₁ b₂ hEq
  by_contra hne
  have hex : ∃ k : ℕ, b₁ k ≠ b₂ k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let m : ℕ := Nat.find hex
  have hm : b₁ m ≠ b₂ m := Nat.find_spec hex
  have hlt : ∀ k < m, b₁ k = b₂ k := fun k hk => by
    by_contra h
    exact Nat.find_min hex hk h
  let f₁ : ℕ → ℝ := fun k => (if b₁ k then (2 : ℝ) else 0) / (3 : ℝ) ^ (k + 1)
  let f₂ : ℕ → ℝ := fun k => (if b₂ k then (2 : ℝ) else 0) / (3 : ℝ) ^ (k + 1)
  have hs1 : Summable f₁ := summable_cantorTerm b₁
  have hs2 : Summable f₂ := summable_cantorTerm b₂
  have hdiff0 : (∑' k : ℕ, (f₁ k - f₂ k)) = 0 := by
    rw [hs1.tsum_sub hs2]
    exact sub_eq_zero.mpr hEq
  have hsplit : (∑' k : ℕ, (f₁ k - f₂ k)) =
      (∑ k ∈ Finset.range (m + 1), (f₁ k - f₂ k)) +
        ∑' j : ℕ, (f₁ (j + (m + 1)) - f₂ (j + (m + 1))) :=
    ((hs1.sub hs2).sum_add_tsum_nat_add (m + 1)).symm
  have hpref : (∑ k ∈ Finset.range (m + 1), (f₁ k - f₂ k)) = f₁ m - f₂ m := by
    rw [Finset.sum_range_succ]
    have h0 : (∑ k ∈ Finset.range m, (f₁ k - f₂ k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      dsimp only [f₁, f₂]
      rw [hlt k (Finset.mem_range.mp hk), sub_self]
    rw [h0, zero_add]
  have hhead : |f₁ m - f₂ m| = 2 / (3 : ℝ) ^ (m + 1) := by
    dsimp only [f₁, f₂]
    cases hb1 : b₁ m <;> cases hb2 : b₂ m
    · exact absurd (hb1.trans hb2.symm) hm
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_div, zero_sub, abs_neg]
      exact abs_of_nonneg (by positivity)
    · simp only [↓reduceIte, Bool.false_eq_true, zero_div, sub_zero]
      exact abs_of_nonneg (by positivity)
    · exact absurd (hb1.trans hb2.symm) hm
  have htail_le : |∑' j : ℕ, (f₁ (j + (m + 1)) - f₂ (j + (m + 1)))| ≤ 1 / (3 : ℝ) ^ (m + 1) := by
    have hdom_eq : (fun j : ℕ => (2 : ℝ) / (3 : ℝ) ^ (j + (m + 1) + 1)) =
        fun j => (2 / (3 : ℝ) ^ (m + 2)) * ((3 : ℝ)⁻¹ ^ j) := by
      ext j
      have hexp : j + (m + 1) + 1 = j + (m + 2) := by omega
      rw [hexp, pow_add, inv_pow]
      field_simp
    have hdom_sum : Summable (fun j : ℕ => (2 : ℝ) / (3 : ℝ) ^ (j + (m + 1) + 1)) := by
      rw [hdom_eq]
      exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hdom_val : (∑' j : ℕ, (2 : ℝ) / (3 : ℝ) ^ (j + (m + 1) + 1)) = 1 / (3 : ℝ) ^ (m + 1) := by
      rw [hdom_eq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      field_simp
      ring
    have hpt : ∀ j : ℕ, |f₁ (j + (m + 1)) - f₂ (j + (m + 1))| ≤
        (2 : ℝ) / (3 : ℝ) ^ (j + (m + 1) + 1) := by
      intro j
      dsimp only [f₁, f₂]
      cases b₁ (j + (m + 1)) <;> cases b₂ (j + (m + 1)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_div, sub_self, abs_zero, sub_zero,
          zero_sub, abs_neg]
      · positivity
      · exact le_of_eq (abs_of_nonneg (by positivity))
      · exact le_of_eq (abs_of_nonneg (by positivity))
      · positivity
    have habs_sum : Summable (fun j : ℕ => |f₁ (j + (m + 1)) - f₂ (j + (m + 1))|) :=
      hdom_sum.of_nonneg_of_le (fun _ => abs_nonneg _) hpt
    calc
      |∑' j : ℕ, (f₁ (j + (m + 1)) - f₂ (j + (m + 1)))|
        = ‖∑' j : ℕ, (f₁ (j + (m + 1)) - f₂ (j + (m + 1)))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j : ℕ, ‖f₁ (j + (m + 1)) - f₂ (j + (m + 1))‖ :=
            norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using habs_sum)
      _ = ∑' j : ℕ, |f₁ (j + (m + 1)) - f₂ (j + (m + 1))| := by
            simp only [Real.norm_eq_abs]
      _ ≤ ∑' j : ℕ, (2 : ℝ) / (3 : ℝ) ^ (j + (m + 1) + 1) :=
            habs_sum.tsum_le_tsum hpt hdom_sum
      _ = 1 / (3 : ℝ) ^ (m + 1) := hdom_val
  have heq_neg : f₁ m - f₂ m = -(∑' j : ℕ, (f₁ (j + (m + 1)) - f₂ (j + (m + 1)))) := by
    linarith [hdiff0, hsplit, hpref]
  have habs_eq : |f₁ m - f₂ m| = |∑' j : ℕ, (f₁ (j + (m + 1)) - f₂ (j + (m + 1)))| := by
    rw [heq_neg, abs_neg]
  have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ (m + 1) := by positivity
  have htwo : 2 / (3 : ℝ) ^ (m + 1) = 2 * (1 / (3 : ℝ) ^ (m + 1)) := by ring
  linarith

/-- Embed Cantor space `ℕ → Bool` on coordinate `0` of `Ambient (n - 1)` (for `2 < n`). -/
def cantorEmb {n : ℕ} (b : ℕ → Bool) : Ambient (n - 1) :=
  (EuclideanSpace.equiv (Fin (n - 1)) ℝ).symm
    (fun idx : Fin (n - 1) => if idx.val = 0 then cantorReal b else 0)

lemma continuous_cantorEmb {n : ℕ} : Continuous (cantorEmb (n := n)) := by
  unfold cantorEmb
  refine (EuclideanSpace.equiv (Fin (n - 1)) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun idx => ?_
  by_cases h0 : idx.val = 0
  · simp only [h0, ↓reduceIte]; exact continuous_cantorReal
  · simp only [h0, ↓reduceIte]; exact continuous_const

lemma injective_cantorEmb {n : ℕ} (hn : 2 < n) : Function.Injective (cantorEmb (n := n)) := by
  intro b₁ b₂ hEq
  have h0 : (0 : ℕ) < n - 1 := by omega
  have hcoord := congrArg (fun x : Ambient (n - 1) => x.ofLp ⟨0, h0⟩) hEq
  change (if (⟨0, h0⟩ : Fin (n - 1)).val = 0 then cantorReal b₁ else 0) =
    (if (⟨0, h0⟩ : Fin (n - 1)).val = 0 then cantorReal b₂ else 0) at hcoord
  simp only [↓reduceIte] at hcoord
  exact injective_cantorReal hcoord

/-- Homeomorphism from `ℕ → Bool` onto `Set.range (cantorEmb (n := n))`. -/
def cantorHomeo {n : ℕ} (hn : 2 < n) : (ℕ → Bool) ≃ₜ Set.range (cantorEmb (n := n)) :=
  (continuous_cantorEmb.isClosedEmbedding (injective_cantorEmb hn)).toHomeomorph

/-- Binary surjection `ℕ → Bool → [-1, 1]`. -/
def binReal (b : ℕ → Bool) : ℝ :=
  2 * (∑' k : ℕ, (if b k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k + 1)) - 1

private lemma summable_one_div_two_pow :
    Summable (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
  have h1 : Summable (fun k : ℕ => ((2 : ℝ)⁻¹ ^ k)) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine (h1.mul_left (1 / 2 : ℝ)).congr fun k => ?_
  rw [inv_pow, pow_succ']
  field_simp

lemma continuous_binReal : Continuous binReal := by
  unfold binReal
  refine (continuous_const.mul ?_).sub continuous_const
  refine continuous_tsum (fun k => ?_) summable_one_div_two_pow fun k b => ?_
  · have hdisc : Continuous (fun b : ℕ → Bool => if b k then (1 : ℝ) else 0) :=
      (continuous_of_discreteTopology (f := fun x : Bool => if x then (1 : ℝ) else 0)).comp
        (continuous_apply k)
    exact hdisc.div_const _
  · rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs
    · exact le_rfl
    · rw [zero_div]; positivity

private def binRem (y : ℝ) : ℕ → ℝ
  | 0 => y
  | k + 1 => if (1 / 2 : ℝ) ≤ binRem y k then 2 * binRem y k - 1 else 2 * binRem y k

private lemma exists_binUnit {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ b : ℕ → Bool, (∑' k : ℕ, (if b k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k + 1)) = y := by
  let b : ℕ → Bool := fun k => decide ((1 / 2 : ℝ) ≤ binRem y k)
  have hrem_mem : ∀ k : ℕ, 0 ≤ binRem y k ∧ binRem y k ≤ 1 := by
    intro k
    induction k with
    | zero => exact ⟨hy0, hy1⟩
    | succ k ih =>
      simp only [binRem]
      split_ifs with h
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
  have hpart : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, (if b k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k + 1)) +
        binRem y m / (2 : ℝ) ^ m = y := by
    intro m
    induction m with
    | zero => simp [binRem]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hstep : (if b m then (1 : ℝ) else 0) / (2 : ℝ) ^ (m + 1) +
          binRem y (m + 1) / (2 : ℝ) ^ (m + 1) = binRem y m / (2 : ℝ) ^ m := by
        dsimp only [b]
        simp only [binRem]
        by_cases h : (1 / 2 : ℝ) ≤ binRem y m
        · simp only [h, decide_true, ↓reduceIte]
          rw [pow_succ]
          ring
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [pow_succ]
          ring
      linarith
  have hsum : Summable (fun k : ℕ => (if b k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k + 1)) := by
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
      summable_one_div_two_pow
    split_ifs
    · exact le_rfl
    · rw [zero_div]; positivity
  refine ⟨b, ?_⟩
  have htend_rem : Filter.Tendsto (fun m : ℕ => binRem y m / (2 : ℝ) ^ m) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun m => div_nonneg (hrem_mem m).1 (by positivity))
      (fun m => by
        calc binRem y m / (2 : ℝ) ^ m ≤ 1 / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_right (hrem_mem m).2 (by positivity)
          _ = (2 : ℝ)⁻¹ ^ m := by rw [one_div, inv_pow])
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have htend_part : Filter.Tendsto
      (fun m : ℕ => ∑ k ∈ Finset.range m, (if b k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k + 1))
      Filter.atTop (𝓝 y) := by
    have heq : (fun m : ℕ => ∑ k ∈ Finset.range m, (if b k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k + 1)) =
        fun m => y - binRem y m / (2 : ℝ) ^ m := by
      ext m; linarith [hpart m]
    rw [heq]
    simpa using tendsto_const_nhds.sub htend_rem
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend_part

lemma exists_binReal {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : ∃ b : ℕ → Bool, binReal b = x := by
  have hy0 : 0 ≤ (x + 1) / 2 := by linarith [hx.1]
  have hy1 : (x + 1) / 2 ≤ 1 := by linarith [hx.2]
  obtain ⟨b, hb⟩ := exists_binUnit hy0 hy1
  refine ⟨b, ?_⟩
  unfold binReal
  rw [hb]
  ring

/-- Continuous map from Cantor space `ℕ → Bool` onto `Fin n → [-1, 1]^n ⊆ Ambient n`. -/
def surjMat (n : ℕ) (b : ℕ → Bool) : Fin n → Ambient n :=
  fun i => (EuclideanSpace.equiv (Fin n) ℝ).symm (fun j : Fin n =>
    binReal (fun k => b ((i.val * n + j.val) + n * n * k)))

lemma continuous_surjMat (n : ℕ) (i : Fin n) : Continuous (fun b => surjMat n b i) := by
  unfold surjMat
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun j => continuous_binReal.comp ?_
  exact continuous_pi fun k => continuous_apply _

lemma exists_preimage_surjMat {n : ℕ} (hn : 2 < n) (f : Fin n → UnitSphere n) :
    ∃ b : ℕ → Bool, ∀ i : Fin n, surjMat n b i = (f i : Ambient n) := by
  have hcoord : ∀ (i j : Fin n), ((f i : Ambient n).ofLp j) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i j
    have hnorm : ‖(f i : Ambient n)‖ = 1 := by
      rw [← dist_zero_right]
      exact Metric.mem_sphere.mp (f i).2
    have habs : |(f i : Ambient n).ofLp j| ≤ 1 := by
      have h1 : ‖(f i : Ambient n).ofLp j‖ ≤ ‖(f i : Ambient n)‖ :=
        PiLp.norm_apply_le (f i : Ambient n) j
      simpa [Real.norm_eq_abs, hnorm] using h1
    exact abs_le.mp habs
  let bits : Fin n → Fin n → ℕ → Bool := fun i j =>
    Classical.choose (exists_binReal (hcoord i j))
  have hbits : ∀ i j, binReal (bits i j) = (f i : Ambient n).ofLp j := fun i j =>
    Classical.choose_spec (exists_binReal (hcoord i j))
  have hn0 : 0 < n := by omega
  have hnn : 0 < n * n := Nat.mul_pos hn0 hn0
  let b : ℕ → Bool := fun m =>
    let r := m % (n * n)
    have hr : r < n * n := Nat.mod_lt m hnn
    let i : Fin n := ⟨r / n, (Nat.div_lt_iff_lt_mul hn0).mpr hr⟩
    let j : Fin n := ⟨r % n, Nat.mod_lt r hn0⟩
    bits i j (m / (n * n))
  refine ⟨b, fun i => ?_⟩
  ext j
  change binReal (fun k => b ((i.val * n + j.val) + n * n * k)) = (f i : Ambient n).ofLp j
  have hidx : ∀ k : ℕ, b ((i.val * n + j.val) + n * n * k) = bits i j k := by
    intro k
    have hij_lt : i.val * n + j.val < n * n := by
      have hi : i.val + 1 ≤ n := i.isLt
      have hj : j.val < n := j.isLt
      calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left hj _
        _ = (i.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hi
    have hmod : ((i.val * n + j.val) + n * n * k) % (n * n) = i.val * n + j.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hij_lt]
    have hdiv : ((i.val * n + j.val) + n * n * k) / (n * n) = k := by
      rw [Nat.add_mul_div_left _ _ hnn, Nat.div_eq_of_lt hij_lt, zero_add]
    have hq : (i.val * n + j.val) / n = i.val := by
      rw [mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt j.isLt, add_zero]
    have hrem : (i.val * n + j.val) % n = j.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    dsimp only [b]
    simp only [hmod, hdiv, hq, hrem, Fin.eta]
  simp_rw [hidx]
  exact hbits i j

-- === FramePartition ===
/-- Two orthonormal vectors `a, b` span a unit circle of cardinality `𝔠` in `UnitSphere n`. -/
private def circleVec {n : ℕ} (a b : Ambient n) (θ : ℝ) : Ambient n :=
  Real.cos θ • a + Real.sin θ • b

private lemma circleVec_mem_sphere {n : ℕ} {a b : Ambient n}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) (θ : ℝ) :
    circleVec a b θ ∈ Metric.sphere (0 : Ambient n) 1 := by
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖circleVec a b θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [circleVec]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb, hab, hba]
    have hpyth := Real.cos_sq_add_sin_sq θ
    nlinarith
  nlinarith [norm_nonneg (circleVec a b θ)]

private lemma circleVec_injOn {n : ℕ} {a b : Ambient n}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    Set.InjOn (circleVec a b) (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  intro θ₁ h₁ θ₂ h₂ hEq
  have hcos : Real.cos θ₁ = Real.cos θ₂ := by
    have h := congrArg (fun v => ⟪v, a⟫_ℝ) hEq
    dsimp only [circleVec] at h
    rw [inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ha, hba] at h
    linarith
  have hsin : Real.sin θ₁ = Real.sin θ₂ := by
    have h := congrArg (fun v => ⟪v, b⟫_ℝ) hEq
    dsimp only [circleVec] at h
    rw [inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hb, hab] at h
    linarith
  by_cases hle1 : θ₁ ≤ Real.pi <;> by_cases hle2 : θ₂ ≤ Real.pi
  · exact Real.injOn_cos ⟨h₁.1, hle1⟩ ⟨h₂.1, hle2⟩ hcos
  · push Not at hle2
    have hsin1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi h₁.1 hle1
    have hsin2 : Real.sin θ₂ < 0 := by
      have hpos : 0 < Real.sin (θ₂ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h₂.2])
      rw [Real.sin_sub_pi] at hpos
      linarith
    linarith
  · push Not at hle1
    have hsin2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi h₂.1 hle2
    have hsin1 : Real.sin θ₁ < 0 := by
      have hpos : 0 < Real.sin (θ₁ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h₁.2])
      rw [Real.sin_sub_pi] at hpos
      linarith
    linarith
  · push Not at hle1 hle2
    have hcos' : Real.cos (2 * Real.pi - θ₁) = Real.cos (2 * Real.pi - θ₂) := by
      rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub, hcos]
    have heq' := Real.injOn_cos ⟨by linarith [h₁.2], by linarith⟩ ⟨by linarith [h₂.2], by linarith⟩ hcos'
    linarith

private lemma card_Ico_two_pi : #(Set.Ico (0 : ℝ) (2 * Real.pi)) = continuum :=
  Cardinal.mk_Ico_real (by positivity : (0 : ℝ) < 2 * Real.pi)

lemma card_unitSphere {n : ℕ} (hn : 2 < n) : #(UnitSphere n) = continuum := by
  apply le_antisymm
  · have hsub : #(UnitSphere n) ≤ #(Ambient n) := Cardinal.mk_subtype_le _
    have hamb : #(Ambient n) = continuum := by
      have heq : Ambient n ≃ (Fin n → ℝ) := (EuclideanSpace.equiv (Fin n) ℝ).toEquiv
      rw [Cardinal.mk_congr heq]
      have hfin : ∀ m : ℕ, 1 ≤ m → #(Fin m → ℝ) = continuum := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk : k = 0
          · subst hk
            have e1 : (Fin 1 → ℝ) ≃ ℝ := Equiv.funUnique (Fin 1) ℝ
            rw [Cardinal.mk_congr e1, Cardinal.mk_real]
          · let e2 : (Fin (k + 1) → ℝ) ≃ ℝ × (Fin k → ℝ) :=
              { toFun := fun g => (g 0, fun i => g i.succ)
                invFun := fun p => Fin.cons p.1 p.2
                left_inv := fun g => by
                  ext i
                  refine Fin.cases ?_ (fun j => ?_) i <;> simp
                right_inv := fun ⟨x, g⟩ => by ext <;> simp }
            rw [Cardinal.mk_congr e2, Cardinal.mk_prod, Cardinal.mk_real, ih (by omega)]
            simp [Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_continuum)]
      exact hfin n (by omega)
    exact hsub.trans hamb.le
  · let e0 : Ambient n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    let e1 : Ambient n := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have he1 : ‖e1‖ = 1 := by simp [e1]
    have h01 : ⟪e0, e1⟫_ℝ = 0 := by
      simp [e0, e1, EuclideanSpace.inner_single_left]
    let g : Set.Ico (0 : ℝ) (2 * Real.pi) → UnitSphere n := fun θ =>
      ⟨circleVec e0 e1 θ.1, circleVec_mem_sphere he0 he1 h01 θ.1⟩
    have hginj : Function.Injective g := fun θ₁ θ₂ h =>
      Subtype.ext (circleVec_injOn he0 he1 h01 θ₁.2 θ₂.2 (congrArg Subtype.val h))
    rw [← card_Ico_two_pi]
    exact Cardinal.mk_le_of_injective hginj

/-- Given `< 𝔠` forbidden sphere points `U` and `v₀ ∉ U`, complete `v₀` to an orthonormal
`n`-frame of `Ambient n` completely disjoint from `U`. -/
lemma exists_orthonormal_frame_disjoint {n : ℕ} (hn : 2 < n)
    (U : Set (UnitSphere n)) (hU : #U < continuum)
    (v₀ : UnitSphere n) (hv₀ : v₀ ∉ U) :
    ∃ f : Fin n → UnitSphere n,
      f ⟨0, by omega⟩ = v₀ ∧
      (∀ i j : Fin n, i ≠ j → ⟪(f i : Ambient n), (f j : Ambient n)⟫_ℝ = 0) ∧
      ∀ i : Fin n, f i ∉ U := by
  have hbuild : ∀ (k : ℕ) (hk1 : 1 ≤ k), k ≤ n - 2 →
      ∃ v : Fin k → UnitSphere n,
        v ⟨0, by omega⟩ = v₀ ∧
        (∀ i j : Fin k, i ≠ j → ⟪(v i : Ambient n), (v j : Ambient n)⟫_ℝ = 0) ∧
        ∀ i : Fin k, v i ∉ U := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨fun _ => v₀, rfl, fun i j hij => absurd (Fin.ext (by omega)) hij, fun _ => hv₀⟩
      · obtain ⟨v, hv0, hv_orth, hv_notU⟩ := ih (by omega) (by omega)
        let S : Submodule ℝ (Ambient n) := Submodule.span ℝ (Set.range fun i : Fin m => (v i : Ambient n))
        have hdimS : Module.finrank ℝ S ≤ m := by
          have h1 := finrank_span_le_card (R := ℝ) (Set.range fun i : Fin m => (v i : Ambient n))
          have h2 : (Set.range fun i : Fin m => (v i : Ambient n)).toFinset.card ≤ m := by
            simpa [Fintype.card_fin] using (Finset.card_image_le (f := fun i : Fin m => (v i : Ambient n))
              (s := Finset.univ))
          exact h1.trans (by simpa [Set.toFinset_card] using h2)
        have hdim_sum : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = n := by
          simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal S
        have hdimP : 2 ≤ Module.finrank ℝ Sᗮ := by omega
        let bP := stdOrthonormalBasis ℝ Sᗮ
        let a : Ambient n := (bP ⟨0, by omega⟩ : Ambient n)
        let b : Ambient n := (bP ⟨1, by omega⟩ : Ambient n)
        have ha1 : ‖a‖ = 1 := bP.orthonormal.1 ⟨0, by omega⟩
        have hb1 : ‖b‖ = 1 := bP.orthonormal.1 ⟨1, by omega⟩
        have hab : ⟪a, b⟫_ℝ = 0 := by
          have hne : (⟨0, by omega⟩ : Fin (Module.finrank ℝ Sᗮ)) ≠ ⟨1, by omega⟩ := by simp
          exact bP.orthonormal.2 hne
        have ha_orth : ∀ i : Fin m, ⟪(v i : Ambient n), a⟫_ℝ = 0 := fun i =>
          (bP ⟨0, by omega⟩).2 _ (Submodule.subset_span ⟨i, rfl⟩)
        have hb_orth : ∀ i : Fin m, ⟪(v i : Ambient n), b⟫_ℝ = 0 := fun i =>
          (bP ⟨1, by omega⟩).2 _ (Submodule.subset_span ⟨i, rfl⟩)
        let γ : Set.Ico (0 : ℝ) (2 * Real.pi) → UnitSphere n := fun θ =>
          ⟨circleVec a b θ.1, circleVec_mem_sphere ha1 hb1 hab θ.1⟩
        have hγ_inj : Function.Injective γ := fun θ₁ θ₂ h =>
          Subtype.ext (circleVec_injOn ha1 hb1 hab θ₁.2 θ₂.2 (congrArg Subtype.val h))
        have hbad_lt : #(γ ⁻¹' U) < #(Set.Ico (0 : ℝ) (2 * Real.pi)) := by
          rw [card_Ico_two_pi]
          have hle : #(γ ⁻¹' U) ≤ #U := by
            refine Cardinal.mk_le_of_injective (f := fun x : γ ⁻¹' U => (⟨γ x.1, x.2⟩ : U)) ?_
            intro x₁ x₂ h
            exact Subtype.ext (hγ_inj (congrArg Subtype.val h))
          exact lt_of_le_of_lt hle hU
        have hex_good : ∃ θ : Set.Ico (0 : ℝ) (2 * Real.pi), γ θ ∉ U := by
          by_contra hall
          push Not at hall
          have heq : (γ ⁻¹' U) = Set.univ := Set.eq_univ_of_forall hall
          have hcard : #(γ ⁻¹' U) = #(Set.Ico (0 : ℝ) (2 * Real.pi)) := by
            rw [heq, Cardinal.mk_univ]
          exact ne_of_lt hbad_lt hcard
        obtain ⟨θ, hθ⟩ := hex_good
        let v' : Fin (m + 1) → UnitSphere n := Fin.snoc v (γ θ)
        refine ⟨v', ?_, ?_, ?_⟩
        · have h0lt : (⟨0, by omega⟩ : Fin (m + 1)) = (⟨0, by omega⟩ : Fin m).castSucc := rfl
          rw [h0lt]
          dsimp only [v']
          rw [Fin.snoc_castSucc]
          exact hv0
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
            simp only [v', Fin.snoc_last, Fin.snoc_castSucc, γ, circleVec]
            rw [real_inner_comm, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              ha_orth j', hb_orth j', mul_zero, mul_zero, add_zero]
          · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
            · simp only [v', Fin.snoc_last, Fin.snoc_castSucc, γ, circleVec]
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
                ha_orth i', hb_orth i', mul_zero, mul_zero, add_zero]
            · simp only [v', Fin.snoc_castSucc]
              exact hv_orth i' j' (fun h => hij' (congrArg Fin.castSucc h))
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simpa [v'] using hθ
          · simpa [v'] using hv_notU i'
  obtain ⟨v, hv0, hv_orth, hv_notU⟩ := hbuild (n - 2) (by omega) le_rfl
  let S : Submodule ℝ (Ambient n) := Submodule.span ℝ (Set.range fun i : Fin (n - 2) => (v i : Ambient n))
  have hdimS : Module.finrank ℝ S ≤ n - 2 := by
    have h1 := finrank_span_le_card (R := ℝ) (Set.range fun i : Fin (n - 2) => (v i : Ambient n))
    have h2 : (Set.range fun i : Fin (n - 2) => (v i : Ambient n)).toFinset.card ≤ n - 2 := by
      simpa [Fintype.card_fin] using (Finset.card_image_le (f := fun i : Fin (n - 2) => (v i : Ambient n))
        (s := Finset.univ))
    exact h1.trans (by simpa [Set.toFinset_card] using h2)
  have hdim_sum : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = n := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal S
  have hdimP : 2 ≤ Module.finrank ℝ Sᗮ := by omega
  let bP := stdOrthonormalBasis ℝ Sᗮ
  let a : Ambient n := (bP ⟨0, by omega⟩ : Ambient n)
  let b : Ambient n := (bP ⟨1, by omega⟩ : Ambient n)
  have ha1 : ‖a‖ = 1 := bP.orthonormal.1 ⟨0, by omega⟩
  have hb1 : ‖b‖ = 1 := bP.orthonormal.1 ⟨1, by omega⟩
  have hab : ⟪a, b⟫_ℝ = 0 := by
    have hne : (⟨0, by omega⟩ : Fin (Module.finrank ℝ Sᗮ)) ≠ ⟨1, by omega⟩ := by simp
    exact bP.orthonormal.2 hne
  have ha_orth : ∀ i : Fin (n - 2), ⟪(v i : Ambient n), a⟫_ℝ = 0 := fun i =>
    (bP ⟨0, by omega⟩).2 _ (Submodule.subset_span ⟨i, rfl⟩)
  have hb_orth : ∀ i : Fin (n - 2), ⟪(v i : Ambient n), b⟫_ℝ = 0 := fun i =>
    (bP ⟨1, by omega⟩).2 _ (Submodule.subset_span ⟨i, rfl⟩)
  let γ₁ : Set.Ico (0 : ℝ) (2 * Real.pi) → UnitSphere n := fun θ =>
    ⟨circleVec a b θ.1, circleVec_mem_sphere ha1 hb1 hab θ.1⟩
  let γ₂ : Set.Ico (0 : ℝ) (2 * Real.pi) → UnitSphere n := fun θ =>
    ⟨circleVec b (-a) θ.1,
      circleVec_mem_sphere hb1 (by simpa using ha1) (by rw [inner_neg_right, real_inner_comm, hab, neg_zero]) θ.1⟩
  have hγ₁_inj : Function.Injective γ₁ := fun θ₁ θ₂ h =>
    Subtype.ext (circleVec_injOn ha1 hb1 hab θ₁.2 θ₂.2 (congrArg Subtype.val h))
  have hγ₂_inj : Function.Injective γ₂ := fun θ₁ θ₂ h =>
    Subtype.ext (circleVec_injOn hb1 (by simpa using ha1)
      (by rw [inner_neg_right, real_inner_comm, hab, neg_zero]) θ₁.2 θ₂.2 (congrArg Subtype.val h))
  have hbad1 : #(γ₁ ⁻¹' U) < continuum := by
    have hle : #(γ₁ ⁻¹' U) ≤ #U :=
      Cardinal.mk_le_of_injective (f := fun x : γ₁ ⁻¹' U => (⟨γ₁ x.1, x.2⟩ : U))
        fun x₁ x₂ h => Subtype.ext (hγ₁_inj (congrArg Subtype.val h))
    exact lt_of_le_of_lt hle hU
  have hbad2 : #(γ₂ ⁻¹' U) < continuum := by
    have hle : #(γ₂ ⁻¹' U) ≤ #U :=
      Cardinal.mk_le_of_injective (f := fun x : γ₂ ⁻¹' U => (⟨γ₂ x.1, x.2⟩ : U))
        fun x₁ x₂ h => Subtype.ext (hγ₂_inj (congrArg Subtype.val h))
    exact lt_of_le_of_lt hle hU
  have hunion_lt : #((γ₁ ⁻¹' U) ∪ (γ₂ ⁻¹' U) : Set (Set.Ico (0 : ℝ) (2 * Real.pi))) <
      #(Set.Ico (0 : ℝ) (2 * Real.pi)) := by
    rw [card_Ico_two_pi]
    have h1 := Cardinal.mk_union_le (γ₁ ⁻¹' U) (γ₂ ⁻¹' U)
    exact lt_of_le_of_lt h1 (Cardinal.add_lt_of_lt (le_of_lt Cardinal.aleph0_lt_continuum) hbad1 hbad2)
  have hex_good : ∃ θ : Set.Ico (0 : ℝ) (2 * Real.pi), γ₁ θ ∉ U ∧ γ₂ θ ∉ U := by
    by_contra hall
    push Not at hall
    have heq : ((γ₁ ⁻¹' U) ∪ (γ₂ ⁻¹' U) : Set (Set.Ico (0 : ℝ) (2 * Real.pi))) = Set.univ := by
      ext θ
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
      by_cases h1 : γ₁ θ ∈ U
      · exact Or.inl h1
      · exact Or.inr (hall θ h1)
    have hcard : #((γ₁ ⁻¹' U) ∪ (γ₂ ⁻¹' U) : Set (Set.Ico (0 : ℝ) (2 * Real.pi))) =
        #(Set.Ico (0 : ℝ) (2 * Real.pi)) := by
      rw [heq, Cardinal.mk_univ]
    exact ne_of_lt hunion_lt hcard
  obtain ⟨θ, hθ₁, hθ₂⟩ := hex_good
  have hγ12_orth : ⟪(γ₁ θ : Ambient n), (γ₂ θ : Ambient n)⟫_ℝ = 0 := by
    have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
    dsimp only [γ₁, γ₂, circleVec]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ha1, hb1, hab, hba]
    ring
  have hγ1_orth_v : ∀ i : Fin (n - 2), ⟪(v i : Ambient n), (γ₁ θ : Ambient n)⟫_ℝ = 0 := fun i => by
    dsimp only [γ₁, circleVec]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ha_orth i, hb_orth i,
      mul_zero, mul_zero, add_zero]
  have hγ2_orth_v : ∀ i : Fin (n - 2), ⟪(v i : Ambient n), (γ₂ θ : Ambient n)⟫_ℝ = 0 := fun i => by
    dsimp only [γ₂, circleVec]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right,
      hb_orth i, ha_orth i, neg_zero, mul_zero, mul_zero, add_zero]
  let f : Fin n → UnitSphere n := fun i =>
    if h1 : i.val < n - 2 then v ⟨i.val, h1⟩
    else if i.val = n - 2 then γ₁ θ
    else γ₂ θ
  refine ⟨f, ?_, ?_, ?_⟩
  · dsimp only [f]
    have h0lt : (0 : ℕ) < n - 2 := by omega
    simpa [h0lt] using hv0
  · intro i j hij
    dsimp only [f]
    by_cases hi1 : i.val < n - 2
    · rw [dif_pos hi1]
      by_cases hj1 : j.val < n - 2
      · rw [dif_pos hj1]
        exact hv_orth ⟨i.val, hi1⟩ ⟨j.val, hj1⟩ fun h =>
          hij (Fin.ext (by simpa using congrArg Fin.val h))
      · rw [dif_neg hj1]
        by_cases hj2 : j.val = n - 2
        · rw [if_pos hj2]; exact hγ1_orth_v ⟨i.val, hi1⟩
        · rw [if_neg hj2]; exact hγ2_orth_v ⟨i.val, hi1⟩
    · rw [dif_neg hi1]
      by_cases hi2 : i.val = n - 2
      · rw [if_pos hi2]
        by_cases hj1 : j.val < n - 2
        · rw [dif_pos hj1, real_inner_comm]; exact hγ1_orth_v ⟨j.val, hj1⟩
        · rw [dif_neg hj1]
          by_cases hj2 : j.val = n - 2
          · exact absurd (Fin.ext (by omega)) hij
          · rw [if_neg hj2]; exact hγ12_orth
      · rw [if_neg hi2]
        by_cases hj1 : j.val < n - 2
        · rw [dif_pos hj1, real_inner_comm]; exact hγ2_orth_v ⟨j.val, hj1⟩
        · rw [dif_neg hj1]
          by_cases hj2 : j.val = n - 2
          · rw [if_pos hj2, real_inner_comm]; exact hγ12_orth
          · exact absurd (Fin.ext (by omega : i.val = j.val)) hij
  · intro i
    dsimp only [f]
    split_ifs with h1 h2
    · exact hv_notU ⟨i.val, h1⟩
    · exact hθ₁
    · exact hθ₂

/-- Partition `UnitSphere n` into disjoint orthonormal `n`-frames by well-founded recursion
along a well-ordering of `UnitSphere n` of initial ordinal `𝔠.ord`. -/
lemma exists_frame_partition {n : ℕ} (hn : 2 < n) :
    ∃ (T : Type) (F : T → Fin n → UnitSphere n),
      (∀ t i j, i ≠ j → ⟪(F t i : Ambient n), (F t j : Ambient n)⟫_ℝ = 0) ∧
      Function.Bijective (fun p : T × Fin n => F p.1 p.2) := by
  obtain ⟨r, hr_wo, hr_type⟩ := Cardinal.exists_ord_eq (UnitSphere n)
  let step : (v : UnitSphere n) →
      ((w : UnitSphere n) → r w v → Option (Fin n → UnitSphere n)) →
      Option (Fin n → UnitSphere n) := fun v rec =>
    let U : Set (UnitSphere n) :=
      ⋃ (w : {w : UnitSphere n // r w v}),
        match rec w.1 w.2 with
        | none => ∅
        | some f => Set.range f
    if hv : v ∉ U then
      if hU : #U < continuum then
        some (Classical.choose (exists_orthonormal_frame_disjoint hn U hU v hv))
      else none
    else none
  let frameAt : UnitSphere n → Option (Fin n → UnitSphere n) :=
    hr_wo.wf.fix step
  have hframeAt_eq : ∀ v : UnitSphere n, frameAt v = step v (fun w _ => frameAt w) :=
    fun v => hr_wo.wf.fix_eq step v
  let usedBefore : UnitSphere n → Set (UnitSphere n) := fun v =>
    ⋃ (w : {w : UnitSphere n // r w v}),
      match frameAt w.1 with
      | none => ∅
      | some f => Set.range f
  have hused_card : ∀ v : UnitSphere n, #(usedBefore v) < continuum := by
    intro v
    have hpred_lt : #{w : UnitSphere n // r w v} < continuum := by
      have h1 : (Ordinal.typein r v).card < #(UnitSphere n) := by
        rw [← Cardinal.lt_ord, hr_type]
        exact Ordinal.typein_lt_type r v
      rw [card_unitSphere hn] at h1
      have h2 : #{w : UnitSphere n // r w v} = (Ordinal.typein r v).card := by
        rw [← Ordinal.card_typein (r := r) v]
      rwa [h2]
    have hbound : #(usedBefore v) ≤ #{w : UnitSphere n // r w v} * (n : Cardinal.{0}) := by
      refine (Cardinal.mk_iUnion_le _).trans ?_
      refine mul_le_mul' le_rfl (ciSup_le' fun w => ?_)
      cases h : frameAt w.1 with
      | none => simp
      | some f =>
        have h1 : #(Set.range f) ≤ #(Fin n) := Cardinal.mk_range_le
        simpa [Cardinal.mk_fin] using h1
    have hmul : #{w : UnitSphere n // r w v} * (n : Cardinal.{0}) < continuum :=
      Cardinal.mul_lt_of_lt (le_of_lt Cardinal.aleph0_lt_continuum) hpred_lt
        (lt_trans (Cardinal.natCast_lt_aleph0 (n := n)) Cardinal.aleph0_lt_continuum)
    exact lt_of_le_of_lt hbound hmul
  have hframe_spec : ∀ (v : UnitSphere n) (f : Fin n → UnitSphere n),
      frameAt v = some f →
      f ⟨0, by omega⟩ = v ∧
      (∀ i j : Fin n, i ≠ j → ⟪(f i : Ambient n), (f j : Ambient n)⟫_ℝ = 0) ∧
      ∀ i : Fin n, f i ∉ usedBefore v := by
    intro v f hf
    rw [hframeAt_eq v] at hf
    dsimp only [step] at hf
    by_cases hv : v ∉ usedBefore v
    · have hU : #(usedBefore v) < continuum := hused_card v
      rw [dif_pos hv, dif_pos hU] at hf
      have hEq : Classical.choose (exists_orthonormal_frame_disjoint hn (usedBefore v) hU v hv) = f :=
        Option.some.inj hf
      have hsp := Classical.choose_spec (exists_orthonormal_frame_disjoint hn (usedBefore v) hU v hv)
      rwa [hEq] at hsp
    · rw [dif_neg hv] at hf
      cases hf
  have hframe_some : ∀ v : UnitSphere n, v ∉ usedBefore v →
      ∃ f : Fin n → UnitSphere n, frameAt v = some f ∧ f ⟨0, by omega⟩ = v := by
    intro v hv
    have hU : #(usedBefore v) < continuum := hused_card v
    let f := Classical.choose (exists_orthonormal_frame_disjoint hn (usedBefore v) hU v hv)
    have hf : frameAt v = some f := by
      rw [hframeAt_eq v]
      dsimp only [step]
      rw [dif_pos hv, dif_pos hU]
    have hsp := Classical.choose_spec (exists_orthonormal_frame_disjoint hn (usedBefore v) hU v hv)
    exact ⟨f, hf, hsp.1⟩
  let T : Type := {v : UnitSphere n // (frameAt v).isSome}
  let F : T → Fin n → UnitSphere n := fun t => Option.get (frameAt t.1) t.2
  have hF_eq : ∀ t : T, frameAt t.1 = some (F t) := fun t => (Option.some_get t.2).symm
  refine ⟨T, F, ?_, ?_, ?_⟩
  · intro t i j hij
    obtain ⟨_, horth, _⟩ := hframe_spec t.1 (F t) (hF_eq t)
    exact horth i j hij
  · intro ⟨t₁, i₁⟩ ⟨t₂, i₂⟩ hEq
    dsimp only at hEq
    by_cases hlt : r t₁.1 t₂.1
    · exfalso
      obtain ⟨_, _, hnotU⟩ := hframe_spec t₂.1 (F t₂) (hF_eq t₂)
      have hmem : F t₁ i₁ ∈ usedBefore t₂.1 := by
        refine Set.mem_iUnion.mpr ⟨⟨t₁.1, hlt⟩, ?_⟩
        rw [hF_eq t₁]
        exact ⟨i₁, rfl⟩
      rw [hEq] at hmem
      exact hnotU i₂ hmem
    · by_cases hgt : r t₂.1 t₁.1
      · exfalso
        obtain ⟨_, _, hnotU⟩ := hframe_spec t₁.1 (F t₁) (hF_eq t₁)
        have hmem : F t₂ i₂ ∈ usedBefore t₁.1 := by
          refine Set.mem_iUnion.mpr ⟨⟨t₂.1, hgt⟩, ?_⟩
          rw [hF_eq t₂]
          exact ⟨i₂, rfl⟩
        rw [← hEq] at hmem
        exact hnotU i₁ hmem
      · have heq : t₁.1 = t₂.1 := hr_wo.trichotomous t₁.1 t₂.1 hlt hgt
        have ht : t₁ = t₂ := Subtype.ext heq
        subst ht
        have hi : i₁ = i₂ := by
          by_contra hne
          obtain ⟨_, horth, _⟩ := hframe_spec t₁.1 (F t₁) (hF_eq t₁)
          have h0 := horth i₁ i₂ hne
          rw [hEq, real_inner_self_eq_norm_sq] at h0
          have h1 : ‖(F t₁ i₂ : Ambient n)‖ = 1 := by
            rw [← dist_zero_right]
            exact Metric.mem_sphere.mp (F t₁ i₂).2
          rw [h1] at h0
          norm_num at h0
        subst hi
        rfl
  · intro v
    by_cases hmem : v ∈ usedBefore v
    · obtain ⟨⟨w, _⟩, hw⟩ := Set.mem_iUnion.mp hmem
      cases hfr : frameAt w with
      | none => simp [hfr] at hw
      | some f =>
        rw [hfr] at hw
        obtain ⟨i, hi⟩ := hw
        have hisSome : (frameAt w).isSome := by rw [hfr]; rfl
        refine ⟨(⟨w, hisSome⟩, i), ?_⟩
        have hF : F ⟨w, hisSome⟩ = f := Option.some.inj ((hF_eq ⟨w, hisSome⟩).symm.trans hfr)
        dsimp only
        rw [hF, hi]
    · obtain ⟨f, hfr, hf0⟩ := hframe_some v hmem
      have hisSome : (frameAt v).isSome := by rw [hfr]; rfl
      refine ⟨(⟨v, hisSome⟩, ⟨0, by omega⟩), ?_⟩
      have hF : F ⟨v, hisSome⟩ = f := Option.some.inj ((hF_eq ⟨v, hisSome⟩).symm.trans hfr)
      dsimp only
      rw [hF, hf0]

-- === Main ===
lemma main_proof :
    ∀ n : ℕ, 2 < n →
      ∃ (domain : Set (Ambient (n - 1))) (maps : Fin n → domain → UnitSphere n),
        (∀ i, Continuous (maps i) ∧ Function.Bijective (maps i)) ∧
          ∀ (x : domain) (i j : Fin n), i ≠ j →
            ⟪(maps i x : Ambient n), (maps j x : Ambient n)⟫_ℝ = 0 := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨T, F, hF_orth, hF_bij⟩ := exists_frame_partition hn
  -- Cyclic shifts of every orthonormal frame in the partition
  let shiftFrame : T × Fin n → Fin n → UnitSphere n := fun p i => F p.1 (p.2 + i)
  have hshift_bij : ∀ i : Fin n, Function.Bijective (fun p : T × Fin n => shiftFrame p i) := by
    intro i
    have hrot : Function.Bijective (fun p : T × Fin n => (p.1, p.2 + i)) := by
      refine ⟨fun ⟨t₁, k₁⟩ ⟨t₂, k₂⟩ h => ?_, fun ⟨t, k⟩ => ⟨(t, k - i), by simp⟩⟩
      have h1 : t₁ = t₂ := congrArg Prod.fst h
      have h2 : k₁ + i = k₂ + i := congrArg Prod.snd h
      exact Prod.ext h1 (add_right_cancel h2)
    exact hF_bij.comp hrot
  -- Lift each shifted frame to a Cantor bitstream via surjMat
  let code : T × Fin n → (ℕ → Bool) := fun p =>
    Classical.choose (exists_preimage_surjMat hn (shiftFrame p))
  have hcode : ∀ (p : T × Fin n) (i : Fin n), surjMat n (code p) i = (shiftFrame p i : Ambient n) :=
    fun p => Classical.choose_spec (exists_preimage_surjMat hn (shiftFrame p))
  let pos : T × Fin n → Ambient (n - 1) := fun p => cantorEmb (n := n) (code p)
  have hpos_inj : Function.Injective pos := by
    intro p₁ p₂ hEq
    have hcode_eq : code p₁ = code p₂ := injective_cantorEmb hn hEq
    have h0 : shiftFrame p₁ 0 = shiftFrame p₂ 0 := Subtype.ext (by
      rw [← hcode p₁ 0, ← hcode p₂ 0, hcode_eq])
    exact (hshift_bij 0).1 h0
  let domain : Set (Ambient (n - 1)) := Set.range pos
  have hdom_sub : ∀ x : domain, x.1 ∈ Set.range (cantorEmb (n := n)) := by
    rintro ⟨_, p, rfl⟩
    exact ⟨code p, rfl⟩
  let toCode : domain → (ℕ → Bool) := fun x =>
    (cantorHomeo hn).symm ⟨x.1, hdom_sub x⟩
  have htoCode_cont : Continuous toCode := by
    refine (cantorHomeo hn).symm.continuous.comp ?_
    exact continuous_subtype_val.subtype_mk hdom_sub
  have htoCode_pos : ∀ p : T × Fin n, toCode ⟨pos p, ⟨p, rfl⟩⟩ = code p := by
    intro p
    dsimp only [toCode]
    exact (cantorHomeo hn).symm_apply_apply (code p)
  have hmem_sphere : ∀ (i : Fin n) (x : domain),
      surjMat n (toCode x) i ∈ Metric.sphere (0 : Ambient n) 1 := by
    intro i ⟨y, p, hp⟩
    subst hp
    rw [htoCode_pos p, hcode p i]
    exact (shiftFrame p i).2
  let maps : Fin n → domain → UnitSphere n := fun i x =>
    ⟨surjMat n (toCode x) i, hmem_sphere i x⟩
  have hmaps_pos : ∀ (i : Fin n) (p : T × Fin n), maps i ⟨pos p, ⟨p, rfl⟩⟩ = shiftFrame p i := by
    intro i p
    apply Subtype.ext
    dsimp only [maps]
    rw [htoCode_pos p, hcode p i]
  refine ⟨domain, maps, fun i => ⟨?_, ?_⟩, ?_⟩
  · -- Continuity of maps i
    exact ((continuous_surjMat n i).comp htoCode_cont).subtype_mk (hmem_sphere i)
  · -- Bijectivity of maps i
    let eDom : T × Fin n → domain := fun p => ⟨pos p, ⟨p, rfl⟩⟩
    have heDom_bij : Function.Bijective eDom :=
      ⟨fun p₁ p₂ h => hpos_inj (congrArg Subtype.val h), fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
    have hcomp : (maps i ∘ eDom) = fun p => shiftFrame p i := funext (hmaps_pos i)
    constructor
    · intro x₁ x₂ hEq
      obtain ⟨p₁, rfl⟩ := heDom_bij.2 x₁
      obtain ⟨p₂, rfl⟩ := heDom_bij.2 x₂
      have hp : p₁ = p₂ := (hshift_bij i).1 (by
        have h1 : (maps i ∘ eDom) p₁ = (maps i ∘ eDom) p₂ := hEq
        rwa [hcomp] at h1)
      rw [hp]
    · intro v
      obtain ⟨p, hp⟩ := (hshift_bij i).2 v
      exact ⟨eDom p, by rw [← hp]; exact hmaps_pos i p⟩
  · -- Pointwise orthogonality
    intro ⟨y, p, hp⟩ i j hij
    subst hp
    rw [hmaps_pos i p, hmaps_pos j p]
    exact hF_orth p.1 (p.2 + i) (p.2 + j) (fun h => hij (add_left_cancel h))

end

end MO122200

theorem OMA.solution : type_of% @OMA.S_mo_122200.main :=
  MO122200.main_proof
