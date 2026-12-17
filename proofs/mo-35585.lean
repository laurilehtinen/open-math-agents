import OMAStatements.S_mo_35585

namespace MO35585

open Filter Topology

noncomputable section

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

lemma l2_summable_sq (x : L2) : Summable (fun n : ℕ => (x n) ^ 2) := by
  have h := (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma l2_norm_sq (x : L2) : ‖x‖ ^ 2 = ∑' n : ℕ, (x n) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
  simpa [Real.norm_eq_abs, sq_abs] using h

lemma l2_eval_continuous (n : ℕ) : Continuous (fun x : L2 => x n) := by
  refine LipschitzWith.continuous (K := 1) ?_
  intro x y
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : ((x - y) n) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [l2_norm_sq]
    exact (l2_summable_sq (x - y)).le_tsum n (fun _ _ => sq_nonneg _)
  have h1 : |x n - y n| ^ 2 ≤ ‖x - y‖ ^ 2 := by
    simpa [lp.coeFn_sub, Pi.sub_apply, sq_abs] using hsq
  have h2 : |x n - y n| ≤ ‖x - y‖ := by
    nlinarith [abs_nonneg (x n - y n), norm_nonneg (x - y)]
  simpa [Real.norm_eq_abs] using h2

def l2Mk (f : ℕ → ℝ) (hf : Summable (fun n : ℕ => (f n) ^ 2)) : L2 :=
  ⟨f, memℓp_gen (by
    simpa [Real.norm_eq_abs, sq_abs] using hf)⟩

@[simp]
lemma l2Mk_apply (f : ℕ → ℝ) (hf : Summable (fun n : ℕ => (f n) ^ 2)) (n : ℕ) :
    l2Mk f hf n = f n := rfl

lemma l2_ext {x y : L2} (h : ∀ n, x n = y n) : x = y :=
  Subtype.ext (funext h)

def Dset : Set ℝ :=
  {0} ∪ Set.range fun k : ℕ => ((k : ℝ) + 1)⁻¹

lemma zero_mem_Dset : (0 : ℝ) ∈ Dset := Or.inl rfl

lemma inv_succ_mem_Dset (k : ℕ) : ((k : ℝ) + 1)⁻¹ ∈ Dset := Or.inr ⟨k, rfl⟩

lemma Dset_countable : Dset.Countable :=
  (Set.countable_singleton 0).union (Set.countable_range _)

lemma Dset_isTotallyDisconnected : IsTotallyDisconnected Dset :=
  Dset_countable.isTotallyDisconnected

lemma Dset_isClosed : IsClosed Dset := by
  rw [← isSeqClosed_iff_isClosed]
  intro a y ha hlim
  by_cases hy : y = 0
  · rw [hy]
    exact zero_mem_Dset
  · have hpos : 0 < |y| := abs_pos.2 hy
    have hev : ∀ᶠ m in atTop, |a m - y| < |y| / 2 := by
      have hdist : Tendsto (fun m => dist (a m) y) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.1 hlim
      exact (tendsto_order.1 hdist).2 (|y| / 2) (half_pos hpos)
    rcases eventually_atTop.1 hev with ⟨N, hN⟩
    have hnz : ∀ m ≥ N, ∃ k : ℕ, a m = ((k : ℝ) + 1)⁻¹ ∧ (k : ℝ) + 1 < 2 / |y| := by
      intro m hm
      have hlt := hN m hm
      have hhalf : |y| / 2 < |a m| := by
        have htri : |y| ≤ |a m| + |a m - y| := by
          have := abs_add_le (a m) (y - a m)
          rw [add_sub_cancel, abs_sub_comm] at this
          exact this
        linarith
      rcases ha m with h0 | ⟨k, hk⟩
      · exfalso
        rw [Set.mem_singleton_iff] at h0
        rw [h0, abs_zero] at hhalf
        linarith
      · refine ⟨k, hk.symm, ?_⟩
        rw [← hk, abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1))] at hhalf
        have h1 : (|y| / 2) * ((k : ℝ) + 1) < 1 := by
          have hposk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          calc (|y| / 2) * ((k : ℝ) + 1) < ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1) :=
                mul_lt_mul_of_pos_right hhalf hposk
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hposk)
        have h2 : (k : ℝ) + 1 < 2 / |y| := by
          rw [lt_div_iff₀ hpos]
          linarith
        exact h2
    obtain ⟨B, hB⟩ := exists_nat_gt (2 / |y|)
    let idx : ℕ → Fin (B + 1) := fun j =>
      let k := (hnz (N + j) (Nat.le_add_right N j)).choose
      ⟨k, by
        have hklt := (hnz (N + j) (Nat.le_add_right N j)).choose_spec.2
        have hkb : (k : ℝ) < (B : ℝ) := by linarith
        exact Nat.lt_succ_of_lt (Nat.cast_lt.1 hkb)⟩
    obtain ⟨k0, hinf⟩ := Finite.exists_infinite_fiber idx
    have hfreq : ∀ M : ℕ, ∃ j ≥ M, idx j = k0 := by
      intro M
      by_contra h
      push Not at h
      have hsub : idx ⁻¹' {k0} ⊆ (Finset.range M : Set ℕ) := by
        intro j hj
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hj
        by_contra hlt
        simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hlt
        exact h j hlt hj
      exact (Set.infinite_coe_iff.1 hinf) ((Finset.range M).finite_toSet.subset hsub)
    have hval : ∀ j : ℕ, idx j = k0 → a (N + j) = ((k0.val : ℝ) + 1)⁻¹ := by
      intro j hj
      have hspec := (hnz (N + j) (Nat.le_add_right N j)).choose_spec.1
      have hkeq : (hnz (N + j) (Nat.le_add_right N j)).choose = k0.val :=
        congrArg Fin.val hj
      rw [hspec, hkeq]
    have hsub_eq : y = ((k0.val : ℝ) + 1)⁻¹ := by
      by_contra hne
      have hd : 0 < dist y ((k0.val : ℝ) + 1)⁻¹ := dist_pos.2 hne
      have hev2 := (tendsto_order.1 (tendsto_iff_dist_tendsto_zero.1 hlim)).2 _ hd
      rcases eventually_atTop.1 hev2 with ⟨M, hM⟩
      rcases hfreq M with ⟨j, hj, hkj⟩
      have h1 := hM (N + j) (by omega)
      rw [hval j hkj, dist_comm] at h1
      exact lt_irrefl _ h1
    rw [hsub_eq]
    exact inv_succ_mem_Dset k0.val

def Ec : Set L2 := {x | ∀ n, x n ∈ Dset}

lemma Ec_isClosed : IsClosed Ec := by
  have heq : Ec = ⋂ n : ℕ, (fun x : L2 => x n) ⁻¹' Dset := by
    ext x
    simp [Ec]
  rw [heq]
  exact isClosed_iInter fun n => Dset_isClosed.preimage (l2_eval_continuous n)

lemma Ec_isTotallyDisconnected : IsTotallyDisconnected Ec := by
  intro S hSEc hSconn x hx y hy
  apply l2_ext
  intro n
  have himg : IsPreconnected ((fun z : L2 => z n) '' S) :=
    hSconn.image _ (l2_eval_continuous n).continuousOn
  have hsub : (fun z : L2 => z n) '' S ⊆ Dset := by
    rintro _ ⟨z, hz, rfl⟩
    exact hSEc hz n
  exact Dset_isTotallyDisconnected _ hsub himg ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private lemma lp_single_apply_real (i j : ℕ) (a : ℝ) :
    (lp.single (E := fun _ : ℕ => ℝ) 2 i a) j = if j = i then a else 0 := by
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

private lemma lp_single_norm_real (i : ℕ) (a : ℝ) :
    ‖lp.single (E := fun _ : ℕ => ℝ) 2 i a‖ = |a| := by
  simp [Real.norm_eq_abs]

private lemma sum_range_le_tsum_nonneg {f : ℕ → ℝ} (hf : Summable f) (hnn : ∀ n, 0 ≤ f n)
    (m : ℕ) : ∑ i ∈ Finset.range m, f i ≤ ∑' i, f i :=
  hf.sum_le_tsum (Finset.range m) (fun i _ => hnn i)

private lemma tail_tsum_tendsto_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, if N ≤ n then f n else 0) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (∑' i, f i) - ∑ i ∈ Finset.range N, f i) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' i, f i)).sub hf.hasSum.tendsto_sum_nat
  refine h1.congr fun N => ?_
  have hsplit := hf.sum_add_tsum_nat_add N
  have htail : (∑' n : ℕ, if N ≤ n then f n else 0) = ∑' k : ℕ, f (k + N) := by
    have hs : Summable (fun n : ℕ => if N ≤ n then f n else 0) := by
      have heq : (fun n : ℕ => if N ≤ n then f n else 0) =
          Set.indicator {n : ℕ | N ≤ n} f := by
        ext n
        simp [Set.indicator]
      rw [heq]
      exact hf.indicator _
    have hs2 := hs.sum_add_tsum_nat_add N
    have hzero : ∑ i ∈ Finset.range N, (if N ≤ i then f i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => if_neg (not_le.2 (Finset.mem_range.1 hi))
    rw [hzero, zero_add] at hs2
    rw [← hs2]
    congr 1
    ext k
    exact if_pos (Nat.le_add_left N k)
  rw [htail]
  linarith

theorem Ec_clopen_bounded_empty {K : Set L2} (hKEc : K ⊆ Ec)
    (hOpen : ∀ x ∈ K, ∃ r > 0, ∀ y ∈ Ec, ‖y - x‖ < r → y ∈ K)
    (hClosed : ∀ (u : ℕ → L2) (x : L2),
      (∀ n, u n ∈ K) → x ∈ Ec → Tendsto u atTop (𝓝 x) → x ∈ K)
    (hBdd : ∃ M : ℝ, ∀ x ∈ K, ‖x‖ ≤ M) : K = ∅ := by
  classical
  by_contra hne
  rcases Set.nonempty_iff_ne_empty.2 hne with ⟨x₀, hx₀⟩
  rcases hBdd with ⟨M, hM⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM x₀ hx₀)
  rcases hOpen x₀ hx₀ with ⟨r₀, hr₀, hball₀⟩
  have htail₀ := tail_tsum_tendsto_zero (l2_summable_sq x₀)
  rcases eventually_atTop.1 ((tendsto_order.1 htail₀).2 (r₀ ^ 2) (sq_pos_of_pos hr₀)) with ⟨N, hN⟩
  have hp0_sum : Summable (fun n : ℕ => (if n < N then x₀ n else 0) ^ 2) := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    simp [not_lt.2 hn]
  let p₀ : L2 := l2Mk (fun n => if n < N then x₀ n else 0) hp0_sum
  have hp0_Ec : p₀ ∈ Ec := by
    intro n
    simp only [p₀, l2Mk_apply]
    split_ifs
    · exact hKEc hx₀ n
    · exact zero_mem_Dset
  have hp0_K : p₀ ∈ K := by
    apply hball₀ p₀ hp0_Ec
    have hnsq : ‖p₀ - x₀‖ ^ 2 < r₀ ^ 2 := by
      rw [l2_norm_sq]
      have heq : (fun n : ℕ => ((p₀ - x₀) n) ^ 2) = fun n => if N ≤ n then (x₀ n) ^ 2 else 0 := by
        ext n
        simp only [lp.coeFn_sub, Pi.sub_apply, p₀, l2Mk_apply]
        by_cases h : n < N
        · simp [h, not_le.2 h]
        · have hge : N ≤ n := not_lt.1 h
          simp [h, hge]
      rw [heq]
      exact hN N le_rfl
    nlinarith [norm_nonneg (p₀ - x₀)]
  let Good (m : ℕ) (z : L2) : Prop :=
    z ∈ K ∧ (∀ i < N, z i = x₀ i) ∧ (∀ i ≥ N + m, z i = 0)
  have hstep : ∀ (m : ℕ) (z : L2), Good m z →
      ∃ k : ℕ, z + lp.single (E := fun _ : ℕ => ℝ) 2 (N + m) ((k : ℝ) + 1)⁻¹ ∈ K := by
    intro m z hz
    rcases hOpen z hz.1 with ⟨r, hr, hball⟩
    rcases exists_nat_one_div_lt hr with ⟨k, hk⟩
    refine ⟨k, hball _ ?_ ?_⟩
    · intro i
      simp only [lp.coeFn_add, Pi.add_apply, lp_single_apply_real]
      by_cases hi : i = N + m
      · subst hi
        rw [if_pos rfl, hz.2.2 (N + m) le_rfl, zero_add]
        exact inv_succ_mem_Dset k
      · rw [if_neg hi, add_zero]
        exact hKEc hz.1 i
    · rw [add_sub_cancel_left, lp_single_norm_real,
        abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1))]
      simpa [one_div] using hk
  let State (m : ℕ) := {z : L2 // Good m z}
  let s0 : State 0 := ⟨p₀, hp0_K, fun i hi => by simp [p₀, hi], fun i hi => by
    have : ¬ i < N := by omega
    simp [p₀, this]⟩
  let nextState : ∀ (m : ℕ), State m → State (m + 1) := fun m s =>
    let hex := hstep m s.val s.property
    let k := Nat.find hex
    ⟨s.val + lp.single (E := fun _ : ℕ => ℝ) 2 (N + m) ((k : ℝ) + 1)⁻¹,
      Nat.find_spec hex,
      fun i hi => by
        have hne : i ≠ N + m := by omega
        simp [hne, s.property.2.1 i hi],
      fun i hi => by
        have hne : i ≠ N + m := by omega
        have hge : i ≥ N + m := by omega
        simp [hne, s.property.2.2 i hge]⟩
  let seqState : ∀ m : ℕ, State m := Nat.rec s0 nextState
  let seq : ℕ → L2 := fun m => (seqState m).val
  let ks : ℕ → ℕ := fun m => Nat.find (hstep m (seq m) (seqState m).property)
  have hseq_succ : ∀ m : ℕ,
      seq (m + 1) = seq m + lp.single (E := fun _ : ℕ => ℝ) 2 (N + m) ((ks m : ℝ) + 1)⁻¹ :=
    fun _ => rfl
  have hseq_val : ∀ m j : ℕ, j < m → seq m (N + j) = ((ks j : ℝ) + 1)⁻¹ := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      rw [hseq_succ m]
      simp only [lp.coeFn_add, Pi.add_apply, lp_single_apply_real]
      by_cases hjm : j = m
      · subst hjm
        rw [if_pos rfl, (seqState j).property.2.2 (N + j) le_rfl, zero_add]
      · have hlt : j < m := by omega
        have hne : N + j ≠ N + m := by omega
        rw [if_neg hne, add_zero, ih j hlt]
  have hks_sum : Summable (fun j : ℕ => (((ks j : ℝ) + 1)⁻¹) ^ 2) := by
    refine summable_of_sum_range_le (c := M ^ 2) (fun j => sq_nonneg _) fun m => ?_
    have h1 : ∑ j ∈ Finset.range m, (((ks j : ℝ) + 1)⁻¹) ^ 2 =
        ∑ j ∈ Finset.range m, (seq m (N + j)) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hseq_val m j (Finset.mem_range.1 hj)]
    rw [h1]
    have h2 : ∑ j ∈ Finset.range m, (seq m (N + j)) ^ 2 ≤
        ∑ i ∈ Finset.range (N + m), (seq m i) ^ 2 := by
      have hsub : (Finset.range m).image (fun j => N + j) ⊆ Finset.range (N + m) := by
        intro i hi
        rcases Finset.mem_image.1 hi with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj ⊢
        omega
      calc ∑ j ∈ Finset.range m, (seq m (N + j)) ^ 2
          = ∑ i ∈ (Finset.range m).image (fun j => N + j), (seq m i) ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ h => by omega)]
        _ ≤ ∑ i ∈ Finset.range (N + m), (seq m i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    have h3 : ∑ i ∈ Finset.range (N + m), (seq m i) ^ 2 ≤ ‖seq m‖ ^ 2 := by
      rw [l2_norm_sq]
      exact sum_range_le_tsum_nonneg (l2_summable_sq (seq m)) (fun _ => sq_nonneg _) (N + m)
    have h4 : ‖seq m‖ ^ 2 ≤ M ^ 2 := by
      have hm := hM (seq m) (seqState m).property.1
      nlinarith [norm_nonneg (seq m)]
    exact le_trans h2 (le_trans h3 h4)
  let xFun : ℕ → ℝ := fun i => if i < N then x₀ i else ((ks (i - N) : ℝ) + 1)⁻¹
  have hx_sum : Summable (fun i : ℕ => (xFun i) ^ 2) := by
    rw [← summable_nat_add_iff N]
    refine hks_sum.congr fun j => ?_
    simp [xFun]
  let x : L2 := l2Mk xFun hx_sum
  have hx_Ec : x ∈ Ec := by
    intro i
    simp only [x, l2Mk_apply, xFun]
    split_ifs
    · exact hKEc hx₀ i
    · exact inv_succ_mem_Dset _
  have hseq_lim : Tendsto seq atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun m => ‖seq m - x‖ ^ 2) atTop (𝓝 0) := by
      have htail := tail_tsum_tendsto_zero hks_sum
      refine htail.congr fun m => ?_
      rw [l2_norm_sq]
      have hshift : (∑' i : ℕ, ((seq m - x) i) ^ 2) =
          ∑' j : ℕ, ((seq m - x) (j + N)) ^ 2 := by
        have hzero : ∀ i < N, ((seq m - x) i) ^ 2 = 0 := by
          intro i hi
          simp only [lp.coeFn_sub, Pi.sub_apply, x, l2Mk_apply, xFun, if_pos hi]
          rw [show seq m i = x₀ i from (seqState m).property.2.1 i hi]
          ring
        have hsum_eq := (l2_summable_sq (seq m - x)).sum_add_tsum_nat_add N
        have hfin : ∑ i ∈ Finset.range N, ((seq m - x) i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi => hzero i (Finset.mem_range.1 hi)
        rw [hfin, zero_add] at hsum_eq
        exact hsum_eq.symm
      rw [hshift]
      congr 1
      ext j
      simp only [lp.coeFn_sub, Pi.sub_apply, x, l2Mk_apply, xFun]
      have hge : ¬ j + N < N := by omega
      have hsub : j + N - N = j := by omega
      rw [if_neg hge, hsub]
      by_cases hjm : m ≤ j
      · rw [if_pos hjm, (seqState m).property.2.2 (j + N) (by omega)]
        ring
      · have hlt : j < m := not_le.1 hjm
        rw [if_neg hjm, add_comm j N, hseq_val m j hlt]
        ring
    have hsqrt : Tendsto (fun m => Real.sqrt (‖seq m - x‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun m => Real.sqrt_sq (norm_nonneg _)
  have hx_K : x ∈ K := hClosed seq x (fun m => (seqState m).property.1) hx_Ec hseq_lim
  rcases hOpen x hx_K with ⟨ε, hε, hballx⟩
  have hterm0 : Tendsto (fun j : ℕ => (((ks j : ℝ) + 1)⁻¹) ^ 2) atTop (𝓝 0) :=
    hks_sum.tendsto_atTop_zero
  have hpos_min : 0 < min (1 / 4 : ℝ) (ε ^ 2 / 2) :=
    lt_min (by norm_num) (by positivity)
  rcases eventually_atTop.1 ((tendsto_order.1 hterm0).2 _ hpos_min) with ⟨m₁, hm₁⟩
  rcases eventually_atTop.1
      ((tendsto_order.1 (tail_tsum_tendsto_zero hks_sum)).2 (ε ^ 2 / 2) (by positivity)) with
      ⟨m₂, hm₂⟩
  let m := max m₁ m₂
  have hm1_le : m₁ ≤ m := le_max_left m₁ m₂
  have hm2_le : m₂ ≤ m := le_max_right m₁ m₂
  have hterm_m := hm₁ m hm1_le
  have hks_pos : 1 ≤ ks m := by
    by_contra h0
    have hzero : ks m = 0 := by omega
    rw [hzero] at hterm_m
    have hlt1 : (1 : ℝ) < 1 / 4 := by
      have := lt_of_lt_of_le hterm_m (min_le_left _ _)
      norm_num at this
    linarith
  let k' := ks m - 1
  have hk'_lt : k' < ks m := by omega
  have hk'_add : (k' : ℝ) + 1 = (ks m : ℝ) := by
    have : k' + 1 = ks m := by omega
    exact_mod_cast this
  let w : L2 := seq m + lp.single (E := fun _ : ℕ => ℝ) 2 (N + m) ((k' : ℝ) + 1)⁻¹
  have hw_notK : w ∉ K := Nat.find_min (hstep m (seq m) (seqState m).property) hk'_lt
  have hw_Ec : w ∈ Ec := by
    intro i
    simp only [w, lp.coeFn_add, Pi.add_apply, lp_single_apply_real]
    by_cases hi : i = N + m
    · subst hi
      rw [if_pos rfl, (seqState m).property.2.2 (N + m) le_rfl, zero_add]
      exact inv_succ_mem_Dset k'
    · rw [if_neg hi, add_zero]
      exact hKEc (seqState m).property.1 i
  have hw_near : ‖w - x‖ < ε := by
    have hnsq : ‖w - x‖ ^ 2 < ε ^ 2 := by
      rw [l2_norm_sq]
      have hshift : (∑' i : ℕ, ((w - x) i) ^ 2) =
          ∑' j : ℕ, ((w - x) (j + N)) ^ 2 := by
        have hzero : ∀ i < N, ((w - x) i) ^ 2 = 0 := by
          intro i hi
          have hne : i ≠ N + m := by omega
          simp only [lp.coeFn_sub, Pi.sub_apply, w, lp.coeFn_add, Pi.add_apply,
            x, l2Mk_apply, xFun, if_pos hi]
          rw [lp_single_apply_real, if_neg hne, add_zero,
            show seq m i = x₀ i from (seqState m).property.2.1 i hi]
          ring
        have hsum_eq := (l2_summable_sq (w - x)).sum_add_tsum_nat_add N
        have hfin : ∑ i ∈ Finset.range N, ((w - x) i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi => hzero i (Finset.mem_range.1 hi)
        rw [hfin, zero_add] at hsum_eq
        exact hsum_eq.symm
      rw [hshift]
      have hsum_w : Summable (fun j : ℕ => ((w - x) (j + N)) ^ 2) :=
        (summable_nat_add_iff N).2 (l2_summable_sq (w - x))
      have hbound : ∀ j : ℕ, ((w - x) (j + N)) ^ 2 ≤
          (if j = m then (((ks m : ℝ) + 1)⁻¹) ^ 2 else 0) +
          (if m + 1 ≤ j then (((ks j : ℝ) + 1)⁻¹) ^ 2 else 0) := by
        intro j
        simp only [lp.coeFn_sub, Pi.sub_apply, w, lp.coeFn_add, Pi.add_apply,
          x, l2Mk_apply, xFun]
        rw [lp_single_apply_real]
        have hgeN : ¬ j + N < N := by omega
        have hsubN : j + N - N = j := by omega
        rw [if_neg hgeN, hsubN]
        by_cases hjm : j = m
        · subst hjm
          have hidx : m + N = N + m := Nat.add_comm m N
          rw [if_pos hidx, (seqState m).property.2.2 (m + N) (by omega), zero_add, hk'_add,
            if_pos rfl, if_neg (by omega), add_zero]
          have hkp : (1 : ℝ) ≤ (ks m : ℝ) := by exact_mod_cast hks_pos
          have hdiff : (ks m : ℝ)⁻¹ - ((ks m : ℝ) + 1)⁻¹ =
              ((ks m : ℝ) * ((ks m : ℝ) + 1))⁻¹ := by
            field_simp
            ring
          rw [hdiff]
          have hle1 : ((ks m : ℝ) * ((ks m : ℝ) + 1))⁻¹ ≤ ((ks m : ℝ) + 1)⁻¹ := by
            apply inv_anti₀ (by positivity)
            nlinarith
          have hnn1 : 0 ≤ ((ks m : ℝ) * ((ks m : ℝ) + 1))⁻¹ := by positivity
          nlinarith
        · have hidx : j + N ≠ N + m := by omega
          rw [if_neg hidx, add_zero, if_neg hjm, zero_add]
          by_cases hgt : m + 1 ≤ j
          · rw [if_pos hgt, (seqState m).property.2.2 (j + N) (by omega)]
            simp
          · have hlt : j < m := by omega
            rw [if_neg hgt, add_comm j N, hseq_val m j hlt]
            simp
      have hsum_single : Summable (fun j : ℕ => if j = m then (((ks m : ℝ) + 1)⁻¹) ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := {m}) fun j hj => if_neg (Finset.notMem_singleton.1 hj)
      have hsum_tail : Summable (fun j : ℕ => if m + 1 ≤ j then (((ks j : ℝ) + 1)⁻¹) ^ 2 else 0) :=
        hks_sum.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
          (fun j => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
      have htsum_le : (∑' j : ℕ, ((w - x) (j + N)) ^ 2) ≤
          (∑' j : ℕ, if j = m then (((ks m : ℝ) + 1)⁻¹) ^ 2 else 0) +
          (∑' j : ℕ, if m + 1 ≤ j then (((ks j : ℝ) + 1)⁻¹) ^ 2 else 0) := by
        rw [← hsum_single.tsum_add hsum_tail]
        exact hsum_w.tsum_le_tsum hbound (hsum_single.add hsum_tail)
      have hpart1 : (∑' j : ℕ, if j = m then (((ks m : ℝ) + 1)⁻¹) ^ 2 else 0) < ε ^ 2 / 2 := by
        rw [tsum_ite_eq]
        exact lt_of_lt_of_le hterm_m (min_le_right _ _)
      have hpart2 : (∑' j : ℕ, if m + 1 ≤ j then (((ks j : ℝ) + 1)⁻¹) ^ 2 else 0) < ε ^ 2 / 2 := by
        have htail_m := hm₂ m hm2_le
        have hsum_tail_m : Summable (fun j : ℕ => if m ≤ j then (((ks j : ℝ) + 1)⁻¹) ^ 2 else 0) :=
          hks_sum.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
            (fun j => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
        have hle_m : (∑' j : ℕ, if m + 1 ≤ j then (((ks j : ℝ) + 1)⁻¹) ^ 2 else 0) ≤
            (∑' j : ℕ, if m ≤ j then (((ks j : ℝ) + 1)⁻¹) ^ 2 else 0) := by
          refine hsum_tail.tsum_le_tsum (fun j => ?_) hsum_tail_m
          by_cases h1 : m + 1 ≤ j
          · rw [if_pos h1, if_pos (by omega)]
          · rw [if_neg h1]
            split_ifs <;> positivity
        exact lt_of_le_of_lt hle_m htail_m
      linarith
    nlinarith [norm_nonneg (w - x)]
  exact hw_notK (hballx w hw_Ec hw_near)

end

end MO35585

namespace MO35585

open Filter Topology

noncomputable section

private def shiftOneFun (x : L2) : ℕ → ℝ
  | 0 => 1
  | n + 1 => x n

private lemma shiftOneFun_summable (x : L2) :
    Summable (fun n : ℕ => (shiftOneFun x n) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  exact l2_summable_sq x

def shiftOne (x : L2) : L2 :=
  l2Mk (shiftOneFun x) (shiftOneFun_summable x)

lemma shiftOne_apply_zero (x : L2) : shiftOne x 0 = 1 := rfl

lemma shiftOne_apply_succ (x : L2) (n : ℕ) : shiftOne x (n + 1) = x n := rfl

lemma shiftOne_norm_sq (x : L2) : ‖shiftOne x‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
  rw [l2_norm_sq, l2_norm_sq]
  have h := (shiftOneFun_summable x).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at h
  have h0 : (shiftOneFun x 0) ^ 2 = 1 := by simp [shiftOneFun]
  have h1 : (∑' k : ℕ, (shiftOneFun x (k + 1)) ^ 2) = ∑' n : ℕ, (x n) ^ 2 := rfl
  rw [h0, h1] at h
  exact h.symm

lemma one_le_norm_shiftOne (x : L2) : 1 ≤ ‖shiftOne x‖ := by
  have h := shiftOne_norm_sq x
  nlinarith [norm_nonneg (shiftOne x), sq_nonneg ‖x‖]

lemma shiftOne_ne_zero (x : L2) : shiftOne x ≠ 0 := by
  intro h
  have h1 := one_le_norm_shiftOne x
  rw [h, norm_zero] at h1
  linarith

lemma shiftOne_dist_eq (x y : L2) : ‖shiftOne x - shiftOne y‖ = ‖x - y‖ := by
  have hsq : ‖shiftOne x - shiftOne y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [l2_norm_sq, l2_norm_sq]
    have h := (l2_summable_sq (shiftOne x - shiftOne y)).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at h
    have h0 : ((shiftOne x - shiftOne y) 0) ^ 2 = 0 := by
      simp [shiftOne_apply_zero]
    rw [h0, zero_add] at h
    rw [← h]
    rfl
  nlinarith [norm_nonneg (shiftOne x - shiftOne y), norm_nonneg (x - y)]

lemma shiftOne_continuous : Continuous shiftOne := by
  refine LipschitzWith.continuous (K := 1) ?_
  intro x y
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    shiftOne_dist_eq]

def E1 : Set L2 := {z | z 0 = 1 ∧ ∀ n, z (n + 1) ∈ Dset}

lemma shiftOne_mem_E1 {x : L2} (hx : x ∈ Ec) : shiftOne x ∈ E1 :=
  ⟨rfl, fun n => hx n⟩

lemma exists_shiftOne_of_mem_E1 {z : L2} (hz : z ∈ E1) : ∃ x ∈ Ec, shiftOne x = z := by
  have hsum : Summable (fun n : ℕ => (z (n + 1)) ^ 2) :=
    (summable_nat_add_iff 1).2 (l2_summable_sq z)
  let x : L2 := l2Mk (fun n => z (n + 1)) hsum
  refine ⟨x, fun n => hz.2 n, ?_⟩
  apply l2_ext
  intro n
  cases n with
  | zero => exact hz.1.symm
  | succ n => rfl

lemma E1_isClosed : IsClosed E1 := by
  have heq : E1 = ((fun z : L2 => z 0) ⁻¹' {1}) ∩ ⋂ n : ℕ, (fun z : L2 => z (n + 1)) ⁻¹' Dset := by
    ext z
    simp [E1]
  rw [heq]
  exact (isClosed_singleton.preimage (l2_eval_continuous 0)).inter
    (isClosed_iInter fun n => Dset_isClosed.preimage (l2_eval_continuous (n + 1)))

lemma norm_ge_one_of_mem_E1 {z : L2} (hz : z ∈ E1) : 1 ≤ ‖z‖ := by
  rcases exists_shiftOne_of_mem_E1 hz with ⟨x, _, rfl⟩
  exact one_le_norm_shiftOne x

lemma E1_isTotallyDisconnected : IsTotallyDisconnected E1 := by
  intro S hSE1 hSconn x hx y hy
  apply l2_ext
  intro n
  cases n with
  | zero => rw [(hSE1 hx).1, (hSE1 hy).1]
  | succ n =>
    have himg : IsPreconnected ((fun z : L2 => z (n + 1)) '' S) :=
      hSconn.image _ (l2_eval_continuous (n + 1)).continuousOn
    have hsub : (fun z : L2 => z (n + 1)) '' S ⊆ Dset := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hSE1 hz).2 n
    exact Dset_isTotallyDisconnected _ hsub himg ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

def invMap (z : L2) : L2 := (‖z‖ ^ 2)⁻¹ • z

lemma invMap_norm {z : L2} (hz : z ≠ 0) : ‖invMap z‖ = ‖z‖⁻¹ := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [invMap, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sq_pos_of_pos hpos))]
  field_simp

lemma invMap_ne_zero {z : L2} (hz : z ≠ 0) : invMap z ≠ 0 := by
  intro h
  have h1 := invMap_norm hz
  rw [h, norm_zero] at h1
  exact inv_ne_zero (norm_ne_zero_iff.2 hz) h1.symm

lemma invMap_invol {z : L2} (hz : z ≠ 0) : invMap (invMap z) = z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [invMap, invMap_norm hz, invMap, smul_smul]
  have h1 : ((‖z‖⁻¹) ^ 2)⁻¹ * (‖z‖ ^ 2)⁻¹ = 1 := by
    field_simp
  rw [h1, one_smul]

lemma invMap_continuousOn : ContinuousOn invMap {z : L2 | z ≠ 0} := by
  have h1 : ContinuousOn (fun z : L2 => (‖z‖ ^ 2)⁻¹) {z : L2 | z ≠ 0} :=
    ContinuousOn.inv₀ (continuous_norm.pow 2).continuousOn fun z hz =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  exact h1.smul continuousOn_id

lemma invMap_shiftOne_continuous : Continuous (fun x : L2 => invMap (shiftOne x)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hopen : IsOpen {z : L2 | z ≠ 0} := isClosed_singleton.isOpen_compl
  have hcont : ContinuousAt invMap (shiftOne x) :=
    invMap_continuousOn.continuousAt (hopen.mem_nhds (shiftOne_ne_zero x))
  exact hcont.comp shiftOne_continuous.continuousAt

def C0 : Set L2 := {0} ∪ invMap '' E1

lemma C0_isClosed : IsClosed C0 := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hlim
  by_cases hy : y = 0
  · exact Or.inl hy
  · right
    have hopen : IsOpen {z : L2 | z ≠ 0} := isClosed_singleton.isOpen_compl
    have hev : ∀ᶠ n in atTop, u n ≠ 0 := hlim.eventually (hopen.mem_nhds hy)
    have hcont : ContinuousAt invMap y := invMap_continuousOn.continuousAt (hopen.mem_nhds hy)
    have hlim_inv : Tendsto (fun n => invMap (u n)) atTop (𝓝 (invMap y)) :=
      hcont.tendsto.comp hlim
    rcases eventually_atTop.1 hev with ⟨N, hN⟩
    have hmemE1 : ∀ n, invMap (u (n + N)) ∈ E1 := by
      intro n
      have hnz : u (n + N) ≠ 0 := hN (n + N) (Nat.le_add_left N n)
      rcases hu (n + N) with h0 | ⟨z, hz, hzeq⟩
      · exact absurd h0 hnz
      · have hznz : z ≠ 0 := by
          have h1 := norm_ge_one_of_mem_E1 hz
          intro hz0
          rw [hz0, norm_zero] at h1
          linarith
        rw [← hzeq, invMap_invol hznz]
        exact hz
    have hshift : Tendsto (fun n => invMap (u (n + N))) atTop (𝓝 (invMap y)) :=
      hlim_inv.comp (tendsto_add_atTop_nat N)
    have hyE1 : invMap y ∈ E1 := E1_isClosed.mem_of_tendsto hshift (Eventually.of_forall hmemE1)
    exact ⟨invMap y, hyE1, invMap_invol hy⟩

lemma C0_nontrivial : C0.Nontrivial := by
  refine ⟨0, Or.inl rfl, invMap (shiftOne 0), Or.inr ⟨shiftOne 0, shiftOne_mem_E1 (fun _ => zero_mem_Dset), rfl⟩, ?_⟩
  exact (invMap_ne_zero (shiftOne_ne_zero 0)).symm

def F0 : ℕ → Set L2
  | 0 => {0}
  | n + 1 => invMap '' {z ∈ E1 | ‖z‖ ≤ (n : ℝ) + 1}

lemma C0_eq_iUnion_F0 : C0 = ⋃ n : ℕ, F0 n := by
  ext y
  constructor
  · rintro (rfl | ⟨z, hz, rfl⟩)
    · exact Set.mem_iUnion.2 ⟨0, rfl⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      refine Set.mem_iUnion.2 ⟨n + 1, z, ⟨hz, by linarith⟩, rfl⟩
  · intro hy
    rcases Set.mem_iUnion.1 hy with ⟨n, hn⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n =>
      rcases hn with ⟨z, ⟨hz, _⟩, rfl⟩
      exact Or.inr ⟨z, hz, rfl⟩

lemma F0_isClosed (n : ℕ) : IsClosed (F0 n) := by
  cases n with
  | zero => exact isClosed_singleton
  | succ n =>
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hlim
    have hlb : ∀ m, ((n : ℝ) + 1)⁻¹ ≤ ‖u m‖ := by
      intro m
      rcases hu m with ⟨z, ⟨hzE1, hzle⟩, hzeq⟩
      have hznz : z ≠ 0 := by
        have := norm_ge_one_of_mem_E1 hzE1
        intro h0
        rw [h0, norm_zero] at this
        linarith
      rw [← hzeq, invMap_norm hznz]
      exact inv_anti₀ (norm_pos_iff.2 hznz) hzle
    have hnorm_lim : Tendsto (fun m => ‖u m‖) atTop (𝓝 ‖y‖) :=
      (continuous_norm.tendsto y).comp hlim
    have hy_lb : ((n : ℝ) + 1)⁻¹ ≤ ‖y‖ :=
      ge_of_tendsto hnorm_lim (Eventually.of_forall hlb)
    have hynz : y ≠ 0 := by
      intro hy0
      rw [hy0, norm_zero] at hy_lb
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hopen : IsOpen {z : L2 | z ≠ 0} := isClosed_singleton.isOpen_compl
    have hcont : ContinuousAt invMap y := invMap_continuousOn.continuousAt (hopen.mem_nhds hynz)
    have hlim_inv : Tendsto (fun m => invMap (u m)) atTop (𝓝 (invMap y)) :=
      hcont.tendsto.comp hlim
    have hmem : ∀ m, invMap (u m) ∈ E1 := by
      intro m
      rcases hu m with ⟨z, ⟨hzE1, _⟩, hzeq⟩
      have hznz : z ≠ 0 := by
        have := norm_ge_one_of_mem_E1 hzE1
        intro h0
        rw [h0, norm_zero] at this
        linarith
      rw [← hzeq, invMap_invol hznz]
      exact hzE1
    have hyE1 : invMap y ∈ E1 := E1_isClosed.mem_of_tendsto hlim_inv (Eventually.of_forall hmem)
    have hy_le : ‖invMap y‖ ≤ (n : ℝ) + 1 := by
      rw [invMap_norm hynz]
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have := inv_anti₀ hpos hy_lb
      simpa using this
    exact ⟨invMap y, ⟨hyE1, hy_le⟩, invMap_invol hynz⟩

lemma F0_isTotallyDisconnected (n : ℕ) : IsTotallyDisconnected (F0 n) := by
  cases n with
  | zero => exact (Set.countable_singleton (0 : L2)).isTotallyDisconnected
  | succ n =>
    intro S hSF hSconn x hx y hy
    have hSnz : S ⊆ {z : L2 | z ≠ 0} := by
      intro w hw
      rcases hSF hw with ⟨z, ⟨hzE1, _⟩, rfl⟩
      have hznz : z ≠ 0 := by
        have := norm_ge_one_of_mem_E1 hzE1
        intro h0
        rw [h0, norm_zero] at this
        linarith
      exact invMap_ne_zero hznz
    have himg : IsPreconnected (invMap '' S) :=
      hSconn.image invMap (invMap_continuousOn.mono hSnz)
    have hsub : invMap '' S ⊆ E1 := by
      rintro _ ⟨w, hw, rfl⟩
      rcases hSF hw with ⟨z, ⟨hzE1, _⟩, rfl⟩
      have hznz : z ≠ 0 := by
        have := norm_ge_one_of_mem_E1 hzE1
        intro h0
        rw [h0, norm_zero] at this
        linarith
      rw [invMap_invol hznz]
      exact hzE1
    have heq : invMap x = invMap y :=
      E1_isTotallyDisconnected _ hsub himg ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rw [← invMap_invol (hSnz hx), ← invMap_invol (hSnz hy), heq]

private lemma C0_preconnected_aux {U V : Set L2} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : C0 ⊆ U ∪ V) (h0U : (0 : L2) ∈ U) (hVne : (C0 ∩ V).Nonempty)
    (hdisj : C0 ∩ (U ∩ V) = ∅) : False := by
  rcases Metric.isOpen_iff.1 hU 0 h0U with ⟨δ, hδ, hball⟩
  let K : Set L2 := {x ∈ Ec | invMap (shiftOne x) ∈ V}
  have hKEc : K ⊆ Ec := fun _ hx => hx.1
  have hOpen : ∀ x ∈ K, ∃ r > 0, ∀ y ∈ Ec, ‖y - x‖ < r → y ∈ K := by
    intro x hx
    have hpre : IsOpen ((fun y : L2 => invMap (shiftOne y)) ⁻¹' V) :=
      hV.preimage invMap_shiftOne_continuous
    rcases Metric.isOpen_iff.1 hpre x hx.2 with ⟨r, hr, hbr⟩
    refine ⟨r, hr, fun y hyEc hyx => ⟨hyEc, hbr ?_⟩⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hyx
  have hClosed : ∀ (u : ℕ → L2) (x : L2),
      (∀ n, u n ∈ K) → x ∈ Ec → Tendsto u atTop (𝓝 x) → x ∈ K := by
    intro u x hu hxEc hlim
    refine ⟨hxEc, ?_⟩
    have hxC0 : invMap (shiftOne x) ∈ C0 := Or.inr ⟨shiftOne x, shiftOne_mem_E1 hxEc, rfl⟩
    rcases hcov hxC0 with hxU | hxV
    · exfalso
      have hlim_img : Tendsto (fun n => invMap (shiftOne (u n))) atTop (𝓝 (invMap (shiftOne x))) :=
        (invMap_shiftOne_continuous.tendsto x).comp hlim
      rcases eventually_atTop.1 (hlim_img.eventually (hU.mem_nhds hxU)) with ⟨N, hN⟩
      have huN_C0 : invMap (shiftOne (u N)) ∈ C0 :=
        Or.inr ⟨shiftOne (u N), shiftOne_mem_E1 (hu N).1, rfl⟩
      have hmem : invMap (shiftOne (u N)) ∈ C0 ∩ (U ∩ V) :=
        ⟨huN_C0, hN N le_rfl, (hu N).2⟩
      rw [hdisj] at hmem
      exact hmem
    · exact hxV
  have hBdd : ∃ M : ℝ, ∀ x ∈ K, ‖x‖ ≤ M := by
    refine ⟨δ⁻¹, fun x hx => ?_⟩
    by_contra hgt
    push Not at hgt
    have hsh : δ⁻¹ < ‖shiftOne x‖ := by
      have hsq := shiftOne_norm_sq x
      have hle : ‖x‖ ≤ ‖shiftOne x‖ := by
        nlinarith [norm_nonneg x, norm_nonneg (shiftOne x)]
      linarith
    have hinv_lt : ‖invMap (shiftOne x)‖ < δ := by
      rw [invMap_norm (shiftOne_ne_zero x)]
      have hpos : 0 < δ⁻¹ := inv_pos.2 hδ
      have := inv_strictAnti₀ hpos hsh
      simpa using this
    have hUmem : invMap (shiftOne x) ∈ U := hball (by simpa [Metric.mem_ball] using hinv_lt)
    have hCmem : invMap (shiftOne x) ∈ C0 := Or.inr ⟨shiftOne x, shiftOne_mem_E1 hx.1, rfl⟩
    have hmem : invMap (shiftOne x) ∈ C0 ∩ (U ∩ V) := ⟨hCmem, hUmem, hx.2⟩
    rw [hdisj] at hmem
    exact hmem
  have hKempty : K = ∅ := Ec_clopen_bounded_empty hKEc hOpen hClosed hBdd
  rcases hVne with ⟨y, hyC0, hyV⟩
  have hynz : y ≠ 0 := by
    intro h0
    subst h0
    have hmem : (0 : L2) ∈ C0 ∩ (U ∩ V) := ⟨Or.inl rfl, h0U, hyV⟩
    rw [hdisj] at hmem
    exact hmem
  rcases hyC0 with h0 | ⟨z, hzE1, rfl⟩
  · exact hynz h0
  · rcases exists_shiftOne_of_mem_E1 hzE1 with ⟨x, hxEc, rfl⟩
    have hxK : x ∈ K := ⟨hxEc, hyV⟩
    rw [hKempty] at hxK
    exact hxK

lemma C0_isConnected : IsConnected C0 := by
  refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
  intro U V hU hV hcov hUne hVne
  by_contra hdisj
  have hdisj' : C0 ∩ (U ∩ V) = ∅ := Set.not_nonempty_iff_eq_empty.1 hdisj
  rcases hcov (Or.inl rfl : (0 : L2) ∈ C0) with h0U | h0V
  · exact C0_preconnected_aux hU hV hcov h0U hVne hdisj'
  · exact C0_preconnected_aux hV hU (by simpa [Set.union_comm] using hcov) h0V hUne
      (by simpa [Set.inter_comm] using hdisj')

end

end MO35585

namespace MO35585

open Filter Topology

noncomputable section

private lemma infinite_of_not_finiteDimensional {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H)
    {w : Type} (b : HilbertBasis w ℝ H) : Infinite w := by
  by_contra hfin
  have : Finite w := not_infinite_iff_finite.1 hfin
  have : Fintype w := Fintype.ofFinite w
  let e : lp (fun _ : w => ℝ) 2 ≃ₗ[ℝ] (w → ℝ) :=
    LinearEquiv.ofBijective
      { toFun := fun x i => x i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      ⟨fun x y h => Subtype.ext h,
       fun f => ⟨⟨f, memℓp_gen (hasSum_fintype _).summable⟩, rfl⟩⟩
  have hfd : FiniteDimensional ℝ H :=
    Module.Finite.equiv (b.repr.toLinearEquiv.trans e).symm
  exact hinf hfd

private lemma exists_l2_isometry {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℝ H) :
    ∃ ι : L2 → H, Isometry ι := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have : Infinite w := infinite_of_not_finiteDimensional hinf b
  let emb : ℕ ↪ w := Infinite.natEmbedding w
  let extFn (x : L2) : w → ℝ := fun j => if h : ∃ n, emb n = j then x h.choose else 0
  have hext_at : ∀ (x : L2) (n : ℕ), extFn x (emb n) = x n := by
    intro x n
    have hex : ∃ m, emb m = emb n := ⟨n, rfl⟩
    simp only [extFn, dif_pos hex]
    have hch : hex.choose = n := emb.injective hex.choose_spec
    rw [hch]
  have hext_out : ∀ (x : L2) (j : w), j ∉ Set.range emb → extFn x j = 0 := by
    intro x j hj
    have hnex : ¬ ∃ n, emb n = j := fun h => hj h
    simp only [extFn, dif_neg hnex]
  have hext_mem : ∀ x : L2, Memℓp (extFn x) 2 := by
    intro x
    apply memℓp_gen
    have h1 : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ENNReal).toReal) := by
      simpa [Real.norm_eq_abs, sq_abs] using l2_summable_sq x
    have hhs := (emb.injective.hasSum_iff
      (f := fun j : w => ‖extFn x j‖ ^ (2 : ENNReal).toReal)
      (fun j hj => by
        rw [hext_out x j hj]
        simp)).1 (h1.hasSum.congr_fun fun n => by simp [Function.comp_apply, hext_at])
    exact hhs.summable
  let embedW : L2 → lp (fun _ : w => ℝ) 2 := fun x => ⟨extFn x, hext_mem x⟩
  have hembed_iso : Isometry embedW := by
    intro x y
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    congr 1
    have hsq : ‖embedW x - embedW y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (embedW x - embedW y)
      have h1' : ‖embedW x - embedW y‖ ^ 2 = ∑' j : w, ((embedW x - embedW y) j) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using h1
      rw [h1', l2_norm_sq]
      have hout : ∀ j : w, j ∉ Set.range emb → ((embedW x - embedW y) j) ^ 2 = 0 := by
        intro j hj
        simp only [lp.coeFn_sub, Pi.sub_apply, embedW, hext_out _ j hj, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have hhs := (emb.injective.hasSum_iff
        (f := fun j : w => ((embedW x - embedW y) j) ^ 2) hout).1
        ((l2_summable_sq (x - y)).hasSum.congr_fun fun n => by
          change (extFn x (emb n) - extFn y (emb n)) ^ 2 = (x n - y n) ^ 2
          rw [hext_at, hext_at])
      exact hhs.tsum_eq
    nlinarith [norm_nonneg (embedW x - embedW y), norm_nonneg (x - y)]
  exact ⟨fun x => b.repr.symm (embedW x), b.repr.symm.isometry.comp hembed_iso⟩

private lemma isClosed_image_of_isometry {H : Type} [MetricSpace H] {ι : L2 → H}
    (hι : Isometry ι) {S : Set L2} (hS : IsClosed S) : IsClosed (ι '' S) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hlim
  choose v hv huv using hu
  have hcauchy : CauchySeq v := by
    have hcu : CauchySeq u := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcu ⊢
    intro ε hε
    rcases hcu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [← hι.dist_eq, huv m, huv n]
    exact hN m hm n hn
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x, hx⟩
  have hxS : x ∈ S := hS.mem_of_tendsto hx (Eventually.of_forall hv)
  have hlim2 : Tendsto u atTop (𝓝 (ι x)) := by
    have := (hι.continuous.tendsto x).comp hx
    exact this.congr huv
  rw [tendsto_nhds_unique hlim hlim2]
  exact ⟨x, hxS, rfl⟩

private lemma isTotallyDisconnected_image_of_isometry {H : Type} [MetricSpace H] {ι : L2 → H}
    (hι : Isometry ι) {S : Set L2} (hS : IsTotallyDisconnected S) :
    IsTotallyDisconnected (ι '' S) := by
  intro T hTS hTconn a ha b hb
  have hpre_sub : ι ⁻¹' T ⊆ S := by
    intro x hx
    rcases hTS hx with ⟨x', hx', hxx'⟩
    rw [← hι.injective hxx']
    exact hx'
  have hpre_conn : IsPreconnected (ι ⁻¹' T) := by
    intro U V hU hV hcov hUne hVne
    have hind := hι.isUniformInducing.isInducing
    rw [hind.isOpen_iff] at hU hV
    rcases hU with ⟨U', hU', rfl⟩
    rcases hV with ⟨V', hV', rfl⟩
    have hcov' : T ⊆ U' ∪ V' := by
      intro w hw
      rcases hTS hw with ⟨x, _, rfl⟩
      exact hcov hw
    have hUne' : (T ∩ U').Nonempty := by
      rcases hUne with ⟨x, hxT, hxU⟩
      exact ⟨ι x, hxT, hxU⟩
    have hVne' : (T ∩ V').Nonempty := by
      rcases hVne with ⟨x, hxT, hxV⟩
      exact ⟨ι x, hxT, hxV⟩
    rcases hTconn U' V' hU' hV' hcov' hUne' hVne' with ⟨w, hwT, hwU, hwV⟩
    rcases hTS hwT with ⟨x, _, rfl⟩
    exact ⟨x, hwT, hwU, hwV⟩
  rcases hTS ha with ⟨xa, _, rfl⟩
  rcases hTS hb with ⟨xb, _, rfl⟩
  have heq : xa = xb := hS _ hpre_sub hpre_conn ha hb
  rw [heq]

theorem main_proof :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H],
      ¬ FiniteDimensional ℝ H →
      ∃ C : Set H,
        IsClosed C ∧
        IsConnected C ∧
        C.Nontrivial ∧
        ∃ F : ℕ → Set H,
          (∀ n, IsClosed (F n) ∧ IsTotallyDisconnected (F n)) ∧
          C = ⋃ n, F n := by
  intro H _ _ _ _ hinf
  rcases exists_l2_isometry hinf with ⟨ι, hι⟩
  refine ⟨ι '' C0,
    isClosed_image_of_isometry hι C0_isClosed,
    C0_isConnected.image ι hι.continuous.continuousOn,
    C0_nontrivial.image hι.injective,
    fun n => ι '' F0 n,
    fun n => ⟨isClosed_image_of_isometry hι (F0_isClosed n),
      isTotallyDisconnected_image_of_isometry hι (F0_isTotallyDisconnected n)⟩, ?_⟩
  rw [C0_eq_iUnion_F0, Set.image_iUnion]

end

end MO35585

theorem OMA.solution : type_of% @OMA.S_mo_35585.main := MO35585.main_proof
