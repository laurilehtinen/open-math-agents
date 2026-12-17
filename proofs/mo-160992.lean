import OMAStatements.S_mo_160992

namespace MO160992

open OMA.S_mo_160992

noncomputable section

universe u

lemma coeff_X_pow_mul {k : Type u} [Field k] (m n : ℕ) (g : PowerSeries k) :
    PowerSeries.coeff n (PowerSeries.X ^ m * g) =
      if m ≤ n then PowerSeries.coeff (n - m) g else 0 := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a (PowerSeries.X ^ m) * PowerSeries.coeff b g)]
  simp only [PowerSeries.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      simp [hbm]
    · intro hm
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h)) hm
  · apply Finset.sum_eq_zero
    intro b hb
    have hlt : b < m := by
      have := Finset.mem_range.1 hb
      omega
    simp [Nat.ne_of_lt hlt]

lemma coeff_mul_X_pow {k : Type u} [Field k] (m n : ℕ) (g : PowerSeries k) :
    PowerSeries.coeff n (g * PowerSeries.X ^ m) =
      if m ≤ n then PowerSeries.coeff (n - m) g else 0 := by
  rw [mul_comm, coeff_X_pow_mul]

private def paramSubalg (k : Type u) [Field k] : Subalgebra k (PowerSeries k) where
  carrier := {f | PowerSeries.coeff 1 f = 0 ∧ PowerSeries.coeff 2 f = 0 ∧ PowerSeries.coeff 5 f = 0}
  mul_mem' := by
    rintro f g ⟨hf1, hf2, hf5⟩ ⟨hg1, hg2, hg5⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a f * PowerSeries.coeff b g)]
      simp [Finset.sum_range_succ, hf1, hg1]
    · rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a f * PowerSeries.coeff b g)]
      simp [Finset.sum_range_succ, hf1, hf2, hg1, hg2]
    · rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a f * PowerSeries.coeff b g)]
      simp [Finset.sum_range_succ, hf1, hf2, hf5, hg1, hg2, hg5]
  one_mem' := by
    simp [PowerSeries.coeff_one]
  add_mem' := by
    rintro f g ⟨hf1, hf2, hf5⟩ ⟨hg1, hg2, hg5⟩
    simp [hf1, hf2, hf5, hg1, hg2, hg5]
  zero_mem' := by
    simp
  algebraMap_mem' := by
    intro c
    change PowerSeries.coeff 1 (PowerSeries.C c) = 0 ∧
      PowerSeries.coeff 2 (PowerSeries.C c) = 0 ∧
      PowerSeries.coeff 5 (PowerSeries.C c) = 0
    simp

theorem mem_paramRing_iff {k : Type u} [Field k] (f : PowerSeries k) :
    f ∈ ParamRing k ↔
      PowerSeries.coeff 1 f = 0 ∧ PowerSeries.coeff 2 f = 0 ∧ PowerSeries.coeff 5 f = 0 := by
  constructor
  · intro hf
    have hle : ParamRing k ≤ paramSubalg k := by
      apply Algebra.adjoin_le
      rintro g (hg | ⟨h, rfl⟩)
      · rcases hg with rfl | rfl
        · change PowerSeries.coeff 1 _ = 0 ∧ PowerSeries.coeff 2 _ = 0 ∧ PowerSeries.coeff 5 _ = 0
          simp [PowerSeries.coeff_X_pow]
        · change PowerSeries.coeff 1 _ = 0 ∧ PowerSeries.coeff 2 _ = 0 ∧ PowerSeries.coeff 5 _ = 0
          simp [PowerSeries.coeff_X_pow]
      · change PowerSeries.coeff 1 _ = 0 ∧ PowerSeries.coeff 2 _ = 0 ∧ PowerSeries.coeff 5 _ = 0
        simp [coeff_X_pow_mul]
    exact hle hf
  · rintro ⟨hf1, hf2, hf5⟩
    let g : PowerSeries k := PowerSeries.mk fun n => PowerSeries.coeff (n + 6) f
    have hdecomp :
        f = PowerSeries.C (PowerSeries.coeff 0 f) +
          PowerSeries.C (PowerSeries.coeff 3 f) * PowerSeries.X ^ 3 +
          PowerSeries.C (PowerSeries.coeff 4 f) * PowerSeries.X ^ 4 +
          PowerSeries.X ^ 6 * g := by
      ext n
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C,
        PowerSeries.coeff_X_pow, coeff_X_pow_mul]
      rcases n with _ | _ | _ | _ | _ | _ | n
      · simp
      · simp [hf1]
      · simp [hf2]
      · simp
      · simp
      · simp [hf5]
      · have hge : 6 ≤ n + 6 := Nat.le_add_left 6 n
        simp [g, hge]
    rw [hdecomp]
    have hX3 : (PowerSeries.X : PowerSeries k) ^ 3 ∈ ParamRing k :=
      Algebra.subset_adjoin (Or.inl (Or.inl rfl))
    have hX4 : (PowerSeries.X : PowerSeries k) ^ 4 ∈ ParamRing k :=
      Algebra.subset_adjoin (Or.inl (Or.inr rfl))
    have hX6g : PowerSeries.X ^ 6 * g ∈ ParamRing k :=
      Algebra.subset_adjoin (Or.inr ⟨g, rfl⟩)
    have hC : ∀ c : k, PowerSeries.C c ∈ ParamRing k := fun c =>
      Subalgebra.algebraMap_mem (ParamRing k) c
    exact add_mem (add_mem (add_mem (hC _) (mul_mem (hC _) hX3))
      (mul_mem (hC _) hX4)) hX6g

lemma X_pow_six_mul_mem_paramRing {k : Type u} [Field k] (f : PowerSeries k) :
    PowerSeries.X ^ 6 * f ∈ ParamRing k :=
  Algebra.subset_adjoin (Or.inr ⟨f, rfl⟩)

lemma X_pow_three_mem_paramRing {k : Type u} [Field k] :
    (PowerSeries.X : PowerSeries k) ^ 3 ∈ ParamRing k :=
  Algebra.subset_adjoin (Or.inl (Or.inl rfl))

lemma X_pow_four_mem_paramRing {k : Type u} [Field k] :
    (PowerSeries.X : PowerSeries k) ^ 4 ∈ ParamRing k :=
  Algebra.subset_adjoin (Or.inl (Or.inr rfl))

private abbrev mkIdx (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b

private lemma mkIdx_apply_zero (a b : ℕ) : mkIdx a b 0 = a := by
  simp [mkIdx]

private lemma mkIdx_apply_one (a b : ℕ) : mkIdx a b 1 = b := by
  simp [mkIdx]

private lemma mkIdx_eq_self (d : Fin 2 →₀ ℕ) : mkIdx (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp [mkIdx]

private lemma mkIdx_add (a₁ b₁ a₂ b₂ : ℕ) :
    mkIdx a₁ b₁ + mkIdx a₂ b₂ = mkIdx (a₁ + a₂) (b₁ + b₂) := by
  ext i
  fin_cases i <;> simp [mkIdx]

private lemma mkIdx_inj {a₁ b₁ a₂ b₂ : ℕ} (h : mkIdx a₁ b₁ = mkIdx a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
  have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
  simpa [mkIdx_apply_zero, mkIdx_apply_one] using And.intro h0 h1

private lemma coeff_mvX_mul {k : Type u} [Field k] (i : Fin 2) (d : Fin 2 →₀ ℕ)
    (Q : MvPowerSeries (Fin 2) k) :
    MvPowerSeries.coeff d (MvPowerSeries.X i * Q) =
      if 1 ≤ d i then MvPowerSeries.coeff (d - Finsupp.single i 1) Q else 0 := by
  rw [MvPowerSeries.coeff_mul]
  simp only [MvPowerSeries.coeff_X]
  split_ifs with h
  · have hmem : (Finsupp.single i 1, d - Finsupp.single i 1) ∈
        Finset.HasAntidiagonal.antidiagonal d := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [Nat.add_sub_of_le h]
      · simp [hj]
    rw [Finset.sum_eq_single (Finsupp.single i 1, d - Finsupp.single i 1)]
    · simp
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : p.1 = Finsupp.single i 1
      · exfalso
        apply hne
        exact Prod.ext h1 (by rw [← hp, h1]; simp)
      · simp [h1]
    · intro hn
      exact absurd hmem hn
  · apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p.1 = Finsupp.single i 1
    · exfalso
      have := congrArg (fun f : Fin 2 →₀ ℕ => f i) hp
      rw [h1] at this
      simp at this
      omega
    · simp [h1]

private lemma coeff_mvX_pow_mul {k : Type u} [Field k] (i : Fin 2) (m : ℕ) (d : Fin 2 →₀ ℕ)
    (Q : MvPowerSeries (Fin 2) k) :
    MvPowerSeries.coeff d (MvPowerSeries.X i ^ m * Q) =
      if m ≤ d i then MvPowerSeries.coeff (d - Finsupp.single i m) Q else 0 := by
  induction m generalizing d with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, coeff_mvX_mul]
    split_ifs with h1 h2
    · rw [ih]
      have hle : m ≤ (d - Finsupp.single i 1 : Fin 2 →₀ ℕ) i := by
        simp
        omega
      rw [if_pos hle]
      apply congrArg (fun e => MvPowerSeries.coeff e Q)
      ext j
      by_cases hj : j = i
      · subst hj
        simp
        omega
      · simp [hj]
    · rw [ih]
      have hlt : ¬ m ≤ (d - Finsupp.single i 1 : Fin 2 →₀ ℕ) i := by
        simp
        omega
      rw [if_neg hlt]
    · exfalso
      omega
    · rfl

private lemma coeff_equation_mul {k : Type u} [Field k] (a b : ℕ) (Q : MvPowerSeries (Fin 2) k) :
    MvPowerSeries.coeff (mkIdx a b) (equation k * Q) =
      (if 3 ≤ a then MvPowerSeries.coeff (mkIdx (a - 3) b) Q else 0) +
      (if 4 ≤ b then MvPowerSeries.coeff (mkIdx a (b - 4)) Q else 0) := by
  rw [equation, add_mul, map_add, coeff_mvX_pow_mul, coeff_mvX_pow_mul]
  simp only [mkIdx_apply_zero, mkIdx_apply_one]
  congr 1
  · split_ifs with h
    · apply congrArg (fun e => MvPowerSeries.coeff e Q)
      ext j
      fin_cases j <;> simp [mkIdx]
    · rfl
  · split_ifs with h
    · apply congrArg (fun e => MvPowerSeries.coeff e Q)
      ext j
      fin_cases j <;> simp [mkIdx]
    · rfl

private def weightedPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun p => 4 * p.1 + 3 * p.2 = n

private lemma mem_weightedPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ weightedPairs n ↔ 4 * p.1 + 3 * p.2 = n := by
  simp only [weightedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨by omega, by omega⟩, h⟩

private def evalSeries {k : Type u} [Field k] (F : MvPowerSeries (Fin 2) k) : PowerSeries k :=
  PowerSeries.mk fun n =>
    ∑ p ∈ weightedPairs n, (-1 : k) ^ p.1 * MvPowerSeries.coeff (mkIdx p.1 p.2) F

private lemma coeff_evalSeries {k : Type u} [Field k] (n : ℕ) (F : MvPowerSeries (Fin 2) k) :
    PowerSeries.coeff n (evalSeries F) =
      ∑ p ∈ weightedPairs n, (-1 : k) ^ p.1 * MvPowerSeries.coeff (mkIdx p.1 p.2) F :=
  PowerSeries.coeff_mk n _

private lemma evalSeries_mem_paramRing {k : Type u} [Field k] (F : MvPowerSeries (Fin 2) k) :
    evalSeries F ∈ ParamRing k := by
  rw [mem_paramRing_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_evalSeries]
    apply Finset.sum_eq_zero
    intro p hp
    rw [mem_weightedPairs] at hp
    omega
  · rw [coeff_evalSeries]
    apply Finset.sum_eq_zero
    intro p hp
    rw [mem_weightedPairs] at hp
    omega
  · rw [coeff_evalSeries]
    apply Finset.sum_eq_zero
    intro p hp
    rw [mem_weightedPairs] at hp
    omega

private lemma evalSeries_one {k : Type u} [Field k] :
    evalSeries (1 : MvPowerSeries (Fin 2) k) = 1 := by
  ext n
  rw [coeff_evalSeries, PowerSeries.coeff_one]
  split_ifs with hn
  · subst hn
    have h0 : (0, 0) ∈ weightedPairs 0 := mem_weightedPairs.2 rfl
    rw [Finset.sum_eq_single (0, 0)]
    · have : mkIdx 0 0 = 0 := by
        ext i
        fin_cases i <;> simp [mkIdx]
      simp [this, MvPowerSeries.coeff_one]
    · intro p hp hne
      rw [mem_weightedPairs] at hp
      exfalso
      apply hne
      ext <;> omega
    · intro h
      exact absurd h0 h
  · apply Finset.sum_eq_zero
    intro p hp
    rw [mem_weightedPairs] at hp
    have hne : mkIdx p.1 p.2 ≠ 0 := by
      intro h0
      have h00 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h0
      have h01 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h0
      simp [mkIdx_apply_zero, mkIdx_apply_one] at h00 h01
      omega
    simp [MvPowerSeries.coeff_one, hne]

private lemma evalSeries_add {k : Type u} [Field k] (F G : MvPowerSeries (Fin 2) k) :
    evalSeries (F + G) = evalSeries F + evalSeries G := by
  ext n
  simp only [coeff_evalSeries, map_add, mul_add, Finset.sum_add_distrib]

private lemma evalSeries_algebraMap {k : Type u} [Field k] (c : k) :
    evalSeries (algebraMap k (MvPowerSeries (Fin 2) k) c) =
      algebraMap k (PowerSeries k) c := by
  ext n
  change PowerSeries.coeff n (evalSeries (MvPowerSeries.C c)) =
    PowerSeries.coeff n (PowerSeries.C c)
  rw [coeff_evalSeries, PowerSeries.coeff_C]
  split_ifs with hn
  · subst hn
    have h0 : (0, 0) ∈ weightedPairs 0 := mem_weightedPairs.2 rfl
    rw [Finset.sum_eq_single (0, 0)]
    · have : mkIdx 0 0 = 0 := by
        ext i
        fin_cases i <;> simp [mkIdx]
      simp [this, MvPowerSeries.coeff_C]
    · intro p hp hne
      rw [mem_weightedPairs] at hp
      exfalso
      apply hne
      ext <;> omega
    · intro h
      exact absurd h0 h
  · apply Finset.sum_eq_zero
    intro p hp
    rw [mem_weightedPairs] at hp
    have hne : mkIdx p.1 p.2 ≠ 0 := by
      intro h0
      have h00 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h0
      have h01 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h0
      simp [mkIdx_apply_zero, mkIdx_apply_one] at h00 h01
      omega
    simp [MvPowerSeries.coeff_C, hne]

private def weightedQuad (n : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))) ×ˢ
    ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
    fun q => 4 * (q.1.1 + q.2.1) + 3 * (q.1.2 + q.2.2) = n

private lemma mem_weightedQuad {n : ℕ} {q : (ℕ × ℕ) × (ℕ × ℕ)} :
    q ∈ weightedQuad n ↔ 4 * (q.1.1 + q.2.1) + 3 * (q.1.2 + q.2.2) = n := by
  simp only [weightedQuad, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h⟩

private lemma evalSeries_mul {k : Type u} [Field k] (F G : MvPowerSeries (Fin 2) k) :
    evalSeries (F * G) = evalSeries F * evalSeries G := by
  ext n
  rw [coeff_evalSeries, PowerSeries.coeff_mul]
  have hL :
      ∑ p ∈ weightedPairs n, (-1 : k) ^ p.1 * MvPowerSeries.coeff (mkIdx p.1 p.2) (F * G) =
      ∑ q ∈ weightedQuad n,
        (-1 : k) ^ (q.1.1 + q.2.1) *
          (MvPowerSeries.coeff (mkIdx q.1.1 q.1.2) F *
            MvPowerSeries.coeff (mkIdx q.2.1 q.2.2) G) := by
    simp_rw [MvPowerSeries.coeff_mul, Finset.mul_sum]
    rw [Finset.sum_sigma' (weightedPairs n)
      (fun p => Finset.HasAntidiagonal.antidiagonal (mkIdx p.1 p.2))
      (fun p d => (-1 : k) ^ p.1 * (MvPowerSeries.coeff d.1 F * MvPowerSeries.coeff d.2 G))]
    refine Finset.sum_bij
      (fun x _ => ((x.2.1 0, x.2.1 1), (x.2.2 0, x.2.2 1))) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, mem_weightedPairs, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [mem_weightedQuad]
      have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hx.2
      have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) hx.2
      simp only [mkIdx, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
        Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero, zero_add] at h0 h1
      dsimp only
      omega
    · intro x hx y hy hxy
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      have hx1 : x.2.1 = y.2.1 := by
        rw [← mkIdx_eq_self x.2.1, ← mkIdx_eq_self y.2.1]
        have h1 : (x.2.1 0, x.2.1 1) = (y.2.1 0, y.2.1 1) := congrArg Prod.fst hxy
        simp [Prod.ext_iff] at h1
        rw [h1.1, h1.2]
      have hx2 : x.2.2 = y.2.2 := by
        rw [← mkIdx_eq_self x.2.2, ← mkIdx_eq_self y.2.2]
        have h2 : (x.2.2 0, x.2.2 1) = (y.2.2 0, y.2.2 1) := congrArg Prod.snd hxy
        simp [Prod.ext_iff] at h2
        rw [h2.1, h2.2]
      have hxf : x.1 = y.1 := by
        have hm : mkIdx x.1.1 x.1.2 = mkIdx y.1.1 y.1.2 := by
          rw [← hx.2, ← hy.2, hx1, hx2]
        have hpair := mkIdx_inj hm
        exact Prod.ext hpair.1 hpair.2
      cases x with
      | mk x1 x2 =>
        cases y with
        | mk y1 y2 =>
          simp only at hxf hx1 hx2
          subst hxf
          congr 1
          exact Prod.ext hx1 hx2
    · intro q hq
      rw [mem_weightedQuad] at hq
      refine ⟨⟨(q.1.1 + q.2.1, q.1.2 + q.2.2), (mkIdx q.1.1 q.1.2, mkIdx q.2.1 q.2.2)⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, mem_weightedPairs, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨hq, mkIdx_add q.1.1 q.1.2 q.2.1 q.2.2⟩
      · simp [mkIdx_apply_zero, mkIdx_apply_one]
    · intro x hx
      rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hx.2
      simp [mkIdx] at h0
      dsimp only
      rw [← h0, mkIdx_eq_self x.2.1, mkIdx_eq_self x.2.2]
  have hR :
      ∑ r ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff r.1 (evalSeries F) * PowerSeries.coeff r.2 (evalSeries G) =
      ∑ q ∈ weightedQuad n,
        (-1 : k) ^ (q.1.1 + q.2.1) *
          (MvPowerSeries.coeff (mkIdx q.1.1 q.1.2) F *
            MvPowerSeries.coeff (mkIdx q.2.1 q.2.2) G) := by
    simp_rw [coeff_evalSeries, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma' (Finset.HasAntidiagonal.antidiagonal n)
      (fun r => weightedPairs r.1)
      (fun r p1 => ∑ p2 ∈ weightedPairs r.2,
        (-1 : k) ^ p1.1 * MvPowerSeries.coeff (mkIdx p1.1 p1.2) F *
          ((-1 : k) ^ p2.1 * MvPowerSeries.coeff (mkIdx p2.1 p2.2) G))]
    rw [Finset.sum_sigma'
      ((Finset.HasAntidiagonal.antidiagonal n).sigma fun r => weightedPairs r.1)
      (fun x => weightedPairs x.1.2)
      (fun x p2 =>
        (-1 : k) ^ x.2.1 * MvPowerSeries.coeff (mkIdx x.2.1 x.2.2) F *
          ((-1 : k) ^ p2.1 * MvPowerSeries.coeff (mkIdx p2.1 p2.2) G))]
    refine Finset.sum_bij (fun x _ => (x.1.2, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        mem_weightedPairs, mem_weightedPairs] at hx
      rw [mem_weightedQuad]
      dsimp only
      omega
    · intro x hx y hy hxy
      rw [Finset.mem_sigma, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        mem_weightedPairs, mem_weightedPairs] at hx hy
      have h12 : x.1.2 = y.1.2 := congrArg Prod.fst hxy
      have h2 : x.2 = y.2 := congrArg Prod.snd hxy
      have h11 : x.1.1 = y.1.1 := by
        ext
        · rw [← hx.1.2, ← hy.1.2, h12]
        · rw [← hx.2, ← hy.2, h2]
      cases x with
      | mk x1 x2 =>
        cases x1 with
        | mk x11 x12 =>
          cases y with
          | mk y1 y2 =>
            cases y1 with
            | mk y11 y12 =>
              simp only at h11 h12 h2
              subst h11 h12 h2
              rfl
    · intro q hq
      rw [mem_weightedQuad] at hq
      refine ⟨⟨⟨(4 * q.1.1 + 3 * q.1.2, 4 * q.2.1 + 3 * q.2.2), q.1⟩, q.2⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
        mem_weightedPairs, mem_weightedPairs]
      dsimp only
      exact ⟨⟨by omega, rfl⟩, rfl⟩
    · intro x _
      rw [pow_add]
      ring
  rw [hL, hR]

private def evalParamAlgHom (k : Type u) [Field k] :
    MvPowerSeries (Fin 2) k →ₐ[k] ParamRing k where
  toFun F := ⟨evalSeries F, evalSeries_mem_paramRing F⟩
  map_one' := Subtype.ext evalSeries_one
  map_mul' F G := Subtype.ext (evalSeries_mul F G)
  map_zero' := by
    apply Subtype.ext
    ext n
    simp [coeff_evalSeries]
  map_add' F G := Subtype.ext (evalSeries_add F G)
  commutes' c := Subtype.ext (evalSeries_algebraMap c)

private lemma evalSeries_X0 {k : Type u} [Field k] :
    evalSeries (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) k) =
      -(PowerSeries.X ^ 4) := by
  ext n
  rw [coeff_evalSeries, map_neg, PowerSeries.coeff_X_pow]
  split_ifs with hn
  · subst hn
    have hmem : (1, 0) ∈ weightedPairs 4 := mem_weightedPairs.2 rfl
    rw [Finset.sum_eq_single (1, 0)]
    · have hidx : mkIdx 1 0 = Finsupp.single (0 : Fin 2) 1 := by simp [mkIdx]
      simp [hidx, MvPowerSeries.coeff_X]
    · intro p hp hne
      rw [mem_weightedPairs] at hp
      have hidx : mkIdx p.1 p.2 ≠ Finsupp.single (0 : Fin 2) 1 := by
        intro heq
        have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) heq
        have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) heq
        simp [mkIdx_apply_zero, mkIdx_apply_one] at h0 h1
        exact hne (Prod.ext h0 h1)
      simp [MvPowerSeries.coeff_X, hidx]
    · intro h
      exact absurd hmem h
  · rw [neg_zero]
    apply Finset.sum_eq_zero
    intro p hp
    rw [mem_weightedPairs] at hp
    have hidx : mkIdx p.1 p.2 ≠ Finsupp.single (0 : Fin 2) 1 := by
      intro heq
      have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) heq
      have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) heq
      simp [mkIdx_apply_zero, mkIdx_apply_one] at h0 h1
      omega
    simp [MvPowerSeries.coeff_X, hidx]

private lemma evalSeries_X1 {k : Type u} [Field k] :
    evalSeries (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) k) =
      PowerSeries.X ^ 3 := by
  ext n
  rw [coeff_evalSeries, PowerSeries.coeff_X_pow]
  split_ifs with hn
  · subst hn
    have hmem : (0, 1) ∈ weightedPairs 3 := mem_weightedPairs.2 rfl
    rw [Finset.sum_eq_single (0, 1)]
    · have hidx : mkIdx 0 1 = Finsupp.single (1 : Fin 2) 1 := by simp [mkIdx]
      simp [hidx, MvPowerSeries.coeff_X]
    · intro p hp hne
      rw [mem_weightedPairs] at hp
      have hidx : mkIdx p.1 p.2 ≠ Finsupp.single (1 : Fin 2) 1 := by
        intro heq
        have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) heq
        have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) heq
        simp [mkIdx_apply_zero, mkIdx_apply_one] at h0 h1
        exact hne (Prod.ext h0 h1)
      simp [MvPowerSeries.coeff_X, hidx]
    · intro h
      exact absurd hmem h
  · apply Finset.sum_eq_zero
    intro p hp
    rw [mem_weightedPairs] at hp
    have hidx : mkIdx p.1 p.2 ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro heq
      have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) heq
      have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) heq
      simp [mkIdx_apply_zero, mkIdx_apply_one] at h0 h1
      omega
    simp [MvPowerSeries.coeff_X, hidx]

private lemma evalParamAlgHom_equation {k : Type u} [Field k] :
    evalParamAlgHom k (equation k) = 0 := by
  apply Subtype.ext
  change evalSeries (MvPowerSeries.X 0 ^ 3 + MvPowerSeries.X 1 ^ 4) = 0
  have hpow : ∀ (m : ℕ) (F : MvPowerSeries (Fin 2) k), evalSeries (F ^ m) = (evalSeries F) ^ m := by
    intro m F
    induction m with
    | zero => simp [evalSeries_one]
    | succ m ih => rw [pow_succ, pow_succ, evalSeries_mul, ih]
  rw [evalSeries_add, hpow, hpow, evalSeries_X0, evalSeries_X1]
  ring

private lemma evalParamAlgHom_surjective {k : Type u} [Field k] :
    Function.Surjective (evalParamAlgHom k) := by
  intro f
  let F : MvPowerSeries (Fin 2) k := fun d =>
    if d 0 < 3 then (-1 : k) ^ (d 0) * PowerSeries.coeff (4 * d 0 + 3 * d 1) f.val else 0
  refine ⟨F, Subtype.ext ?_⟩
  ext n
  change PowerSeries.coeff n (evalSeries F) = PowerSeries.coeff n f.val
  rw [coeff_evalSeries]
  have hf := (mem_paramRing_iff f.val).1 f.property
  by_cases hn : n = 1 ∨ n = 2 ∨ n = 5
  · rcases hn with rfl | rfl | rfl
    · rw [hf.1]
      apply Finset.sum_eq_zero
      intro p hp
      rw [mem_weightedPairs] at hp
      omega
    · rw [hf.2.1]
      apply Finset.sum_eq_zero
      intro p hp
      rw [mem_weightedPairs] at hp
      omega
    · rw [hf.2.2]
      apply Finset.sum_eq_zero
      intro p hp
      rw [mem_weightedPairs] at hp
      omega
  · have hex : ∃ a₀ b₀ : ℕ, a₀ < 3 ∧ 4 * a₀ + 3 * b₀ = n := by
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · exact ⟨0, n / 3, by omega, by omega⟩
      · exact ⟨1, (n - 4) / 3, by omega, by omega⟩
      · exact ⟨2, (n - 8) / 3, by omega, by omega⟩
    rcases hex with ⟨a₀, b₀, ha₀, hEq⟩
    have hmem : (a₀, b₀) ∈ weightedPairs n := mem_weightedPairs.2 hEq
    rw [Finset.sum_eq_single (a₀, b₀)]
    · change (-1 : k) ^ a₀ * F (mkIdx a₀ b₀) = PowerSeries.coeff n f.val
      simp only [F, mkIdx_apply_zero, mkIdx_apply_one, if_pos ha₀, hEq]
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · intro p hp hne
      rw [mem_weightedPairs] at hp
      change (-1 : k) ^ p.1 * F (mkIdx p.1 p.2) = 0
      have hge : ¬ p.1 < 3 := by
        intro hlt
        apply hne
        exact Prod.ext (by omega) (by omega)
      simp [F, mkIdx_apply_zero, hge]
    · intro h
      exact absurd hmem h

private lemma neg_one_pow_three_mul {k : Type u} [Field k] (r : ℕ) :
    (-1 : k) ^ (3 * r) = (-1 : k) ^ r := by
  rw [pow_mul]
  norm_num

private lemma ker_evalParamAlgHom {k : Type u} [Field k] :
    RingHom.ker (evalParamAlgHom k).toRingHom = Ideal.span {equation k} := by
  apply le_antisymm
  · intro F hF
    rw [RingHom.mem_ker] at hF
    have hzero : evalSeries F = 0 := congrArg Subtype.val hF
    let Q : MvPowerSeries (Fin 2) k := fun d =>
      ∑ j ∈ Finset.range (d 1 / 4 + 1),
        (-1 : k) ^ j * MvPowerSeries.coeff (mkIdx (d 0 + 3 + 3 * j) (d 1 - 4 * j)) F
    rw [Ideal.mem_span_singleton]
    refine ⟨Q, ?_⟩
    ext d
    rw [← mkIdx_eq_self d]
    set a := d 0
    set b := d 1
    rw [coeff_equation_mul]
    have hQeval : ∀ x y : ℕ, MvPowerSeries.coeff (mkIdx x y) Q =
        ∑ j ∈ Finset.range (y / 4 + 1),
          (-1 : k) ^ j * MvPowerSeries.coeff (mkIdx (x + 3 + 3 * j) (y - 4 * j)) F := by
      intro x y
      change Q (mkIdx x y) = _
      simp [Q, mkIdx_apply_zero, mkIdx_apply_one]
    by_cases ha : 3 ≤ a
    · rw [if_pos ha, hQeval (a - 3) b]
      by_cases hb : 4 ≤ b
      · rw [if_pos hb, hQeval a (b - 4)]
        have hdiv : b / 4 = (b - 4) / 4 + 1 := by omega
        rw [hdiv, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, mul_zero, add_zero, Nat.sub_zero]
        have ha3 : a - 3 + 3 = a := by omega
        rw [ha3]
        have hcancel :
            ∑ j ∈ Finset.range ((b - 4) / 4 + 1),
              (-1 : k) ^ (j + 1) *
                MvPowerSeries.coeff (mkIdx (a + 3 * (j + 1)) (b - 4 * (j + 1))) F =
            -(∑ j ∈ Finset.range ((b - 4) / 4 + 1),
              (-1 : k) ^ j *
                MvPowerSeries.coeff (mkIdx (a + 3 + 3 * j) (b - 4 - 4 * j)) F) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : a + 3 * (j + 1) = a + 3 + 3 * j := by omega
          have h2 : b - 4 * (j + 1) = b - 4 - 4 * j := by omega
          rw [h1, h2, pow_succ]
          ring
        rw [hcancel]
        ring
      · rw [if_neg hb, add_zero]
        have hdiv : b / 4 = 0 := by omega
        rw [hdiv, Finset.sum_range_one]
        have ha3 : a - 3 + 3 = a := by omega
        simp [ha3]
    · rw [if_neg ha, zero_add]
      have hsum0 :
          ∑ r ∈ Finset.range (b / 4 + 1),
            (-1 : k) ^ r * MvPowerSeries.coeff (mkIdx (a + 3 * r) (b - 4 * r)) F = 0 := by
        have hc := congrArg (PowerSeries.coeff (4 * a + 3 * b)) hzero
        rw [coeff_evalSeries, map_zero] at hc
        have hbij :
            ∑ p ∈ weightedPairs (4 * a + 3 * b),
              (-1 : k) ^ p.1 * MvPowerSeries.coeff (mkIdx p.1 p.2) F =
            (-1 : k) ^ a *
              ∑ r ∈ Finset.range (b / 4 + 1),
                (-1 : k) ^ r * MvPowerSeries.coeff (mkIdx (a + 3 * r) (b - 4 * r)) F := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_bij (fun r _ => (a + 3 * r, b - 4 * r)) ?_ ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_range] at hr
            rw [mem_weightedPairs]
            omega
          · intro r₁ _ r₂ _ h
            have h1 : a + 3 * r₁ = a + 3 * r₂ := congrArg Prod.fst h
            omega
          · intro p hp
            rw [mem_weightedPairs] at hp
            have ha_le : a ≤ p.1 := by omega
            have hdiv3 : 3 ∣ (p.1 - a) := by omega
            refine ⟨(p.1 - a) / 3, Finset.mem_range.2 (by omega), Prod.ext (by omega) (by omega)⟩
          · intro r _
            rw [pow_add, neg_one_pow_three_mul, mul_assoc]
        rw [hbij] at hc
        have hne : (-1 : k) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
        exact (mul_eq_zero.1 hc).resolve_left hne
      by_cases hb : 4 ≤ b
      · rw [if_pos hb, hQeval a (b - 4)]
        have hdiv : b / 4 = (b - 4) / 4 + 1 := by omega
        rw [hdiv, Finset.sum_range_succ'] at hsum0
        simp only [pow_zero, one_mul, mul_zero, add_zero, Nat.sub_zero] at hsum0
        have hrew :
            ∑ j ∈ Finset.range ((b - 4) / 4 + 1),
              (-1 : k) ^ (j + 1) *
                MvPowerSeries.coeff (mkIdx (a + 3 * (j + 1)) (b - 4 * (j + 1))) F =
            -(∑ j ∈ Finset.range ((b - 4) / 4 + 1),
              (-1 : k) ^ j *
                MvPowerSeries.coeff (mkIdx (a + 3 + 3 * j) (b - 4 - 4 * j)) F) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : a + 3 * (j + 1) = a + 3 + 3 * j := by omega
          have h2 : b - 4 * (j + 1) = b - 4 - 4 * j := by omega
          rw [h1, h2, pow_succ]
          ring
        rw [hrew] at hsum0
        linear_combination hsum0
      · rw [if_neg hb]
        have hdiv : b / 4 = 0 := by omega
        rw [hdiv, Finset.sum_range_one] at hsum0
        simpa using hsum0
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact evalParamAlgHom_equation

theorem paramRing_iso (k : Type u) [Field k] :
    Nonempty ((MvPowerSeries (Fin 2) k ⧸ Ideal.span {equation k}) ≃ₐ[k] ParamRing k) := by
  refine ⟨(Ideal.quotientEquivAlgOfEq k ker_evalParamAlgHom.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective evalParamAlgHom_surjective)⟩

end

end MO160992

namespace MO160992

open OMA.S_mo_160992

noncomputable section

universe u

lemma coeff_zero_mul {k : Type u} [Field k] (f g : PowerSeries k) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a f * PowerSeries.coeff b g)]
  simp

lemma coeff_one_mul {k : Type u} [Field k] (f g : PowerSeries k) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a f * PowerSeries.coeff b g)]
  simp [Finset.sum_range_succ]

lemma coeff_two_mul {k : Type u} [Field k] (f g : PowerSeries k) :
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a f * PowerSeries.coeff b g)]
  simp [Finset.sum_range_succ]

lemma coeff_one_paramRing_mul {k : Type u} [Field k] (r : ParamRing k) (f : PowerSeries k) :
    PowerSeries.coeff 1 (r.val * f) = PowerSeries.coeff 0 r.val * PowerSeries.coeff 1 f := by
  have hr := (mem_paramRing_iff r.val).1 r.property
  rw [coeff_one_mul, hr.1, zero_mul, add_zero]

lemma coeff_two_paramRing_mul {k : Type u} [Field k] (r : ParamRing k) (f : PowerSeries k) :
    PowerSeries.coeff 2 (r.val * f) = PowerSeries.coeff 0 r.val * PowerSeries.coeff 2 f := by
  have hr := (mem_paramRing_iff r.val).1 r.property
  rw [coeff_two_mul, hr.1, hr.2.1, zero_mul, zero_mul, add_zero, add_zero]

def latticePred (k : Type u) [Field k] (larger : Bool) (v : Fin 2 → PowerSeries k) : Prop :=
  PowerSeries.coeff 1 (v 0) = PowerSeries.coeff 2 (v 1) ∧
  PowerSeries.coeff 1 (v 1) = 0 ∧
  (larger = false → PowerSeries.coeff 2 (v 0) = 0)

private def latticeSubmodule (k : Type u) [Field k] (larger : Bool) :
    Submodule (ParamRing k) (Fin 2 → PowerSeries k) where
  carrier := {v | latticePred k larger v}
  add_mem' := by
    rintro u v ⟨hu1, hu2, hu3⟩ ⟨hv1, hv2, hv3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.add_apply, map_add, hu1, hv1]
    · simp only [Pi.add_apply, map_add, hu2, hv2, add_zero]
    · intro hl
      simp only [Pi.add_apply, map_add, hu3 hl, hv3 hl, add_zero]
  zero_mem' := by
    refine ⟨by simp, by simp, fun _ => by simp⟩
  smul_mem' := by
    rintro r v ⟨hv1, hv2, hv3⟩
    refine ⟨?_, ?_, ?_⟩
    · change PowerSeries.coeff 1 (r.val * v 0) = PowerSeries.coeff 2 (r.val * v 1)
      rw [coeff_one_paramRing_mul, coeff_two_paramRing_mul, hv1]
    · change PowerSeries.coeff 1 (r.val * v 1) = 0
      rw [coeff_one_paramRing_mul, hv2, mul_zero]
    · intro hl
      change PowerSeries.coeff 2 (r.val * v 0) = 0
      rw [coeff_two_paramRing_mul, hv3 hl, mul_zero]

lemma vecE0_mem_lattice {k : Type u} [Field k] (larger : Bool) :
    (![1, 0] : Fin 2 → PowerSeries k) ∈ lattice k larger :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inl rfl)))

lemma vecE1_mem_lattice {k : Type u} [Field k] (larger : Bool) :
    (![0, 1] : Fin 2 → PowerSeries k) ∈ lattice k larger :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inr (Or.inl rfl))))

lemma vecT_mem_lattice {k : Type u} [Field k] (larger : Bool) :
    (![PowerSeries.X, PowerSeries.X ^ 2] : Fin 2 → PowerSeries k) ∈ lattice k larger :=
  Submodule.subset_span (Or.inl (Or.inl (Or.inr (Or.inr rfl))))

lemma vecT2_mem_lattice_true {k : Type u} [Field k] :
    (![PowerSeries.X ^ 2, 0] : Fin 2 → PowerSeries k) ∈ lattice k true :=
  Submodule.subset_span (Or.inl (Or.inr rfl))

lemma vecX3_mem_lattice {k : Type u} [Field k] (larger : Bool) (w : Fin 2 → PowerSeries k) :
    (fun i => PowerSeries.X ^ 3 * w i) ∈ lattice k larger :=
  Submodule.subset_span (Or.inr ⟨w, rfl⟩)

lemma C_mem_paramRing {k : Type u} [Field k] (c : k) :
    PowerSeries.C c ∈ ParamRing k :=
  Subalgebra.algebraMap_mem (ParamRing k) c

theorem mem_lattice_iff {k : Type u} [Field k] (larger : Bool) (v : Fin 2 → PowerSeries k) :
    v ∈ lattice k larger ↔ latticePred k larger v := by
  constructor
  · intro hv
    have hle : lattice k larger ≤ latticeSubmodule k larger := by
      apply Submodule.span_le.2
      rintro u ((hu | hu) | ⟨w, rfl⟩)
      · rcases hu with rfl | rfl | rfl
        · refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [PowerSeries.coeff_one]
        · refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [PowerSeries.coeff_one]
        · refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
      · cases larger
        · simp at hu
        · simp only [↓reduceIte, Set.mem_singleton_iff] at hu
          subst hu
          refine ⟨?_, ?_, fun h => by cases h⟩ <;> simp [PowerSeries.coeff_X_pow]
      · refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [coeff_X_pow_mul]
    exact hle hv
  · rintro ⟨hv1, hv2, hv3⟩
    let w : Fin 2 → PowerSeries k := fun i =>
      PowerSeries.mk fun n => PowerSeries.coeff (n + 3) (v i)
    let c0 : ParamRing k := ⟨PowerSeries.C (PowerSeries.coeff 0 (v 0)), C_mem_paramRing _⟩
    let c1 : ParamRing k := ⟨PowerSeries.C (PowerSeries.coeff 0 (v 1)), C_mem_paramRing _⟩
    let cT : ParamRing k := ⟨PowerSeries.C (PowerSeries.coeff 1 (v 0)), C_mem_paramRing _⟩
    cases larger
    · have hdecomp :
          v = c0 • (![1, 0] : Fin 2 → PowerSeries k) +
              c1 • (![0, 1] : Fin 2 → PowerSeries k) +
              cT • (![PowerSeries.X, PowerSeries.X ^ 2] : Fin 2 → PowerSeries k) +
              (fun i => PowerSeries.X ^ 3 * w i) := by
        funext i
        fin_cases i
        · ext n
          change PowerSeries.coeff n (v 0) =
            PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff 0 (v 0)) * 1 +
              PowerSeries.C (PowerSeries.coeff 0 (v 1)) * 0 +
              PowerSeries.C (PowerSeries.coeff 1 (v 0)) * PowerSeries.X +
              PowerSeries.X ^ 3 * w 0)
          simp only [mul_one, mul_zero, add_zero, map_add, PowerSeries.coeff_C,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X, coeff_X_pow_mul]
          rcases n with _ | _ | _ | n
          · simp
          · simp
          · simp [hv3 rfl]
          · simp [w]
        · ext n
          change PowerSeries.coeff n (v 1) =
            PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff 0 (v 0)) * 0 +
              PowerSeries.C (PowerSeries.coeff 0 (v 1)) * 1 +
              PowerSeries.C (PowerSeries.coeff 1 (v 0)) * PowerSeries.X ^ 2 +
              PowerSeries.X ^ 3 * w 1)
          simp only [mul_one, mul_zero, zero_add, map_add, PowerSeries.coeff_C,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, coeff_X_pow_mul]
          rcases n with _ | _ | _ | n
          · simp
          · simp [hv2]
          · simp [hv1]
          · simp [w]
      rw [hdecomp]
      exact add_mem (add_mem (add_mem
        (Submodule.smul_mem _ _ (vecE0_mem_lattice false))
        (Submodule.smul_mem _ _ (vecE1_mem_lattice false)))
        (Submodule.smul_mem _ _ (vecT_mem_lattice false)))
        (vecX3_mem_lattice false w)
    · let cT2 : ParamRing k := ⟨PowerSeries.C (PowerSeries.coeff 2 (v 0)), C_mem_paramRing _⟩
      have hdecomp :
          v = c0 • (![1, 0] : Fin 2 → PowerSeries k) +
              c1 • (![0, 1] : Fin 2 → PowerSeries k) +
              cT • (![PowerSeries.X, PowerSeries.X ^ 2] : Fin 2 → PowerSeries k) +
              cT2 • (![PowerSeries.X ^ 2, 0] : Fin 2 → PowerSeries k) +
              (fun i => PowerSeries.X ^ 3 * w i) := by
        funext i
        fin_cases i
        · ext n
          change PowerSeries.coeff n (v 0) =
            PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff 0 (v 0)) * 1 +
              PowerSeries.C (PowerSeries.coeff 0 (v 1)) * 0 +
              PowerSeries.C (PowerSeries.coeff 1 (v 0)) * PowerSeries.X +
              PowerSeries.C (PowerSeries.coeff 2 (v 0)) * PowerSeries.X ^ 2 +
              PowerSeries.X ^ 3 * w 0)
          simp only [mul_one, mul_zero, add_zero, map_add, PowerSeries.coeff_C,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, coeff_X_pow_mul]
          rcases n with _ | _ | _ | n
          · simp
          · simp
          · simp
          · simp [w]
        · ext n
          change PowerSeries.coeff n (v 1) =
            PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff 0 (v 0)) * 0 +
              PowerSeries.C (PowerSeries.coeff 0 (v 1)) * 1 +
              PowerSeries.C (PowerSeries.coeff 1 (v 0)) * PowerSeries.X ^ 2 +
              PowerSeries.C (PowerSeries.coeff 2 (v 0)) * 0 +
              PowerSeries.X ^ 3 * w 1)
          simp only [mul_one, mul_zero, zero_add, add_zero, map_add, PowerSeries.coeff_C,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, coeff_X_pow_mul]
          rcases n with _ | _ | _ | n
          · simp
          · simp [hv2]
          · simp [hv1]
          · simp [w]
      rw [hdecomp]
      exact add_mem (add_mem (add_mem (add_mem
        (Submodule.smul_mem _ _ (vecE0_mem_lattice true))
        (Submodule.smul_mem _ _ (vecE1_mem_lattice true)))
        (Submodule.smul_mem _ _ (vecT_mem_lattice true)))
        (Submodule.smul_mem _ _ vecT2_mem_lattice_true))
        (vecX3_mem_lattice true w)

lemma vecX3_decomp {k : Type u} [Field k] (w : Fin 2 → PowerSeries k) :
    ∃ r0 r1 r2 : ParamRing k,
      PowerSeries.coeff 0 r0.val = 0 ∧
      PowerSeries.coeff 0 r1.val = 0 ∧
      PowerSeries.coeff 0 r2.val = 0 ∧
      (fun i => PowerSeries.X ^ 3 * w i) =
        r0 • (![1, 0] : Fin 2 → PowerSeries k) +
        r1 • (![0, 1] : Fin 2 → PowerSeries k) +
        r2 • (![PowerSeries.X, PowerSeries.X ^ 2] : Fin 2 → PowerSeries k) := by
  let p := w 0
  let q := w 1
  let p3 : PowerSeries k := PowerSeries.mk fun n => PowerSeries.coeff (n + 3) p
  let q3 : PowerSeries k := PowerSeries.mk fun n => PowerSeries.coeff (n + 3) q
  let s0 : PowerSeries k :=
    PowerSeries.C (PowerSeries.coeff 0 p) * PowerSeries.X ^ 3 +
    PowerSeries.C (PowerSeries.coeff 1 p - PowerSeries.coeff 2 q) * PowerSeries.X ^ 4 +
    PowerSeries.X ^ 6 * p3
  let s1 : PowerSeries k :=
    PowerSeries.C (PowerSeries.coeff 0 q) * PowerSeries.X ^ 3 +
    PowerSeries.C (PowerSeries.coeff 1 q) * PowerSeries.X ^ 4 +
    PowerSeries.X ^ 6 * (q3 - PowerSeries.C (PowerSeries.coeff 2 p))
  let s2 : PowerSeries k :=
    PowerSeries.C (PowerSeries.coeff 2 q) * PowerSeries.X ^ 3 +
    PowerSeries.C (PowerSeries.coeff 2 p) * PowerSeries.X ^ 4
  have hs0 : s0 ∈ ParamRing k :=
    add_mem (add_mem (mul_mem (C_mem_paramRing _) X_pow_three_mem_paramRing)
      (mul_mem (C_mem_paramRing _) X_pow_four_mem_paramRing))
      (X_pow_six_mul_mem_paramRing _)
  have hs1 : s1 ∈ ParamRing k :=
    add_mem (add_mem (mul_mem (C_mem_paramRing _) X_pow_three_mem_paramRing)
      (mul_mem (C_mem_paramRing _) X_pow_four_mem_paramRing))
      (X_pow_six_mul_mem_paramRing _)
  have hs2 : s2 ∈ ParamRing k :=
    add_mem (mul_mem (C_mem_paramRing _) X_pow_three_mem_paramRing)
      (mul_mem (C_mem_paramRing _) X_pow_four_mem_paramRing)
  refine ⟨⟨s0, hs0⟩, ⟨s1, hs1⟩, ⟨s2, hs2⟩, ?_, ?_, ?_, ?_⟩
  · simp [s0]
  · simp [s1]
  · simp [s2]
  · funext i
    fin_cases i
    · ext n
      change PowerSeries.coeff n (PowerSeries.X ^ 3 * p) =
        PowerSeries.coeff n (s0 * 1 + s1 * 0 + s2 * PowerSeries.X)
      have hrew : s0 * 1 + s1 * 0 + s2 * PowerSeries.X =
          PowerSeries.C (PowerSeries.coeff 0 p) * PowerSeries.X ^ 3 +
          PowerSeries.C (PowerSeries.coeff 1 p) * PowerSeries.X ^ 4 +
          PowerSeries.C (PowerSeries.coeff 2 p) * PowerSeries.X ^ 5 +
          PowerSeries.X ^ 6 * p3 := by
        simp only [s0, s2, mul_one, mul_zero, add_zero, map_sub]
        ring
      rw [hrew]
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, coeff_X_pow_mul]
      rcases n with _ | _ | _ | _ | _ | _ | n
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · have h3 : 3 ≤ n + 6 := by omega
        have h6 : 6 ≤ n + 6 := by omega
        have hsub : n + 6 - 3 = n + 3 := by omega
        simp [p3, h3, h6, hsub]
    · ext n
      change PowerSeries.coeff n (PowerSeries.X ^ 3 * q) =
        PowerSeries.coeff n (s0 * 0 + s1 * 1 + s2 * PowerSeries.X ^ 2)
      have hrew : s0 * 0 + s1 * 1 + s2 * PowerSeries.X ^ 2 =
          PowerSeries.C (PowerSeries.coeff 0 q) * PowerSeries.X ^ 3 +
          PowerSeries.C (PowerSeries.coeff 1 q) * PowerSeries.X ^ 4 +
          PowerSeries.C (PowerSeries.coeff 2 q) * PowerSeries.X ^ 5 +
          PowerSeries.X ^ 6 * q3 := by
        simp only [s1, s2, mul_one, mul_zero, zero_add]
        ring
      rw [hrew]
      simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, coeff_X_pow_mul]
      rcases n with _ | _ | _ | _ | _ | _ | n
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · have h3 : 3 ≤ n + 6 := by omega
        have h6 : 6 ≤ n + 6 := by omega
        have hsub : n + 6 - 3 = n + 3 := by omega
        simp [q3, h3, h6, hsub]

theorem lattice_finite (k : Type u) [Field k] (larger : Bool) :
    Module.Finite (ParamRing k) (lattice k larger) := by
  classical
  rw [Module.Finite.iff_fg]
  let e0 : Fin 2 → PowerSeries k := ![1, 0]
  let e1 : Fin 2 → PowerSeries k := ![0, 1]
  let eT : Fin 2 → PowerSeries k := ![PowerSeries.X, PowerSeries.X ^ 2]
  cases larger
  · refine ⟨{e0, e1, eT}, le_antisymm ?_ ?_⟩
    · apply Submodule.span_le.2
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact vecE0_mem_lattice false
      · exact vecE1_mem_lattice false
      · exact vecT_mem_lattice false
    · intro v hv
      have hpred := (mem_lattice_iff false v).1 hv
      let w : Fin 2 → PowerSeries k := fun i =>
        PowerSeries.mk fun n => PowerSeries.coeff (n + 3) (v i)
      rcases vecX3_decomp w with ⟨r0, r1, r2, _, _, _, hw⟩
      let c0 : ParamRing k := ⟨PowerSeries.C (PowerSeries.coeff 0 (v 0)), C_mem_paramRing _⟩
      let c1 : ParamRing k := ⟨PowerSeries.C (PowerSeries.coeff 0 (v 1)), C_mem_paramRing _⟩
      let cT : ParamRing k := ⟨PowerSeries.C (PowerSeries.coeff 1 (v 0)), C_mem_paramRing _⟩
      have hdecomp :
          v = c0 • e0 + c1 • e1 + cT • eT + (fun i => PowerSeries.X ^ 3 * w i) := by
        funext i
        fin_cases i
        · ext n
          change PowerSeries.coeff n (v 0) =
            PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff 0 (v 0)) * 1 +
              PowerSeries.C (PowerSeries.coeff 0 (v 1)) * 0 +
              PowerSeries.C (PowerSeries.coeff 1 (v 0)) * PowerSeries.X +
              PowerSeries.X ^ 3 * w 0)
          simp only [mul_one, mul_zero, add_zero, map_add, PowerSeries.coeff_C,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X, coeff_X_pow_mul]
          rcases n with _ | _ | _ | n
          · simp
          · simp
          · simp [hpred.2.2 rfl]
          · simp [w]
        · ext n
          change PowerSeries.coeff n (v 1) =
            PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff 0 (v 0)) * 0 +
              PowerSeries.C (PowerSeries.coeff 0 (v 1)) * 1 +
              PowerSeries.C (PowerSeries.coeff 1 (v 0)) * PowerSeries.X ^ 2 +
              PowerSeries.X ^ 3 * w 1)
          simp only [mul_one, mul_zero, zero_add, map_add, PowerSeries.coeff_C,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, coeff_X_pow_mul]
          rcases n with _ | _ | _ | n
          · simp
          · simp [hpred.2.1]
          · simp [hpred.1]
          · simp [w]
      have hval : v = (c0 + r0) • e0 + (c1 + r1) • e1 + (cT + r2) • eT := by
        rw [hdecomp, hw, add_smul, add_smul, add_smul]
        abel
      rw [hval]
      have he0 : e0 ∈ Submodule.span (ParamRing k) (({e0, e1, eT} : Finset _) : Set _) :=
        Submodule.subset_span (by simp)
      have he1 : e1 ∈ Submodule.span (ParamRing k) (({e0, e1, eT} : Finset _) : Set _) :=
        Submodule.subset_span (by simp)
      have heT : eT ∈ Submodule.span (ParamRing k) (({e0, e1, eT} : Finset _) : Set _) :=
        Submodule.subset_span (by simp)
      exact add_mem (add_mem (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
        (Submodule.smul_mem _ _ heT)
  · let eT2 : Fin 2 → PowerSeries k := ![PowerSeries.X ^ 2, 0]
    refine ⟨{e0, e1, eT, eT2}, le_antisymm ?_ ?_⟩
    · apply Submodule.span_le.2
      intro v hv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact vecE0_mem_lattice true
      · exact vecE1_mem_lattice true
      · exact vecT_mem_lattice true
      · exact vecT2_mem_lattice_true
    · intro v hv
      have hpred := (mem_lattice_iff true v).1 hv
      let w : Fin 2 → PowerSeries k := fun i =>
        PowerSeries.mk fun n => PowerSeries.coeff (n + 3) (v i)
      rcases vecX3_decomp w with ⟨r0, r1, r2, _, _, _, hw⟩
      let c0 : ParamRing k := ⟨PowerSeries.C (PowerSeries.coeff 0 (v 0)), C_mem_paramRing _⟩
      let c1 : ParamRing k := ⟨PowerSeries.C (PowerSeries.coeff 0 (v 1)), C_mem_paramRing _⟩
      let cT : ParamRing k := ⟨PowerSeries.C (PowerSeries.coeff 1 (v 0)), C_mem_paramRing _⟩
      let cT2 : ParamRing k := ⟨PowerSeries.C (PowerSeries.coeff 2 (v 0)), C_mem_paramRing _⟩
      have hdecomp :
          v = c0 • e0 + c1 • e1 + cT • eT + cT2 • eT2 + (fun i => PowerSeries.X ^ 3 * w i) := by
        funext i
        fin_cases i
        · ext n
          change PowerSeries.coeff n (v 0) =
            PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff 0 (v 0)) * 1 +
              PowerSeries.C (PowerSeries.coeff 0 (v 1)) * 0 +
              PowerSeries.C (PowerSeries.coeff 1 (v 0)) * PowerSeries.X +
              PowerSeries.C (PowerSeries.coeff 2 (v 0)) * PowerSeries.X ^ 2 +
              PowerSeries.X ^ 3 * w 0)
          simp only [mul_one, mul_zero, add_zero, map_add, PowerSeries.coeff_C,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, coeff_X_pow_mul]
          rcases n with _ | _ | _ | n
          · simp
          · simp
          · simp
          · simp [w]
        · ext n
          change PowerSeries.coeff n (v 1) =
            PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff 0 (v 0)) * 0 +
              PowerSeries.C (PowerSeries.coeff 0 (v 1)) * 1 +
              PowerSeries.C (PowerSeries.coeff 1 (v 0)) * PowerSeries.X ^ 2 +
              PowerSeries.C (PowerSeries.coeff 2 (v 0)) * 0 +
              PowerSeries.X ^ 3 * w 1)
          simp only [mul_one, mul_zero, zero_add, add_zero, map_add, PowerSeries.coeff_C,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, coeff_X_pow_mul]
          rcases n with _ | _ | _ | n
          · simp
          · simp [hpred.2.1]
          · simp [hpred.1]
          · simp [w]
      have hval : v = (c0 + r0) • e0 + (c1 + r1) • e1 + (cT + r2) • eT + cT2 • eT2 := by
        rw [hdecomp, hw, add_smul, add_smul, add_smul]
        abel
      rw [hval]
      have he0 : e0 ∈ Submodule.span (ParamRing k) (({e0, e1, eT, eT2} : Finset _) : Set _) :=
        Submodule.subset_span (by simp)
      have he1 : e1 ∈ Submodule.span (ParamRing k) (({e0, e1, eT, eT2} : Finset _) : Set _) :=
        Submodule.subset_span (by simp)
      have heT : eT ∈ Submodule.span (ParamRing k) (({e0, e1, eT, eT2} : Finset _) : Set _) :=
        Submodule.subset_span (by simp)
      have heT2 : eT2 ∈ Submodule.span (ParamRing k) (({e0, e1, eT, eT2} : Finset _) : Set _) :=
        Submodule.subset_span (by simp)
      exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
        (Submodule.smul_mem _ _ heT)) (Submodule.smul_mem _ _ heT2)

lemma X_pow_six_mul_cancel {k : Type u} [Field k] {f g : PowerSeries k}
    (h : PowerSeries.X ^ 6 * f = PowerSeries.X ^ 6 * g) : f = g := by
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 6)) h
  simp only [coeff_X_pow_mul, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hn
  exact hn

theorem lattice_rank (k : Type u) [Field k] (larger : Bool) :
    Module.rank (ParamRing k) (lattice k larger) = 2 := by
  let ι₁ : (Fin 2 → ParamRing k) →ₗ[ParamRing k] lattice k larger :=
    { toFun := fun c =>
        ⟨fun i => (c i).val, by
          rw [mem_lattice_iff]
          have h0 := (mem_paramRing_iff (c 0).val).1 (c 0).property
          have h1 := (mem_paramRing_iff (c 1).val).1 (c 1).property
          exact ⟨by rw [h0.1, h1.2.1], h1.1, fun _ => h0.2.1⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι₁ : Function.Injective ι₁ := by
    intro c₁ c₂ h
    funext i
    exact Subtype.ext (congrFun (congrArg Subtype.val h) i)
  let ι₂ : lattice k larger →ₗ[ParamRing k] (Fin 2 → ParamRing k) :=
    { toFun := fun v i => ⟨PowerSeries.X ^ 6 * v.val i, X_pow_six_mul_mem_paramRing _⟩
      map_add' := fun u v => by
        funext i
        apply Subtype.ext
        change PowerSeries.X ^ 6 * (u.val i + v.val i) =
          PowerSeries.X ^ 6 * u.val i + PowerSeries.X ^ 6 * v.val i
        ring
      map_smul' := fun r v => by
        funext i
        apply Subtype.ext
        change PowerSeries.X ^ 6 * (r.val * v.val i) = r.val * (PowerSeries.X ^ 6 * v.val i)
        ring }
  have hι₂ : Function.Injective ι₂ := by
    intro u v h
    apply Subtype.ext
    funext i
    have hi : PowerSeries.X ^ 6 * u.val i = PowerSeries.X ^ 6 * v.val i :=
      congrArg Subtype.val (congrFun h i)
    exact X_pow_six_mul_cancel hi
  have hle₁ := LinearMap.rank_le_of_injective ι₁ hι₁
  have hle₂ := LinearMap.rank_le_of_injective ι₂ hι₂
  have hfree : Module.rank (ParamRing k) (Fin 2 → ParamRing k) = 2 := by
    rw [rank_fun']
    simp
  exact le_antisymm (hle₂.trans hfree.le) (hfree.ge.trans hle₁)

private lemma coeff_lt_three_mul_zero {k : Type u} [Field k] (r : ParamRing k)
    (hr0 : PowerSeries.coeff 0 r.val = 0) (f : PowerSeries k) :
    PowerSeries.coeff 0 (r.val * f) = 0 ∧
    PowerSeries.coeff 1 (r.val * f) = 0 ∧
    PowerSeries.coeff 2 (r.val * f) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_zero_mul, hr0, zero_mul]
  · rw [coeff_one_paramRing_mul, hr0, zero_mul]
  · rw [coeff_two_paramRing_mul, hr0, zero_mul]

private lemma val_algebraMap_paramRing {k : Type u} [Field k] (a : k) :
    ((algebraMap k (ParamRing k)) a).val = PowerSeries.C a := rfl

theorem lattice_not_iso (k : Type u) [Field k] :
    ¬ Nonempty (lattice k false ≃ₗ[ParamRing k] lattice k true) := by
  rintro ⟨e⟩
  let u : Fin 4 → lattice k true :=
    ![⟨![1, 0], vecE0_mem_lattice true⟩,
      ⟨![0, 1], vecE1_mem_lattice true⟩,
      ⟨![PowerSeries.X, PowerSeries.X ^ 2], vecT_mem_lattice true⟩,
      ⟨![PowerSeries.X ^ 2, 0], vecT2_mem_lattice_true⟩]
  let combine : (Fin 4 → k) → lattice k false := fun c =>
    ∑ j : Fin 4, (algebraMap k (ParamRing k) (c j)) • e.symm (u j)
  let f : (Fin 4 → k) →ₗ[k] (Fin 3 → k) :=
    { toFun := fun c =>
        ![PowerSeries.coeff 0 ((combine c).val 0),
          PowerSeries.coeff 0 ((combine c).val 1),
          PowerSeries.coeff 1 ((combine c).val 0)]
      map_add' := fun c₁ c₂ => by
        have hcomb : combine (c₁ + c₂) = combine c₁ + combine c₂ := by
          simp only [combine, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
        rw [hcomb]
        ext i
        fin_cases i <;> simp
      map_smul' := fun a c => by
        have hcomb : combine (a • c) = (algebraMap k (ParamRing k) a) • combine c := by
          simp only [combine, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
        rw [hcomb]
        ext i
        fin_cases i
        · change PowerSeries.coeff 0 (PowerSeries.C a * (combine c).val 0) =
            a * PowerSeries.coeff 0 ((combine c).val 0)
          simp [PowerSeries.coeff_C_mul]
        · change PowerSeries.coeff 0 (PowerSeries.C a * (combine c).val 1) =
            a * PowerSeries.coeff 0 ((combine c).val 1)
          simp [PowerSeries.coeff_C_mul]
        · change PowerSeries.coeff 1 (PowerSeries.C a * (combine c).val 0) =
            a * PowerSeries.coeff 1 ((combine c).val 0)
          simp [PowerSeries.coeff_C_mul] }
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fin_fun] at hle
    omega
  have hker : ∃ c : Fin 4 → k, c ≠ 0 ∧ f c = 0 := by
    by_contra h
    push Not at h
    apply hnotinj
    intro c₁ c₂ heq
    have hdiff : f (c₁ - c₂) = 0 := by rw [map_sub, heq, sub_self]
    by_contra hne
    exact h (c₁ - c₂) (sub_ne_zero.2 hne) hdiff
  rcases hker with ⟨c, hc_ne, hfc⟩
  set w : lattice k false := combine c
  have hw00 : PowerSeries.coeff 0 (w.val 0) = 0 := congrFun hfc 0
  have hw10 : PowerSeries.coeff 0 (w.val 1) = 0 := congrFun hfc 1
  have hw01 : PowerSeries.coeff 1 (w.val 0) = 0 := congrFun hfc 2
  have hpred := (mem_lattice_iff false w.val).1 w.property
  have hw12 : PowerSeries.coeff 2 (w.val 1) = 0 := by rw [← hpred.1, hw01]
  have hw11 : PowerSeries.coeff 1 (w.val 1) = 0 := hpred.2.1
  have hw02 : PowerSeries.coeff 2 (w.val 0) = 0 := hpred.2.2 rfl
  let w' : Fin 2 → PowerSeries k := fun i =>
    PowerSeries.mk fun n => PowerSeries.coeff (n + 3) (w.val i)
  have hw_eq : w.val = fun i => PowerSeries.X ^ 3 * w' i := by
    funext i
    fin_cases i
    · ext n
      simp only [coeff_X_pow_mul]
      rcases n with _ | _ | _ | n
      · simpa using hw00
      · simpa using hw01
      · simpa using hw02
      · simp [w']
    · ext n
      simp only [coeff_X_pow_mul]
      rcases n with _ | _ | _ | n
      · simpa using hw10
      · simpa using hw11
      · simpa using hw12
      · simp [w']
  rcases vecX3_decomp w' with ⟨r0, r1, r2, hr0, hr1, hr2, hrw⟩
  let e0f : lattice k false := ⟨![1, 0], vecE0_mem_lattice false⟩
  let e1f : lattice k false := ⟨![0, 1], vecE1_mem_lattice false⟩
  let eTf : lattice k false := ⟨![PowerSeries.X, PowerSeries.X ^ 2], vecT_mem_lattice false⟩
  have hw_span : w = r0 • e0f + r1 • e1f + r2 • eTf := by
    apply Subtype.ext
    rw [hw_eq, hrw]
    rfl
  have hew_lhs : e w = ∑ j : Fin 4, (algebraMap k (ParamRing k) (c j)) • u j := by
    simp only [w, combine, map_sum, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]
  have hew_rhs : e w = r0 • e e0f + r1 • e e1f + r2 • e eTf := by
    rw [hw_span, e.map_add, e.map_add, e.map_smul, e.map_smul, e.map_smul]
  have hew_zero0 :
      PowerSeries.coeff 0 ((e w).val 0) = 0 ∧
      PowerSeries.coeff 1 ((e w).val 0) = 0 ∧
      PowerSeries.coeff 2 ((e w).val 0) = 0 := by
    rw [hew_rhs]
    have h0 := coeff_lt_three_mul_zero r0 hr0 ((e e0f).val 0)
    have h1 := coeff_lt_three_mul_zero r1 hr1 ((e e1f).val 0)
    have h2 := coeff_lt_three_mul_zero r2 hr2 ((e eTf).val 0)
    have hadd : (r0 • e e0f + r1 • e e1f + r2 • e eTf).val 0 =
        r0.val * (e e0f).val 0 + r1.val * (e e1f).val 0 + r2.val * (e eTf).val 0 := rfl
    rw [hadd]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add, map_add, h0.1, h1.1, h2.1, add_zero, add_zero]
    · rw [map_add, map_add, h0.2.1, h1.2.1, h2.2.1, add_zero, add_zero]
    · rw [map_add, map_add, h0.2.2, h1.2.2, h2.2.2, add_zero, add_zero]
  have hew_zero1 : PowerSeries.coeff 0 ((e w).val 1) = 0 := by
    rw [hew_rhs]
    have h0 := coeff_lt_three_mul_zero r0 hr0 ((e e0f).val 1)
    have h1 := coeff_lt_three_mul_zero r1 hr1 ((e e1f).val 1)
    have h2 := coeff_lt_three_mul_zero r2 hr2 ((e eTf).val 1)
    have hadd : (r0 • e e0f + r1 • e e1f + r2 • e eTf).val 1 =
        r0.val * (e e0f).val 1 + r1.val * (e e1f).val 1 + r2.val * (e eTf).val 1 := rfl
    rw [hadd, map_add, map_add, h0.1, h1.1, h2.1, add_zero, add_zero]
  have hew_val : ∀ i : Fin 2, (e w).val i =
      PowerSeries.C (c 0) * (u 0).val i + PowerSeries.C (c 1) * (u 1).val i +
      PowerSeries.C (c 2) * (u 2).val i + PowerSeries.C (c 3) * (u 3).val i := by
    intro i
    rw [hew_lhs, Submodule.coe_sum, Finset.sum_apply, Fin.sum_univ_four]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Subalgebra.smul_def,
      val_algebraMap_paramRing]
  have hew_val0 : (e w).val 0 =
      PowerSeries.C (c 0) + PowerSeries.C (c 2) * PowerSeries.X +
      PowerSeries.C (c 3) * PowerSeries.X ^ 2 := by
    rw [hew_val 0]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hew_val1 : (e w).val 1 =
      PowerSeries.C (c 1) + PowerSeries.C (c 2) * PowerSeries.X ^ 2 := by
    rw [hew_val 1]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hc0 : c 0 = 0 := by
    have h := hew_zero0.1
    rw [hew_val0] at h
    simpa [PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow] using h
  have hc1 : c 1 = 0 := by
    have h := hew_zero1
    rw [hew_val1] at h
    simpa [PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow] using h
  have hc2 : c 2 = 0 := by
    have h := hew_zero0.2.1
    rw [hew_val0] at h
    simpa [PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow] using h
  have hc3 : c 3 = 0 := by
    have h := hew_zero0.2.2
    rw [hew_val0] at h
    simpa [PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_X_pow] using h
  apply hc_ne
  funext j
  fin_cases j
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

end

end MO160992

namespace MO160992

open OMA.S_mo_160992

noncomputable section

universe u

private def basisVec {k : Type u} [Field k] (larger : Bool) : Fin 2 → lattice k larger
  | 0 => ⟨![1, 0], vecE0_mem_lattice larger⟩
  | 1 => ⟨![0, 1], vecE1_mem_lattice larger⟩

private def endMat {k : Type u} [Field k] {larger : Bool}
    (e : Module.End (ParamRing k) (lattice k larger)) :
    Matrix (Fin 2) (Fin 2) (PowerSeries k) :=
  fun i j => (e (basisVec larger j)).val i

private lemma end_apply_eq_mulVec {k : Type u} [Field k] {larger : Bool}
    (e : Module.End (ParamRing k) (lattice k larger)) (v : lattice k larger) (i : Fin 2) :
    (e v).val i = (endMat e).mulVec v.val i := by
  let x6 : ParamRing k := ⟨PowerSeries.X ^ 6, by
    simpa only [mul_one] using X_pow_six_mul_mem_paramRing (1 : PowerSeries k)⟩
  let a0 : ParamRing k := ⟨PowerSeries.X ^ 6 * v.val 0, X_pow_six_mul_mem_paramRing _⟩
  let a1 : ParamRing k := ⟨PowerSeries.X ^ 6 * v.val 1, X_pow_six_mul_mem_paramRing _⟩
  have hx6v : x6 • v = a0 • basisVec larger 0 + a1 • basisVec larger 1 := by
    apply Subtype.ext
    funext j
    fin_cases j
    · change PowerSeries.X ^ 6 * v.val 0 =
        PowerSeries.X ^ 6 * v.val 0 * 1 + PowerSeries.X ^ 6 * v.val 1 * 0
      ring
    · change PowerSeries.X ^ 6 * v.val 1 =
        PowerSeries.X ^ 6 * v.val 0 * 0 + PowerSeries.X ^ 6 * v.val 1 * 1
      ring
  have heq : x6 • e v = a0 • e (basisVec larger 0) + a1 • e (basisVec larger 1) := by
    rw [← e.map_smul, hx6v, e.map_add, e.map_smul, e.map_smul]
  have hi := congrFun (congrArg Subtype.val heq) i
  have hmul : PowerSeries.X ^ 6 * (e v).val i =
      PowerSeries.X ^ 6 * ((endMat e).mulVec v.val i) := by
    change PowerSeries.X ^ 6 * (e v).val i =
      PowerSeries.X ^ 6 * v.val 0 * (e (basisVec larger 0)).val i +
      PowerSeries.X ^ 6 * v.val 1 * (e (basisVec larger 1)).val i at hi
    rw [hi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [endMat]
    ring
  exact X_pow_six_mul_cancel hmul

def endHom (k : Type u) [Field k] (larger : Bool) :
    Module.End (ParamRing k) (lattice k larger) →+* Matrix (Fin 2) (Fin 2) (PowerSeries k) where
  toFun := endMat
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [endMat, basisVec]
  map_mul' e₁ e₂ := by
    apply Matrix.ext
    intro i j
    change (e₁ (e₂ (basisVec larger j))).val i = (endMat e₁ * endMat e₂) i j
    rw [end_apply_eq_mulVec e₁ (e₂ (basisVec larger j)) i, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  map_zero' := by
    apply Matrix.ext
    intro i j
    simp [endMat]
  map_add' e₁ e₂ := by
    apply Matrix.ext
    intro i j
    simp [endMat]

theorem endHom_injective (k : Type u) [Field k] (larger : Bool) :
    Function.Injective (endHom k larger) := by
  intro e₁ e₂ h
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext i
  rw [end_apply_eq_mulVec e₁ v i, end_apply_eq_mulVec e₂ v i]
  have hmat : endMat e₁ = endMat e₂ := h
  rw [hmat]

private lemma mulVec_basis0 {k : Type u} [Field k]
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    A.mulVec (![1, 0] : Fin 2 → PowerSeries k) = ![A 0 0, A 1 0] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_basis1 {k : Type u} [Field k]
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    A.mulVec (![0, 1] : Fin 2 → PowerSeries k) = ![A 0 1, A 1 1] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_vecT {k : Type u} [Field k]
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    A.mulVec (![PowerSeries.X, PowerSeries.X ^ 2] : Fin 2 → PowerSeries k) =
      ![A 0 0 * PowerSeries.X + A 0 1 * PowerSeries.X ^ 2,
        A 1 0 * PowerSeries.X + A 1 1 * PowerSeries.X ^ 2] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma coeff_one_mulX_add_mulX2 {k : Type u} [Field k] (f g : PowerSeries k) :
    PowerSeries.coeff 1 (f * PowerSeries.X + g * PowerSeries.X ^ 2) = PowerSeries.coeff 0 f := by
  rw [map_add, coeff_mul_X_pow 2 1 g, show f * PowerSeries.X = f * PowerSeries.X ^ 1 by simp,
    coeff_mul_X_pow 1 1 f]
  simp

private lemma coeff_two_mulX_add_mulX2 {k : Type u} [Field k] (f g : PowerSeries k) :
    PowerSeries.coeff 2 (f * PowerSeries.X + g * PowerSeries.X ^ 2) =
      PowerSeries.coeff 1 f + PowerSeries.coeff 0 g := by
  rw [map_add, coeff_mul_X_pow 2 2 g, show f * PowerSeries.X = f * PowerSeries.X ^ 1 by simp,
    coeff_mul_X_pow 1 2 f]
  simp

private lemma coefficientOrder_of_mem_range {k : Type u} [Field k] (larger : Bool)
    {A : Matrix (Fin 2) (Fin 2) (PowerSeries k)}
    (hA : A ∈ Set.range (endHom k larger)) : coefficientOrder larger A := by
  rcases hA with ⟨e, rfl⟩
  set A := endHom k larger e
  have hpres : ∀ v : Fin 2 → PowerSeries k, v ∈ lattice k larger →
      A.mulVec v ∈ lattice k larger := by
    intro v hv
    have heq : A.mulVec v = (e ⟨v, hv⟩).val := by
      funext i
      exact (end_apply_eq_mulVec e ⟨v, hv⟩ i).symm
    rw [heq]
    exact (e ⟨v, hv⟩).property
  have h0 := (mem_lattice_iff larger ![A 0 0, A 1 0]).1 (by
    rw [← mulVec_basis0 A]
    exact hpres _ (vecE0_mem_lattice larger))
  have h1 := (mem_lattice_iff larger ![A 0 1, A 1 1]).1 (by
    rw [← mulVec_basis1 A]
    exact hpres _ (vecE1_mem_lattice larger))
  have hT := (mem_lattice_iff larger
      ![A 0 0 * PowerSeries.X + A 0 1 * PowerSeries.X ^ 2,
        A 1 0 * PowerSeries.X + A 1 1 * PowerSeries.X ^ 2]).1 (by
    rw [← mulVec_vecT A]
    exact hpres _ (vecT_mem_lattice larger))
  simp only [latticePred, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 hT
  rw [coeff_one_mulX_add_mulX2, coeff_two_mulX_add_mulX2, coeff_one_mulX_add_mulX2,
    coeff_two_mulX_add_mulX2] at hT
  have hA10_1 : PowerSeries.coeff 1 (A 1 0) = 0 := h0.2.1
  have hA11_1 : PowerSeries.coeff 1 (A 1 1) = 0 := h1.2.1
  have hA00_1_eq : PowerSeries.coeff 1 (A 0 0) = PowerSeries.coeff 2 (A 1 0) := h0.1
  have hA01_1_eq : PowerSeries.coeff 1 (A 0 1) = PowerSeries.coeff 2 (A 1 1) := h1.1
  have hA10_0 : PowerSeries.coeff 0 (A 1 0) = 0 := hT.2.1
  have hA00_0_eq : PowerSeries.coeff 0 (A 0 0) = PowerSeries.coeff 0 (A 1 1) := by
    have := hT.1
    rw [hA10_1, zero_add] at this
    exact this
  cases larger
  · simp only [coefficientOrder, Bool.false_eq_true, ↓reduceIte]
    have hA00_2 : PowerSeries.coeff 2 (A 0 0) = 0 := h0.2.2 rfl
    have hA01_2 : PowerSeries.coeff 2 (A 0 1) = 0 := h1.2.2 rfl
    have hA00_1_neg : PowerSeries.coeff 1 (A 0 0) = -(PowerSeries.coeff 0 (A 0 1)) := by
      have := hT.2.2 rfl
      linear_combination this
    refine ⟨PowerSeries.coeff 0 (A 0 0), PowerSeries.coeff 0 (A 0 1),
      PowerSeries.coeff 1 (A 0 1), ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [block, hA10_0, hA00_0_eq]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [block, hA00_1_neg, hA10_1, hA11_1]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [block, hA00_2, hA01_2, ← hA00_1_eq, hA00_1_neg, ← hA01_1_eq]
  · simp only [coefficientOrder, ↓reduceIte]
    refine ⟨PowerSeries.coeff 0 (A 0 0), PowerSeries.coeff 0 (A 0 1),
      PowerSeries.coeff 1 (A 0 0), PowerSeries.coeff 1 (A 0 1),
      PowerSeries.coeff 2 (A 0 0), PowerSeries.coeff 2 (A 0 1), ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [block, hA10_0, hA00_0_eq]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [block, hA10_1, hA11_1]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [block, ← hA00_1_eq, ← hA01_1_eq]

private lemma mulVec_mem_lattice_of_coefficientOrder {k : Type u} [Field k] (larger : Bool)
    {A : Matrix (Fin 2) (Fin 2) (PowerSeries k)} (hA : coefficientOrder larger A)
    {v : Fin 2 → PowerSeries k} (hv : v ∈ lattice k larger) :
    A.mulVec v ∈ lattice k larger := by
  rw [mem_lattice_iff] at hv ⊢
  rcases hv with ⟨hv1, hv2, hv3⟩
  have hmv0 : A.mulVec v 0 = A 0 0 * v 0 + A 0 1 * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmv1 : A.mulVec v 1 = A 1 0 * v 0 + A 1 1 * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  cases larger
  · simp only [coefficientOrder, Bool.false_eq_true, ↓reduceIte] at hA
    rcases hA with ⟨a, b, c, hb0, hb1, hb2⟩
    have ha00 : PowerSeries.coeff 0 (A 0 0) = a := congrFun (congrFun hb0 0) 0
    have ha01 : PowerSeries.coeff 0 (A 0 1) = b := congrFun (congrFun hb0 0) 1
    have ha10 : PowerSeries.coeff 0 (A 1 0) = 0 := congrFun (congrFun hb0 1) 0
    have ha11 : PowerSeries.coeff 0 (A 1 1) = a := congrFun (congrFun hb0 1) 1
    have hb00 : PowerSeries.coeff 1 (A 0 0) = -b := congrFun (congrFun hb1 0) 0
    have hb01 : PowerSeries.coeff 1 (A 0 1) = c := congrFun (congrFun hb1 0) 1
    have hb10 : PowerSeries.coeff 1 (A 1 0) = 0 := congrFun (congrFun hb1 1) 0
    have hb11 : PowerSeries.coeff 1 (A 1 1) = 0 := congrFun (congrFun hb1 1) 1
    have hc00 : PowerSeries.coeff 2 (A 0 0) = 0 := congrFun (congrFun hb2 0) 0
    have hc01 : PowerSeries.coeff 2 (A 0 1) = 0 := congrFun (congrFun hb2 0) 1
    have hc10 : PowerSeries.coeff 2 (A 1 0) = -b := congrFun (congrFun hb2 1) 0
    have hc11 : PowerSeries.coeff 2 (A 1 1) = c := congrFun (congrFun hb2 1) 1
    have hv02 : PowerSeries.coeff 2 (v 0) = 0 := hv3 rfl
    refine ⟨?_, ?_, fun _ => ?_⟩
    · rw [hmv0, hmv1, map_add, map_add, coeff_one_mul, coeff_one_mul, coeff_two_mul, coeff_two_mul,
        ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hc10, hc11, hv1, hv2]
      ring
    · rw [hmv1, map_add, coeff_one_mul, coeff_one_mul, ha10, ha11, hb10, hb11, hv2]
      ring
    · rw [hmv0, map_add, coeff_two_mul, coeff_two_mul,
        ha00, ha01, hb00, hb01, hc00, hc01, hv02, hv2, ← hv1]
      ring
  · simp only [coefficientOrder, ↓reduceIte] at hA
    rcases hA with ⟨a, b, c, d, e, f, hb0, hb1, hb2⟩
    have ha00 : PowerSeries.coeff 0 (A 0 0) = a := congrFun (congrFun hb0 0) 0
    have ha01 : PowerSeries.coeff 0 (A 0 1) = b := congrFun (congrFun hb0 0) 1
    have ha10 : PowerSeries.coeff 0 (A 1 0) = 0 := congrFun (congrFun hb0 1) 0
    have ha11 : PowerSeries.coeff 0 (A 1 1) = a := congrFun (congrFun hb0 1) 1
    have hb00 : PowerSeries.coeff 1 (A 0 0) = c := congrFun (congrFun hb1 0) 0
    have hb01 : PowerSeries.coeff 1 (A 0 1) = d := congrFun (congrFun hb1 0) 1
    have hb10 : PowerSeries.coeff 1 (A 1 0) = 0 := congrFun (congrFun hb1 1) 0
    have hb11 : PowerSeries.coeff 1 (A 1 1) = 0 := congrFun (congrFun hb1 1) 1
    have hc10 : PowerSeries.coeff 2 (A 1 0) = c := congrFun (congrFun hb2 1) 0
    have hc11 : PowerSeries.coeff 2 (A 1 1) = d := congrFun (congrFun hb2 1) 1
    refine ⟨?_, ?_, fun h => by cases h⟩
    · rw [hmv0, hmv1, map_add, map_add, coeff_one_mul, coeff_one_mul, coeff_two_mul, coeff_two_mul,
        ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hc10, hc11, hv1, hv2]
      ring
    · rw [hmv1, map_add, coeff_one_mul, coeff_one_mul, ha10, ha11, hb10, hb11, hv2]
      ring

theorem mem_range_endHom_iff (k : Type u) [Field k] (larger : Bool)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    A ∈ Set.range (endHom k larger) ↔ coefficientOrder larger A := by
  constructor
  · exact coefficientOrder_of_mem_range larger
  · intro hA
    let e : Module.End (ParamRing k) (lattice k larger) :=
      { toFun := fun v => ⟨A.mulVec v.val, mulVec_mem_lattice_of_coefficientOrder larger hA v.property⟩
        map_add' := fun u v => by
          apply Subtype.ext
          exact Matrix.mulVec_add A u.val v.val
        map_smul' := fun r v => by
          apply Subtype.ext
          change A.mulVec (r.val • v.val) = r.val • A.mulVec v.val
          exact Matrix.mulVec_smul A r.val v.val }
    refine ⟨e, ?_⟩
    apply Matrix.ext
    intro i j
    fin_cases j
    · change (A.mulVec ![1, 0]) i = A i 0
      rw [mulVec_basis0]
      fin_cases i <;> rfl
    · change (A.mulVec ![0, 1]) i = A i 1
      rw [mulVec_basis1]
      fin_cases i <;> rfl

private lemma block_mul {k : Type u} [Field k] (n : ℕ)
    (A B : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    block n (A * B) = ∑ r ∈ Finset.range (n + 1), block r A * block (n - r) B := by
  ext i j
  simp only [block, Matrix.mul_apply, Fin.sum_univ_two, map_add, PowerSeries.coeff_mul,
    Matrix.sum_apply, Finset.sum_add_distrib]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a (A i 0) * PowerSeries.coeff b (B 0 j)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      PowerSeries.coeff a (A i 1) * PowerSeries.coeff b (B 1 j))]

private lemma block_zero_mul {k : Type u} [Field k]
    (A B : Matrix (Fin 2) (Fin 2) (PowerSeries k)) :
    block 0 (A * B) = block 0 A * block 0 B := by
  simpa using block_mul 0 A B

private lemma eq_zero_of_idempotent_block_zero {k : Type u} [Field k]
    {A : Matrix (Fin 2) (Fin 2) (PowerSeries k)}
    (hidem : A * A = A) (h0 : block 0 A = 0) : A = 0 := by
  have hall : ∀ n : ℕ, block n A = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact h0
      | succ m =>
        have hm : block (m + 1) A = block (m + 1) (A * A) := by rw [hidem]
        rw [hm, block_mul]
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_range] at hr
        by_cases hr0 : r = 0
        · subst hr0
          rw [h0, zero_mul]
        · by_cases hrm : r = m + 1
          · subst hrm
            rw [Nat.sub_self, h0, mul_zero]
          · have hlt : r < m + 1 := by omega
            rw [ih r hlt, zero_mul]
  apply Matrix.ext
  intro i j
  ext n
  have hnij := congrFun (congrFun (hall n) i) j
  simpa [block] using hnij

theorem end_idempotent_eq_zero_or_one (k : Type u) [Field k] (larger : Bool)
    (e : Module.End (ParamRing k) (lattice k larger)) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  set A := endHom k larger e
  have hAA : A * A = A := by
    rw [← map_mul, he]
  have hord : coefficientOrder larger A :=
    (mem_range_endHom_iff k larger A).1 ⟨e, rfl⟩
  have hb0 : ∃ a b : k, block 0 A = !![a, b; 0, a] := by
    cases larger
    · simp only [coefficientOrder, Bool.false_eq_true, ↓reduceIte] at hord
      rcases hord with ⟨a, b, _, h, _, _⟩
      exact ⟨a, b, h⟩
    · simp only [coefficientOrder, ↓reduceIte] at hord
      rcases hord with ⟨a, b, _, _, _, _, h, _, _⟩
      exact ⟨a, b, h⟩
  rcases hb0 with ⟨a, b, hA0⟩
  have hsq : block 0 A * block 0 A = block 0 A := by
    rw [← block_zero_mul, hAA]
  have ha2 : a * a = a := by
    have h00 := congrFun (congrFun hsq 0) 0
    rw [hA0] at h00
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
  have hab : a * b + b * a = b := by
    have h01 := congrFun (congrFun hsq 0) 1
    rw [hA0] at h01
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01
  have ha01 : a = 0 ∨ a = 1 := by
    have hfac : a * (a - 1) = 0 := by linear_combination ha2
    rcases mul_eq_zero.1 hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  rcases ha01 with rfl | rfl
  · left
    have hb : b = 0 := by linear_combination -hab
    have hzero : block 0 A = 0 := by
      rw [hA0, hb]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hA0' : A = 0 := eq_zero_of_idempotent_block_zero hAA hzero
    apply endHom_injective k larger
    rw [map_zero]
    exact hA0'
  · right
    have hb : b = 0 := by linear_combination hab
    set B : Matrix (Fin 2) (Fin 2) (PowerSeries k) := 1 - A
    have hBB : B * B = B := by
      simp only [B, sub_mul, mul_sub, one_mul, mul_one, hAA]
      abel
    have hB0 : block 0 B = 0 := by
      ext i j
      have hsub : block 0 B i j = block 0 (1 : Matrix (Fin 2) (Fin 2) (PowerSeries k)) i j -
          block 0 A i j := by
        simp [B, block]
      rw [hsub, hA0, hb]
      fin_cases i <;> fin_cases j <;> simp [block, PowerSeries.coeff_one]
    have hB_zero : B = 0 := eq_zero_of_idempotent_block_zero hBB hB0
    have hA1 : A = 1 := (sub_eq_zero.1 hB_zero).symm
    apply endHom_injective k larger
    rw [map_one]
    exact hA1

end

end MO160992

theorem OMA.solution : type_of% @OMA.S_mo_160992.main := by
  intro k _ _ _
  refine ⟨MO160992.paramRing_iso k, MO160992.lattice_not_iso k, ?_⟩
  intro larger
  exact ⟨MO160992.lattice_finite k larger,
    MO160992.lattice_rank k larger,
    MO160992.end_idempotent_eq_zero_or_one k larger,
    ⟨MO160992.endHom k larger,
      MO160992.endHom_injective k larger,
      MO160992.mem_range_endHom_iff k larger⟩⟩
