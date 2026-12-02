import OMAReductions.R_oeis_a211190_R1

open OMA.S_oeis_a211190

/-- In descending order each entry must be within one of the sum of those after it. -/
private def noGap : List ℕ → Bool
  | [] => true
  | x :: xs => decide (x ≤ xs.sum + 1) && noGap xs

private lemma fills {xs : List ℕ} (hn : xs.Nodup) (hg : noGap xs = true)
    {k : ℕ} (hk : k ≤ xs.sum) : ∃ s : Finset ℕ, s ⊆ xs.toFinset ∧ ∑ d ∈ s, d = k := by
  induction xs generalizing k with
  | nil =>
    simp only [List.sum_nil, Nat.le_zero] at hk
    exact ⟨∅, Finset.empty_subset _, by simp [hk]⟩
  | cons x xs ih =>
    obtain ⟨hx, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨hgap, hg'⟩ := Bool.and_eq_true_iff.mp hg
    have hstep := of_decide_eq_true hgap
    simp only [List.sum_cons] at hk
    by_cases h : k ≤ xs.sum
    · obtain ⟨s, hs, he⟩ := ih hn' hg' h
      exact ⟨s, hs.trans (by simp), he⟩
    · obtain ⟨s, hs, he⟩ := ih hn' hg' (show k-x ≤ xs.sum by omega)
      have hxs : x ∉ s := fun hm => hx (List.mem_toFinset.mp (hs hm))
      refine ⟨insert x s, ?_, ?_⟩
      · simpa only [List.toFinset_cons] using Finset.insert_subset_insert x hs
      · rw [Finset.sum_insert hxs, he]
        omega

private def divisorsDesc (m : ℕ) : List ℕ :=
  ((List.range (m+1)).filter (fun d => decide (0 < d ∧ d ∣ m))).reverse

private lemma enumerates_divisors {m : ℕ} (hm : 0 < m) :
    (divisorsDesc m).toFinset = m.divisors := by
  ext d
  simp only [divisorsDesc, List.mem_toFinset, List.mem_reverse, List.mem_filter,
    List.mem_range, decide_eq_true_eq, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2.2, hm.ne'⟩, fun h =>
    ⟨by have := Nat.le_of_dvd hm h.1; omega, Nat.pos_of_dvd_of_pos h.1 hm, h.1⟩⟩

private def practicalCheck (m : ℕ) : Bool :=
  decide (0 < m) && noGap (divisorsDesc m)

private lemma practical_of_check {m : ℕ} (hm : practicalCheck m = true) : Practical m := by
  obtain ⟨hp, hg⟩ := Bool.and_eq_true_iff.mp hm
  refine ⟨of_decide_eq_true hp, ?_⟩
  intro k hk
  have hlist := enumerates_divisors (of_decide_eq_true hp)
  have hn : (divisorsDesc m).Nodup := by
    simp [divisorsDesc, List.Nodup.filter, List.nodup_range]
  have hsum : (∑ d ∈ m.divisors, d) = (divisorsDesc m).sum := by
    simpa [hlist] using List.sum_toFinset id hn
  obtain ⟨s, hs, he⟩ := fills hn hg (hsum ▸ hk)
  exact ⟨s, hlist ▸ hs, he⟩

private def primes : List ℕ :=
  [3,5,7,17,19,29,31,41,89,127,197,199,271,307,379,461,463,521,701,
   727,811,859,881,929,967,991,1231,1289,1301,1409]

private def sandwichCheck (p : ℕ) : Bool :=
  decide p.Prime && practicalCheck (p-1) && practicalCheck (p+1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private lemma good_primes : ∀ p ∈ primes, S p := by
  have h : primes.all sandwichCheck = true := by decide +kernel
  intro p hp
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp h) p hp)
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h₁
  exact ⟨of_decide_eq_true h₀, practical_of_check h₁, practical_of_check h₂⟩

/-- The set bits encode the sums of one weighted prime and one previously attainable value. -/
private def shifts (w tail : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => (tail <<< (w*p)) ||| shifts w tail ps

private lemma split_bit {w tail i : ℕ} {ps : List ℕ}
    (hi : (shifts w tail ps).testBit i = true) :
    ∃ p ∈ ps, ∃ j, tail.testBit j = true ∧ w*p+j = i := by
  induction ps with
  | nil => simp [shifts] at hi
  | cons p ps ih =>
    rw [shifts, Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨p, List.mem_cons_self, i-w*p, h.2, by omega⟩
    · obtain ⟨q,hq,j,hj,he⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, j, hj, he⟩

private def attainable : ℕ := shifts 1 (shifts 2 (shifts 3 1 primes) primes) primes

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
private lemma all_bits :
    (List.range 2992).all (fun i => attainable.testBit (2*(i+9))) = true := by decide

theorem OMA.solution : OMA.R_oeis_a211190_R1.H1 := by
  intro n hn hu
  have hm : n-9 ∈ List.range 2992 := List.mem_range.mpr (by omega)
  have hb := List.all_eq_true.mp all_bits (n-9) hm
  have he : n-9+9 = n := by omega
  change attainable.testBit (2*(n-9+9)) = true at hb
  rw [he] at hb
  obtain ⟨p,hp,u,hu',ep⟩ := split_bit hb
  obtain ⟨q,hq,v,hv,eq⟩ := split_bit hu'
  obtain ⟨r,hr,j,hj,er⟩ := split_bit hv
  have hj0 : j = 0 := by
    cases j with
    | zero => rfl
    | succ k => simp [Nat.testBit_succ] at hj
  unfold a
  apply (Set.ncard_pos ?_).2
  · refine ⟨(p,q,r), ?_⟩
    change p + 2*q + 3*r = 2*n ∧ S p ∧ S q ∧ S r
    exact ⟨by omega, good_primes _ hp, good_primes _ hq, good_primes _ hr⟩
  · apply ((Set.finite_le_nat (2*n)).prod
        ((Set.finite_le_nat (2*n)).prod (Set.finite_le_nat (2*n)))).subset
    rintro ⟨x,y,z⟩ h
    obtain ⟨e, _⟩ := h
    exact ⟨by dsimp at e ⊢; omega, by dsimp at e ⊢; omega, by dsimp at e ⊢; omega⟩
