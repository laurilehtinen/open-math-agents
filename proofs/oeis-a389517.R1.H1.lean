import OMAReductions.R_oeis_a389517_R1

open OMA.S_oeis_a389517

namespace SquarePrimeSums

private def table : List (ℕ × ℕ) :=
  [(1,2), (2,7), (3,23), (4,53), (5,97), (6,151), (7,227), (8,311),
   (9,419), (10,541), (11,661), (12,827), (13,1009), (14,1193), (15,1427),
   (16,1619), (17,1879), (18,2143), (19,2437), (20,2741), (21,3083),
   (22,3461), (23,3803), (24,4211), (25,4637), (26,5051), (27,5519),
   (28,6007), (29,6481), (30,6997), (31,7573)]

private def trial (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt+1)).all (fun d => decide (d < 2 ∨ ¬ d ∣ n))

private lemma trial_iff (n : ℕ) : trial n = true ↔ n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨hn, fun d hd hs => (h d (by omega)).resolve_left (by omega)⟩
  · rintro ⟨hn,h⟩
    exact ⟨hn, fun d hd => by by_cases hs : d < 2
                              · exact Or.inl hs
                              · exact Or.inr (h d (by omega) (by omega))⟩

local instance (n : ℕ) : Decidable n.Prime := decidable_of_iff _ (trial_iff n)

/-- Count primes only in the new interval between consecutive table entries. -/
private def ranks (lo before : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k,p) :: rest =>
    decide (lo ≤ p ∧ 0 < k ∧ p.Prime ∧
      before + Nat.count (fun j => (lo+j).Prime) (p-lo) = k^2-1) &&
    ranks (p+1) (k^2) rest

private lemma ranks_sound {xs : List (ℕ × ℕ)} {lo before : ℕ}
    (hlo : Nat.count Nat.Prime lo = before) (h : ranks lo before xs = true) :
    ∀ x ∈ xs, 0 < x.1 ∧ prime (x.1^2) = x.2 := by
  induction xs generalizing lo before with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k,p⟩ := x
    obtain ⟨hrow,ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hk,hp,hn⟩ := of_decide_eq_true hrow
    have hc : Nat.count Nat.Prime p = k^2-1 := by
      have he := Nat.count_add Nat.Prime lo (p-lo)
      rwa [Nat.add_sub_of_le hl, hlo, hn] at he
    have hs : Nat.count Nat.Prime (p+1) = k^2 := by
      rw [Nat.count_succ, hc, if_pos hp]
      have : 0 < k^2 := pow_pos hk _
      omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hk, by simpa only [prime, ← hc] using Nat.nth_count hp⟩
    · exact ih hs ht x hx

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
private theorem table_ranks : ranks 0 0 table = true := by decide +kernel

private def primeValues : List ℕ := table.map Prod.snd

private lemma indexed {p : ℕ} (h : p ∈ primeValues) : ∃ k, 1 ≤ k ∧ prime (k^2) = p := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact ⟨x.1, ranks_sound (Nat.count_zero Nat.Prime) table_ranks x hx⟩

/-- Shift the old sum set by each allowed prime and take the union. -/
private def addOne (old : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => (old <<< p) ||| addOne old ps

private lemma unshift {old i : ℕ} {ps : List ℕ}
    (h : (addOne old ps).testBit i = true) :
    ∃ p ∈ ps, ∃ j, old.testBit j = true ∧ p+j=i := by
  induction ps with
  | nil => simp [addOne] at h
  | cons p ps ih =>
    rw [addOne, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨p,List.mem_cons_self,i-p,h.2,by omega⟩
    · obtain ⟨q,hq,j,hj,he⟩ := ih h
      exact ⟨q,List.mem_cons_of_mem _ hq,j,hj,he⟩

private def stage : ℕ → ℕ
  | 0 => addOne 0 primeValues
  | n+1 => addOne (n+1) primeValues

private lemma stage_eq (n : ℕ) : stage n = addOne n primeValues := by cases n <;> rfl

private def four : ℕ := stage (stage (stage (stage 1)))

private def covers : ℕ → Bool
  | 0 => false
  | n+1 => (List.range 1714).all (fun i => (n+1).testBit (2*(3287+i)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
private theorem coverage : covers four = true := by decide +kernel

private lemma covered {v : ℕ} (h : covers v = true) :
    (List.range 1714).all (fun i => v.testBit (2*(3287+i))) = true := by
  cases v with
  | zero => contradiction
  | succ v => exact h

theorem finite_range : OMA.R_oeis_a389517_R1.H1 := by
  intro n hn hu
  have hi : n-3287 ∈ List.range 1714 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (covered coverage) (n-3287) hi
  change four.testBit (2*(3287+(n-3287))) = true at h
  rw [Nat.add_sub_of_le (by omega : 3287 ≤ n)] at h
  simp only [four, stage_eq] at h
  obtain ⟨p,hp,i,hi,ep⟩ := unshift h
  obtain ⟨q,hq,j,hj,eq⟩ := unshift hi
  obtain ⟨r,hr,l,hl,er⟩ := unshift hj
  obtain ⟨s,hs,v,hv,es⟩ := unshift hl
  have hz : v = 0 := by
    cases v with
    | zero => rfl
    | succ v => simp [Nat.testBit_succ] at hv
  obtain ⟨a,ha,ea⟩ := indexed hp
  obtain ⟨b,hb,eb⟩ := indexed hq
  obtain ⟨c,hc,ec⟩ := indexed hr
  obtain ⟨d,hd,ed⟩ := indexed hs
  exact ⟨a,b,c,d,ha,hb,hc,hd,by omega⟩

end SquarePrimeSums

theorem OMA.solution : OMA.R_oeis_a389517_R1.H1 := SquarePrimeSums.finite_range
