import OMAReductions.R_Erdos373_erdos_373_R1_H1_R3
import Mathlib

/-!
# Proof of `Erdos373.erdos_373.R1.H1.R3.H2`

Instantiates the canonical abc conjecture at `ε = 1` on the coprime triple `(1, m, m + 1)`,
yielding `m + 1 < K * r ^ 2`, which with `r ^ 3 < m + 1` forces `r < K` and `m < K ^ 3`
for all `m ≥ 1` (hence finiteness with `E = 3`).
-/

theorem OMA.solution : OMA.R_Erdos373_erdos_373_R1_H1_R3.H2 := by
  intro habc
  obtain ⟨K, hK⟩ := habc 1 one_pos
  have hK1 : 1 ≤ max K 1 := le_max_right K 1
  refine ⟨3, (Set.finite_lt_nat (Nat.ceil ((max K 1) ^ 3) + 1)).subset ?_⟩
  intro m hm
  change (∏ p ∈ (m * (m + 1)).primeFactors, p) ^ 3 < m + 1 at hm
  by_cases hm0 : m = 0
  · subst hm0; exact Nat.succ_pos _
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hcop : Nat.Coprime m (m + 1) := by
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
    have hpair : ({1, m, m + 1} : Set ℕ).Pairwise Nat.Coprime := by
      intro x hx y hy hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Nat.coprime_one_left _
      · exact Nat.coprime_one_left _
      · exact Nat.coprime_one_right _
      · exact absurd rfl hxy
      · exact hcop
      · exact Nat.coprime_one_right _
      · exact hcop.symm
      · exact absurd rfl hxy
    have hlt := hK 1 m (m + 1) one_pos hm_pos (Nat.succ_pos m) hpair (by omega)
    simp only [one_mul] at hlt
    set r : ℕ := ∏ p ∈ (m * (m + 1)).primeFactors, p
    have hr_pos : 0 < r := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hlt' : ((m + 1 : ℕ) : ℝ) < K * (r : ℝ) ^ 2 := by
      have : (r : ℝ) ^ ((1 : ℝ) + 1) = (r : ℝ) ^ (2 : ℕ) := by norm_num
      rwa [this] at hlt
    have hm' : (r : ℝ) ^ 3 < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm
    have hMK : K ≤ max K 1 := le_max_left K 1
    have hltM : ((m + 1 : ℕ) : ℝ) < max K 1 * (r : ℝ) ^ 2 :=
      lt_of_lt_of_le hlt' (mul_le_mul_of_nonneg_right hMK (by positivity))
    have hrM : (r : ℝ) < max K 1 := by
      have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
      have hcomb : (r : ℝ) * (r : ℝ) ^ 2 < max K 1 * (r : ℝ) ^ 2 := by
        calc (r : ℝ) * (r : ℝ) ^ 2 = (r : ℝ) ^ 3 := by ring
          _ < ((m + 1 : ℕ) : ℝ) := hm'
          _ < max K 1 * (r : ℝ) ^ 2 := hltM
      exact lt_of_mul_lt_mul_right hcomb hr2_pos.le
    have hm_bound : (m : ℝ) < (max K 1) ^ 3 := by
      have hr2 : (r : ℝ) ^ 2 ≤ (max K 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) hrM.le 2
      have h1 : ((m + 1 : ℕ) : ℝ) < (max K 1) ^ 3 := by
        calc ((m + 1 : ℕ) : ℝ) < max K 1 * (r : ℝ) ^ 2 := hltM
          _ ≤ max K 1 * (max K 1) ^ 2 := mul_le_mul_of_nonneg_left hr2 (by linarith)
          _ = (max K 1) ^ 3 := by ring
      push_cast at h1
      linarith
    have hm_ceil : m < Nat.ceil ((max K 1) ^ 3) + 1 := by
      have hle : (m : ℝ) ≤ (Nat.ceil ((max K 1) ^ 3) : ℝ) :=
        hm_bound.le.trans (Nat.le_ceil _)
      have : m ≤ Nat.ceil ((max K 1) ^ 3) := by exact_mod_cast hle
      omega
    exact hm_ceil
