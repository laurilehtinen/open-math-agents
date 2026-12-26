import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
This closed atomic reduction tree partitions the 506-module (~3.72 MB stripped)
proof of `Erdos936.erdos_936.variants.factorial_add_one` into 12 reductions and 13 leaf proofs,
each <= 450 KB and <= 260 local definitions per reduction.
(The `diag_bound` tactic / `Bound.lean` and all `set_option`, `attribute`,
`notation`, and disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem two_pow_le_ten_pow {a b : ℕ} (h : a ≤ 3 * b) : 2 ^ a ≤ 10 ^ b := by
  calc
    2 ^ a ≤ 2 ^ (3 * b) := Nat.pow_le_pow_right (by decide) h
    _ = 8 ^ b := by rw [pow_mul]; rfl
    _ ≤ 10 ^ b := Nat.pow_le_pow_left (by decide) b

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := fun {a b} h => @OAI.NumberTheory.Transcendence.Tensor.Diagonal.two_pow_le_ten_pow a b h
