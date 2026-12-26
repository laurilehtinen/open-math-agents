import OMAReductions.R_Erdos887_erdos_887_parts_ii_R3_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0a7d702,
path lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms, license Apache-2.0) and Max Guillabert / CRX, max-otc/crx-erdos-887 (https://github.com/max-otc/crx-erdos-887, license Apache-2.0).
This closed atomic reduction tree partitions the 636-module (~4.49 MB stripped)
proof of `Erdos887.erdos_887.parts.ii` into 14 reductions and 15 leaf proofs,
each <= 450 KB and <= 250 local definitions per reduction.
(All `set_option`, `attribute`, `notation`, `scl`/`diag_bound` tactics, and
disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

noncomputable section
open OAI.NumberTheory.Transcendence.Arith NumberField OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
namespace OAI.NumberTheory.Vojta.Unbounded
variable (F : Type) [Field F] [NumberField F]
lemma one_le_cost {u : ℝ} (hu : 0 ≤ u) : 1 ≤ cost u F :=
  one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).succ_le) hu)
    (le_add_of_nonneg_right (logRD_nonneg F))

end OAI.NumberTheory.Vojta.Unbounded
end
theorem OMA.solution : OMA.R_Erdos887_erdos_887_parts_ii_R3_H2_R1.H1 := fun F _ _ {u} hu => @OAI.NumberTheory.Vojta.Unbounded.one_le_cost F _ _ u hu
