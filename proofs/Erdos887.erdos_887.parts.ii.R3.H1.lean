import OMAReductions.R_Erdos887_erdos_887_parts_ii_R3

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
namespace OAI.NumberTheory.ABC
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
variable {K : Type} [Field K] [NumberField K]
lemma hasMean_height_div (a b : K) :
    HasMean (fun v : Place K => log (max (v.abv a) (v.abv b))) (height (a / b)) := by
  have h := hasMean_projectiveHeight (Set.finite_range ![a, b])
  simp only [abvMax_pair, projectiveHeight_pair] at h
  exact h

end OAI.NumberTheory.ABC
end
theorem OMA.solution : OMA.R_Erdos887_erdos_887_parts_ii_R3.H1 := fun {K} _ _ a b => @OAI.NumberTheory.ABC.hasMean_height_div K _ _ a b
