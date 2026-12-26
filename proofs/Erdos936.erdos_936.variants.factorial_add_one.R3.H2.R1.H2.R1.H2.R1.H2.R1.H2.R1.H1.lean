import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open Filter
open scoped Pointwise
variable {S : Type} {m : Mode} {a : Obj S}
theorem stable_ray [Fintype S] [Nonempty S] (ha : a.Allowed m) : Stable (ray m a) where
  entry {k} hk := by
    let z := Traj.konst (a ^ k) (ha.pow k)
    let y := Traj.sample hk (ray m a ^ k)
    have g : Tx (ray m a) (y * z) := by
      refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
      rw [ray_atN ha]
      rintro _ rfl
      change ∃ _ ∈ (ray m a ^ k).atN (n / k) * ({a ^ k} : Set (Obj S)), _
      rw [Traj.pow_atN, ray_atN ha, Set.singleton_pow, Set.singleton_mul_singleton,
        ← pow_mul, ← pow_add]
      exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.lt_div_mul_add hk).le⟩
    have h : Tx z 1 := Tx.konst _ _
    exact g.trans (by simpa only [mul_one] using tx_compatible.mul_left y h)
  exit {k} hk := by
    refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
    rw [Traj.sample_atN, Traj.pow_atN, ray_atN ha, ray_atN ha, Set.singleton_pow, ← pow_mul]
    rintro _ rfl
    exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.div_mul_le_self ..)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := fun {S m a} _ _ ha => @OAI.NumberTheory.Transcendence.Tensor.Tropical.stable_ray S m a _ _ ha
