import OMAReductions.R_Erdos887_erdos_887_parts_ii_R3_H2_R1_H2_R1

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
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Filter NumberField MvPolynomial
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Transcendence.Arith
open Fintype (card)
open scoped Matrix
open Assembly
theorem uniformFormsBound_of_listObstruction [Fact OAI.JR._milestoneProp_2] {deg}
    (jet : JetCount.WittPolynomialBound deg) (plan : ProbePlan.SavingsBound)
    (fo : FiniteObstruction.ListObstruction) : UniformFormsBound deg := by
  intro α β _ _ _ _ _ _ d
  obtain ⟨comp, h⟩ := jet α β
  refine ⟨comp, ?_⟩
  intro γ _ _ _ idx base M E hE
  obtain ⟨s, T₀, ρ, hs, hT₀, hρ, hρ', h⟩ := h E hE
  have : NeZero s := ⟨(lt_of_lt_of_le (by norm_num) hs).ne'⟩
  obtain ⟨Q, hQ, hom, works⟩ :=
    Descent.descend (good M E s T₀ ρ) (d E) s (h.mono fun _ hp _ => hp _)
  refine ⟨Q, hQ, hom, fun u hu => ?_⟩
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  have hle : ρ ≤ 1 := hρ'.trans <| div_le_self zero_le_one <|
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hE0)
  obtain ⟨k, av, τ, σ, _, _, _, _, _, plans, fin, C₀, get⟩ :=
    ((scales fo (card β) hs hE0 hρ hu).and (plan α β γ idx E ρ hE hρ hρ')).exists
  have := fin.to_subtype
  have he := eventually_all.mpr fun F : plans => bound (base := base) hT₀ hρ hle works av F.val
  obtain ⟨C, no, th, hC⟩ :=
    (he.and ((threshold hu C₀).and (eventually_ge_atTop 0))).exists
  refine ⟨card α * card γ * C, ?_⟩
  intro K _ _ a ne ha rel sel
  rcases le_total (projectiveHeight a) (C * cost u K) with lo|hi
  · have hn : 0 ≤ factor α γ E * projectiveHeight a + radical a :=
      add_nonneg (mul_nonneg (by unfold factor; positivity)
        (projectiveHeight_nonneg _)) (radical_nonneg _)
    rw [mul_assoc ((card α : ℝ) * card γ)]
    exact (mean_sum_lam_le ha _).trans <| (mul_le_mul_of_nonneg_left lo
      (by positivity)).trans (le_add_of_nonneg_left hn)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (cost_pos _ _).le)
  by_contra! win
  obtain ⟨F, mem, y, ⟨c, hc, hy⟩, modest, cheap⟩ :=
    get K a ((th K).trans hi) ha ⟨sel, win⟩
  have tall := (le_mul_of_one_le_right hC ((Fact.out (p := OAI.JR._milestoneProp_2)) K hu.le)).trans hi
  have e b : algebraMap (𝓞 K) K ∘ F.val y ∘ idx b = c • (a ∘ idx b) :=
    funext fun _ => hy _
  refine no ⟨F, mem⟩ ⟨_, tall, K, inferInstance, inferInstance, y,
    hi, modest, cheap, ?_, ?_⟩
  · intro b
    have hr : (frame K (M b)).val *ᵥ (a ∘ idx b) = a ∘ idx base := rel b
    funext i
    apply RingOfIntegers.coe_injective
    rw [frame_map, e, Matrix.mulVec_smul, hr]
    exact congrFun (e base).symm i
  · change aeval (algebraMap (𝓞 K) K ∘ F.val y ∘ idx base) Q ≠ 0
    rw [e, Curve.aeval_smul hom]
    exact mul_ne_zero (pow_ne_zero _ hc) ne

end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end
theorem OMA.solution : OMA.R_Erdos887_erdos_887_parts_ii_R3_H2_R1_H2_R1.H1 := by
  intro hm2
  letI : Fact OAI.JR._milestoneProp_2 := ⟨hm2⟩
  exact @OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound_of_listObstruction _
