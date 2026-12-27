import OMAReductions.R_wp_rokhlin_s_R3_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wp-rokhlin-s.R3. -/

open Filter Topology MeasureTheory
open scoped BigOperators

theorem OMA.solution : OMA.R_wp_rokhlin_s_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro _ _ _ hmain
  intro X _ μ _ T hpres hmix A B C hA hB hC
  have hmixOAI : OAI.Rokhlin.IsMixing μ T := by
    intro U V hU hV
    rw [tendsto_iff_eventually]
    intro p hp
    have hpos : ∀ᶠ n : ℕ in atTop, p (μ (U ∩ OAI.Rokhlin.timeMap T (n : ℤ) ⁻¹' V)) := by
      have hmix' := hmix V U hV hU
      rw [mul_comm] at hmix'
      have h1 := hmix'.eventually hp
      filter_upwards [h1] with n hn
      have heq : (⇑T)^[n] ⁻¹' V ∩ U = U ∩ OAI.Rokhlin.timeMap T (n : ℤ) ⁻¹' V := by
        rw [OAI.Rokhlin.timeMap_nat, Set.inter_comm]
      simpa only [heq] using hn
    have hneg : ∀ᶠ n : ℕ in atTop, p (μ (U ∩ OAI.Rokhlin.timeMap T (-(n : ℤ)) ⁻¹' V)) := by
      have h1 := (hmix U V hU hV).eventually hp
      filter_upwards [h1] with n hn
      have hmp : MeasurePreserving ((⇑T)^[n]) μ μ := hpres.iterate n
      have hset : ((⇑T)^[n]) ⁻¹' (U ∩ OAI.Rokhlin.timeMap T (-(n : ℤ)) ⁻¹' V) =
          ((⇑T)^[n]) ⁻¹' U ∩ V := by
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, OAI.Rokhlin.timeMap_neg_nat]
        have hinv : ∀ (k : ℕ) (y : X), (⇑T.symm)^[k] ((⇑T)^[k] y) = y := by
          intro k
          induction k with
          | zero => intro y; rfl
          | succ m ih =>
            intro y
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply', T.symm_apply_apply, ih]
        simp only [hinv]
      have hmeas : μ (U ∩ OAI.Rokhlin.timeMap T (-(n : ℤ)) ⁻¹' V) = μ ((⇑T)^[n] ⁻¹' U ∩ V) := by
        rw [← hset]
        exact (hmp.measure_preimage (hU.inter ((OAI.Rokhlin.timeMap_measurable T (-(n : ℤ))) hV)).nullMeasurableSet).symm
      simpa only [hmeas] using hn
    rw [eventually_atTop] at hpos hneg
    obtain ⟨N1, hN1⟩ := hpos
    obtain ⟨N2, hN2⟩ := hneg
    rw [eventually_comap, eventually_atTop]
    refine ⟨max N1 N2, fun m hm z hz => ?_⟩
    subst hz
    by_cases hzn : 0 ≤ z
    · have : z = (z.natAbs : ℤ) := (Int.natAbs_of_nonneg hzn).symm
      rw [this]
      exact hN1 z.natAbs (le_trans (le_max_left _ _) hm)
    · have : z = -(z.natAbs : ℤ) := by
        have h1 : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hzn)
        omega
      rw [this]
      exact hN2 z.natAbs (le_trans (le_max_right _ _) hm)
  have h3 := hmain X μ T hpres hmixOAI 3 (by norm_num)
  let As : Fin 3 → Set X := ![A, B, C]
  have hAs : ∀ i : Fin 3, MeasurableSet (As i) := by
    intro i; fin_cases i <;> simpa [As]
  have hlim := h3 As hAs
  let toGaps : ℕ × ℕ → (Fin 2 → ℕ+) := fun p =>
    ![⟨max p.1 1, by omega⟩, ⟨max p.2 1, by omega⟩]
  have htg : Tendsto toGaps atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    rw [eventually_atTop]
    refine ⟨((b 0 : ℕ), (b 1 : ℕ)), fun p hp i => ?_⟩
    fin_cases i
    · change (b 0 : ℕ) ≤ max p.1 1
      exact le_trans hp.1 (le_max_left _ _)
    · change (b 1 : ℕ) ≤ max p.2 1
      exact le_trans hp.2 (le_max_left _ _)
  have hcomp := hlim.comp htg
  have hprod : (∏ i : Fin 3, μ (As i)) = μ A * μ B * μ C := by
    rw [Fin.prod_univ_three]
    simp [As, mul_assoc]
  rw [hprod] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (1, 1)] with p hp
  have hp1 : max p.1 1 = p.1 := max_eq_left hp.1
  have hp2 : max p.2 1 = p.2 := max_eq_left hp.2
  have ht0 : OAI.Rokhlin.layoutTime (toGaps p) (0 : Fin 3) = 0 := by
    simp [OAI.Rokhlin.layoutTime]
  have ht1 : OAI.Rokhlin.layoutTime (toGaps p) (1 : Fin 3) = p.1 := by
    simp [OAI.Rokhlin.layoutTime, toGaps, hp1]
  have ht2 : OAI.Rokhlin.layoutTime (toGaps p) (2 : Fin 3) = p.1 + p.2 := by
    simp [OAI.Rokhlin.layoutTime, Fin.sum_univ_two, toGaps, hp1, hp2]
  apply congrArg μ
  ext x
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, OAI.Rokhlin.timeMap_nat, As, and_assoc]
  exact ⟨fun h => ⟨by simpa [ht0] using h 0, by simpa [ht1] using h 1, by simpa [ht2] using h 2⟩,
    fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> simpa [ht0, ht1, ht2]⟩
