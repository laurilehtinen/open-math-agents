import OMAReductions.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/Algebra/Finitistic, license Apache-2.0).
This closed atomic reduction tree partitions the 546-module (~2.08 MB cleaned)
proof of `OAI.LittleFinitistic.Main.exists_counterexample` into 9 reductions
and 10 leaf proofs (0 open siblings), each <= 400 KB and <= 250 local
definitions per reduction, bridging `K = ℂ` to `OMA.S_mo_438166.main`.
Modifications: Lean 4.33.1 compatibility adjustments (including
`_oai_tp_inductionOn`, `dif_pos`/`dif_neg`, `abbrev` for reducible/instance-
reducible defs, explicit `*_assoc` lemmas, and `erw`/`eqToHom` proofs), and
replacement of all `set_option`, `attribute`, `notation`, and disallowed
`@[...]` directives with plain Lean 4.33.1 declarations.
-/

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro C _ _ _ _ S F _ _ M H b split j Y
  have hshift : ∀ (n : ℤ) (X : C), IsZero ((shiftFunctor C n).obj X) ↔ IsZero X := by
    intro n X
    constructor
    · intro h
      exact ((shiftFunctor C (-n)).map_isZero h).of_iso ((shiftEquiv C n).unitIso.app X)
    · intro h
      exact (shiftFunctor C n).map_isZero h
  have hbip : ∀ (X₁ X₂ : C), IsZero (biprod X₁ X₂) ↔ IsZero X₁ ∧ IsZero X₂ := by
    intro X₁ X₂
    constructor
    · intro h
      constructor
      · exact (IsZero.iff_id_eq_zero X₁).mpr <| by
          have : biprod.inl ≫ (𝟙 (biprod X₁ X₂)) ≫ biprod.fst = 0 := by
            rw [h.eq_of_src (𝟙 (biprod X₁ X₂)) 0, zero_comp, comp_zero]
          simpa using this
      · exact (IsZero.iff_id_eq_zero X₂).mpr <| by
          have : biprod.inr ≫ (𝟙 (biprod X₁ X₂)) ≫ biprod.snd = 0 := by
            rw [h.eq_of_src (𝟙 (biprod X₁ X₂)) 0, zero_comp, comp_zero]
          simpa using this
    · rintro ⟨h₁, h₂⟩
      exact (IsZero.iff_id_eq_zero (biprod X₁ X₂)).mpr <| by
        apply biprod.hom_ext'
        · apply biprod.hom_ext
          · simp [h₁.eq_of_src (𝟙 X₁) 0]
          · simp
        · apply biprod.hom_ext
          · simp
          · simp [h₂.eq_of_src (𝟙 X₂) 0]
  have hF_bip : ∀ (X₁ X₂ : C), F.obj (biprod X₁ X₂) ≅ biprod (F.obj X₁) (F.obj X₂) :=
    fun X₁ X₂ =>
      { hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
        inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
        hom_inv_id := by
          rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
        inv_hom_id := by
          apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [← F.map_comp] }
  have hF_shift : ∀ (m : ℕ) (n : ℤ) (X : C),
      Nonempty (F.obj^[m] ((shiftFunctor C n).obj X) ≅ (shiftFunctor C n).obj (F.obj^[m] X)) := by
    intro m n X
    induction m with
    | zero => exact ⟨Iso.refl _⟩
    | succ m ih =>
      obtain ⟨e⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨F.mapIso e ≪≫ (F.commShiftIso n).app (F.obj^[m] X)⟩
  have hF_biprod : ∀ (m : ℕ) (X₁ X₂ : C),
      Nonempty (F.obj^[m] (biprod X₁ X₂) ≅ biprod (F.obj^[m] X₁) (F.obj^[m] X₂)) := by
    intro m X₁ X₂
    induction m with
    | zero => exact ⟨Iso.refl _⟩
    | succ m ih =>
      obtain ⟨e⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨F.mapIso e ≪≫ hF_bip _ _⟩
  induction j generalizing Y with
  | zero => simp
  | succ j ih =>
    have hpow : F.obj^[2 * (j + 1)] (M Y) = F.obj^[2 * j] (F.obj (F.obj (M Y))) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, Function.iterate_add_apply]
      rfl
    rw [hpow, Function.iterate_succ_apply]
    obtain ⟨es⟩ := split Y
    obtain ⟨eb⟩ := hF_biprod (2 * j)
      ((shiftFunctor C b).obj (M (H Y))) ((shiftFunctor C (b + 3)).obj (M (H Y)))
    obtain ⟨e1⟩ := hF_shift (2 * j) b (M (H Y))
    obtain ⟨e2⟩ := hF_shift (2 * j) (b + 3) (M (H Y))
    have eall : F.obj^[2 * j] (F.obj (F.obj (M Y))) ≅
        biprod ((shiftFunctor C b).obj (F.obj^[2 * j] (M (H Y))))
          ((shiftFunctor C (b + 3)).obj (F.obj^[2 * j] (M (H Y)))) := by
      have hm : ∀ {X₁ X₂ : C} (e : X₁ ≅ X₂), F.obj^[2 * j] X₁ ≅ F.obj^[2 * j] X₂ := by
        intro X₁ X₂ e
        clear es eb e1 e2 ih hpow
        induction (2 * j) with
        | zero => exact e
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact F.mapIso ihk
      exact hm es ≪≫ eb ≪≫ biprod.mapIso e1 e2
    rw [eall.isZero_iff, hbip, hshift b, hshift (b + 3), and_self]
    exact ih (H Y)
