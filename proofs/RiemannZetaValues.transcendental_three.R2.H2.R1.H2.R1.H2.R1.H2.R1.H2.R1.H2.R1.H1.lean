import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0a7d702,
path lean/OAI/NumberTheory/Transcendence/MixedTate, license Apache-2.0) with a brief bridge to FormalConjectures.Wikipedia.RiemannZetaValues.
This closed atomic reduction tree partitions the 649-module (~6.9 MB stripped)
proof of `RiemannZetaValues.transcendental_three` into 19 reductions and 20 leaf proofs,
each <= 460 KB and <= 290 local definitions per reduction.
(All `set_option`, `attribute`, `notation`, `scl`/`GenericPoint`, and
disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Arith PadicLogarithms Curves Complex Matrix
variable [CurveTopo] [Perfect] [FreeLine] [ProGalois] {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} (L : LogData K ι) (i : ι)
theorem exists_frame [Fact OAI.MT.M4] (h : L.alpha i = 1 → L.ell i = 0) :
    ∃ F : PathFrame K (R K) Unit,
      F.x = base K ∧ F.yc (t K) = L.alpha i ∧ F.ω = forms K ∧
      (F.vertex 1).P = (matrix (L.ell i)).P ∧
      ∀ (n : ℕ) [NeZero n] (σ : GK K),
        (GeneralLinearGroup.map (ZHat.mod n) ((F.vertex 1).gal σ)).val =
          Matrix.reindex wordEquiv wordEquiv !![(modCyc n σ).val, L.kum n σ i; 0, 1] := by
  let j := algebraMap K ℂ
  let x := base K
  let z : K := ⟨_, L.mem i⟩
  have hz : z ≠ 0 :=
    fun e => L.alpha_ne_zero i (Subtype.ext (congrArg j e))
  let y := pt (RingHom.id K) z hz.isUnit
  have hx : x.extend j (t K) = 1 := by simp [x]
  have hy : y.extend j (t K) = L.alpha i := by simp [y, j, z]
  obtain ⟨b, hb⟩ := exists_aligned (x := x.extend j) (y := y.extend j)
    (ℓ := L.ell i) (by rw [L.exp_ell, hx, hy, div_one])
    (fun e => h (Subtype.ext (by rw [← hy, ← e, hx]; rfl)))
  exact ⟨⟨x, y, b, forms K, poleDlog_basis (puncture K) j⟩, rfl, hy, rfl, hb, gal_matrix L i hb⟩

end OAI.NumberTheory.Transcendence.Curves.GM
end
theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hm4
  letI : Fact OAI.MT.M4 := ⟨hm4⟩
  intro _ _ _ _ K _ ι L i h
  exact OAI.NumberTheory.Transcendence.Curves.GM.exists_frame L i h
