import OMAReductions.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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
namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry
namespace EtSite
open Site
variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {x : (EtSite (Sp R)).pt}
theorem realize [Fact OAI.MT.M5] {I : Type} [Finite I] (act : EtPath x x →* Equiv.Perm I)
    (hc : IsLocallyConstant act) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A)
      (e : I ≃ Sol x.rv A), ∀ g : EtPath x x, ∀ i, g.trSol (e i) = e (act g i) := by
  obtain ⟨a, ha, h⟩ := FPath.realize (sp_preconnected _) act hc
  obtain ⟨A, _, _, _, _, e, he⟩ := (Fact.out (p := OAI.MT.M5)) ha
  exact ⟨A, _, _, inferInstance, inferInstance, e x, fun g i => by rw [← h]; exact g.tr_map ha lisse_sol he i⟩

end EtSite
end OAI.NumberTheory.Transcendence
end
theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hm5
  letI : Fact OAI.MT.M5 := ⟨hm5⟩
  intro R _ _ x I _ act hc
  exact OAI.NumberTheory.Transcendence.EtSite.realize act hc
