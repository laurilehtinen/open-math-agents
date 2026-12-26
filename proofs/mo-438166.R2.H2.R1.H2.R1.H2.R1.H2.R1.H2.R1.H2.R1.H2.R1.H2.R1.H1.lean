import OMAReductions.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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
open CategoryTheory

noncomputable local instance : HasDerivedCategory.{1} (ModuleCat.{0} OAI.LittleFinitistic.SelectedOrdinaryAlgebra.D) := HasDerivedCategory.standard _
theorem OMA.solution : OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro Y r h i p hip
  apply OAI.LittleFinitistic.SelectedPDDetection.lower_bound_of_surviving_count
    Y r h (i ≫ (OAI.LittleFinitistic.SelectedPDDetection.tensorBarDerivedIso Y).hom)
    ((OAI.LittleFinitistic.SelectedPDDetection.tensorBarDerivedIso Y).inv ≫ p)
  simpa only [CategoryTheory.Category.assoc, CategoryTheory.Iso.hom_inv_id_assoc] using hip
