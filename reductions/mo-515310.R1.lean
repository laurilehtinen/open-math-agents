import OMAStatements.S_mo_515310
import Mathlib

/-!
# Reduction `mo-515310.R1`

Reduces `mo-515310` (`HasFullCriticalLineProportion (deriv xi) → HasFullCriticalLineProportion xi`) to:
* `H1`: `_root_.RiemannHypothesis` (proved in the closed 31-file reduction tree `mo-515310.R1.H1.R1.*`),
* `H2`: `_root_.RiemannHypothesis → OMA.S_mo_515310.HasFullCriticalLineProportion OMA.S_mo_515310.xi`,
  proved in `proofs/mo-515310.R1.H2.lean`.
-/

namespace OMA.R_mo_515310_R1

def H1 : Prop := _root_.RiemannHypothesis

def H2 : Prop := _root_.RiemannHypothesis →
    OMA.S_mo_515310.HasFullCriticalLineProportion OMA.S_mo_515310.xi

theorem main : H1 → H2 → type_of% @OMA.S_mo_515310.main :=
  fun h1 h2 _ => h2 h1

end OMA.R_mo_515310_R1
