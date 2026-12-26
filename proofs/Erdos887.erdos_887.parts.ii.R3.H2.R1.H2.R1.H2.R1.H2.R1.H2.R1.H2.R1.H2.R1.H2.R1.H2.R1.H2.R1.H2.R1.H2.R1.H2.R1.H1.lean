import OMAReductions.R_Erdos887_erdos_887_parts_ii_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Cost hiding aspect NoTransport
open Real (log)
theorem noTransport [Fact OAI.JR._milestoneProp_7] [Fact OAI.JR._milestoneProp_9] [Fact OAI.JR._milestoneProp_10] [Fact OAI.JR._milestoneProp_11] [Fact OAI.JR._milestoneProp_12] [Fact OAI.JR._milestoneProp_13] : NoTransport := by
  intro σ
  obtain ⟨h₀, pick⟩ := markedTensorBound σ
  refine ⟨h₀, ?_⟩
  intro K _ _ d tall decodes
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  have recover : Recovery H := recovery_of_productFormulaAt H pf
  obtain ⟨hU, hC⟩ := d.inRange_both H decodes
  obtain ⟨i, ipos, fee⟩ := pick d H tall menu
    (price_growth (hU _ σ.N_pos).upper (hU 1 zero_lt_one).lower)
  specialize hU i.val ipos
  specialize hC i
  obtain ⟨p, hp, r, R, b, back, focalSize, tailSize⟩ :=
    d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
      (focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
      (focus σ.mstar (d.U i.val) (d.C i))
  have testOK := cheapTest d r R back.mid (le_max_left ..) tailSize i
  have size :
      log (Nat.card (Fin σ.n → r.V)) ≤
        σ.n * σ.S ^ 5 + log (Nat.card (Fin σ.n → r.B)) := by
    simpa only [Nat.card_eq_fintype_card] using aspect d r
  refine (Final.mismatch σ hU.upper size).not_ge ?_
  refine activation σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
    ⟨d.baseLayout, rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
    back (le_max_right ..) focalSize testOK
  · rw [H.val_eq_real _ hC.ne]
    exact WithBot.coe_le_coe.mpr hC.lower
  · have := H.width_nonneg _ σ.scene.sites_nonempty
    have := σ.zeta_pos
    unfold markingCost
    positivity

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
theorem OMA.solution : OMA.R_Erdos887_erdos_887_parts_ii_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hm7 hm9 hm10 hm11 hm12 hm13
  letI : Fact OAI.JR._milestoneProp_7 := ⟨hm7⟩
  letI : Fact OAI.JR._milestoneProp_9 := ⟨hm9⟩
  letI : Fact OAI.JR._milestoneProp_10 := ⟨hm10⟩
  letI : Fact OAI.JR._milestoneProp_11 := ⟨hm11⟩
  letI : Fact OAI.JR._milestoneProp_12 := ⟨hm12⟩
  letI : Fact OAI.JR._milestoneProp_13 := ⟨hm13⟩
  exact OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.noTransport
