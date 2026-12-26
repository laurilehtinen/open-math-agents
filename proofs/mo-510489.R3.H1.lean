import OMAReductions.R_mo_510489_R3
/-! Apache-2.0; adapted from yizhizhangxiu/mo-510489 (d463e05d) & alonamaloh/schoenflies-lean (05a43d29); see mo-510489.R3. -/
open scoped Classical NNReal
theorem OMA.solution : OMA.R_mo_510489_R3.H1 := by
  exact @Schoenflies.IsJordanCurve.of_two_arcs
