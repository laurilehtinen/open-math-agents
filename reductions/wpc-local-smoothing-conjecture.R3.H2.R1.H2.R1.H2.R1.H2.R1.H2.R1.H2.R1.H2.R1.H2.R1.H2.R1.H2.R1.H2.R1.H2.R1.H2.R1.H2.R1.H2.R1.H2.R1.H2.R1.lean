import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.InverseFourthHolder ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance inverseFourthScalar1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseFourthScalar4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseFourthMap1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseFourthMap1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseFourthMap2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseFourthMap2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseFourthMap3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseFourthMap3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseFourthMap4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
local instance inverseFourthMap4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
omit [DecidableEq I] in
theorem exists_inverse_chart_fourth_holder {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 5 P) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set (EuclideanSpace ℝ I), MapsTo P S K → ∀ v u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 4 v →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] u) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          N*‖x-y‖^α) →
      HasFourthHolderBound K α v M → HasFourthHolderBound S α u (C*(N+M)) := by
  obtain ⟨A,hA,J,J₂,J₃,J₄,hJ,hJ₂,hJ₃,hJ₄,hJn,hJ₂n,hJ₃n,hJ₄n⟩ :=
    exists_bounded_fourth_chart_jets hS hP hα hα1
  obtain ⟨L,hL,_,hLip⟩ := OAI.Analysis.PDE.Dirichlet.smooth_jet_compact_holder_bound P (hP.of_le (by norm_num))
    hS (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  let B := max 1 (L^α)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let C := (Fintype.card I : ℝ)^4*15*(2*A)^4*B+1
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro K hPK v u hv heq N M hN hM hvb hvn hvh hvfour
  have hpl (x y : S) : dist (P x) (P y) ≤ L*dist x y := by
    simpa only [Subtype.dist_eq,dist_eq_norm,Real.rpow_one] using hLip x x.property y y.property
  have hc := exists_fourth_holder_of_chart_jets hα hA hL.le (hP.of_le (by norm_num))
    hPK hpl J J₂ J₃ J₄ hJ hJ₂ hJ₃ hJ₄
    hJn hJ₂n hJ₃n hJ₄n
    v hv hN hM hvb hvn hvh hvfour
  have hc' : HasFourthHolderBound S α (fun y => v (P y)) (C*(N+M)) := hc.mono (by
    calc
      _ = (C-1)*(N+M) := by dsimp only [C]; ring
      _ ≤ C*(N+M) := mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hN hM))
  obtain ⟨U,hU,hUn⟩ := hc'
  refine ⟨U,?_,hUn⟩
  intro x
  exact (hU x).trans ((((heq x x.property).fderiv.fderiv).fderiv).fderiv_eq)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.InverseSubtractedFourth ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance inverseSubFourth1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth4Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance inverseSubFourth4Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
omit [DecidableEq I] in
theorem exists_inverse_subtracted_fourth_holder {S : Set (EuclideanSpace ℝ I)} (hS : IsCompact S)
    {P : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} (hP : ContDiff ℝ 5 P) (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 5 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set (EuclideanSpace ℝ I), MapsTo P S K → ∀ v u : (EuclideanSpace ℝ I) → ℝ,
      ContDiff ℝ 4 v → ContDiff ℝ 4 u →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] (fun y => u y-B₀ y)) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ N) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          N*‖x-y‖^α) →
      HasFourthHolderBound K α v M → HasFourthHolderBound S α u (C*(1+N+M)) := by
  obtain ⟨C₀,hC₀,hreturn⟩ := exists_inverse_chart_fourth_holder hS hP hα hα1
  obtain ⟨Q,hQ⟩ := exists_fixed_fourth_holder hS B₀ hB₀ hα hα1
  refine ⟨C₀+‖Q‖+1,by positivity,?_⟩
  intro K hPK v u hv hu heq N M hN hM hvb hvn hvh hvfour
  have hreturned := hreturn K hPK v (fun y => u y-B₀ y) hv heq N M hN hM hvb hvn hvh hvfour
  exact (restored_fourth_holder hu (hB₀.of_le (by norm_num)) hreturned Q hQ).mono
    (third_background_bound hC₀.le (norm_nonneg Q) hN hM le_rfl)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.Coverage ===
section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance fourthCover1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthCover1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthCover2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthCover2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthCover3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthCover3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
omit [DecidableEq I] in
theorem exists_physical_fourth_return {P G : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)} {a : (EuclideanSpace ℝ I)}
    {r ℓ : (EuclideanSpace ℝ I) → ℝ} {c : ℝ} (hc : 0 < c) (hr : Continuous r)
    (hP : ContDiff ℝ 5 P) (hG : ContDiff ℝ 5 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : (EuclideanSpace ℝ I))] id)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*ℓ z)
    (hra : r a = 0) (B₀ : (EuclideanSpace ℝ I) → ℝ) (hB₀ : ContDiff ℝ 5 B₀)
    {α δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ R > 0, ∃ C > 0, ∀ u : (EuclideanSpace ℝ I) → ℝ, ContDiff ℝ 4 u →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun z => u (G z)-B₀ (G z))
        (ball 0 δ ∩ {z | 0 ≤ ℓ z}) α N →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z‖ ≤ N) →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z}, ∀ w ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) w‖ ≤ N*‖z-w‖^α) →
      HasFourthHolderBound (ball 0 δ ∩ {z | 0 ≤ ℓ z}) α (fun z => u (G z)-B₀ (G z)) M →
      HasFourthHolderBound (closedBall a R ∩ {x | r x ≤ 0}) α u (C*(1+N+M)) := by
  obtain ⟨R,hR,V,hV,_,hRV,hleft,hmaps⟩ := exists_level_chart_coverage hc
    (hP.of_le (by norm_num)) (hG.of_le (by norm_num)) hG0 hinv hlevel hra hδ
  have hcompact : IsCompact (closedBall a R ∩ {x | r x ≤ 0}) :=
    (isCompact_closedBall a R).inter_right (isClosed_le hr continuous_const)
  obtain ⟨C,hC,hreturn⟩ := exists_inverse_subtracted_fourth_holder hcompact hP B₀ hB₀ hα hα1
  refine ⟨R,hR,C,hC,?_⟩
  intro u hu N M hN hM hb hn hh hf
  have heq (x) (hx : x ∈ closedBall a R ∩ {x | r x ≤ 0}) :
      (fun y => u (G (P y))-B₀ (G (P y))) =ᶠ[𝓝 x] (fun y => u y-B₀ y) := by
    filter_upwards [hV.mem_nhds (hRV hx.1)] with y hy
    rw [hleft y hy]
  exact hreturn _ hmaps _ u
    ((hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num)))
    hu heq N M hN hM hb hn hh hf
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.Germ ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local instance fourthGerm1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthGerm1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthGerm2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthGerm2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthGerm3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthGerm3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthGerm4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthGerm4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem HasFourthHolderBound.congr_germ {S : Set E} {α M : ℝ} {u v : E → ℝ}
    (h : HasFourthHolderBound S α u M) (heq : ∀ x ∈ S, u =ᶠ[𝓝 x] v) :
    HasFourthHolderBound S α v M := by
  obtain ⟨T,hT,hTn⟩ := h
  refine ⟨T,?_,hTn⟩
  intro x
  exact (hT x).trans (heq x x.property).fderiv.fderiv.fderiv.fderiv_eq
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.Restriction ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local instance fourthRestriction1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthRestriction1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthRestriction2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthRestriction2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthRestriction3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthRestriction3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthRestriction4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthRestriction4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem HasFourthHolderBound.restrict {S K : Set E} {α M : ℝ} {u : E → ℝ}
    (h : HasFourthHolderBound K α u M) (hSK : S ⊆ K) (hα : 0 ≤ α) :
    HasFourthHolderBound S α u M := by
  obtain ⟨T,hT,hTn⟩ := h
  let g : S → K := fun x => ⟨x,hSK x.property⟩
  have hg : Isometry g := fun x y => rfl
  exact ⟨OAI.Analysis.PDE.Schauder.holderIsometricPullback hα g hg T,fun x => hT (g x),
    (OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα g hg T).trans hTn⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.Calculus.SmoothExtension.Periodic.TangentChartDerivatives ===
section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension
open OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem twice_fieldDerivative_eq_chart_second
    {G P : E → E} {u : E → ℝ} {T S : E → E}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (v w z : E) (hinv : (fun y ↦ P (G y)) =ᶠ[𝓝 z] id)
    (hT : T =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P v)
    (hS : S =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P w) :
    OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S (G z) =
      fderiv ℝ (fderiv ℝ (fun y ↦ u (G y))) z w v := by
  have he : OAI.Analysis.PDE.Elliptic.fieldDerivative u T =ᶠ[𝓝 (G z)]
      OAI.Analysis.PDE.Elliptic.fieldDerivative u (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) := by
    filter_upwards [hT] with y hy
    simp only [OAI.Analysis.PDE.Elliptic.fieldDerivative, hy]
  change fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) (G z) (S (G z)) = _
  rw [he.fderiv_eq, hS.eq_of_nhds]
  simpa only [OAI.Analysis.PDE.Elliptic.chartFieldNormal, OAI.Analysis.PDE.Elliptic.chartTangentField, hinv.eq_of_nhds, id_eq] using
    OAI.Analysis.PDE.Elliptic.chart_field_normal_eq hG hP hu v w z hinv
omit [FiniteDimensional ℝ E] in
theorem twice_fieldDerivative_chart_germ
    {G P : E → E} {u : E → ℝ} {T S : E → E}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (v w z : E) (hinv : (fun y ↦ P (G y)) =ᶠ[𝓝 z] id)
    (hT : T =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P v)
    (hS : S =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P w) :
    (fun y ↦ OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S (G y)) =ᶠ[𝓝 z]
      (fun y ↦ fderiv ℝ (fderiv ℝ (fun x ↦ u (G x))) y w v) := by
  have hTn := (hG.continuous.tendsto z).eventually hT.eventuallyEq_nhds
  have hSn := (hG.continuous.tendsto z).eventually hS.eventuallyEq_nhds
  filter_upwards [hinv.eventuallyEq_nhds, hTn, hSn] with y hy hTy hSy
  exact twice_fieldDerivative_eq_chart_second hG hP hu v w y hy hTy hSy
end OAI.Analysis.Calculus.SmoothExtension
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.DoubleTangentChart ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance doubleTangent1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance doubleTangent1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance doubleTangent2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance doubleTangent2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_double_tangent_chart_holder
    {G P : E → E} (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (u : E → ℝ) (T W : E → E),
      ContDiff ℝ 4 u → ContDiff ℝ 3 T → ContDiff ℝ 2 W →
      ∀ v w : E,
      (∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ S, T =ᶠ[𝓝 (G z)] chartTangentField G P v) →
      (∀ z ∈ S, W =ᶠ[𝓝 (G z)] chartTangentField G P w) →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = fieldDerivative (fieldDerivative u T) W x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ (fieldDerivative (fieldDerivative u T) W) x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
        fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u T) W)) x) →
      ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) v) w)) x) ∧
        ‖H‖ ≤ C*‖U‖ := by
  obtain ⟨C,hC,hchart⟩ := OAI.Analysis.PDE.Dirichlet.exists_chart_jet_holder_bound G hG hS hSc hGK
    (hΩK := hΩK) hα hα1
  refine ⟨C,hC,?_⟩
  intro u T W hu hT hW v w hinv hTg hWg U hU₀ hU₁ hU₂
  let q := fieldDerivative (fieldDerivative u T) W
  have hq₁ : ContDiff ℝ 3 (fieldDerivative u T) := contDiff_fieldDerivative hu hT (by norm_num)
  have hq : ContDiff ℝ 2 q := contDiff_fieldDerivative hq₁ hW (by norm_num)
  have hb := hchart q hq U hU₀ hU₁ hU₂
  obtain ⟨D,H,_,hH,_,hHn⟩ := OAI.Analysis.Normed.Function.Holder.exists_lower_jet_holder hα (mul_nonneg hC.le (norm_nonneg U))
    (q ∘ G) (hq.comp (hG.of_le (by norm_num))) hb
  refine ⟨H,?_,hHn⟩
  intro x
  have he := OAI.Analysis.Calculus.SmoothExtension.twice_fieldDerivative_chart_germ hG hP (hu.of_le (by norm_num)) v w (x : E)
    (hinv x x.property) (hTg x x.property) (hWg x x.property)
  have huG : ContDiff ℝ 2 (u ∘ G) := (hu.of_le (by norm_num)).comp (hG.of_le (by norm_num))
  have he' : (q ∘ G) =ᶠ[𝓝 (x : E)] OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) v) w := by
    filter_upwards [he] with y hy
    change fieldDerivative (fieldDerivative u T) W (G y) = _
    rw [OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice huG]
    exact hy
  exact (hH x).trans he'.fderiv.fderiv_eq
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.Jet ===
section
open Set
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder
private abbrev fourthJetHolderNorm (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X Y α) :=
  inferInstance
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance fourthJetFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetFourthGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetFourthSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthJetNorm {S : Set (EuclideanSpace ℝ I)} {α : ℝ} :
    Norm (OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) :=
  fourthJetHolderNorm _ _ α
theorem exists_uniform_normal_third_holder
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I)) (u : (EuclideanSpace ℝ I) → ℝ), ContDiff ℝ 4 u → ∀ k : I,
      ∀ (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (T : I → OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T i) x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q → (∀ i, i ≠ k → ‖T i‖ ≤ M) → ‖R‖ ≤ Q →
      (∀ x : S, μ ≤ a x k k) →
      (∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))
          (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) →
      ∃ W : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)))) x) ∧
            ‖W‖ ≤ C*(M+Q) := by
  classical
  obtain ⟨C,hC,hrecover⟩ := exists_uniform_third_holder (I := I) hα hμ hN
  refine ⟨C,hC,?_⟩
  intro S u hu k a A R T hA hAn hT M Q hM hQ hTn hRn hpos heq
  let B (i : I) := holderEvaluate (T i) (EuclideanSpace.single k 1)
  have hB (i : I) (hi : i ≠ k) (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) (EuclideanSpace.single i 1))) x := by
    dsimp only [B]
    rw [value_holderEvaluate, hT i hi x,
      OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian _ (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) _)]
    have hc : OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))
        (EuclideanSpace.single k 1) =
        OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))
          (EuclideanSpace.single i 1) := by
      funext y
      exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_comm (hu.of_le (by norm_num)) _ _ y
    rw [hc]
  have hBn (i : I) (hi : i ≠ k) : ‖B i‖ ≤ M :=
    (holderEvaluate_norm_le _ (by simp)).trans (hTn i hi)
  obtain ⟨Tn,hTnval,hTnnorm⟩ := hrecover S (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))
    (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) _) k a A R B hA hAn hB M Q hM hQ hBn hRn hpos heq
  exact ⟨Tn,hTnval,hTnnorm⟩
theorem exists_uniform_fourth_holder
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I)) (u : (EuclideanSpace ℝ I) → ℝ), ContDiff ℝ 4 u → ∀ k : I,
      ∀ (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (T : I → OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T i) x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q → (∀ i, i ≠ k → ‖T i‖ ≤ M) → ‖R‖ ≤ Q →
      (∀ x : S, μ ≤ a x k k) →
      (∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))
          (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) →
      HasFourthHolderBound S α u (C*(M+Q)) := by
  classical
  obtain ⟨C,hC,hrecover⟩ := exists_uniform_normal_third_holder (I := I) hα hμ hN
  let d : ℝ := Fintype.card I
  refine ⟨1+d*(1+C), by dsimp only [d]; positivity, ?_⟩
  intro S u hu k a A R T hA hAn hT M Q hM hQ hTn hRn hpos heq
  obtain ⟨Tn,hTnval,hTnnorm⟩ := hrecover S u hu k a A R T hA hAn hT M Q hM hQ hTn hRn hpos heq
  have hT' : ∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T i) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.basisFun I ℝ i)))) x := by
    simpa only [EuclideanSpace.basisFun_apply] using hT
  have hTnval' : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Tn x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.basisFun I ℝ k)))) x := by
    simpa only [EuclideanSpace.basisFun_apply] using hTnval
  have hb : HasFourthHolderBound S α u (d*(M+C*(M+Q))) :=
    exists_fourth_holder_of_tangential_thirds
    (EuclideanSpace.basisFun I ℝ) k hα u hu T Tn hT' hTnval'
    hM (mul_nonneg hC.le (add_nonneg hM hQ)) hTn hTnnorm
  apply hb.mono
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  nlinarith [mul_nonneg hd hQ]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.Tangential ===
section
open Set
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder
private abbrev fourthTanHolderNorm (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X Y α) :=
  inferInstance
variable {I : Type*} [Fintype I] [DecidableEq I]
local instance fourthTanFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanSecondGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanSecondSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanThirdGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanThirdSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanFourthGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanFourthSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
local instance fourthTanNorm {S : Set (EuclideanSpace ℝ I)} {α : ℝ} :
    Norm (OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) :=
  fourthTanHolderNorm _ _ α
theorem exists_uniform_fourth_holder_of_double_tangential
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I)) (u : (EuclideanSpace ℝ I) → ℝ), ContDiff ℝ 4 u → ∀ k : I,
      ∀ (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (R : I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (B : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α),
      (∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ‖B (i,j)‖ ≤ M) → (∀ i, ‖R i‖ ≤ Q) →
      (∀ x : S, μ ≤ a x k k) →
      (∀ i (x : S), OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))
          (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x) →
      HasFourthHolderBound S α u (C*(M+Q)) := by
  classical
  obtain ⟨C₃,hC₃,hthird⟩ := exists_uniform_third_holder (I := I) hα hμ hN
  obtain ⟨C₄,hC₄,hfourth⟩ := exists_uniform_fourth_holder (I := I) hα hμ hN
  refine ⟨C₄*(C₃+1), mul_pos hC₄ (by linarith), ?_⟩
  intro S u hu k a A R B hA hAn hB M Q hM hQ hBn hRn hpos heq
  have hbound : 0 ≤ C₃*(M+Q) := mul_nonneg hC₃.le (add_nonneg hM hQ)
  have hex (i : I) : ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α,
      (i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)))) x) ∧
      ‖T‖ ≤ C₃*(M+Q) := by
    by_cases hi : i = k
    · exact ⟨0, fun h => (h hi).elim, by simpa only [norm_zero] using hbound⟩
    · obtain ⟨T,hT,hTn⟩ := hthird S (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))
        (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) _) k a A (R i) (fun j => B (i,j))
        hA hAn (hB i hi) M Q hM hQ (hBn i hi) (hRn i) hpos (heq i)
      exact ⟨T, fun _ => hT, hTn⟩
  choose T hT hTn using hex
  have hW := hfourth S u hu k a A (R k) T hA hAn hT
    (C₃*(M+Q)) Q hbound hQ (fun i _ => hTn i) (hRn k) hpos (heq k)
  apply hW.mono
  have hinner : C₃*(M+Q)+Q ≤ (C₃+1)*(M+Q) := by nlinarith
  calc
    C₄*(C₃*(M+Q)+Q) ≤ C₄*((C₃+1)*(M+Q)) := mul_le_mul_of_nonneg_left hinner hC₄.le
    _ = (C₄*(C₃+1))*(M+Q) := by ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.OperatorRecovery ===
section
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder
variable {m : ℕ}
local instance fourthOperator1Group : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fourthOperator1Space : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fourthOperator2Group : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fourthOperator2Space : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
local instance fourthOperatorEndGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) := inferInstance
local instance fourthOperatorEndSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) := inferInstance
theorem exists_uniform_fourth_holder_of_operator
    {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ (Fin m))) (u : (EuclideanSpace ℝ (Fin m)) → ℝ), ContDiff ℝ 4 u → ∀ k : Fin m,
      ∀ (a : (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (A : OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m))) α)
        (R : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (B : Fin m × Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a x) → ‖A‖ ≤ N →
      (∀ x : S, (a x).toLinearMap.IsSymmetric) →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ‖B (i,j)‖ ≤ M) → (∀ i, ‖R i‖ ≤ Q) →
      (∀ x : S, μ ≤ inner ℝ (a x (EuclideanSpace.single k 1)) (EuclideanSpace.single k 1)) →
      (∀ i (x : S), ellipticTrace a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))
          (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x) →
      HasFourthHolderBound S α u (C*(M+Q)) := by
  obtain ⟨C,hC,hrecover⟩ := exists_uniform_fourth_holder_of_double_tangential
    (I := Fin m) hα hμ hN
  refine ⟨C,hC,?_⟩
  intro S u hu k a A R B hA hAn hsym hB M Q hM hQ hBn hRn hpos heq
  let AM := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrixCLM A
  have hAM : ‖AM‖ ≤ N := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrixCLM A).trans
    exact (mul_le_mul_of_nonneg_right OAI.Analysis.PDE.Schauder.norm_euclideanCoefficientMatrixCLM_le
      (norm_nonneg A)).trans (by simpa only [one_mul] using hAn)
  let AC (p : Fin m × Fin m) := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Schauder.matrixEntryCLM p.1 p.2) AM
  have hAC (p : Fin m × Fin m) : ‖AC p‖ ≤ N :=
    (matrix_entry_holder_norm_le hα AM p.1 p.2).trans hAM
  have hACval (p : Fin m × Fin m) (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (AC p) x =
      OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (a x) p.1 p.2 := by
    change OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) p.1 p.2 = _
    rw [hA]
  apply hrecover S u hu k (fun y => OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (a y)) AC R B
    hACval hAC hB M Q hM hQ hBn hRn hpos
  intro i x
  have hq : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) (EuclideanSpace.single k 1)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 3) (by norm_num) _) (m := 2) (by norm_num) _
  exact (OAI.Analysis.PDE.Schauder.ellipticTrace_eq_nondivergenceOperator a _ hq x (hsym x)).symm.trans (heq i x)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.ChartSource ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.SmoothExtension
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance fourthSource1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthSource1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthSource2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSource2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSource3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthSource3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem double_directional_fderiv {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    (v w x h : E) :
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) w) x h =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x h w v := by
  have he : OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) w =
      fun y => fderiv ℝ (fderiv ℝ u) y w v := by
    funext y
    exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (hu.of_le (by norm_num)) w v y
  rw [he]
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiable (by norm_num) x
  have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have h2 := h1.clm_apply (hasFDerivAt_const v x)
  rw [h2.fderiv]
  simp
variable {X : Type*} [MetricSpace X] {α : ℝ}
public def holderDoubleDirectionalDrift (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (v w : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  holderEvaluate (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D V) w) v
omit [FiniteDimensional ℝ E] in
theorem holderDoubleDirectionalDrift_norm_le (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {v w : E} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖holderDoubleDirectionalDrift hα D V v w‖ ≤ 2*‖D‖*‖V‖ := by
  exact (holderEvaluate_norm_le _ hv).trans
    ((holderEvaluate_norm_le _ hw).trans (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα D V))
theorem exists_double_chart_source
    (A : E → E →L[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 2 G)
    (hP : ContDiff ℝ 1 P) {q f : E → ℝ} (hq : ContDiff ℝ 2 q)
    (hf : ContDiff ℝ 3 f) {S : Set E} (hα : 0 ≤ α)
    (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (heq : ∀ x ∈ S, (q ∘ G) =ᶠ[𝓝 x]
      OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) w)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α)
    (hF : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = ellipticTrace A q (G x))
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x)
    (hV : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ x : S, ellipticTrace
        (fun y => pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y)))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) w) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) ∧
      ‖R‖ ≤ ‖F‖ + 2*‖D‖*‖V‖ := by
  refine ⟨F + holderDoubleDirectionalDrift hα D V v w, ?_, ?_⟩
  · intro x
    have hg := heq x x.property
    rw [← ellipticTrace_congr_germ _ hg]
    have ht := ellipticTrace_inverse_chart_with_drift A
      (hP.differentiable (by norm_num) (G x)) hG.contDiffAt hq.contDiffAt
      (hinv x x.property)
    change ellipticTrace _ (fun y => q (G y)) x = _
    rw [ht]
    change ellipticTrace A q (G x) + fderiv ℝ (q ∘ G) x
      (inverseChartDrift A G P x) = _
    rw [hg.fderiv_eq, double_directional_fderiv hf]
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x) w v
    rw [hF,hD,hV]
  · exact (norm_add_le _ _).trans (add_le_add le_rfl
      (holderDoubleDirectionalDrift_norm_le hα D V hv hw))
theorem exists_double_field_chart_source
    (A : E → E →L[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G)
    (hP : ContDiff ℝ 3 P) {u : E → ℝ} (hu : ContDiff ℝ 4 u)
    {T W : E → E} (hT : ContDiff ℝ 3 T) (hW : ContDiff ℝ 2 W)
    {S : Set E} (hα : 0 ≤ α) (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hTg : ∀ x ∈ S, T =ᶠ[𝓝 (G x)] chartTangentField G P v)
    (hWg : ∀ x ∈ S, W =ᶠ[𝓝 (G x)] chartTangentField G P w)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α)
    (hF : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x =
      ellipticTrace A (fieldDerivative (fieldDerivative u T) W) (G x))
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x)
    (hV : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ x : S, ellipticTrace
        (fun y => pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y)))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) v) w) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) ∧
      ‖R‖ ≤ ‖F‖ + 2*‖D‖*‖V‖ := by
  have hq : ContDiff ℝ 2 (fieldDerivative (fieldDerivative u T) W) :=
    contDiff_fieldDerivative (contDiff_fieldDerivative hu hT (by norm_num)) hW (by norm_num)
  apply exists_double_chart_source A (hG.of_le (by norm_num)) (hP.of_le (by norm_num))
    hq ((hu.comp hG).of_le (by norm_num)) hα v w hv hw hinv ?_ F D V hF hD hV
  intro x hx
  have he := OAI.Analysis.Calculus.SmoothExtension.twice_fieldDerivative_chart_germ (hG.of_le (by norm_num)) hP
    (hu.of_le (by norm_num)) v w x (hinv x hx) (hTg x hx) (hWg x hx)
  filter_upwards [he] with y hy
  change fieldDerivative (fieldDerivative u T) W (G y) = _
  rw [OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice ((hu.comp hG).of_le (by norm_num))]
  exact hy
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Boundary.FourthCoordinateSource ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem double_directional_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (v w : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) w =
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w)) ∘ e := by
  rw [directional_isometry_comp e u (hu.differentiable (by norm_num)),
    directional_isometry_comp e (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v))
      ((OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 1) (by norm_num) _).differentiable (by norm_num))]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem exists_double_equation_isometry (e : E ≃ₗᵢ[ℝ] F)
    (A : F → F →L[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 4 u)
    {S : Set F} {α : ℝ} (hα : 0 ≤ α) (v w : E) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (heq : ∀ x : S, OAI.Analysis.PDE.Elliptic.ellipticTrace A
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) ℝ α, ‖Q‖ ≤ ‖R‖ ∧
      ∀ x : e ⁻¹' S, OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (A (e y)))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) w) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x := by
  let g : (e ⁻¹' S) → S := fun x => ⟨e x,x.property⟩
  have hg : Isometry g := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simpa only [g,Subtype.dist_eq] using e.isometry.dist_eq (x : E) (y : E)
  refine ⟨holderIsometricPullback hα g hg R, norm_holderIsometricPullback_le hα g hg R, ?_⟩
  intro x
  rw [double_directional_isometry_comp e u (hu.of_le (by norm_num)),
    OAI.Analysis.PDE.Dirichlet.ellipticTrace_isometry_pullback e A _
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative
        (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 3) (by norm_num) _) (m := 2) (by norm_num) _)]
  exact heq (g x)
local instance fourthCoordinateE1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthCoordinateE1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthCoordinateE2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCoordinateE2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthCoordinateF1Group : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance fourthCoordinateF1Space : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance fourthCoordinateF2Group : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance fourthCoordinateF2Space : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem exists_second_holder_isometry (e : E ≃ₗᵢ[ℝ] F)
    (q : F → ℝ) (hq : ContDiff ℝ 2 q) {S : Set F} {α : ℝ} (hα : 0 ≤ α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap S (F →L[ℝ] F →L[ℝ] ℝ) α)
    (hB : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ q) x) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) (E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (q ∘ e)) x) ∧ ‖H‖ ≤ ‖B‖ := by
  have hq' : ContDiff ℝ 1 (fderiv ℝ (q ∘ e)) :=
    (hq.comp e.contDiff).fderiv_right (by norm_num)
  apply OAI.Analysis.Normed.Function.Holder.exists_holder_field_of_bounds hα (norm_nonneg B) _
    (hq'.continuous_fderiv one_ne_zero).continuousOn
  · intro x hx
    rw [OAI.Analysis.PDE.Dirichlet.norm_second_isometry_comp e q hq, ← hB ⟨e x,hx⟩]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le B _
  · intro x hx y hy
    rw [OAI.Analysis.PDE.Dirichlet.norm_second_sub_isometry_comp e q hq, ← hB ⟨e x,hx⟩, ← hB ⟨e y,hy⟩]
    simpa only [Subtype.dist_eq,e.isometry.dist_eq,dist_eq_norm] using
      OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le B ⟨e x,hx⟩ ⟨e y,hy⟩
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.FourthIsometry ===
section
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic
local instance fourthIso1Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthIso1Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthIso2Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthIso2Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthIso3Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthIso3Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthIso4Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthIso4Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem quadrilinear_norm_le_of_apply
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ q v w z, ‖T q v w z‖ ≤ C*‖q‖*‖v‖*‖w‖*‖z‖) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound hC
  intro q
  exact trilinear_norm_le_of_apply (T q) (mul_nonneg hC (norm_nonneg q)) (h q)
theorem quadrilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ q v w z, T q v w z = U (e q) (e v) (e w) (e z)) : ‖T‖ ≤ ‖U‖ := by
  apply T.opNorm_le_bound (norm_nonneg U)
  intro q
  calc
    ‖T q‖ ≤ ‖U (e q)‖ := trilinear_norm_le_isometric_pullback e (T q) (U (e q)) (h q)
    _ ≤ ‖U‖*‖e q‖ := U.le_opNorm (e q)
    _ = ‖U‖*‖q‖ := by rw [e.norm_map]
theorem quadrilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ q v w z, T q v w z = U (e q) (e v) (e w) (e z)) : ‖T‖ = ‖U‖ := by
  apply le_antisymm (quadrilinear_norm_le_isometric_pullback e T U h)
  apply quadrilinear_norm_le_isometric_pullback e.symm U T
  intro q v w z
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (h (e.symm q) (e.symm v) (e.symm w) (e.symm z)).symm
theorem fourth_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x q v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x q v w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x) (e q) (e v) (e w) (e z) := by
  rw [OAI.Analysis.PDE.Elliptic.fourth_derivative_directional_third _ (hu.comp e.contDiff),
    directional_isometry_comp e u (hu.differentiable (by norm_num)) q]
  rw [third_fderiv_isometry_comp e _ (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) (e q))]
  rw [OAI.Analysis.PDE.Elliptic.fourth_derivative_directional_third u hu]
theorem norm_fourth_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x)‖ :=
  quadrilinear_norm_eq_isometric_pullback e _ _ (fourth_fderiv_isometry_comp e u hu x)
theorem norm_fourth_sub_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 4 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) y‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e x)-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (e y)‖ := by
  apply quadrilinear_norm_eq_isometric_pullback e
  intro q v w z
  simp only [sub_apply,fourth_fderiv_isometry_comp e u hu]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.FourthHolderTransport ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic
local instance fourthTransport1Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthTransport1Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthTransport2Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTransport2Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTransport3Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTransport3Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTransport4Group (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthTransport4Space (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem fourth_holder_isometry (e : E ≃ₗᵢ[ℝ] F) {K : Set F} {α M : ℝ}
    (hα : 0 ≤ α) (u : F → ℝ) (hu : ContDiff ℝ 4 u)
    (h : OAI.Analysis.PDE.Elliptic.HasFourthHolderBound K α u M) :
    OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (e ⁻¹' K) α (u ∘ e) M := by
  obtain ⟨T,hT,hTn⟩ := h
  have hM : 0 ≤ M := (norm_nonneg T).trans hTn
  have hu₁ : ContDiff ℝ 3 (fderiv ℝ (u ∘ e)) := (hu.comp e.contDiff).fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (u ∘ e))) := hu₁.fderiv_right (by norm_num)
  have hu₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e)))) := hu₂.fderiv_right (by norm_num)
  apply OAI.Analysis.Normed.Function.Holder.exists_holder_field_of_bounds hα hM _
    (hu₃.continuous_fderiv one_ne_zero).continuousOn
  · intro x hx
    rw [norm_fourth_isometry_comp e u hu,← hT ⟨e x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hTn
  · intro x hx y hy
    rw [norm_fourth_sub_isometry_comp e u hu,← hT ⟨e x,hx⟩,← hT ⟨e y,hy⟩]
    have hh := (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T ⟨e x,hx⟩ ⟨e y,hy⟩).trans
      (mul_le_mul_of_nonneg_right hTn (Real.rpow_nonneg dist_nonneg _))
    simpa only [Subtype.dist_eq,e.isometry.dist_eq,dist_eq_norm] using hh
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.IsometryRecovery ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem exists_operator_holder_isometry (e : E ≃ₗᵢ[ℝ] F)
    {S : Set F} {α : ℝ} (hα : 0 ≤ α) (a : F → F →L[ℝ] F)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap S (F →L[ℝ] F) α)
    (hA : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a x) :
    ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) (E →L[ℝ] E) α, ‖B‖ ≤ ‖A‖ ∧
      ∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.PDE.Dirichlet.isometryConjugate e (a (e x)) := by
  let ι : (e ⁻¹' S) → S := fun x => ⟨e x,x.property⟩
  have hι : Continuous ι := by fun_prop
  let f : (e ⁻¹' S) → E →L[ℝ] E := fun x => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value A (ι x))
  have hf : Continuous f :=
    continuous_const.clm_comp (((OAI.Analysis.Normed.Function.Holder.HolderMap.value A).continuous.comp hι).clm_comp continuous_const)
  have hn (x : e ⁻¹' S) : ‖f x‖ ≤ ‖A‖ := by
    change ‖OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value A (ι x))‖ ≤ _
    rw [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le A _
  have hh (x y : e ⁻¹' S) : ‖f x-f y‖ ≤ ‖A‖*dist x y^α := by
    change ‖OAI.Analysis.PDE.Dirichlet.isometryConjugate e _-OAI.Analysis.PDE.Dirichlet.isometryConjugate e _‖ ≤ _
    rw [← OAI.Analysis.PDE.Dirichlet.isometryConjugate_sub,OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    simpa only [ι,Subtype.dist_eq,e.isometry.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le A (ι x) (ι y)
  let v := BoundedContinuousFunction.ofNormedAddCommGroup f hf ‖A‖ hn
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh,?_,?_⟩
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v (norm_nonneg A) hh).trans
    exact max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf (norm_nonneg A) hn) le_rfl
  · intro x
    change OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value A (ι x)) = _
    rw [hA]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem exists_double_second_holder_isometry (e : E ≃ₗᵢ[ℝ] F)
    (u : F → ℝ) (hu : ContDiff ℝ 4 u) (v w : E) {S : Set F} {α : ℝ}
    (hα : 0 ≤ α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap S (F →L[ℝ] F →L[ℝ] ℝ) α)
    (hB : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w))) x) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) (E →L[ℝ] E →L[ℝ] ℝ) α, ‖H‖ ≤ ‖B‖ ∧
      ∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) w)) x := by
  have hq : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) (e w)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 3) (by norm_num) _) (by norm_num) _
  obtain ⟨H,hH,hHn⟩ := OAI.Analysis.PDE.Schauder.exists_second_holder_isometry e _ hq hα B hB
  refine ⟨H,hHn,?_⟩
  intro x
  rw [OAI.Analysis.PDE.Schauder.double_directional_isometry_comp e u (hu.of_le (by norm_num))]
  exact hH x
variable {m : ℕ}
theorem exists_uniform_fourth_holder_in_frame
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) {α μ N : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set E) (u : E → ℝ), ContDiff ℝ 4 u → ∀ k : Fin m,
      ∀ (a : E → E →L[ℝ] E) (A : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
        (R : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (B : Fin m × Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a x) → ‖A‖ ≤ N →
      (∀ x : S, (a x).toLinearMap.IsSymmetric) →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B (i,j)) x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e (EuclideanSpace.single i 1)))
          (e (EuclideanSpace.single j 1)))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ‖B (i,j)‖ ≤ M) → (∀ i, ‖R i‖ ≤ Q) →
      (∀ x : S, μ ≤ inner ℝ (a x (e (EuclideanSpace.single k 1)))
        (e (EuclideanSpace.single k 1))) →
      (∀ i (x : S), ellipticTrace a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e (EuclideanSpace.single i 1)))
          (e (EuclideanSpace.single k 1))) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x) →
      HasFourthHolderBound S α u (C*(M+Q)) := by
  classical
  obtain ⟨C,hC,hrecover⟩ := exists_uniform_fourth_holder_of_operator (m := m) hα hμ hN
  refine ⟨C,hC,?_⟩
  intro S u hu k a A R B hA hAn hsym hB M Q hM hQ hBn hRn hpos heq
  obtain ⟨A',hA'n,hA'⟩ := exists_operator_holder_isometry e hα a A hA
  have hRex (i : Fin m) := OAI.Analysis.PDE.Schauder.exists_double_equation_isometry e a u hu hα
    (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) (R i) (heq i)
  choose R' hR'n hR' using hRex
  have hBex (p : Fin m × Fin m) :
      ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' S) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α, ‖H‖ ≤ M ∧
        (p.1 ≠ k → p.2 ≠ k → ∀ x : e ⁻¹' S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
            (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) (EuclideanSpace.single p.1 1))
            (EuclideanSpace.single p.2 1))) x) := by
    by_cases hi : p.1 = k
    · exact ⟨0,by simpa only [norm_zero] using hM,fun hn => (hn hi).elim⟩
    by_cases hj : p.2 = k
    · exact ⟨0,by simpa only [norm_zero] using hM,fun _ hn => (hn hj).elim⟩
    obtain ⟨H,hHn,hH⟩ := exists_double_second_holder_isometry e u hu
      (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) hα (B p)
      (hB p.1 hi p.2 hj)
    exact ⟨H,hHn.trans (hBn p.1 hi p.2 hj),fun _ _ => hH⟩
  choose B' hB'n hB' using hBex
  have hflat := hrecover (e ⁻¹' S) (u ∘ e) (hu.comp e.contDiff) k
    (fun y => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (a (e y))) A' R' B' hA' (hA'n.trans hAn)
    (fun x => OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e _ (hsym ⟨e x,x.property⟩))
    (fun i hi j hj => hB' (i,j) hi hj) M Q hM hQ
    (fun i _ j _ => hB'n (i,j)) (fun i => (hR'n i).trans (hRn i))
    (fun x => by rw [OAI.Analysis.PDE.Dirichlet.inner_isometryConjugate]; exact hpos ⟨e x,x.property⟩) hR'
  have hphys := OAI.Analysis.PDE.Schauder.fourth_holder_isometry e.symm hα (u ∘ e) (hu.comp e.contDiff) hflat
  have hset : e.symm ⁻¹' (e ⁻¹' S) = S := by ext x; simp
  have hfun : (u ∘ e) ∘ e.symm = u := by funext x; simp
  rw [hset,hfun] at hphys
  exact hphys
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.ChartAssembly ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.SmoothExtension
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
local instance fourthAssembly1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthAssembly1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthAssembly2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthAssembly2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthAssembly3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthAssembly3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem pullback_operator_isSymmetric (J A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    (pullbackEllipticOperator J A).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (J (A (J.adjoint x))) y = inner ℝ x (J (A (J.adjoint y)))
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]
  exact hA _ _
theorem exists_fourth_chart_bound
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K} {α μ N : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (u : E → ℝ), ContDiff ℝ 4 u →
      ∀ (T : Fin m → E → E), (∀ i, ContDiff ℝ 3 (T i)) → ∀ k : Fin m,
      (∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ i z, z ∈ S → T i =ᶠ[𝓝 (G z)] chartTangentField G P (e (EuclideanSpace.single i 1))) →
      ∀ (A : E → E →L[ℝ] E) (Ac : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Ac x =
        pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))) → ‖Ac‖ ≤ N →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x : S, μ ≤ inner ℝ
        (pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))
          (e (EuclideanSpace.single k 1))) (e (EuclideanSpace.single k 1))) →
      ∀ (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x) →
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) →
      ∀ M Q : ℝ, 0 ≤ M → 0 ≤ Q →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
        ‖U‖ ≤ M ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = fieldDerivative (fieldDerivative u (T i)) (T j) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x =
          fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j)) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
          fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j))) x)) →
      ∀ F : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ i, ‖F i‖ ≤ Q) →
      (∀ i (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x =
        ellipticTrace A (fieldDerivative (fieldDerivative u (T i)) (T k)) (G x)) →
      HasFourthHolderBound S α (u ∘ G) (C*(M+Q+2*‖D‖*‖V‖)) := by
  classical
  obtain ⟨Ct,hCt,hchart⟩ := exists_double_tangent_chart_holder
    (hG.of_le (by norm_num)) hP hS hSc hGK (hΩK := hΩK) hα hα1
  obtain ⟨Cr,hCr,hrecover⟩ := exists_uniform_fourth_holder_in_frame e hα hμ hN
  refine ⟨Cr*(Ct+1),mul_pos hCr (by linarith),?_⟩
  intro u hu T hT k hinv hTg A Ac hAc hAcn hsym hpos D V hD hV M Q hM hQ hjets F hFn hF
  have hv (i : Fin m) : ‖e (EuclideanSpace.single i 1)‖ ≤ 1 := by simp
  have hRex (i : Fin m) := exists_double_field_chart_source A hG hP hu
    (hT i) ((hT k).of_le (by norm_num)) hα
    (e (EuclideanSpace.single i 1)) (e (EuclideanSpace.single k 1)) (hv i) (hv k)
    hinv (hTg i) (hTg k) (F i) D V (hF i) hD hV
  choose R hR hRn using hRex
  have hBex (p : Fin m × Fin m) :
      ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α, ‖H‖ ≤ Ct*M ∧
        (p.1 ≠ k → p.2 ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative
            (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) (e (EuclideanSpace.single p.1 1)))
            (e (EuclideanSpace.single p.2 1)))) x) := by
    by_cases hi : p.1 = k
    · exact ⟨0,by simpa only [norm_zero] using mul_nonneg hCt.le hM,fun hn => (hn hi).elim⟩
    by_cases hj : p.2 = k
    · exact ⟨0,by simpa only [norm_zero] using mul_nonneg hCt.le hM,fun _ hn => (hn hj).elim⟩
    obtain ⟨U,hUn,hU₀,hU₁,hU₂⟩ := hjets p.1 hi p.2 hj
    obtain ⟨H,hH,hHn⟩ := hchart u (T p.1) (T p.2) hu (hT p.1)
      ((hT p.2).of_le (by norm_num))
      (e (EuclideanSpace.single p.1 1)) (e (EuclideanSpace.single p.2 1))
      hinv (hTg p.1) (hTg p.2) U hU₀ hU₁ hU₂
    exact ⟨H,hHn.trans (mul_le_mul_of_nonneg_left hUn hCt.le),fun _ _ => hH⟩
  choose B hBn hB using hBex
  have hQ' : 0 ≤ Q+2*‖D‖*‖V‖ := by positivity
  have hbound := hrecover S (u ∘ G) (hu.comp hG) k
    (fun y => pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y)))
    Ac R B hAc hAcn
    (fun x => pullback_operator_isSymmetric _ _ (hsym (G x) (hGK x.property)))
    (fun i hi j hj => hB (i,j) hi hj) (Ct*M) (Q+2*‖D‖*‖V‖)
    (mul_nonneg hCt.le hM) hQ' (fun i _ j _ => hBn (i,j))
    (fun i => (hRn i).trans (add_le_add (hFn i) le_rfl)) hpos hR
  apply hbound.mono
  calc
    Cr*(Ct*M+(Q+2*‖D‖*‖V‖)) ≤ Cr*((Ct+1)*(M+Q+2*‖D‖*‖V‖)) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      nlinarith [mul_nonneg hCt.le hQ']
    _ = Cr*(Ct+1)*(M+Q+2*‖D‖*‖V‖) := by ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Fourth.PhysicalData ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.SmoothExtension
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [FiniteDimensional ℝ E] in
theorem exists_fixed_chart_pullback_bound
    (G : E → E) (hG : ContDiff ℝ 1 G) {S K : Set E}
    (hS : IsCompact S) (hSc : Convex ℝ S) (hGK : MapsTo G S K)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ U : OAI.Analysis.Normed.Function.Holder.HolderMap K F α, ∃ V : OAI.Analysis.Normed.Function.Holder.HolderMap S F α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = OAI.Analysis.Normed.Function.Holder.HolderMap.value U ⟨G x,hGK x.property⟩) ∧
      ‖V‖ ≤ C*‖U‖ := by
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn (hG.continuous_fderiv one_ne_zero).continuousOn
  let L := max 1 R
  have hL : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
  let g : S → K := fun x => ⟨G x,hGK x.property⟩
  have hg : Continuous g := (hG.continuous.comp continuous_subtype_val).subtype_mk _
  have hLip (x y : S) : dist (g x) (g y) ≤ L*dist x y := by
    have he := hSc.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable one_ne_zero z)
      (fun z hz => (hR z hz).trans (le_max_right 1 R)) y.property x.property
    simpa only [g,Subtype.dist_eq,dist_eq_norm] using he
  refine ⟨max 1 (L^α),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro U
  exact OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα U g hg hL hLip
variable {m : ℕ}
local instance physicalFourth1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance physicalFourth1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance physicalFourth2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance physicalFourth2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance physicalFourth3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance physicalFourth3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_fourth_chart_bound_of_physical_data
    (e : (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 3 P)
    {S Ω K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K}
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hinv : ∀ z ∈ S, (fun y => P (G y)) =ᶠ[𝓝 z] id)
    {α ell Λ N : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (u : E → ℝ), ContDiff ℝ 4 u →
      ∀ (T : Fin m → E → E), (∀ i, ContDiff ℝ 3 (T i)) → ∀ k : Fin m,
      (∀ i z, z ∈ S → T i =ᶠ[𝓝 (G z)] chartTangentField G P (e (EuclideanSpace.single i 1))) →
      ∀ (A : E → E →L[ℝ] E) (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) → ‖a‖ ≤ N →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ K, ∀ v, inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      ∀ D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x) →
      ∀ M Q L : ℝ, 0 ≤ M → 0 ≤ Q → 0 ≤ L → ‖D‖ ≤ L →
      (∀ i, i ≠ k → ∀ j, j ≠ k → ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
        ‖U‖ ≤ M ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = fieldDerivative (fieldDerivative u (T i)) (T j) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x =
          fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j)) x) ∧
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x =
          fderiv ℝ (fderiv ℝ (fieldDerivative (fieldDerivative u (T i)) (T j))) x)) →
      ∀ R : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α, (∀ i, ‖R i‖ ≤ Q) →
      (∀ i (x : K), OAI.Analysis.Normed.Function.Holder.HolderMap.value (R i) x =
        ellipticTrace A (fieldDerivative (fieldDerivative u (T i)) (T k)) x) →
      HasFourthHolderBound S α (u ∘ G) (C*(M+Q+L)) := by
  obtain ⟨Cc,hCc,hcoeff⟩ := exists_chart_holder_fields_on G P
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hS hSc hGK hdiam hα hα1
  obtain ⟨Cp,hCp,hpull⟩ := exists_fixed_chart_pullback_bound (F := ℝ) G
    (hG.of_le (by norm_num)) hS hSc hGK hα
  obtain ⟨J₀,hJ₀⟩ := hS.exists_bound_of_continuousOn
    ((hP.continuous_fderiv (by norm_num)).comp hG.continuous).continuousOn
  obtain ⟨D₀,hD₀⟩ := hS.exists_bound_of_continuousOn (hG.continuous_fderiv (by norm_num)).continuousOn
  let B := max 1 (max J₀ D₀)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hJ z (hz : z ∈ S) : ‖fderiv ℝ P (G z)‖ ≤ B :=
    (hJ₀ z hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hDG z (hz : z ∈ S) : ‖fderiv ℝ G z‖ ≤ B :=
    (hD₀ z hz).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hμ : 0 < ell/B^2 := div_pos hell (sq_pos_of_pos hB)
  obtain ⟨Cr,hCr,hchart⟩ := exists_fourth_chart_bound e hG hP hS hSc hGK
    (hΩK := hΩK) hα hα1 hμ (mul_nonneg hCc.le hN)
  refine ⟨Cr*(1+Cp+2*Cc*N),mul_pos hCr (by positivity),?_⟩
  intro u hu T hT k hTg A a ha han hsym hlo hhi D hD M Q L hM hQ hL hDn hjets R hRn hR
  obtain ⟨Ac,V,hAcn,hVn,hAc,hV⟩ := hcoeff A a ha
  have hnormal (x : S) : ell/B^2 ≤ inner ℝ
      (pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))
        (e (EuclideanSpace.single k 1))) (e (EuclideanSpace.single k 1)) := by
    have hi : (fderiv ℝ P (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ E :=
      clm_left_inverse_comm _ _ (inverse_jacobian_of_local_right_inverse
        (hP.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _)
        (hinv x x.property))
    have he := (pullbackEllipticOperator_uniform_bounds _ _ _ hi hB
      (hJ x x.property) (hDG x x.property) hell.le hΛ
      (hlo (G x) (hGK x.property)) (hhi (G x) (hGK x.property))
      (e (EuclideanSpace.single k 1))).1
    rw [real_inner_comm]
    simpa only [e.norm_map,PiLp.norm_single,norm_one,one_pow,mul_one] using he
  have hRex (i : Fin m) := hpull (R i)
  choose R' hR' hR'n using hRex
  have hb := hchart u hu T hT k hinv hTg A Ac hAc
    (hAcn.trans (mul_le_mul_of_nonneg_left han hCc.le)) hsym hnormal
    D V hD hV M (Cp*Q) hM (mul_nonneg hCp.le hQ) hjets R'
    (fun i => (hR'n i).trans (mul_le_mul_of_nonneg_left (hRn i) hCp.le))
    (fun i x => (hR' i x).trans (hR i ⟨G x,hGK x.property⟩))
  have hVbound : ‖V‖ ≤ Cc*N := hVn.trans (mul_le_mul_of_nonneg_left han hCc.le)
  have hCN : 0 ≤ 2*Cc*N := by positivity
  apply hb.mono
  calc
    Cr*(M+Cp*Q+2*‖D‖*‖V‖) ≤ Cr*(M+Cp*Q+(2*Cc*N)*L) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      have ht := mul_le_mul (mul_le_mul_of_nonneg_left hDn (by norm_num : (0:ℝ) ≤ 2))
        hVbound (norm_nonneg V) (by positivity : 0 ≤ 2*L)
      nlinarith
    _ ≤ Cr*((1+Cp+2*Cc*N)*(M+Q+L)) := by
      apply mul_le_mul_of_nonneg_left _ hCr.le
      nlinarith [mul_nonneg hCp.le hM,mul_nonneg hCN hM,
        mul_nonneg hCN hQ,mul_nonneg hCp.le hL]
    _ = Cr*(1+Cp+2*Cc*N)*(M+Q+L) := by ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.DirichletFourthSourceHolder ===
section
noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.HolderMap
variable {X E F G : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}
public def pair (a : HolderMap X E α) (b : HolderMap X F α) : HolderMap X (E × F) α :=
  HolderMap.map (ContinuousLinearMap.inl ℝ E F) a + HolderMap.map (ContinuousLinearMap.inr ℝ E F) b
@[simp] theorem value_pair (a : HolderMap X E α) (b : HolderMap X F α) (x : X) :
    HolderMap.value (HolderMap.pair a b) x = (HolderMap.value a x, HolderMap.value b x) := by
  simp [HolderMap.pair]
theorem norm_pair_le (hα : 0 ≤ α) (a : HolderMap X E α) (b : HolderMap X F α) :
    ‖HolderMap.pair a b‖ ≤ max ‖a‖ ‖b‖ := by
  apply HolderMap.norm_le_of_bounds hα (le_trans (norm_nonneg a) (le_max_left _ _))
  · intro x
    rw [HolderMap.value_pair, Prod.norm_def]
    exact max_le_max (HolderMap.norm_value_le a x) (HolderMap.norm_value_le b x)
  · intro x y
    rw [HolderMap.value_pair, HolderMap.value_pair, Prod.norm_def]
    apply max_le
    · exact (HolderMap.norm_sub_le a x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    · exact (HolderMap.norm_sub_le b x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
theorem norm_pair_le_of_le (hα : 0 ≤ α) {a : HolderMap X E α} {b : HolderMap X F α}
    {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖HolderMap.pair a b‖ ≤ R :=
  (HolderMap.norm_pair_le hα a b).trans (max_le ha hb)
local instance sourceHolderOperatorGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance sourceHolderOperatorSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
theorem norm_action_le_of_norm_le (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R)
    (a : HolderMap X (E →L[ℝ] F) α) (v : HolderMap X E α)
    (ha : ‖a‖ ≤ R) (hv : ‖v‖ ≤ R) : ‖HolderMap.action hα a v‖ ≤ 2 * R ^ 2 := by
  calc
    _ ≤ 2 * ‖a‖ * ‖v‖ := HolderMap.norm_action_le hα a v
    _ ≤ 2 * R * R := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
      hv (norm_nonneg _) (by positivity)
    _ = _ := by ring
theorem exists_derivative_expression_bound [ProperSpace F]
    {Φ : F → G} (hΦ : ContDiff ℝ 2 Φ) (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : HolderMap X F α)
      (da : HolderMap X (E →L[ℝ] F) α) (v : HolderMap X E α),
      ‖a‖ ≤ R → ∃ b : HolderMap X G α,
        (∀ x, HolderMap.value b x = fderiv ℝ Φ (HolderMap.value a x) (HolderMap.value da x (HolderMap.value v x))) ∧
        ‖b‖ ≤ C * (1 + ‖a‖) * ‖da‖ * ‖v‖ := by
  have hdΦ : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
  obtain ⟨C, hC, hbound⟩ := HolderMap.exists_compose_contDiff_bound (X := X) hdΦ hα hR
  refine ⟨4 * C, by positivity, ?_⟩
  intro a da v ha
  obtain ⟨D, hD, hDn⟩ := hbound a ha
  refine ⟨HolderMap.action hα D (HolderMap.action hα da v), ?_, ?_⟩
  · intro x
    simp only [HolderMap.value_action, hD]
  · calc
      ‖HolderMap.action hα D (HolderMap.action hα da v)‖ ≤ 2 * ‖D‖ * ‖HolderMap.action hα da v‖ := HolderMap.norm_action_le _ _ _
      _ ≤ 2 * (C * (1 + ‖a‖)) * (2 * ‖da‖ * ‖v‖) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hDn (by norm_num))
          (HolderMap.norm_action_le _ _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.PathFourthCoefficient ===
section
noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance fourthPathCoefficient1Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance fourthPathCoefficient1Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance fourthPathCoefficient2Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance fourthPathCoefficient2Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance fourthPathCoefficientEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
local instance fourthPathCoefficientEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
theorem InteriorThirdPathData.uniform_det_coefficient_half
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) :
    ∃ N > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (d.exponent/2),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x =
          OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)) ∧ ‖A‖ ≤ N := by
  have hg : ContDiff ℝ 1 (fun H : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ =>
      OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots H)) :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).comp (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM (m := n) OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hd : 0 ≤ d.normBound := d.normBound_pos.le
  have hR : 0 ≤ 2*d.normBound := by positivity
  obtain ⟨C,hC,hcomp⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := {x | r x ≤ 0}) hg hα hR
  refine ⟨C*(1+2*d.normBound)+1,by positivity,?_⟩
  intro s
  let J := OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)
  let U := OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM J
  have hUn : ‖U‖ ≤ 2*d.normBound :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le J).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_lowerHalf_le_twice d.exponent_pos.le (d.jets s)).trans
        (mul_le_mul_of_nonneg_left (d.jet_norm s) (by norm_num)))
  obtain ⟨A,hA,hAn⟩ := hcomp U hUn
  refine ⟨A,?_,?_⟩
  · intro x
    rw [hA]
    change OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative J x)) = _
    rw [OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf,d.jet_second]
    rfl
  · calc
      ‖A‖ ≤ C*(1+‖U‖) := hAn
      _ ≤ C*(1+2*d.normBound) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hUn) hC
      _ ≤ C*(1+2*d.normBound)+1 := by linarith
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.CutoffHolder ===
section
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
theorem exists_cutoff_holder_field
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : E → ℝ) (g : E → F) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hg : Continuous g) (x₀ : E) {r R α C : ℝ}
    (hrR : r < R) (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hs : ∀ x, x ∉ closedBall x₀ r → χ x = 0)
    (hh : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖g x - g y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap E F α, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = χ x • g x := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (mem_closedBall_self hR))
  obtain ⟨K, hK, _, hKh⟩ := OAI.Analysis.PDE.Schauder.compact_C1_holder χ hχ hχc hα hα1
  have hprod : ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
      ‖χ x • g x - χ y • g y‖ ≤ (C + K * M) * ‖x - y‖ ^ α := by
    intro x hx y hy
    have he : χ x • g x - χ y • g y = χ y • (g x - g y) + (χ x - χ y) • g x := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖χ y • (g x - g y)‖ + ‖(χ x - χ y) • g x‖ := norm_add_le _ _
      _ = |χ y| * ‖g x - g y‖ + |χ x - χ y| * ‖g x‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (C * ‖x - y‖ ^ α) + (K * ‖x - y‖ ^ α) * M := by
        apply add_le_add
        · apply mul_le_mul _ (hh x hx y hy) (norm_nonneg _) (by norm_num)
          rw [abs_of_nonneg (hχ01 y).1]
          exact (hχ01 y).2
        · exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hKh x y) (hM x hx)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  exact exists_holder_of_support_separated (fun x => χ x • g x) (hχ.continuous.smul hg)
    hχc.smul_right x₀ hrR hα (by positivity) (by intro x hx; rw [hs x hx, zero_smul]) hprod
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.FirstJetExtension ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance firstJetScalarGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance firstJetScalarSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance firstJetGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance firstJetSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
theorem exists_C1_holder_extension [FiniteDimensional ℝ E] [ProperSpace E] [HasContDiffBump E]
    (f : E → F) (x₀ : E) (hf : ContDiffAt ℝ 1 f x₀) {R α C : ℝ}
    (hR : 0 < R) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hh : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R,
      ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ g : E → F, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x₀] f ∧
      ∃ (V : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = g x) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ g x) := by
  obtain ⟨g₀, hg₀, heqall⟩ := OAI.Analysis.PDE.Elliptic.exists_contDiff_extension_near_compact
    (K := {x₀}) (k := 1) isCompact_singleton (fun x hx => by
      have hx' : x = x₀ := mem_singleton_iff.mp hx
      subst x
      convert! hf using 1)
  have heq : g₀ =ᶠ[𝓝 x₀] f := heqall x₀ (mem_singleton x₀)
  have hg₀' : ContDiff ℝ 1 g₀ := by convert! hg₀ using 1
  have hevent : ∀ᶠ x in 𝓝 x₀, g₀ x = f x ∧ x ∈ ball x₀ R := heq.and (ball_mem_nhds x₀ hR)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hevent
  let χ : ContDiffBump x₀ := ⟨ε / 8, ε / 4, by positivity, by linarith only [hε]⟩
  let g : E → F := fun x => χ x • g₀ x
  have hg : ContDiff ℝ 1 g := χ.contDiff.smul hg₀'
  have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right
  have hgf : g =ᶠ[𝓝 x₀] f := by
    filter_upwards [χ.eventuallyEq_one, heq] with x hx hx'
    change χ x • g₀ x = f x
    simpa only [Pi.one_apply, hx, one_smul] using hx'
  have hsmall (x) (hx : x ∈ closedBall x₀ (ε / 2)) : x ∈ ball x₀ ε := by
    change dist x x₀ < ε
    exact lt_of_le_of_lt (show dist x x₀ ≤ ε / 2 from hx) (by linarith only [hε])
  have hD (x) (hx : x ∈ ball x₀ ε) : fderiv ℝ g₀ x = fderiv ℝ f x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (he hy).1
  have hcD : Continuous (fderiv ℝ g₀) := (hg₀'.fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨H, hH⟩ := exists_cutoff_holder_field (χ : E → ℝ) (fderiv ℝ g₀) χ.contDiff
    χ.hasCompactSupport hcD x₀ (r := ε / 4) (R := ε / 2) (by linarith only [hε])
    (by positivity) hα hα1 hC (fun x => ⟨χ.nonneg, χ.le_one⟩)
    (by
      intro x hx
      apply image_eq_zero_of_notMem_tsupport
      simpa only [χ.tsupport_eq] using hx)
    (by
      intro x hx y hy
      rw [hD x (hsmall x hx), hD y (hsmall y hy)]
      exact hh x (he (hsmall x hx)).2 y (he (hsmall y hy)).2)
  let T := fun x => (fderiv ℝ (χ : E → ℝ) x).smulRight (g₀ x)
  have hT : ContDiff ℝ 1 T :=
    ((χ.contDiff : ContDiff ℝ 2 (χ : E → ℝ)).fderiv_right (by norm_num)).smulRight hg₀'
  have hTc : HasCompactSupport T := by
    apply χ.hasCompactSupport.mono'
    intro x hx
    by_contra hnot
    apply hx
    change (fderiv ℝ (χ : E → ℝ) x).smulRight (g₀ x) = 0
    rw [fderiv_of_notMem_tsupport ℝ hnot]
    ext v
    simp
  let D := H + OAI.Analysis.PDE.Schauder.compactC1Holder T hT hTc hα hα1
  refine ⟨g, hg, hgc, hgf, OAI.Analysis.PDE.Schauder.compactC1Holder g hg hgc hα hα1, D, fun _ => rfl, ?_⟩
  intro x
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value H x + T x = fderiv ℝ g x
  rw [hH x]
  exact (fderiv_fun_smul (χ.contDiff.differentiable one_ne_zero x) (hg₀'.differentiable one_ne_zero x)).symm
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.JetComposition ===
section
noncomputable section
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local instance jetCompEFGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance jetCompEFSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance jetCompFGGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
local instance jetCompFGSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
local instance jetCompEGGroup : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
local instance jetCompEGSpace : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
theorem exists_C1_holder_composition {α : ℝ} (hα : 0 ≤ α)
    (f : E → F) (hf : ContDiff ℝ 1 f) (g : F → G) (hg : ContDiff ℝ 2 g)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α)
    (hV : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = f x) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ f x) :
    ∃ (W : OAI.Analysis.Normed.Function.Holder.HolderMap E G α) (DW : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] G) α),
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = g (f x)) ∧
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DW x = fderiv ℝ (g ∘ f) x) := by
  obtain ⟨C, hC, hcomp⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := E) (f := g) (hg.of_le (by norm_num)) hα (norm_nonneg V)
  obtain ⟨W, hW, _⟩ := hcomp V le_rfl
  obtain ⟨B, hB, hcompD⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := E) (f := fderiv ℝ g) (hg.fderiv_right (m := 1) (by norm_num)) hα (norm_nonneg V)
  obtain ⟨DG, hDG, _⟩ := hcompD V le_rfl
  let DW := OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα (ContinuousLinearMap.compL ℝ E F G) DG D
  refine ⟨W, DW, ?_, ?_⟩
  · intro x
    rw [hW x, hV x]
  · intro x
    change (OAI.Analysis.Normed.Function.Holder.HolderMap.value DG x).comp (OAI.Analysis.Normed.Function.Holder.HolderMap.value D x) = _
    rw [hDG x, hV x, hD x]
    exact (fderiv_comp x (hg.differentiable (by norm_num) (f x))
      (hf.differentiable one_ne_zero x)).symm
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.CoefficientJet ===
section
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
local instance coefficientJetFirstGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientJetFirstSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientJetSecondGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientJetSecondSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientJetThirdGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientJetThirdSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance coefficientJetMatrixDGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
local instance coefficientJetMatrixDSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
theorem exists_moore_coefficient_jet {n : ℕ} (hn : 3 ≤ n * 4) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 2 f) (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ᶠ x in 𝓝 x₀, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ∃ g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ,
      ContDiff ℝ 1 g ∧ g =ᶠ[𝓝 x₀] (fun x => OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) ∧
      ∃ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
        (DA : OAI.Analysis.Normed.Function.Holder.HolderMap (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
          (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = g x) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ g x) := by
  obtain ⟨r, hr, C, hC, hh⟩ := moore_third_derivative_holder hn hα hα1 u f hu hf x₀ hPDE hPD
  have hHess : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H, hH, _, hHeq, V, D, hV, hD⟩ := exists_C1_holder_extension
    (fderiv ℝ (fderiv ℝ u)) x₀ hHess.contDiffAt hr hα.le hα1.le hC.le hh
  let G := fun T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ =>
    OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots T)
  have hG : ContDiff ℝ 2 G :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_mooreRealMatrix n 2).comp (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff
  obtain ⟨A, DA, hA, hDA⟩ := exists_C1_holder_composition hα.le H hH G hG V D hV hD
  refine ⟨G ∘ H, (hG.of_le (by norm_num)).comp hH, ?_, A, DA, hA, hDA⟩
  filter_upwards [hHeq] with x hx
  change G (H x) = _
  rw [hx]
  rfl
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.Freeze ===
section
noncomputable section
open Set Metric
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
theorem exists_localized_offset_holder
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (a : F) (x₀ : E) (r : ℝ), 0 ≤ r →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.PDE.Schauder.radialCutoff 1 x • (a - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • x))) ∧
        ‖B‖ ≤ C * (‖f‖ * r ^ α + ‖a - OAI.Analysis.Normed.Function.Holder.HolderMap.value f x₀‖) ∧
        (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨C₀, hC₀, hc⟩ := OAI.Analysis.PDE.Schauder.exists_localized_difference_holder (E := E) (F := F) hα hα1
  let χ : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α := OAI.Analysis.PDE.Schauder.compactC1Holder (OAI.Analysis.PDE.Schauder.radialCutoff 1)
    ((OAI.Analysis.PDE.Schauder.contDiff_radialCutoff 1).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (OAI.Analysis.PDE.Schauder.hasCompactSupport_radialCutoff zero_lt_one) hα hα1
  let C := C₀ + ‖χ‖ + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro f a x₀ r hr
  obtain ⟨B₀, hval, hb, hs⟩ := hc f x₀ r hr
  let d := a - OAI.Analysis.Normed.Function.Holder.HolderMap.value f x₀
  let L : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  let D : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM L χ
  have hDval (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = OAI.Analysis.PDE.Schauder.radialCutoff 1 x • d := rfl
  have hL : ‖L‖ ≤ ‖d‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg d)
    intro t
    change ‖t • d‖ ≤ ‖d‖ * ‖t‖
    rw [norm_smul, mul_comm]
  have hD : ‖D‖ ≤ ‖χ‖ * ‖d‖ := by
    calc
      _ ≤ ‖L‖ * ‖χ‖ := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le L χ
      _ ≤ ‖d‖ * ‖χ‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg χ)
      _ = _ := mul_comm _ _
  refine ⟨B₀ + D, ?_, ?_, ?_⟩
  · intro x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀ x + OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = _
    rw [hval, hDval, ← smul_add]
    congr 1
    dsimp only [OAI.Analysis.PDE.Schauder.dilatedDifference, d]
    abel
  · have hpow : 0 ≤ ‖f‖ * r ^ α := mul_nonneg (norm_nonneg f) (Real.rpow_nonneg hr _)
    calc
      _ ≤ ‖B₀‖ + ‖D‖ := norm_add_le _ _
      _ ≤ C₀ * ‖f‖ * r ^ α + ‖χ‖ * ‖d‖ := add_le_add hb hD
      _ ≤ C * (‖f‖ * r ^ α + ‖d‖) := by
        dsimp only [C]
        nlinarith only [hC₀.le, norm_nonneg χ, norm_nonneg d, hpow,
          mul_nonneg (norm_nonneg χ) hpow, mul_nonneg hC₀.le (norm_nonneg d)]
  · intro x hx
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀ x + OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = 0
    rw [hs x hx, hDval]
    have hx2 : 2 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
    rw [OAI.Analysis.PDE.Schauder.radialCutoff_zero zero_lt_one (by linarith), zero_smul, add_zero]
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.FamilyFreeze ===
section
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
theorem exists_uniform_small_localized_family
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α ε ρ M : ℝ} (hα : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (hρ : 0 < ρ)
    (hM : 0 ≤ M) (A : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (a : F) (x₀ : E)
    (hA : ∀ h, ‖A h‖ ≤ M)
    (hlim : Tendsto (fun h => OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x₀) (𝓝 0) (𝓝 a)) :
    ∃ r > 0, r < ρ ∧ ∃ δ > 0, ∀ h, |h| < δ →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.PDE.Schauder.radialCutoff 1 x • (a - OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) (x₀ + r • x))) ∧
        ‖B‖ < ε ∧ (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨C, hC, hc⟩ := exists_localized_offset_holder (E := E) (F := F) hα.le hα1.le
  obtain ⟨r, hr, hrρ, hrsmall⟩ := OAI.Analysis.PDE.Schauder.exists_small_positive_rpow_mul hα
    (mul_nonneg hC.le hM) (half_pos hε) hρ
  have het : 0 < ε / (2 * C) := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδsmall⟩ := Metric.tendsto_nhds_nhds.mp hlim (ε / (2 * C)) het
  refine ⟨r, hr, hrρ, δ, hδ, ?_⟩
  intro h hh
  obtain ⟨B, hv, hb, hs⟩ := hc (A h) a x₀ r hr.le
  refine ⟨B, hv, ?_, hs⟩
  have hoff : ‖a - OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x₀‖ < ε / (2 * C) := by
    have hh' : dist h (0 : ℝ) < δ := by simpa only [Real.dist_eq, sub_zero] using hh
    simpa only [dist_eq_norm, norm_sub_rev] using hδsmall hh'
  have hmul : C * ‖a - OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x₀‖ < ε / 2 := by
    have hm := mul_lt_mul_of_pos_left hoff hC
    have heq : C * (ε / (2 * C)) = ε / 2 := by field_simp
    rwa [heq] at hm
  have hmain : C * (‖A h‖ * r ^ α) < ε / 2 :=
    lt_of_le_of_lt (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA h) hC.le)
        (Real.rpow_nonneg hr.le _)) hrsmall
  exact hb.trans_lt (by linarith only [hmain, hmul])
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.CompactLimit ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
local instance limitFirstNG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance limitFirstNS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance limitSecondNG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance limitSecondNS {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem contDiffOn_of_uniform_schauder_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {α C M₀ M₁ M₂ : ℝ} (hα : 0 < α)
    (h₀ : ∀ k x, x ∈ K → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, x ∈ K → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ k x, x ∈ K → ∀ y, y ∈ K →
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * (dist x y) ^ α)
    (v : E → ℝ) (hv : ∀ x ∈ interior K, Tendsto (fun k => u k x) atTop (𝓝 (v x))) :
    ContDiffOn ℝ 2 v (interior K) ∧
      ∀ x ∈ interior K, ∀ y ∈ interior K,
        ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ C * (dist x y) ^ α := by
  classical
  obtain ⟨v₀, G₀, H₀, _, _, _, φ, hφ, _, hG₀, hH₀⟩ :=
    OAI.Analysis.PDE.Dirichlet.exists_jet_uniform_limit_on_compact_convex hK hconv u hu hα h₀ h₁ h₂ hholder
  let G : E → E →L[ℝ] ℝ := fun x => if hx : x ∈ K then G₀ ⟨x, hx⟩ else 0
  let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun x => if hx : x ∈ K then H₀ ⟨x, hx⟩ else 0
  have hG : TendstoUniformlyOn (fun k => fderiv ℝ (u (φ k))) G atTop (interior K) := by
    intro U hU
    filter_upwards [hG₀ U hU] with k hk
    intro x hx
    simpa only [G, dif_pos (interior_subset hx)] using hk ⟨x, interior_subset hx⟩
  have hH : TendstoUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u (φ k)))) H atTop (interior K) := by
    intro U hU
    filter_upwards [hH₀ U hU] with k hk
    intro x hx
    simpa only [H, dif_pos (interior_subset hx)] using hk ⟨x, interior_subset hx⟩
  have hvs (x) (hx : x ∈ interior K) := (hv x hx).comp hφ.tendsto_atTop
  have hd := OAI.Analysis.PDE.Dirichlet.second_fderiv_of_locally_uniform_limit isOpen_interior
    (fun k => hu (φ k)) hvs hG.tendstoLocallyUniformlyOn hH.tendstoLocallyUniformlyOn
  refine ⟨OAI.Analysis.PDE.Dirichlet.contDiffOn_two_of_locally_uniform_derivatives isOpen_interior
    (fun k => hu (φ k)) hvs hG.tendstoLocallyUniformlyOn hH.tendstoLocallyUniformlyOn, ?_⟩
  intro x hx y hy
  rw [(hd x hx).2, (hd y hy).2]
  have hxlim : Tendsto (fun k => fderiv ℝ (fderiv ℝ (u (φ k))) x) atTop (𝓝 (H x)) := hH.tendsto_at hx
  have hylim : Tendsto (fun k => fderiv ℝ (fderiv ℝ (u (φ k))) y) atTop (𝓝 (H y)) := hH.tendsto_at hy
  have hn : Tendsto (fun k => ‖fderiv ℝ (fderiv ℝ (u (φ k))) x -
      fderiv ℝ (fderiv ℝ (u (φ k))) y‖) atTop (𝓝 ‖H x - H y‖) := by
    simpa using! (hxlim.sub hylim).norm
  exact le_of_tendsto hn
    (Eventually.of_forall (fun k => hholder (φ k) x (interior_subset hx) y (interior_subset hy)))
theorem norm_globalC2Value_le {m : ℕ} {α : ℝ} (u : GlobalC2Holder m α)
    (x : EuclideanSpace ℝ (Fin m)) : ‖globalC2Value u x‖ ≤ ‖u‖ :=
  ((OAI.Analysis.Normed.Function.Holder.C2Holder.value u).norm_coe_le_norm ⟨x, mem_univ x⟩).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le u)
theorem norm_fderiv_globalC2Value_le {m : ℕ} {α : ℝ} (u : GlobalC2Holder m α)
    (x : EuclideanSpace ℝ (Fin m)) : ‖fderiv ℝ (globalC2Value u) x‖ ≤ ‖u‖ := by
  rw [globalC2Value_eq_extension, (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives isOpen_univ u (mem_univ x)).1]
  exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative u).norm_coe_le_norm ⟨x, mem_univ x⟩).trans
    (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le u)
theorem globalC2Holder_pointwise_limit {m : ℕ} {α M : ℝ} (hα : 0 < α)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (hconv : Convex ℝ K)
    (u : ℕ → GlobalC2Holder m α) (hbound : ∀ k, ‖u k‖ ≤ M)
    (v : EuclideanSpace ℝ (Fin m) → ℝ)
    (hv : ∀ x ∈ interior K, Tendsto (fun k => globalC2Value (u k) x) atTop (𝓝 (v x))) :
    ContDiffOn ℝ 2 v (interior K) ∧
      ∀ x ∈ interior K, ∀ y ∈ interior K,
        ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ M * (dist x y) ^ α := by
  apply contDiffOn_of_uniform_schauder_bound hK hconv (fun k => globalC2Value (u k))
    (fun k => contDiff_globalC2Value (u k)) hα (M₀ := M) (M₁ := M) (M₂ := M)
  · exact fun k x _ => (norm_globalC2Value_le (u k) x).trans (hbound k)
  · exact fun k x _ => (norm_fderiv_globalC2Value_le (u k) x).trans (hbound k)
  · intro k x _
    rw [← globalHessianHolder_apply hα.le]
    exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans (norm_globalHessianHolder_le hα.le (u k))).trans (hbound k)
  · intro k x _ y _
    rw [← globalHessianHolder_apply hα.le, ← globalHessianHolder_apply hα.le]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le _ _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_globalHessianHolder_le hα.le (u k)).trans (hbound k))
        (Real.rpow_nonneg dist_nonneg _))
  · exact hv
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.UniformInverse ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem smallMatrixSolutionOperator_norm_le {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hB : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0)
    (hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ < 1)
    (hhalf : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ ≤ 1 / 2) :
    ‖smallMatrixSolutionOperator hm hα hα1 B hB hsmall‖ ≤
      2 * ‖poissonHolderOperator hm hα hα1 R‖ := by
  let a := matrixCoefficientField B
  have ha : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = 0 :=
    fun x hx => matrixCoefficientField_zero B x (hB x hx)
  let K := coefficientFeedback hm hα hα1 a ha
  have hK : ‖K‖ ≤ 1 / 2 := by
    apply (norm_coefficientFeedback_le hm hα hα1 a ha).trans
    apply le_trans _ hhalf
    gcongr
    exact norm_matrixCoefficientField_le B
  have hgap : 0 < 1 - ‖K‖ := by linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  have hb := smallCoefficientSolutionOperator_bound hm hα hα1 a ha
    (matrixCoefficient_small hm hα hα1 B hsmall) f
  change ‖smallMatrixSolutionOperator hm hα hα1 B hB hsmall f‖ ≤
    ‖poissonHolderOperator hm hα hα1 R‖ * (‖f‖ / (1 - ‖K‖)) at hb
  have hd : ‖f‖ / (1 - ‖K‖) ≤ 2 * ‖f‖ := by
    apply (div_le_iff₀ hgap).mpr
    nlinarith [norm_nonneg f]
  calc
    _ ≤ ‖poissonHolderOperator hm hα hα1 R‖ * (‖f‖ / (1 - ‖K‖)) := hb
    _ ≤ ‖poissonHolderOperator hm hα hα1 R‖ * (2 * ‖f‖) := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = _ := by ring
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.UniformEstimate ===
section
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem uniform_cutoff_schauder {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ closedBall 0 R) :
    ∃ C > 0, ∀ (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
      (_ : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0),
      2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ ≤ 1 / 2 →
      (∀ x, (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x).PosDef) →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
      ∀ (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) →
      (∀ x ∈ Function.support χ, nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∃ W : GlobalC2Holder m α, globalC2Value W = (fun x => χ x * u x) ∧
        ‖W‖ ≤ C * (‖F‖ + (1 + ‖B‖) * (‖U‖ + ‖V‖)) := by
  let I : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α := OAI.Analysis.Normed.Function.Holder.HolderMap.constant 1
  let P := poissonHolderOperator hm hα hα1 R
  obtain ⟨C₀, hC₀, hbound⟩ := cutoffJetForcing_uniform_bound hα.le hα1.le χ hχ hχc
  let C := (2 * ‖P‖ + 1) * C₀ * (‖I‖ + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro B hB hhalf hPD u hu F U V hU hV heq
  have hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖P‖ < 1 := lt_of_le_of_lt hhalf (by norm_num)
  let A := I - B
  let T := smallMatrixSolutionOperator hm hα hα1 B hB hsmall
  let G : SupportedHolder m α R :=
    ⟨cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V, by
      intro x hx
      exact cutoffJetForcing_zero hα.le hα1.le A χ hχ hχc F U V x (fun h => hx (hχR h))⟩
  obtain ⟨W, hW, hn⟩ := compact_C2_small_coefficient_holder hm hα hα1 B hB hsmall hPD
    (fun x => χ x * u x) ((hχ.of_le (by norm_num)).mul hu) hχc.mul_right G (by
      intro x
      exact cutoffJetForcing_equation hα.le hα1.le A χ u hχ hχc hu F U V hU hV heq x)
  refine ⟨W, hW, ?_⟩
  have hT : ‖T‖ ≤ 2 * ‖P‖ := smallMatrixSolutionOperator_norm_le hm hα hα1 B hB hsmall hhalf
  have hA : ‖A‖ ≤ (‖I‖ + 1) * (1 + ‖B‖) := by
    apply (norm_sub_le I B).trans
    nlinarith only [norm_nonneg I, norm_nonneg B, mul_nonneg (norm_nonneg I) (norm_nonneg B)]
  have hG : ‖G‖ ≤ C₀ * (‖I‖ + 1) * (‖F‖ + (1 + ‖B‖) * (‖U‖ + ‖V‖)) := by
    apply (hbound A F U V).trans
    have hj : 0 ≤ ‖U‖ + ‖V‖ := by positivity
    have hi : 1 ≤ ‖I‖ + 1 := by linarith [norm_nonneg I]
    have hf : ‖F‖ ≤ (‖I‖ + 1) * ‖F‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (norm_nonneg F)
    have ha := mul_le_mul_of_nonneg_right hA hj
    calc
      C₀ * (‖F‖ + ‖A‖ * (‖U‖ + ‖V‖)) ≤
          C₀ * ((‖I‖ + 1) * ‖F‖ + ((‖I‖ + 1) * (1 + ‖B‖)) * (‖U‖ + ‖V‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add hf ha) hC₀.le
      _ = _ := by ring
  calc
    ‖W‖ ≤ ‖T‖ * ‖G‖ := hn
    _ ≤ (2 * ‖P‖) * (C₀ * (‖I‖ + 1) * (‖F‖ + (1 + ‖B‖) * (‖U‖ + ‖V‖))) :=
      mul_le_mul hT hG (norm_nonneg G) (by positivity)
    _ ≤ C * (‖F‖ + (1 + ‖B‖) * (‖U‖ + ‖V‖)) := by
      dsimp only [C]
      have hh : 0 ≤ C₀ * (‖I‖ + 1) * (‖F‖ + (1 + ‖B‖) * (‖U‖ + ‖V‖)) := by positivity
      nlinarith only [hh]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.RegularityLimit ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
theorem cutoff_limit_C2_of_uniform_equations {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (u : ℕ → EuclideanSpace ℝ (Fin m) → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    (U : ℕ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : ℕ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hU : ∀ k x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (U k) x = u k x)
    (hV : ∀ k x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (V k) x = fderiv ℝ (u k) x)
    (B : ℕ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : ℕ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hB : ∀ k x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) x = 0)
    (hhalf : ∀ k, 2 * ((m : ℝ) * m * ‖B k‖) * ‖OAI.Analysis.PDE.Schauder.poissonHolderOperator hm hα hα1 R‖ ≤ 1 / 2)
    (hPD : ∀ k x, (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) x).PosDef)
    {N K N₀ N₁ : ℝ} (hBN : ∀ k, ‖B k‖ ≤ N) (hFK : ∀ k, ‖F k‖ ≤ K)
    (hUN : ∀ k, ‖U k‖ ≤ N₀) (hVN : ∀ k, ‖V k‖ ≤ N₁)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ closedBall 0 R)
    (heq : ∀ k x, x ∈ Function.support χ →
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) y) (u k) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F k) x)
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : ∀ x, Tendsto (fun k => u k x) atTop (𝓝 (w x))) :
    ContDiff ℝ 2 (fun x => χ x * w x) := by
  obtain ⟨C, hC, hc⟩ := OAI.Analysis.PDE.Schauder.uniform_cutoff_schauder hm hα hα1 χ hχ hχc hχR
  have hex (k : ℕ) := hc (B k) (hB k) (hhalf k) (hPD k)
    (u k) (hu k) (F k) (U k) (V k) (hU k) (hV k) (heq k)
  choose W hW hnorm using hex
  let M := C * (|K| + (1 + |N|) * (|N₀| + |N₁|))
  have hb (k) : ‖W k‖ ≤ M := by
    apply (hnorm k).trans
    dsimp only [M]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply add_le_add ((hFK k).trans (le_abs_self K))
    apply mul_le_mul
    · exact add_le_add le_rfl ((hBN k).trans (le_abs_self N))
    · exact add_le_add ((hUN k).trans (le_abs_self N₀)) ((hVN k).trans (le_abs_self N₁))
    · positivity
    · positivity
  rw [contDiff_iff_contDiffAt]
  intro x
  have hx : x ∈ interior (closedBall x 1) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x zero_lt_one)
  have hh := OAI.Analysis.PDE.Schauder.globalC2Holder_pointwise_limit hα (isCompact_closedBall x 1)
    (convex_closedBall x 1) W hb (fun y => χ y * w y) (by
      intro y _
      simpa only [hW] using (tendsto_const_nhds.mul (hw y)))
  exact (hh.1 x hx).contDiffAt (isOpen_interior.mem_nhds hx)
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.NormalizedLimit ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
theorem normalized_family_limit_C2 {m : ℕ} (hm : 3 ≤ m) {α ρ δ₀ M : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (hδ₀ : 0 < δ₀) (hM : 0 ≤ M)
    (A : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hA : ∀ h, ‖A h‖ ≤ M) (x₀ : EuclideanSpace ℝ (Fin m))
    (hAlim : Tendsto (fun h => OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x₀) (𝓝 0) (𝓝 1))
    (u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ∀ h, h ≠ 0 → |h| < δ₀ → ContDiff ℝ 2 (u h))
    (U : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (F : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hU : ∀ h, h ≠ 0 → |h| < δ₀ → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (U h) x = u h x)
    (hV : ∀ h, h ≠ 0 → |h| < δ₀ → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (V h) x = fderiv ℝ (u h) x)
    {N₀ N₁ Nf : ℝ} (hUN : ∀ h, h ≠ 0 → |h| < δ₀ → ‖U h‖ ≤ N₀)
    (hVN : ∀ h, h ≠ 0 → |h| < δ₀ → ‖V h‖ ≤ N₁)
    (hFN : ∀ h, h ≠ 0 → |h| < δ₀ → ‖F h‖ ≤ Nf)
    (hPD : ∀ h, h ≠ 0 → |h| < δ₀ → ∀ x ∈ ball x₀ ρ, (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x).PosDef)
    (heq : ∀ h, h ≠ 0 → |h| < δ₀ → ∀ x ∈ ball x₀ ρ,
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h)) (u h) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F h) x)
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : ∀ x, Tendsto (fun h => u h x) (𝓝[≠] 0) (𝓝 (w x))) :
    ContDiffAt ℝ 2 w x₀ := by
  classical
  let K := 2 * ((m : ℝ) * m) * ‖OAI.Analysis.PDE.Schauder.poissonHolderOperator hm hα hα1 2‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨ε, hε, hεK⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / 2 by norm_num) K
  obtain ⟨r, hr, hrρ, δ, hδ, hb⟩ := exists_uniform_small_localized_family
    hα hα1 hε (show 0 < ρ / 4 by positivity) hM A 1 x₀ hA hAlim
  let d := min δ δ₀
  have hd : 0 < d := lt_min hδ hδ₀
  let t : ℕ → ℝ := fun k => (d / 2) * (1 / ((k : ℝ) + 1))
  have htpos (k) : 0 < t k := by dsimp only [t]; positivity
  have htne (k) : t k ≠ 0 := ne_of_gt (htpos k)
  have htsmall (k) : |t k| < d := by
    rw [abs_of_pos (htpos k)]
    have hone : 1 / ((k : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      simp only [one_mul]
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    have hh := mul_le_mul_of_nonneg_left hone (show 0 ≤ d / 2 by positivity)
    dsimp only [t]
    nlinarith only [hh, hd]
  have htδ (k) : |t k| < δ := (htsmall k).trans_le (min_le_left _ _)
  have htδ₀ (k) : |t k| < δ₀ := (htsmall k).trans_le (min_le_right _ _)
  have htlim : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall (fun k => ?_)⟩
    · simpa only [mul_zero] using (tendsto_const_nhds (x := d / 2)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · simpa only [mem_compl_iff, mem_singleton_iff] using htne k
  choose B hBval hBnorm hBs using fun k => hb (t k) (htδ k)
  let φ := fun y : EuclideanSpace ℝ (Fin m) => x₀ + r • y
  have hnear (y : EuclideanSpace ℝ (Fin m)) (hy : ‖y‖ ≤ 2) : φ y ∈ ball x₀ ρ := by
    change ‖x₀ + r • y - x₀‖ < ρ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left hy hr.le).trans_lt (by linarith only [hrρ, hρ])
  have hBhalf (k) : 2 * ((m : ℝ) * m * ‖B k‖) * ‖OAI.Analysis.PDE.Schauder.poissonHolderOperator hm hα hα1 2‖ ≤ 1 / 2 := by
    calc
      _ = K * ‖B k‖ := by dsimp only [K]; ring
      _ ≤ K * ε := mul_le_mul_of_nonneg_left (hBnorm k).le hK
      _ ≤ 1 / 2 := hεK.le
  have hBPD (k) (y : EuclideanSpace ℝ (Fin m)) : (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) y).PosDef := by
    rw [hBval k y]
    apply OAI.Analysis.PDE.Schauder.posDef_identity_cutoff _ (OAI.Analysis.PDE.Schauder.radialCutoff_nonneg 1 y) (OAI.Analysis.PDE.Schauder.radialCutoff_le_one 1 y)
    intro hy
    apply hPD (t k) (htne k) (htδ₀ k) _ (hnear y ?_)
    by_contra hh
    exact hy (OAI.Analysis.PDE.Schauder.radialCutoff_zero zero_lt_one (by linarith only [lt_of_not_ge hh]))
  let χ : EuclideanSpace ℝ (Fin m) → ℝ := OAI.Analysis.PDE.Schauder.radialCutoff (1 / 4)
  have hχ : ContDiff ℝ 3 χ := (OAI.Analysis.PDE.Schauder.contDiff_radialCutoff _).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hχc : HasCompactSupport χ := OAI.Analysis.PDE.Schauder.hasCompactSupport_radialCutoff (by norm_num)
  have hχnorm (y) (hy : y ∈ Function.support χ) : ‖y‖ ≤ 1 / 2 := by
    change χ y ≠ 0 at hy
    by_contra hh
    exact hy (OAI.Analysis.PDE.Schauder.radialCutoff_zero (show (0 : ℝ) < 1 / 4 by norm_num) (by linarith only [lt_of_not_ge hh]))
  have hχR : tsupport χ ⊆ closedBall 0 2 := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    simp only [mem_closedBall, dist_zero_right]
    linarith only [hχnorm y hy]
  let u' := fun k y => u (t k) (φ y)
  let U' := fun k => OAI.Analysis.PDE.Schauder.holderAffinePullback hα.le (U (t k)) x₀ r
  let V' := fun k => r • OAI.Analysis.PDE.Schauder.holderAffinePullback hα.le (V (t k)) x₀ r
  let F' := fun k => r ^ 2 • OAI.Analysis.PDE.Schauder.holderAffinePullback hα.le (F (t k)) x₀ r
  have hu' (k) : ContDiff ℝ 2 (u' k) :=
    (hu (t k) (htne k) (htδ₀ k)).comp (contDiff_const.add (contDiff_id.const_smul r))
  have hU' (k) (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (U' k) x = u' k x := hU (t k) (htne k) (htδ₀ k) (φ x)
  have hV' (k) (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (V' k) x = fderiv ℝ (u' k) x := by
    change r • OAI.Analysis.Normed.Function.Holder.HolderMap.value (V (t k)) (φ x) = _
    rw [hV (t k) (htne k) (htδ₀ k)]
    exact (fderiv_dilation _ ((hu (t k) (htne k) (htδ₀ k)).differentiable (by norm_num)) x₀ x r).symm
  have hUN' (k) : ‖U' k‖ ≤ (1 + |r| ^ α) * N₀ :=
    (norm_holderAffinePullback_le hα.le _ x₀ r).trans
      (mul_le_mul_of_nonneg_left (hUN (t k) (htne k) (htδ₀ k)) (by positivity))
  have hVN' (k) : ‖V' k‖ ≤ |r| * ((1 + |r| ^ α) * N₁) := by
    change ‖r • OAI.Analysis.PDE.Schauder.holderAffinePullback hα.le (V (t k)) x₀ r‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_holderAffinePullback_le hα.le _ x₀ r).trans
      (mul_le_mul_of_nonneg_left (hVN (t k) (htne k) (htδ₀ k)) (by positivity))) (abs_nonneg r)
  have hFN' (k) : ‖F' k‖ ≤ |r ^ 2| * ((1 + |r| ^ α) * Nf) := by
    change ‖r ^ 2 • OAI.Analysis.PDE.Schauder.holderAffinePullback hα.le (F (t k)) x₀ r‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_holderAffinePullback_le hα.le _ x₀ r).trans
      (mul_le_mul_of_nonneg_left (hFN (t k) (htne k) (htδ₀ k)) (by positivity))) (abs_nonneg _)
  have heq' (k) (y) (hy : y ∈ Function.support χ) :
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun z => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) z) (u' k) y = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F' k) y := by
    have hBid : 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) y = OAI.Analysis.Normed.Function.Holder.HolderMap.value (A (t k)) (φ y) := by
      rw [hBval k y, OAI.Analysis.PDE.Schauder.radialCutoff_one zero_lt_one (by linarith only [hχnorm y hy]), one_smul, sub_sub_cancel]
    calc
      _ = OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun z => OAI.Analysis.Normed.Function.Holder.HolderMap.value (A (t k)) (φ z)) (u' k) y := by
        exact congrArg (fun D : Matrix (Fin m) (Fin m) ℝ => ∑ i, ∑ j,
          D i j * fderiv ℝ (fderiv ℝ (u' k)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) hBid
      _ = r ^ 2 * OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A (t k))) (u (t k)) (φ y) :=
        OAI.Analysis.PDE.Schauder.nondivergence_dilate _ _ (hu (t k) (htne k) (htδ₀ k)) x₀ y r
      _ = r ^ 2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value (F (t k)) (φ y) := by
        rw [heq (t k) (htne k) (htδ₀ k) _ (hnear y (by linarith only [hχnorm y hy]))]
      _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F' k) y := rfl
  have hc := cutoff_limit_C2_of_uniform_equations hm hα hα1 u' hu' U' V' hU' hV' B F'
    hBs hBhalf hBPD (fun k => (hBnorm k).le) hFN' hUN' hVN' χ hχ hχc hχR heq'
    (fun y => w (φ y)) (fun y => (hw (φ y)).comp htlim)
  exact contDiffAt_of_dilated_cutoff w x₀ hr hc
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.EllipticLimit ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
local instance ellipticLimitMatrixMapNormedGroup (m : ℕ) :
    NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ)))
theorem elliptic_family_limit_C2 {m : ℕ} (hm : 3 ≤ m) {α ρ δ M : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (A : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hA : ∀ h, ‖A h‖ ≤ M) (x₀ : EuclideanSpace ℝ (Fin m))
    (A₀ : Matrix (Fin m) (Fin m) ℝ) (hA₀ : A₀.PosDef)
    (hAlim : Tendsto (fun h => OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x₀) (𝓝 0) (𝓝 A₀))
    (u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ∀ h, h ≠ 0 → |h| < δ → ContDiff ℝ 2 (u h))
    (U : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (F : ℝ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hU : ∀ h, h ≠ 0 → |h| < δ → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (U h) x = u h x)
    (hV : ∀ h, h ≠ 0 → |h| < δ → ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (V h) x = fderiv ℝ (u h) x)
    {N₀ N₁ Nf : ℝ} (hUN : ∀ h, h ≠ 0 → |h| < δ → ‖U h‖ ≤ N₀)
    (hVN : ∀ h, h ≠ 0 → |h| < δ → ‖V h‖ ≤ N₁)
    (hFN : ∀ h, h ≠ 0 → |h| < δ → ‖F h‖ ≤ Nf)
    (hPD : ∀ h, h ≠ 0 → |h| < δ → ∀ x ∈ ball x₀ ρ, (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x).PosDef)
    (heq : ∀ h, h ≠ 0 → |h| < δ → ∀ x ∈ ball x₀ ρ,
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h)) (u h) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F h) x)
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : ∀ x, Tendsto (fun h => u h x) (𝓝[≠] 0) (𝓝 (w x))) :
    ContDiffAt ℝ 2 w x₀ := by
  obtain ⟨L, P, Q, hP, hQ, hPQ, hQP, hQA⟩ := OAI.Analysis.PDE.Schauder.exists_normalization_matrices A₀ hA₀
  let φ := fun y : EuclideanSpace ℝ (Fin m) => x₀ + L y
  let ρ' := ρ / (‖L.toContinuousLinearMap‖ + 1)
  have hρ' : 0 < ρ' := div_pos hρ (by positivity)
  have hnear (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ ball 0 ρ') : φ y ∈ ball x₀ ρ := by
    have hy' : ‖y‖ < ρ' := by simpa only [mem_ball, dist_zero_right] using hy
    change ‖x₀ + L y - x₀‖ < ρ
    rw [add_sub_cancel_left]
    calc
      _ ≤ ‖L.toContinuousLinearMap‖ * ‖y‖ := L.toContinuousLinearMap.le_opNorm y
      _ ≤ (‖L.toContinuousLinearMap‖ + 1) * ‖y‖ := by nlinarith only [norm_nonneg y]
      _ < (‖L.toContinuousLinearMap‖ + 1) * ρ' := mul_lt_mul_of_pos_left hy' (by positivity)
      _ = ρ := by dsimp only [ρ']; field_simp
  let c := 1 + ‖L.toContinuousLinearMap‖ ^ α
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let T := OAI.Analysis.PDE.Schauder.matrixCongruenceCLM Q
  let J : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ _ _ _).flip L.toContinuousLinearMap
  let A' := fun h => OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM T (OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα.le (A h) x₀ L.toContinuousLinearMap)
  let U' := fun h => OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα.le (U h) x₀ L.toContinuousLinearMap
  let V' := fun h => OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM J (OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα.le (V h) x₀ L.toContinuousLinearMap)
  let F' := fun h => OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα.le (F h) x₀ L.toContinuousLinearMap
  let u' := fun h y => u h (φ y)
  have hA' (h) : ‖A' h‖ ≤ ‖T‖ * (c * M) := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le T _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg T)
    exact (norm_holderLinearAffinePullback_le hα.le _ x₀ _).trans
      (mul_le_mul_of_nonneg_left (hA h) hc)
  have hAlim' : Tendsto (fun h => OAI.Analysis.Normed.Function.Holder.HolderMap.value (A' h) 0) (𝓝 0) (𝓝 1) := by
    have ht := T.continuous.continuousAt.tendsto.comp hAlim
    have he (h) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (A' h) 0 = T (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) x₀) := by
      change T (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h) (x₀ + L 0)) = _
      rw [map_zero, add_zero]
    simp_rw [he]
    have hT : T A₀ = 1 := hQA
    simpa only [Function.comp_def, hT] using ht
  have hU' (h) (hh : h ≠ 0) (hd : |h| < δ) (y) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (U' h) y = u' h y :=
    hU h hh hd (φ y)
  have hV' (h) (hh : h ≠ 0) (hd : |h| < δ) (y) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (V' h) y = fderiv ℝ (u' h) y := by
    change (OAI.Analysis.Normed.Function.Holder.HolderMap.value (V h) (φ y)).comp L.toContinuousLinearMap = _
    rw [hV h hh hd]
    simpa only [φ, u'] using!
      (fderiv_linearAffine _ ((hu h hh hd).differentiable (by norm_num)) x₀ y L.toContinuousLinearMap).symm
  have hUN' (h) (hh : h ≠ 0) (hd : |h| < δ) : ‖U' h‖ ≤ c * N₀ :=
    (norm_holderLinearAffinePullback_le hα.le _ x₀ _).trans
      (mul_le_mul_of_nonneg_left (hUN h hh hd) hc)
  have hVN' (h) (hh : h ≠ 0) (hd : |h| < δ) : ‖V' h‖ ≤ ‖J‖ * (c * N₁) := by
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le J _).trans (mul_le_mul_of_nonneg_left
      ((norm_holderLinearAffinePullback_le hα.le _ x₀ _).trans
        (mul_le_mul_of_nonneg_left (hVN h hh hd) hc)) (norm_nonneg J))
  have hFN' (h) (hh : h ≠ 0) (hd : |h| < δ) : ‖F' h‖ ≤ c * Nf :=
    (norm_holderLinearAffinePullback_le hα.le _ x₀ _).trans
      (mul_le_mul_of_nonneg_left (hFN h hh hd) hc)
  have hPD' (h) (hh : h ≠ 0) (hd : |h| < δ) (y) (hy : y ∈ ball 0 ρ') :
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A' h) y).PosDef :=
    OAI.Analysis.PDE.Schauder.posDef_congruence_of_inverse P Q _ hPQ hQP (hPD h hh hd _ (hnear y hy))
  have heq' (h) (hh : h ≠ 0) (hd : |h| < δ) (y) (hy : y ∈ ball 0 ρ') :
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A' h)) (u' h) y = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F' h) y := by
    have ht := OAI.Analysis.PDE.Schauder.nondivergence_conjugated_affine (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h)) (u h) (hu h hh hd) P Q hPQ x₀ y
    have htransport : OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A' h)) (u' h) y =
        OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A h)) (u h) (φ y) := by
      simpa only [hP] using! ht
    rw [htransport]
    exact heq h hh hd _ (hnear y hy)
  have hreg := normalized_family_limit_C2 hm hα hα1 hρ' hδ
    (mul_nonneg (norm_nonneg T) (mul_nonneg hc hM)) A' hA' 0 hAlim'
    u' (fun h hh hd => (hu h hh hd).comp (contDiff_const.add L.contDiff))
    U' V' F' hU' hV' hUN' hVN' hFN' hPD' heq' (fun y => w (φ y)) (fun y => hw (φ y))
  exact contDiffAt_of_linearAffine w x₀ L hreg
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.DifferenceHolder ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Weak
theorem differenceQuotient_holder_bounds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ} (u : E → F) (hu : ContDiff ℝ 1 u)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x)
    (v : E) {h : ℝ} (hh : h ≠ 0) :
    (∀ x, ‖OAI.Analysis.PDE.Weak.differenceQuotient v h u x‖ ≤ ‖D‖ * ‖v‖) ∧
    (∀ x y, ‖OAI.Analysis.PDE.Weak.differenceQuotient v h u x - OAI.Analysis.PDE.Weak.differenceQuotient v h u y‖ ≤
      (‖D‖ * ‖v‖) * (dist x y) ^ α) := by
  have hc (x : E) : Continuous (fun t : ℝ => fderiv ℝ u (x + t • (h • v)) v) :=
    ((hu.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  constructor
  · intro x
    rw [OAI.Analysis.PDE.Weak.differenceQuotient_eq_integral u hu v x hh]
    have hb (t : ℝ) (_ : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖fderiv ℝ u (x + t • (h • v)) v‖ ≤ ‖D‖ * ‖v‖ := by
      rw [← hD]
      exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.value D _).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le D _) (norm_nonneg v))
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  · intro x y
    rw [OAI.Analysis.PDE.Weak.differenceQuotient_eq_integral u hu v x hh, OAI.Analysis.PDE.Weak.differenceQuotient_eq_integral u hu v y hh,
      ← intervalIntegral.integral_sub ((hc x).intervalIntegrable 0 1) ((hc y).intervalIntegrable 0 1)]
    have hb (t : ℝ) (_ : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖fderiv ℝ u (x + t • (h • v)) v - fderiv ℝ u (y + t • (h • v)) v‖ ≤
          (‖D‖ * ‖v‖) * (dist x y) ^ α := by
      rw [← hD, ← hD, ← sub_apply]
      have hdist : dist (x + t • (h • v)) (y + t • (h • v)) = dist x y := dist_add_right _ _ _
      calc
        _ ≤ ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value D (x + t • (h • v)) - OAI.Analysis.Normed.Function.Holder.HolderMap.value D (y + t • (h • v))‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * (dist x y) ^ α) * ‖v‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
          simpa only [hdist] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le D (x + t • (h • v)) (y + t • (h • v))
        _ = _ := by ring
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb
public def differenceHolder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ} (hα : 0 ≤ α) (u : E → F) (hu : ContDiff ℝ 1 u)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x)
    (v : E) {h : ℝ} (hh : h ≠ 0) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := by
  have hb := differenceQuotient_holder_bounds u hu D hD v hh
  have hc : Continuous (OAI.Analysis.PDE.Weak.differenceQuotient v h u) :=
    continuous_const.smul ((hu.continuous.comp (continuous_id.add continuous_const)).sub hu.continuous)
  let f : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (OAI.Analysis.PDE.Weak.differenceQuotient v h u) hc (‖D‖ * ‖v‖) hb.1
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα f hb.2
@[simp] theorem differenceHolder_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ} (hα : 0 ≤ α) (u : E → F) (hu : ContDiff ℝ 1 u)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x)
    (v : E) {h : ℝ} (hh : h ≠ 0) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (differenceHolder hα u hu D hD v hh) x = OAI.Analysis.PDE.Weak.differenceQuotient v h u x := rfl
theorem norm_differenceHolder_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ} (hα : 0 ≤ α) (u : E → F) (hu : ContDiff ℝ 1 u)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x)
    (v : E) {h : ℝ} (hh : h ≠ 0) :
    ‖differenceHolder hα u hu D hD v hh‖ ≤ ‖D‖ * ‖v‖ := by
  have hb := differenceQuotient_holder_bounds u hu D hD v hh
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity) _ hb.1 hb.2
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.DifferenceCalculus ===
section
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Weak
theorem contDiff_differenceQuotient {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (u : E → F) (hu : ContDiff ℝ n u) (v : E) (h : ℝ) :
    ContDiff ℝ n (OAI.Analysis.PDE.Weak.differenceQuotient v h u) :=
  ((hu.comp (contDiff_id.add contDiff_const)).sub hu).const_smul _
theorem fderiv_differenceQuotient {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (hu : Differentiable ℝ u) (v : E) (h : ℝ) (x : E) :
    fderiv ℝ (OAI.Analysis.PDE.Weak.differenceQuotient v h u) x = OAI.Analysis.PDE.Weak.differenceQuotient v h (fderiv ℝ u) x := by
  have hd : HasFDerivAt (fun y => u (y + h • v)) (fderiv ℝ u (x + h • v)) x :=
    (hasFDerivAt_comp_add_right (h • v)).mpr (hu (x + h • v)).hasFDerivAt
  exact ((hd.sub (hu x).hasFDerivAt).const_smul (h⁻¹)).fderiv
theorem second_fderiv_differenceQuotient {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (hu : ContDiff ℝ 2 u) (v : E) (h : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Weak.differenceQuotient v h u)) x =
      OAI.Analysis.PDE.Weak.differenceQuotient v h (fderiv ℝ (fderiv ℝ u)) x := by
  have he : fderiv ℝ (OAI.Analysis.PDE.Weak.differenceQuotient v h u) = OAI.Analysis.PDE.Weak.differenceQuotient v h (fderiv ℝ u) :=
    funext (fderiv_differenceQuotient u (hu.differentiable (by norm_num)) v h)
  rw [he]
  exact fderiv_differenceQuotient (fderiv ℝ u)
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) v h x
theorem tendsto_differenceQuotient {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (v x : E) (hu : DifferentiableAt ℝ u x) :
    Tendsto (fun h => OAI.Analysis.PDE.Weak.differenceQuotient v h u x) (𝓝[≠] 0) (𝓝 (fderiv ℝ u x v)) := by
  exact (hu.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.DifferenceEquation ===
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Weak
theorem bilinear_difference_identity {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : A →L[ℝ] B →L[ℝ] C) (I a₀ a₁ : A) (b₀ b₁ : B) (t : ℝ) :
    L (I - a₀) (t • (b₁ - b₀)) =
      t • (L (I - a₁) b₁ - L (I - a₀) b₀) + L (t • (a₁ - a₀)) b₁ := by
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_sub]
  abel
theorem nondivergence_differenceQuotient {m : ℕ}
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u f : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (v : EuclideanSpace ℝ (Fin m)) (h : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (hx : nondivergenceOperator (fun y => 1 - B y) u x = f x)
    (hx' : nondivergenceOperator (fun y => 1 - B y) u (x + h • v) = f (x + h • v)) :
    nondivergenceOperator (fun y => 1 - B y) (OAI.Analysis.PDE.Weak.differenceQuotient v h u) x =
      OAI.Analysis.PDE.Weak.differenceQuotient v h f x +
        matrixHessianFunctional (OAI.Analysis.PDE.Weak.differenceQuotient v h B x)
          (fderiv ℝ (fderiv ℝ u) (x + h • v)) := by
  change matrixHessianFunctional (1 - B x) (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Weak.differenceQuotient v h u)) x) = _
  rw [second_fderiv_differenceQuotient u hu v h x]
  have hid := bilinear_difference_identity (matrixHessianFunctionalCLM m) 1 (B x) (B (x + h • v))
    (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) (x + h • v)) (h⁻¹)
  change matrixHessianFunctional (1 - B x) (OAI.Analysis.PDE.Weak.differenceQuotient v h (fderiv ℝ (fderiv ℝ u)) x) =
    h⁻¹ • (nondivergenceOperator (fun y => 1 - B y) u (x + h • v) -
      nondivergenceOperator (fun y => 1 - B y) u x) +
      matrixHessianFunctional (OAI.Analysis.PDE.Weak.differenceQuotient v h B x) (fderiv ℝ (fderiv ℝ u) (x + h • v)) at hid
  rw [hx, hx'] at hid
  exact hid
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Schauder.DifferenceForcing ===
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Weak
local instance forcingFirstGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance forcingFirstSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance forcingHessianGroup (m : ℕ) : NormedAddCommGroup (EuclideanHessian m) := inferInstance
local instance forcingHessianSpace (m : ℕ) : NormedSpace ℝ (EuclideanHessian m) := inferInstance
local instance forcingFunctionalGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanHessian m →L[ℝ] ℝ) := inferInstance
local instance forcingFunctionalSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanHessian m →L[ℝ] ℝ) := inferInstance
local instance forcingMatrixGroup (m : ℕ) : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance forcingMatrixSpace (m : ℕ) : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance forcingMatrixDerivativeGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)) := inferInstance
local instance forcingMatrixDerivativeSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)) := inferInstance
public def holderTranslation {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ} (hα : 0 ≤ α)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (z : E) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α :=
  holderIsometricPullback hα (fun x => x + z) (Isometry.of_dist_eq (fun _ _ => dist_add_right _ _ _)) f
@[simp] theorem holderTranslation_value {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ} (hα : 0 ≤ α)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (z x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderTranslation hα f z) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x + z) := rfl
theorem norm_holderTranslation_le {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ} (hα : 0 ≤ α)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (z : E) : ‖holderTranslation hα f z‖ ≤ ‖f‖ :=
  norm_holderIsometricPullback_le _ _ _ _
public def differenceEquationForcing {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (B : EuclideanSpace ℝ (Fin m) → (Fin m → Fin m → ℝ)) (hB : ContDiff ℝ 1 B)
    (DB : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)) α)
    (hDB : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DB x = fderiv ℝ B x)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f)
    (Df : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hDf : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value Df x = fderiv ℝ f x)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m) α)
    (v : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : h ≠ 0) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  differenceHolder hα f hf Df hDf v hh +
    OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (matrixCoefficientField (differenceHolder hα B hB DB hDB v hh))
      (holderTranslation hα H (h • v))
theorem differenceEquationForcing_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (B : EuclideanSpace ℝ (Fin m) → (Fin m → Fin m → ℝ)) (hB : ContDiff ℝ 1 B)
    (DB : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)) α)
    (hDB : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DB x = fderiv ℝ B x)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f)
    (Df : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hDf : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value Df x = fderiv ℝ f x)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m) α)
    (v : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (differenceEquationForcing hα B hB DB hDB f hf Df hDf H v hh) x =
      OAI.Analysis.PDE.Weak.differenceQuotient v h f x +
        matrixHessianFunctional (OAI.Analysis.PDE.Weak.differenceQuotient v h B x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value H (x + h • v)) := rfl
theorem norm_matrix_forcing_of_bounds {m : ℕ} {α p q : ℝ} (hα : 0 ≤ α)
    (g : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ((Fin m → Fin m → ℝ)) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m) α)
    (z : EuclideanSpace ℝ (Fin m)) (hg : ‖g‖ ≤ p) (hb : ‖b‖ ≤ q) :
    ‖g + OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (matrixCoefficientField b) (holderTranslation hα H z)‖ ≤
      p + 2 * ((m : ℝ) * m) * q * ‖H‖ := by
  have hq : 0 ≤ q := (norm_nonneg b).trans hb
  have ha : ‖matrixCoefficientField b‖ ≤ ((m : ℝ) * m) * q :=
    (norm_matrixCoefficientField_le b).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have ht : ‖holderTranslation hα H z‖ ≤ ‖H‖ := norm_holderTranslation_le hα H z
  have hp : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (matrixCoefficientField b) (holderTranslation hα H z)‖ ≤
      2 * ‖matrixCoefficientField b‖ * ‖holderTranslation hα H z‖ :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα (matrixCoefficientField b) (holderTranslation hα H z)
  have hp' : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (matrixCoefficientField b) (holderTranslation hα H z)‖ ≤
      2 * ((m : ℝ) * m) * q * ‖H‖ := by
    apply hp.trans
    calc
      _ ≤ (2 * (((m : ℝ) * m) * q)) * ‖H‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) ht (norm_nonneg _) (by positivity)
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add hg hp')
theorem norm_differenceEquationForcing_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (B : EuclideanSpace ℝ (Fin m) → (Fin m → Fin m → ℝ)) (hB : ContDiff ℝ 1 B)
    (DB : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)) α)
    (hDB : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DB x = fderiv ℝ B x)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f)
    (Df : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hDf : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value Df x = fderiv ℝ f x)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m) α)
    (v : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : h ≠ 0) :
    ‖differenceEquationForcing hα B hB DB hDB f hf Df hDf H v hh‖ ≤
      (‖Df‖ + 2 * ((m : ℝ) * m) * ‖DB‖ * ‖H‖) * ‖v‖ := by
  have hg : ‖differenceHolder hα f hf Df hDf v hh‖ ≤ ‖Df‖ * ‖v‖ :=
    norm_differenceHolder_le hα f hf Df hDf v hh
  have hb : ‖differenceHolder hα B hB DB hDB v hh‖ ≤ ‖DB‖ * ‖v‖ :=
    norm_differenceHolder_le hα B hB DB hDB v hh
  have hbound := norm_matrix_forcing_of_bounds hα
    (differenceHolder hα f hf Df hDf v hh) (differenceHolder hα B hB DB hDB v hh) H (h • v)
    hg hb
  exact hbound.trans_eq (by ring)
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.LinearDirectional ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Weak
local instance linearDirectionalFirstGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance linearDirectionalFirstSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance linearDirectionalHessianGroup (m : ℕ) : NormedAddCommGroup (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
local instance linearDirectionalHessianSpace (m : ℕ) : NormedSpace ℝ (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
local instance linearDirectionalMatrixGroup (m : ℕ) : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
local instance linearDirectionalMatrixSpace (m : ℕ) : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
local instance linearDirectionalMatrixDGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
local instance linearDirectionalMatrixDSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
theorem linear_directional_C2At {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hA : ContDiff ℝ 1 (OAI.Analysis.Normed.Function.Holder.HolderMap.value A))
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) α)
    (hDA : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) x)
    (u f : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 1 f)
    (V D : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (OAI.Analysis.PDE.Schauder.EuclideanHessian m) α)
    (hV : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ f x)
    (hH : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) x)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    (hPDE : ∀ x ∈ Ω, OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = f x)
    (hPD : ∀ x ∈ Ω, (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef)
    (v x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ ∈ Ω) :
    ContDiffAt ℝ 2 (fun x => fderiv ℝ u x v) x₀ := by
  classical
  let B := fun x => (1 : Matrix (Fin m) (Fin m) ℝ) - OAI.Analysis.Normed.Function.Holder.HolderMap.value A x
  have hB : ContDiff ℝ 1 B := contDiff_const.sub hA
  have hDB (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (-DA) x = fderiv ℝ B x := by
    change -OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = _
    rw [hDA x]
    exact ((hA.differentiable one_ne_zero x).hasFDerivAt.const_sub 1).fderiv.symm
  have hBA (x) : (1 : Matrix (Fin m) (Fin m) ℝ) - B x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A x := sub_sub_cancel _ _
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  let ρ := R / 2
  let δ := R / (2 * (‖v‖ + 1))
  have hρ : 0 < ρ := half_pos hR
  have hδ : 0 < δ := div_pos hR (by positivity)
  have hinside (x) (hx : x ∈ ball x₀ ρ) : x ∈ Ω :=
    hRΩ (ball_subset_ball (by dsimp only [ρ]; linarith only [hR]) hx)
  have hshift (h : ℝ) (hh : |h| < δ) (x) (hx : x ∈ ball x₀ ρ) : x + h • v ∈ Ω := by
    apply hRΩ
    have hdist : dist x x₀ < R / 2 := hx
    have hb : |h| * (‖v‖ + 1) < R / 2 := by
      have ht := mul_lt_mul_of_pos_right hh (show 0 < ‖v‖ + 1 by positivity)
      have he : δ * (‖v‖ + 1) = R / 2 := by dsimp only [δ]; field_simp
      rwa [he] at ht
    change dist (x + h • v) x₀ < R
    calc
      _ ≤ dist (x + h • v) x + dist x x₀ := dist_triangle _ _ _
      _ = |h| * ‖v‖ + dist x x₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ < R := by nlinarith only [hb, hdist, abs_nonneg h]
  let Uₕ (h : ℝ) := if hh : h = 0 then (0 : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    else OAI.Analysis.PDE.Schauder.differenceHolder hα.le u (hu.of_le (by norm_num)) V hV v hh
  let Vₕ (h : ℝ) := if hh : h = 0 then (0 : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    else OAI.Analysis.PDE.Schauder.differenceHolder hα.le (fderiv ℝ u) (hu.fderiv_right (m := 1) (by norm_num)) H hH v hh
  let Fₕ (h : ℝ) := if hh : h = 0 then (0 : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    else OAI.Analysis.PDE.Schauder.differenceEquationForcing hα.le B hB (-DA) hDB f hf D hD H v hh
  have hUv (h) (hh : h ≠ 0) (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (Uₕ h) x = OAI.Analysis.PDE.Weak.differenceQuotient v h u x := by
    simp only [Uₕ, dif_neg hh, OAI.Analysis.PDE.Schauder.differenceHolder_value]
  have hVv (h) (hh : h ≠ 0) (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (Vₕ h) x = fderiv ℝ (OAI.Analysis.PDE.Weak.differenceQuotient v h u) x := by
    simp only [Vₕ, dif_neg hh, OAI.Analysis.PDE.Schauder.differenceHolder_value]
    exact (OAI.Analysis.PDE.Schauder.fderiv_differenceQuotient u (hu.differentiable (by norm_num)) v h x).symm
  apply elliptic_family_limit_C2 hm hα hα1 hρ hδ (norm_nonneg A) (fun _ => A)
    (fun _ => le_rfl) x₀ (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) (hPD x₀ hx₀) tendsto_const_nhds
    (fun h => OAI.Analysis.PDE.Weak.differenceQuotient v h u) (fun h _ _ => OAI.Analysis.PDE.Schauder.contDiff_differenceQuotient u hu v h)
    Uₕ Vₕ Fₕ (fun h hh _ => hUv h hh) (fun h hh _ => hVv h hh)
    (N₀ := ‖V‖ * ‖v‖) (N₁ := ‖H‖ * ‖v‖)
    (Nf := (‖D‖ + 2 * ((m : ℝ) * m) * ‖-DA‖ * ‖H‖) * ‖v‖)
  · intro h hh _
    simp only [Uₕ, dif_neg hh]
    exact OAI.Analysis.PDE.Schauder.norm_differenceHolder_le hα.le u _ V hV v hh
  · intro h hh _
    simp only [Vₕ, dif_neg hh]
    exact OAI.Analysis.PDE.Schauder.norm_differenceHolder_le hα.le (fderiv ℝ u) _ H hH v hh
  · intro h hh _
    simp only [Fₕ, dif_neg hh]
    exact OAI.Analysis.PDE.Schauder.norm_differenceEquationForcing_le hα.le B hB (-DA) hDB f hf D hD H v hh
  · intro h hh hd x hx
    exact hPD x (hinside x hx)
  · intro h hh hd x hx
    simp only [Fₕ, dif_neg hh]
    change OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (OAI.Analysis.PDE.Weak.differenceQuotient v h u) x =
      OAI.Analysis.PDE.Weak.differenceQuotient v h f x + OAI.Analysis.PDE.Schauder.matrixHessianFunctional (OAI.Analysis.PDE.Weak.differenceQuotient v h B x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value H (x + h • v))
    rw [hH]
    have he₀ := hPDE x (hinside x hx)
    have he₁ := hPDE (x + h • v) (hshift h hd x hx)
    simpa only [hBA] using OAI.Analysis.PDE.Schauder.nondivergence_differenceQuotient B u f hu v h x
      (by simpa only [hBA] using he₀) (by simpa only [hBA] using he₁)
  · intro x
    exact OAI.Analysis.PDE.Schauder.tendsto_differenceQuotient u v x (hu.differentiable (by norm_num) x)
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.LinearBootstrap ===
section
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
local instance linearBootstrapFirstGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance linearBootstrapFirstSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance linearBootstrapHessianGroup (m : ℕ) : NormedAddCommGroup (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
local instance linearBootstrapHessianSpace (m : ℕ) : NormedSpace ℝ (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
local instance linearBootstrapMatrixDGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
local instance linearBootstrapMatrixDSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
theorem linear_C3On {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hA : ContDiff ℝ 1 (OAI.Analysis.Normed.Function.Holder.HolderMap.value A))
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) α)
    (hDA : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) x)
    (u f : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 1 f)
    (V D : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (OAI.Analysis.PDE.Schauder.EuclideanHessian m) α)
    (hV : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ f x)
    (hH : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) x)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω)
    (hPDE : ∀ x ∈ Ω, OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = f x)
    (hPD : ∀ x ∈ Ω, (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef) : ContDiffOn ℝ 3 u Ω := by
  change ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) u Ω
  apply contDiffOn_succ_of_fderiv_apply (hu.differentiable (by norm_num)).differentiableOn
    (by intro he; norm_num at he)
  intro v
  have hh : ContDiffOn ℝ 2 (fun x => fderiv ℝ u x v) Ω := by
    intro x hx
    exact (linear_directional_C2At hm hα hα1 A hA DA hDA u f hu hf V D H hV hD hH
      hΩ hPDE hPD v x hx).contDiffWithinAt
  apply hh.congr
  intro x hx
  rw [fderivWithin_of_isOpen hΩ hx]
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.LocalLinear ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder
public def HasLocalHolderBound {X F : Type*} [NormedAddCommGroup X] [NormedAddCommGroup F]
    (α : ℝ) (f : X → F) (x₀ : X) : Prop :=
  ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
    ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α
theorem localHolderBound_of_C1At
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀) {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) : HasLocalHolderBound α f x₀ := by
  obtain ⟨H, heq⟩ := exists_C1_holder_germ f x₀ hf hα hα1
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp heq
  refine ⟨r, hr, ‖H‖ + 1, by positivity, ?_⟩
  intro x hx y hy
  rw [← hh hx, ← hh hy]
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le H x y).trans
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
local instance localLinearFirstGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance localLinearFirstSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
local instance localLinearHessianGroup (m : ℕ) : NormedAddCommGroup (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
local instance localLinearHessianSpace (m : ℕ) : NormedSpace ℝ (OAI.Analysis.PDE.Schauder.EuclideanHessian m) := inferInstance
local instance localLinearMatrixDGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
local instance localLinearMatrixDSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)))
theorem linear_C3At_of_local_holder {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u f : EuclideanSpace ℝ (Fin m) → ℝ) (x₀ : EuclideanSpace ℝ (Fin m))
    (hA : ContDiffAt ℝ 1 A x₀) (hu : ContDiffAt ℝ 2 u x₀) (hf : ContDiffAt ℝ 1 f x₀)
    (hDA : HasLocalHolderBound α (fderiv ℝ A) x₀)
    (hHu : HasLocalHolderBound α (fderiv ℝ (fderiv ℝ u)) x₀)
    (hDf : HasLocalHolderBound α (fderiv ℝ f) x₀)
    (hPD : ∀ᶠ x in 𝓝 x₀, (A x).PosDef)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.PDE.Schauder.nondivergenceOperator A u x = f x) :
    ContDiffAt ℝ 3 u x₀ := by
  obtain ⟨rA, hrA, CA, hCA, hhA⟩ := hDA
  obtain ⟨ru, hru, Cu, hCu, hhu⟩ := hHu
  obtain ⟨rf, hrf, Cf, hCf, hhf⟩ := hDf
  obtain ⟨gA, hgA, _, heA, VA, DA, hVA, hDVA⟩ :=
    exists_C1_holder_extension A x₀ hA hrA hα.le hα1.le hCA.le hhA
  obtain ⟨gu, hgu, _, heu, Vu, Hu, hVu, hHu⟩ :=
    exists_C2_holder_extension u x₀ hu hru hα.le hα1.le hCu.le hhu
  obtain ⟨gf, hgf, _, hef, Vf, Df, hVf, hDf⟩ :=
    exists_C1_holder_extension f x₀ hf hrf hα.le hα1.le hCf.le hhf
  have hVAfun : (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.value VA x) = gA := funext hVA
  have hVAc : ContDiff ℝ 1 (OAI.Analysis.Normed.Function.Holder.HolderMap.value VA) := by
    change ContDiff ℝ 1 (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.value VA x)
    rw [hVAfun]
    exact hgA
  have hDAc (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap.value VA) x := by
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.HolderMap.value VA y) x
    rw [hVAfun]
    exact hDVA x
  have hevent : ∀ᶠ x in 𝓝 x₀, gA x = A x ∧ gf x = f x ∧
      fderiv ℝ (fderiv ℝ gu) x = fderiv ℝ (fderiv ℝ u) x ∧
      (A x).PosDef ∧ OAI.Analysis.PDE.Schauder.nondivergenceOperator A u x = f x := by
    filter_upwards [heA, hef, (heu.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ), hPD, hPDE]
      with x ha hf hu hp hq
    exact ⟨ha, hf, hu, hp, hq⟩
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp hevent
  have hp (x) (hx : x ∈ ball x₀ r) : (OAI.Analysis.Normed.Function.Holder.HolderMap.value VA x).PosDef := by
    rw [hVA x, (hh hx).1]
    exact (hh hx).2.2.2.1
  have hq (x) (hx : x ∈ ball x₀ r) : OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value VA) gu x = gf x := by
    unfold OAI.Analysis.PDE.Schauder.nondivergenceOperator
    rw [hVA x, (hh hx).1, (hh hx).2.2.1, (hh hx).2.1]
    exact (hh hx).2.2.2.2
  have hc := linear_C3On hm hα hα1 VA hVAc DA hDAc gu gf hgu hgf
    Vu Df Hu hVu hDf hHu isOpen_ball hq hp
  exact ((hc x₀ (mem_ball_self hr)).contDiffAt (ball_mem_nhds x₀ hr)).congr_of_eventuallyEq heu.symm
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.LocalTransport ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
theorem HasLocalHolderBound.congr {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {α : ℝ} {f g : E → F} {x₀ : E}
    (hf : HasLocalHolderBound α f x₀) (hfg : f =ᶠ[𝓝 x₀] g) :
    HasLocalHolderBound α g x₀ := by
  obtain ⟨r, hr, C, hC, hh⟩ := hf
  obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff.mp hfg
  refine ⟨min r s, lt_min hr hs, C, hC, ?_⟩
  intro x hx y hy
  have hx' := mem_ball.mp hx
  have hy' := mem_ball.mp hy
  rw [← he (lt_of_lt_of_le hx' (min_le_right _ _)),
    ← he (lt_of_lt_of_le hy' (min_le_right _ _))]
  exact hh x (lt_of_lt_of_le hx' (min_le_left _ _)) y
    (lt_of_lt_of_le hy' (min_le_left _ _))
theorem HasLocalHolderBound.comp_isometry {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    {α : ℝ} {f : F → G} (L : E ≃ₗᵢ[ℝ] F) (x₀ : E)
    (hf : HasLocalHolderBound α f (L x₀)) :
    HasLocalHolderBound α (f ∘ L) x₀ := by
  obtain ⟨r, hr, C, hC, hh⟩ := hf
  refine ⟨r, hr, C, hC, ?_⟩
  intro x hx y hy
  have h := hh (L x) (by simpa only [mem_ball, L.dist_map] using hx)
    (L y) (by simpa only [mem_ball, L.dist_map] using hy)
  simpa only [Function.comp_apply, ← dist_eq_norm, L.dist_map] using h
theorem HasLocalHolderBound.map_clm {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : ℝ} {f : E → F} {x₀ : E} (hf : HasLocalHolderBound α f x₀)
    (L : F →L[ℝ] G) : HasLocalHolderBound α (L ∘ f) x₀ := by
  obtain ⟨r, hr, C, hC, hh⟩ := hf
  refine ⟨r, hr, (‖L‖ + 1) * C, mul_pos (by positivity) hC, ?_⟩
  intro x hx y hy
  change ‖L (f x) - L (f y)‖ ≤ _
  rw [← map_sub]
  calc
    ‖L (f x - f y)‖ ≤ ‖L‖ * ‖f x - f y‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * ‖x - y‖ ^ α) := mul_le_mul_of_nonneg_left (hh x hx y hy) (norm_nonneg _)
    _ ≤ (‖L‖ + 1) * C * ‖x - y‖ ^ α := by
      have : 0 ≤ C * ‖x - y‖ ^ α := mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)
      nlinarith
theorem localHolderBound_fderiv_linear_composition {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {α : ℝ} (L : E ≃ₗᵢ[ℝ] F) (P : G →L[ℝ] H) (f : F → G)
    (hf : ContDiff ℝ 1 f) (x₀ : E)
    (hDf : HasLocalHolderBound α (fderiv ℝ f) (L x₀)) :
    HasLocalHolderBound α (fderiv ℝ (P ∘ f ∘ L)) x₀ := by
  let J : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] H) :=
    (ContinuousLinearMap.compL ℝ E G H P).comp
      ((ContinuousLinearMap.compL ℝ E F G).flip L.toContinuousLinearEquiv.toContinuousLinearMap)
  apply ((hDf.comp_isometry L x₀).map_clm J).congr
  filter_upwards [] with x
  change P.comp ((fderiv ℝ f (L x)).comp L.toContinuousLinearEquiv.toContinuousLinearMap) = _
  exact ((P.hasFDerivAt.comp x ((hf.differentiable one_ne_zero (L x)).hasFDerivAt.comp x
    L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)).fderiv).symm
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.IndexedLinear ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet
local instance indexedLinearFirstGroup (I : Type*) [Fintype I] :
    NormedAddCommGroup (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance indexedLinearFirstSpace (I : Type*) [Fintype I] :
    NormedSpace ℝ (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance indexedLinearSecondGroup (I : Type*) [Fintype I] :
    NormedAddCommGroup (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance indexedLinearSecondSpace (I : Type*) [Fintype I] :
    NormedSpace ℝ (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
local instance indexedLinearMatrixDGroup (I : Type*) [Fintype I] :
    NormedAddCommGroup (EuclideanSpace ℝ I →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ I →L[ℝ] (I → I → ℝ)))
local instance indexedLinearMatrixDSpace (I : Type*) [Fintype I] :
    NormedSpace ℝ (EuclideanSpace ℝ I →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ I →L[ℝ] (I → I → ℝ)))
theorem indexed_linear_C3At {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (e : I ≃ Fin m) (hm : 3 ≤ m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u f : EuclideanSpace ℝ I → ℝ)
    (x₀ : EuclideanSpace ℝ I) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 2 u)
    (hf : ContDiff ℝ 1 f)
    (hDA : HasLocalHolderBound α (fderiv ℝ A) x₀)
    (hHu : HasLocalHolderBound α (fderiv ℝ (fderiv ℝ u)) x₀)
    (hDf : HasLocalHolderBound α (fderiv ℝ f) x₀)
    (hPD : ∀ᶠ x in 𝓝 x₀, (A x).PosDef)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator A u x = f x) :
    ContDiffAt ℝ 3 u x₀ := by
  let L := OAI.Analysis.PDE.Dirichlet.coordinateReindex e.symm
  let P := OAI.Analysis.PDE.Dirichlet.coordinateReindex e
  let y₀ := P x₀
  have hLx : L y₀ = x₀ := OAI.Analysis.PDE.Dirichlet.coordinateReindex_symm_apply e x₀
  let B := fun y => OAI.Analysis.PDE.Dirichlet.matrixReindexCLM e.symm (A (L y))
  let v := u ∘ L
  let g := f ∘ L
  have hB : ContDiff ℝ 1 B := (OAI.Analysis.PDE.Dirichlet.matrixReindexCLM e.symm).contDiff.comp (hA.comp L.contDiff)
  have hv : ContDiff ℝ 2 v := hu.comp L.contDiff
  have hg : ContDiff ℝ 1 g := hf.comp L.contDiff
  have hDB : HasLocalHolderBound α (fderiv ℝ B) y₀ := by
    exact localHolderBound_fderiv_linear_composition L (OAI.Analysis.PDE.Dirichlet.matrixReindexCLM e.symm) A hA y₀
      (hLx ▸ hDA)
  have hDg : HasLocalHolderBound α (fderiv ℝ g) y₀ := by
    exact localHolderBound_fderiv_linear_composition L (ContinuousLinearMap.id ℝ ℝ) f hf y₀
      (hLx ▸ hDf)
  have hHv : HasLocalHolderBound α (fderiv ℝ (fderiv ℝ v)) y₀ := by
    obtain ⟨r, hr, C, hC, hh⟩ := hHu
    refine ⟨r, hr, C, hC, ?_⟩
    intro x hx y hy
    have hx' : L x ∈ ball x₀ r := by simpa only [mem_ball, ← hLx, L.dist_map] using hx
    have hy' : L y ∈ ball x₀ r := by simpa only [mem_ball, ← hLx, L.dist_map] using hy
    have hb := OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback L
      (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y)
      (fderiv ℝ (fderiv ℝ u) (L x) - fderiv ℝ (fderiv ℝ u) (L y)) (by
        intro a b
        simp only [sub_apply]
        apply congrArg₂ (· - ·)
        · exact OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between u hu L.toContinuousLinearEquiv.toContinuousLinearMap x a b
        · exact OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between u hu L.toContinuousLinearEquiv.toContinuousLinearMap y a b)
    apply hb.trans
    simpa only [← dist_eq_norm, L.dist_map] using hh (L x) hx' (L y) hy'
  have ht : Tendsto L (𝓝 y₀) (𝓝 x₀) := by simpa only [hLx] using L.continuous.tendsto y₀
  have hBP : ∀ᶠ y in 𝓝 y₀, (B y).PosDef := by
    filter_upwards [ht.eventually hPD] with y hy
    exact OAI.Analysis.PDE.Dirichlet.matrixReindex_posDef e.symm hy
  have hBeq : ∀ᶠ y in 𝓝 y₀, OAI.Analysis.PDE.Schauder.nondivergenceOperator B v y = g y := by
    filter_upwards [ht.eventually hPDE] with y hy
    exact (OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator_reindex e.symm A u hu y).trans hy
  have hc := linear_C3At_of_local_holder hm hα hα1 B v g y₀
    hB.contDiffAt hv.contDiffAt hg.contDiffAt hDB hHv hDg hBP hBeq
  have hvP : v ∘ P = u := by
    funext x
    exact congrArg u (OAI.Analysis.PDE.Dirichlet.coordinateReindex_symm_apply e x)
  have hh := hc.comp x₀ P.contDiff.contDiffAt
  rwa [hvP] at hh
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.Fourth ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green
local instance fourthFirstGroup (n : ℕ) : NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance fourthFirstSpace (n : ℕ) : NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance fourthSecondGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance fourthSecondSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ℝ) := inferInstance
local instance fourthMatrixDGroup (n : ℕ) :
    NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
local instance fourthMatrixDSpace (n : ℕ) :
    NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
theorem moore_directional_C3At {n : ℕ} (hn : 3 ≤ n * 4) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 3 f) (v x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ᶠ x in 𝓝 x₀, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ContDiffAt ℝ 3 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x₀ := by
  obtain ⟨g, hg, hge, A, DA, hA, hDA⟩ := exists_moore_coefficient_jet hn hα hα1 u f hu
    (hf.of_le (by norm_num)) x₀ hPDE hPD
  have hw : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) v
  have hd : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hf (by norm_num) v
  have hDg : HasLocalHolderBound α (fderiv ℝ g) x₀ := by
    let : NormedAddCommGroup (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
      coefficientJetMatrixDGroup n
    let : NormedSpace ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
      coefficientJetMatrixDSpace n
    refine ⟨1, by norm_num, ‖DA‖ + 1, by positivity, ?_⟩
    intro x _ y _
    rw [← hDA x, ← hDA y]
    have hb : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x - OAI.Analysis.Normed.Function.Holder.HolderMap.value DA y‖ ≤ ‖DA‖ * dist x y ^ α := by
      simpa only using! (@OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
        (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ)
        inferInstance (coefficientJetMatrixDGroup n) (coefficientJetMatrixDSpace n) α DA x y)
    apply hb.trans
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  have hHw : HasLocalHolderBound α (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v))) x₀ :=
    moore_directional_hessian_holder hn hα hα1 u f hu (hf.of_le (by norm_num)) v x₀ hPDE hPD
  have hDd : HasLocalHolderBound α (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v)) x₀ :=
    localHolderBound_of_C1At (hd.fderiv_right (m := 1) (by norm_num)).contDiffAt hα.le hα1.le
  have hAP : ∀ᶠ x in 𝓝 x₀, (g x).PosDef := by
    filter_upwards [hge, hPD] with x hx hy
    rw [hx]
    exact OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_posDef _ hy
  have heq : (fun x => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) =ᶠ[𝓝 x₀] f := hPDE
  have hEq : ∀ᶠ x in 𝓝 x₀,
      OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator g (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x = OAI.Analysis.PDE.Dirichlet.directionalDerivative f v x := by
    filter_upwards [hge, heq.eventuallyEq_nhds] with x hx hy
    change (∑ i, ∑ j, g x i j * _) = _
    rw [hx]
    change OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator (fun x => OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x))
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x = _
    rw [OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_linearization_at _ hw.contDiffAt]
    exact OAI.Analysis.PDE.Dirichlet.mooreLinearization_directional_eq hu v (hf.differentiable (by norm_num) x) hy
  exact indexed_linear_C3At finProdFinEquiv hn hα hα1 g (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)
    (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) x₀ hg hw (hd.of_le (by norm_num)) hDg hHw hDd hAP hEq
theorem moore_C4On_of_C3 {n : ℕ} (hn : 3 ≤ n * 4)
    (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 3 f)
    {Ω : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hPDE : ∀ x ∈ Ω, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ x ∈ Ω, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ContDiffOn ℝ 4 u Ω := by
  change ContDiffOn ℝ ((3 : WithTop ℕ∞) + 1) u Ω
  apply contDiffOn_succ_of_fderiv_apply (hu.differentiable (by norm_num)).differentiableOn
    (by intro he; norm_num at he)
  intro v
  have hh : ContDiffOn ℝ 3 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) Ω := by
    intro x hx
    apply (moore_directional_C3At hn (α := 1 / 2) (by norm_num) (by norm_num)
      u f hu hf v x ?_ ?_).contDiffWithinAt
    · filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hPDE y hy
    · filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hPD y hy
  apply hh.congr
  intro x hx
  rw [fderivWithin_of_isOpen hΩ hx]
  rfl
theorem moore_C4At_of_C3At {n : ℕ} (hn : 3 ≤ n * 4)
    (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hu : ContDiffAt ℝ 3 u x₀) (hf : ContDiffAt ℝ 3 f x₀)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ᶠ x in 𝓝 x₀, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ContDiffAt ℝ 4 u x₀ := by
  obtain ⟨g, hg, hgu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hu
  obtain ⟨d, hd, hdf⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  have hHg : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x = OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x := by
    filter_upwards [hgu.eventuallyEq_nhds] with x hx
    exact OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hx
  have hp : ∀ᶠ x in 𝓝 x₀, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) = d x ∧
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef := by
    filter_upwards [hHg, hdf, hPDE, hPD] with x hx hy hz hw
    rw [hx, hy]
    exact ⟨hz, hw⟩
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp hp
  have hc := moore_C4On_of_C3 hn g d hg hd isOpen_ball
    (fun x hx => (hh hx).1) (fun x hx => (hh hx).2)
  exact ((hc x₀ (mem_ball_self hr)).contDiffAt (ball_mem_nhds x₀ hr)).congr_of_eventuallyEq hgu.symm
theorem moore_C4On_of_C3On {n : ℕ} (hn : 3 ≤ n * 4)
    (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) {Ω : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 3 u Ω) (hf : ContDiffOn ℝ 3 f Ω)
    (hPDE : ∀ x ∈ Ω, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ x ∈ Ω, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ContDiffOn ℝ 4 u Ω := by
  intro x hx
  apply (moore_C4At_of_C3At hn u f x ((hu x hx).contDiffAt (hΩ.mem_nhds hx))
    ((hf x hx).contDiffAt (hΩ.mem_nhds hx)) ?_ ?_).contDiffWithinAt
  · filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hPDE y hy
  · filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hPD y hy
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.Equation ===
section
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green
local instance fourthEquationFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthEquationFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthEquationSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthEquationSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
private theorem directional_sum {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] (a : I → E → ℝ) (v x : E)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) :
    directionalDerivative (fun y => ∑ i, a i y) v x =
      ∑ i, directionalDerivative (a i) v x := by
  unfold directionalDerivative
  have he : (fun y => ∑ i, a i y) = ∑ i, a i := by
    funext y
    simp only [Finset.sum_apply]
  rw [he]
  simpa only [Finset.sum_apply, sum_apply] using
    congrArg (fun L : E →L[ℝ] ℝ => L v) (fderiv_sum (u := Finset.univ) (fun i _ => ha i))
private theorem directional_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E → ℝ) (v x : E) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    directionalDerivative (fun y => a y * b y) v x =
      a x * directionalDerivative b v x + directionalDerivative a v x * b x := by
  unfold directionalDerivative
  change (fderiv ℝ (a * b) x) v = _
  rw [fderiv_mul ha hb]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring
theorem indexedNondivergence_directional {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) (v x : EuclideanSpace ℝ I) :
    directionalDerivative (indexedNondivergenceOperator A u) v x =
      indexedNondivergenceOperator A (directionalDerivative u v) x +
      indexedNondivergenceOperator
        (fun y i j => directionalDerivative (fun z => A z i j) v y) u x := by
  have hentry (i j : I) : ContDiff ℝ 1 (fun y => A y i j) :=
    (contDiff_pi.mp (contDiff_pi.mp hA i)) j
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hh (i j : I) : ContDiff ℝ 1 (fun y => fderiv ℝ (fderiv ℝ u) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    (hH.clm_apply contDiff_const).clm_apply contDiff_const
  unfold indexedNondivergenceOperator
  rw [directional_sum _ v x (fun i =>
    (ContDiff.sum (fun j _ => (hentry i j).mul (hh i j))).differentiable one_ne_zero x)]
  simp_rw [directional_sum _ v x (fun j =>
    ((hentry _ j).mul (hh _ j)).differentiable one_ne_zero x)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [directional_mul _ _ v x ((hentry i j).differentiable one_ne_zero x)
    ((hh i j).differentiable one_ne_zero x)]
  congr 1
  congr 1
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x v = _
  rw [OAI.Analysis.Calculus.Quaternion.fderiv_second_apply hu.contDiffAt,
    OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu]
public def mooreSecondForcing {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (v w : CoordinateSpace n 4) (x : CoordinateSpace n 4) : ℝ :=
  directionalDerivative (directionalDerivative f v) w x -
    indexedNondivergenceOperator
      (fun y i j => directionalDerivative
        (fun z => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z) i j) w y)
      (directionalDerivative u v) x
theorem moore_second_directional_equation {n : ℕ}
    (u f : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 4 u) (hf : ContDiff ℝ 2 f)
    (v w x : CoordinateSpace n 4)
    (hPDE : ∀ᶠ y in 𝓝 x, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y) = f y) :
    indexedNondivergenceOperator
      (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (directionalDerivative (directionalDerivative u v) w) x =
        mooreSecondForcing u f v w x := by
  let A := fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)
  have hA : ContDiff ℝ 1 A :=
    (contDiff_mooreRealMatrix n 1).comp
      (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots (hu.of_le (by norm_num)))
  have hv : ContDiff ℝ 3 (directionalDerivative u v) :=
    contDiff_directionalDerivative hu (by norm_num) v
  have heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f := hPDE
  have hfirst : indexedNondivergenceOperator A (directionalDerivative u v)
      =ᶠ[𝓝 x] directionalDerivative f v := by
    filter_upwards [heq.eventuallyEq_nhds] with y hy
    rw [mooreRealMatrix_linearization_at _ (hv.of_le (by norm_num)).contDiffAt]
    exact mooreLinearization_directional_eq (hu.of_le (by norm_num)) v
      (hf.differentiable (by norm_num) y) hy
  have hdiff := congrArg (fun L : CoordinateSpace n 4 →L[ℝ] ℝ => L w)
    (hfirst.fderiv_eq (𝕜 := ℝ))
  change directionalDerivative (indexedNondivergenceOperator A (directionalDerivative u v)) w x =
    directionalDerivative (directionalDerivative f v) w x at hdiff
  rw [indexedNondivergence_directional A (directionalDerivative u v) hA hv w x] at hdiff
  exact eq_sub_of_add_eq hdiff
theorem contDiff_mooreSecondForcing {n : ℕ}
    (u f : CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 4 u) (hf : ContDiff ℝ 3 f)
    (v w : CoordinateSpace n 4) : ContDiff ℝ 1 (mooreSecondForcing u f v w) := by
  have hA : ContDiff ℝ 2 (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) :=
    (contDiff_mooreRealMatrix n 2).comp (contDiff_quaternionHessian_two OAI.Analysis.Calculus.Quaternion.fourSlots hu)
  have hv : ContDiff ℝ 3 (directionalDerivative u v) :=
    contDiff_directionalDerivative hu (by norm_num) v
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (directionalDerivative u v))) :=
    (hv.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hfv : ContDiff ℝ 2 (directionalDerivative f v) :=
    contDiff_directionalDerivative hf (by norm_num) v
  apply (contDiff_directionalDerivative hfv (by norm_num) w).sub
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_directionalDerivative
    (contDiff_pi.mp (contDiff_pi.mp hA i) j) (by norm_num) w).mul
      ((hH.clm_apply contDiff_const).clm_apply contDiff_const)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.FieldEquation ===
section
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green
local instance fourthFieldFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthFieldFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthFieldSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthFieldSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
section Indexed
variable {I : Type*} [Fintype I] [DecidableEq I]
public def indexedFieldCorrection (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  ∑ i : I, ∑ j : I, A x i j *
    (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (fderiv ℝ T x (EuclideanSpace.single j 1)) +
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1)
        (fderiv ℝ T x (EuclideanSpace.single i 1)) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))
theorem indexed_field_correction (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : EuclideanSpace ℝ I) :
    indexedNondivergenceOperator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) x =
      indexedNondivergenceOperator A (directionalDerivative u (T x)) x +
        indexedFieldCorrection A u T x := by
  unfold indexedNondivergenceOperator indexedFieldCorrection
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT, hessian_directionalDerivative hu]
  ring
public def indexedFieldCommutator (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (x : EuclideanSpace ℝ I) : ℝ :=
  indexedFieldCorrection A u T x -
    indexedNondivergenceOperator (fun y i j => OAI.Analysis.PDE.Elliptic.fieldDerivative (fun z => A z i j) T y) u x
theorem indexed_field_equation (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (u f : EuclideanSpace ℝ I → ℝ) (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T)
    (x : EuclideanSpace ℝ I) (heq : indexedNondivergenceOperator A u =ᶠ[𝓝 x] f) :
    indexedNondivergenceOperator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) x =
      OAI.Analysis.PDE.Elliptic.fieldDerivative f T x + indexedFieldCommutator A u T x := by
  have hd := congrArg (fun L : EuclideanSpace ℝ I →L[ℝ] ℝ => L (T x))
    (heq.fderiv_eq (𝕜 := ℝ))
  change directionalDerivative (indexedNondivergenceOperator A u) (T x) x = _ at hd
  rw [indexedNondivergence_directional A u hA hu] at hd
  have hc := indexed_field_correction A u T hu hT x
  have ht : indexedNondivergenceOperator
      (fun y i j => directionalDerivative (fun z => A z i j) (T x) y) u x =
      indexedNondivergenceOperator
        (fun y i j => OAI.Analysis.PDE.Elliptic.fieldDerivative (fun z => A z i j) T y) u x := rfl
  rw [ht] at hd
  unfold indexedFieldCommutator
  change _ = OAI.Analysis.PDE.Elliptic.fieldDerivative f T x at hd
  linarith
theorem contDiff_indexedFieldCorrection {k : WithTop ℕ∞}
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (hA : ContDiff ℝ k A)
    (hDu : ContDiff ℝ k (fderiv ℝ u)) (hHu : ContDiff ℝ k (fderiv ℝ (fderiv ℝ u)))
    (hDT : ContDiff ℝ k (fderiv ℝ T)) (hHT : ContDiff ℝ k (fderiv ℝ (fderiv ℝ T))) :
    ContDiff ℝ k (indexedFieldCorrection A u T) := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp hA i) j).mul
    (((hHu.clm_apply contDiff_const).clm_apply (hDT.clm_apply contDiff_const)).add
      ((hHu.clm_apply contDiff_const).clm_apply (hDT.clm_apply contDiff_const)) |>.add
        (hDu.clm_apply ((hHT.clm_apply contDiff_const).clm_apply contDiff_const)))
theorem contDiff_indexedFieldCommutator
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (T : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (hA : ContDiff ℝ 2 A)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 3 T) :
    ContDiff ℝ 1 (indexedFieldCommutator A u T) := by
  have hDu : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hHu : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hDu.fderiv_right (by norm_num)
  have hDT : ContDiff ℝ 2 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  have hHT : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ T)) := hDT.fderiv_right (by norm_num)
  apply (contDiff_indexedFieldCorrection A u T (hA.of_le (by norm_num))
    (hDu.of_le (by norm_num)) hHu (hDT.of_le (by norm_num)) hHT).sub
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative (contDiff_pi.mp (contDiff_pi.mp hA i) j)
    (hT.of_le (by norm_num)) (by norm_num)).mul
      ((hHu.clm_apply contDiff_const).clm_apply contDiff_const)
end Indexed
public def mooreFirstFieldForcing {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T : CoordinateSpace n 4 → CoordinateSpace n 4) (x : CoordinateSpace n 4) : ℝ :=
  OAI.Analysis.PDE.Elliptic.fieldDerivative f T x +
    indexedFieldCorrection (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) u T x
theorem moore_first_field_equation {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T)
    (x : CoordinateSpace n 4) (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    indexedNondivergenceOperator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) x = mooreFirstFieldForcing u f T x := by
  rw [indexed_field_correction _ u T hu hT x]
  unfold mooreFirstFieldForcing
  congr 1
  rw [mooreRealMatrix_linearization_at _
    (contDiff_directionalDerivative hu (m := 2) (by norm_num) (T x)).contDiffAt]
  exact mooreLinearization_directional_eq hu (T x) hf heq
public def mooreSecondFieldForcing {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4) (x : CoordinateSpace n 4) : ℝ :=
  OAI.Analysis.PDE.Elliptic.fieldDerivative (mooreFirstFieldForcing u f T) S x +
    indexedFieldCommutator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x
theorem moore_second_field_equation {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hf : ContDiff ℝ 1 f) (x : CoordinateSpace n 4)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    indexedNondivergenceOperator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S) x = mooreSecondFieldForcing u f T S x := by
  apply indexed_field_equation
    (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) (OAI.Analysis.PDE.Elliptic.fieldDerivative u T)
    (mooreFirstFieldForcing u f T) S
    ((contDiff_mooreRealMatrix n 1).comp
      (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots (hu.of_le (by norm_num))))
    (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hu hT (by norm_num)) hS x
  filter_upwards [heq.eventuallyEq_nhds] with y hy
  exact moore_first_field_equation u f T (hu.of_le (by norm_num))
    (hT.of_le (by norm_num)) y (hf.differentiable one_ne_zero y) hy
theorem contDiff_mooreSecondFieldForcing {n : ℕ} (u f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hf : ContDiff ℝ 3 f)
    (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 3 S) :
    ContDiff ℝ 1 (mooreSecondFieldForcing u f T S) := by
  have hA : ContDiff ℝ 2 (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) :=
    (contDiff_mooreRealMatrix n 2).comp (contDiff_quaternionHessian_two OAI.Analysis.Calculus.Quaternion.fourSlots hu)
  have hDu : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hHu : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hDu.fderiv_right (by norm_num)
  have hDT : ContDiff ℝ 3 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  have hHT : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ T)) := hDT.fderiv_right (by norm_num)
  have hfirst : ContDiff ℝ 2 (mooreFirstFieldForcing u f T) :=
    (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hf (hT.of_le (by norm_num)) (by norm_num)).add
      (contDiff_indexedFieldCorrection _ u T hA (hDu.of_le (by norm_num)) hHu
        (hDT.of_le (by norm_num)) hHT)
  exact (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hfirst (hS.of_le (by norm_num)) (by norm_num)).add
    (contDiff_indexedFieldCommutator _ (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S hA
      (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hu (hT.of_le (by norm_num)) (by norm_num)) hS)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.TangentField ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def levelTangentField (r : E → ℝ) (w e : E) (x : E) : E :=
  e - (fderiv ℝ r x e / fderiv ℝ r x w) • w
theorem levelTangentField_tangent (r : E → ℝ) (w e x : E)
    (hw : fderiv ℝ r x w ≠ 0) : fderiv ℝ r x (levelTangentField r w e x) = 0 := by
  simp only [levelTangentField, map_sub, map_smul, smul_eq_mul]
  rw [div_mul_cancel₀ _ hw, sub_self]
theorem contDiffAt_levelTangentField {r : E → ℝ} {x : E} (hr : ContDiffAt ℝ 3 r x)
    (w e : E) (hw : fderiv ℝ r x w ≠ 0) : ContDiffAt ℝ 2 (levelTangentField r w e) x := by
  have hd := hr.fderiv_right (m := 2) (by norm_num)
  exact contDiffAt_const.sub (((hd.clm_apply contDiffAt_const).div
    (hd.clm_apply contDiffAt_const) hw).smul contDiffAt_const)
theorem levelTangentField_at_base (r : E → ℝ) (w e x : E)
    (he : fderiv ℝ r x e = 0) : levelTangentField r w e x = e := by
  simp [levelTangentField, he]
theorem fieldDerivative_levelTangentField_zero [CompleteSpace E]
    {r u : E → ℝ} {x : E} (hr : ContDiffAt ℝ 1 r x) (hu : DifferentiableAt ℝ u x)
    (w e : E) (hw : fderiv ℝ r x w ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0) :
    fieldDerivative u (levelTangentField r w e) x = 0 := by
  have hne : fderiv ℝ r x ≠ 0 := by
    intro hz
    exact hw (by simp [hz])
  exact OAI.Analysis.PDE.Dirichlet.level_set_derivative_zero (hr.hasStrictFDerivAt (by norm_num)) hne
    hu.hasFDerivAt hzero (levelTangentField_tangent r w e x hw)
theorem flatteningMap_derivative_tangent {r : E → ℝ} {x y : E}
    (hr : DifferentiableAt ℝ r y) (g : E →L[ℝ] ℝ) (w e : E)
    (hgw : g w = 1) (he : g e = 0) (hw : fderiv ℝ r y w ≠ 0) :
    fderiv ℝ (flatteningMap r x g w) y (levelTangentField r w e y) = e := by
  have hd : HasFDerivAt (flatteningMap r x g w)
      (ContinuousLinearMap.id ℝ E + ((fderiv ℝ r y - g).smulRight w)) y := by
    convert ((hasFDerivAt_id y).sub_const x).add
      (((hr.hasFDerivAt.sub_const (r x)).sub
        (g.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x))).smul_const w) using 1 <;>
      simp [ContinuousLinearMap.comp_id]
    ext z
    simp [flatteningMap]
  rw [hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    sub_apply, levelTangentField_tangent r w e y hw]
  simp only [levelTangentField, map_sub, map_smul, he, hgw, smul_eq_mul, mul_one,
    zero_sub, neg_neg, sub_add_cancel]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.FieldPeriodic ===
section
noncomputable section
open Set Module Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem LatticePeriodic.fieldDerivative {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {u : E → ℝ} {T : E → E} (hu : LatticePeriodic e b u) (hT : LatticePeriodic e b T) :
    LatticePeriodic e b (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) := by
  intro x l
  unfold OAI.Analysis.PDE.Elliptic.fieldDerivative
  rw [hu.fderiv x l, hT x l]
theorem fieldDerivative_zero_on_level [CompleteSpace E]
    {r u : E → ℝ} {T : E → E} (hr : ContDiff ℝ 1 r) (hu : Differentiable ℝ u)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (hT : ∀ x, r x = 0 → fderiv ℝ r x (T x) = 0)
    {x : E} (hx : r x = 0) : OAI.Analysis.PDE.Elliptic.fieldDerivative u T x = 0 := by
  apply level_set_derivative_zero (hr.contDiffAt.hasStrictFDerivAt one_ne_zero)
    (hreg x hx) (hu x).hasFDerivAt
  · filter_upwards [] with y hy
    exact hzero y (hy.trans hx)
  · exact hT x hx
theorem twice_fieldDerivative_zero_on_level [CompleteSpace E]
    {r u : E → ℝ} {T S : E → E} (hr : ContDiff ℝ 1 r) (hu : ContDiff ℝ 2 u)
    (hTc : ContDiff ℝ 1 T) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (hT : ∀ x, r x = 0 → fderiv ℝ r x (T x) = 0)
    (hS : ∀ x, r x = 0 → fderiv ℝ r x (S x) = 0)
    {x : E} (hx : r x = 0) :
    OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x = 0 := by
  apply fieldDerivative_zero_on_level hr
    ((OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hu hTc (by norm_num)).differentiable one_ne_zero) hreg
    (fun y hy => fieldDerivative_zero_on_level hr (hu.differentiable (by norm_num))
      hreg hzero hT hy) hS hx
section Indexed
variable {I : Type*} [Fintype I] [DecidableEq I]
  {e : EuclideanSpace ℝ I ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem periodic_indexedNondivergence {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} (hA : LatticePeriodic e b A) (hu : LatticePeriodic e b u) :
    LatticePeriodic e b (indexedNondivergenceOperator A u) := by
  intro x l
  unfold indexedNondivergenceOperator
  rw [hA x l, hu.fderiv.fderiv x l]
omit [Fintype ι] in
theorem periodic_indexedFieldCorrection {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} {T : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (hA : LatticePeriodic e b A) (hu : LatticePeriodic e b u) (hT : LatticePeriodic e b T) :
    LatticePeriodic e b (indexedFieldCorrection A u T) := by
  intro x l
  unfold indexedFieldCorrection
  rw [hA x l, hu.fderiv x l, hu.fderiv.fderiv x l, hT.fderiv x l, hT.fderiv.fderiv x l]
omit [Fintype ι] in
theorem periodic_indexedFieldCommutator {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} {T : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (hA : LatticePeriodic e b A) (hu : LatticePeriodic e b u) (hT : LatticePeriodic e b T) :
    LatticePeriodic e b (indexedFieldCommutator A u T) := by
  have hd : LatticePeriodic e b (fun y i j => OAI.Analysis.PDE.Elliptic.fieldDerivative (fun z => A z i j) T y) := by
    intro x l
    funext i j
    exact ((hA.comp (fun a => a i j)).fieldDerivative hT) x l
  intro x l
  unfold indexedFieldCommutator
  rw [periodic_indexedFieldCorrection hA hu hT x l, periodic_indexedNondivergence hd hu x l]
end Indexed
section Moore
variable {n : ℕ} {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
omit [Fintype ι] in
theorem periodic_mooreSecondFieldForcing {u f : CoordinateSpace n 4 → ℝ}
    {T S : CoordinateSpace n 4 → CoordinateSpace n 4}
    (hu : LatticePeriodic e b u) (hf : LatticePeriodic e b f)
    (hT : LatticePeriodic e b T) (hS : LatticePeriodic e b S) :
    LatticePeriodic e b (mooreSecondFieldForcing u f T S) := by
  have hA := (hu.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp mooreRealMatrix
  have hfirst : LatticePeriodic e b (mooreFirstFieldForcing u f T) :=
    (hf.fieldDerivative hT).add (periodic_indexedFieldCorrection hA hu hT)
  exact (hfirst.fieldDerivative hS).add
    (periodic_indexedFieldCommutator hA (hu.fieldDerivative hT) hS)
theorem exists_periodic_second_field_forcing
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u f : CoordinateSpace n 4 → ℝ) (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hf : ContDiff ℝ 3 f)
    (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 3 S)
    (hup : LatticePeriodic e b u) (hfp : LatticePeriodic e b f)
    (hTp : LatticePeriodic e b T) (hSp : LatticePeriodic e b S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ α,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreSecondFieldForcing u f T S x :=
  exists_periodic_holder_field e b hK hr hrp hbounded _
    (contDiff_mooreSecondFieldForcing u f T S hu hf hT hS)
    (periodic_mooreSecondFieldForcing hup hfp hTp hSp) hα hα1
end Moore
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.HolderApproxSpace ===
section
open Set Module Filter
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem latticePeriodic_restriction_zeroExtension
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set E}
    (hK : LatticePeriodic e lat (fun x ↦ x ∈ K))
    (f : E → ℝ) (hf : LatticePeriodic e lat f) (g : K →ᵇ ℝ)
    (hg : ∀ x : K, g x = f x) : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension g) := by
  intro x l
  have hm := Iff.of_eq (hK x l)
  by_cases hx : x ∈ K
  · rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply g (hm.mpr hx), OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply g hx, hg, hg]
    exact hf x l
  · have hy := mt hm.mp hx
    simp only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension, zeroExtend, dif_neg hx, dif_neg hy]
omit [Fintype ι] in
theorem exists_bounded_smooth_latticeHolder_approximation {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set E} [Nonempty K] (hK : LatticePeriodic e lat (fun x ↦ x ∈ K))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e lat) :
    ∃ (F : ℕ → E → ℝ) (φ : ℕ → OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e lat),
      (∀ j, ContDiff ℝ ∞ (F j)) ∧ (∀ j, LatticePeriodic e lat (F j)) ∧
      (∀ j, ‖φ j‖ ≤ ‖f‖) ∧
      (∀ j (x : K), OAI.Analysis.Normed.Function.Holder.HolderMap.value (φ j).val x = F j x) ∧
      TendstoUniformly (fun j ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value (φ j).val) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val) atTop := by
  obtain ⟨F, hFs, hFp, hFB, hFH, hFlim⟩ :=
    exists_isometric_periodic_smooth_holder_approximation L e lat hK hα hα1 f.val f.property
  let G (j : ℕ) : K →ᵇ ℝ := OAI.Analysis.Normed.Function.Holder.boundedRestriction (F j) (hFs j).continuous.continuousOn ‖f.val‖
    (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hFB j x)
  have hGH (j : ℕ) (x y : K) : ‖G j x - G j y‖ ≤ ‖f.val‖ * dist x y ^ α := by
    change ‖F j x - F j y‖ ≤ ‖f.val‖ * dist (x : E) (y : E) ^ α
    simpa only [Real.norm_eq_abs] using hFH j x y
  let φ₀ (j : ℕ) : OAI.Analysis.Normed.Function.Holder.HolderMap K ℝ α := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le (G j) (hGH j)
  have hφper (j : ℕ) : φ₀ j ∈ OAI.Analysis.Normed.Function.Holder.latticeHolder e lat :=
    latticePeriodic_restriction_zeroExtension e lat hK (F j) (hFp j) (G j) (fun _ ↦ rfl)
  let φ (j : ℕ) : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e lat := ⟨φ₀ j, hφper j⟩
  refine ⟨F, φ, hFs, hFp, ?_, fun _ _ ↦ rfl, hFlim⟩
  intro j
  change ‖φ₀ j‖ ≤ ‖f.val‖
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le (norm_nonneg f.val)
  · intro x
    change ‖F j x‖ ≤ ‖f.val‖
    simpa only [Real.norm_eq_abs] using hFB j x
  · exact hGH j
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.FieldBackground ===
section
noncomputable section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder
local instance fourthBackgroundFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance fourthBackgroundFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance fourthBackgroundSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthBackgroundSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem indexedNondivergence_sub {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u v : EuclideanSpace ℝ I → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ I) :
    indexedNondivergenceOperator A (fun y => u y - v y) x =
      indexedNondivergenceOperator A u x - indexedNondivergenceOperator A v x := by
  unfold indexedNondivergenceOperator
  rw [OAI.Analysis.PDE.Schauder.second_fderiv_sub u v hu hv x]
  simp only [sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem contDiff_indexedNondivergence {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 1 (indexedNondivergenceOperator A u) := by
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp hA i) j).mul
    ((hH.clm_apply contDiff_const).clm_apply contDiff_const)
public def mooreSecondBackgroundForcing {n : ℕ} (u B f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4) (x : CoordinateSpace n 4) : ℝ :=
  mooreSecondFieldForcing u f T S x -
    indexedNondivergenceOperator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) S) x
theorem moore_second_background_equation {n : ℕ} (u B f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hB : ContDiff ℝ 4 B)
    (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S) (hf : ContDiff ℝ 1 f)
    (x : CoordinateSpace n 4)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u)
      (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative (fun y => u y - B y) T) S) x =
        mooreSecondBackgroundForcing u B f T S x := by
  have huT : ContDiff ℝ 3 (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) := OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hu hT (by norm_num)
  have hBT : ContDiff ℝ 3 (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) := OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hB hT (by norm_num)
  have huTS : ContDiff ℝ 2 (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S) :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative huT hS (by norm_num)
  have hBTS : ContDiff ℝ 2 (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) S) :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hBT hS (by norm_num)
  rw [OAI.Analysis.PDE.Elliptic.fieldDerivative_sub (hu.differentiable (by norm_num)) (hB.differentiable (by norm_num)),
    OAI.Analysis.PDE.Elliptic.fieldDerivative_sub (huT.differentiable (by norm_num)) (hBT.differentiable (by norm_num)),
    ← mooreRealMatrix_linearization_at _ (huTS.sub hBTS).contDiffAt,
    indexedNondivergence_sub _ _ _ huTS hBTS x,
    moore_second_field_equation u f T S hu hT hS hf x heq]
  rfl
theorem contDiff_mooreSecondBackgroundForcing {n : ℕ} (u B f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hB : ContDiff ℝ 5 B) (hf : ContDiff ℝ 3 f)
    (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 3 S) :
    ContDiff ℝ 1 (mooreSecondBackgroundForcing u B f T S) := by
  have hBT : ContDiff ℝ 4 (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) := OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hB hT (by norm_num)
  have hBTS : ContDiff ℝ 3 (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) S) :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hBT hS (by norm_num)
  exact (contDiff_mooreSecondFieldForcing u f T S hu hf hT hS).sub
    (contDiff_indexedNondivergence _ _ ((contDiff_mooreRealMatrix _ 1).comp
      (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots (hu.of_le (by norm_num)))) hBTS)
variable {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
omit [Fintype ι] in
theorem periodic_mooreSecondBackgroundForcing {n : ℕ}
    {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {u B f : CoordinateSpace n 4 → ℝ} {T S : CoordinateSpace n 4 → CoordinateSpace n 4}
    (hu : LatticePeriodic e b u) (hB : LatticePeriodic e b B) (hf : LatticePeriodic e b f)
    (hT : LatticePeriodic e b T) (hS : LatticePeriodic e b S) :
    LatticePeriodic e b (mooreSecondBackgroundForcing u B f T S) := by
  intro x l
  unfold mooreSecondBackgroundForcing
  rw [periodic_mooreSecondFieldForcing hu hf hT hS x l,
    periodic_indexedNondivergence ((hu.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp mooreRealMatrix)
      ((hB.fieldDerivative hT).fieldDerivative hS) x l]
theorem exists_periodic_second_background_forcing {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u B f : CoordinateSpace n 4 → ℝ) (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hB : ContDiff ℝ 5 B) (hf : ContDiff ℝ 3 f)
    (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 3 S)
    (hup : LatticePeriodic e b u) (hBp : LatticePeriodic e b B) (hfp : LatticePeriodic e b f)
    (hTp : LatticePeriodic e b T) (hSp : LatticePeriodic e b S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e b,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing u B f T S x := by
  have hp := periodic_mooreSecondBackgroundForcing hup hBp hfp hTp hSp
  obtain ⟨F, hF⟩ := exists_periodic_holder_field e b hK hr hrp hbounded _
    (contDiff_mooreSecondBackgroundForcing u B f T S hu hB hf hT hS) hp hα hα1
  refine ⟨⟨F, ?_⟩, hF⟩
  exact latticePeriodic_restriction_zeroExtension e b (hrp.comp (fun t => t ≤ 0))
    _ hp (OAI.Analysis.Normed.Function.Holder.HolderMap.value F) hF
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.ClosedEquation ===
section
noncomputable section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.LinearAlgebra.Moore
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance closedEquationContinuityFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance closedEquationContinuityFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance closedEquationContinuitySecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance closedEquationContinuitySecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance closedEquationContinuityMatrixGroup :
    NormedAddCommGroup (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
local instance closedEquationContinuityMatrixSpace :
    NormedSpace ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
private theorem continuous_moore_linearization_of_C2
    (A : (CoordinateSpace n 4) → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : Continuous A)
    (q : (CoordinateSpace n 4) → ℝ) (hq : ContDiff ℝ 2 q) : Continuous (mooreLinearization A q) := by
  have hHq : Continuous (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots q) :=
    continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hq
  have hc := (OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).comp (hA.prodMk hHq)
  change Continuous (fun x => OAI.LinearAlgebra.Moore.mooreDifferential n (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots q x))
  exact hc
private theorem SmoothPathSolution.second_field_equation_interior
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T W : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 3 T) (hW : ContDiff ℝ 2 W)
    {x : (CoordinateSpace n 4)} (hx : r x < 0) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) W) x =
    mooreSecondBackgroundForcing (fun y => B₀ y+s.u y) B₀
      (densityPath F₀ F₁ s.t) T W x := by
  have hsource := moore_second_background_equation (fun y => B₀ y+s.u y) B₀
    (densityPath F₀ F₁ s.t) T W (hB₀.add s.smooth) hB₀ hT hW
    ((contDiff_densityPath hF₀ hF₁ s.t).of_le (by norm_num)) x (by
      filter_upwards [(isOpen_lt hr continuous_const).mem_nhds hx] with y hy
      exact s.equation y hy)
  have hsub : (fun y => B₀ y+s.u y-B₀ y) = s.u := by funext y; ring
  rw [hsub] at hsource
  exact hsource
theorem SmoothPathSolution.second_field_equation_on_closed_sublevel
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 5 B₀) (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (T W : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 4 T) (hW : ContDiff ℝ 3 W) :
    ∀ x, r x ≤ 0 →
      OAI.Analysis.PDE.Elliptic.ellipticTrace
        (fun y => detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => B₀ z+s.u z) y))
        (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) W) x =
      mooreSecondBackgroundForcing (fun y => B₀ y+s.u y) B₀
        (densityPath F₀ F₁ s.t) T W x := by
  let ψ := fun y => B₀ y+s.u y
  let q := OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) W
  have hψ : ContDiff ℝ 4 ψ := (hB₀.of_le (by norm_num)).add s.smooth
  have hq₁ : ContDiff ℝ 3 (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative s.smooth (hT.of_le (by norm_num)) (by norm_num)
  have hq : ContDiff ℝ 2 q :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hq₁ (hW.of_le (by norm_num)) (by norm_num)
  have hleft : Continuous (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) q) :=
    continuous_moore_linearization_of_C2 _
      (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (hψ.of_le (by norm_num))) q hq
  have hright : Continuous (mooreSecondBackgroundForcing ψ B₀
      (densityPath F₀ F₁ s.t) T W) :=
    (contDiff_mooreSecondBackgroundForcing ψ B₀ _ T W hψ hB₀
      ((hF₀.const_smul (1-s.t)).add (hF₁.const_smul s.t)) hT hW).continuous
  have heq : ∀ x, r x ≤ 0 →
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) q x =
        mooreSecondBackgroundForcing ψ B₀ (densityPath F₀ F₁ s.t) T W x := by
    apply equality_on_regular_sublevel_of_interior hr hreg hleft hright
    intro x hx
    exact s.second_field_equation_interior hr.continuous (hB₀.of_le (by norm_num))
      (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) T W
      (hT.of_le (by norm_num)) (hW.of_le (by norm_num))
      (neg_of_mem_interior_regular_sublevel hreg hx)
  intro x hx
  exact (detRealOperator_linearization _ hq x).trans (heq x hx)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.DirichletFourthExponent ===
section
noncomputable section
open Set Module
namespace OAI.Analysis.Normed.Function.Holder
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {K : Set E} {α : ℝ} {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
public def LatticeHolderSpace.lowerHalf (hα : 0 ≤ α)
    (f : LatticeHolderSpace (K := K) (α := α) e lat) :
    LatticeHolderSpace (K := K) (α := α/2) e lat :=
  ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα f.val, f.property⟩
omit [Fintype ι] in
@[simp] theorem LatticeHolderSpace.value_lowerHalf (hα : 0 ≤ α)
    (f : LatticeHolderSpace (K := K) (α := α) e lat) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (f.lowerHalf hα).val = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val := rfl
omit [Fintype ι] in
theorem LatticeHolderSpace.norm_lowerHalf_le_twice (hα : 0 ≤ α)
    (f : LatticeHolderSpace (K := K) (α := α) e lat) :
    ‖f.lowerHalf hα‖ ≤ 2*‖f‖ :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.norm_lowerHalf_le_twice hα f.val
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.CoefficientJet ===
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap
local instance coefficientJetCLMGroup (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance coefficientJetCLMSpace (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance
variable {n : ℕ}
public abbrev coefficientJetMatrixValueGroup :
    NormedAddCommGroup (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ))
local instance : NormedAddCommGroup (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  coefficientJetMatrixValueGroup
public abbrev coefficientJetMatrixValueSpace :
    NormedSpace ℝ (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ))
local instance : NormedSpace ℝ (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  coefficientJetMatrixValueSpace
local instance coefficientJetFirstGroup' : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coefficientJetFirstSpace' : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coefficientJetSecondGroup' : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coefficientJetSecondSpace' : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coefficientJetThirdGroup' : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coefficientJetThirdSpace' : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance coefficientJetMatrixGroup :
    NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
local instance coefficientJetMatrixSpace :
    NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
local instance coefficientJetDerivativeGroup :
    NormedAddCommGroup (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
local instance coefficientJetDerivativeSpace :
    NormedSpace ℝ (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
public def mooreCoefficientJetMap (H : ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  mooreRealMatrix (secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots H)
theorem contDiff_mooreCoefficientJetMap (k : WithTop ℕ∞) :
    ContDiff ℝ k (mooreCoefficientJetMap (n := n)) :=
  (contDiff_mooreRealMatrix n k).comp (secondJetToQuaternionCLM (m := n) OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff
@[simp] theorem mooreCoefficientJetMap_actual (u : (CoordinateSpace n 4) → ℝ) (x : (CoordinateSpace n 4)) :
    mooreCoefficientJetMap (fderiv ℝ (fderiv ℝ u) x) =
      mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) := rfl
public def mooreCoefficientDerivativeJetMap (q : ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) × ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) :
    (CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  (fderiv ℝ mooreCoefficientJetMap q.1).comp q.2
theorem contDiff_mooreCoefficientDerivativeJetMap (k : WithTop ℕ∞) :
    ContDiff ℝ k (mooreCoefficientDerivativeJetMap (n := n)) := by
  have hd : ContDiff ℝ k (fderiv ℝ (mooreCoefficientJetMap (n := n))) :=
    (contDiff_mooreCoefficientJetMap ⊤).fderiv_right (by simp)
  exact (hd.comp contDiff_fst).clm_comp contDiff_snd
theorem mooreCoefficientDerivativeJetMap_actual (u : (CoordinateSpace n 4) → ℝ) (hu : ContDiff ℝ 3 u) (x : (CoordinateSpace n 4)) :
    mooreCoefficientDerivativeJetMap
      (fderiv ℝ (fderiv ℝ u) x, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) =
        fderiv ℝ (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) x := by
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  exact (((contDiff_mooreCoefficientJetMap (n := n) 1).differentiable one_ne_zero _).hasFDerivAt.comp x
    (hH.differentiable one_ne_zero x).hasFDerivAt).fderiv.symm
theorem exists_mooreCoefficient_jet_holder_bound {X : Type*} [MetricSpace X]
    {α R : ℝ} (hα : 0 ≤ α) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α) (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α),
      ‖U2‖ ≤ R → ‖U3‖ ≤ R →
      ∃ (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
        (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = mooreCoefficientJetMap (OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x)) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = mooreCoefficientDerivativeJetMap (OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U3 x)) ∧
        ‖A‖ ≤ C ∧ ‖DA‖ ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound (X := X)
    (contDiff_mooreCoefficientJetMap (n := n) 1) hα hR
  obtain ⟨C2, hC2, h2⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound (X := X)
    (contDiff_mooreCoefficientDerivativeJetMap (n := n) 1) hα hR
  refine ⟨(C1 + C2) * (1 + R), by positivity, ?_⟩
  intro U2 U3 hU2 hU3
  obtain ⟨A, hA, hAn⟩ := h1 U2 hU2
  obtain ⟨DA, hDA, hDAn⟩ := h2 (OAI.Analysis.Normed.Function.Holder.HolderMap.pair U2 U3) (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU2 hU3)
  refine ⟨A, DA, hA, ?_, ?_, ?_⟩
  · intro x
    simpa only [OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair] using hDA x
  · exact hAn.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  · apply hDAn.trans
    exact mul_le_mul (by linarith) (by linarith [OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU2 hU3])
      (by positivity) (by positivity)
end OAI.Analysis.PDE.Dirichlet

end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.BackgroundBound ===
section
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap
variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
local instance bgFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance bgFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance bgSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance bgSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
public def mooreTraceJetExpression (p : ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) × ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) : ℝ :=
  ∑ i : Fin n × Fin 4, ∑ j : Fin n × Fin 4,
    mooreCoefficientJetMap p.1 i j * p.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
theorem contDiff_mooreTraceJetExpression (k : WithTop ℕ∞) :
    ContDiff ℝ k (mooreTraceJetExpression (n := n)) := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp
    ((contDiff_mooreCoefficientJetMap k).comp contDiff_fst) i) j).mul
    ((contDiff_snd.clm_apply contDiff_const).clm_apply contDiff_const)
theorem exists_moore_trace_holder_bound (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U W : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α, ‖U‖ ≤ R → ‖W‖ ≤ R →
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreTraceJetExpression (OAI.Analysis.Normed.Function.Holder.HolderMap.value U x,OAI.Analysis.Normed.Function.Holder.HolderMap.value W x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound (X := X)
    (contDiff_mooreTraceJetExpression (n := n) 1) hα hR
  refine ⟨C*(1+R),by positivity,?_⟩
  intro U W hU hW
  have hn := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU hW
  obtain ⟨F,hF,hFn⟩ := hbound (OAI.Analysis.Normed.Function.Holder.HolderMap.pair U W) hn
  refine ⟨F,?_,hFn.trans (mul_le_mul_of_nonneg_left (by linarith) hC)⟩
  intro x
  simpa only [OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair] using hF x
theorem mooreTraceJetExpression_actual (u w : (CoordinateSpace n 4) → ℝ) (x : (CoordinateSpace n 4)) :
    mooreTraceJetExpression (fderiv ℝ (fderiv ℝ u) x,fderiv ℝ (fderiv ℝ w) x) =
      indexedNondivergenceOperator
        (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) w x := rfl
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Fourth.Density ===
section
noncomputable section
open Set Module
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap OAI.Analysis.PDE.Schauder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local instance densityFourthFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance densityFourthFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance densityFourthSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance densityFourthSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem second_fderiv_densityPath (f g : E → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (t : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (densityPath f g t)) x =
      (1-t) • fderiv ℝ (fderiv ℝ f) x+t • fderiv ℝ (fderiv ℝ g) x := by
  have heq : fderiv ℝ (densityPath f g t) =
      fun y => (1-t) • fderiv ℝ f y+t • fderiv ℝ g y :=
    funext (OAI.Analysis.PDE.Schauder.fderiv_densityPath f g (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) t)
  rw [heq]
  exact ((((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.const_smul
    (1-t)).add (((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.const_smul t)).fderiv
theorem exists_densityPath_hessian_holder [ProperSpace E]
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f g : E → ℝ) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (hfp : LatticePeriodic e b f) (hgp : LatticePeriodic e b g)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] ℝ) α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (densityPath f g t)) x) ∧ ‖H‖ ≤ C := by
  obtain ⟨H0,hH0⟩ := exists_periodic_holder_field e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ f)) ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num))
    hfp.fderiv.fderiv hα hα1
  obtain ⟨H1,hH1⟩ := exists_periodic_holder_field e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ g)) ((hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num))
    hgp.fderiv.fderiv hα hα1
  refine ⟨1+‖H0‖+‖H1‖,by positivity,?_⟩
  intro t ht
  refine ⟨(1-t) • H0+t • H1,?_,?_⟩
  · intro x
    simp only [OAI.Analysis.Normed.Function.Holder.HolderMap.value_add,OAI.Analysis.Normed.Function.Holder.HolderMap.value_smul,BoundedContinuousFunction.add_apply,
      BoundedContinuousFunction.smul_apply,hH0,hH1]
    exact (second_fderiv_densityPath f g (hf.of_le (by norm_num))
      (hg.of_le (by norm_num)) t x).symm
  · exact (OAI.Analysis.PDE.Schauder.norm_affine_segment_le_sum ht (norm_nonneg H0) (norm_nonneg H1) le_rfl le_rfl).trans
      (by linarith)
end OAI.Analysis.PDE.Dirichlet
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m18 : Prop := ∀ (k : WithTop ℕ∞), ContDiff ℝ k (OAI.Analysis.PDE.Dirichlet.mooreTraceJetExpression (n := 1))
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m18
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → OAI.LS_SM.m9 → OAI.LS_SM.m10 → OAI.LS_SM.m11 → OAI.LS_SM.m12 → OAI.LS_SM.m13 → OAI.LS_SM.m14 → OAI.LS_SM.m15 → OAI.LS_SM.m16 → OAI.LS_SM.m17 → OAI.LS_SM.m18 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
