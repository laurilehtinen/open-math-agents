import OMAReductions.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from OpenAI openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2); see wpc-local-smoothing-conjecture.R3. -/
-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Linear ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure X) [IsLocallyFiniteMeasure μ]
omit [SecondCountableTopology X] [CompleteSpace E] in
theorem HasWeakDirectionalDerivativeOn.add_Lp
    {Ω : Set X} {v : X} {u g w z : Lp E 2 μ}
    (hu : HasWeakDirectionalDerivativeOn μ Ω v u g)
    (hw : HasWeakDirectionalDerivativeOn μ Ω v w z) :
    HasWeakDirectionalDerivativeOn μ Ω v (u + w : Lp E 2 μ) (g + z : Lp E 2 μ) := by
  have hraw : HasWeakDirectionalDerivativeOn μ Ω v
      (fun x ↦ u x + w x) (fun x ↦ g x + z x) := by
    intro φ hφ hs hsub
    have hD : Continuous (fun x ↦ fderiv ℝ φ x v) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDs := hs.fderiv_apply ℝ v
    have hi1 := integrable_inner_compact_test μ g hφ.continuous hs
    have hi2 := integrable_inner_compact_test μ z hφ.continuous hs
    have hi3 := integrable_inner_compact_test μ u hD hDs
    have hi4 := integrable_inner_compact_test μ w hD hDs
    simp_rw [inner_add_left]
    rw [integral_add hi1 hi2, integral_add hi3 hi4, hu φ hφ hs hsub, hw φ hφ hs hsub]
    ring
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hraw
  · filter_upwards [Lp.coeFn_add u w] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_add g z] with x hx
    exact fun _ ↦ hx.symm
omit [CompleteSpace E] [IsLocallyFiniteMeasure μ] [BorelSpace X] [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.neg_Lp
    {Ω : Set X} {v : X} {u g : Lp E 2 μ}
    (hu : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (-u : Lp E 2 μ) (-g : Lp E 2 μ) := by
  have hraw : HasWeakDirectionalDerivativeOn μ Ω v
      (fun x ↦ -u x) (fun x ↦ -g x) := by
    intro φ hφ hs hsub
    simp_rw [inner_neg_left, integral_neg]
    rw [hu φ hφ hs hsub]
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hraw
  · filter_upwards [Lp.coeFn_neg u] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_neg g] with x hx
    exact fun _ ↦ hx.symm
omit [SecondCountableTopology X] [CompleteSpace E] in
theorem HasWeakDirectionalDerivativeOn.sub_Lp
    {Ω : Set X} {v : X} {u g w z : Lp E 2 μ}
    (hu : HasWeakDirectionalDerivativeOn μ Ω v u g)
    (hw : HasWeakDirectionalDerivativeOn μ Ω v w z) :
    HasWeakDirectionalDerivativeOn μ Ω v (u - w : Lp E 2 μ) (g - z : Lp E 2 μ) := by
  simpa only [sub_eq_add_neg] using hu.add_Lp μ (hw.neg_Lp μ)
omit [CompleteSpace E] [IsLocallyFiniteMeasure μ] [BorelSpace X] [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.zero_Lp (Ω : Set X) (v : X) :
    HasWeakDirectionalDerivativeOn μ Ω v (0 : Lp E 2 μ) (0 : Lp E 2 μ) := by
  have hz : HasWeakDirectionalDerivativeOn μ Ω v (fun _ : X ↦ (0 : E)) (fun _ ↦ 0) := by
    intro φ hφ hs hsub
    simp
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hz
  · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    exact fun _ ↦ hx.symm
omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.map_Lp
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Set X} {v : X} {u g : Lp E 2 μ}
    (hu : HasWeakDirectionalDerivativeOn μ Ω v u g) (L : E →L[ℝ] F) :
    HasWeakDirectionalDerivativeOn μ Ω v (L.compLp u) (L.compLp g) := by
  have hr := hu.operator_apply μ (fun _ ↦ L) contDiff_const u g
  have hc (x : X) : fderiv ℝ (fun _ : X ↦ L) x = 0 :=
    (hasFDerivAt_const (c := L) x).fderiv
  have hr' : HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ L (u x)) (fun x ↦ L (g x)) := by
    simpa only [hc, zero_apply, add_zero] using hr
  apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on μ hr'
  · filter_upwards [L.coeFn_compLp u] with x hx
    exact fun _ ↦ hx.symm
  · filter_upwards [L.coeFn_compLp g] with x hx
    exact fun _ ↦ hx.symm
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Regularity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def WeakRegularity (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    ℕ → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) → Prop
  | 0, _ => True
  | k + 1, u => ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) u g ∧ WeakRegularity Ω k g
public def H1Regularity (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) : ℕ → H1Pair m → Prop
  | 0, _ => True
  | k + 1, p => ∀ i : Fin (m + 1), ∃ q : H1Pair m, q ∈ H1Zero univ ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.1 q.1 ∧
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 q.2 ∧ H1Regularity Ω k q
omit [CompleteSpace E] in
theorem WeakRegularity.mono_domain {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {k : ℕ} {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (hsub : Ω' ⊆ Ω) : WeakRegularity Ω' k u := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨g, hd.mono volume hsub, ih hg⟩
omit [CompleteSpace E] in
theorem WeakRegularity.pred {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω (k + 1) u) : WeakRegularity Ω k u := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨g, hd, ih hg⟩
omit [CompleteSpace E] in
theorem WeakRegularity.congr_on {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = w x) :
    WeakRegularity Ω k w := by
  cases k with
  | zero => trivial
  | succ k =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨g, hd.congr_on volume heq (Eventually.of_forall fun _ _ ↦ rfl), hg⟩
omit [CompleteSpace E] in
theorem WeakRegularity.add {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (hw : WeakRegularity Ω k w) :
    WeakRegularity Ω k (u + w) := by
  induction k generalizing u w with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    obtain ⟨z, he, hz⟩ := hw i
    exact ⟨g + z, hd.add_Lp volume he, ih hg hz⟩
omit [CompleteSpace E] in
theorem WeakRegularity.neg {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) : WeakRegularity Ω k (-u) := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨-g, hd.neg_Lp volume, ih hg⟩
omit [CompleteSpace E] in
theorem WeakRegularity.sub {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u w : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (hw : WeakRegularity Ω k w) :
    WeakRegularity Ω k (u - w) := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg
omit [CompleteSpace E] in
theorem WeakRegularity.zero (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ) :
    WeakRegularity Ω k (0 : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    intro i
    exact ⟨0, OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.zero_Lp volume Ω (Pi.single i 1), ih⟩
omit [CompleteSpace E] in
theorem WeakRegularity.finset_sum {ι : Type*} (s : Finset ι)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    (u : ι → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hu : ∀ i ∈ s, WeakRegularity Ω k (u i)) : WeakRegularity Ω k (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OAI.Analysis.PDE.Weak.WeakRegularity.zero (E := E) Ω k
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)))
theorem WeakRegularity.map
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) (L : E →L[ℝ] F) :
    WeakRegularity Ω k (L.compLp u) := by
  induction k generalizing u with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    exact ⟨L.compLp g, hd.map_Lp volume L, ih hg⟩
theorem H1Regularity.mono_domain {Ω Ω' : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    {k : ℕ} {p : H1Pair m} (hp : H1Regularity Ω k p) (hsub : Ω' ⊆ Ω) :
    H1Regularity Ω' k p := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨q, hq, hdv, hdg, hr⟩ := hp i
    exact ⟨q, hq, hdv.mono volume hsub, hdg.mono volume hsub, ih hr⟩
theorem H1Regularity.value {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ} {p : H1Pair m}
    (hp : H1Regularity Ω k p) : WeakRegularity Ω k p.1 := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨q, -, hdv, -, hr⟩ := hp i
    exact ⟨q.1, hdv, ih hr⟩
theorem H1Regularity.gradient {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ} {p : H1Pair m}
    (hp : H1Regularity Ω k p) : WeakRegularity Ω k p.2 := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨q, -, -, hdg, hr⟩ := hp i
    exact ⟨q.2, hdg, ih hr⟩
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.RegularityProduct ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
theorem WeakRegularity.operator_mul
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : SmoothBounded A)
    {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) :
    WeakRegularity Ω k
      (fieldMultiplierCLM A hA.1.continuous.aestronglyMeasurable (Eventually.of_forall hM) u) := by
  induction k generalizing A u M with
  | zero => trivial
  | succ k ih =>
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    have hAi : SmoothBounded (coordinateDerivative A i) := hA.partialDeriv i
    obtain ⟨D, hD⟩ := hAi.bound
    let ag := fieldMultiplierCLM A hA.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hM) g
    let du := fieldMultiplierCLM (coordinateDerivative A i) hAi.1.continuous.aestronglyMeasurable
      (Eventually.of_forall hD) u
    refine ⟨ag + du, ?_, ?_⟩
    · have hr := hd.operator_apply volume A (hA.1.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) u g
      apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
      · filter_upwards [fieldMultiplierCLM_ae A hA.1.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) u] with x hx
        exact fun _ ↦ hx.symm
      · filter_upwards [fieldMultiplierCLM_ae A hA.1.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) g,
          fieldMultiplierCLM_ae (coordinateDerivative A i) hAi.1.continuous.aestronglyMeasurable
            (Eventually.of_forall hD) u, Lp.coeFn_add ag du] with x hx hy hz
        intro _
        rw [hz]
        change A x (g x) + fderiv ℝ A x (Pi.single i 1) (u x) = ag x + du x
        rw [hx, hy]
        rfl
    · exact (ih (u := g) hg A hA hM).add
        (ih (u := u) hu.pred (coordinateDerivative A i) hAi hD)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.RegularityAlgebra ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
public def FunctionWeakRegularity (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → E) : Prop :=
  ∃ U : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
    (∀ᵐ x ∂volume, x ∈ Ω → u x = U x) ∧ WeakRegularity Ω k U
omit [CompleteSpace E] in
theorem WeakRegularity.function {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : WeakRegularity Ω k u) :
    FunctionWeakRegularity Ω k u := ⟨u, Eventually.of_forall (fun _ _ => rfl), hu⟩
omit [CompleteSpace E] in
theorem FunctionWeakRegularity.congr_on {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (he : ∀ᵐ x ∂volume, x ∈ Ω → u x = v x) : FunctionWeakRegularity Ω k v := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨U, ?_, hr⟩
  filter_upwards [hU, he] with x hx hy
  exact fun hxs => (hy hxs).symm.trans (hx hxs)
omit [CompleteSpace E] in
theorem FunctionWeakRegularity.toLp {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u) (hm : MemLp u 2 volume) :
    WeakRegularity Ω k (hm.toLp u) := by
  obtain ⟨U, hU, hr⟩ := hu
  apply hr.congr_on
  filter_upwards [hU, hm.coeFn_toLp] with x hx hy
  exact fun hxs => (hx hxs).symm.trans hy.symm
omit [CompleteSpace E] in
theorem FunctionWeakRegularity.mono_domain {Ω V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u) (hs : V ⊆ Ω) :
    FunctionWeakRegularity V k u := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨U, ?_, hr.mono_domain hs⟩
  filter_upwards [hU] with x hx
  exact fun hxs => hx (hs hxs)
omit [CompleteSpace E] in
theorem FunctionWeakRegularity.add {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (hv : FunctionWeakRegularity Ω k v) : FunctionWeakRegularity Ω k (fun x => u x + v x) := by
  obtain ⟨U, hU, hr⟩ := hu
  obtain ⟨V, hV, hs⟩ := hv
  refine ⟨U + V, ?_, hr.add hs⟩
  filter_upwards [hU, hV, Lp.coeFn_add U V] with x hx hy hz
  exact fun hxs => by rw [hx hxs, hy hxs, hz]; rfl
omit [CompleteSpace E] in
theorem FunctionWeakRegularity.neg {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u) :
    FunctionWeakRegularity Ω k (fun x => -u x) := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨-U, ?_, hr.neg⟩
  filter_upwards [hU, Lp.coeFn_neg U] with x hx hy
  exact fun hxs => by rw [hx hxs, hy]; rfl
omit [CompleteSpace E] in
theorem FunctionWeakRegularity.sub {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (hv : FunctionWeakRegularity Ω k v) : FunctionWeakRegularity Ω k (fun x => u x - v x) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg
omit [CompleteSpace E] in
theorem FunctionWeakRegularity.zero (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ) :
    FunctionWeakRegularity Ω k (fun _ => (0 : E)) := by
  refine ⟨0, ?_, OAI.Analysis.PDE.Weak.WeakRegularity.zero Ω k⟩
  filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))] with x hx
  exact fun _ => hx.symm
omit [CompleteSpace E] in
theorem FunctionWeakRegularity.finset_sum {ι : Type*} (s : Finset ι)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ} (u : ι → OAI.Analysis.PDE.Variational.CellCoordinates m → E)
    (hu : ∀ i ∈ s, FunctionWeakRegularity Ω k (u i)) :
    FunctionWeakRegularity Ω k (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OAI.Analysis.PDE.Weak.FunctionWeakRegularity.zero (E := E) Ω k
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))
theorem FunctionWeakRegularity.map {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u) (L : E →L[ℝ] F) :
    FunctionWeakRegularity Ω k (fun x => L (u x)) := by
  obtain ⟨U, hU, hr⟩ := hu
  refine ⟨L.compLp U, ?_, hr.map L⟩
  filter_upwards [hU, L.coeFn_compLp U] with x hx hy
  exact fun hxs => (congrArg L (hx hxs)).trans hy.symm
theorem FunctionWeakRegularity.operator_mul {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → E} (hu : FunctionWeakRegularity Ω k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : SmoothBounded A) :
    FunctionWeakRegularity Ω k (fun x => A x (u x)) := by
  obtain ⟨U, hU, hr⟩ := hu
  obtain ⟨M, hM⟩ := hA.bound
  refine ⟨fieldMultiplierCLM A hA.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) U, ?_, hr.operator_mul A hA hM⟩
  filter_upwards [hU, fieldMultiplierCLM_ae A hA.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) U] with x hx hy
  exact fun hxs => (congrArg (A x) (hx hxs)).trans hy.symm
theorem FunctionWeakRegularity.scalar_mul {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : FunctionWeakRegularity Ω k u)
    (a : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (ha : SmoothBounded a) :
    FunctionWeakRegularity Ω k (fun x => a x * u x) := by
  let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have he := hu.operator_mul (fun x => L (a x)) (ha.map L)
  simpa only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    smul_apply, smul_eq_mul] using he
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.RegularityVector ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem FunctionWeakRegularity.component {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hu : FunctionWeakRegularity Ω k u)
    (j : Fin (m + 1)) : FunctionWeakRegularity Ω k (fun x => u x j) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  exact hu.map ((ContinuousLinearMap.proj j).comp e)
theorem FunctionWeakRegularity.of_components {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hu : ∀ j, FunctionWeakRegularity Ω k (fun x => u x j)) :
    FunctionWeakRegularity Ω k u := by
  let L (j : Fin (m + 1)) : ℝ →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single j 1)
  have hh := OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum Finset.univ
    (fun j x => L j (u x j)) (fun j _ => (hu j).map (L j))
  apply hh.congr_on
  filter_upwards with x
  intro _
  change (∑ j, u x j • EuclideanSpace.single j 1) = u x
  ext j
  simp [Pi.single_apply]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.NormalRegularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem H1Zero.normal_gradient_regular
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero Ω₀) (k : Fin (m + 1)) (N : ℕ)
    (a : Fin (m + 1) → Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (ha : ∀ i j, SmoothBounded (a i j))
    (hinv : SmoothBounded (fun x => (a k k x)⁻¹))
    {M D lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ i j x, ‖a i j x‖ ≤ M)
    (hD : ∀ i j l x, ‖fderiv ℝ (a i j) x (Pi.single l 1)‖ ≤ D)
    (hpos : ∀ x, lam ≤ a k k x)
    (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (hH : MemLp H 2 volume)
    (hcoef : ∀ x i, H x i = ∑ j, a i j x * p.2 x j)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hf : MemLp f 2 volume)
    (hweak : WeakDivergenceEquation Ω H f)
    (g : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hg : ∀ i, MemLp (g i) 2 volume)
    (hd : ∀ i, i ≠ k → HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) p.2 (g i))
    (hpreg : FunctionWeakRegularity Ω N p.2) (hfreg : FunctionWeakRegularity Ω N f)
    (hgreg : ∀ i, i ≠ k → FunctionWeakRegularity Ω N (g i)) :
    ∃ G : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single k 1) p.2 G ∧
      WeakRegularity Ω N G := by
  let ν : Fin (m+1) := k
  let B : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun x =>
    (-f x -
      ∑ i ∈ Finset.univ.erase ν, ∑ j,
        (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j) -
      ∑ j ∈ Finset.univ.erase ν,
        (a ν j x * g j x ν + fderiv ℝ (a ν j) x (Pi.single ν 1) * p.2 x j) -
      fderiv ℝ (a ν ν) x (Pi.single ν 1) * p.2 x ν) / a ν ν x
  obtain ⟨hB, hdB⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_diagonal_formula hΩ hp ν a (fun i j => (ha i j).1)
    hlam hM hD hpos H hH hcoef f hf hweak g hg hd
  have hpart (i j l) (hi : i ≠ ν) : FunctionWeakRegularity Ω N (fun x =>
      a i j x * g i x l + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j) :=
    ((hgreg i hi).component l |>.scalar_mul (a i j) (ha i j)).add
      ((hpreg.component j).scalar_mul _ ((ha i j).partialDeriv i))
  have ht : FunctionWeakRegularity Ω N (fun x => ∑ i ∈ Finset.univ.erase ν, ∑ j,
      (a i j x * g i x j + fderiv ℝ (a i j) x (Pi.single i 1) * p.2 x j)) := by
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum
    intro i hi
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum
    intro j _
    exact hpart i j j (Finset.mem_erase.mp hi).1
  have hv : FunctionWeakRegularity Ω N (fun x => ∑ j ∈ Finset.univ.erase ν,
      (a ν j x * g j x ν + fderiv ℝ (a ν j) x (Pi.single ν 1) * p.2 x j)) := by
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.finset_sum
    intro j hj
    exact ((hgreg j (Finset.mem_erase.mp hj).1).component ν |>.scalar_mul (a ν j) (ha ν j)).add
      ((hpreg.component j).scalar_mul _ ((ha ν j).partialDeriv ν))
  have hnum := ((hfreg.neg.sub ht).sub hv).sub
    ((hpreg.component ν).scalar_mul _ ((ha ν ν).partialDeriv ν))
  have hBreg : FunctionWeakRegularity Ω N B := by
    have hh := hnum.scalar_mul (fun x => (a ν ν x)⁻¹) hinv
    simpa only [B, coordinateDerivative, div_eq_mul_inv, mul_comm] using hh
  let W : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m :=
    fun x => WithLp.toLp 2 (fun j => if j = ν then B x else g j x ν)
  have hW : MemLp W 2 volume := by
    apply MemLp.of_eval_piLp
    intro j
    by_cases hj : j = ν
    · subst j
      simpa [W, B, ν] using hB
    · simpa [W, hj] using memLp_cell_component (hg j) ν
  have hWreg : FunctionWeakRegularity Ω N W := by
    apply OAI.Analysis.PDE.Weak.FunctionWeakRegularity.of_components
    intro j
    by_cases hj : j = ν
    · subst j
      simpa [W] using hBreg
    · simpa [W, hj] using (hgreg j hj).component ν
  have hdW : HasWeakDirectionalDerivativeOn volume Ω (Pi.single ν 1) p.2 W := by
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.of_scalar_components (Lp.memLp p.2) hW
    intro j
    by_cases hj : j = ν
    · subst j
      simpa [W, B, ν] using hdB
    · simpa [W, hj] using OAI.Analysis.PDE.Weak.H1Zero.mixed_weak_derivative hΩ hp j ν (g j) (hg j) (hd j hj)
  refine ⟨hW.toLp W, ?_, hWreg.toLp hW⟩
  apply hdW.congr_on volume (Eventually.of_forall fun _ _ => rfl)
  filter_upwards [hW.coeFn_toLp] with x hx
  exact fun _ => hx.symm
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.RegularityEntries ===
section
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem smoothBounded_realOperatorEntry
    {A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m}
    (hA : SmoothBounded A) (i j : Fin (m+1)) :
    SmoothBounded (fun x => realOperatorEntry (A x) i j) := by
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  let ev : (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
    ContinuousLinearMap.apply ℝ (OAI.Analysis.PDE.Variational.CellVectors m) (EuclideanSpace.single j 1)
  exact hA.map (pr.comp ev)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Weak.Uniqueness ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem HasWeakDirectionalDerivativeOn.scalar_unique
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {u g h : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hdg : HasWeakDirectionalDerivativeOn volume Ω v u g)
    (hdh : HasWeakDirectionalDerivativeOn volume Ω v u h) :
    ∀ᵐ x ∂volume, x ∈ Ω → g x = h x := by
  have hl : LocallyIntegrableOn (fun x => g x - h x) Ω volume :=
    ((hg.sub hh).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl ?_
  · filter_upwards [hz] with x hx
    exact fun hxs => sub_eq_zero.mp (hx hxs)
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have eg := hdg.scalar_identity volume φ (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hs hsub
  have eh := hdh.scalar_identity volume φ (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hs hsub
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub (μ := volume) (f := fun x => φ x * g x)
    (g := fun x => φ x * h x) (hφ2.integrable_mul hg) (hφ2.integrable_mul hh)]
  have eg' : (∫ x, φ x * g x) = -(∫ x, u x * fderiv ℝ φ x v) := by
    simpa only [mul_comm] using eg
  have eh' : (∫ x, φ x * h x) = -(∫ x, u x * fderiv ℝ φ x v) := by
    simpa only [mul_comm] using eh
  rw [eg', eh', sub_self]
theorem HasWeakDirectionalDerivativeOn.vector_unique
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {u g h : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (hdg : HasWeakDirectionalDerivativeOn volume Ω v u g)
    (hdh : HasWeakDirectionalDerivativeOn volume Ω v u h) :
    ∀ᵐ x ∂volume, x ∈ Ω → g x = h x := by
  have hc (j : Fin (m + 1)) := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.scalar_unique hΩ
    (memLp_cell_component hg j) (memLp_cell_component hh j)
    (hdg.scalar_component j) (hdh.scalar_component j)
  filter_upwards [ae_all_iff.mpr hc] with x hx
  intro hxs
  ext j
  exact hx j hxs
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.DifferentiatedEquation ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem fderiv_cellGradient_comm {φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (v x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient φ) x v =
      OAI.Analysis.PDE.Variational.cellGradient (fun y ↦ fderiv ℝ φ y v) x := by
  ext i
  have hi := ((EuclideanSpace.proj i).hasFDerivAt.comp x
    ((contDiff_cellGradient hφ).differentiable (by simp) x).hasFDerivAt).fderiv
  have he : fderiv ℝ (fun y ↦ OAI.Analysis.PDE.Variational.cellGradient φ y i) x v =
      (fderiv ℝ (OAI.Analysis.PDE.Variational.cellGradient φ) x v) i := by
    exact congrArg (fun L ↦ L v) hi
  rw [← he]
  exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_comm (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) v (Pi.single i 1) x
theorem tsupport_cellGradient_subset (φ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :
    tsupport (OAI.Analysis.PDE.Variational.cellGradient φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport φ)
  intro x hx
  by_contra hn
  apply hx
  ext i
  simp [OAI.Analysis.PDE.Variational.cellGradient, fderiv_of_notMem_tsupport ℝ hn]
theorem WeakDivergenceEquation.differentiate
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    {H Hd : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {f fd : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω H f)
    (hH : HasWeakDirectionalDerivativeOn volume Ω v H Hd)
    (hf : HasWeakDirectionalDerivativeOn volume Ω v f fd) :
    WeakDivergenceEquation Ω Hd fd := by
  intro φ hφ hs hsub
  have hψ : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ φ x v) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hψs : HasCompactSupport (fun x ↦ fderiv ℝ φ x v) := hs.fderiv_apply ℝ v
  have hψsub : tsupport (fun x ↦ fderiv ℝ φ x v) ⊆ Ω := by
    apply Subset.trans (b := tsupport φ) _ hsub
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    apply support_fderiv_subset ℝ
    intro hz
    apply hx
    change fderiv ℝ φ x v = 0
    rw [hz, zero_apply]
  have heH := hH (OAI.Analysis.PDE.Variational.cellGradient φ) ((contDiff_cellGradient hφ).of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    (hasCompactSupport_cellGradient hs) ((tsupport_cellGradient_subset φ).trans hsub)
  have hef := hf φ (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hs hsub
  simp only [RCLike.inner_apply, conj_trivial] at hef
  have hef' : (∫ x, fd x * φ x) = -(∫ x, f x * fderiv ℝ φ x v) := by
    simpa only [mul_comm] using hef
  simp_rw [fderiv_cellGradient_comm hφ] at heH
  rw [hweak _ hψ hψs hψsub] at heH
  exact heH.trans hef'.symm
theorem WeakDivergenceEquation.differentiate_coefficient
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {v : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ 1 A)
    (G Gj : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    {f fd : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (G x)) f)
    (hG : HasWeakDirectionalDerivativeOn volume Ω v G Gj)
    (hf : HasWeakDirectionalDerivativeOn volume Ω v f fd) :
    WeakDivergenceEquation Ω
      (fun x ↦ A x (Gj x) + fderiv ℝ A x v (G x)) fd :=
  hweak.differentiate (hG.operator_apply volume A hA G Gj) hf
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Divergence ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem weak_negative_divergence
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {R : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hR : MemLp R 2 volume) (G : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (hG : ∀ i, MemLp (G i) 2 volume)
    (hder : ∀ i, HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) R (G i)) :
    MemLp (fun x ↦ -∑ i, G i x i) 2 volume ∧
      WeakDivergenceEquation Ω R (fun x ↦ -∑ i, G i x i) := by
  refine ⟨(memLp_finsetSum _ (fun i _ ↦ memLp_cell_component (hG i) i)).neg, ?_⟩
  intro φ hφ hs hsub
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have hD (i : Fin (m + 1)) : MemLp (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) 2 volume :=
    (OAI.Analysis.PDE.Green.continuous_directional (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) _).memLp_of_hasCompactSupport
      (hs.fderiv_apply ℝ _)
  have hi (i : Fin (m + 1)) : Integrable (fun x ↦ R x i * fderiv ℝ φ x (Pi.single i 1)) :=
    (memLp_cell_component hR i).integrable_mul (hD i)
  have hgφ (i : Fin (m + 1)) : Integrable (fun x ↦ G i x i * φ x) :=
    (memLp_cell_component (hG i) i).integrable_mul hφ2
  have hinner (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      inner ℝ (R x) (OAI.Analysis.PDE.Variational.cellGradient φ x) = ∑ i, R x i * fderiv ℝ φ x (Pi.single i 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, OAI.Analysis.PDE.Variational.cellGradient_apply]
    congr 1
    funext i
    ring
  simp_rw [hinner]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  have he : (∑ i, ∫ x, R x i * fderiv ℝ φ x (Pi.single i 1)) =
      -∑ i, ∫ x, G i x i * φ x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hh := (hder i).component i φ (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hs hsub
    linarith
  rw [he]
  simp_rw [neg_mul, Finset.sum_mul]
  rw [integral_neg, integral_finsetSum _ (fun i _ ↦ hgφ i)]
theorem integrable_inner_memLp_test
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hH : MemLp H 2 volume)
    {φ : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ inner ℝ (H x) (φ x)) := by
  apply (integrable_inner_compact_test volume (hH.toLp H) hφ hs).congr
  filter_upwards [hH.coeFn_toLp] with x hx
  rw [hx]
theorem WeakDivergenceEquation.subtract_flux
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {H R : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    {f r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hweak : WeakDivergenceEquation Ω (fun x ↦ H x + R x) f)
    (hRder : WeakDivergenceEquation Ω R r)
    (hH : MemLp H 2 volume) (hR : MemLp R 2 volume)
    (hf : MemLp f 2 volume) (hr : MemLp r 2 volume) :
    WeakDivergenceEquation Ω H (fun x ↦ f x - r x) := by
  intro φ hφ hs hsub
  have hiH := integrable_inner_memLp_test hH
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))) (hasCompactSupport_cellGradient hs)
  have hiR := integrable_inner_memLp_test hR
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))) (hasCompactSupport_cellGradient hs)
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have he := hweak φ hφ hs hsub
  have heR := hRder φ hφ hs hsub
  simp_rw [inner_add_left] at he
  rw [integral_add hiH hiR, heR] at he
  simp_rw [sub_mul]
  rw [integral_sub (f := fun x ↦ f x * φ x) (g := fun x ↦ r x * φ x)
    (hf.integrable_mul hp) (hr.integrable_mul hp)]
  linarith
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.RegularDivergence ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem lp_coeFn_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (u : ι → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    (⇑(∑ i ∈ s, u i)) =ᵐ[volume] fun x ↦ ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E 2 volume
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s, u j), ih] with x hx hy
    simpa only [Finset.sum_insert hi, Pi.add_apply, hy] using hx
theorem weak_negative_divergence_regular
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    (R : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (G : Fin (m + 1) → Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hG : ∀ i, WeakRegularity Ω k (G i))
    (hder : ∀ i, HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) R (G i)) :
    ∃ D : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      WeakRegularity Ω k D ∧ WeakDivergenceEquation Ω R D := by
  let g : Fin (m + 1) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).compLp (G i)
  let D := -(∑ i, g i)
  have hgreg (i : Fin (m + 1)) : WeakRegularity Ω k (g i) :=
    (hG i).map (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hD : WeakRegularity Ω k D :=
    (OAI.Analysis.PDE.Weak.WeakRegularity.finset_sum Finset.univ g (fun i _ ↦ hgreg i)).neg
  have hproj : ∀ᵐ x ∂volume, ∀ i, g i x = G i x i := by
    apply ae_all_iff.mpr
    intro i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp (G i)
  have hDcoe : (D : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) =ᵐ[volume] fun x ↦ -∑ i, G i x i := by
    filter_upwards [Lp.coeFn_neg (∑ i, g i), lp_coeFn_finset_sum Finset.univ g, hproj]
      with x hx hy hz
    change D x = -(∑ i, g i) x at hx
    rw [hx, hy]
    simp only [hz]
  obtain ⟨-, he⟩ := weak_negative_divergence (Lp.memLp R) (fun i ↦ G i)
    (fun i ↦ Lp.memLp (G i)) hder
  refine ⟨D, hD, ?_⟩
  intro φ hφ hs hsub
  rw [he φ hφ hs hsub]
  apply integral_congr_ae
  filter_upwards [hDcoe] with x hx
  rw [hx]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.RegularSource ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem differentiated_equation_regular
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : SmoothBounded A)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    (G : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (Gd : Fin (m + 1) → Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hG : ∀ i, HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) G (Gd i))
    (hGreg : WeakRegularity Ω k G) (hGdreg : ∀ i, WeakRegularity Ω k (Gd i))
    (f fd : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hfdreg : WeakRegularity Ω k fd) (j : Fin (m + 1))
    (hf : HasWeakDirectionalDerivativeOn volume Ω (Pi.single j 1) f fd)
    (hweak : WeakDivergenceEquation Ω (fun x ↦ A x (G x)) f) :
    ∃ F : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
      WeakRegularity Ω k F ∧ WeakDivergenceEquation Ω (fun x ↦ A x (Gd j x)) F := by
  let Aj := coordinateDerivative A j
  have hAj : SmoothBounded Aj := hA.partialDeriv j
  obtain ⟨M, hM⟩ := hA.bound
  obtain ⟨D, hD⟩ := hAj.bound
  have hAji (i : Fin (m + 1)) : SmoothBounded (coordinateDerivative Aj i) := hAj.partialDeriv i
  choose B hB using fun i ↦ (hAji i).bound
  let T := fieldMultiplierCLM (μ := volume) Aj hAj.1.continuous.aestronglyMeasurable (Eventually.of_forall hD)
  let Ti := fun i ↦ fieldMultiplierCLM (μ := volume) (coordinateDerivative Aj i)
    (hAji i).1.continuous.aestronglyMeasurable (Eventually.of_forall (hB i))
  let R := T G
  let Rd := fun i ↦ T (Gd i) + Ti i G
  have hRdreg (i : Fin (m + 1)) : WeakRegularity Ω k (Rd i) :=
    ((hGdreg i).operator_mul Aj hAj hD).add
      (hGreg.operator_mul (coordinateDerivative Aj i) (hAji i) (hB i))
  have hRcoe : (R : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) =ᵐ[volume] fun x ↦ Aj x (G x) :=
    fieldMultiplierCLM_ae Aj hAj.1.continuous.aestronglyMeasurable (Eventually.of_forall hD) G
  have hRder (i : Fin (m + 1)) :
      HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) R (Rd i) := by
    have hr := (hG i).operator_apply volume Aj (hAj.1.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) G (Gd i)
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
    · filter_upwards [hRcoe] with x hx
      exact fun _ ↦ hx.symm
    · filter_upwards [fieldMultiplierCLM_ae Aj hAj.1.continuous.aestronglyMeasurable
        (Eventually.of_forall hD) (Gd i),
        fieldMultiplierCLM_ae (coordinateDerivative Aj i) (hAji i).1.continuous.aestronglyMeasurable
          (Eventually.of_forall (hB i)) G, Lp.coeFn_add (T (Gd i)) (Ti i G)] with x hx hy hz
      intro _
      change Aj x (Gd i x) + fderiv ℝ Aj x (Pi.single i 1) (G x) = Rd i x
      rw [hz]
      change Aj x (Gd i x) + fderiv ℝ Aj x (Pi.single i 1) (G x) = T (Gd i) x + Ti i G x
      rw [hx, hy]
      rfl
  obtain ⟨divR, hdivreg, heR⟩ := weak_negative_divergence_regular R Rd hRdreg hRder
  have heW := hweak.differentiate_coefficient A (hA.1.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) G (Gd j) (hG j) hf
  have heW' : WeakDivergenceEquation Ω (fun x ↦ A x (Gd j x) + R x) fd := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on heW (subset_refl _)
    · filter_upwards [hRcoe] with x hx
      intro _
      rw [hx]
      rfl
    · exact Eventually.of_forall fun _ _ ↦ rfl
  have hAG : MemLp (fun x ↦ A x (Gd j x)) 2 volume :=
    fieldMultiplier_memLp A hA.1.continuous.aestronglyMeasurable (Eventually.of_forall hM) (Gd j)
  have he := heW'.subtract_flux heR hAG (Lp.memLp R) (Lp.memLp fd) (Lp.memLp divR)
  refine ⟨fd - divR, hfdreg.sub hdivreg, ?_⟩
  intro φ hφ hs hsub
  rw [he φ hφ hs hsub]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub fd divR] with x hx
  rw [hx]
  rfl
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Halfspace.Regularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem halfspace_regular_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : SmoothBounded A)
    (hinv : SmoothBounded (fun x => (realOperatorEntry (A x) k k)⁻¹))
    {lam Λ D : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D)
    (hAM : ∀ x, ‖A x‖ ≤ Λ) (hDA : ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hf : WeakRegularity ({x | 0 < x k} ∩ U) N f)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 1) p.2 := by
  let H : Set (OAI.Analysis.PDE.Variational.CellCoordinates m) := {x | 0 < x k}
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_apply k)
  have hAm := fieldMultiplierCLM_ae (μ := volume) A hA.1.continuous.aestronglyMeasurable
    (Eventually.of_forall hAM)
  induction N generalizing U p f with
  | zero =>
    have hem := he.congr_ae (hAm p.2).symm Filter.EventuallyEq.rfl
    obtain ⟨V, hV, hxV, hVU, hder, _⟩ := local_halfspace_H2_near_point k A hA.1
      hlam hΛ hD hAM hDA hell p hp f hU hem x₀ hx₀
    refine ⟨V, hV, hxV, hVU, ?_⟩
    intro j
    obtain ⟨g, hg⟩ := hder j
    exact ⟨g, hg, trivial⟩
  | succ N ih =>
    obtain ⟨U₁, hU₁, hxU₁, hU₁U, hreg⟩ := ih hU p hp f hf.pred he hx₀
    have he₁ : WeakDivergenceEquation (H ∩ U₁) (fun x => A x (p.2 x)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he (inter_subset_inter_right H hU₁U)
        (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun _ _ => rfl)
    have hem := he₁.congr_ae (hAm p.2).symm Filter.EventuallyEq.rfl
    obtain ⟨U₂, hU₂, hxU₂, hU₂₁, _, htan⟩ := local_halfspace_H2_near_point k A hA.1
      hlam hΛ hD hAM hDA hell p hp f hU₁ hem x₀ hxU₁
    have h21 : H ∩ U₂ ⊆ H ∩ U₁ := inter_subset_inter_right H hU₂₁
    have h2U : H ∩ U₂ ⊆ H ∩ U := h21.trans (inter_subset_inter_right H hU₁U)
    have hchoices (j : Fin (m + 1)) : ∃ q : H1Pair m, q ∈ H1Zero H ∧
        (j ≠ k → HasWeakDirectionalDerivativeOn volume (H ∩ U₂) (Pi.single j 1) p.2 q.2) := by
      by_cases hj : j = k
      · exact ⟨p, hp, fun hn => False.elim (hn hj)⟩
      · obtain ⟨q, hq, _, hd⟩ := htan j hj
        exact ⟨q, hq, fun _ => hd⟩
    choose Q hQ hQg using hchoices
    have hbase : WeakRegularity (H ∩ U₁) (N + 1) p.2 := hreg
    choose Gd hGd hGreg using hreg
    have hGd₂ (j) := (hGd j).mono volume h21
    have hGreg₂ (j) := (hGreg j).mono_domain h21
    have he₂ : WeakDivergenceEquation (H ∩ U₂) (fun x => A x (p.2 x)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he h2U (Eventually.of_forall fun _ _ => rfl)
        (Eventually.of_forall fun _ _ => rfl)
    have hnext (j : Fin (m + 1)) : ∃ W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m),
        IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U₂ ∧
          (j ≠ k → WeakRegularity (H ∩ W) (N + 1) (Q j).2) := by
      by_cases hj : j = k
      · exact ⟨U₂, hU₂, hxU₂, subset_rfl, fun hn => False.elim (hn hj)⟩
      obtain ⟨fd, hfd, hfdreg⟩ := hf j
      obtain ⟨F, hF, heF⟩ := differentiated_equation_regular A hA p.2 Gd hGd₂
        (hbase.pred.mono_domain h21) hGreg₂ f fd (hfdreg.mono_domain h2U) j
        (hfd.mono volume h2U) he₂
      have heq := OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.vector_unique (hH.inter hU₂)
        (Lp.memLp (Gd j)) (Lp.memLp (Q j).2) (hGd₂ j) (hQg j hj)
      have heQ : WeakDivergenceEquation (H ∩ U₂) (fun x => A x ((Q j).2 x)) F := by
        apply OAI.Analysis.PDE.Variational.weakEquation_congr_on heF (subset_refl _)
        · filter_upwards [heq] with x hx
          exact fun hxs => congrArg (A x) (hx hxs).symm
        · exact Eventually.of_forall fun _ _ => rfl
      obtain ⟨W, hW, hxW, hWU₂, hWr⟩ := ih hU₂ (Q j) (hQ j) F hF heQ hxU₂
      exact ⟨W, hW, hxW, hWU₂, fun _ => hWr⟩
    choose W hW hxW hWU₂ hWr using hnext
    let V := U₂ ∩ ⋂ j, W j
    have hVU₂ : V ⊆ U₂ := inter_subset_left
    have hVW (j : Fin (m + 1)) : V ⊆ W j := fun x hx => mem_iInter.mp hx.2 j
    have hV : IsOpen V := hU₂.inter (isOpen_iInter_of_finite hW)
    have hxV : x₀ ∈ V := ⟨hxU₂, mem_iInter.mpr hxW⟩
    have hV₂ : H ∩ V ⊆ H ∩ U₂ := inter_subset_inter_right H hVU₂
    have hVU : V ⊆ U := hVU₂.trans (hU₂₁.trans hU₁U)
    have hder (j) (hj : j ≠ k) := (hQg j hj).mono volume hV₂
    have hregular (j) (hj : j ≠ k) :=
      (hWr j hj).mono_domain (inter_subset_inter_right H (hVW j))
    have heV : WeakDivergenceEquation (H ∩ V) (fun x => A x (p.2 x)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he (inter_subset_inter_right H hVU)
        (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun _ _ => rfl)
    obtain ⟨gn, hgn, hgnreg⟩ := OAI.Analysis.PDE.Weak.H1Zero.normal_gradient_regular (hH.inter hV) hp k (N + 1)
      (fun i j x => realOperatorEntry (A x) i j)
      (fun i j => smoothBounded_realOperatorEntry hA i j) hinv hlam
      (fun i j x => (realOperatorEntry_norm_le (A x) i j).trans (hAM x))
      (fun i j l x => (realOperatorEntry_derivative_norm_le A (hA.1.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) i j l x).trans (hDA x))
      (fun x => realOperatorEntry_diagonal_lower (A x) (hell x) k)
      (fun x => A x (p.2 x))
      (fieldMultiplier_memLp A hA.1.continuous.aestronglyMeasurable (Eventually.of_forall hAM) p.2)
      (fun x i => realOperatorEntry_apply (A x) (p.2 x) i) f (Lp.memLp f) heV
      (fun j => (Q j).2) (fun j => Lp.memLp (Q j).2) hder
      ((hbase.mono_domain (hV₂.trans h21)).function)
      ((hf.mono_domain (inter_subset_inter_right H hVU)).function)
      (fun j hj => (hregular j hj).function)
    refine ⟨V, hV, hxV, hVU, ?_⟩
    intro j
    by_cases hj : j = k
    · subst j
      exact ⟨gn, hgn, hgnreg⟩
    · exact ⟨(Q j).2, hder j hj, hregular j hj⟩
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.ValueRegularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem H1Zero.value_regular_of_gradient_regular
    {Ω Ω₀ : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {p : H1Pair m} (hp : p ∈ H1Zero Ω₀)
    {N : ℕ} (hgrad : WeakRegularity Ω N p.2) : WeakRegularity Ω (N + 1) p.1 := by
  intro j
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).toContinuousLinearMap
  let pr : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e
  refine ⟨pr.compLp p.2, ?_, hgrad.map pr⟩
  intro φ hφ hs hsub
  have he := OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp j φ hφ hs
  have hleft : (∫ x, (pr.compLp p.2) x * φ x) = ∫ x, p.2 x j * φ x := by
    apply integral_congr_ae
    filter_upwards [pr.coeFn_compLp p.2] with x hx
    rw [hx]
    rfl
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hleft.trans he
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Halfspace.Smooth ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem halfspace_smooth_regular_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hK : IsCompact K)
    (A₀ : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hfixed : ∀ x ∉ K, A x = A₀)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (hf : WeakRegularity ({x | 0 < x k} ∩ U) N f)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 1) p.2 ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 2) p.1 := by
  have hAb := smoothBounded_of_eq_const_off_compact hA hK A₀ hfixed
  obtain ⟨Λ, hΛ⟩ := hAb.bound
  obtain ⟨D, hD0, hD⟩ := exists_fderiv_bound_of_eq_const_off_compact hA hK A₀ hfixed
  have hi : SmoothBounded (fun x => (realOperatorEntry (A x) k k)⁻¹) :=
    smoothBounded_inv_of_eq_const_off_compact (contDiff_realOperatorEntry A hA k k)
      (fun x => ne_of_gt (hlam.trans_le (realOperatorEntry_diagonal_lower (A x) (hell x) k)))
      hK (realOperatorEntry A₀ k k) (fun x hx => by rw [hfixed x hx])
  obtain ⟨V, hV, hxV, hVU, hr⟩ := halfspace_regular_near_point k A hAb hi hlam
    ((norm_nonneg _).trans (hΛ 0)) hD0 hΛ hD hell N hU p hp f hf he hx₀
  exact ⟨V, hV, hxV, hVU, hr, OAI.Analysis.PDE.Weak.H1Zero.value_regular_of_gradient_regular hp hr⟩
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.SmoothRegularity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem smooth_scalar_weak_derivative
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin (m + 1)) :
    HasWeakDirectionalDerivative volume (Pi.single j 1) f (coordinateDerivative f j) := by
  intro φ hφ hs
  simpa only [coordinateDerivative, RCLike.inner_apply, conj_trivial, mul_comm] using
    OAI.Analysis.PDE.Green.integral_directional_by_parts hφ hf hs (Pi.single j 1)
theorem weakRegularity_of_smooth_compact
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ) :
    WeakRegularity Ω k ((hf.continuous.memLp_of_hasCompactSupport hs).toLp f) := by
  induction k generalizing f with
  | zero => trivial
  | succ k ih =>
    intro j
    have hd := contDiff_coordinateDerivative hf j
    have hds : HasCompactSupport (coordinateDerivative f j) := hs.fderiv_apply ℝ _
    let g : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
      (hd.continuous.memLp_of_hasCompactSupport hds).toLp (coordinateDerivative f j)
    refine ⟨g, ?_, ih hd hds⟩
    apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume
      (smooth_scalar_weak_derivative (hf.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) j).on
    · filter_upwards [(hf.continuous.memLp_of_hasCompactSupport hs).coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm
    · filter_upwards [(hd.continuous.memLp_of_hasCompactSupport hds).coeFn_toLp] with x hx
      exact fun _ ↦ hx.symm
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Halfspace.LocalSmooth ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem halfspace_local_smooth_regular_near_point
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀ x ∈ U, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ {x | 0 < x k} ∩ U → f x = g x)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 1) p.2 ∧
      WeakRegularity ({x | 0 < x k} ∩ V) (N + 2) p.1 := by
  obtain ⟨θ, U₀, hU₀, hxU₀, hU₀U, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hU hx₀
  let B := ellipticExtension A θ lam
  have hB : ContDiff ℝ ∞ B := (ellipticExtension_smoothBounded hA hθ hθs lam).1
  have hBe : ∀ y z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B y z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  have hfixed : ∀ y ∉ tsupport θ, B y = lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m) := by
    intro y hy
    simp [B, ellipticExtension, image_eq_zero_of_notMem_tsupport hy]
  let gθ := fun y => θ y * g y
  have hgθ : ContDiff ℝ ∞ gθ := hθ.mul hg
  have hsθ : HasCompactSupport gθ := hθs.mul_right
  let fθ : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    (hgθ.continuous.memLp_of_hasCompactSupport hsθ).toLp gθ
  have hfθ : WeakRegularity ({x | 0 < x k} ∩ U₀) N fθ :=
    weakRegularity_of_smooth_compact hgθ hsθ _ N
  have heB : WeakDivergenceEquation ({x | 0 < x k} ∩ U₀) (fun y => B y (p.2 y)) fθ := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he (inter_subset_inter_right _ hU₀U)
    · apply Eventually.of_forall
      intro y hy
      rw [show B y = A y from ellipticExtension_eq lam (hθone y hy.2)]
    · filter_upwards [hfg, (hgθ.continuous.memLp_of_hasCompactSupport hsθ).coeFn_toLp] with y hy hz
      intro hyU
      rw [hz, hy ⟨hyU.1, hU₀U hyU.2⟩]
      change θ y * g y = g y
      rw [hθone y hyU.2, one_mul]
  obtain ⟨V, hV, hxV, hVU₀, hr, hv⟩ := halfspace_smooth_regular_near_point k B hB hθs
    (lam • ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m)) hfixed hlam hBe N hU₀ p hp fθ hfθ heB hxU₀
  exact ⟨V, hV, hxV, hVU₀.trans hU₀U, hr, hv⟩
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.LocalProduct ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.operator_apply_larger_domain
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω V : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (hAs : tsupport A ⊆ V)
    (u g : Lp E 2 μ) (hg : HasWeakDirectionalDerivativeOn μ (Ω ∩ V) v u g) :
    HasWeakDirectionalDerivativeOn μ Ω v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  intro φ hφ hs hφΩ
  let adj : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let B : X → E := fun x ↦ adj (A x) (φ x)
  let C : X → E := fun x ↦ adj (fderiv ℝ A x v) (φ x)
  let D : X → E := fun x ↦ adj (A x) (fderiv ℝ φ x v)
  have hB : ContDiff ℝ 1 B := (adj.contDiff.comp hA).clm_apply hφ
  have hBs : HasCompactSupport B := hasCompactSupport_operator_apply _ hs
  have hBsubV : tsupport B ⊆ V := by
    apply Subset.trans ?_ hAs
    apply closure_minimal _ (isClosed_tsupport A)
    intro x hx
    by_contra hn
    apply hx
    change adj (A x) (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero, zero_apply]
  have hBsubΩ : tsupport B ⊆ Ω := by
    apply Subset.trans ?_ hφΩ
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hn
    apply hx
    change adj (A x) (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero]
  have hBsub : tsupport B ⊆ Ω ∩ V := fun x hx => ⟨hBsubΩ hx, hBsubV hx⟩
  have hC : Continuous C := by
    have hDA := hA.continuous_fderiv one_ne_zero
    dsimp [C]
    fun_prop
  have hD : Continuous D := by
    have hDφ := hφ.continuous_fderiv one_ne_zero
    dsimp [D]
    fun_prop
  have hCs : HasCompactSupport C := hasCompactSupport_operator_apply _ hs
  have hDs : HasCompactSupport D := hasCompactSupport_operator_apply _ (hs.fderiv_apply ℝ v)
  have hder (x : X) : fderiv ℝ B x v = C x + D x := by
    have ha := adj.hasFDerivAt.comp x (hA.differentiable one_ne_zero x).hasFDerivAt
    have hb := (ha.clm_apply (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    simpa [B, C, D, ContinuousLinearMap.comp_apply, add_comm] using congrArg (fun L ↦ L v) hb
  have hbint := integrable_inner_compact_test μ g hB.continuous hBs
  have hcint := integrable_inner_compact_test μ u hC hCs
  have hdint := integrable_inner_compact_test μ u hD hDs
  have he := hg B hB hBs hBsub
  simp_rw [hder, inner_add_right] at he
  rw [integral_add hcint hdint] at he
  have hleft (x : X) :
      inner ℝ (A x (g x) + fderiv ℝ A x v (u x)) (φ x) =
        inner ℝ (g x) (B x) + inner ℝ (u x) (C x) := by
    rw [inner_add_left]
    exact congrArg₂ (· + ·)
      ((A x).adjoint_inner_right (g x) (φ x)).symm
      ((fderiv ℝ A x v).adjoint_inner_right (u x) (φ x)).symm
  have hright (x : X) : inner ℝ (A x (u x)) (fderiv ℝ φ x v) =
      inner ℝ (u x) (D x) := ((A x).adjoint_inner_right (u x) (fderiv ℝ φ x v)).symm
  simp_rw [hleft, hright]
  rw [integral_add hbint hcint]
  linarith
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.SupportedRegularity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
public def SupportedRegularityOn (Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    ℕ → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) u g ∧
          SupportedRegularityOn Ω K k g
omit [CompleteSpace E] in
theorem SupportedRegularityOn.support {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularityOn Ω K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1
omit [CompleteSpace E] in
theorem SupportedRegularityOn.add {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularityOn Ω K k u) (hv : SupportedRegularityOn Ω K k v) :
    SupportedRegularityOn Ω K k (u + v) := by
  induction k generalizing u v with
  | zero =>
    filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
    intro hn
    rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
      intro hn
      rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
    intro i
    obtain ⟨g, hd, hg⟩ := hu.2 i
    obtain ⟨w, he, hw⟩ := hv.2 i
    exact ⟨g + w, hd.add_Lp volume he, ih hg hw⟩
theorem WeakRegularity.compact_operator_mul_on
    {Ω V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity (Ω ∩ V) k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : ContDiff ℝ ∞ A)
    (hs : HasCompactSupport A) (hK : tsupport A ⊆ K) (hΩ : tsupport A ⊆ V)
    {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) :
    SupportedRegularityOn Ω K k
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) u) := by
  induction k generalizing A u M with
  | zero =>
    filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
      (Eventually.of_forall hM) u] with x hx
    intro hn
    rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
        (Eventually.of_forall hM) u] with x hx
      intro hn
      rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    have hAi := contDiff_coordinateDerivative hA i
    have hAs : HasCompactSupport (coordinateDerivative A i) := hs.fderiv_apply ℝ _
    have hAsub : tsupport (coordinateDerivative A i) ⊆ tsupport A :=
      tsupport_fderiv_apply_subset ℝ _
    obtain ⟨D, hD⟩ := (smoothBounded_of_hasCompactSupport hAi hAs).bound
    let ag := fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) g
    let du := fieldMultiplierCLM (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
      (Eventually.of_forall hD) u
    refine ⟨ag + du, ?_, ?_⟩
    · have hr := (hd.operator_apply_larger_domain volume A (hA.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hΩ u g)
      apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) u] with x hx
        exact fun _ ↦ hx.symm
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) g,
          fieldMultiplierCLM_ae (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
            (Eventually.of_forall hD) u, Lp.coeFn_add ag du] with x hx hy hz
        intro _
        rw [hz]
        change A x (g x) + fderiv ℝ A x (Pi.single i 1) (u x) = ag x + du x
        rw [hx, hy]
        rfl
    · exact (ih (u := g) hg A hA hs hK hΩ hM).add
        (ih (u := u) hu.pred (coordinateDerivative A i) hAi hAs
          (hAsub.trans hK) (hAsub.trans hΩ) hD)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.DerivativeFamily ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def supportedDerivativeChoiceOn (Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) (i : Fin (m + 1)) :
    Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) := by
  classical
  exact if h : SupportedRegularityOn Ω K (k + 1) u then Classical.choose (h.2 i) else 0
omit [CompleteSpace E] in
theorem supportedDerivativeChoiceOn_spec {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularityOn Ω K (k + 1) u) (i : Fin (m + 1)) :
    HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) u (supportedDerivativeChoiceOn Ω K k u i) ∧
      SupportedRegularityOn Ω K k (supportedDerivativeChoiceOn Ω K k u i) := by
  unfold supportedDerivativeChoiceOn
  rw [dif_pos hu]
  exact Classical.choose_spec (hu.2 i)
public def weakDerivativeWordOn (Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))
  | [] => u
  | i :: α => supportedDerivativeChoiceOn Ω K (k - (α.length + 1)) (weakDerivativeWordOn Ω K k u α) i
omit [CompleteSpace E] in
theorem weakDerivativeWordOn_regular {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularityOn Ω K k u) (α : List (Fin (m + 1))) (hα : α.length ≤ k) :
    SupportedRegularityOn Ω K (k - α.length) (weakDerivativeWordOn Ω K k u α) := by
  induction α with
  | nil => simpa only [weakDerivativeWordOn, List.length_nil, Nat.sub_zero] using hu
  | cons i α ih =>
    have hlt : α.length < k := hα
    have ht : α.length ≤ k := hlt.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    have hr := ih ht
    rw [heq] at hr
    exact (supportedDerivativeChoiceOn_spec hr i).2
omit [CompleteSpace E] in
theorem supportedRegularityOn_derivative_family {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularityOn Ω K k u) :
    ∃ U : List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)), U [] = u ∧
      (∀ α, α.length ≤ k → ∀ᵐ x ∂volume, x ∉ K → U α x = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (U α) (U (i :: α))) := by
  refine ⟨weakDerivativeWordOn Ω K k u, rfl, ?_, ?_⟩
  · intro α hα
    exact (weakDerivativeWordOn_regular hu α hα).support
  · intro α hα i
    have hr := weakDerivativeWordOn_regular hu α hα.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    rw [heq] at hr
    have hd := (supportedDerivativeChoiceOn_spec hr i).1
    exact hd
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.InteriorRegularity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem interior_regular_near_point
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : SmoothBounded A) {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) (hf : WeakRegularity Ω k f)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      H1Regularity V (k + 1) p := by
  induction k generalizing Ω p f with
  | zero =>
    obtain ⟨V, hV, hxV, hsub, hd⟩ := interior_H1_derivatives_near_point
      A (hA.1.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hlam hΩ hell p hp f he hx
    refine ⟨V, hV, hxV, hsub, ?_⟩
    intro i
    obtain ⟨q, hq, hdv, hdg⟩ := hd i
    exact ⟨q, hq, hdv, hdg, trivial⟩
  | succ k ih =>
    obtain ⟨U, hU, hxU, hUΩ, hreg⟩ := ih hΩ hell p hp f hf.pred he hx
    have hgradreg := OAI.Analysis.PDE.Weak.H1Regularity.gradient hreg
    choose Q hQ hQv hQg hQr using hreg
    have heU : WeakDivergenceEquation U (fun y ↦ A y (p.2 y)) f :=
      OAI.Analysis.PDE.Variational.weakEquation_congr_on he hUΩ (Eventually.of_forall fun _ _ ↦ rfl)
        (Eventually.of_forall fun _ _ ↦ rfl)
    have hnext (j : Fin (m + 1)) :
        ∃ W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
          H1Regularity W (k + 1) (Q j) := by
      obtain ⟨fd, hfd, hfdreg⟩ := hf j
      obtain ⟨F, hF, heF⟩ := differentiated_equation_regular A hA p.2
        (fun i ↦ (Q i).2) hQg hgradreg.pred (fun i ↦ (hQr i).gradient)
        f fd (hfdreg.mono_domain hUΩ) j (hfd.mono volume hUΩ) heU
      exact ih hU (fun y hy z ↦ hell y (hUΩ hy) z) (Q j) (hQ j) F hF heF hxU
    choose W hW hxW hWU hWr using hnext
    let V := U ∩ ⋂ j, W j
    have hVU : V ⊆ U := inter_subset_left
    have hVW (j : Fin (m + 1)) : V ⊆ W j := fun y hy ↦ mem_iInter.mp hy.2 j
    refine ⟨V, hU.inter (isOpen_iInter_of_finite hW), ⟨hxU, mem_iInter.mpr hxW⟩,
      hVU.trans hUΩ, ?_⟩
    intro j
    exact ⟨Q j, hQ j, (hQv j).mono volume hVU, (hQg j).mono volume hVU,
      (hWr j).mono_domain (hVW j)⟩
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.SmoothInterior ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem smooth_interior_regular_near_point
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧
      H1Regularity V (k + 1) p := by
  obtain ⟨θ, U, hU, hxU, hUΩ, hθ, hθs, hθsub, hθrange, hθone⟩ :=
    exists_cutoff_with_open_plateau hΩ hx
  let B := ellipticExtension A θ lam
  have hB : SmoothBounded B := ellipticExtension_smoothBounded hA hθ hθs lam
  have hBe : ∀ y z, lam * ‖z‖ ^ 2 ≤ inner ℝ (B y z) z :=
    ellipticExtension_elliptic hθrange hθsub hell
  let gθ := fun y ↦ θ y * g y
  have hgθ : ContDiff ℝ ∞ gθ := hθ.mul hg
  have hsθ : HasCompactSupport gθ := hθs.mul_right
  let fθ : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    (hgθ.continuous.memLp_of_hasCompactSupport hsθ).toLp gθ
  have hfθ : WeakRegularity U k fθ := weakRegularity_of_smooth_compact hgθ hsθ U k
  have heB : WeakDivergenceEquation U (fun y ↦ B y (p.2 y)) fθ := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he hUΩ
    · apply Eventually.of_forall
      intro y hy
      rw [show B y = A y from ellipticExtension_eq lam (hθone y hy)]
    · filter_upwards [hfg, (hgθ.continuous.memLp_of_hasCompactSupport hsθ).coeFn_toLp] with y hy hz
      intro hyU
      rw [hz, hy (hUΩ hyU)]
      change θ y * g y = g y
      rw [hθone y hyU, one_mul]
  obtain ⟨V, hV, hxV, hVU, hreg⟩ := interior_regular_near_point B hB hlam k hU
    (fun y _ z ↦ hBe y z) p hp fθ hfθ heB hxU
  exact ⟨V, hV, hxV, hVU.trans hUΩ, hreg⟩
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.LocalFamily ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem weakRegularity_local_family_on
    {Ω V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ V)
    {k : ℕ} {u : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity (Ω ∩ V) k u) :
    ∃ (W K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (U : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧ IsCompact K ∧ K ⊆ V ∧
      (∀ᵐ y ∂volume, y ∈ W → U [] y = u y) ∧
      (∀ α, α.length ≤ k → ∀ᵐ y ∂volume, y ∉ K → U α y = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivativeOn volume Ω (Pi.single i 1) (U α) (U (i :: α))) := by
  obtain ⟨η, W, hW, hxW, hWV, hη, hηs, hηsub, _, hηone⟩ :=
    exists_cutoff_with_open_plateau hV hx
  let A : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ →L[ℝ] ℝ := fun y => η y • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiff ℝ ∞ A := hη.smul contDiff_const
  have hAs : HasCompactSupport A := hηs.smul_right
  have hAsub : tsupport A ⊆ tsupport η := tsupport_smul_subset_left η _
  obtain ⟨M, hM⟩ := (smoothBounded_of_hasCompactSupport hA hAs).bound
  let v := fieldMultiplierCLM (μ := volume) A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u
  have hv : SupportedRegularityOn Ω (tsupport η) k v :=
    hu.compact_operator_mul_on A hA hAs hAsub (hAsub.trans hηsub) hM
  obtain ⟨U, hU, hUs, hUd⟩ := supportedRegularityOn_derivative_family hv
  refine ⟨W, tsupport η, U, hW, hxW, hWV, hηs, hηsub, ?_, hUs, hUd⟩
  rw [hU]
  filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u] with y hy
  intro hyW
  rw [hy]
  change η y * u y = u y
  rw [hηone y hyW, one_mul]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Halfspace.Family ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem halfspace_smooth_derivative_family
    (k : Fin (m + 1)) (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀ x ∈ U, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ {x | 0 < x k} ∩ U → f x = g x)
    (he : WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x => A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ (V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (F : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ᵐ y ∂volume, y ∈ V → F [] y = p.1 y) ∧
      (∀ α, α.length ≤ N + 2 → ∀ᵐ y ∂volume, y ∉ K → F α y = 0) ∧
      (∀ α, α.length < N + 2 → ∀ i,
        HasWeakDirectionalDerivativeOn volume {x | 0 < x k} (Pi.single i 1) (F α) (F (i :: α))) := by
  obtain ⟨W, hW, hxW, hWU, _, hr⟩ := halfspace_local_smooth_regular_near_point
    k A hA hlam N hU hell p hp f g hg hfg he hx₀
  obtain ⟨V, K, F, hV, hxV, hVW, hK, hKW, hF, hs, hd⟩ :=
    weakRegularity_local_family_on hW hxW hr
  exact ⟨V, K, F, hV, hxV, hVW.trans hWU, hK, hKW.trans hWU, hF, hs, hd⟩
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.Normed.Function.Sobolev.HalfspaceRegularity ===
section
open Set Filter _root_.MeasureTheory
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev
open OAI.Analysis.PDE.Weak OAI.Analysis.PDE.Variational
theorem halfspace_weak_solution_contDiff_representative
    {m : ℕ} (k : Fin (m + 1))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (q : ℕ) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀x ∈ U, ∀z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : OAI.Analysis.PDE.Weak.H1Pair m) (hp : p ∈ OAI.Analysis.PDE.Weak.H1Zero {x | 0 < x k})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐx, x ∈ {x | 0 < x k} ∩ U → f x = g x)
    (he : OAI.Analysis.PDE.Weak.WeakDivergenceEquation ({x | 0 < x k} ∩ U) (fun x ↦ A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃(V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiff ℝ q w ∧
      ∀ᵐx, x ∈ {x | 0 < x k} ∩ V → p.1 x = w x := by
  obtain ⟨V,K,F,hV,hxV,hVU,hK,_hKU,hFeq,hFs,hFd⟩ :=
    OAI.Analysis.PDE.Weak.halfspace_smooth_derivative_family k A hA hlam (m + q) hU hell p hp f g hg hfg he hx₀
  obtain ⟨w,hw,hweq⟩ := exists_contDiff_halfspace_representative_of_compact_L2_derivatives
    k (show m + 1 + q < m + q + 2 by omega) F hK hFs hFd
  refine ⟨V,w,hV,hxV,hVU,hw,?_⟩
  filter_upwards [hFeq,hweq] with x hxF hxw
  intro hx
  exact (hxF hx.2).symm.trans (hxw hx.1)
end OAI.Analysis.Normed.Function.Sobolev
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.BoundaryTraceBox ===
section
noncomputable section
open Set _root_.MeasureTheory
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def traceLower (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1)) (r t : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  Function.update (fun i ↦ x i - r) j t
public def traceUpper (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1)) (r t : ℝ) : OAI.Analysis.PDE.Variational.CellCoordinates m :=
  Function.update (fun i ↦ x i + r) j t
theorem traceLower_le_traceUpper (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s t : ℝ} (hr : 0 ≤ r) (hst : s ≤ t) : traceLower x j r s ≤ traceUpper x j r t := by
  intro i
  by_cases hij : i = j
  · subst i
    simpa [traceLower, traceUpper] using hst
  · simp only [traceLower, traceUpper, Function.update_of_ne hij]
    linarith
theorem traceBox_volume (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s t : ℝ} (hr : 0 ≤ r) (hst : s ≤ t) :
    volume.real (Icc (traceLower x j r s) (traceUpper x j r t)) = (t - s) * (2 * r) ^ m := by
  rw [Measure.real, Real.volume_Icc_pi_toReal (traceLower_le_traceUpper x j hr hst),
    Fin.prod_univ_succAbove _ j]
  simp only [traceLower, traceUpper, Function.update_self]
  have h (i : Fin m) : j.succAbove i ≠ j := j.succAbove_ne i
  simp only [Function.update_of_ne (h _)]
  simp_rw [show ∀ i : Fin m, x (j.succAbove i) + r - (x (j.succAbove i) - r) = 2 * r by
    intro i; ring]
  simp
theorem traceBox_subset_closedBall (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    (hx : x j = 0) {r s t : ℝ} (hr : 0 ≤ r) (hs : -r ≤ s) (ht : t ≤ r) :
    Icc (traceLower x j r s) (traceUpper x j r t) ⊆ Metric.closedBall x r := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hlo := hy.1 i
  have hhi := hy.2 i
  by_cases hij : i = j
  · subst i
    simp only [traceLower, traceUpper, Function.update_self] at hlo hhi
    simp only [Pi.sub_apply, hx, sub_zero]
    exact ⟨hs.trans hlo, hhi.trans ht⟩
  · simp only [traceLower, traceUpper, Function.update_of_ne hij] at hlo hhi
    simp only [Pi.sub_apply]
    constructor <;> linarith
theorem traceBox_positive (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s t : ℝ} (hs : 0 < s) :
    Icc (traceLower x j r s) (traceUpper x j r t) ⊆ {y | 0 < y j} := by
  intro y hy
  have hlo := hy.1 j
  simp only [traceLower, Function.update_self] at hlo
  exact hs.trans_le hlo
theorem traceBox_mono_lower (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (j : Fin (m + 1))
    {r s s' t : ℝ} (hss : s ≤ s') :
    Icc (traceLower x j r s') (traceUpper x j r t) ⊆
      Icc (traceLower x j r s) (traceUpper x j r t) := by
  apply Icc_subset_Icc _ le_rfl
  intro i
  by_cases hij : i = j
  · subst i
    simpa [traceLower] using hss
  · simp [traceLower, hij]
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.BoundaryTraceEnergy ===
section
noncomputable section
open Set _root_.MeasureTheory
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Green
variable {m : ℕ}
theorem cell_weighted_energy_lower
    (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b) (j : Fin (m + 1))
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (a j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) =
      -(∫ x in Icc a b, 2 * u x * (x j - b j) * fderiv ℝ u x (Pi.single j 1)) := by
  let F : Fin (m + 1) → OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ :=
    fun i x ↦ if i = j then x j - b j else 0
  have hF : ∀ i, ContDiff ℝ 1 (F i) := by
    intro i
    by_cases hi : i = j
    · subst i
      simpa [F] using (contDiff_apply ℝ ℝ j).sub
        (contDiff_const : ContDiff ℝ 1 (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ b j))
    · simpa only [F, if_neg hi] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : OAI.Analysis.PDE.Variational.CellCoordinates m ↦ (0 : ℝ)))
  have hdF (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      (∑ i, fderiv ℝ (F i) x (Pi.single i 1)) = 1 := by
    have hj : HasFDerivAt (F j)
        (ContinuousLinearMap.proj j : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) x := by
      simpa [F] using
        (ContinuousLinearMap.proj j : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ).hasFDerivAt.sub_const (b j)
    rw [Finset.sum_eq_single j]
    · rw [hj.fderiv]
      simp
    · intro i _ hij
      simp [F, hij]
    · simp
  have hdu (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
      fderiv ℝ (fun y ↦ u y ^ 2) x (Pi.single j 1) =
        2 * u x * fderiv ℝ u x (Pi.single j 1) := by
    rw [((hu.differentiable one_ne_zero x).hasFDerivAt.pow 2).fderiv]
    simp
  have hid := OAI.Analysis.PDE.Green.integral_product_divergence_box a b hab F hF (hu.pow 2) (by
    intro i y hy
    by_cases hij : i = j
    · subst i
      simp [F, hzero y hy]
    · simp [F, hij])
  simp only [hdF, mul_one] at hid
  convert hid using 2
  congr 1
  funext x
  simp only [F, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hdu]
  ring
theorem cell_poincare_lower
    (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b) (j : Fin (m + 1))
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContDiff ℝ 1 u)
    (hzero : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
      u (j.insertNth (a j) y) = 0) :
    (∫ x in Icc a b, u x ^ 2) ≤
      4 * (b j - a j) ^ 2 * (∫ x in Icc a b, (fderiv ℝ u x (Pi.single j 1)) ^ 2) := by
  let d := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hd : Continuous d := OAI.Analysis.PDE.Green.continuous_directional hu (Pi.single j 1)
  have hsq : IntegrableOn (fun x ↦ u x ^ 2) (Icc a b) :=
    (hu.continuous.pow 2).integrableOn_Icc
  have hdsq : IntegrableOn (fun x ↦ d x ^ 2) (Icc a b) := (hd.pow 2).integrableOn_Icc
  have hw : IntegrableOn (fun x ↦ -(2 * u x * (x j - b j) * d x)) (Icc a b) :=
    ((((continuous_const.mul hu.continuous).mul ((continuous_apply j).sub continuous_const)).mul
      hd).neg).integrableOn_Icc
  have hbnd (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (hx : x ∈ Icc a b) :
      -(2 * u x * (x j - b j) * d x) ≤
        (1 / 2 : ℝ) * u x ^ 2 + 2 * (b j - a j) ^ 2 * d x ^ 2 := by
    have ht : 0 ≤ b j - x j := sub_nonneg.mpr (hx.2 j)
    have htL : b j - x j ≤ b j - a j := sub_le_sub_left (hx.1 j) _
    have hL : (x j - b j) ^ 2 ≤ (b j - a j) ^ 2 := by
      nlinarith [pow_le_pow_left₀ ht htL 2]
    have hs := sq_nonneg (u x + 2 * (x j - b j) * d x)
    have hm := mul_le_mul_of_nonneg_right hL (sq_nonneg (d x))
    nlinarith
  have hi := setIntegral_mono_on hw
    ((hsq.const_mul (1 / 2 : ℝ)).add (hdsq.const_mul (2 * (b j - a j) ^ 2)))
    measurableSet_Icc hbnd
  simp only [Pi.add_apply] at hi
  rw [integral_neg, ← cell_weighted_energy_lower a b hab j hu hzero,
    integral_add (hsq.const_mul (1 / 2 : ℝ))
      (hdsq.const_mul (2 * (b j - a j) ^ 2)), integral_const_mul, integral_const_mul] at hi
  change (∫ x in Icc a b, u x ^ 2) ≤
    4 * (b j - a j) ^ 2 * (∫ x in Icc a b, d x ^ 2)
  linarith
section Indicator
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X}
public def indicatorL2 (s : Set X) (hs : MeasurableSet s) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  fieldMultiplierCLM (s.indicator fun _ ↦ ContinuousLinearMap.id ℝ E)
    (aestronglyMeasurable_const.indicator hs)
    (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ s
      · simpa only [indicator_of_mem hx] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
      · simp only [indicator_of_notMem hx, norm_zero, zero_le_one])
theorem indicatorL2_ae (s : Set X) (hs : MeasurableSet s) (u : Lp E 2 μ) :
    indicatorL2 s hs u =ᵐ[μ] s.indicator u := by
  filter_upwards [fieldMultiplierCLM_ae (s.indicator fun _ ↦ ContinuousLinearMap.id ℝ E)
    (aestronglyMeasurable_const.indicator hs) (M := 1)
    (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ s
      · simpa only [indicator_of_mem hx] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
      · simp only [indicator_of_notMem hx, norm_zero, zero_le_one]) u] with x hx
  rw [show indicatorL2 s hs u x = (s.indicator fun _ ↦ ContinuousLinearMap.id ℝ E) x (u x) from hx]
  by_cases hxs : x ∈ s <;> simp [hxs]
end Indicator
section IndicatorEnergy
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure X}
theorem norm_sq_indicatorL2
    (s : Set X) (hs : MeasurableSet s) (u : Lp E 2 μ) :
    ‖indicatorL2 s hs u‖ ^ 2 = ∫ x in s, ‖u x‖ ^ 2 ∂μ := by
  have hn : ‖indicatorL2 s hs u‖ ^ 2 = ∫ x, ‖indicatorL2 s hs u x‖ ^ 2 ∂μ := by
    simpa only [Lp.toLp_coeFn] using OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral (Lp.memLp (indicatorL2 s hs u))
  rw [hn]
  calc
    _ = ∫ x, s.indicator (fun y ↦ ‖u y‖ ^ 2) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [indicatorL2_ae s hs u] with x hx
      rw [hx]
      by_cases hxs : x ∈ s <;> simp [hxs]
    _ = _ := integral_indicator hs
end IndicatorEnergy
theorem H1Zero.strip_energy
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b) (ha : a j = 0) :
    (∫ x in Icc a b, (p.1 x) ^ 2) ≤ 4 * (b j) ^ 2 * ‖p.2‖ ^ 2 := by
  have hc : IsClosed {q : H1Pair m |
      ‖indicatorL2 (Icc a b) measurableSet_Icc q.1‖ ^ 2 ≤ 4 * (b j) ^ 2 * ‖q.2‖ ^ 2} :=
    isClosed_le (((indicatorL2 (Icc a b) measurableSet_Icc).continuous.comp continuous_fst).norm.pow 2)
      (continuous_const.mul (continuous_snd.norm.pow 2))
  have hbound : ‖indicatorL2 (Icc a b) measurableSet_Icc p.1‖ ^ 2 ≤
      4 * (b j) ^ 2 * ‖p.2‖ ^ 2 := by
    apply closure_minimal (s := smoothH1Graph {x | 0 < x j}) _ hc hp
    rintro q ⟨u, hu, hs, hsub, rfl⟩
    change ‖indicatorL2 (Icc a b) measurableSet_Icc (smoothH1Pair u hu hs).1‖ ^ 2 ≤ _
    rw [norm_sq_indicatorL2]
    have hv : (∫ x in Icc a b, ‖(smoothH1Pair u hu hs).1 x‖ ^ 2) =
        ∫ x in Icc a b, u x ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (smoothH1Pair_value_ae u hu hs)] with x hx
      simp only [hx, Real.norm_eq_abs, sq_abs]
    rw [hv]
    have hz : ∀ y ∈ Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
        u (j.insertNth (a j) y) = 0 := by
      intro y _
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have hh := hsub h
      simp [ha] at hh
    have hP := cell_poincare_lower a b hab j (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hz
    rw [ha, sub_zero] at hP
    refine hP.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hd : Integrable (fun x ↦ ‖OAI.Analysis.PDE.Variational.cellGradient u x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm
        ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).aestronglyMeasurable)).mp
        ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
          (hasCompactSupport_cellGradient hs))
    calc
      _ ≤ ∫ x in Icc a b, ‖OAI.Analysis.PDE.Variational.cellGradient u x‖ ^ 2 := by
        apply setIntegral_mono_on
          ((OAI.Analysis.PDE.Green.continuous_directional (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) _).pow 2).integrableOn_Icc
          hd.integrableOn measurableSet_Icc
        intro x _
        simpa only [Real.norm_eq_abs, sq_abs, OAI.Analysis.PDE.Variational.cellGradient, WithLp.ofLp_toLp, Pi.pow_apply] using
          pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (OAI.Analysis.PDE.Variational.cellGradient u x) j) 2
      _ ≤ ∫ x, ‖OAI.Analysis.PDE.Variational.cellGradient u x‖ ^ 2 :=
        setIntegral_le_integral hd (ae_of_all _ fun x ↦ sq_nonneg _)
      _ = ‖(smoothH1Pair u hu hs).2‖ ^ 2 := by
        symm
        exact OAI.Analysis.PDE.Variational.norm_sq_toLp_eq_integral
          ((OAI.Analysis.PDE.Variational.continuous_cellGradient (hu.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))).memLp_of_hasCompactSupport
            (hasCompactSupport_cellGradient hs))
  rw [norm_sq_indicatorL2] at hbound
  simpa only [Real.norm_eq_abs, sq_abs] using hbound
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.BoundaryTrace ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem H1Zero.halfspace_boundary_value_zero_within
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hxU : x₀ ∈ U) (hxj : x₀ j = 0)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousWithinAt u {x | 0 < x j} x₀)
    (heq : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → p.1 x = u x) :
    u x₀ = 0 := by
  by_contra hne
  let c : ℝ := (u x₀) ^ 2 / 2
  have hc : 0 < c := half_pos (sq_pos_of_ne_zero hne)
  have hclt : c < (u x₀) ^ 2 := by dsimp [c]; nlinarith [sq_pos_of_ne_zero hne]
  have hn : {x : OAI.Analysis.PDE.Variational.CellCoordinates m | c < (u x) ^ 2} ∈ 𝓝[{x | 0 < x j}] x₀ :=
    (hu.pow 2).eventually (Ioi_mem_nhds hclt)
  obtain ⟨O, hO, hOsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hO (hU.mem_nhds hxU))
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hclosed : ∀ x ∈ Metric.closedBall x₀ r, 0 < x j → x ∈ U ∧ c ≤ (u x) ^ 2 := by
    intro x hx hxpos
    have hxb : x ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by dsimp [r]; linarith)
    have ht := hball hxb
    exact ⟨ht.2, (hOsub ⟨ht.1, hxpos⟩).le⟩
  let D : ℝ := c * (2 * r) ^ m / 2
  have hD : 0 < D := by dsimp [D]; positivity
  let G : ℝ := ‖p.2‖ ^ 2
  have hG : 0 ≤ G := sq_nonneg _
  let t : ℝ := min r (D / (8 * (G + 1)))
  have ht : 0 < t := lt_min hr (div_pos hD (by positivity))
  have htr : t ≤ r := min_le_left _ _
  have htD : t * (8 * (G + 1)) ≤ D :=
    (le_div_iff₀ (by positivity : 0 < 8 * (G + 1))).mp (min_le_right _ _)
  let a₀ := traceLower x₀ j r 0
  let a₁ := traceLower x₀ j r (t / 2)
  let b := traceUpper x₀ j r t
  have hab : a₀ ≤ b := traceLower_le_traceUpper x₀ j hr.le ht.le
  have hsmall : Icc a₁ b ⊆ Icc a₀ b := traceBox_mono_lower x₀ j (by positivity)
  have hsmallball : Icc a₁ b ⊆ Metric.closedBall x₀ r :=
    traceBox_subset_closedBall x₀ j hxj hr.le (by linarith) htr
  have hsmallpos : Icc a₁ b ⊆ {x | 0 < x j} := traceBox_positive x₀ j (half_pos ht)
  have hpint : Integrable (fun x ↦ (p.1 x) ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p.1)).mp (Lp.memLp p.1)
  have hmass : volume.real (Icc a₁ b) * c ≤ ∫ x in Icc a₁ b, (p.1 x) ^ 2 := by
    calc
      _ = ∫ _x in Icc a₁ b, c := by simp [Measure.real, smul_eq_mul]
      _ ≤ _ := by
        apply integral_mono_ae (continuous_const.integrableOn_Icc) hpint.integrableOn
        filter_upwards [ae_restrict_of_ae heq, ae_restrict_mem measurableSet_Icc] with x hx hxs
        have hl := hclosed x (hsmallball hxs) (hsmallpos hxs)
        rw [hx ⟨hsmallpos hxs, hl.1⟩]
        exact hl.2
  have hmono : (∫ x in Icc a₁ b, (p.1 x) ^ 2) ≤ ∫ x in Icc a₀ b, (p.1 x) ^ 2 :=
    setIntegral_mono_set hpint.integrableOn (ae_of_all _ fun x ↦ sq_nonneg _)
      (ae_of_all _ fun _ hx ↦ hsmall hx)
  have hupper := OAI.Analysis.PDE.Weak.H1Zero.strip_energy j hp a₀ b hab (by simp [a₀, traceLower])
  have hvolume : volume.real (Icc a₁ b) = (t - t / 2) * (2 * r) ^ m :=
    traceBox_volume x₀ j hr.le (by linarith)
  rw [hvolume] at hmass
  have hmain : t * D ≤ 4 * t ^ 2 * G := by
    calc
      _ = ((t - t / 2) * (2 * r) ^ m) * c := by dsimp [D]; ring
      _ ≤ _ := by simpa only [b, traceUpper, Function.update_self, G] using
        hmass.trans (hmono.trans hupper)
  have hcancel : D ≤ 4 * t * G := by nlinarith
  nlinarith
theorem H1Zero.halfspace_boundary_value_zero
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hxU : x₀ ∈ U) (hxj : x₀ j = 0)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousAt u x₀)
    (heq : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → p.1 x = u x) :
    u x₀ = 0 :=
  OAI.Analysis.PDE.Weak.H1Zero.halfspace_boundary_value_zero_within j hp hU hxU hxj hu.continuousWithinAt heq
theorem H1Zero.halfspace_boundary_zero_on
    (j : Fin (m + 1)) {p : H1Pair m} (hp : p ∈ H1Zero {x | 0 < x j})
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousOn u U)
    (heq : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → p.1 x = u x) :
    ∀ x ∈ U, x j = 0 → u x = 0 := by
  intro x hx hxj
  exact OAI.Analysis.PDE.Weak.H1Zero.halfspace_boundary_value_zero j hp hU hx hxj
    (hu.continuousAt (hU.mem_nhds hx)) heq
theorem H1Zero.halfspace_boundary_value_zero_of_subset
    (j : Fin (m + 1)) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : Ω ⊆ {x | 0 < x j}) {p : H1Pair m} (hp : p ∈ H1Zero Ω)
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hxU : x₀ ∈ U) (hxj : x₀ j = 0)
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousAt u x₀)
    (heq : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → p.1 x = u x) :
    u x₀ = 0 := by
  have hp' : p ∈ H1Zero {x | 0 < x j} := by
    apply closure_mono (s := smoothH1Graph Ω) (t := smoothH1Graph {x | 0 < x j}) _ hp
    rintro q ⟨v, hv, hs, hsub, rfl⟩
    exact ⟨v, hv, hs, hsub.trans hΩ, rfl⟩
  exact OAI.Analysis.PDE.Weak.H1Zero.halfspace_boundary_value_zero j hp' hU hxU hxj hu heq
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Gradient ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem H1Zero.gradient_component_eq_of_value_eq
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero univ) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ 1 u)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → p.1 x = u x) (j : Fin (m + 1)) :
    ∀ᵐ x ∂volume, x ∈ Ω → p.2 x j = fderiv ℝ u x (Pi.single j 1) := by
  let du := fun x ↦ fderiv ℝ u x (Pi.single j 1)
  have hdu : Continuous du := OAI.Analysis.PDE.Green.continuous_directional hu _
  have hpj : MemLp (fun x ↦ p.2 x j) 2 volume := memLp_cell_component (Lp.memLp p.2) j
  have hlocal : LocallyIntegrableOn (fun x ↦ p.2 x j - du x) Ω volume :=
    ((hpj.locallyIntegrable (by norm_num)).locallyIntegrableOn Ω).sub
      (hdu.locallyIntegrable.locallyIntegrableOn Ω)
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal ?_
  · filter_upwards [hz] with x hx
    exact fun hxs ↦ sub_eq_zero.mp (hx hxs)
  intro φ hφ hs hsub
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hs
  have hi : Integrable (fun x ↦ φ x * p.2 x j) :=
    hφ2.integrable_mul hpj
  have hd : Integrable (fun x ↦ φ x * du x) :=
    (hφ.continuous.mul hdu).integrable_of_hasCompactSupport hs.mul_right
  have he := OAI.Analysis.PDE.Weak.H1Zero.weak_derivative hp j φ hφ1 hs
  have he' := OAI.Analysis.PDE.Green.integral_directional_by_parts (μ := volume) hφ1 hu hs (Pi.single j 1)
  have hv : (∫ x, p.1 x * fderiv ℝ φ x (Pi.single j 1)) =
      ∫ x, u x * fderiv ℝ φ x (Pi.single j 1) := by
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    by_cases hxs : x ∈ tsupport φ
    · rw [hx (hsub hxs)]
    · have hdφ : fderiv ℝ φ x = 0 := by
        by_contra hn
        exact hxs ((support_fderiv_subset ℝ) hn)
      simp [hdφ]
  rw [hv] at he
  simp only [smul_eq_mul, mul_sub]
  rw [integral_sub hi hd]
  have he'' : (∫ x, φ x * p.2 x j) = -(∫ x, u x * fderiv ℝ φ x (Pi.single j 1)) := by
    simpa only [mul_comm] using he
  have hu' : (∫ x, φ x * du x) = -(∫ x, u x * fderiv ℝ φ x (Pi.single j 1)) := by
    simpa only [du, mul_comm] using he'
  rw [he'', hu', sub_self]
theorem H1Zero.gradient_eq_of_value_eq
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {p : H1Pair m}
    (hp : p ∈ H1Zero univ) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ 1 u)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → p.1 x = u x) :
    ∀ᵐ x ∂volume, x ∈ Ω → p.2 x = OAI.Analysis.PDE.Variational.cellGradient u x := by
  have hcomp := fun j ↦ OAI.Analysis.PDE.Weak.H1Zero.gradient_component_eq_of_value_eq hΩ hp u hu heq j
  filter_upwards [ae_all_iff.mpr hcomp] with x hx
  intro hxs
  ext j
  exact hx j hxs
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Divergence ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
public def classicalDivergence (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) : ℝ :=
  ∑ i : Fin (m + 1), fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1)
theorem continuous_classicalDivergence {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hH : ContDiff ℝ 1 H) : Continuous (classicalDivergence H) := by
  apply continuous_finsetSum
  intro i _
  exact OAI.Analysis.PDE.Green.continuous_directional
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hH) _
theorem classicalDivergence_weak_equation {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m}
    (hH : ContDiff ℝ 1 H) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    WeakDivergenceEquation Ω H (fun x ↦ -classicalDivergence H x) := by
  intro φ hφ hs hsub
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))
  have hHi (i : Fin (m + 1)) : ContDiff ℝ 1 (fun y ↦ H y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hH
  have hi (i : Fin (m + 1)) :
      Integrable (fun x ↦ H x i * fderiv ℝ φ x (Pi.single i 1)) :=
    ((hHi i).continuous.mul (OAI.Analysis.PDE.Green.continuous_directional hφ1 _)).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ _).mul_left
  have hdi (i : Fin (m + 1)) :
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1) * φ x) :=
    ((OAI.Analysis.PDE.Green.continuous_directional (hHi i) _).mul hφ.continuous).integrable_of_hasCompactSupport
      hs.mul_left
  have hinner (x : OAI.Analysis.PDE.Variational.CellCoordinates m) : inner ℝ (H x) (OAI.Analysis.PDE.Variational.cellGradient φ x) =
      ∑ i, H x i * fderiv ℝ φ x (Pi.single i 1) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, OAI.Analysis.PDE.Variational.cellGradient_apply]
    congr 1
    funext i
    ring
  simp_rw [hinner]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  have he : (∑ i, ∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) =
      -∑ i, ∫ x, fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1) * φ x := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hh := OAI.Analysis.PDE.Green.integral_directional_by_parts (μ := volume) hφ1 (hHi i) hs (Pi.single i 1)
    have hh' : (∫ x, fderiv ℝ (fun y ↦ H y i) x (Pi.single i 1) * φ x) =
        -(∫ x, H x i * fderiv ℝ φ x (Pi.single i 1)) := by
      simpa only [mul_comm] using hh
    linarith
  rw [he]
  simp_rw [classicalDivergence, neg_mul, Finset.sum_mul]
  rw [integral_neg, integral_finsetSum _ (fun i _ ↦ hdi i)]
theorem WeakDivergenceEquation.classical_eq
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} (hH : ContDiff ℝ 1 H)
    {f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hf : Continuous f)
    (he : WeakDivergenceEquation Ω H f) :
    ∀ x ∈ Ω, -classicalDivergence H x = f x := by
  have hd := continuous_classicalDivergence hH
  have hlocal : LocallyIntegrableOn (fun x ↦ -classicalDivergence H x - f x) Ω volume :=
    (hd.neg.sub hf).locallyIntegrable.locallyIntegrableOn Ω
  have hz : ∀ᵐ x ∂volume, x ∈ Ω → -classicalDivergence H x - f x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
    intro φ hφ hs hsub
    have hi : Integrable (fun x ↦ φ x * -classicalDivergence H x) :=
      (hφ.continuous.mul hd.neg).integrable_of_hasCompactSupport hs.mul_right
    have hj : Integrable (fun x ↦ φ x * f x) :=
      (hφ.continuous.mul hf).integrable_of_hasCompactSupport hs.mul_right
    have heq := classicalDivergence_weak_equation hH Ω φ hφ hs hsub
    rw [he φ hφ hs hsub] at heq
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub hi hj]
    have heq' : (∫ x, φ x * -classicalDivergence H x) = ∫ x, φ x * f x := by
      simpa only [mul_comm] using heq.symm
    exact sub_eq_zero.mpr heq'
  have hae : (fun x ↦ -classicalDivergence H x) =ᵐ[volume.restrict Ω] f := by
    change ∀ᵐ x ∂volume.restrict Ω, -classicalDivergence H x = f x
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hz] with x hx
    exact fun hy ↦ sub_eq_zero.mp (hx hy)
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae hΩ hd.neg.continuousOn hf.continuousOn
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Equation ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem contDiff_one_cellGradient {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (OAI.Analysis.PDE.Variational.cellGradient u) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ 1 (fun x ↦ fderiv ℝ u x (Pi.single i 1))
  exact (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
theorem classical_equation_of_H1_representative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ 1 A)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : Continuous g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ 2 u)
    (hpu : ∀ᵐ x ∂volume, x ∈ Ω → p.1 x = u x) :
    (∀ᵐ x ∂volume, x ∈ Ω → p.2 x = OAI.Analysis.PDE.Variational.cellGradient u x) ∧
      ∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) x = g x := by
  have hgrad := OAI.Analysis.PDE.Weak.H1Zero.gradient_eq_of_value_eq hΩ hp u (hu.of_le (by norm_num)) hpu
  refine ⟨hgrad, ?_⟩
  have he' : WeakDivergenceEquation Ω (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) g := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he (subset_refl _)
    · filter_upwards [hgrad] with x hx
      intro hxs
      rw [hx hxs]
    · filter_upwards [hfg] with x hx
      exact fun hxs ↦ (hx hxs).symm
  exact he'.classical_eq hΩ (hA.clm_apply (contDiff_one_cellGradient hu)) hg
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.BoundaryClassical ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem halfspace_weak_solution_classical_dirichlet
    (j : Fin (m + 1))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (q : ℕ) (hq : 2 ≤ q) {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (hell : ∀ x ∈ U, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero {x | 0 < x j})
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ U → f x = g x)
    (he : WeakDivergenceEquation ({x | 0 < x j} ∩ U) (fun x ↦ A x (p.2 x)) f)
    {x₀ : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx₀ : x₀ ∈ U) :
    ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ContDiff ℝ q w ∧
      (∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ V → p.1 x = w x) ∧
      (∀ᵐ x ∂volume, x ∈ {x | 0 < x j} ∩ V → p.2 x = OAI.Analysis.PDE.Variational.cellGradient w x) ∧
      (∀ x ∈ {x | 0 < x j} ∩ V,
        -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient w y)) x = g x) ∧
      (∀ x ∈ V, x j = 0 → w x = 0) := by
  obtain ⟨V, w, hV, hxV, hVU, hw, heq⟩ :=
    OAI.Analysis.Normed.Function.Sobolev.halfspace_weak_solution_contDiff_representative
      j A hA hlam q hU hell p hp f g hg hfg he hx₀
  have hpall : p ∈ H1Zero univ := by
    apply closure_mono (s := smoothH1Graph {x | 0 < x j}) (t := smoothH1Graph univ) _ hp
    rintro v ⟨u, hu, hs, _, rfl⟩
    exact ⟨u, hu, hs, subset_univ _, rfl⟩
  have hsub : {x | 0 < x j} ∩ V ⊆ {x | 0 < x j} ∩ U :=
    fun _ hx ↦ ⟨hx.1, hVU hx.2⟩
  have heV : WeakDivergenceEquation ({x | 0 < x j} ∩ V) (fun x ↦ A x (p.2 x)) f := by
    intro φ hφ hs hφV
    exact he φ hφ hs (hφV.trans hsub)
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by exact_mod_cast hq)
  obtain ⟨hgrad, hpde⟩ := classical_equation_of_H1_representative
    ((isOpen_lt continuous_const (continuous_apply j)).inter hV)
    A (hA.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) p hpall f g hg.continuous
    (hfg.mono fun x hx hxs ↦ hx (hsub hxs)) heV w hw2 heq
  exact ⟨V, w, hV, hxV, hVU, hw, heq, hgrad, hpde,
    OAI.Analysis.PDE.Weak.H1Zero.halfspace_boundary_zero_on j hp hV hw.continuous.continuousOn heq⟩
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.Chart.Regularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem chart_weak_solution_classical
    (k : Fin (m+1)) {U V Ω W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hU : IsOpen U) (hV : IsOpen V) (hΩ : IsOpen Ω) (hW : IsOpen W)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z)
    (hflat : ∀ y ∈ U, G y ∈ Ω ↔ 0 < y k)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ z ∈ V, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    (p : H1Pair m) (hp : p ∈ H1Zero (V ∩ Ω))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (he : WeakDivergenceEquation (W ∩ Ω) (fun z => A z (p.2 z)) g)
    (q : ℕ) (hq : 2 ≤ q) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ U) (hxW : G x ∈ W) :
    ∃ (O : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ContDiff ℝ q u ∧
      (∀ᵐ y ∂volume, y ∈ {y | 0 < y k} ∩ O → p.1 (G y) = u y) ∧
      (∀ y ∈ O, y k = 0 → u y = 0) := by
  obtain ⟨T, hTv, hTg, hT0⟩ := exists_chartH1Pullback hU hV hUb hVb hG hP hGU hPV hPG hGP
  let p' := T p
  have hp' : p' ∈ H1Zero {y | 0 < y k} := by
    have hpt := hT0 (V ∩ Ω) inter_subset_left p hp
    apply closure_mono (s := smoothH1Graph (U ∩ G ⁻¹' (V ∩ Ω)))
      (t := smoothH1Graph {y | 0 < y k}) _ hpt
    rintro a ⟨v, hv, hvs, hvsub, rfl⟩
    refine ⟨v, hv, hvs, ?_, rfl⟩
    intro y hy
    have hh := hvsub hy
    exact (hflat y hh.1).mp hh.2.2
  have hgrad : ∀ᵐ y ∂volume, y ∈ U → p'.2 y = chartGradientMap G y (p.2 (G y)) := by
    filter_upwards [hTg p] with y hy
    intro hyU
    simpa only [indicator_of_mem hyU] using hy
  obtain ⟨Ue, w, lam', hUe, hxUe, hUeU, hw, hlam', hwe, hBe⟩ :=
    exists_chart_local_ellipticity hU hG hP hGU hPG A hlam hell hx
  let U₀ := Ue ∩ G ⁻¹' W
  let V₀ := V ∩ P ⁻¹' U₀
  have hU₀ : IsOpen U₀ := hUe.inter (hW.preimage hG.continuous)
  have hV₀ : IsOpen V₀ := hV.inter (hU₀.preimage hP.continuous)
  have hU₀U : U₀ ⊆ U := inter_subset_left.trans hUeU
  have hx₀ : x ∈ U₀ := ⟨hxUe, hxW⟩
  have hG₀ : MapsTo G U₀ V₀ := by
    intro y hy
    exact ⟨hGU (hU₀U hy), by simpa only [mem_preimage, hPG y (hU₀U hy)] using hy⟩
  have hP₀ : MapsTo P V₀ U₀ := fun _ hz => hz.2
  have hV₀W : V₀ ⊆ W := by
    intro z hz
    have hh : G (P z) ∈ W := hz.2.2
    simpa only [hGP z hz.1] using hh
  have he₀ : WeakDivergenceEquation (V₀ ∩ Ω) (fun z => A z (p.2 z)) g := by
    intro φ hφ hs hsub
    exact he φ hφ hs (hsub.trans (fun z hz => ⟨hV₀W hz.1, hz.2⟩))
  have htrans := chart_weakDivergenceEquation hU₀ hV₀ hΩ
    (hVb.subset inter_subset_left) hG hP hG₀ hP₀
    (fun y hy => hPG y (hU₀U hy)) (fun z hz => hGP z hz.1) A p p' g w
    (fun y hy => hwe y hy.1)
    (hgrad.mono (fun y hy hz => hy (hU₀U hz))) he₀
  have hdom : U₀ ∩ G ⁻¹' Ω = {y | 0 < y k} ∩ U₀ := by
    ext y
    exact ⟨fun hy => ⟨(hflat y (hU₀U hy.1)).mp hy.2, hy.1⟩,
      fun hy => ⟨hy.2, (hflat y (hU₀U hy.2)).mpr hy.1⟩⟩
  rw [hdom] at htrans
  obtain ⟨θ, U₁, hU₁, hxU₁, hU₁₀, hθ, hθs, _, _, hθone⟩ :=
    exists_cutoff_with_open_plateau hU₀ hx₀
  let g' := fun y => w y * g (G y)
  have hg' : ContDiff ℝ ∞ g' := hw.mul (hg.comp hG)
  have hfmem : MemLp (fun y => θ y * g' y) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
    (hθ.mul hg').continuous.memLp_of_hasCompactSupport hθs.mul_right
  let f' := hfmem.toLp (fun y => θ y * g' y)
  have hfg : ∀ᵐ y ∂volume, y ∈ {y | 0 < y k} ∩ U₁ → f' y = g' y := by
    filter_upwards [hfmem.coeFn_toLp] with y hy
    intro hyU
    rw [hy, hθone y hyU.2, one_mul]
  have he' : WeakDivergenceEquation ({y | 0 < y k} ∩ U₁)
      (fun y => chartCoefficient A G P w y (p'.2 y)) f' := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on htrans (inter_subset_inter_right _ hU₁₀)
    · exact Eventually.of_forall (fun _ _ => rfl)
    · exact hfg
  obtain ⟨O, u, hO, hxO, hO₁, hu, hval, _, _, hzero⟩ :=
    halfspace_weak_solution_classical_dirichlet k (chartCoefficient A G P w)
      (contDiff_chartCoefficient hA hG hP hw) hlam' q hq hU₁
      (fun y hy => hBe y (hU₁₀ hy).1) p' hp' f' g' hg' hfg he' hxU₁
  refine ⟨O, u, hO, hxO, hO₁.trans (hU₁₀.trans hU₀U), hu, ?_, hzero⟩
  filter_upwards [hTv p, hval] with y hy hv
  intro hyO
  have hyU := hU₀U (hU₁₀ (hO₁ hyO.2))
  have hpv : p'.1 y = p.1 (G y) := by simpa only [indicator_of_mem hyU] using hy
  exact hpv.symm.trans (hv hyO)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.NormalCoordinates ===
section
noncomputable section
open Set
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem continuousLinearForm_exists_pivot (g : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ k : Fin (m+1), g (Pi.single k 1) ≠ 0 := by
  by_contra hn
  push Not at hn
  apply hg
  ext y
  have hy : y = ∑ j, y j • Pi.single j 1 := by
    ext j
    simp [Pi.single_apply]
  rw [hy, map_sum]
  simp only [map_smul, hn, smul_zero, Finset.sum_const_zero, zero_apply]
theorem exists_coordinate_normalizer (g : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (k : Fin (m+1)) (L : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m),
      ∀ y, (L y) k = -g y := by
  obtain ⟨k, hk⟩ := continuousLinearForm_exists_pivot g hg
  let e : OAI.Analysis.PDE.Variational.CellCoordinates m := Pi.single k 1
  let p : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ := ContinuousLinearMap.proj k
  let A : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m :=
    ContinuousLinearMap.id ℝ _ + (-g - p).smulRight e
  let B : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m :=
    ContinuousLinearMap.id ℝ _ + ((g e)⁻¹ • (-p - g)).smulRight e
  have hA (y) : A y = y + (-g y - y k) • e := rfl
  have hB (y) : B y = y + ((g e)⁻¹ * (-y k - g y)) • e := rfl
  have he : e k = 1 := by simp [e]
  have hge : g e ≠ 0 := hk
  have hab (y) : A (B y) = y := by
    rw [hA, hB]
    simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply, he, mul_one]
    have hc : - (g y + (g e)⁻¹ * (-y k - g y) * g e) -
        (y k + (g e)⁻¹ * (-y k - g y)) = -((g e)⁻¹ * (-y k - g y)) := by
      field_simp
      ring
    rw [hc, neg_smul, add_neg_cancel_right]
  have hba (y) : B (A y) = y := by
    rw [hB, hA]
    simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply, he, mul_one]
    have hc : (g e)⁻¹ * (-(y k + (-g y - y k)) -
        (g y + (-g y - y k) * g e)) = -(-g y - y k) := by
      field_simp
      ring
    rw [hc, neg_smul, add_neg_cancel_right]
  let L : OAI.Analysis.PDE.Variational.CellCoordinates m ≃L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m :=
    { toLinearEquiv :=
        { toLinearMap := A.toLinearMap
          invFun := B
          left_inv := hba
          right_inv := hab }
      continuous_toFun := A.continuous
      continuous_invFun := B.continuous }
  refine ⟨k, L, ?_⟩
  intro y
  change (A y) k = -g y
  rw [hA]
  simp only [Pi.add_apply, Pi.smul_apply, he, smul_eq_mul, mul_one]
  ring
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.SmoothChart ===
section
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Elliptic
variable {m : ℕ}
theorem exists_smooth_boundary_chart
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (hreg : fderiv ℝ r x ≠ 0) :
    ∃ (k : Fin (m+1)) (U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m),
      IsOpen U ∧ IsOpen V ∧ Bornology.IsBounded U ∧ Bornology.IsBounded V ∧
      0 ∈ U ∧ x ∈ V ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧ P x = 0 ∧
      MapsTo G U V ∧ MapsTo P V U ∧
      (∀ y ∈ U, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) ∧
      (∀ y ∈ U, r (G y) - r x = -y k) := by
  let g := fderiv ℝ r x
  obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp (OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top g hreg) 1
  let P₀ := OAI.Analysis.PDE.Elliptic.flatteningMap r x g w
  have hP₀ : ContDiff ℝ ∞ P₀ := OAI.Analysis.PDE.Elliptic.contDiff_flatteningMap hr x g w
  have hP₀x : P₀ x = 0 := OAI.Analysis.PDE.Elliptic.flatteningMap_base r x g w
  have hdP₀ : HasFDerivAt P₀ (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellCoordinates m)) x :=
    OAI.Analysis.PDE.Elliptic.hasFDerivAt_flatteningMap (hr.differentiable (by simp) x).hasFDerivAt w
  obtain ⟨G₀, R, V, hG₀, hR, hV, hVb, hxV, hG₀0, hG₀V, hP₀U, hPG, hGP⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_smooth_inverse_chart P₀ hP₀ x hP₀x hdP₀
  obtain ⟨k, L, hL⟩ := exists_coordinate_normalizer g hreg
  let U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m) := L.symm ⁻¹' ball 0 R
  let G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m := fun y => G₀ (L.symm y)
  let P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m := fun z => L (P₀ z)
  have hUb : Bornology.IsBounded U := by
    apply ((isCompact_closedBall (0 : OAI.Analysis.PDE.Variational.CellCoordinates m) R).image L.continuous).isBounded.subset
    intro y hy
    exact ⟨L.symm y, ball_subset_closedBall hy, L.apply_symm_apply y⟩
  refine ⟨k, U, V, G, P, isOpen_ball.preimage L.symm.continuous, hV, hUb, hVb,
    ?_, hxV, hG₀.comp L.symm.contDiff, L.contDiff.comp hP₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change L.symm 0 ∈ ball 0 R
    simpa only [map_zero] using (mem_ball_self hR : (0 : OAI.Analysis.PDE.Variational.CellCoordinates m) ∈ ball 0 R)
  · simpa only [G, map_zero] using hG₀0
  · simp only [P, hP₀x, map_zero]
  · exact fun y hy => hG₀V hy
  · intro z hz
    change L.symm (L (P₀ z)) ∈ ball 0 R
    simpa only [L.symm_apply_apply] using hP₀U hz
  · intro y hy
    change L (P₀ (G₀ (L.symm y))) = y
    rw [hPG _ hy, L.apply_symm_apply]
  · intro z hz
    change G₀ (L.symm (L (P₀ z))) = z
    rw [L.symm_apply_apply, hGP _ hz]
  · intro y hy
    have he := OAI.Analysis.PDE.Elliptic.flatteningMap_level r x g w hw (G₀ (L.symm y))
    change g (P₀ (G₀ (L.symm y))) = r (G y) - r x at he
    rw [hPG _ hy] at he
    have hn := hL (L.symm y)
    rw [L.apply_symm_apply] at hn
    linarith
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.CurvedRegularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem curved_boundary_weak_solution_classical
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hW : IsOpen W)
    (hell : ∀ z ∈ W, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    (p : H1Pair m) (hp : p ∈ H1Zero {z | r z < 0})
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (he : WeakDivergenceEquation (W ∩ {z | r z < 0}) (fun z => A z (p.2 z)) g)
    (q : ℕ) (hq : 2 ≤ q) {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hx : x ∈ W) (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0) :
    ∃ (O : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen O ∧ x ∈ O ∧ O ⊆ W ∧ ContDiff ℝ q u ∧
      (∀ᵐ z ∂volume, z ∈ {z | r z < 0} ∩ O → p.1 z = u z) ∧
      (∀ z ∈ O, r z = 0 → u z = 0) := by
  obtain ⟨k, U, V, G, P, hU, hV, hUb, hVb, h0U, hxV, hG, hP, hG0, hPx,
    hGU, hPV, hPG, hGP, hlevel⟩ := exists_smooth_boundary_chart r hr x hreg
  let U₀ := U ∩ G ⁻¹' W
  let V₀ := V ∩ W
  have hU₀ : IsOpen U₀ := hU.inter (hW.preimage hG.continuous)
  have hV₀ : IsOpen V₀ := hV.inter hW
  have hxV₀ : x ∈ V₀ := ⟨hxV, hx⟩
  have h0U₀ : (0 : OAI.Analysis.PDE.Variational.CellCoordinates m) ∈ U₀ := ⟨h0U, by simpa only [mem_preimage, hG0] using hx⟩
  have hG₀ : MapsTo G U₀ V₀ := fun _ hy => ⟨hGU hy.1, hy.2⟩
  have hP₀ : MapsTo P V₀ U₀ := by
    intro z hz
    exact ⟨hPV hz.1, by simpa only [mem_preimage, hGP z hz.1] using hz.2⟩
  have hflat : ∀ y ∈ U₀, G y ∈ {z | r z < 0} ↔ 0 < y k := by
    intro y hy
    have hh := hlevel y hy.1
    rw [hrx, sub_zero] at hh
    change r (G y) < 0 ↔ _
    rw [hh]
    exact neg_neg_iff_pos
  obtain ⟨η, W₀, hW₀, hxW₀, hW₀V₀, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hV₀ hxV₀
  have hηM : ∀ z, |η z| ≤ 1 := by
    intro z
    rw [abs_of_nonneg (hηrange z).1]
    exact (hηrange z).2
  obtain ⟨K, hK⟩ := (hasCompactSupport_cellGradient hηs).exists_bound_of_continuous
    (OAI.Analysis.PDE.Variational.continuous_cellGradient (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))))
  let p' := cutoffH1Pair η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hK p
  have hp' : p' ∈ H1Zero (V₀ ∩ {z | r z < 0}) :=
    OAI.Analysis.PDE.Weak.H1Zero.cutoff hp η hη hηM hK (fun z hz => ⟨hηsub hz.1, hz.2⟩)
  have hp'eq := OAI.Analysis.PDE.Variational.cutoffH1Pair_eq_on W₀ hW₀ η (hη.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hηM hK hηone p
  have hΩ : IsOpen {z | r z < 0} := isOpen_lt hr.continuous continuous_const
  have he' : WeakDivergenceEquation (W₀ ∩ {z | r z < 0}) (fun z => A z (p'.2 z)) g := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he (fun z hz => ⟨(hW₀V₀ hz.1).2, hz.2⟩)
    · filter_upwards [hp'eq] with z hz
      intro hzW
      rw [(hz hzW.1).2]
    · exact Eventually.of_forall (fun _ _ => rfl)
  obtain ⟨O₀, u₀, hO₀, h0O₀, hO₀U₀, hu₀, heq₀, hzero₀⟩ :=
    chart_weak_solution_classical k hU₀ hV₀ hΩ hW₀
      (hUb.subset inter_subset_left) (hVb.subset inter_subset_left) hG hP hG₀ hP₀
      (fun y hy => hPG y hy.1) (fun z hz => hGP z hz.1) hflat A hA hlam
      (fun z hz => hell z hz.2) p' hp' g hg he' q hq h0U₀ (by rwa [hG0])
  let O := (V₀ ∩ P ⁻¹' O₀) ∩ W₀
  let u := u₀ ∘ P
  have hO : IsOpen O := (hV₀.inter (hO₀.preimage hP.continuous)).inter hW₀
  have hxO : x ∈ O := ⟨⟨hxV₀, by simpa only [mem_preimage, hPx] using h0O₀⟩, hxW₀⟩
  have hback := chart_quasiMeasurePreserving volume hV₀ hU₀ (hUb.subset inter_subset_left)
    hP.continuous (hG.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hP₀ hG₀ (fun z hz => hGP z hz.1) (fun y hy => hPG y hy.1)
  have heqback := (ae_restrict_iff' hV₀.measurableSet).mp (hback.ae heq₀)
  refine ⟨O, u, hO, hxO, fun z hz => hz.1.1.2, hu₀.comp (hP.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))), ?_, ?_⟩
  · filter_upwards [heqback, hp'eq] with z hz hz'
    intro hzO
    have hzV₀ : z ∈ V₀ := hzO.2.1.1
    have hpz : P z ∈ U₀ := hP₀ hzV₀
    have hpzk : 0 < (P z) k := (hflat (P z) hpz).mp (by simpa only [hGP z hzV₀.1] using hzO.1)
    have hh := hz hzV₀ ⟨hpzk, hzO.2.1.2⟩
    rw [hGP z hzV₀.1] at hh
    exact (hz' hzO.2.2).1.symm.trans hh
  · intro z hz hrz
    apply hzero₀ (P z) hz.1.2
    have hh := hlevel (P z) (hPV hz.1.1.1)
    rw [hGP z hz.1.1.1, hrx, hrz] at hh
    linarith
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Boundary.PeriodicRegularity ===
section
noncomputable section
open Set Filter _root_.MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem periodic_weak_solution_boundary_representative
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i)
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hΩ : ∀ z x, r (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) < 0 → r x < 0)
    (k : Fin (m+1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
      ¬ r (k.insertNth (b k) y) < 0)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b {x | r x < 0} (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y ∂volume, r y < 0 → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y)
    (hweak : WeakDivergenceEquation {x | r x < 0}
      (fun y => A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ y ∈ V, ∀ z, lam * ‖z‖^2 ≤ inner ℝ (A y z) z)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (htrans : closure {x | r x < 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hcoeff : closure {x | r x < 0} ⊆ V)
    (q : ℕ) (hq : 2 ≤ q) :
    ∀ x ∈ closure {x | r x < 0} \ {x | r x < 0},
      ∃ (O : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen O ∧ x ∈ O ∧ ContDiff ℝ q v ∧
        (∀ᵐ y ∂volume, y ∈ {x | r x < 0} ∩ O →
          v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b {x | r x < 0} _ u) y) ∧
        (∀ y ∈ (closure {x | r x < 0} \ {x | r x < 0}) ∩ O, v y = 0) := by
  intro x hx
  have hzero (z : OAI.Analysis.PDE.Variational.CellCoordinates m) (hz : z ∈ closure {x | r x < 0} \ {x | r x < 0}) :
      r z = 0 := by
    have hle : r z ≤ 0 := closure_minimal (fun y hy => le_of_lt hy)
      (isClosed_le hr.continuous continuous_const) hz.1
    have hge : 0 ≤ r z := le_of_not_gt hz.2
    linarith
  obtain ⟨U, p, F, hU, hxU, hp, he, hpe⟩ :=
    OAI.Analysis.PDE.Variational.periodicRepresentative_boundary_H1_equation J a b hab hL {x | r x < 0} hΩ k hk hface
      u A f hweak x (htrans hx.1)
  have he' : WeakDivergenceEquation ((U ∩ V) ∩ {x | r x < 0}) (fun y => A y (p.2 y)) g := by
    apply OAI.Analysis.PDE.Variational.weakEquation_congr_on he (fun y hy => ⟨hy.2, hy.1.1⟩)
    · exact Eventually.of_forall (fun _ _ => rfl)
    · filter_upwards [hpe, hfg] with y hy hf
      intro hyU
      exact (hf hyU.2).symm.trans (hy hyU.1.1).2.2.symm
  obtain ⟨O, v, hO, hxO, hOU, hv, hve, hvzero⟩ :=
    curved_boundary_weak_solution_classical r hr A hA hlam (hU.inter hV)
      (fun y hy => hell y hy.2) p hp g hg he' q hq
      ⟨hxU, hcoeff hx.1⟩ (hzero x hx) (hreg x (hzero x hx))
  refine ⟨O, v, hO, hxO, hv, ?_, ?_⟩
  · filter_upwards [hve, hpe] with y hy hpv
    intro hyO
    exact (hy hyO).symm.trans (hpv (hOU hyO.2).1).1
  · intro y hy
    exact hvzero y hy.2 (hzero y hy.1)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Glue ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem continuous_eqOn_of_local_ae
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = v x) : EqOn u v Ω := by
  have hae : u =ᵐ[volume.restrict Ω] v := by
    change ∀ᵐ x ∂volume.restrict Ω, u x = v x
    exact (ae_restrict_iff' hΩ.measurableSet).mpr heq
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae hΩ hu hv
theorem contDiffOn_of_local_ae_representatives
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (_ : IsOpen Ω) {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContinuousOn u Ω) (q : ℕ)
    (hlocal : ∀ x ∈ Ω, ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
        (∀ᵐ y ∂volume, y ∈ V → u y = v y)) : ContDiffOn ℝ q u Ω := by
  intro x hx
  obtain ⟨V, v, hV, hxV, hVΩ, hv, hae⟩ := hlocal x hx
  have heq := continuous_eqOn_of_local_ae hV (hu.mono hVΩ) hv.continuous.continuousOn hae
  have hevent : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  exact (hv.contDiffAt.congr_of_eventuallyEq hevent).contDiffWithinAt
theorem smoothOn_of_local_finite_representatives
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hu : ContinuousOn u Ω)
    (hlocal : ∀ q : ℕ, ∀ x ∈ Ω,
      ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
          (∀ᵐ y ∂volume, y ∈ V → u y = v y)) : ContDiffOn ℝ ∞ u Ω := by
  apply contDiffOn_infty.mpr
  intro q
  exact contDiffOn_of_local_ae_representatives hΩ hu q (hlocal q)
theorem exists_contDiffOn_representative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (_ : IsOpen Ω) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (q : ℕ)
    (hlocal : ∀ x ∈ Ω, ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
        (∀ᵐ y ∂volume, y ∈ V → f y = v y)) :
    ∃ u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q u Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → u y = f y) := by
  classical
  choose V v hV hxV hVΩ hv hfv using fun a : Ω ↦ hlocal a a.property
  have hcompat (a b : Ω) : EqOn (v a) (v b) (V a ∩ V b) := by
    apply continuous_eqOn_of_local_ae ((hV a).inter (hV b))
      (hv a).continuous.continuousOn (hv b).continuous.continuousOn
    filter_upwards [hfv a, hfv b] with y ha hb
    intro hy
    exact (ha hy.1).symm.trans (hb hy.2)
  let u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := fun y ↦ if h : y ∈ Ω then v ⟨y, h⟩ y else 0
  have huV (a : Ω) : EqOn u (v a) (V a) := by
    intro y hy
    have hyΩ := hVΩ a hy
    change (if h : y ∈ Ω then v ⟨y, h⟩ y else 0) = v a y
    rw [dif_pos hyΩ]
    exact hcompat ⟨y, hyΩ⟩ a ⟨hxV ⟨y, hyΩ⟩, hy⟩
  have hu : ContDiffOn ℝ q u Ω := by
    intro x hx
    let a : Ω := ⟨x, hx⟩
    have hevent : u =ᶠ[𝓝 x] v a :=
      Filter.eventuallyEq_of_mem ((hV a).mem_nhds (hxV a)) (huV a)
    exact ((hv a).contDiffAt.congr_of_eventuallyEq hevent).contDiffWithinAt
  have hcover : Ω ⊆ ⋃ a : Ω, V a := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨t, ht, htcov⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover V hV hcover
  let : Countable t := ht.to_subtype
  have ha (a : t) : ∀ᵐ y ∂volume, y ∈ V a.val → u y = f y := by
    filter_upwards [hfv a.val] with y hy
    intro hyV
    exact (huV a.val hyV).trans (hy hyV).symm
  refine ⟨u, hu, ?_⟩
  filter_upwards [ae_all_iff.mpr ha] with y hy
  intro hyΩ
  obtain ⟨a, ha⟩ := mem_iUnion.mp (htcov hyΩ)
  obtain ⟨hat, hay⟩ := mem_iUnion.mp ha
  exact hy ⟨a, hat⟩ hay
theorem exists_smoothOn_representative
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (hlocal : ∀ q : ℕ, ∀ x ∈ Ω,
      ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
          (∀ᵐ y ∂volume, y ∈ V → f y = v y)) :
    ∃ u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ u Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → u y = f y) := by
  obtain ⟨u, hu, hue⟩ := exists_contDiffOn_representative hΩ f 2 (hlocal 2)
  refine ⟨u, smoothOn_of_local_finite_representatives hΩ hu.continuousOn ?_, hue⟩
  intro q x hx
  obtain ⟨V, v, hV, hxV, hVΩ, hv, hfv⟩ := hlocal q x hx
  refine ⟨V, v, hV, hxV, hVΩ, hv, ?_⟩
  filter_upwards [hue, hfv] with y hy hz
  intro hyV
  exact (hy (hVΩ hyV)).trans (hz hyV)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Locality ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped Topology
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem cellGradient_eventuallyEq {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (h : u =ᶠ[𝓝 x] v) : OAI.Analysis.PDE.Variational.cellGradient u =ᶠ[𝓝 x] OAI.Analysis.PDE.Variational.cellGradient v := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  ext i
  exact congrArg (fun L : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ ↦ L (Pi.single i 1)) hy
theorem classicalDivergence_congr_of_eventuallyEq
    {H K : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (h : H =ᶠ[𝓝 x] K) : classicalDivergence H x = classicalDivergence K x := by
  apply Finset.sum_congr rfl
  intro i _
  have hi : (fun y ↦ H y i) =ᶠ[𝓝 x] fun y ↦ K y i :=
    h.mono fun y hy ↦ congrArg (fun z : OAI.Analysis.PDE.Variational.CellVectors m ↦ z i) hy
  exact congrArg (fun L : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] ℝ ↦ L (Pi.single i 1)) hi.fderiv_eq
theorem classical_elliptic_operator_congr
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    {u v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (h : u =ᶠ[𝓝 x] v) :
    classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) x =
      classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x := by
  apply classicalDivergence_congr_of_eventuallyEq
  exact (cellGradient_eventuallyEq h).mono fun y hy ↦ congrArg (A y) hy
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.GlobalProduct ===
section
noncomputable section
open Set _root_.MeasureTheory InnerProductSpace
namespace OAI.Analysis.PDE.Weak
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
omit [SecondCountableTopology X] in
theorem HasWeakDirectionalDerivativeOn.operator_apply_global
    (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {Ω : Set X} {v : X} (A : X → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (hAs : tsupport A ⊆ Ω)
    (u g : Lp E 2 μ) (hg : HasWeakDirectionalDerivativeOn μ Ω v u g) :
    HasWeakDirectionalDerivative μ v (fun x ↦ A x (u x))
      (fun x ↦ A x (g x) + fderiv ℝ A x v (u x)) := by
  intro φ hφ hs
  let adj : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let B : X → E := fun x ↦ adj (A x) (φ x)
  let C : X → E := fun x ↦ adj (fderiv ℝ A x v) (φ x)
  let D : X → E := fun x ↦ adj (A x) (fderiv ℝ φ x v)
  have hB : ContDiff ℝ 1 B := (adj.contDiff.comp hA).clm_apply hφ
  have hBs : HasCompactSupport B := hasCompactSupport_operator_apply _ hs
  have hBsub : tsupport B ⊆ Ω := by
    apply Subset.trans ?_ hAs
    apply closure_minimal _ (isClosed_tsupport A)
    intro x hx
    by_contra hn
    apply hx
    change adj (A x) (φ x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, map_zero, zero_apply]
  have hC : Continuous C := by
    have hDA := hA.continuous_fderiv one_ne_zero
    dsimp [C]
    fun_prop
  have hD : Continuous D := by
    have hDφ := hφ.continuous_fderiv one_ne_zero
    dsimp [D]
    fun_prop
  have hCs : HasCompactSupport C := hasCompactSupport_operator_apply _ hs
  have hDs : HasCompactSupport D := hasCompactSupport_operator_apply _ (hs.fderiv_apply ℝ v)
  have hder (x : X) : fderiv ℝ B x v = C x + D x := by
    have ha := adj.hasFDerivAt.comp x (hA.differentiable one_ne_zero x).hasFDerivAt
    have hb := (ha.clm_apply (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
    simpa [B, C, D, ContinuousLinearMap.comp_apply, add_comm] using congrArg (fun L ↦ L v) hb
  have hbint := integrable_inner_compact_test μ g hB.continuous hBs
  have hcint := integrable_inner_compact_test μ u hC hCs
  have hdint := integrable_inner_compact_test μ u hD hDs
  have he := hg B hB hBs hBsub
  simp_rw [hder, inner_add_right] at he
  rw [integral_add hcint hdint] at he
  have hleft (x : X) :
      inner ℝ (A x (g x) + fderiv ℝ A x v (u x)) (φ x) =
        inner ℝ (g x) (B x) + inner ℝ (u x) (C x) := by
    rw [inner_add_left]
    exact congrArg₂ (· + ·)
      ((A x).adjoint_inner_right (g x) (φ x)).symm
      ((fderiv ℝ A x v).adjoint_inner_right (u x) (φ x)).symm
  have hright (x : X) : inner ℝ (A x (u x)) (fderiv ℝ φ x v) =
      inner ℝ (u x) (D x) := ((A x).adjoint_inner_right (u x) (fderiv ℝ φ x v)).symm
  simp_rw [hleft, hright]
  rw [integral_add hbint hcint]
  linarith
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.SupportedRegularity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
public def SupportedRegularity (K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) :
    ℕ → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) → Prop
  | 0, u => ∀ᵐ x ∂volume, x ∉ K → u x = 0
  | k + 1, u => (∀ᵐ x ∂volume, x ∉ K → u x = 0) ∧
      ∀ i : Fin (m + 1), ∃ g : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)),
        HasWeakDirectionalDerivativeOn volume univ (Pi.single i 1) u g ∧
          SupportedRegularity K k g
omit [CompleteSpace E] in
theorem SupportedRegularity.support {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularity K k u) :
    ∀ᵐ x ∂volume, x ∉ K → u x = 0 := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1
omit [CompleteSpace E] in
theorem SupportedRegularity.add {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u v : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularity K k u) (hv : SupportedRegularity K k v) :
    SupportedRegularity K k (u + v) := by
  induction k generalizing u v with
  | zero =>
    filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
    intro hn
    rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [hu.support, hv.support, Lp.coeFn_add u v] with x hx hy hz
      intro hn
      rw [hz, Pi.add_apply, hx hn, hy hn, add_zero]
    intro i
    obtain ⟨g, hd, hg⟩ := hu.2 i
    obtain ⟨w, he, hw⟩ := hv.2 i
    exact ⟨g + w, hd.add_Lp volume he, ih hg hw⟩
theorem WeakRegularity.compact_operator_mul
    {Ω K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → E →L[ℝ] F) (hA : ContDiff ℝ ∞ A)
    (hs : HasCompactSupport A) (hK : tsupport A ⊆ K) (hΩ : tsupport A ⊆ Ω)
    {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M) :
    SupportedRegularity K k
      (fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) u) := by
  induction k generalizing A u M with
  | zero =>
    filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
      (Eventually.of_forall hM) u] with x hx
    intro hn
    rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
        (Eventually.of_forall hM) u] with x hx
      intro hn
      rw [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hK h)), zero_apply]
    intro i
    obtain ⟨g, hd, hg⟩ := hu i
    have hAi := contDiff_coordinateDerivative hA i
    have hAs : HasCompactSupport (coordinateDerivative A i) := hs.fderiv_apply ℝ _
    have hAsub : tsupport (coordinateDerivative A i) ⊆ tsupport A :=
      tsupport_fderiv_apply_subset ℝ _
    obtain ⟨D, hD⟩ := (smoothBounded_of_hasCompactSupport hAi hAs).bound
    let ag := fieldMultiplierCLM A hA.continuous.aestronglyMeasurable (Eventually.of_forall hM) g
    let du := fieldMultiplierCLM (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
      (Eventually.of_forall hD) u
    refine ⟨ag + du, ?_, ?_⟩
    · have hr := (hd.operator_apply_global volume A (hA.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hΩ u g).on (Ω := univ)
      apply OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn.congr_on volume hr
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) u] with x hx
        exact fun _ ↦ hx.symm
      · filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
          (Eventually.of_forall hM) g,
          fieldMultiplierCLM_ae (coordinateDerivative A i) hAi.continuous.aestronglyMeasurable
            (Eventually.of_forall hD) u, Lp.coeFn_add ag du] with x hx hy hz
        intro _
        rw [hz]
        change A x (g x) + fderiv ℝ A x (Pi.single i 1) (u x) = ag x + du x
        rw [hx, hy]
        rfl
    · exact (ih (u := g) hg A hA hs hK hΩ hM).add
        (ih (u := u) hu.pred (coordinateDerivative A i) hAi hAs
          (hAsub.trans hK) (hAsub.trans hΩ) hD)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.DerivativeFamily ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
public def supportedDerivativeChoice (K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) (i : Fin (m + 1)) :
    Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) := by
  classical
  exact if h : SupportedRegularity K (k + 1) u then Classical.choose (h.2 i) else 0
omit [CompleteSpace E] in
theorem supportedDerivativeChoice_spec {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularity K (k + 1) u) (i : Fin (m + 1)) :
    HasWeakDirectionalDerivativeOn volume univ (Pi.single i 1) u (supportedDerivativeChoice K k u i) ∧
      SupportedRegularity K k (supportedDerivativeChoice K k u i) := by
  unfold supportedDerivativeChoice
  rw [dif_pos hu]
  exact Classical.choose_spec (hu.2 i)
public def weakDerivativeWord (K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (k : ℕ)
    (u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))
  | [] => u
  | i :: α => supportedDerivativeChoice K (k - (α.length + 1)) (weakDerivativeWord K k u α) i
omit [CompleteSpace E] in
theorem weakDerivativeWord_regular {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : SupportedRegularity K k u) (α : List (Fin (m + 1))) (hα : α.length ≤ k) :
    SupportedRegularity K (k - α.length) (weakDerivativeWord K k u α) := by
  induction α with
  | nil => simpa only [weakDerivativeWord, List.length_nil, Nat.sub_zero] using hu
  | cons i α ih =>
    have hlt : α.length < k := hα
    have ht : α.length ≤ k := hlt.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    have hr := ih ht
    rw [heq] at hr
    exact (supportedDerivativeChoice_spec hr i).2
omit [CompleteSpace E] in
theorem supportedRegularity_derivative_family {K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} {k : ℕ}
    {u : Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))} (hu : SupportedRegularity K k u) :
    ∃ U : List (Fin (m + 1)) → Lp E 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)), U [] = u ∧
      (∀ α, α.length ≤ k → ∀ᵐ x ∂volume, x ∉ K → U α x = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) := by
  refine ⟨weakDerivativeWord K k u, rfl, ?_, ?_⟩
  · intro α hα
    exact (weakDerivativeWord_regular hu α hα).support
  · intro α hα i
    have hr := weakDerivativeWord_regular hu α hα.le
    have heq : k - α.length = k - (α.length + 1) + 1 := by omega
    rw [heq] at hr
    have hd := (supportedDerivativeChoice_spec hr i).1
    intro φ hφ hs
    exact hd φ hφ hs (subset_univ _)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.LocalFamily ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem weakRegularity_local_family
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω)
    {k : ℕ} {u : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))}
    (hu : WeakRegularity Ω k u) :
    ∃ (V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (U : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ᵐ y ∂volume, y ∈ V → U [] y = u y) ∧
      (∀ α, α.length ≤ k → ∀ᵐ y ∂volume, y ∉ K → U α y = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) := by
  obtain ⟨η, V, hV, hxV, hVΩ, hη, hηs, hηsub, hηrange, hηone⟩ :=
    exists_cutoff_with_open_plateau hΩ hx
  let A : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ →L[ℝ] ℝ := fun y ↦ η y • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiff ℝ ∞ A := hη.smul contDiff_const
  have hAs : HasCompactSupport A := hηs.smul_right
  have hAsub : tsupport A ⊆ tsupport η := tsupport_smul_subset_left η _
  obtain ⟨M, hM⟩ := (smoothBounded_of_hasCompactSupport hA hAs).bound
  let v := fieldMultiplierCLM (μ := volume) A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u
  have hv : SupportedRegularity (tsupport η) k v :=
    hu.compact_operator_mul A hA hAs hAsub (hAsub.trans hηsub) hM
  obtain ⟨U, hU, hUs, hUd⟩ := supportedRegularity_derivative_family hv
  refine ⟨V, tsupport η, U, hV, hxV, hVΩ, hηs, hηsub, ?_, hUs, hUd⟩
  rw [hU]
  filter_upwards [fieldMultiplierCLM_ae A hA.continuous.aestronglyMeasurable
    (Eventually.of_forall hM) u] with y hy
  intro hyV
  rw [hy]
  change η y * u y = u y
  rw [hηone y hyV, one_mul]
theorem smooth_elliptic_local_derivative_family
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ (V K : Set (OAI.Analysis.PDE.Variational.CellCoordinates m))
      (U : List (Fin (m + 1)) → Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ IsCompact K ∧ K ⊆ Ω ∧
      (∀ᵐ y ∂volume, y ∈ V → U [] y = p.1 y) ∧
      (∀ α, α.length ≤ k → ∀ᵐ y ∂volume, y ∉ K → U α y = 0) ∧
      (∀ α, α.length < k → ∀ i,
        HasWeakDirectionalDerivative volume (Pi.single i 1) (U α) (U (i :: α))) := by
  obtain ⟨W, hW, hxW, hWΩ, hreg⟩ := smooth_interior_regular_near_point
    A hA hlam k hΩ hell p hp f g hg hfg he hx
  obtain ⟨V, K, U, hV, hxV, hVW, hK, hKW, hU, hUs, hUd⟩ :=
    weakRegularity_local_family hW hxW hreg.value.pred
  exact ⟨V, K, U, hV, hxV, hVW.trans hWΩ, hK, hKW.trans hWΩ, hU, hUs, hUd⟩
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.SobolevEllipticInterior ===
section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
theorem smooth_elliptic_contDiff_local_representative {m : ℕ} (q : ℕ)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q u ∧
      (∀ᵐ y ∂volume, y ∈ V → p.1 y = u y) := by
  obtain ⟨V, K, U, hV, hxV, hVΩ, hK, _hKΩ, hU, hUs, hUd⟩ :=
    smooth_elliptic_local_derivative_family A hA hlam (m + q + 2)
      hΩ hell p hp f g hg hfg he hx
  obtain ⟨u, hu, hueq⟩ := OAI.Analysis.Normed.Function.Sobolev.exists_contDiff_pi_representative_of_compact_L2_derivatives
    (show 0 < m + 1 by omega) (show (m + 1) + q < m + q + 2 by omega) U hK hUs hUd
  refine ⟨V, u, hV, hxV, hVΩ, hu, ?_⟩
  filter_upwards [hU, hueq] with y hy hyeq
  intro hyV
  exact (hy hyV).symm.trans hyeq
theorem smooth_elliptic_C2_local_representative {m : ℕ}
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ Ω) :
    ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ 2 u ∧
      (∀ᵐ y ∂volume, y ∈ V → p.1 y = u y) :=
  smooth_elliptic_contDiff_local_representative 2 A hA hlam hΩ hell p hp f g hg hfg he hx
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Solution ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem smooth_classical_representative_of_weak_solution
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (p : H1Pair m) (hp : p ∈ H1Zero univ)
    (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ x ∂volume, x ∈ Ω → f x = g x)
    (he : WeakDivergenceEquation Ω (fun y ↦ A y (p.2 y)) f) :
    ∃ u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ u Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → u y = p.1 y) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) x = g x) := by
  have hlocal (q : ℕ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (hx : x ∈ Ω) :=
    smooth_elliptic_contDiff_local_representative q A hA hlam hΩ hell p hp f g hg hfg he hx
  obtain ⟨u, hu, hue⟩ := exists_smoothOn_representative hΩ p.1 hlocal
  refine ⟨u, hu, hue, ?_⟩
  intro x hx
  obtain ⟨V, v, hV, hxV, hVΩ, hv, hfv⟩ := hlocal 2 x hx
  have hfgV : ∀ᵐ y ∂volume, y ∈ V → f y = g y :=
    hfg.mono fun y hy hys ↦ hy (hVΩ hys)
  have heV : WeakDivergenceEquation V (fun y ↦ A y (p.2 y)) f :=
    OAI.Analysis.PDE.Variational.weakEquation_congr_on he hVΩ (Eventually.of_forall fun _ _ ↦ rfl)
      (Eventually.of_forall fun _ _ ↦ rfl)
  have hvPDE := classical_equation_of_H1_representative hV A (hA.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    p hp f g hg.continuous hfgV heV v hv hfv
  have heq : EqOn u v V := by
    apply continuous_eqOn_of_local_ae hV (hu.continuousOn.mono hVΩ) hv.continuous.continuousOn
    filter_upwards [hue, hfv] with y hy hz
    intro hys
    exact (hy (hVΩ hys)).trans (hz hys)
  have hevent : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  rw [classical_elliptic_operator_congr A hevent]
  exact hvPDE.2 x hxV
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.LocalSolution ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem smooth_classical_representative_of_local_weak_solution
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : ContDiff ℝ ∞ A) {lam : ℝ} (hlam : 0 < lam)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (w g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hlocal : ∀ x ∈ Ω, ∃ (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (p : H1Pair m)
      (f : Lp ℝ 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ p ∈ H1Zero univ ∧
      (∀ᵐ y ∂volume, y ∈ U → p.1 y = w y) ∧
      (∀ᵐ y ∂volume, y ∈ U → f y = g y) ∧
      WeakDivergenceEquation U (fun y ↦ A y (p.2 y)) f) :
    ∃ u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ u Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → u y = w y) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient u y)) x = g x) := by
  have hreps (q : ℕ) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (hx : x ∈ Ω) :
      ∃ (V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ),
        IsOpen V ∧ x ∈ V ∧ V ⊆ Ω ∧ ContDiff ℝ q v ∧
          (∀ᵐ y ∂volume, y ∈ V → w y = v y) := by
    obtain ⟨U, p, f, hU, hxU, hUΩ, hp, hpw, hfg, he⟩ := hlocal x hx
    obtain ⟨V, v, hV, hxV, hVU, hv, hpv⟩ := smooth_elliptic_contDiff_local_representative
      q A hA hlam hU (fun y hy z ↦ hell y (hUΩ hy) z) p hp f g hg hfg he hxU
    refine ⟨V, v, hV, hxV, hVU.trans hUΩ, hv, ?_⟩
    filter_upwards [hpw, hpv] with y hy hz
    intro hys
    exact (hy (hVU hys)).symm.trans (hz hys)
  obtain ⟨u, hu, hue⟩ := exists_smoothOn_representative hΩ w hreps
  refine ⟨u, hu, hue, ?_⟩
  intro x hx
  obtain ⟨U, p, f, hU, hxU, hUΩ, hp, hpw, hfg, he⟩ := hlocal x hx
  obtain ⟨V, v, hV, hxV, hVU, hv, hpv⟩ := smooth_elliptic_contDiff_local_representative
    2 A hA hlam hU (fun y hy z ↦ hell y (hUΩ hy) z) p hp f g hg hfg he hxU
  have hfgV : ∀ᵐ y ∂volume, y ∈ V → f y = g y :=
    hfg.mono fun y hy hys ↦ hy (hVU hys)
  have heV : WeakDivergenceEquation V (fun y ↦ A y (p.2 y)) f :=
    OAI.Analysis.PDE.Variational.weakEquation_congr_on he hVU (Eventually.of_forall fun _ _ ↦ rfl)
      (Eventually.of_forall fun _ _ ↦ rfl)
  have hvPDE := classical_equation_of_H1_representative hV A (hA.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top)))
    p hp f g hg.continuous hfgV heV v hv hpv
  have heq : EqOn u v V := by
    apply continuous_eqOn_of_local_ae hV
      (hu.continuousOn.mono (hVU.trans hUΩ)) hv.continuous.continuousOn
    filter_upwards [hue, hpw, hpv] with y hy hz ht
    intro hys
    exact (hy (hUΩ (hVU hys))).trans ((hz (hVU hys)).symm.trans (ht hys))
  have hevent : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (hV.mem_nhds hxV) heq
  rw [classical_elliptic_operator_congr A hevent]
  exact hvPDE.2 x hxV
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.PeriodicClassical ===
section
noncomputable section
open Set _root_.MeasureTheory Filter InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem periodic_weak_solution_classical_representative
    (J : Finset (Fin (m + 1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m + 1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b - a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : WeakDivergenceEquation Ω
      (fun y ↦ A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y ∂volume, y ∈ Ω → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ v Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  apply smooth_classical_representative_of_local_weak_solution A hA hlam hopen hell
    (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u)) g hg
  intro x hx
  obtain ⟨U, q, F, hU, hxU, hUΩ, hq, heq, hqe⟩ := OAI.Analysis.PDE.Variational.periodicRepresentative_local_H1_equation
    J a b hab hL Ω hopen htrans hΩ k hk hface u A f hweak x hx
  refine ⟨U, q, F, hU, hxU, hUΩ, hq, ?_, ?_, heq⟩
  · exact hqe.mono fun y hy hys ↦ (hy hys).1
  · filter_upwards [hqe, hfg] with y hy hz
    intro hys
    exact (hy hys).2.2.trans (hz (hUΩ hys))
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.Classical.Periodicity ===
section
noncomputable section
open Set _root_.MeasureTheory Filter
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem coordinatePeriodShift_mem_of_backward_invariant
    (J : Finset (Fin (m + 1))) (L : OAI.Analysis.PDE.Variational.CellCoordinates m)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀ z x, x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J L z ∈ Ω → x ∈ Ω) :
    ∀ z x, x ∈ Ω → x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J L z ∈ Ω := by
  intro z x hx
  apply hΩ (-z) (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J L z)
  simpa only [map_neg, add_neg_cancel_right] using hx
theorem continuous_representative_translation
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    {u w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hu : ContinuousOn u Ω)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = w x)
    (c : OAI.Analysis.PDE.Variational.CellCoordinates m) (hc : ∀ x ∈ Ω, x + c ∈ Ω)
    (hw : ∀ x, w (x + c) = w x) : ∀ x ∈ Ω, u (x + c) = u x := by
  have hu' : ContinuousOn (fun x ↦ u (x + c)) Ω :=
    hu.comp (continuous_id.add_const c).continuousOn hc
  apply continuous_eqOn_of_local_ae hΩ hu' hu
  have heq' := (measurePreserving_add_right (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) c).quasiMeasurePreserving.ae heq
  filter_upwards [heq, heq'] with x hx hy
  intro hxs
  rw [hy (hc x hxs), hx hxs, hw x]
theorem continuous_periodic_value_representative
    (J : Finset (Fin (m + 1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hL : ∀ i ∈ J, a i < b i)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω)
    (hshift : ∀ z x, x ∈ Ω → x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z ∈ Ω)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContinuousOn u Ω)
    (heq : ∀ᵐ x ∂volume, x ∈ Ω → u x = OAI.Analysis.PDE.Variational.periodicRepresentative J a b f x) :
    ∀ (z : J → ℤ) x, x ∈ Ω → u (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z) = u x := by
  intro z
  exact continuous_representative_translation hΩ hu heq _ (hshift z)
    (OAI.Analysis.PDE.Variational.periodicRepresentative_periodic J a b hL f z)
theorem periodic_weak_solution_smooth_periodic
    (J : Finset (Fin (m + 1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m + 1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b - a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam * ‖z‖ ^ 2 ≤ inner ℝ (A x z) z)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : WeakDivergenceEquation Ω
      (fun y ↦ A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y ∂volume, y ∈ Ω → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ ∞ v Ω ∧
      (∀ᵐ y ∂volume, y ∈ Ω → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) ∧
      (∀ (z : J → ℤ) x, x ∈ Ω → v (x + OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b - a) z) = v x) := by
  obtain ⟨v, hv, heq, hpde⟩ := periodic_weak_solution_classical_representative
    J a b hab hL Ω hopen htrans hΩ k hk hface u A hA hlam hell f hweak g hg hfg
  refine ⟨v, hv, heq, hpde, ?_⟩
  exact continuous_periodic_value_representative J a b hL hopen
    (coordinatePeriodShift_mem_of_backward_invariant J (b - a) hΩ)
    (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) v hv.continuousOn heq
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.GlobalBoundaryGlue ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational OAI.Analysis.Calculus.SmoothExtension
variable {m : ℕ}
public def closedDirichletValue (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :
    OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ := Ω.indicator v
theorem closedDirichletValue_local_representatives
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) {q : ℕ}
    (w v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hv : ContDiffOn ℝ q v Ω)
    (hvw : ∀ᵐx, x ∈ Ω → v x = w x)
    (hbd : ∀x ∈ closure Ω \ Ω, ∃U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q g U ∧
        (∀ᵐy, y ∈ Ω ∩ U → g y = w y) ∧ (∀y ∈ (closure Ω \ Ω) ∩ U, g y = 0)) :
    ∀x ∈ closure Ω, ∃U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q g U ∧
        ∀y ∈ closure Ω ∩ U, g y = closedDirichletValue Ω v y := by
  intro x hx
  by_cases hxin : x ∈ Ω
  · refine ⟨Ω,hΩ,hxin,v,hv,?_⟩
    intro y hy
    simp [closedDirichletValue,hy.2]
  · obtain ⟨U,hU,hxU,g,hg,hgw,hgz⟩ := hbd x ⟨hx,hxin⟩
    have heq : EqOn g v (Ω ∩ U) := by
      apply continuous_eqOn_of_local_ae (hΩ.inter hU)
        (hg.continuousOn.mono inter_subset_right) (hv.continuousOn.mono inter_subset_left)
      filter_upwards [hvw,hgw] with y hyv hyg
      intro hy
      exact (hyg hy).trans (hyv hy.1).symm
    refine ⟨U,hU,hxU,g,hg,?_⟩
    intro y hy
    by_cases hyin : y ∈ Ω
    · simpa [closedDirichletValue,hyin] using heq ⟨hyin,hy.2⟩
    · simp [closedDirichletValue,hyin,hgz y ⟨⟨hy.1,hyin⟩,hy.2⟩]
theorem add_mem_of_backward_invariant {T : Type*} [AddCommGroup T]
    (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀z x, x + L z ∈ Ω → x ∈ Ω) :
    ∀z x, x ∈ Ω → x + L z ∈ Ω := by
  intro z x hx
  apply hΩ (-z) (x + L z)
  simpa only [map_neg,add_neg_cancel_right] using hx
theorem closure_add_mem_of_invariant {T : Type*} [AddCommGroup T]
    (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀z x, x ∈ Ω → x + L z ∈ Ω) :
    ∀x ∈ closure Ω, ∀z, x + L z ∈ closure Ω := by
  intro x hx z
  have hs : Ω ⊆ (fun y ↦ y + L z) ⁻¹' closure Ω :=
    fun y hy ↦ subset_closure (hΩ z y hy)
  exact closure_minimal hs (isClosed_closure.preimage (continuous_id.add_const _)) hx
theorem closedDirichletValue_periodic {T : Type*} [AddCommGroup T]
    (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀z x, x + L z ∈ Ω → x ∈ Ω)
    {v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} (hv : ∀z x, x ∈ Ω → v (x + L z) = v x) :
    ∀x z, closedDirichletValue Ω v (x + L z) = closedDirichletValue Ω v x := by
  intro x z
  by_cases hx : x ∈ Ω
  · simp [closedDirichletValue,hx,add_mem_of_backward_invariant L hΩ z x hx,hv z x hx]
  · have hz : x + L z ∉ Ω := fun h ↦ hx (hΩ z x h)
    simp [closedDirichletValue,hx,hz]
theorem global_periodic_dirichlet_representative
    {T : Type*} [AddCommGroup T] (L : T →+ OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {Ω C : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hΩ : IsOpen Ω) (hC : IsCompact C)
    (hΩper : ∀z x, x + L z ∈ Ω → x ∈ Ω)
    (hcover : ∀x ∈ closure Ω, ∃z, x + L z ∈ C)
    (q : ℕ) (w v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hv : ContDiffOn ℝ q v Ω)
    (hvw : ∀ᵐx, x ∈ Ω → v x = w x)
    (hvper : ∀z x, x ∈ Ω → v (x + L z) = v x)
    (hbd : ∀x ∈ closure Ω \ Ω, ∃U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q g U ∧
        (∀ᵐy, y ∈ Ω ∩ U → g y = w y) ∧ (∀y ∈ (closure Ω \ Ω) ∩ U, g y = 0)) :
    ∃f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ q f ∧ (∀x z, f (x + L z) = f x) ∧
      EqOn f v Ω ∧ (∀x ∈ closure Ω \ Ω, f x = 0) ∧
      (∀ᵐx, x ∈ Ω → f x = w x) := by
  obtain ⟨f,hf,hfp,hfe⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_periodic_contDiff_extension_of_local_on L hL
    isClosed_closure hC (closure_add_mem_of_invariant L (add_mem_of_backward_invariant L hΩper))
    hcover q (closedDirichletValue Ω v)
    (fun x _ z ↦ closedDirichletValue_periodic L hΩper hvper x z)
    (closedDirichletValue_local_representatives hΩ w v hv hvw hbd)
  have he : EqOn f v Ω := fun x hx ↦ by
    simpa [closedDirichletValue,hx] using hfe x (subset_closure hx)
  refine ⟨f,hf,hfp,he,?_,?_⟩
  · intro x hx
    simpa [closedDirichletValue,hx.2] using hfe x hx.1
  · filter_upwards [hvw] with x hx
    intro hxin
    exact (he hxin).trans (hx hxin)
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.Elliptic.GlobalBoundaryCell ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem closure_transverse_bounds
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ closure Ω) :
    ∀ i, i ∉ J → a i ≤ x i ∧ x i ≤ b i := by
  intro i hi
  constructor
  · exact closure_minimal (fun y hy ↦ (htrans hy i hi).1.le)
      (isClosed_le continuous_const (continuous_apply i)) hx
  · exact closure_minimal (fun y hy ↦ (htrans hy i hi).2.le)
      (isClosed_le (continuous_apply i) continuous_const) hx
theorem coordinateWrap_mem_closed_cell
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i) {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hx : ∀ i, i ∉ J → a i ≤ x i ∧ x i ≤ b i) :
    OAI.Analysis.PDE.Variational.coordinateWrap J a (b-a) x ∈ Icc a b := by
  have hbnd (i : Fin (m+1)) :
      a i ≤ OAI.Analysis.PDE.Variational.coordinateWrap J a (b-a) x i ∧ OAI.Analysis.PDE.Variational.coordinateWrap J a (b-a) x i ≤ b i := by
    by_cases hi : i ∈ J
    · have hpos : 0 < b i-a i := sub_pos.mpr (hL i hi)
      have hlo := (le_div_iff₀ hpos).mp (Int.floor_le ((x i-a i)/(b i-a i)))
      have hhi := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one ((x i-a i)/(b i-a i)))
      simp only [OAI.Analysis.PDE.Variational.coordinateWrap,if_pos hi,Pi.sub_apply]
      constructor <;> nlinarith
    · simpa only [OAI.Analysis.PDE.Variational.coordinateWrap,if_neg hi] using hx i hi
  exact ⟨fun i ↦ (hbnd i).1, fun i ↦ (hbnd i).2⟩
theorem closed_domain_has_cell_representatives
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b) :
    ∀ x ∈ closure Ω, ∃ z : J → ℤ, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Icc a b := by
  intro x hx
  refine ⟨fun i ↦ -⌊(x i-a i)/(b i-a i)⌋,?_⟩
  have hw := coordinateWrap_mem_closed_cell J a b hL (closure_transverse_bounds J a b htrans hx)
  rw [OAI.Analysis.PDE.Variational.coordinateWrap_eq_add_shift] at hw
  simpa only [Pi.sub_apply] using hw
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.PeriodicDirichletSmooth ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem periodic_weak_solution_global_smooth_dirichlet
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m+1)) (hk : k ∉ J)
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)))
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (hweak : WeakDivergenceEquation Ω
      (fun y ↦ A y (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val y)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y, y ∈ Ω → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y)
    (q : ℕ)
    (hbd : ∀ x ∈ closure Ω \ Ω, ∃ U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m), IsOpen U ∧ x ∈ U ∧
      ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiffOn ℝ q v U ∧
        (∀ᵐ y, y ∈ Ω ∩ U → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
        (∀ y ∈ (closure Ω \ Ω) ∩ U, v y = 0)) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ q v ∧
      (∀ (z : J → ℤ) x, v (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = v x) ∧
      (∀ᵐ y, y ∈ Ω → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u) y) ∧
      (∀ x ∈ closure Ω \ Ω, v x = 0) ∧
      (∀ x ∈ Ω, -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  obtain ⟨v,hv,hve,hvpde,hvper⟩ := periodic_weak_solution_smooth_periodic
    J a b hab hL Ω hopen htrans hΩ k hk hface u A hA hlam hell f hweak g hg hfg
  obtain ⟨w,hw,hwp,hwe,hwz,hwae⟩ := global_periodic_dirichlet_representative
    (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a))
    (OAI.Analysis.PDE.Variational.finite_coordinatePeriodShift_norm J (b-a) (fun i hi ↦ sub_pos.mpr (hL i hi)))
    hopen (isCompact_Icc) hΩ (closed_domain_has_cell_representatives J a b hL htrans)
    q (OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.periodicValue a b Ω _ u)) v
    (hv.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hve hvper hbd
  refine ⟨w,hw,fun z x ↦ hwp x z,hwae,hwz,?_⟩
  intro x hx
  have he : w =ᶠ[𝓝 x] v := Filter.Eventually.mono (hopen.mem_nhds hx) fun y hy ↦ hwe hy
  rw [classical_elliptic_operator_congr A he]
  exact hvpde x hx
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.CoefficientExtension ===
section
open Set _root_.MeasureTheory Filter
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure X}
public def identityExtendCoefficient (Ω : Set X) (A : X → E →L[ℝ] E) : X → E →L[ℝ] E := by
  classical
  exact Ω.piecewise A (fun _ ↦ ContinuousLinearMap.id ℝ E)
omit [MeasurableSpace X] in
@[simp] theorem identityExtendCoefficient_of_mem (Ω : Set X) (A : X → E →L[ℝ] E)
    {x : X} (hx : x ∈ Ω) : identityExtendCoefficient Ω A x = A x := by
  classical
  simp [identityExtendCoefficient, hx]
omit [MeasurableSpace X] in
@[simp] theorem identityExtendCoefficient_of_not_mem (Ω : Set X) (A : X → E →L[ℝ] E)
    {x : X} (hx : x ∉ Ω) :
    identityExtendCoefficient Ω A x = ContinuousLinearMap.id ℝ E := by
  classical
  simp [identityExtendCoefficient, hx]
theorem identityExtendCoefficient_measurable (Ω : Set X) (hΩ : MeasurableSet Ω)
    (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A (μ.restrict Ω)) :
    AEStronglyMeasurable (identityExtendCoefficient Ω A) μ := by
  classical
  exact hA.piecewise hΩ aestronglyMeasurable_const
theorem identityExtendCoefficient_bound (Ω : Set X) (A : X → E →L[ℝ] E)
    {M : ℝ} (hAM : ∀ᵐ x ∂μ, x ∈ Ω → ‖A x‖ ≤ M) :
    ∀ᵐ x ∂μ, ‖identityExtendCoefficient Ω A x‖ ≤ max M 1 := by
  filter_upwards [hAM] with x hx
  by_cases hmem : x ∈ Ω
  · rw [identityExtendCoefficient_of_mem Ω A hmem]
    exact (hx hmem).trans (le_max_left _ _)
  · rw [identityExtendCoefficient_of_not_mem Ω A hmem]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_right _ _)
theorem identityExtendCoefficient_elliptic (Ω : Set X) (A : X → E →L[ℝ] E)
    {lam : ℝ} (hell : ∀ᵐ x ∂μ, x ∈ Ω → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ inner ℝ v (A x v)) :
    ∀ᵐ x ∂μ, ∀ v : E,
      min lam 1 * ‖v‖ ^ 2 ≤ inner ℝ v (identityExtendCoefficient Ω A x v) := by
  filter_upwards [hell] with x hx
  intro v
  by_cases hmem : x ∈ Ω
  · rw [identityExtendCoefficient_of_mem Ω A hmem]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hx hmem v)
  · rw [identityExtendCoefficient_of_not_mem Ω A hmem]
    simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul] using
      mul_le_mul_of_nonneg_right (min_le_right lam 1) (sq_nonneg ‖v‖)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Weak.PeriodicDirichletWeakExistence ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational OAI.Analysis.PDE.Dirichlet
variable {m : ℕ}
theorem periodic_coefficient_bounded_on_domain
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hA : Continuous A)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x) :
    ∃ M : ℝ, ∀ x ∈ Ω, ‖A x‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn hA.continuousOn
  refine ⟨M,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := closed_domain_has_cell_representatives J a b hL htrans x (subset_closure hx)
  simpa only [hAp] using hM (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) hz
theorem identityExtendCoefficient_periodic
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) {Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)}
    (hΩ : ∀ z x, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x) :
    ∀ z x, OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) =
      OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A x := by
  intro z x
  by_cases hx : x ∈ Ω
  · have hz := add_mem_of_backward_invariant (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a)) hΩ z x hx
    simp only [OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_mem Ω A hx,OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_mem Ω A hz,hAp]
  · have hz : x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∉ Ω := fun h ↦ hx (hΩ z x h)
    simp only [OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_not_mem Ω A hx,OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_not_mem Ω A hz]
theorem exists_periodic_weak_solution_of_domain_ellipticity
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i) (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hopen : IsOpen Ω)
    (htrans : Ω ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hΩ : ∀ z x, x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Ω → x ∈ Ω)
    (k : Fin (m+1))
    (hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove), k.insertNth (b k) y ∉ Ω)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : Continuous A)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    ∃ u : OAI.Analysis.PDE.Variational.PeriodicH10 a b Ω (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)),
      WeakDivergenceEquation Ω
        (fun x ↦ A x (OAI.Analysis.PDE.Variational.periodicRepresentative J a b u.val x)) (OAI.Analysis.PDE.Variational.periodicRepresentative J a b f) ∧
      min lam 1*‖u‖ ≤ (2*(b k-a k))*‖f‖ := by
  obtain ⟨M,hM⟩ := periodic_coefficient_bounded_on_domain J a b hL htrans A hA hAp
  have hmeas : AEStronglyMeasurable (OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A) volume :=
    OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_measurable Ω hopen.measurableSet A hA.aestronglyMeasurable.restrict
  have hbound : ∀ᵐ x ∂volume, ‖OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A x‖ ≤ max M 1 :=
    OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_bound Ω A (Eventually.of_forall hM)
  have hell' : ∀ᵐ x ∂volume, x ∈ Ω → ∀ z : OAI.Analysis.PDE.Variational.CellVectors m,
      lam*‖z‖^2 ≤ inner ℝ z (A x z) := by
    exact Eventually.of_forall fun x hx z ↦ by simpa only [real_inner_comm] using hell x hx z
  obtain ⟨u,hu,hue⟩ := OAI.Analysis.PDE.Variational.exists_global_periodic_weak_solution J a b hab hL Ω hopen htrans hΩ
    k hface (OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient Ω A) hmeas
    (show 0 ≤ max M 1 from le_trans zero_le_one (le_max_right _ _)) hbound
    (lt_min hlam zero_lt_one) (OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_elliptic Ω A hell')
    (identityExtendCoefficient_periodic J a b hΩ A hAp) f
  refine ⟨u,?_,hue⟩
  apply OAI.Analysis.PDE.Variational.weakEquation_congr_on hu Subset.rfl
  · exact Eventually.of_forall fun x hx ↦ by rw [OAI.Analysis.PDE.Dirichlet.identityExtendCoefficient_of_mem Ω A hx]
  · exact Eventually.of_forall fun _ _ ↦ rfl
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.PeriodicDirichletClassicalExistence ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem exists_global_periodic_classical_dirichlet_solution
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i)
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hΩ : ∀ z x, r (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) < 0 → r x < 0)
    (k : Fin (m+1)) (hk : k ∉ J)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x)
    (f : Lp ℝ 2 (volume.restrict (Icc a b)))
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hfg : ∀ᵐ y, r y < 0 → OAI.Analysis.PDE.Variational.periodicRepresentative J a b f y = g y)
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ V, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (htrans : closure {x | r x < 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hcoeff : closure {x | r x < 0} ⊆ V)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ u : OAI.Analysis.PDE.Variational.PeriodicH10 a b {x | r x < 0} (OAI.Analysis.PDE.Variational.coordinatePeriodSet J (b-a)),
      ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ,
        min lam 1*‖u‖ ≤ (2*(b k-a k))*‖f‖ ∧
        ContDiff ℝ q v ∧
        (∀ (z : J → ℤ) x, v (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = v x) ∧
        (∀ᵐ y, r y < 0 → v y = OAI.Analysis.PDE.Variational.periodicRepresentative J a b
          (OAI.Analysis.PDE.Variational.periodicValue a b {x | r x < 0} _ u) y) ∧
        (∀ x ∈ closure {y | r y < 0} \ {y | r y < 0}, v x = 0) ∧
        (∀ x, r x < 0 → -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  have hopen : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have htrans' : {x | r x < 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b := subset_closure.trans htrans
  have hell' : ∀ x ∈ {x | r x < 0}, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z :=
    fun x hx ↦ hell x (hcoeff (subset_closure hx))
  have hface : ∀ y ∈ Icc (a ∘ k.succAbove) (b ∘ k.succAbove),
      k.insertNth (b k) y ∉ {x | r x < 0} := by
    intro y _ hy
    have hlt := (htrans' hy k hk).2
    simp at hlt
  obtain ⟨u,hu,hue⟩ := exists_periodic_weak_solution_of_domain_ellipticity J a b hab hL
    {x | r x < 0} hopen htrans' hΩ k hface A hA.continuous hlam hell' hAp f
  have hbd := periodic_weak_solution_boundary_representative J a b hab hL r hr hΩ k hk
    hface u A hA f g hg hfg hu hV hlam hell hreg htrans hcoeff q hq
  obtain ⟨v,hv,hvp,hve,hvz,hvpde⟩ := periodic_weak_solution_global_smooth_dirichlet
    J a b hab hL {x | r x < 0} hopen htrans' hΩ k hk hface u A hA hlam hell' f hu g hg hfg q
    (fun x hx ↦ by
      obtain ⟨O,w,hO,hxO,hw,hwe,hwz⟩ := hbd x hx
      exact ⟨O,hO,hxO,w,hw.contDiffOn,hwe,hwz⟩)
  exact ⟨u,v,hue,hv,hvp,hve,hvz,hvpde⟩
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.PeriodicDirichletData ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
variable {m : ℕ}
theorem periodic_ae_eq_of_cell
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i)
    {f g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hfp : ∀ z x, f (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = f x)
    (hgp : ∀ z x, g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g x)
    (he : f =ᵐ[volume.restrict (Icc a b)] g) :
    ∀ᵐ x, x ∈ OAI.Analysis.PDE.Variational.transverseBox J a b → f x = g x := by
  have he' : ∀ᵐ x ∂volume, x ∈ Icc a b → f x = g x :=
    (ae_restrict_iff' measurableSet_Icc).mp he
  have hall : ∀ᵐ x ∂volume, ∀ z : J → ℤ,
      x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z ∈ Icc a b →
      f (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) := by
    apply ae_all_iff.mpr
    intro z
    exact (measurePreserving_add_right volume (OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z)).quasiMeasurePreserving.ae he'
  filter_upwards [hall] with x hx
  intro hxt
  obtain ⟨z,hz⟩ := OAI.Analysis.PDE.Variational.exists_translate_in_cell J a b hL x hxt
  simpa only [hfp,hgp] using hx z hz
theorem periodicRepresentative_cellToL2_ae
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m)
    (hL : ∀ i ∈ J, a i < b i)
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : Continuous g)
    (hgp : ∀ z x, g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g x) :
    ∀ᵐ x, x ∈ OAI.Analysis.PDE.Variational.transverseBox J a b →
      OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.cellToL2 a b g hg) x = g x := by
  apply periodic_ae_eq_of_cell J a b hL
    (OAI.Analysis.PDE.Variational.periodicRepresentative_periodic J a b hL _) hgp
  filter_upwards [OAI.Analysis.PDE.Variational.coordinateWrap_ae_eq_self J a b hL,
    (OAI.Analysis.PDE.Variational.memLp_continuous_cell a b hg).coeFn_toLp] with x hx hy
  simpa only [OAI.Analysis.PDE.Variational.periodicRepresentative,Function.comp_apply,hx,id_eq,OAI.Analysis.PDE.Variational.cellToL2] using hy
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Weak.PeriodicDirichletSublevel ===
section
open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Weak
open OAI.Analysis.PDE.Variational
theorem closure_strict_sublevel_of_regular {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : E → ℝ) (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    closure {x | r x < 0} = {x | r x ≤ 0} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x (hx : r x < 0) ↦ hx.le) (isClosed_le hr.continuous continuous_const)
  · intro x hx
    by_cases hz : r x = 0
    · obtain ⟨v,hv⟩ := OAI.Analysis.PDE.Dirichlet.linear_form_exists_negative (fderiv ℝ r x) (hreg x hz)
      have hline : HasDerivAt (fun t : ℝ ↦ x+t • v) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
      have hr' : DifferentiableAt ℝ r (x+(0 : ℝ) • v) := by
        simpa using hr.differentiable (by norm_num) x
      have hslope : Tendsto (fun t : ℝ ↦ r (x+t • v)/t) (𝓝[>] 0)
          (𝓝 (fderiv ℝ r x v)) := by
        simpa [hz,div_eq_inv_mul] using
          (hr'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
      have hpoint : Tendsto (fun t : ℝ ↦ x+t • v) (𝓝[>] 0) (𝓝 x) := by
        simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto hpoint
      filter_upwards [hslope.eventually (eventually_lt_nhds hv),self_mem_nhdsWithin] with t ht htp
      simpa using (div_lt_iff₀ (show 0 < t from htp)).mp ht
    · exact subset_closure (lt_of_le_of_ne hx hz)
variable {m : ℕ}
theorem exists_smooth_periodic_dirichlet_solution
    (J : Finset (Fin (m+1))) (a b : OAI.Analysis.PDE.Variational.CellCoordinates m) (hab : a ≤ b)
    (hL : ∀ i ∈ J, a i < b i)
    (r : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hr : ContDiff ℝ ∞ r)
    (hΩ : ∀ z x, r (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) < 0 → r x < 0)
    (k : Fin (m+1)) (hk : k ∉ J)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) (hA : ContDiff ℝ ∞ A)
    (hAp : ∀ z x, A (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = A x)
    (g : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hg : ContDiff ℝ ∞ g)
    (hgp : ∀ z x, g (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = g x)
    {V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hV : IsOpen V) {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ V, ∀ z, lam*‖z‖^2 ≤ inner ℝ (A x z) z)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (htrans : {x | r x ≤ 0} ⊆ OAI.Analysis.PDE.Variational.transverseInterior J a b)
    (hcoeff : {x | r x ≤ 0} ⊆ V)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ v : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ, ContDiff ℝ q v ∧
      (∀ (z : J → ℤ) x, v (x+OAI.Analysis.PDE.Variational.coordinatePeriodShift J (b-a) z) = v x) ∧
      (∀ x, r x = 0 → v x = 0) ∧
      (∀ x, r x < 0 → -classicalDivergence (fun y ↦ A y (OAI.Analysis.PDE.Variational.cellGradient v y)) x = g x) := by
  have hcl := closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg
  have hfg : ∀ᵐ y, r y < 0 → OAI.Analysis.PDE.Variational.periodicRepresentative J a b (OAI.Analysis.PDE.Variational.cellToL2 a b g hg.continuous) y = g y := by
    filter_upwards [periodicRepresentative_cellToL2_ae J a b hL g hg.continuous hgp] with y hy
    intro hyr
    apply hy
    intro i hi
    exact ⟨(htrans hyr.le i hi).1.le,(htrans hyr.le i hi).2.le⟩
  obtain ⟨u,v,_,hv,hvp,_,hvz,hve⟩ := exists_global_periodic_classical_dirichlet_solution
    J a b hab hL r hr hΩ k hk A hA hAp (OAI.Analysis.PDE.Variational.cellToL2 a b g hg.continuous) g hg hfg
    hV hlam hell hreg (by rwa [hcl]) (by rwa [hcl]) q hq
  refine ⟨v,hv,hvp,?_,hve⟩
  intro x hx
  apply hvz x
  rw [hcl]
  exact ⟨hx.le,by simp [hx]⟩
end OAI.Analysis.PDE.Weak
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SmoothPeriodicExtensionPath ===
section
noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
theorem BanachPathLimit.exists_smoothPathSolution_of_closed_contDiff
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hB₀p : LatticePeriodic e b B₀)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β : ℝ}
    {s : ℕ → SmoothPathSolution e b r B₀ F₀ F₁} {t : ℝ}
    (L : BanachPathLimit e b r B₀ F₀ F₁ hΩD β s t) (ht : t ∈ Icc (0 : ℝ) 1)
    (hfour : ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value))
      {x | r x ≤ 0}) :
    ∃ S : SmoothPathSolution e b r B₀ F₀ F₁, S.t = t ∧
      ∀ x : {x | r x ≤ 0}, B₀ x + S.u x = OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value x := by
  obtain ⟨g, hg, hgp, hgeq⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_latticePeriodic_extension_regular_sublevel_equiv
    (m := n*4) (by omega) (flattenFourSlots n).symm.toContinuousLinearEquiv e b hC
    r hr hrp hbounded hreg (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) L.periodic hfour
  have heq : ∀ x : {x | r x ≤ 0}, g x = OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value x := by
    intro x
    simpa only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] using hgeq x x.property
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by first | exact le_top | (exact WithTop.coe_le_coe.mpr le_top) | (norm_num; try exact le_top))) hreg]
  have hjets := OAI.Analysis.Normed.Function.Holder.C2Holder.classical_extension_derivatives
    (isOpen_lt hr.continuous continuous_const) hclosure L.value g
    (hg.of_le (by norm_num)) heq
  have hfield (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD β OAI.Analysis.Calculus.Quaternion.fourSlots L.value) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots L.value g x (hjets.2 x).symm
  have hactual (x : {x | r x ≤ 0}) :
      OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) = densityPath F₀ F₁ t x ∧
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef := by
    simpa only [hfield x] using L.admissible x
  have hfun : (fun y => B₀ y + (g y - B₀ y)) = g := by
    funext y
    ring
  refine ⟨{
    t := t
    parameter := ht
    u := fun x => g x - B₀ x
    smooth := hg.sub hB₀
    periodic := ?_
    zero := ?_
    positive := ?_
    equation := ?_
  }, rfl, ?_⟩
  · intro x l
    change g (e.symm ((e x).1 + (l : P), (e x).2)) -
      B₀ (e.symm ((e x).1 + (l : P), (e x).2)) = g x - B₀ x
    rw [hgp x l, hB₀p x l]
  · intro x hx
    exact sub_eq_zero.mpr ((heq ⟨x, hx.le⟩).trans (L.boundary ⟨x, hx.le⟩ hx))
  · intro x hx
    rw [hfun]
    exact (hactual ⟨x, hx.le⟩).2
  · intro x hx
    rw [hfun]
    exact (hactual ⟨x, hx.le⟩).1
  · intro x
    change B₀ x + (g x - B₀ x) = OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value x
    calc
      B₀ x + (g x - B₀ x) = g x := by ring
      _ = OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value x := heq x
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.DerivativeTrace ===
section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance closedTraceFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedTraceFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedTraceSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedTraceFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
theorem hasFDerivWithinAt_closure_of_continuous_trace
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {f : E → F} {G : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hd : ∀ x ∈ Ω, HasFDerivAt f (G x) x)
    {x : E} (hx : x ∈ closure Ω) :
    HasFDerivWithinAt f (G x) (closure Ω) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hc hΩ
    (fun y hy => (hf y hy).mono subset_closure)
  have he : G =ᶠ[𝓝[Ω] x] fderiv ℝ f := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y hy).fderiv.symm
  exact ((hG x hx).mono subset_closure).congr' he
theorem contDiffOn_succ_of_derivative_field (n : ℕ) {S : Set E}
    {f : E → F} {G : E → E →L[ℝ] F}
    (hG : ContDiffOn ℝ n G S)
    (hd : ∀ x ∈ S, HasFDerivWithinAt f (G x) S x) :
    ContDiffOn ℝ (n+1) f S := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (n := (n : ℕ∞ω)) (by simp)).mpr
  intro x hx
  rw [insert_eq_of_mem hx]
  exact ⟨S, self_mem_nhdsWithin, by simp, G, hd, hG⟩
theorem contDiffOn_three_closure_of_continuous_traces
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {f : E → F} {G : E → E →L[ℝ] F}
    {H : E → E →L[ℝ] E →L[ℝ] F}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    (hf : ContinuousOn f (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hH : ContinuousOn H (closure Ω)) (hT : ContinuousOn T (closure Ω))
    (hd₀ : ∀ x ∈ Ω, HasFDerivAt f (G x) x)
    (hd₁ : ∀ x ∈ Ω, HasFDerivAt G (H x) x)
    (hd₂ : ∀ x ∈ Ω, HasFDerivAt H (T x) x) :
    ContDiffOn ℝ 3 f (closure Ω) := by
  have hH₁ : ContDiffOn ℝ 1 H (closure Ω) :=
    contDiffOn_succ_of_derivative_field 0 (contDiffOn_zero.mpr hT)
      (fun x hx => hasFDerivWithinAt_closure_of_continuous_trace hΩ hc hH hT hd₂ hx)
  have hG₂ : ContDiffOn ℝ 2 G (closure Ω) :=
    contDiffOn_succ_of_derivative_field 1 hH₁
      (fun x hx => hasFDerivWithinAt_closure_of_continuous_trace hΩ hc hG hH hd₁ hx)
  exact contDiffOn_succ_of_derivative_field 2 hG₂
    (fun x hx => hasFDerivWithinAt_closure_of_continuous_trace hΩ hc hf hG hd₀ hx)
theorem contDiffOn_four_closure_of_continuous_traces
    {Ω : Set E} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {f : E → F} {G : E → E →L[ℝ] F}
    {H : E → E →L[ℝ] E →L[ℝ] F}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    {Q : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    (hf : ContinuousOn f (closure Ω)) (hG : ContinuousOn G (closure Ω))
    (hH : ContinuousOn H (closure Ω)) (hT : ContinuousOn T (closure Ω))
    (hQ : ContinuousOn Q (closure Ω))
    (hd₀ : ∀ x ∈ Ω, HasFDerivAt f (G x) x)
    (hd₁ : ∀ x ∈ Ω, HasFDerivAt G (H x) x)
    (hd₂ : ∀ x ∈ Ω, HasFDerivAt H (T x) x)
    (hd₃ : ∀ x ∈ Ω, HasFDerivAt T (Q x) x) :
    ContDiffOn ℝ 4 f (closure Ω) := by
  have hG₃ : ContDiffOn ℝ 3 G (closure Ω) :=
    contDiffOn_three_closure_of_continuous_traces hΩ hc hG hH hT hQ hd₁ hd₂ hd₃
  exact contDiffOn_succ_of_derivative_field 3 hG₃
    (fun x hx => hasFDerivWithinAt_closure_of_continuous_trace hΩ hc hf hG hd₀ hx)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ChartDerivativeTrace ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasFDerivWithinAt_of_chart_trace
    {Ω D S K : Set E} (hS : IsOpen S) (hc : Convex ℝ S)
    {G P : E → E} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGD : MapsTo G (closure S) D) (hGΩ : MapsTo G S Ω)
    (hPK : MapsTo P K (closure S))
    {a : E} (hPa : P a ∈ closure S) (hK : K ∈ 𝓝[D] a)
    (hinv : (fun x => G (P x)) =ᶠ[𝓝 a] id)
    {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ContinuousOn f D) (hA : ContinuousOn A D)
    (hd : ∀ x ∈ Ω, HasFDerivAt f (A x) x) :
    HasFDerivWithinAt f (A a) D a := by
  let B := fun z => (A (G z)).comp (fderiv ℝ G z)
  have hfG : ContinuousOn (fun z => f (G z)) (closure S) :=
    hf.comp hG.continuous.continuousOn hGD
  have hB : ContinuousOn B (closure S) :=
    (hA.comp hG.continuous.continuousOn hGD).clm_comp
      (hG.continuous_fderiv (by norm_num)).continuousOn
  have hdG : ∀ z ∈ S, HasFDerivAt (fun y => f (G y)) (B z) z := by
    intro z hz
    exact (hd (G z) (hGΩ hz)).comp z
      ((hG.differentiable (by norm_num) z).hasFDerivAt)
  have hclosed := hasFDerivWithinAt_closure_of_continuous_trace hS hc hfG hB hdG hPa
  have hcomposed := hclosed.comp a
    ((hP.differentiable (by norm_num) a).hasFDerivAt.hasFDerivWithinAt) hPK
  have hGP : G (P a) = a := hinv.eq_of_nhds
  have hlinear : (fderiv ℝ G (P a)).comp (fderiv ℝ P a) =
      ContinuousLinearMap.id ℝ E := by
    have hh := hinv.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (G ∘ P) a = fderiv ℝ id a at hh
    rw [((hG.differentiable (by norm_num) (P a)).hasFDerivAt.comp a
      ((hP.differentiable (by norm_num) a).hasFDerivAt)).fderiv, fderiv_id] at hh
    exact hh
  have hder : (B (P a)).comp (fderiv ℝ P a) = A a := by
    dsimp [B]
    rw [ContinuousLinearMap.comp_assoc, hlinear, ContinuousLinearMap.comp_id, hGP]
  rw [hder] at hcomposed
  have he : (fun x => f (G (P x))) =ᶠ[𝓝 a] f := hinv.fun_comp f
  exact (hcomposed.congr_of_eventuallyEq
    (he.symm.filter_mono nhdsWithin_le_nhds) he.symm.eq_of_nhds).mono_of_mem_nhdsWithin hK
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.SlopeFromGradient ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem convex_closedHalfBall (v : E) : Convex ℝ (closedHalfBall v) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hx' : x ∈ Metric.closedBall (0 : E) 1 := by simpa using hx.1
    have hy' : y ∈ Metric.closedBall (0 : E) 1 := by simpa using hy.1
    simpa using (convex_closedBall (0 : E) 1) hx' hy' ha hb hab
  · simpa [inner_add_right, real_inner_smul_right] using
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem boundary_slope_of_gradient (v : E) (hv : ‖v‖ = 1) {u : E → ℝ} {G : ℝ}
    (hu : ∀ x ∈ closedHalfBall v, DifferentiableAt ℝ u x)
    (hgrad : ∀ x ∈ closedHalfBall v, ‖fderiv ℝ u x‖ ≤ G)
    (hzero : ∀ x, ‖x‖ ≤ 1 → inner ℝ v x = 0 → u x = 0) :
    ∀ x ∈ closedHalfBall v, (-G) * inner ℝ v x ≤ u x ∧ u x ≤ G * inner ℝ v x := by
  intro x hx
  let z := x - (inner ℝ v x) • v
  have hz : ‖z‖ ≤ 1 := (norm_tangential_part_le v x hv).trans hx.1
  have hperp : inner ℝ v z = 0 := by
    simp [z, inner_sub_right, real_inner_smul_right, hv]
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le hu hgrad (convex_closedHalfBall v)
    (show z ∈ closedHalfBall v from ⟨hz, by simp [hperp]⟩) hx
  have he : x - z = (inner ℝ v x) • v := by dsimp only [z]; abel
  rw [hzero z hz hperp, sub_zero, Real.norm_eq_abs, he, norm_smul, hv, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hx.2] at hb
  exact ⟨by linarith [(abs_le.mp hb).1], (abs_le.mp hb).2⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.CurvedHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
theorem boundary_chart_normal_holder
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ ι), ‖v‖ = 1 →
      ∀ (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
        (P F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ ι → ℝ),
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 u (F z)) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        lam * ‖w‖ ^ 2 ≤ inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w,
        inner ℝ w (pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, |ellipticTrace A u (F z)| ≤ V) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → u (F z) = 0) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ u (F z) (fderiv ℝ F z v) - fderiv ℝ u (F z') (fderiv ℝ F z' v)| ≤
          C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_normal_holder_local (ι := ι) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Fintype.card_pos
  let K := (V + d * V ^ 3) / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C, hC, hholder⟩ := hholder (-(V * V)) (V * V) K (by nlinarith) hK
  refine ⟨C, hC, ?_⟩
  intro v hv A P F u hF hu hP hinv hDu hDF hDDF hB hlo hhi hLu hzero z z' hz hz' hvz hvz'
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z))
  let W := fun z => u (F z)
  have hW (z) (hz : z ∈ closedHalfBall v) : ContDiffAt ℝ 2 W z := (hu z hz).comp z (hF z hz)
  have hWD (z) (hz : z ∈ closedHalfBall v) : fderiv ℝ W z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) := by
    exact ((hu z hz).differentiableAt (by norm_num)).hasFDerivAt.comp z
      ((hF z hz).differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
  have hWbound (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ W z‖ ≤ V * V := by
    rw [hWD z hz]
    exact ((fderiv ℝ u (F z)).opNorm_comp_le _).trans
      (mul_le_mul (hDu z hz) (hDF z hz) (norm_nonneg _) hV)
  have hWLu (z) (hz : z ∈ openHalfBall v) : |ellipticTrace B W z| ≤ 2 * K * lam * Fintype.card ι := by
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    have hh := ellipticTrace_inverse_pullback_bound A (hP z hzc) (hF z hzc) (hu z hzc) (hinv z hzc)
    have hp : Module.finrank ℝ (EuclideanSpace ℝ ι) *
        ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V ^ 3 := by
      have hd' : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) = d := by simp [d]
      rw [hd']
      calc
        d * ‖B z‖ * ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 F z‖ ≤ d * V * V * V := by
          gcongr
          exact hB z hzc
          exact hDu z hzc
          exact hDDF z hzc
        _ = _ := by ring
    have he : 2 * K * lam * (Fintype.card ι : ℝ) = V + d * V ^ 3 := by
      change 2 * ((V + d * V ^ 3) / (2 * lam * d)) * lam * d = _
      field_simp
    rw [he]
    exact hh.trans (add_le_add (hLu z hz) hp)
  have hslope := boundary_slope_of_gradient v hv
    (fun z hz => (hW z hz).differentiableAt (by norm_num)) hWbound hzero
  have hzmem : z ∈ closedHalfBall v := ⟨by linarith, by simp [hvz]⟩
  have hzmem' : z' ∈ closedHalfBall v := ⟨by linarith, by simp [hvz']⟩
  have hh := hholder v hv B W hW hslope hlo hhi hWLu z z' hz hz' hvz hvz'
  rw [hWD z hzmem, hWD z' hzmem'] at hh
  exact hh
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FieldCalculus ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet InnerProductSpace
section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def fieldDerivative (u : E → ℝ) (T : E → E) (x : E) : ℝ := fderiv ℝ u x (T x)
theorem contDiff_fieldDerivative {u : E → ℝ} {T : E → E} {m n : WithTop ENat}
    (hu : ContDiff ℝ n u) (hT : ContDiff ℝ m T) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (fieldDerivative u T) :=
  (hu.fderiv_right hmn).clm_apply hT
theorem directionalDerivative_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (v x : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (fieldDerivative u T) v x =
      fderiv ℝ u x (fderiv ℝ T x v) + fderiv ℝ (fderiv ℝ u) x v (T x) := by
  unfold OAI.Analysis.PDE.Dirichlet.directionalDerivative fieldDerivative
  rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x) (hT x)]
  rfl
theorem hessian_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (v w x : E) :
    fderiv ℝ (fderiv ℝ (fieldDerivative u T)) x v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w (T x) +
      fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ T x w) +
      fderiv ℝ (fderiv ℝ u) x w (fderiv ℝ T x v) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x v w) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf : ContDiff ℝ 2 (fieldDerivative u T) := contDiff_fieldDerivative hu hT (by norm_num)
  have hD1 := (hu.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDT := (hT.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y => fderiv ℝ T y w) :=
    hDT.clm_apply (differentiable_const w)
  have hfirst : OAI.Analysis.PDE.Dirichlet.directionalDerivative (fieldDerivative u T) w =
      fun y => fderiv ℝ u y (fderiv ℝ T y w) + fderiv ℝ (fderiv ℝ u) y w (T y) :=
    funext (directionalDerivative_fieldDerivative hu2 (hT.differentiable (by norm_num)) w)
  have hconst : fderiv ℝ (fun _ : E => w) x = 0 := by
    simp
  rw [← OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hf v w x, hfirst]
  unfold OAI.Analysis.PDE.Dirichlet.directionalDerivative
  have hadd : fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w) +
      fderiv ℝ (fderiv ℝ u) y w (T y)) x =
      fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w)) x +
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w (T y)) x :=
    (((hD1 x).clm_apply (hQ x)).hasFDerivAt.add
      ((hP x).clm_apply (hT.differentiable (by norm_num) x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (hQ x), fderiv_clm_apply (hP x) (hT.differentiable (by norm_num) x),
    fderiv_clm_apply (hDT x) (differentiableAt_const w),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [hconst, ContinuousLinearMap.comp_zero, zero_add, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm, add_assoc]
end Calculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem hessianOperator_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    fderiv ℝ (gradient (fieldDerivative u T)) x =
      fderiv ℝ (gradient (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x))) x +
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf := contDiff_fieldDerivative hu hT (m := 2) (by norm_num)
  have hd := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) (T x)
  have hl : ContDiff ℝ 2 (fun y => fderiv ℝ u x (T y)) := (fderiv ℝ u x).contDiff.comp hT
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [inner_fderiv_gradient_at hf.contDiffAt, hessian_fieldDerivative hu hT,
    inner_fderiv_gradient_at hd.contDiffAt, OAI.Analysis.PDE.Dirichlet.hessian_directionalDerivative hu,
    ContinuousLinearMap.adjoint_inner_left,
    inner_fderiv_gradient_at hu2.contDiffAt, inner_fderiv_gradient_at hu2.contDiffAt,
    inner_fderiv_gradient_at hl.contDiffAt, second_fderiv_linear_comp _ hT.contDiffAt]
  rw [(hu2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (fderiv ℝ T x v) w]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FieldBounds ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet InnerProductSpace Filter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem hessianOperator_field_error_bound {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    ‖fderiv ℝ (gradient (fieldDerivative u T)) x -
        fderiv ℝ (gradient (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x))) x‖ ≤
      2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
      ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖ := by
  rw [hessianOperator_fieldDerivative hu hT]
  have he : fderiv ℝ (gradient (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x))) x +
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x -
      fderiv ℝ (gradient (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x))) x =
      (fderiv ℝ T x).adjoint.comp (fderiv ℝ (gradient u) x) +
      (fderiv ℝ (gradient u) x).comp (fderiv ℝ T x) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u x (T y))) x := by abel
  rw [he]
  have h1 := (fderiv ℝ T x).adjoint.opNorm_comp_le (fderiv ℝ (gradient u) x)
  rw [ContinuousLinearMap.adjoint.norm_map] at h1
  have h2 := (fderiv ℝ (gradient u) x).opNorm_comp_le (fderiv ℝ T x)
  have h3 := hessian_linear_comp_norm (x := x) (fderiv ℝ u x) hT.contDiffAt
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by nlinarith)
theorem ellipticTrace_field_bound (A : E → E →L[ℝ] E) {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (x : E) :
    |ellipticTrace A (fieldDerivative u T) x| ≤
      |ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x)) x| +
      Module.finrank ℝ E * ‖A x‖ *
        (2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖) := by
  let D := fderiv ℝ (gradient (fieldDerivative u T)) x -
    fderiv ℝ (gradient (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x))) x
  have he : ellipticTrace A (fieldDerivative u T) x -
      ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x)) x =
      LinearMap.trace ℝ E ((A x).comp D).toLinearMap := by
    simp [ellipticTrace, D, ContinuousLinearMap.comp_sub, ContinuousLinearMap.toLinearMap_sub]
  have ht := (abs_trace_le_finrank_norm ((A x).comp D)).trans
    (mul_le_mul_of_nonneg_left ((A x).opNorm_comp_le D) (Nat.cast_nonneg _))
  have hb := mul_le_mul_of_nonneg_left (hessianOperator_field_error_bound hu hT x)
    (mul_nonneg (Nat.cast_nonneg (Module.finrank ℝ E)) (norm_nonneg (A x)))
  have htriangle := abs_sub_le (ellipticTrace A (fieldDerivative u T) x)
    (ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x)) x) 0
  rw [sub_zero, sub_zero, he] at htriangle
  dsimp only [D] at ht
  nlinarith
theorem fderiv_fieldDerivative_bound {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (x : E) :
    ‖fderiv ℝ (fieldDerivative u T) x‖ ≤
      ‖fderiv ℝ u x‖ * ‖fderiv ℝ T x‖ + ‖fderiv ℝ (gradient u) x‖ * ‖T x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he := directionalDerivative_fieldDerivative hu hT v x
  change fderiv ℝ (fieldDerivative u T) x v = _ at he
  rw [he, ← inner_fderiv_gradient_at hu.contDiffAt]
  have h1 := (fderiv ℝ u x).le_opNorm (fderiv ℝ T x v)
  have h2 := (fderiv ℝ T x).le_opNorm v
  have h3 := abs_real_inner_le_norm (fderiv ℝ (gradient u) x v) (T x)
  have h4 := (fderiv ℝ (gradient u) x).le_opNorm v
  have hh := norm_add_le (fderiv ℝ u x (fderiv ℝ T x v))
    (inner ℝ (fderiv ℝ (gradient u) x v) (T x))
  calc
    _ ≤ ‖fderiv ℝ u x (fderiv ℝ T x v)‖ + |inner ℝ (fderiv ℝ (gradient u) x v) (T x)| := hh
    _ ≤ ‖fderiv ℝ u x‖ * (‖fderiv ℝ T x‖ * ‖v‖) +
        (‖fderiv ℝ (gradient u) x‖ * ‖v‖) * ‖T x‖ :=
      add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
        (h3.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)))
    _ = _ := by ring
theorem log_equation_fieldDerivative_bound {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      =ᶠ[nhds x] f) :
    |ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (fieldDerivative u T) x| ≤
    ‖fderiv ℝ f x‖ * ‖T x‖ / |f x| +
      Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) *
        ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)‖ *
        (2 * ‖fderiv ℝ (gradient u) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ u x‖ * ‖iteratedFDeriv ℝ 2 T x‖) := by
  have hd := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) (T x)
  have hid : ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (T x)) x = OAI.Analysis.PDE.Dirichlet.directionalDerivative f (T x) x / f x := by
    rw [OAI.Analysis.PDE.Dirichlet.logRealOperator_linearization _ hd, OAI.Analysis.PDE.Dirichlet.mooreLinearization_directional_eq hu (T x) hf heq,
      heq.eq_of_nhds]
  have hb := ellipticTrace_field_bound
    (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) hu hT x
  rw [hid, abs_div] at hb
  exact hb.trans (add_le_add
    (div_le_div_of_nonneg_right (show |OAI.Analysis.PDE.Dirichlet.directionalDerivative f (T x) x| ≤
      ‖fderiv ℝ f x‖ * ‖T x‖ from (fderiv ℝ f x).le_opNorm (T x)) (abs_nonneg _)) le_rfl)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LogFieldHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
public def chartFieldNormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (T F : E → E) (v z : E) : ℝ :=
  fderiv ℝ (fieldDerivative u T) (F z) (fderiv ℝ F z v)
theorem chartFieldNormal_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {T F : E → E} (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (v z : E) :
    chartFieldNormal u T F v z =
      fderiv ℝ u (F z) (fderiv ℝ T (F z) (fderiv ℝ F z v)) +
      fderiv ℝ (fderiv ℝ u) (F z) (fderiv ℝ F z v) (T (F z)) :=
  directionalDerivative_fieldDerivative hu hT _ _
theorem log_equation_boundary_field_holder {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 →
      ∀ (P F T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
        (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 u → ContDiff ℝ 2 T →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (F z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (F z)‖ / |f (F z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (F z)] f) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → fieldDerivative u T (F z) = 0) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |chartFieldNormal u T F v z - chartFieldNormal u T F v z'| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_chart_normal_holder (ι := Fin n × Fin 4) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
  let W := max V (max (2 * V ^ 2) (V ^ 2 + d * V * (3 * V ^ 2)))
  have hVW : V ≤ W := le_max_left _ _
  have h2W : 2 * V ^ 2 ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h3W : V ^ 2 + d * V * (3 * V ^ 2) ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv P F T u f hu hT hF hP hinv hDu hD2u hT0 hT1 hT2 hF1 hF2 hA hB hlo hhi hf hf1 heq hzero
  have hfield : ContDiff ℝ 2 (fieldDerivative u T) := contDiff_fieldDerivative hu hT (by norm_num)
  apply hholder v hv (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) P F
    (fieldDerivative u T) hF (fun _ _ => hfield.contDiffAt) hP hinv _
    (fun z hz => (hF1 z hz).trans hVW) (fun z hz => (hF2 z hz).trans hVW)
    (fun z hz => (hB z hz).trans hVW) hlo hhi _ hzero
  · intro z hz
    apply (fderiv_fieldDerivative_bound (hu.of_le (by norm_num)) (hT.differentiable (by norm_num)) (F z)).trans
    apply le_trans _ h2W
    have h1 := mul_le_mul (hDu z hz) (hT1 z hz) (norm_nonneg _) hV
    have h2 := mul_le_mul (hD2u z hz) (hT0 z hz) (norm_nonneg _) hV
    nlinarith
  · intro z hz
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    apply (log_equation_fieldDerivative_bound hu hT (hf z hz) (heq z hz)).trans
    apply le_trans _ h3W
    have h0 : ‖fderiv ℝ f (F z)‖ * ‖T (F z)‖ / |f (F z)| ≤ V ^ 2 := by
      rw [mul_div_right_comm]
      have h := mul_le_mul (hf1 z hz) (hT0 z hzc) (norm_nonneg _) hV
      nlinarith
    have h1 : 2 * ‖fderiv ℝ (gradient u) (F z)‖ * ‖fderiv ℝ T (F z)‖ +
        ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 T (F z)‖ ≤ 3 * V ^ 2 := by
      have h := mul_le_mul (hD2u z hzc) (hT1 z hzc) (norm_nonneg _) hV
      have h' := mul_le_mul (hDu z hzc) (hT2 z hzc) (norm_nonneg _) hV
      nlinarith
    apply add_le_add h0
    change d * ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))‖ * _ ≤ _
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hA z hzc) (Nat.cast_nonneg _)) h1
      (by positivity) (by positivity)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.HessianNorm ===
section
open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem toDual_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    toDual ℝ E (fderiv ℝ (gradient f) x v) = fderiv ℝ (fderiv ℝ f) x v := by
  ext w
  exact inner_fderiv_gradient hf x v w
theorem norm_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  rw [← toDual_fderiv_gradient hf x v]
  exact ((toDual ℝ E).norm_map _).symm
theorem norm_fderiv_gradient_sub {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  simp only [sub_apply]
  rw [← toDual_fderiv_gradient hf x v, ← toDual_fderiv_gradient hf y v, ← map_sub]
  exact ((toDual ℝ E).norm_map _).symm
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Correction ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
section Norms
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem fderiv_clm_apply_norm_le {f : E → F →L[ℝ] G} {g : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => f y (g y)) x‖ ≤
      ‖f x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ * ‖g x‖ := by
  rw [fderiv_clm_apply hf hg]
  exact (norm_add_le _ _).trans (add_le_add ((f x).opNorm_comp_le _)
    (by simpa only [ContinuousLinearMap.opNorm_flip] using (fderiv ℝ f x).flip.le_opNorm (g x)))
theorem second_fderiv_norm_le_iterated {g : E → F} (x : E) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _)
  intro v w
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh
end Norms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def fieldNormalCorrection (u : E → ℝ) (T F : E → E) (v z : E) : ℝ :=
  fderiv ℝ u (F z) (fderiv ℝ T (F z) (fderiv ℝ F z v))
theorem fieldNormalCorrection_derivative_bound
    {u : E → ℝ} {T F : E → E} {v z : E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hT : ContDiff ℝ 2 T) (hF : ContDiffAt ℝ 2 F z)
    (hV : 0 ≤ V) (hv : ‖v‖ ≤ 1)
    (hu1 : ‖fderiv ℝ u (F z)‖ ≤ V) (hu2 : ‖fderiv ℝ (gradient u) (F z)‖ ≤ V)
    (hT1 : ‖fderiv ℝ T (F z)‖ ≤ V) (hT2 : ‖iteratedFDeriv ℝ 2 T (F z)‖ ≤ V)
    (hF1 : ‖fderiv ℝ F z‖ ≤ V) (hF2 : ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) :
    DifferentiableAt ℝ (fieldNormalCorrection u T F v) z ∧
    ‖fderiv ℝ (fieldNormalCorrection u T F v) z‖ ≤ V ^ 3 + 2 * V ^ 4 := by
  let a := fun y => fderiv ℝ u (F y)
  let b := fun y => fderiv ℝ T (F y)
  let c := fun y => fderiv ℝ F y v
  have hFd := hF.differentiableAt (by norm_num)
  have hau := (hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (F z)
  have hbT := (hT.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (F z)
  have hcF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ha : DifferentiableAt ℝ a z := hau.comp z hFd
  have hb : DifferentiableAt ℝ b z := hbT.comp z hFd
  have hc : DifferentiableAt ℝ c z := hcF.clm_apply (differentiableAt_const v)
  have hbc : DifferentiableAt ℝ (fun y => b y (c y)) z := hb.clm_apply hc
  have habc : DifferentiableAt ℝ (fieldNormalCorrection u T F v) z := ha.clm_apply hbc
  refine ⟨habc, ?_⟩
  have hDa : ‖fderiv ℝ a z‖ ≤ V ^ 2 := by
    rw [show fderiv ℝ a z = (fderiv ℝ (fderiv ℝ u) (F z)).comp (fderiv ℝ F z) from
      (hau.hasFDerivAt.comp z hFd.hasFDerivAt).fderiv]
    have he := norm_fderiv_gradient hu (F z)
    have hh := (fderiv ℝ (fderiv ℝ u) (F z)).opNorm_comp_le (fderiv ℝ F z)
    rw [← he] at hh
    exact hh.trans (by nlinarith [mul_le_mul hu2 hF1 (norm_nonneg _) hV])
  have hDb : ‖fderiv ℝ b z‖ ≤ V ^ 2 := by
    rw [show fderiv ℝ b z = (fderiv ℝ (fderiv ℝ T) (F z)).comp (fderiv ℝ F z) from
      (hbT.hasFDerivAt.comp z hFd.hasFDerivAt).fderiv]
    have hm := mul_le_mul ((second_fderiv_norm_le_iterated (F z)).trans hT2) hF1 (norm_nonneg _) hV
    exact ((fderiv ℝ (fderiv ℝ T) (F z)).opNorm_comp_le _).trans (by nlinarith)
  have hcz : ‖c z‖ ≤ V := by
    exact ((fderiv ℝ F z).le_opNorm v).trans (by nlinarith [mul_le_mul hF1 hv (norm_nonneg _) hV])
  have hDc : ‖fderiv ℝ c z‖ ≤ V := by
    have hh := fderiv_clm_apply_norm_le hcF (differentiableAt_const v)
    have hz : fderiv ℝ (fun _ : E => v) z = 0 := by simp
    rw [hz, norm_zero, mul_zero, zero_add] at hh
    have hm := mul_le_mul ((second_fderiv_norm_le_iterated z).trans hF2) hv (norm_nonneg _) hV
    exact hh.trans (by nlinarith)
  have hbcz : ‖b z (c z)‖ ≤ V ^ 2 :=
    ((fderiv ℝ T (F z)).le_opNorm (c z)).trans (by nlinarith [mul_le_mul hT1 hcz (norm_nonneg _) hV])
  have hDbc : ‖fderiv ℝ (fun y => b y (c y)) z‖ ≤ V ^ 2 + V ^ 3 := by
    apply (fderiv_clm_apply_norm_le hb hc).trans
    have h1 := mul_le_mul hT1 hDc (norm_nonneg _) hV
    have h2 := mul_le_mul hDb hcz (norm_nonneg _) (sq_nonneg V)
    dsimp only [b] at *
    nlinarith
  apply (fderiv_clm_apply_norm_le ha hbc).trans
  have h1 := mul_le_mul hu1 hDbc (norm_nonneg _) hV
  have h2 := mul_le_mul hDa hbcz (norm_nonneg _) (sq_nonneg V)
  dsimp only [a] at *
  nlinarith
theorem fieldNormalCorrection_lipschitz
    {u : E → ℝ} {T F : E → E} {v : E} {V : ℝ} {S : Set E}
    (hu : ContDiff ℝ 2 u) (hT : ContDiff ℝ 2 T) (hS : Convex ℝ S)
    (hF : ∀ z ∈ S, ContDiffAt ℝ 2 F z) (hV : 0 ≤ V) (hv : ‖v‖ ≤ 1)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (F z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (F z)‖ ≤ V)
    (hT1 : ∀ z ∈ S, ‖fderiv ℝ T (F z)‖ ≤ V)
    (hT2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 T (F z)‖ ≤ V)
    (hF1 : ∀ z ∈ S, ‖fderiv ℝ F z‖ ≤ V)
    (hF2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    |fieldNormalCorrection u T F v z - fieldNormalCorrection u T F v z'| ≤
      (V ^ 3 + 2 * V ^ 4) * ‖z - z'‖ := by
  have hb (y) (hy : y ∈ S) := fieldNormalCorrection_derivative_bound hu hT (hF y hy)
    hV hv (hu1 y hy) (hu2 y hy) (hT1 y hy) (hT2 y hy) (hF1 y hy) (hF2 y hy)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun y hy => (hb y hy).1)
    (fun y hy => (hb y hy).2) hS hz' hz
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Curvature ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem operator_norm_le_of_inner_unit (A : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |inner ℝ (A v) w| ≤ C) : ‖A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  by_cases hz : A v = 0
  · simpa [hz] using hC
  have hp : 0 < ‖A v‖ := norm_pos_iff.mpr hz
  let w := ‖A v‖⁻¹ • A v
  have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (A v) w = ‖A v‖ := by
    simp only [w, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  simpa only [hi, abs_of_nonneg (norm_nonneg _)] using h v w hv.le hw
public def chartCurvature (u : E → ℝ) (G : E → E) (z : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient (fun y => fderiv ℝ u (G z) (G y))) z
theorem chartCurvature_inner {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z v w : E) :
    inner ℝ (chartCurvature u G z v) w =
      fderiv ℝ u (G z) (fderiv ℝ (fderiv ℝ G) z v w) := by
  have hL : ContDiff ℝ 2 (fun y => fderiv ℝ u (G z) (G y)) := (fderiv ℝ u (G z)).contDiff.comp hG
  rw [chartCurvature, inner_fderiv_gradient_at hL.contDiffAt,
    second_fderiv_linear_comp _ hG.contDiffAt]
theorem chartCurvature_difference {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z z' : E) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤
      ‖fderiv ℝ u (G z) - fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z‖ +
      ‖fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z - fderiv ℝ (fderiv ℝ G) z'‖ := by
  apply operator_norm_le_of_inner_unit _ (by positivity)
  intro v w hv hw
  simp only [sub_apply, inner_sub_left, chartCurvature_inner hG]
  let L := fderiv ℝ u (G z)
  let L' := fderiv ℝ u (G z')
  let B := fderiv ℝ (fderiv ℝ G) z
  let B' := fderiv ℝ (fderiv ℝ G) z'
  have hid : L (B v w) - L' (B' v w) = (L - L') (B v w) + L' ((B - B') v w) := by
    simp only [sub_apply, map_sub]
    ring
  change |L (B v w) - L' (B' v w)| ≤ _
  rw [hid]
  have hb : ‖B v w‖ ≤ ‖B‖ := by
    exact (B.le_opNorm₂ v w).trans (by nlinarith [norm_nonneg B, mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  have hb' : ‖(B - B') v w‖ ≤ ‖B - B'‖ := by
    exact ((B - B').le_opNorm₂ v w).trans
      (by nlinarith [norm_nonneg (B - B'), mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact ((L - L').le_opNorm (B v w)).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  · exact (L'.le_opNorm ((B - B') v w)).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
omit [FiniteDimensional ℝ E] in
theorem third_fderiv_norm_le_iterated {G : E → E} (z : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z‖ ≤ ‖iteratedFDeriv ℝ 3 G z‖ := by
  have h := second_fderiv_norm_le_iterated (g := fderiv ℝ G) z
  simpa only [norm_iteratedFDeriv_fderiv] using h
theorem chartCurvature_lipschitz {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤ (V ^ 3 + V ^ 2) * ‖z - z'‖ := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD2G : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda (y) : DifferentiableAt ℝ (fun y => fderiv ℝ u (G y)) y :=
    (hDu.differentiable (by norm_num) (G y)).comp y (hG.differentiable (by norm_num) y)
  have hba (y) (hy : y ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ u (G y)) y‖ ≤ V ^ 2 := by
    rw [show fderiv ℝ (fun y => fderiv ℝ u (G y)) y =
        (fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y) from
        ((hDu.differentiable (by norm_num) (G y)).hasFDerivAt.comp y
          (hG.differentiable (by norm_num) y).hasFDerivAt).fderiv]
    have hh := (fderiv ℝ (fderiv ℝ u) (G y)).opNorm_comp_le (fderiv ℝ G y)
    rw [← norm_fderiv_gradient hu] at hh
    exact hh.trans (by nlinarith [mul_le_mul (hu2 y hy) (hG1 y hy) (norm_nonneg _) hV])
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hda y) hba hS hz' hz
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y (_ : y ∈ S) => hD2G.differentiable (by norm_num) y)
    (fun y hy => (third_fderiv_norm_le_iterated y).trans (hG3 y hy)) hS hz' hz
  apply (chartCurvature_difference (hG.of_le (by norm_num)) u z z').trans
  have h1 := mul_le_mul ha ((second_fderiv_norm_le_iterated z).trans (hG2 z hz))
    (norm_nonneg _) (by positivity : 0 ≤ V ^ 2 * ‖z - z'‖)
  have h2 := mul_le_mul (hu1 z' hz') hb (norm_nonneg _) hV
  nlinarith
theorem hessianOperator_lipschitz {f : E → ℝ} {S : Set E} {V : ℝ}
    (hf : ContDiff ℝ 3 f) (hS : Convex ℝ S)
    (h3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 f x‖ ≤ V)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ V * ‖x - y‖ := by
  have hDf : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD2f : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := hDf.fderiv_right (by norm_num)
  have hbound (z) (hz : z ∈ S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ V := by
    have hh := second_fderiv_norm_le_iterated (g := fderiv ℝ f) z
    have hh' : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ ‖iteratedFDeriv ℝ 3 f z‖ := by
      simpa only [norm_iteratedFDeriv_fderiv] using hh
    exact hh'.trans (h3 z hz)
  have hd := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ S) => hD2f.differentiable (by norm_num) z) hbound hS hy hx
  apply le_trans _ hd
  apply operator_norm_le_of_inner_unit _ (norm_nonneg _)
  intro v w hv hw
  simp only [sub_apply, inner_sub_left,
    inner_fderiv_gradient_at (hf.of_le (by norm_num)).contDiffAt]
  change ‖(fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y) v w‖ ≤ _
  apply (ContinuousLinearMap.le_opNorm₂ _ v w).trans
  nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y),
    mul_le_mul hv hw (norm_nonneg _) zero_le_one]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FieldRemainder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Filter Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem fieldDerivative_sub {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (T : E → E) : fieldDerivative (fun x => f x - g x) T =
      fun x => fieldDerivative f T x - fieldDerivative g T x := by
  funext x
  unfold fieldDerivative
  rw [show fderiv ℝ (fun x => f x - g x) x = fderiv ℝ f x - fderiv ℝ g x from
    ((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).fderiv]
  rfl
theorem ellipticTrace_sub (A : E → E →L[ℝ] E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    ellipticTrace A (fun y => f y - g y) x = ellipticTrace A f x - ellipticTrace A g x := by
  simpa only [neg_one_smul, sub_eq_add_neg, neg_one_mul] using ellipticTrace_add_smul A hf hg (-1) x
theorem ellipticTrace_abs_norm_bound (A : E → E →L[ℝ] E) (f : E → ℝ) (x : E) :
    |ellipticTrace A f x| ≤ Module.finrank ℝ E * ‖A x‖ * ‖fderiv ℝ (gradient f) x‖ := by
  have hb := mul_le_mul_of_nonneg_left ((A x).opNorm_comp_le (fderiv ℝ (gradient f) x))
    (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  exact (abs_trace_le_finrank_norm ((A x).comp (fderiv ℝ (gradient f) x))).trans
    (by simpa only [mul_assoc] using hb)
theorem log_equation_field_remainder_bound {n : ℕ}
    {ψ B f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hψ : ContDiff ℝ 3 ψ) (hB : ContDiff ℝ 3 B) (hT : ContDiff ℝ 2 T) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) =ᶠ[𝓝 x] f) :
    |ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y))
      (fieldDerivative (fun y => ψ y - B y) T) x| ≤
      ‖fderiv ℝ f x‖ * ‖T x‖ / |f x| +
      Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)‖ *
        (2 * ‖fderiv ℝ (gradient ψ) x‖ * ‖fderiv ℝ T x‖ +
          ‖fderiv ℝ ψ x‖ * ‖iteratedFDeriv ℝ 2 T x‖ +
          ‖fderiv ℝ (gradient (fieldDerivative B T)) x‖) := by
  rw [fieldDerivative_sub (hψ.differentiable (by norm_num)) (hB.differentiable (by norm_num)),
    ellipticTrace_sub _ (contDiff_fieldDerivative hψ hT (by norm_num))
      (contDiff_fieldDerivative hB hT (by norm_num))]
  have hmain := log_equation_fieldDerivative_bound hψ hT hf heq
  have hback := ellipticTrace_abs_norm_bound
    (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) (fieldDerivative B T) x
  have ht := abs_sub_le
    (ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) (fieldDerivative ψ T) x)
    0 (ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) (fieldDerivative B T) x)
  simp only [sub_zero, zero_sub, abs_neg] at ht
  nlinarith
theorem exists_background_field_bounds {B : E → ℝ} {T : E → E}
    (hB : ContDiff ℝ 3 B) (hT : ContDiff ℝ 2 T) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K,
      ‖fderiv ℝ (fieldDerivative B T) x‖ ≤ C ∧
      ‖fderiv ℝ (gradient (fieldDerivative B T)) x‖ ≤ C := by
  have hW : ContDiff ℝ 2 (fieldDerivative B T) := contDiff_fieldDerivative hB hT (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ (fieldDerivative B T)) := hW.fderiv_right (by norm_num)
  have hc2 : Continuous (fun x => ‖iteratedFDeriv ℝ 2 (fieldDerivative B T) x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hW.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hD.continuous.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  refine ⟨max 1 (max C1 C2), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx
  refine ⟨(hC1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  rw [norm_fderiv_gradient hW]
  have hi : ‖iteratedFDeriv ℝ 2 (fieldDerivative B T) x‖ ≤ C2 := by simpa using hC2 x hx
  have hh := (second_fderiv_norm_le_iterated x).trans hi
  exact hh.trans ((le_max_right _ _).trans (le_max_right _ _))
theorem field_remainder_fderiv_bound {ψ B : E → ℝ} {T : E → E}
    (hψ : ContDiff ℝ 3 ψ) (hB : ContDiff ℝ 3 B) (hT : ContDiff ℝ 2 T) (x : E) :
    ‖fderiv ℝ (fieldDerivative (fun y => ψ y - B y) T) x‖ ≤
      ‖fderiv ℝ ψ x‖ * ‖fderiv ℝ T x‖ + ‖fderiv ℝ (gradient ψ) x‖ * ‖T x‖ +
        ‖fderiv ℝ (fieldDerivative B T) x‖ := by
  have hp := (contDiff_fieldDerivative hψ hT (by norm_num)).differentiable (by norm_num) x
  have hb := (contDiff_fieldDerivative hB hT (by norm_num)).differentiable (by norm_num) x
  rw [fieldDerivative_sub (hψ.differentiable (by norm_num)) (hB.differentiable (by norm_num))]
  rw [show fderiv ℝ (fun y => fieldDerivative ψ T y - fieldDerivative B T y) x =
    fderiv ℝ (fieldDerivative ψ T) x - fderiv ℝ (fieldDerivative B T) x from
      (hp.hasFDerivAt.sub hb.hasFDerivAt).fderiv]
  exact (norm_sub_le _ _).trans (add_le_add
    (fderiv_fieldDerivative_bound (hψ.of_le (by norm_num)) (hT.differentiable (by norm_num)) x) le_rfl)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LogRemainderHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
theorem log_equation_boundary_remainder_holder {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ V : ℝ, 0 ≤ V →
      ∃ C : ℝ, 0 < C ∧
      ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 →
      ∀ (P F T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
        (u B f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 u → ContDiff ℝ 3 B → ContDiff ℝ 2 T →
      (∀ z ∈ closedHalfBall v, ContDiffAt ℝ 2 F z) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ P (F z)) →
      (∀ z ∈ closedHalfBall v, (fun y => P (F y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 T (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (fieldDerivative B T) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient (fieldDerivative B T)) (F z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 F z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (F z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (F z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (F z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (F z)‖ / |f (F z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (F z)] f) →
      (∀ z, ‖z‖ ≤ 1 → inner ℝ v z = 0 → fieldDerivative (fun y => u y - B y) T (F z) = 0) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |chartFieldNormal (fun y => u y - B y) T F v z - chartFieldNormal (fun y => u y - B y) T F v z'| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := boundary_chart_normal_holder (ι := Fin n × Fin 4) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro V hV
  let d : ℝ := Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
  let W := max V (max (2 * V ^ 2 + V) (V ^ 2 + d * V * (3 * V ^ 2 + V)))
  have hVW : V ≤ W := le_max_left _ _
  have h2W : 2 * V ^ 2 + V ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h3W : V ^ 2 + d * V * (3 * V ^ 2 + V) ≤ W := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv P F T u B f hu hB hT hF hP hinv hDu hD2u hT0 hT1 hT2 hBack1 hBack2 hF1 hF2 hA hBB hlo hhi hf hf1 heq hzero
  have hfield : ContDiff ℝ 2 (fieldDerivative (fun y => u y - B y) T) :=
    contDiff_fieldDerivative (hu.sub hB) hT (by norm_num)
  apply hholder v hv (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) P F
    (fieldDerivative (fun y => u y - B y) T) hF (fun _ _ => hfield.contDiffAt) hP hinv _
    (fun z hz => (hF1 z hz).trans hVW) (fun z hz => (hF2 z hz).trans hVW)
    (fun z hz => (hBB z hz).trans hVW) hlo hhi _ hzero
  · intro z hz
    apply (field_remainder_fderiv_bound hu hB hT (F z)).trans
    apply le_trans _ h2W
    have h1 := mul_le_mul (hDu z hz) (hT1 z hz) (norm_nonneg _) hV
    have h2 := mul_le_mul (hD2u z hz) (hT0 z hz) (norm_nonneg _) hV
    have h3 := hBack1 z hz
    nlinarith
  · intro z hz
    have hzc : z ∈ closedHalfBall v := ⟨hz.1.le, hz.2.le⟩
    apply (log_equation_field_remainder_bound hu hB hT (hf z hz) (heq z hz)).trans
    apply le_trans _ h3W
    have h0 : ‖fderiv ℝ f (F z)‖ * ‖T (F z)‖ / |f (F z)| ≤ V ^ 2 := by
      rw [mul_div_right_comm]
      have h := mul_le_mul (hf1 z hz) (hT0 z hzc) (norm_nonneg _) hV
      nlinarith
    have h1 : 2 * ‖fderiv ℝ (gradient u) (F z)‖ * ‖fderiv ℝ T (F z)‖ +
        ‖fderiv ℝ u (F z)‖ * ‖iteratedFDeriv ℝ 2 T (F z)‖ +
        ‖fderiv ℝ (gradient (fieldDerivative B T)) (F z)‖ ≤ 3 * V ^ 2 + V := by
      have h := mul_le_mul (hD2u z hzc) (hT1 z hzc) (norm_nonneg _) hV
      have h' := mul_le_mul (hDu z hzc) (hT2 z hzc) (norm_nonneg _) hV
      have h'' := hBack2 z hzc
      nlinarith
    apply add_le_add h0
    change d * ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (F z))‖ * _ ≤ _
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hA z hzc) (Nat.cast_nonneg _)) h1
      (by positivity) (by positivity)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Fields ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def chartTangentField (F P : E → E) (e y : E) : E := fderiv ℝ F (P y) e
omit [FiniteDimensional ℝ E] in
theorem contDiff_chartTangentField {F P : E → E}
    (hF : ContDiff ℝ 3 F) (hP : ContDiff ℝ 3 P) (e : E) :
    ContDiff ℝ 2 (chartTangentField F P e) := by
  have hDF : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  exact (hDF.comp (hP.of_le (by norm_num))).clm_apply contDiff_const
omit [FiniteDimensional ℝ E] in
theorem chart_field_comp {F P : E → E} {u : E → ℝ}
    (hF : Differentiable ℝ F) (hu : Differentiable ℝ u) (e z : E)
    (hinv : P (F z) = z) :
    fieldDerivative u (chartTangentField F P e) (F z) =
      fderiv ℝ (fun y => u (F y)) z e := by
  rw [show fderiv ℝ (fun y => u (F y)) z =
      (fderiv ℝ u (F z)).comp (fderiv ℝ F z) from
      ((hu (F z)).hasFDerivAt.comp z (hF z).hasFDerivAt).fderiv]
  simp only [fieldDerivative, chartTangentField, hinv, ContinuousLinearMap.comp_apply]
omit [FiniteDimensional ℝ E] in
theorem chart_field_normal_eq {F P : E → E} {u : E → ℝ}
    (hF : ContDiff ℝ 3 F) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (e v z : E) (hinv : (fun y => P (F y)) =ᶠ[𝓝 z] id) :
    chartFieldNormal u (chartTangentField F P e) F v z =
      fderiv ℝ (fderiv ℝ (fun y => u (F y))) z v e := by
  have hT := contDiff_chartTangentField hF hP e
  have hW : ContDiff ℝ 2 (fieldDerivative u (chartTangentField F P e)) :=
    contDiff_fieldDerivative hu hT (by norm_num)
  have hcomp : (fun y => fieldDerivative u (chartTangentField F P e) (F y)) =ᶠ[𝓝 z]
      (fun y => fderiv ℝ (fun q => u (F q)) y e) := by
    filter_upwards [hinv] with y hy
    exact chart_field_comp (hF.differentiable (by norm_num))
      (hu.differentiable (by norm_num)) e y hy
  have hder := hcomp.fderiv_eq (𝕜 := ℝ)
  have hl : fderiv ℝ (fun y => fieldDerivative u (chartTangentField F P e) (F y)) z =
      (fderiv ℝ (fieldDerivative u (chartTangentField F P e)) (F z)).comp (fderiv ℝ F z) :=
    ((hW.differentiable (by norm_num) (F z)).hasFDerivAt.comp z
      (hF.differentiable (by norm_num) z).hasFDerivAt).fderiv
  have hUF : ContDiff ℝ 3 (fun y => u (F y)) := hu.comp hF
  have hDUF : ContDiff ℝ 2 (fderiv ℝ (fun y => u (F y))) := hUF.fderiv_right (by norm_num)
  have hr := ((hDUF.differentiable (by norm_num) z).hasFDerivAt.clm_apply
    (hasFDerivAt_const e z)).fderiv
  rw [hl, hr] at hder
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L v) hder
  simpa [chartFieldNormal] using hh
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FlatJet ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem flat_boundary_first_jet_of_local_zero {u : E → ℝ} {z : E} (hu : DifferentiableAt ℝ u z)
    {v e : E} (hv : ‖v‖ = 1) (hvz : inner ℝ v z = 0) (he : inner ℝ v e = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z e = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  apply OAI.Analysis.PDE.Dirichlet.level_set_derivative_zero ell.hasStrictFDerivAt hell hu.hasFDerivAt _ he
  filter_upwards [hzero] with y hy hlevel
  exact hy (hlevel.trans hvz)
theorem flat_boundary_first_jet {u : E → ℝ} (hu : Differentiable ℝ u)
    {v z e : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (he : inner ℝ v e = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z e = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  apply OAI.Analysis.PDE.Dirichlet.level_set_derivative_zero ell.hasStrictFDerivAt hell (hu z).hasFDerivAt _ he
  filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)] with y hy
  intro hlevel
  apply hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le)
  change inner ℝ v y = inner ℝ v z at hlevel
  exact hlevel.trans hvz
theorem flat_boundary_second_jet {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {v z e f : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (he : inner ℝ v e = 0) (hf : inner ℝ v f = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ (fderiv ℝ u) z e f = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  have hl : ∀ᶠ y in 𝓝 z, ell y = ell z → u y = 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : E) 1 by simpa using hz)] with y hy
    intro hlevel
    apply hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le)
    exact hlevel.trans hvz
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor
    (by simpa only [ell.hasFDerivAt.fderiv] using ell.hasStrictFDerivAt (x := z))
    (by simpa only [ell.hasFDerivAt.fderiv] using hell) (hu.differentiable (by norm_num) z) hl
  have hder : fderiv ℝ (ell : E → ℝ) = fun _ => ell := funext fun y => ell.hasFDerivAt.fderiv
  have hh := OAI.Analysis.PDE.Dirichlet.level_set_tangent_hessian (x := z) (v := e) (z := f) ell.contDiff hu
    (by simpa only [hder] using hell) hl ha
    (by rw [hder]; exact he) (by rw [hder]; exact hf)
  simpa [hder] using hh
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.EllipticRecovery ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem traceRight_add_left (D R A : E →L[ℝ] E) :
    traceRight (D + R) A = traceRight D A + traceRight R A := by
  simp [traceRight, ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add]
omit [FiniteDimensional ℝ E] in
theorem traceRight_smul_left (t : ℝ) (D A : E →L[ℝ] E) :
    traceRight (t • D) A = t * traceRight D A := by
  simp [traceRight, ContinuousLinearMap.toLinearMap_smul]
omit [FiniteDimensional ℝ E] in
theorem traceRight_neg_left (D A : E →L[ℝ] E) : traceRight (-D) A = -traceRight D A := by
  simp [traceRight, ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg]
theorem traceRight_rankOne_left (A : E →L[ℝ] E) (v : E) :
    traceRight (rankOne ℝ v v) A = inner ℝ v (A v) := by
  rw [← traceRight_rankOne A v v]
  exact LinearMap.trace_mul_comm ℝ A.toLinearMap (rankOne ℝ v v).toLinearMap
theorem abs_traceRight_bound (D A : E →L[ℝ] E) :
    |traceRight D A| ≤ Module.finrank ℝ E * ‖A‖ * ‖D‖ := by
  have hm := mul_le_mul_of_nonneg_left (A.opNorm_comp_le D) (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))
  exact (abs_trace_le_finrank_norm (A.comp D)).trans
    (by simpa only [mul_assoc] using hm)
theorem normal_entry_recovery (A B R : E →L[ℝ] E) (v : E) {t delta lam N : ℝ}
    (_ : 0 ≤ lam) (_ : 0 ≤ N)
    (hA : lam ≤ inner ℝ v (A v)) (hB : lam ≤ inner ℝ v (B v))
    (hAn : ‖A‖ ≤ N) (hBn : ‖B‖ ≤ N)
    (hupper : delta ≤ traceRight (t • rankOne ℝ v v + R) A)
    (hlower : -delta ≤ traceRight (-(t • rankOne ℝ v v + R)) B) :
    lam * |t| ≤ |delta| + Module.finrank ℝ E * N * ‖R‖ := by
  have hRA : |traceRight R A| ≤ Module.finrank ℝ E * N * ‖R‖ :=
    (abs_traceRight_bound R A).trans (by gcongr)
  have hRB : |traceRight R B| ≤ Module.finrank ℝ E * N * ‖R‖ :=
    (abs_traceRight_bound R B).trans (by gcongr)
  rw [traceRight_add_left, traceRight_smul_left, traceRight_rankOne_left] at hupper
  rw [traceRight_neg_left, traceRight_add_left, traceRight_smul_left, traceRight_rankOne_left] at hlower
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hmul := mul_le_mul_of_nonneg_left hB ht
    linarith [le_abs_self delta, neg_abs_le (traceRight R B)]
  · rw [abs_of_nonpos ht]
    have hmul := mul_le_mul_of_nonpos_left hA ht
    linarith [neg_abs_le delta, le_abs_self (traceRight R A)]
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.RemainderNorm ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem normal_remainder_operator_norm (H : E →L[ℝ] E) {ν : E}
    (hν : ‖ν‖ = 1) (hH : H.toLinearMap.IsSymmetric) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (ht : ∀ v w, inner ℝ ν v = 0 → inner ℝ ν w = 0 →
      |inner ℝ (H v) w| ≤ T * ‖v‖ * ‖w‖)
    (hm : ∀ v, inner ℝ ν v = 0 → |inner ℝ (H ν) v| ≤ M * ‖v‖) :
    ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ 4 * T + 4 * M := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (toDual ℝ E).toContinuousLinearMap.comp H
  let R := H - inner ℝ (H ν) ν • rankOne ℝ ν ν
  have hB (v w : E) : B v w = inner ℝ (H v) w := rfl
  have hs (v w : E) : B v w = B w v := by
    rw [hB, hB]
    exact (hH v w).trans (real_inner_comm v (H w)).symm
  have he (v w : E) : inner ℝ (R v) w =
      B v w - B ν ν * inner ℝ ν v * inner ℝ ν w := by
    simp only [R, sub_apply, smul_apply, rankOne_apply, inner_sub_left,
      real_inner_smul_left, hB]
    ring
  have hunit (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      |inner ℝ (R v) w| ≤ 4 * T + 4 * M := by
    rw [he]
    exact OAI.Analysis.PDE.Dirichlet.normal_remainder_abs_bound B hν hv hw hs hT hM ht hm
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  change ‖R v‖ ≤ 4 * T + 4 * M
  by_cases hz : R v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖R v‖ := norm_pos_iff.mpr hz
  let w := (‖R v‖⁻¹ : ℝ) • R v
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (R v) w = ‖R v‖ := by
    rw [show w = (‖R v‖⁻¹ : ℝ) • R v from rfl, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  have hb := hunit v w hv.le hw.le
  rwa [hi, abs_of_nonneg (norm_nonneg _)] at hb
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FlatRemainder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem linear_form_tangent_bound (ell : E →L[ℝ] ℝ) (v : E) {M : ℝ}
    (hb : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 → |ell e| ≤ M) :
    ∀ e, inner ℝ v e = 0 → |ell e| ≤ M * ‖e‖ := by
  intro e he
  by_cases hz : e = 0
  · simp [hz]
  have hp : 0 < ‖e‖ := norm_pos_iff.mpr hz
  let q := ‖e‖⁻¹ • e
  have hq : ‖q‖ ≤ 1 := by simp [q, norm_smul, hp.ne']
  have hvq : inner ℝ v q = 0 := by simp [q, real_inner_smul_right, he]
  have h := hb q hq hvq
  have heq : ell q = ‖e‖⁻¹ * ell e := by simp [q]
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hp)] at h
  have hh := mul_le_mul_of_nonneg_left h hp.le
  calc
    |ell e| = ‖e‖ * (‖e‖⁻¹ * |ell e|) := by field_simp
    _ ≤ ‖e‖ * M := hh
    _ = M * ‖e‖ := mul_comm _ _
theorem flat_hessian_remainder_bound {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    {v z z' : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → w y = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ w) z v e - fderiv ℝ (fderiv ℝ w) z' v e| ≤ M) :
    let H := fderiv ℝ (gradient w) z - fderiv ℝ (gradient w) z'
    ‖H - inner ℝ (H v) v • rankOne ℝ v v‖ ≤ 4 * M := by
  dsimp only
  let H := fderiv ℝ (gradient w) z - fderiv ℝ (gradient w) z'
  have hH : H.toLinearMap.IsSymmetric :=
    (fderiv_gradient_isSymmetric hw z).sub (fderiv_gradient_isSymmetric hw z')
  have heval (a b : E) : inner ℝ (H a) b =
      fderiv ℝ (fderiv ℝ w) z a b - fderiv ℝ (fderiv ℝ w) z' a b := by
    simp only [H, sub_apply, inner_sub_left, inner_fderiv_gradient_at hw.contDiffAt]
  have ht (a b : E) (ha : inner ℝ v a = 0) (hb : inner ℝ v b = 0) : inner ℝ (H a) b = 0 := by
    rw [heval, flat_boundary_second_jet hw hv hz hvz ha hb hzero,
      flat_boundary_second_jet hw hv hz' hvz' ha hb hzero, sub_self]
  have hm' : ∀ e, inner ℝ v e = 0 → |inner ℝ (H v) e| ≤ M * ‖e‖ := by
    apply linear_form_tangent_bound ((toDual ℝ E) (H v)) v
    intro e he hve
    change |inner ℝ (H v) e| ≤ M
    rw [heval]
    exact hm e he hve
  simpa [H] using normal_remainder_operator_norm H hv hH (le_refl 0) hM
    (fun a b ha hb => by rw [ht a b ha hb]; simp) hm'
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.BackgroundRemainder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem hessianOperator_sub {u B : E → ℝ} (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (x : E) :
    fderiv ℝ (gradient (fun y => u y - B y)) x =
      fderiv ℝ (gradient u) x - fderiv ℝ (gradient B) x := by
  have hgrad : gradient (fun y => u y - B y) = fun y => gradient u y - gradient B y := by
    funext y
    simpa only [neg_one_smul, sub_eq_add_neg] using gradient_add_smul
      (hu.differentiable (by norm_num)) (hB.differentiable (by norm_num)) (-1) y
  rw [hgrad]
  exact ((differentiable_gradient hu x).hasFDerivAt.sub (differentiable_gradient hB x).hasFDerivAt).fderiv
theorem exists_compact_hessian_lipschitz {B : E → ℝ} (hB : ContDiff ℝ 3 B)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (gradient B) x - fderiv ℝ (gradient B) y‖ ≤ C * ‖x - y‖ := by
  have hc : Continuous (fun x => ‖iteratedFDeriv ℝ 3 B x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hB.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx y hy
  apply hessianOperator_lipschitz hB hconv _ hx hy
  intro z hz
  exact (by simpa using hC z hz : ‖iteratedFDeriv ℝ 3 B z‖ ≤ C).trans (le_max_right _ _)
theorem flat_hessian_remainder_with_background {u B : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B)
    {v z z' : E} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u y = B y)
    {M Err : ℝ} (hM : 0 ≤ M)
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ (fun y => u y - B y)) z v e -
        fderiv ℝ (fderiv ℝ (fun y => u y - B y)) z' v e| ≤ M)
    (hBdiff : ‖fderiv ℝ (gradient B) z - fderiv ℝ (gradient B) z'‖ ≤ Err) :
    ∃ t : ℝ, ‖(fderiv ℝ (gradient u) z - fderiv ℝ (gradient u) z') -
      t • rankOne ℝ v v‖ ≤ 4 * M + Err := by
  let H := fderiv ℝ (gradient (fun y => u y - B y)) z -
    fderiv ℝ (gradient (fun y => u y - B y)) z'
  let t := inner ℝ (H v) v
  have hrem : ‖H - t • rankOne ℝ v v‖ ≤ 4 * M :=
    flat_hessian_remainder_bound (hu.sub hB) hv hz hz' hvz hvz'
      (fun y hy hyv => sub_eq_zero.mpr (hzero y hy hyv)) hM hm
  have hid : (fderiv ℝ (gradient u) z - fderiv ℝ (gradient u) z') - t • rankOne ℝ v v =
      (H - t • rankOne ℝ v v) + (fderiv ℝ (gradient B) z - fderiv ℝ (gradient B) z') := by
    dsimp only [H]
    rw [hessianOperator_sub hu hB, hessianOperator_sub hu hB]
    abel
  refine ⟨t, ?_⟩
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add hrem hBdiff)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LogSupport ===
section
open Set
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem log_mooreDet_support {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (hB : (OAI.LinearAlgebra.Moore.complexify B).PosDef) :
    Real.log (OAI.LinearAlgebra.Moore.mooreDet n B) - Real.log (OAI.LinearAlgebra.Moore.mooreDet n A) ≤
      OAI.LinearAlgebra.Moore.mooreDifferential n A (B - A) / OAI.LinearAlgebra.Moore.mooreDet n A := by
  have hD : (B - A).IsHermitian :=
    (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hB.isHermitian).sub
      (OAI.LinearAlgebra.Moore.isHermitian_of_complexify hA.isHermitian)
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (OAI.LinearAlgebra.Moore.complexify (A + t • (B - A))).PosDef := by
    have hh := OAI.LinearAlgebra.Moore.convex_complexify_posDef n hA hB (sub_nonneg.mpr ht.2) ht.1
      (show (1 - t) + t = 1 by ring)
    have he : (1 - t) • A + t • B = A + t • (B - A) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [he] at hh
  have hc := OAI.LinearAlgebra.Moore.concaveOn_log_mooreDet_affine A (B - A) 0 1 hD hpos
  have hentry (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ (A + t • (B - A)) i j) ((B - A) i j) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (A i j)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const ((B - A) i j)) using 1
    simp
  have hder : HasDerivAt (fun t : ℝ ↦ OAI.LinearAlgebra.Moore.mooreDet n (A + t • (B - A)))
      (OAI.LinearAlgebra.Moore.mooreDifferential n A (B - A)) 0 := by
    simpa only [zero_smul, add_zero] using
      OAI.LinearAlgebra.Moore.hasDerivAt_mooreDet_path n (fun t : ℝ ↦ A + t • (B - A)) (B - A) 0 hentry
  have hlog := hder.log (by
    simpa only [zero_smul, add_zero] using (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA).ne')
  have hs := hc.slope_le_of_hasDerivAt
    (show (0 : ℝ) ∈ Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Icc 0 1 by simp) zero_lt_one hlog
  have hab : A + (B - A) = B := by abel
  simpa [slope, hab] using hs
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LogRecovery ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore InnerProductSpace
open scoped Matrix ComplexOrder
theorem log_hessian_support {n : ℕ} {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hfx : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgy : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)).PosDef) :
    Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) ≤
      traceRight (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x)
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)) := by
  have hsym : (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric :=
    (fderiv_gradient_isSymmetric hg y).sub (fderiv_gradient_isSymmetric hf x)
  change _ ≤ traceRight _ (symmetricTraceDual _ _)
  rw [symmetricTraceDual_represents _ _ _ hsym, OAI.Analysis.PDE.Dirichlet.logOperatorFunctional_apply]
  have he : OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots
      (OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x)) =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y - OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x := by
    rw [map_sub, OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix_fderiv_gradient hg,
      OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix_fderiv_gradient hf]
    exact (OAI.Analysis.PDE.Dirichlet.hessianMatrixLinear OAI.Analysis.Calculus.Quaternion.fourSlots).map_sub (OAI.Analysis.PDE.Dirichlet.realHessian g y) (OAI.Analysis.PDE.Dirichlet.realHessian f x)
  rw [he]
  exact OAI.Analysis.PDE.Dirichlet.log_mooreDet_support _ _ hfx hgy
theorem log_hessian_normal_recovery {n : ℕ} {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (R : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) {t lam N : ℝ}
    (hlam : 0 < lam) (hN : 0 ≤ N)
    (hfx : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgy : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)).PosDef)
    (hA : lam ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v))
    (hB : lam ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y) v))
    (hAn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)‖ ≤ N)
    (hBn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)‖ ≤ N)
    (hdecomp : fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x = t • rankOne ℝ v v + R) :
    |t| ≤ (|Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))| +
      Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * N * ‖R‖) / lam := by
  apply (le_div_iff₀ hlam).mpr
  have ha := log_hessian_support hf hg x y hfx hgy
  have hb := log_hessian_support hg hf y x hgy hfx
  rw [hdecomp] at ha
  have hreverse : fderiv ℝ (gradient f) x - fderiv ℝ (gradient g) y =
      -(t • rankOne ℝ v v + R) := by rw [← hdecomp]; abel
  rw [hreverse] at hb
  have hb' : -(Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))) ≤
      traceRight (-(t • rankOne ℝ v v + R))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) := by linarith
  have hh := normal_entry_recovery _ _ R v hlam.le hN hA hB hAn hBn ha hb'
  nlinarith
theorem log_hessian_full_recovery {n : ℕ} {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (R : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) {t lam N : ℝ}
    (hlam : 0 < lam) (hN : 0 ≤ N) (hv : ‖v‖ = 1)
    (hfx : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgy : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)).PosDef)
    (hA : lam ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v))
    (hB : lam ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y) v))
    (hAn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)‖ ≤ N)
    (hBn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)‖ ≤ N)
    (hdecomp : fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x = t • rankOne ℝ v v + R) :
    ‖fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x‖ ≤
      (|Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) -
        Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))| +
        Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * N * ‖R‖) / lam + ‖R‖ := by
  have ht := log_hessian_normal_recovery hf hg x y v R hlam hN hfx hgy hA hB hAn hBn hdecomp
  rw [hdecomp]
  apply (norm_add_le _ _).trans
  simpa [norm_smul, norm_rankOne, hv] using add_le_add_right ht ‖R‖
theorem log_hessian_holder_recovery {n : ℕ} {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (R : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) {t lam N K F s : ℝ}
    (hlam : 0 < lam) (hN : 0 ≤ N) (hv : ‖v‖ = 1)
    (hfx : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgy : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)).PosDef)
    (hA : lam ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) v))
    (hB : lam ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y) v))
    (hAn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)‖ ≤ N)
    (hBn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)‖ ≤ N)
    (hdecomp : fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x = t • rankOne ℝ v v + R)
    (hR : ‖R‖ ≤ K * s)
    (hlog : |Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))| ≤ F * s) :
    ‖fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x‖ ≤
      ((F + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * N * K) / lam + K) * s := by
  apply (log_hessian_full_recovery hf hg x y v R hlam hN hv hfx hgy hA hB hAn hBn hdecomp).trans
  calc
    _ ≤ (F * s + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * N * (K * s)) / lam + K * s := by
      gcongr
    _ = _ := by ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Recovery ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def hessianCongruence (Q H : E →L[ℝ] E) : E →L[ℝ] E := Q.adjoint.comp (H.comp Q)
theorem hessianCongruence_rankOne (Q : E →L[ℝ] E) (v : E) :
    hessianCongruence Q (rankOne ℝ v v) = rankOne ℝ (Q.adjoint v) (Q.adjoint v) := by
  ext x
  simp only [hessianCongruence, ContinuousLinearMap.comp_apply, rankOne_apply, map_smul]
  rw [ContinuousLinearMap.adjoint_inner_left]
theorem hessianCongruence_norm (Q H : E →L[ℝ] E) :
    ‖hessianCongruence Q H‖ ≤ ‖Q‖ ^ 2 * ‖H‖ := by
  apply (Q.adjoint.opNorm_comp_le (H.comp Q)).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  have hh := mul_le_mul_of_nonneg_left (H.opNorm_comp_le Q) (norm_nonneg Q)
  nlinarith
theorem hessianCongruence_sub (Q H K : E →L[ℝ] E) :
    hessianCongruence Q (H - K) = hessianCongruence Q H - hessianCongruence Q K := by
  ext x; simp [hessianCongruence]
theorem hessianCongruence_smul (Q H : E →L[ℝ] E) (t : ℝ) :
    hessianCongruence Q (t • H) = t • hessianCongruence Q H := by
  ext x; simp [hessianCongruence]
theorem chart_rankOne_remainder_bound (D H Q : E →L[ℝ] E) (v : E) (t : ℝ)
    {C Err Rem : ℝ} (hC : 0 ≤ C) (hQ : ‖Q‖ ≤ C)
    (hErr : ‖D - hessianCongruence Q H‖ ≤ Err)
    (hRem : ‖H - t • rankOne ℝ v v‖ ≤ Rem) :
    ‖D - t • rankOne ℝ (Q.adjoint v) (Q.adjoint v)‖ ≤ Err + C ^ 2 * Rem := by
  have hid : D - t • rankOne ℝ (Q.adjoint v) (Q.adjoint v) =
      (D - hessianCongruence Q H) + hessianCongruence Q (H - t • rankOne ℝ v v) := by
    rw [hessianCongruence_sub, hessianCongruence_smul, hessianCongruence_rankOne]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add hErr
  apply (hessianCongruence_norm Q _).trans
  exact mul_le_mul (by nlinarith [norm_nonneg Q]) hRem (norm_nonneg _) (sq_nonneg C)
theorem log_hessian_chart_recovery {n : ℕ} {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (Q J H : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) {t lam N C Err Rem F : ℝ}
    (hlam : 0 < lam) (hN : 0 ≤ N) (hC : 0 < C) (hv : ‖v‖ = 1)
    (hQJ : Q.comp J = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hQ : ‖Q‖ ≤ C) (hJ : ‖J‖ ≤ C)
    (hfx : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)).PosDef)
    (hgy : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)).PosDef)
    (hA : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x) w))
    (hB : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y) w))
    (hAn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x)‖ ≤ N)
    (hBn : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)‖ ≤ N)
    (hErr : ‖(fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x) - hessianCongruence Q H‖ ≤ Err)
    (hRem : ‖H - t • rankOne ℝ v v‖ ≤ Rem)
    (hlog : |Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g y)) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f x))| ≤ F) :
    ‖fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x‖ ≤
      C ^ 2 * ((F + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * N * (Err + C ^ 2 * Rem)) /
        (lam / C ^ 2)) + (Err + C ^ 2 * Rem) := by
  let ξ := Q.adjoint v
  let R := (fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x) - t • rankOne ℝ ξ ξ
  have hR : ‖R‖ ≤ Err + C ^ 2 * Rem := chart_rankOne_remainder_bound _ H Q v t hC.le hQ hErr hRem
  have hadj : J.adjoint.comp Q.adjoint = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := by
    have hh := congrArg (ContinuousLinearMap.adjoint :
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → _) hQJ
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using hh
  have hlo : 1 ≤ C * ‖ξ‖ := by
    simpa only [hv] using inverse_lower_norm Q.adjoint J.adjoint hadj
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hJ) v
  have hhi : ‖ξ‖ ≤ C := by
    have hh := (Q.adjoint.le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hQ) (norm_nonneg v))
    simpa only [hv, mul_one] using hh
  have hc : lam / C ^ 2 ≤ lam * ‖ξ‖ ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
    have hh : 1 ≤ C ^ 2 * ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (C * ‖ξ‖ - 1)]
    nlinarith [mul_le_mul_of_nonneg_left hh hlam.le]
  have ht := log_hessian_normal_recovery hf hg x y ξ R (div_pos hlam (sq_pos_of_pos hC)) hN
    hfx hgy (hc.trans (hA ξ)) (hc.trans (hB ξ)) hAn hBn (by dsimp [R]; abel)
  have ht' : |t| ≤ (F + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * N * (Err + C ^ 2 * Rem)) /
      (lam / C ^ 2) := ht.trans (div_le_div_of_nonneg_right
        (add_le_add hlog (mul_le_mul_of_nonneg_left hR (by positivity))) (by positivity))
  have hdecomp : fderiv ℝ (gradient g) y - fderiv ℝ (gradient f) x = t • rankOne ℝ ξ ξ + R := by
    dsimp [R]; abel
  rw [hdecomp]
  apply (norm_add_le _ _).trans
  apply add_le_add _ hR
  rw [norm_smul, norm_rankOne]
  have hs : ‖ξ‖ * ‖ξ‖ ≤ C ^ 2 := by nlinarith [norm_nonneg ξ]
  exact (mul_le_mul_of_nonneg_left hs (abs_nonneg t)).trans
    (by simpa [mul_comm] using mul_le_mul_of_nonneg_left ht' (sq_nonneg C))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Error ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem hessianCongruence_add (Q H K : E →L[ℝ] E) :
    hessianCongruence Q (H + K) = hessianCongruence Q H + hessianCongruence Q K := by
  ext x; simp [hessianCongruence]
theorem hessianCongruence_inverse (Q J A : E →L[ℝ] E)
    (hJQ : J.comp Q = ContinuousLinearMap.id ℝ E) :
    hessianCongruence Q (hessianCongruence J A) = A := by
  have hadj : Q.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    simpa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using
      congrArg (ContinuousLinearMap.adjoint : (E →L[ℝ] E) → _) hJQ
  have ha : Q.adjoint * J.adjoint = 1 := hadj
  have hj : J * Q = 1 := hJQ
  change Q.adjoint * ((J.adjoint * (A * J)) * Q) = A
  calc
    _ = (Q.adjoint * J.adjoint) * A * (J * Q) := by noncomm_ring
    _ = A := by rw [ha, hj, one_mul, mul_one]
theorem hessianCongruence_variation (J K A : E →L[ℝ] E) :
    ‖hessianCongruence J A - hessianCongruence K A‖ ≤
      ‖J - K‖ * ‖A‖ * ‖J‖ + ‖K‖ * ‖A‖ * ‖J - K‖ := by
  have hid : hessianCongruence J A - hessianCongruence K A =
      (J.adjoint - K.adjoint) * A * J + K.adjoint * A * (J - K) := by
    change J.adjoint * (A * J) - K.adjoint * (A * K) = _
    noncomm_ring
  rw [hid]
  have h1 := (norm_mul_le ((J.adjoint - K.adjoint) * A) J).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le (J.adjoint - K.adjoint) A) (norm_nonneg _))
  have h2 := (norm_mul_le (K.adjoint * A) (J - K)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le K.adjoint A) (norm_nonneg _))
  have hn : ‖J.adjoint - K.adjoint‖ = ‖J - K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simpa only [hn, ContinuousLinearMap.adjoint.norm_map] using
    (norm_add_le _ _).trans (add_le_add h1 h2)
theorem chart_hessian_change_error_bound {u : E → ℝ} {G : E → E} {S : Set E} {V : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S) (hV : 0 ≤ V)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ V)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ V)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) (Q : E →L[ℝ] E)
    (hQ : ‖Q‖ ≤ V) (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ E) :
    ‖(fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')) -
      hessianCongruence Q (fderiv ℝ (gradient (fun y => u (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y))) z')‖ ≤
      (3 * V ^ 5 + V ^ 4) * ‖z - z'‖ := by
  let J := fderiv ℝ G z
  let K := fderiv ℝ G z'
  let A := fderiv ℝ (gradient u) (G z)
  let B := fderiv ℝ (gradient u) (G z')
  have hid : (A - B) -
      hessianCongruence Q (fderiv ℝ (gradient (fun y => u (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y))) z') =
      hessianCongruence Q ((hessianCongruence K B - hessianCongruence J B) -
        (chartCurvature u G z - chartCurvature u G z')) := by
    rw [hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt,
      hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt]
    change (A - B) - hessianCongruence Q
      ((hessianCongruence J A + chartCurvature u G z) -
        (hessianCongruence K B + chartCurvature u G z')) = _
    simp only [hessianCongruence_sub, hessianCongruence_add,
      hessianCongruence_inverse Q J A hJQ, hessianCongruence_inverse Q J B hJQ]
    abel
  change ‖(A - B) - _‖ ≤ _
  rw [hid]
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hJK : ‖J - K‖ ≤ V * ‖z - z'‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hDG.differentiable (by norm_num) y)
      (fun y hy => (second_fderiv_norm_le_iterated y).trans (hG2 y hy)) hS hz' hz
  have hvar : ‖hessianCongruence K B - hessianCongruence J B‖ ≤ 2 * V ^ 3 * ‖z - z'‖ := by
    rw [norm_sub_rev]
    apply (hessianCongruence_variation J K B).trans
    have h1 := mul_le_mul (mul_le_mul hJK (hu2 z' hz') (norm_nonneg _) (by positivity))
      (hG1 z hz) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (mul_le_mul (hG1 z' hz') (hu2 z' hz') (norm_nonneg _) hV)
      hJK (norm_nonneg _) (by positivity)
    dsimp [J, K, B] at *
    nlinarith
  have hcur := chartCurvature_lipschitz hu hG hS hV hu1 hu2 hG1 hG2 hG3 hz hz'
  have hinner := (norm_sub_le _ _).trans (add_le_add hvar hcur)
  apply (hessianCongruence_norm Q _).trans
  have hq2 : ‖Q‖ ^ 2 ≤ V ^ 2 := by nlinarith [norm_nonneg Q]
  have hh := mul_le_mul hq2 hinner (norm_nonneg _) (sq_nonneg V)
  nlinarith
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.UniformFields ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem norm_iteratedFDeriv_apply_unit {Q : E → E →L[ℝ] F} (hQ : ContDiff ℝ 2 Q)
    {e : E} (he : ‖e‖ ≤ 1) (x : E) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y => Q y e) x‖ ≤ ‖iteratedFDeriv ℝ k Q x‖ := by
  let L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F e
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖f e‖ ≤ 1 * ‖f‖
    calc
      ‖f e‖ ≤ ‖f‖ * ‖e‖ := f.le_opNorm e
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = 1 * ‖f‖ := by ring
  have hk' : (k : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  change ‖iteratedFDeriv ℝ k (L ∘ Q) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left hQ.contDiffAt hk']
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (norm_nonneg _))
theorem exists_C2_unit_apply_bounds {Q : E → E →L[ℝ] F} (hQ : ContDiff ℝ 2 Q)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : E, ‖e‖ ≤ 1 → ∀ x ∈ K,
      ‖Q x e‖ ≤ C ∧ ‖fderiv ℝ (fun y => Q y e) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 2 (fun y => Q y e) x‖ ≤ C := by
  have hc1 : Continuous (fun x => ‖iteratedFDeriv ℝ 1 Q x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hQ.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun x => ‖iteratedFDeriv ℝ 2 Q x‖) :=
    continuous_iff_continuousAt.mpr fun x => (hQ.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hQ.continuous.continuousOn
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let C := max 1 (max C0 (max C1 C2))
  have h0 : C0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h1 : C1 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2 : C2 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro e he x hx
  refine ⟨?_, ?_, ?_⟩
  · have hb := norm_iteratedFDeriv_apply_unit hQ he x (k := 0) (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at hb
    exact hb.trans ((hC0 x hx).trans h0)
  · have hb := norm_iteratedFDeriv_apply_unit hQ he x (k := 1) (by norm_num)
    simp only [norm_iteratedFDeriv_one] at hb
    exact hb.trans ((by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ Q x‖ ≤ C1).trans h1)
  · have hc : ‖iteratedFDeriv ℝ 2 Q x‖ ≤ C2 := by simpa using hC2 x hx
    exact (norm_iteratedFDeriv_apply_unit hQ he x (by norm_num)).trans (hc.trans h2)
end General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_uniform_chart_field_bounds
    {G P : E → E} {B : E → ℝ} (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (hB : ContDiff ℝ 3 B) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : E, ‖e‖ ≤ 1 → ∀ x ∈ K,
      ‖chartTangentField G P e x‖ ≤ C ∧
      ‖fderiv ℝ (chartTangentField G P e) x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 2 (chartTangentField G P e) x‖ ≤ C ∧
      ‖fderiv ℝ (fieldDerivative B (chartTangentField G P e)) x‖ ≤ C ∧
      ‖fderiv ℝ (gradient (fieldDerivative B (chartTangentField G P e))) x‖ ≤ C := by
  let Q : E → E →L[ℝ] E := fun y => fderiv ℝ G (P y)
  have hQ : ContDiff ℝ 2 Q := (hG.fderiv_right (by norm_num)).comp (hP.of_le (by norm_num))
  let R : E → E →L[ℝ] ℝ := fun y => (fderiv ℝ B y).comp (Q y)
  have hR : ContDiff ℝ 2 R := (hB.fderiv_right (by norm_num)).clm_comp hQ
  obtain ⟨C1, hC1, hb1⟩ := exists_C2_unit_apply_bounds hQ hK
  obtain ⟨C2, hC2, hb2⟩ := exists_C2_unit_apply_bounds hR hK
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_⟩
  intro e he x hx
  have h1 := hb1 e he x hx
  have h2 := hb2 e he x hx
  refine ⟨h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.2.1.trans (le_max_right _ _), ?_⟩
  have hW : ContDiff ℝ 2 (fieldDerivative B (chartTangentField G P e)) :=
    contDiff_fieldDerivative hB (contDiff_chartTangentField hG hP e) (by norm_num)
  rw [norm_fderiv_gradient hW]
  exact (second_fderiv_norm_le_iterated x).trans (h2.2.2.trans (le_max_right _ _))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Mixed ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology
theorem log_equation_chart_mixed_holder {n : ℕ} [Nonempty (Fin n)]
    {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ (P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ),
      ContDiff ℝ 3 P → ContDiff ℝ 3 G → ContDiff ℝ 3 B →
      ∀ V : ℝ, 0 ≤ V → ∃ C : ℝ, 0 < C ∧
      ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 →
      (∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ openHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ openHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        |fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e -
          fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z' v e| ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hholder⟩ := log_equation_boundary_remainder_holder (n := n) hlam hL
  refine ⟨α, hα, hα1, ?_⟩
  intro P G B hP hG hB V hV
  let K := Metric.closedBall (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨CT, hCT, hbT⟩ := exists_uniform_chart_field_bounds hG hP hB (hK.image hG.continuous)
  have hc1 : Continuous (fun z => ‖iteratedFDeriv ℝ 1 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  have hc2 : Continuous (fun z => ‖iteratedFDeriv ℝ 2 G z‖) :=
    continuous_iff_continuousAt.mpr fun z => (hG.contDiffAt.continuousAt_iteratedFDeriv (by norm_num)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  let W := max V (max CT (max C1 C2))
  have hVW : V ≤ W := le_max_left _ _
  have hTW : CT ≤ W := (le_max_left _ _).trans (le_max_right _ _)
  have h1W : C1 ≤ W := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2W : C2 ≤ W := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨C, hC, hholder⟩ := hholder W (hV.trans hVW)
  refine ⟨C, hC, ?_⟩
  intro v hv hinv u f hu hDu hD2u hA hAA hlo hhi hf hf1 heq hzero e he hve
  have hTK (z) (hz : z ∈ closedHalfBall v) := hbT e he (G z) ⟨z, by simpa [K] using hz.1, rfl⟩
  have hG1 (z) (hz : z ∈ closedHalfBall v) : ‖fderiv ℝ G z‖ ≤ W := by
    have hh := hC1 z (by simpa [K] using hz.1)
    exact (by simpa [norm_iteratedFDeriv_one] using hh : ‖fderiv ℝ G z‖ ≤ C1).trans h1W
  have hG2 (z) (hz : z ∈ closedHalfBall v) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ W := by
    exact (by simpa using hC2 z (by simpa [K] using hz.1) : ‖iteratedFDeriv ℝ 2 G z‖ ≤ C2).trans h2W
  have hfieldzero (z) (hz : ‖z‖ ≤ 1) (hvz : inner ℝ v z = 0) :
      fieldDerivative (fun y => u y - B y) (chartTangentField G P e) (G z) = 0 := by
    rw [chart_field_comp (hG.differentiable (by norm_num))
      ((hu.sub hB).differentiable (by norm_num)) e z ((hinv z ⟨hz, hvz.ge⟩).eq_of_nhds)]
    apply flat_boundary_first_jet_of_local_zero
      (((hu.sub hB).comp hG).differentiable (by norm_num) z) hv hvz hve
    have hz2 : z ∈ Metric.ball (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) 2 := by simpa using (show ‖z‖ < 2 by linarith)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz2] with y hy hyv
    exact sub_eq_zero.mpr (hzero y (by have := Metric.mem_ball.mp hy; simpa using this.le) hyv)
  have hn := hholder v hv P G (chartTangentField G P e) u B f hu hB
    (contDiff_chartTangentField hG hP e) (fun _ _ => (hG.of_le (by norm_num)).contDiffAt)
    (fun _ _ => hP.differentiable (by norm_num) _) hinv
    (fun z hz => (hDu z hz).trans hVW) (fun z hz => (hD2u z hz).trans hVW)
    (fun z hz => (hTK z hz).1.trans hTW) (fun z hz => (hTK z hz).2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.1.trans hTW) (fun z hz => (hTK z hz).2.2.2.1.trans hTW)
    (fun z hz => (hTK z hz).2.2.2.2.trans hTW) hG1 hG2
    (fun z hz => (hA z hz).trans hVW) (fun z hz => (hAA z hz).trans hVW)
    hlo hhi hf (fun z hz => (hf1 z hz).trans hVW) heq hfieldzero
  intro z z' hz hz' hvz hvz'
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ closedHalfBall v := ⟨by linarith, hvz'.ge⟩
  simpa only [chart_field_normal_eq hG hP (hu.sub hB) e v z (hinv z hzc),
    chart_field_normal_eq hG hP (hu.sub hB) e v z' (hinv z' hz'c)] using hn z z' hz hz' hvz hvz'
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Chart.Hessian ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder
theorem chart_hessian_holder_from_mixed {n : ℕ} [Nonempty (Fin n)]
    {u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    {v z z' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {V lam α M K D : ℝ}
    (hv : ‖v‖ = 1) (hV : 0 < V) (hlam : 0 < lam) (hα : α ≤ 1)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hz : ‖z‖ ≤ 1 / 8) (hz' : ‖z'‖ ≤ 1 / 8)
    (hvz : inner ℝ v z = 0) (hvz' : inner ℝ v z' = 0)
    (hu1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ u (G y)‖ ≤ V)
    (hu2 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G y)‖ ≤ V)
    (hG1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ G y‖ ≤ V)
    (hG2 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G y‖ ≤ V)
    (hG3 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G y‖ ≤ V)
    (Q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hQ : ‖Q‖ ≤ V)
    (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hQJ : Q.comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hzero : ∀ y, ‖y‖ ≤ 1 → inner ℝ v y = 0 → u (G y) = B (G y))
    (hm : ∀ e, ‖e‖ ≤ 1 → inner ℝ v e = 0 →
      |fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z v e -
        fderiv ℝ (fderiv ℝ (fun y => u (G y) - B (G y))) z' v e| ≤ M * ‖z - z'‖ ^ α)
    (hBack : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖)
    (hpos : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).PosDef)
    (hpos' : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z'))).PosDef)
    (hlo : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w))
    (hlo' : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')) w))
    (hA : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V)
    (hA' : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z'))‖ ≤ V)
    (hlog : |Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')))| ≤ D * ‖z - z'‖) :
    let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (4 * M + K)
    ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      (V ^ 2 * ((D + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * V * R) / (lam / V ^ 2)) + R) *
        ‖z - z'‖ ^ α := by
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ closedHalfBall v := ⟨by linarith, hvz'.ge⟩
  have hdist : ‖z - z'‖ ≤ 1 := (norm_sub_le _ _).trans (by linarith)
  have hpow := Real.self_le_rpow_of_le_one (norm_nonneg (z - z')) hdist hα
  let s := ‖z - z'‖ ^ α
  have hs : 0 ≤ s := Real.rpow_nonneg (norm_nonneg _) _
  have hdist_s : ‖z - z'‖ ≤ s := hpow
  have hbackground : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * s :=
    hBack.trans (mul_le_mul_of_nonneg_left hdist_s hK)
  obtain ⟨t, ht⟩ := flat_hessian_remainder_with_background
    (u := fun y => u (G y)) (B := fun y => B (G y))
    (hu.comp (hG.of_le (by norm_num))) (hB.comp (hG.of_le (by norm_num))) hv
    (by linarith) (by linarith) hvz hvz' hzero (mul_nonneg hM hs) hm hbackground
  have ht' : ‖(fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v‖ ≤ (4 * M + K) * s := by
    convert ht using 1 ; dsimp [s] ; ring
  have herr := chart_hessian_change_error_bound hu hG (convex_closedHalfBall v) hV.le
    hu1 hu2 hG1 hG2 hG3 hzc hz'c Q hQ hJQ
  have herr' := herr.trans (mul_le_mul_of_nonneg_left hdist_s (by positivity : 0 ≤ 3 * V ^ 5 + V ^ 4))
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hdist_s hD)
  have hb := log_hessian_chart_recovery hu hu (G z') (G z) v Q (fderiv ℝ G z)
    (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z')
    hlam hV.le hV hv hQJ hQ (hG1 z hzc) hpos' hpos hlo' hlo hA' hA herr' ht' hlog'
  dsimp only
  convert hb using 1 ; dsimp [s] ; ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Density ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem flat_boundary_mem_closure_halfBall {v z : E} (hv : ‖v‖ = 1)
    (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0) : z ∈ closure (openHalfBall v) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min ((1 - ‖z‖) / 2) (ε / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have ht1 : t ≤ (1 - ‖z‖) / 2 := min_le_left _ _
  have ht2 : t ≤ ε / 2 := min_le_right _ _
  refine ⟨z + t • v, ⟨?_, ?_⟩, ?_⟩
  · have hn : ‖t • v‖ = t := by simp [norm_smul, abs_of_pos ht, hv]
    exact (norm_add_le _ _).trans_lt (by rw [hn]; linarith)
  · simp only [inner_add_right, real_inner_smul_right, hvz, real_inner_self_eq_norm_sq, hv]
    nlinarith
  · have hn : dist (z + t • v) z = t := by
      simp [dist_eq_norm, norm_smul, abs_of_pos ht, hv]
    simpa only [dist_comm z] using (hn.trans_lt (by linarith : t < ε))
omit [FiniteDimensional ℝ E] in
theorem log_density_chart_lipschitz {f : E → ℝ} {G : E → E} {S : Set E} {V W : ℝ}
    (hS : Convex ℝ S) (hf : ∀ z ∈ S, DifferentiableAt ℝ f (G z))
    (hG : ∀ z ∈ S, DifferentiableAt ℝ G z)
    (hne : ∀ z ∈ S, f (G z) ≠ 0)
    (hV : 0 ≤ V) (_ : 0 ≤ W)
    (hdf : ∀ z ∈ S, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V)
    (hdG : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ W)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    |Real.log (f (G z)) - Real.log (f (G z'))| ≤ V * W * ‖z - z'‖ := by
  have hd (y) (hy : y ∈ S) := ((hf y hy).hasFDerivAt.log (hne y hy)).comp y (hG y hy).hasFDerivAt
  apply Convex.norm_image_sub_le_of_norm_fderiv_le (fun y hy => (hd y hy).differentiableAt) _ hS hz' hz
  intro y hy
  rw [(hd y hy).fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hm := mul_le_mul (hdf y hy) (hdG y hy) (norm_nonneg _) hV
  simpa only [div_eq_mul_inv, mul_comm (|f (G y)|⁻¹)] using hm
theorem moore_equation_chart_boundary {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hG : Continuous G)
    {v z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) (hvz : inner ℝ v z = 0)
    (heq : ∀ y ∈ openHalfBall v, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G y)) = f (G y)) :
    OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) = f (G z) :=
  (Set.EqOn.closure heq ((OAI.Analysis.PDE.Dirichlet.continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots hu).comp hG) (hf.comp hG))
    (flat_boundary_mem_closure_halfBall hv hz hvz)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.RegularDomainTrace ===
section
open Set Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem openHalfBall_open (v : E) : IsOpen (OAI.Analysis.PDE.Elliptic.openHalfBall v) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (innerSL ℝ v).continuous)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem openHalfBall_convex (v : E) : Convex ℝ (OAI.Analysis.PDE.Elliptic.openHalfBall v) := by
  have he : OAI.Analysis.PDE.Elliptic.openHalfBall v = Metric.ball 0 1 ∩ (innerSL ℝ v) ⁻¹' Ioi 0 := by
    ext x
    simp [OAI.Analysis.PDE.Elliptic.openHalfBall, Metric.mem_ball, dist_zero_right]
  rw [he]
  exact (convex_ball _ _).inter ((convex_Ioi 0).linear_preimage (innerSL ℝ v).toLinearMap)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem closure_openHalfBall_subset (v : E) :
    closure (OAI.Analysis.PDE.Elliptic.openHalfBall v) ⊆ OAI.Analysis.PDE.Elliptic.closedHalfBall v := by
  apply closure_minimal
  · intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (innerSL ℝ v).continuous)
omit [Nontrivial E] [FiniteDimensional ℝ E] in
private theorem mem_closure_openHalfBall {v z : E} (hv : ‖v‖ = 1)
    (hn : ‖z‖ < 1) (hi : 0 ≤ inner ℝ v z) : z ∈ closure (OAI.Analysis.PDE.Elliptic.openHalfBall v) := by
  rcases hi.eq_or_lt with he | hp
  · exact OAI.Analysis.PDE.Elliptic.flat_boundary_mem_closure_halfBall hv hn he.symm
  · exact subset_closure ⟨hn, hp⟩
omit [Nontrivial E] in
theorem hasFDerivWithinAt_regular_sublevel_of_continuous_trace
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {f : E → F} {A : E → E →L[ℝ] F}
    (hf : ContinuousOn f {x | r x ≤ 0})
    (hA : ContinuousOn A {x | r x ≤ 0})
    (hd : ∀ x, r x < 0 → HasFDerivAt f (A x) x)
    {a : E} (ha : r a ≤ 0) :
    HasFDerivWithinAt f (A a) {x | r x ≤ 0} a := by
  by_cases hzero : r a = 0
  · obtain ⟨v, c, C, G, P, hv, hc, _, hG, hP, hG0, hchart⟩ :=
      OAI.Analysis.PDE.Elliptic.exists_bounded_normalized_chart hr a (hreg a hzero) isOpen_univ (mem_univ a)
    have hz : (0 : E) ∈ Metric.closedBall 0 2 := by simp
    obtain ⟨hPa, R, hR, V, hV, haV, _, hGP, hPV⟩ :=
      OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood hP hG hG0 (hchart 0 hz).2.1
        (by norm_num : (0 : ℝ) < 1/2)
    have hball (z : E) (hz : ‖z‖ ≤ 1) : z ∈ Metric.closedBall 0 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (hz.trans (by norm_num : (1 : ℝ) ≤ 2))
    have hlevel (z : E) (hz : ‖z‖ ≤ 1) : r (G z) = -c * inner ℝ v z := by
      simpa only [hzero, sub_zero] using (hchart z (hball z hz)).2.2.1
    have hGD : MapsTo G (closure (OAI.Analysis.PDE.Elliptic.openHalfBall v)) {x | r x ≤ 0} := by
      intro z hz
      have hh := closure_openHalfBall_subset v hz
      change r (G z) ≤ 0
      rw [hlevel z hh.1]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hh.2
    have hGΩ : MapsTo G (OAI.Analysis.PDE.Elliptic.openHalfBall v) {x | r x < 0} := by
      intro z hz
      change r (G z) < 0
      rw [hlevel z hz.1.le]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hz.2
    have hPK : MapsTo P (V ∩ {x | r x ≤ 0}) (closure (OAI.Analysis.PDE.Elliptic.openHalfBall v)) := by
      intro y hy
      have hn : ‖P y‖ < 1/2 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hPV hy.1
      have hn1 : ‖P y‖ < 1 := hn.trans (by norm_num)
      apply mem_closure_openHalfBall hv hn1
      have hval := hlevel (P y) hn1.le
      rw [hGP y hy.1] at hval
      have hnonpos : r y ≤ 0 := hy.2
      nlinarith
    have hK : V ∩ {x | r x ≤ 0} ∈ 𝓝[{x | r x ≤ 0}] a :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds haV)) self_mem_nhdsWithin
    have hinv : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
      filter_upwards [hV.mem_nhds haV] with x hx
      exact hGP x hx
    have hPclosure : P a ∈ closure (OAI.Analysis.PDE.Elliptic.openHalfBall v) := by
      rw [hPa]
      exact mem_closure_openHalfBall hv (by simp) (by simp)
    exact hasFDerivWithinAt_of_chart_trace (openHalfBall_open v) (openHalfBall_convex v)
      (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hGD hGΩ hPK hPclosure hK hinv hf hA hd
  · exact (hd a (lt_of_le_of_ne ha hzero)).hasFDerivWithinAt
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.HigherRegularity ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance closedHigherFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance closedHigherFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
local instance closedHigherSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
local instance closedHigherFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
omit [Nontrivial E] in
theorem contDiffOn_three_regular_sublevel_of_continuous_traces
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {f : E → F} {G : E → E →L[ℝ] F}
    {H : E → E →L[ℝ] E →L[ℝ] F}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    (hf : ContinuousOn f {x | r x ≤ 0}) (hG : ContinuousOn G {x | r x ≤ 0})
    (hH : ContinuousOn H {x | r x ≤ 0}) (hT : ContinuousOn T {x | r x ≤ 0})
    (hd₀ : ∀ x, r x < 0 → HasFDerivAt f (G x) x)
    (hd₁ : ∀ x, r x < 0 → HasFDerivAt G (H x) x)
    (hd₂ : ∀ x, r x < 0 → HasFDerivAt H (T x) x) :
    ContDiffOn ℝ 3 f {x | r x ≤ 0} := by
  have hH₁ : ContDiffOn ℝ 1 H {x | r x ≤ 0} :=
    contDiffOn_succ_of_derivative_field 0 (contDiffOn_zero.mpr hT)
      (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hH hT hd₂ hx)
  have hG₂ : ContDiffOn ℝ 2 G {x | r x ≤ 0} :=
    contDiffOn_succ_of_derivative_field 1 hH₁
      (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hG hH hd₁ hx)
  exact contDiffOn_succ_of_derivative_field 2 hG₂
    (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hf hG hd₀ hx)
omit [Nontrivial E] in
theorem contDiffOn_four_regular_sublevel_of_continuous_traces
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {f : E → F} {G : E → E →L[ℝ] F}
    {H : E → E →L[ℝ] E →L[ℝ] F}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    {Q : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F}
    (hf : ContinuousOn f {x | r x ≤ 0}) (hG : ContinuousOn G {x | r x ≤ 0})
    (hH : ContinuousOn H {x | r x ≤ 0}) (hT : ContinuousOn T {x | r x ≤ 0})
    (hQ : ContinuousOn Q {x | r x ≤ 0})
    (hd₀ : ∀ x, r x < 0 → HasFDerivAt f (G x) x)
    (hd₁ : ∀ x, r x < 0 → HasFDerivAt G (H x) x)
    (hd₂ : ∀ x, r x < 0 → HasFDerivAt H (T x) x)
    (hd₃ : ∀ x, r x < 0 → HasFDerivAt T (Q x) x) :
    ContDiffOn ℝ 4 f {x | r x ≤ 0} := by
  have hG₃ : ContDiffOn ℝ 3 G {x | r x ≤ 0} :=
    contDiffOn_three_regular_sublevel_of_continuous_traces hr hreg hG hH hT hQ hd₁ hd₂ hd₃
  exact contDiffOn_succ_of_derivative_field 3 hG₃
    (fun x hx => hasFDerivWithinAt_regular_sublevel_of_continuous_trace hr hreg hf hG hd₀ hx)
omit [Nontrivial E] in
theorem C2Holder.contDiffOn_three_closed_of_trace
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α)
    (hv : ContDiffOn ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x < 0})
    (T : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F))
    (hT : ∀ x (hx : r x < 0), T ⟨x, hx.le⟩ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)))) x) :
    ContDiffOn ℝ 3 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x ≤ 0} := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  apply contDiffOn_three_regular_sublevel_of_continuous_traces hr hreg
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension T)
    (fun x hx => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_value_extension U hx)
    (fun x hx => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_first_extension U hx)
  intro x hx
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply T (x := x) hx.le, hT x hx]
  have he : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) =ᶠ[𝓝 x]
      fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) (x := y) hy.le]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ U hy).2.symm
  have hd := (((hv x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
    (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  exact (hd.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq he
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LocalCompactness ===
section
open Set Metric Filter Topology
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem exists_locally_uniform_limit_of_equicontinuous
    {E Y : Type*} [TopologicalSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup Y] [ProperSpace Y] [SecondCountableTopology Y]
    (u : ℕ → E → Y) (hu : ∀ k, Continuous (u k))
    {M : ℝ} (hbound : ∀ k x, ‖u k x‖ ≤ M) (heq : Equicontinuous u) :
    ∃ v : E → Y, Continuous v ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun k ↦ u (φ k)) v atTop := by
  classical
  let f : ℕ → C(E, Y) := fun k ↦ ⟨u k, hu k⟩
  have hrange : ∀ g : Set.range f, ∃ k, g.val = f k := fun g ↦
    let ⟨k, hk⟩ := g.property
    ⟨k, hk.symm⟩
  choose j hj using hrange
  have heq' : Equicontinuous ((↑) : Set.range f → E → Y) := by
    convert heq.comp j using 1
    funext g x
    change g.val x = u (j g) x
    rw [hj g]
    rfl
  let : T2Space (UniformOnFun E Y {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (by
      apply eq_univ_iff_forall.mpr
      intro x
      exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hclosed : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact :
      C(E, Y) → UniformOnFun E Y {K | IsCompact K}) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hc : IsCompact (closure (range f)) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := ((↑) : C(E, Y) → E → Y)) (fun K hK ↦ hK) hclosed
      (fun K _ ↦ heq'.equicontinuousOn K) (by
        intro K hK x hx
        refine ⟨closedBall (0 : Y) M, isCompact_closedBall _ _, ?_⟩
        intro g hg
        obtain ⟨k, rfl⟩ := hg
        rw [mem_closedBall, dist_zero_right]
        exact hbound k x)
  obtain ⟨v, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
  exact ⟨v, v.continuous, φ, hφ, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LocalEquicontinuity ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem equicontinuous_of_local_holder {E Y ι : Type*}
    [PseudoMetricSpace E] [NormedAddCommGroup Y] {u : ι → E → Y}
    (hlocal : ∀ x₀, ∃ r α C : ℝ, 0 < r ∧ 0 < α ∧
      ∀ i x, dist x x₀ < r → ‖u i x₀ - u i x‖ ≤ C * dist x₀ x ^ α) :
    Equicontinuous u := by
  intro x₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨r, α, C, hr, hα, hbound⟩ := hlocal x₀
  have ht : Tendsto (fun d : ℝ ↦ C * d ^ α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      (show Continuous (fun d : ℝ ↦ C * d ^ α) from
        continuous_const.mul (Real.continuous_rpow_const hα.le)).tendsto 0
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (ht (Iio_mem_nhds hε))
  refine ⟨min r δ, lt_min hr hδ, ?_⟩
  intro x hx i
  have hd : dist x₀ x ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
      dist_comm x₀ x] using hx.trans_le (min_le_right r δ)
  have hb : dist (u i x₀) (u i x) ≤ C * dist x₀ x ^ α := by
    simpa only [dist_eq_norm] using hbound i x (hx.trans_le (min_le_left r δ))
  exact hb.trans_lt (hsmall hd)
theorem equicontinuous_restrict_of_open_fderiv_bound
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ι → E → Y} {M : ℝ}
    (hu : ∀ i x, x ∈ Ω → DifferentiableAt ℝ (u i) x)
    (hbound : ∀ i x, x ∈ Ω → ‖fderiv ℝ (u i) x‖ ≤ M) :
    Equicontinuous (fun i (x : Ω) ↦ u i x) := by
  apply equicontinuous_of_local_holder
  intro x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ x₀.property
  refine ⟨r, 1, M, hr, zero_lt_one, ?_⟩
  intro i x hx
  have hx' : (x : E) ∈ ball (x₀ : E) r := hx
  have hx₀ : (x₀ : E) ∈ ball (x₀ : E) r := mem_ball_self hr
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ hu i z (hball hz)) (fun z hz ↦ hbound i z (hball hz))
    (convex_ball (x₀ : E) r) hx' hx₀
  simpa only [Real.rpow_one, Subtype.dist_eq, dist_eq_norm] using hb
theorem equicontinuous_restrict_of_compact_holder
    {E Y ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup Y] {Ω : Set E} (hΩ : IsOpen Ω) {u : ι → E → Y}
    (hholder : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ α C : ℝ, 0 < α ∧
      ∀ i x, x ∈ K → ∀ y, y ∈ K → ‖u i x - u i y‖ ≤ C * dist x y ^ α) :
    Equicontinuous (fun i (x : Ω) ↦ u i x) := by
  apply equicontinuous_of_local_holder
  intro x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ x₀.property
  have hh : 0 < r / 2 := by positivity
  have hKΩ : closedBall (x₀ : E) (r / 2) ⊆ Ω :=
    (closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
  obtain ⟨α, C, hα, hC⟩ := hholder _ (isCompact_closedBall _ _) hKΩ
  refine ⟨r / 2, α, C, hh, hα, ?_⟩
  intro i x hx
  exact hC i x₀ (mem_closedBall_self hh.le) x (mem_closedBall.mpr hx.le)
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LocalJetCompactness ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem exists_three_locally_uniform_limits
    {E Y Z W : Type*} [PseudoMetricSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup Y] [ProperSpace Y] [SecondCountableTopology Y] [NormedAddCommGroup Z] [ProperSpace Z] [SecondCountableTopology Z]
    [NormedAddCommGroup W] [ProperSpace W] [SecondCountableTopology W]
    (f : ℕ → E → Y) (g : ℕ → E → Z) (h : ℕ → E → W)
    (hf : ∀ k, Continuous (f k)) (hg : ∀ k, Continuous (g k)) (hh : ∀ k, Continuous (h k))
    {A B C : ℝ} (hfB : ∀ k x, ‖f k x‖ ≤ A) (hgB : ∀ k x, ‖g k x‖ ≤ B)
    (hhB : ∀ k x, ‖h k x‖ ≤ C)
    (hfe : Equicontinuous f) (hge : Equicontinuous g) (hhe : Equicontinuous h) :
    ∃ (v : E → Y) (G : E → Z) (H : E → W),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun k ↦ f (φ k)) v atTop ∧
      TendstoLocallyUniformly (fun k ↦ g (φ k)) G atTop ∧
      TendstoLocallyUniformly (fun k ↦ h (φ k)) H atTop := by
  let jet : ℕ → E → Y × Z × W := fun k x ↦ (f k x, g k x, h k x)
  have hc (k) : Continuous (jet k) := (hf k).prodMk ((hg k).prodMk (hh k))
  have hb (k x) : ‖jet k x‖ ≤ max A (max B C) :=
    max_le_max (hfB k x) (max_le_max (hgB k x) (hhB k x))
  have he : Equicontinuous jet := equicontinuous_pair hfe (equicontinuous_pair hge hhe)
  obtain ⟨w, hw, φ, hφ, hlim⟩ := exists_locally_uniform_limit_of_equicontinuous jet hc hb he
  refine ⟨fun x ↦ (w x).1, fun x ↦ (w x).2.1, fun x ↦ (w x).2.2,
    hw.fst, hw.snd.fst, hw.snd.snd, φ, hφ, ?_, ?_, ?_⟩
  · exact uniformContinuous_fst.comp_tendstoLocallyUniformly hlim
  · exact (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoLocallyUniformly hlim
  · exact (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoLocallyUniformly hlim
theorem exists_jet_locally_uniform_limit_on_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {M₀ M₁ M₂ : ℝ}
    (h₀ : ∀ k x, x ∈ Ω → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, x ∈ Ω → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, x ∈ Ω → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ α C : ℝ, 0 < α ∧
      ∀ k x, x ∈ K → ∀ y, y ∈ K →
        ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * dist x y ^ α) :
    ∃ (v : Ω → ℝ) (G : Ω → E →L[ℝ] ℝ) (H : Ω → E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoLocallyUniformly (fun k (x : Ω) ↦ u (φ k) x) v atTop ∧
      TendstoLocallyUniformly (fun k (x : Ω) ↦ fderiv ℝ (u (φ k)) x) G atTop ∧
      TendstoLocallyUniformly (fun k (x : Ω) ↦ fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop := by
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  have hd₁ (k) : ContDiff ℝ 1 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hd₂ (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (u k))) :=
    (hd₁ k).fderiv_right (by norm_num)
  have he₀ : Equicontinuous (fun k (x : Ω) ↦ u k x) :=
    equicontinuous_restrict_of_open_fderiv_bound hΩ
      (fun k x _ ↦ (hu k).differentiable (by norm_num) x) h₁
  have he₁ : Equicontinuous (fun k (x : Ω) ↦ fderiv ℝ (u k) x) :=
    equicontinuous_restrict_of_open_fderiv_bound hΩ
      (fun k x _ ↦ (hd₁ k).differentiable (by norm_num) x) h₂
  have he₂ : Equicontinuous (fun k (x : Ω) ↦ fderiv ℝ (fderiv ℝ (u k)) x) :=
    equicontinuous_restrict_of_compact_holder
      (u := fun k ↦ fderiv ℝ (fderiv ℝ (u k))) hΩ hholder
  exact exists_three_locally_uniform_limits
    (fun k (x : Ω) ↦ u k x) (fun k (x : Ω) ↦ fderiv ℝ (u k) x)
    (fun k (x : Ω) ↦ fderiv ℝ (fderiv ℝ (u k)) x)
    (fun k ↦ (hu k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hd₁ k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hd₂ k).continuous.comp continuous_subtype_val)
    (fun k x ↦ h₀ k x x.property) (fun k x ↦ h₁ k x x.property)
    (fun k x ↦ h₂ k x x.property) he₀ he₁ he₂
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.LocalSolutionLimit ===
section
open Set Metric Filter
open scoped Topology Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
theorem locally_uniform_limit_zeroExtend {E Y : Type*} [TopologicalSpace E]
    [UniformSpace Y] [Zero Y] {Ω : Set E} {u : ℕ → E → Y} {v : Ω → Y}
    (h : TendstoLocallyUniformly (fun k (x : Ω) ↦ u k x) v atTop) :
    TendstoLocallyUniformlyOn u (zeroExtend v) atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  have heq : (zeroExtend v) ∘ ((↑) : Ω → E) = v := by
    funext x
    exact zeroExtend_apply v x.property
  rw [heq]
  exact h
theorem exists_solution_limit_on_open {n : ℕ}
    {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (u : ℕ → CoordinateSpace n 4 → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {M₀ M₁ M₂ : ℝ}
    (h₀ : ∀ k x, x ∈ Ω → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, x ∈ Ω → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, x ∈ Ω → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ K : Set (CoordinateSpace n 4), IsCompact K → K ⊆ Ω →
      ∃ α C : ℝ, 0 < α ∧ ∀ k x, x ∈ K → ∀ y, y ∈ K →
        ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * dist x y ^ α)
    {F : ℕ → CoordinateSpace n 4 → ℝ} {g : CoordinateSpace n 4 → ℝ}
    (hF : ∀ x ∈ Ω, Tendsto (fun k ↦ F k x) atTop (𝓝 (g x)))
    (hg : ∀ x ∈ Ω, 0 < g x)
    (heq : ∀ k x, x ∈ Ω → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x) = F k x)
    (hpos : ∀ k x, x ∈ Ω → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u k) x)).PosDef) :
    ∃ v : CoordinateSpace n 4 → ℝ, ContDiffOn ℝ 2 v Ω ∧
      (∀ x ∈ Ω, OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) = g x ∧
        (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x)).PosDef) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformlyOn (fun k ↦ u (φ k)) v atTop Ω ∧
        TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) (fderiv ℝ v) atTop Ω ∧
        TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k))))
          (fderiv ℝ (fderiv ℝ v)) atTop Ω := by
  obtain ⟨v₀, G₀, H₀, _, _, _, φ, hφ, hv₀, hG₀, hH₀⟩ :=
    exists_jet_locally_uniform_limit_on_open hΩ u hu h₀ h₁ h₂ hholder
  let v := zeroExtend v₀
  let G := zeroExtend G₀
  let H := zeroExtend H₀
  have hv : TendstoLocallyUniformlyOn (fun k ↦ u (φ k)) v atTop Ω :=
    locally_uniform_limit_zeroExtend hv₀
  have hG : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (u (φ k))) G atTop Ω :=
    locally_uniform_limit_zeroExtend hG₀
  have hH : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) H atTop Ω :=
    locally_uniform_limit_zeroExtend hH₀
  have hvpoint : ∀ x ∈ Ω, Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (v x)) :=
    fun x hx ↦ hv.tendsto_at hx
  have hder := second_fderiv_of_locally_uniform_limit hΩ (fun k ↦ hu (φ k)) hvpoint hG hH
  refine ⟨v, contDiffOn_two_of_locally_uniform_derivatives hΩ
    (fun k ↦ hu (φ k)) hvpoint hG hH, ?_, φ, hφ, hv, ?_, ?_⟩
  · exact local_moore_equation_limit hΩ (fun k ↦ hu (φ k)) hvpoint hG hH
      (fun x hx ↦ (hF x hx).comp hφ.tendsto_atTop) hg
      (fun k x hx ↦ heq (φ k) x hx) (fun k x hx ↦ hpos (φ k) x hx)
  · rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe] at hG ⊢
    have heq : (fderiv ℝ v) ∘ ((↑) : Ω → CoordinateSpace n 4) = G ∘ (↑) := by
      funext x
      exact (hder x x.property).1
    rwa [heq]
  · rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe] at hH ⊢
    have heq : (fderiv ℝ (fderiv ℝ v)) ∘ ((↑) : Ω → CoordinateSpace n 4) = H ∘ (↑) := by
      funext x
      exact (hder x x.property).2
    rwa [heq]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ThirdDerivativeLimit ===
section
open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem third_fderiv_of_locally_uniform_limit
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 3 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u k))) H atTop Ω)
    (hT : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) T atTop Ω) :
    ∀ x ∈ Ω, fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x = T x := by
  have htwo := second_fderiv_of_locally_uniform_limit hΩ
    (fun k => (hu k).of_le (by norm_num)) hv hG hH
  have hd (x) (hx : x ∈ Ω) : HasFDerivAt H (T x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hT
      (fun k x _ => ((((hu k).fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt)
      (fun x hx => hH.tendsto_at hx) hx
  intro x hx
  have he : fderiv ℝ (fderiv ℝ v) =ᶠ[𝓝 x] H :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy => (htwo y hy).2)
  exact he.fderiv_eq.trans (hd x hx).fderiv
theorem contDiffOn_three_of_locally_uniform_derivatives
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : ℕ → E → Y} {v : E → Y}
    {G : E → E →L[ℝ] Y} {H : E → E →L[ℝ] E →L[ℝ] Y}
    {T : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] Y}
    (hu : ∀ k, ContDiff ℝ 3 (u k))
    (hv : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hG : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u k)) G atTop Ω)
    (hH : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u k))) H atTop Ω)
    (hT : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) T atTop Ω) :
    ContDiffOn ℝ 3 v Ω := by
  have hv' (x) (hx : x ∈ Ω) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hΩ hG
      (fun k x _ => ((hu k).differentiable (by norm_num) x).hasFDerivAt) hv hx
  have hGtwo : ContDiffOn ℝ 2 G Ω :=
    contDiffOn_two_of_locally_uniform_derivatives hΩ
      (fun k => (hu k).fderiv_right (by norm_num)) (fun x hx => hG.tendsto_at hx) hH hT
  change ContDiffOn ℝ (2+1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx => (hv' x hx).differentiableAt.differentiableWithinAt, by simp,
    hGtwo.congr (fun x hx => (hv' x hx).fderiv)⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Boundary.Lipschitz ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic
theorem lipschitz_near_regular_sublevel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E)
    (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ f : E → F, ContDiff ℝ 1 f →
      (∀ z, r z ≤ 0 → ‖fderiv ℝ f z‖ ≤ M) →
      ∀ y ∈ closedBall x ρ, r y ≤ 0 → ∀ z ∈ closedBall x ρ, r z ≤ 0 →
        ‖f y - f z‖ ≤ L * ‖y - z‖ := by
  obtain ⟨v, c, C, G, P, hv, hc, hC, hG, hP, hG0, hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_bounded_normalized_chart hr x hreg isOpen_univ (mem_univ x)
  obtain ⟨ρ, Cp, hρ, hCp, hcover, hLip⟩ := OAI.Analysis.PDE.Elliptic.exists_chart_coverage hP hG hG0
    (hchart 0 (by simp)).2.1
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hlarge (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : q ∈ closedBall (0 : E) 2 := by
    simp only [mem_closedBall, dist_zero_right]
    linarith [hq.1]
  have hlevel (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : r (G q) ≤ 0 := by
    have hh := (hchart q (hlarge q hq)).2.2.1
    rw [hrx, sub_zero] at hh
    rw [hh]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hq.2
  have hcoord (y : E) (hy : y ∈ closedBall x ρ) (hry : r y ≤ 0) : P y ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v := by
    have hpy := (hcover y hy).2
    have hpy2 : P y ∈ closedBall (0 : E) 2 := by
      simp only [mem_closedBall, dist_zero_right]
      linarith
    have hh := (hchart (P y) hpy2).2.2.1
    rw [(hcover y hy).1, hrx, sub_zero] at hh
    exact ⟨by linarith, by nlinarith⟩
  refine ⟨ρ, (M + 1) * C * Cp, hρ, by positivity, ?_⟩
  intro f hf hDf y hy hry z hz hrz
  have hdiff (q : E) (_ : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : DifferentiableAt ℝ (f ∘ G) q :=
    (hf.differentiable (by norm_num) (G q)).comp q (hG.differentiable (by norm_num) q)
  have hbound (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : ‖fderiv ℝ (f ∘ G) q‖ ≤ M * C := by
    rw [fderiv_comp q (hf.differentiable (by norm_num) (G q)) (hG.differentiable (by norm_num) q)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDf (G q) (hlevel q hq)) (hchart q (hlarge q hq)).2.2.2.1
        (norm_nonneg _) hM)
  have hraw := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (OAI.Analysis.PDE.Elliptic.convex_closedHalfBall v)
    (hcoord z hz hrz) (hcoord y hy hry)
  change ‖f (G (P y)) - f (G (P z))‖ ≤ M * C * ‖P y - P z‖ at hraw
  rw [(hcover y hy).1, (hcover z hz).1] at hraw
  calc
    ‖f y - f z‖ ≤ M * C * ‖P y - P z‖ := hraw
    _ ≤ M * C * (Cp * ‖y - z‖) := mul_le_mul_of_nonneg_left (hLip y hy z hz) (mul_nonneg hM hC0)
    _ ≤ (M + 1) * C * Cp * ‖y - z‖ := by nlinarith [mul_nonneg (mul_nonneg hC0 hCp.le) (norm_nonneg (y - z))]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.Equicontinuity ===
section
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem lipschitz_near_closed_sublevel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (x : E) (hx : r x ≤ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ f : E → F, ContDiff ℝ 1 f →
      (∀ z, r z ≤ 0 → ‖fderiv ℝ f z‖ ≤ M) →
      ∀ y ∈ closedBall x ρ, r y ≤ 0 → ∀ z ∈ closedBall x ρ, r z ≤ 0 →
        ‖f y - f z‖ ≤ L * ‖y - z‖ := by
  by_cases hzero : r x = 0
  · exact lipschitz_near_regular_sublevel hr x hzero (hreg x hzero) hM
  have hneg : r x < 0 := lt_of_le_of_ne hx hzero
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hr.continuous continuous_const).mem_nhds hneg)
  have hclosed : ∀ y ∈ closedBall x (ε / 2), r y ≤ 0 := by
    intro y hy
    exact (hball (closedBall_subset_ball (by linarith : ε / 2 < ε) hy)).le
  refine ⟨ε / 2, M + 1, by positivity, by positivity, ?_⟩
  intro f hf hDf y hy _ z hz _
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun q (_ : q ∈ closedBall x (ε / 2)) ↦ hf.differentiable (by norm_num) q)
    (fun q hq ↦ hDf q (hclosed q hq)) (convex_closedBall x (ε / 2)) hz hy
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
theorem equicontinuous_regular_sublevel {E F J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : J → E → F) (hf : ∀ j, ContDiff ℝ 1 (f j)) {M : ℝ} (hM : 0 ≤ M)
    (hDf : ∀ j z, r z ≤ 0 → ‖fderiv ℝ (f j) z‖ ≤ M) :
    Equicontinuous (fun j (x : {x | r x ≤ 0}) ↦ f j x) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨ρ, L, hρ, hL, hb⟩ := lipschitz_near_closed_sublevel (F := F) hr hreg x x.property hM
  refine ⟨min ρ (ε / L), lt_min hρ (div_pos hε hL), ?_⟩
  intro y hy j
  have hyρ : y.val ∈ closedBall x.val ρ := by
    have hh := hy.trans_le (min_le_left ρ (ε / L))
    simpa only [mem_closedBall, Subtype.dist_eq, dist_comm] using hh.le
  have hh := hb (f j) (hf j) (hDf j) x (by simpa using hρ.le) x.property y hyρ y.property
  have hnear : dist x.val y.val < ε / L := by
    simpa only [Subtype.dist_eq, dist_comm] using hy.trans_le (min_le_right ρ (ε / L))
  have hsmall : L * dist x.val y.val < ε := by
    have h := (lt_div_iff₀ hL).mp hnear
    simpa only [mul_comm] using h
  exact (show dist (f j x) (f j y) ≤ L * dist x.val y.val by
    simpa only [dist_eq_norm] using hh).trans_lt hsmall
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.JetCompactness ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
theorem equicontinuous_restrict_subset {E F J : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {S K : Set E} (hKS : K ⊆ S) (f : J → E → F)
    (hf : Equicontinuous (fun j (x : S) ↦ f j x)) :
    Equicontinuous (fun j (x : K) ↦ f j x) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.equicontinuousAt_iff.mp (hf ⟨x, hKS x.property⟩) ε hε
  exact ⟨δ, hδ, fun y hy j ↦ hd ⟨y, hKS y.property⟩ hy j⟩
theorem exists_jet_uniform_limit_on_regular_closed_domain {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {K : Set E} (hK : IsCompact K) (hKr : K ⊆ {x | r x ≤ 0})
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {α C M₀ M₁ M₂ : ℝ} (hα : 0 < α) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * (dist x y) ^ α) :
    ∃ (v : K → ℝ) (G : K → E →L[ℝ] ℝ) (H : K → E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k (x : K) ↦ u (φ k) x) v atTop ∧
      TendstoUniformly (fun k (x : K) ↦ fderiv ℝ (u (φ k)) x) G atTop ∧
      TendstoUniformly (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hD (k) : ContDiff ℝ 1 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hDD (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (u k))) := (hD k).fderiv_right (by norm_num)
  have he₀ := equicontinuous_regular_sublevel hr hreg u
    (fun k ↦ (hu k).of_le (by norm_num)) hM₁ h₁
  have he₁ := equicontinuous_regular_sublevel hr hreg (fun k ↦ fderiv ℝ (u k)) hD hM₂ h₂
  have he₂ : Equicontinuous (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x) :=
    equicontinuous_of_uniform_holder
      (u := fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x) hα
      (fun k (x : K) (y : K) ↦ hholder k x (hKr x.property) y (hKr y.property))
  exact exists_three_uniform_limits
    (fun k (x : K) ↦ u k x) (fun k (x : K) ↦ fderiv ℝ (u k) x)
    (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x)
    (fun k ↦ (hu k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hD k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hDD k).continuous.comp continuous_subtype_val)
    (fun k x ↦ h₀ k x (hKr x.property)) (fun k x ↦ h₁ k x (hKr x.property))
    (fun k x ↦ h₂ k x (hKr x.property))
    (equicontinuous_restrict_subset hKr u he₀)
    (equicontinuous_restrict_subset hKr (fun k ↦ fderiv ℝ (u k)) he₁) he₂
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.ThirdJetCompactness ===
section
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
local instance thirdCompactFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdCompactThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_third_jet_locally_uniform_limit_on_closed_domain
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 3 (u k))
    {α C M₀ M₁ M₂ M₃ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (h₃ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x‖ ≤ M₃)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) y‖ ≤ C*dist x y^α) :
    ∃ (v : {x | r x ≤ 0} → ℝ)
      (G : {x | r x ≤ 0} → E →L[ℝ] ℝ)
      (H : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] ℝ)
      (T : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ Continuous T ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => u (φ k) x) v atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (u (φ k)) x) G atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))) x) T atTop ∧
        (∀ x, ‖T x‖ ≤ M₃) ∧ (∀ x y, ‖T x-T y‖ ≤ C*dist x y^α) := by
  let D := {x | r x ≤ 0}
  let : LocallyCompactSpace D := (isClosed_le hr.continuous continuous_const).locallyCompactSpace
  have hD₁ (k) : ContDiff ℝ 2 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hD₂ (k) : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (u k))) := (hD₁ k).fderiv_right (by norm_num)
  have hD₃ (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) :=
    (hD₂ k).fderiv_right (by norm_num)
  have he₀ := equicontinuous_regular_sublevel hr hreg u
    (fun k => (hu k).of_le (by norm_num)) hM₁ h₁
  have he₁ := equicontinuous_regular_sublevel hr hreg (fun k => fderiv ℝ (u k))
    (fun k => (hD₁ k).of_le (by norm_num)) hM₂ h₂
  have he₂ := equicontinuous_regular_sublevel hr hreg (fun k => fderiv ℝ (fderiv ℝ (u k)))
    hD₂ hM₃ h₃
  have he₃ : Equicontinuous (fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x) :=
    equicontinuous_of_uniform_holder
      (u := fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x) hα
      (fun k (x : D) (y : D) => hholder k x x.property y y.property)
  obtain ⟨vG, H, T, hvG, hH, hT, φ, hφ, hvGlim, hHlim, hTlim⟩ :=
    exists_three_locally_uniform_limits
      (fun k (x : D) => (u k x, fderiv ℝ (u k) x))
      (fun k (x : D) => fderiv ℝ (fderiv ℝ (u k)) x)
      (fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x)
      (fun k => ((hu k).continuous.comp continuous_subtype_val).prodMk
        ((hD₁ k).continuous.comp continuous_subtype_val))
      (fun k => (hD₂ k).continuous.comp continuous_subtype_val)
      (fun k => (hD₃ k).continuous.comp continuous_subtype_val)
      (fun k x => max_le_max (h₀ k x x.property) (h₁ k x x.property))
      (fun k x => h₂ k x x.property) (fun k x => h₃ k x x.property)
      (equicontinuous_pair he₀ he₁) he₂ he₃
  have hTpoint (x : D) :
      Tendsto (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))) x)
        atTop (𝓝 (T x)) := by
    have h := (locally_uniform_limit_zeroExtend hTlim).tendsto_at x.property
    simpa only [zeroExtend_apply T x.property] using h
  refine ⟨fun x => (vG x).1, fun x => (vG x).2, H, T,
    hvG.fst, hvG.snd, hH, hT, φ, hφ,
    uniformContinuous_fst.comp_tendstoLocallyUniformly hvGlim,
    uniformContinuous_snd.comp_tendstoLocallyUniformly hvGlim, hHlim, hTlim, ?_, ?_⟩
  · intro x
    exact le_of_tendsto ((hTpoint x).norm)
      (Eventually.of_forall (fun k => h₃ (φ k) x x.property))
  · intro x y
    exact le_of_tendsto (((hTpoint x).sub (hTpoint y)).norm)
      (Eventually.of_forall (fun k => hholder (φ k) x x.property y y.property))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Closed.ThirdLimit ===
section
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
local instance closedThirdFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance closedThirdFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance closedThirdSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedThirdSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedThirdThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance closedThirdThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_closed_third_derivative_of_uniform_bound
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 3 (u k))
    (v : E → ℝ)
    (hv : ∀ x, r x < 0 → Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    {α C M₀ M₁ M₂ M₃ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (h₃ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x‖ ≤ M₃)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) y‖ ≤ C*dist x y^α) :
    ContDiffOn ℝ 3 v {x | r x < 0} ∧
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
        ‖T‖ ≤ max M₃ C ∧ ∀ x (hx : r x < 0),
          OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x, hx.le⟩ = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x := by
  obtain ⟨_, G, H, T, _, _, _, hT, φ, hφ, _, hGlim, hHlim, hTlim, hTn, hTh⟩ :=
    exists_third_jet_locally_uniform_limit_on_closed_domain hr hreg u hu hα
      hM₁ hM₂ hM₃ h₀ h₁ h₂ h₃ hholder
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := by
    intro x hx
    change r x < 0 at hx
    change r x ≤ 0
    exact hx.le
  have hGΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u (φ k)))
      (zeroExtend G) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hGlim).mono hΩD
  have hHΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u (φ k))))
      (zeroExtend H) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hHlim).mono hΩD
  have hTΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))))
      (zeroExtend T) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hTlim).mono hΩD
  have hvφ : ∀ x ∈ {x | r x < 0}, Tendsto (fun k => u (φ k) x) atTop (𝓝 (v x)) :=
    fun x hx => (hv x hx).comp hφ.tendsto_atTop
  have hd := third_fderiv_of_locally_uniform_limit hΩ (fun k => hu (φ k)) hvφ hGΩ hHΩ hTΩ
  refine ⟨contDiffOn_three_of_locally_uniform_derivatives hΩ (fun k => hu (φ k)) hvφ hGΩ hHΩ hTΩ, ?_⟩
  let Q := max M₃ C
  have hQ : 0 ≤ Q := hM₃.trans (le_max_left _ _)
  let T₀ : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup T hT M₃ hTn
  have hh : ∀ x y, ‖T₀ x-T₀ y‖ ≤ Q*dist x y^α := by
    intro x y
    exact (hTh x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg dist_nonneg _))
  let W := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le T₀ hh
  have hWn : ‖W‖ ≤ Q := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα.le T₀ hQ hh).trans
    apply max_le _ le_rfl
    exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hT hM₃ hTn).trans
      (le_max_left _ _)
  refine ⟨W, hWn, ?_⟩
  intro x hx
  change T ⟨x, hx.le⟩ = _
  exact (zeroExtend_apply T hx.le).symm.trans (hd x hx).symm
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Path.ThirdLimit ===
section
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local instance pathThirdFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathThirdFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathThirdSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathThirdSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathThirdThirdGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
local instance pathThirdThirdSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
theorem BanachPathLimit.exists_closed_third_derivative
    (hn : 1 ≤ n) {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β t : ℝ}
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 3 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {α C M₀ M₁ M₂ M₃ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ M₀)
    (h₁ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ M₁)
    (h₂ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ M₂)
    (h₃ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y))) x‖ ≤ M₃)
    (hholder : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z))) y‖ ≤ C*dist x y^α) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α,
      ‖T‖ ≤ max M₃ C ∧ ∀ x (hx : r x < 0),
        OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x, hx.le⟩ =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)))) x := by
  let : NeZero n := ⟨by omega⟩
  have hu (j : ℕ) : ContDiff ℝ 3 (fun x => B₀ x+(s (L.subsequence j)).u x) :=
    hB₀.add ((s (L.subsequence j)).smooth.of_le (by norm_num))
  have hv (x : (CoordinateSpace n 4)) (hx : r x < 0) :
      Tendsto (fun j => B₀ x+(s (L.subsequence j)).u x) atTop
        (𝓝 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) x)) := by
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) (x := x) hx.le]
    exact L.converges ⟨x, hx.le⟩
  exact (exists_closed_third_derivative_of_uniform_bound hr hreg _ hu _ hv hα
    hM₁ hM₂ hM₃ (fun j => h₀ (L.subsequence j)) (fun j => h₁ (L.subsequence j))
    (fun j => h₂ (L.subsequence j)) (fun j => h₃ (L.subsequence j))
    (fun j => hholder (L.subsequence j))).2
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Compact ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Metric
theorem compact_family_fixed_holder_of_local
    {X E P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) (F : P → X → E)
    (N : P → ℝ) (hN : ∀ p, 0 ≤ N p) {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x ∈ K, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ p y, y ∈ K → dist y x ≤ r →
        ‖F p y‖ ≤ C * N p ∧
        ∀ z, z ∈ K → dist z x ≤ r →
          ‖F p y - F p z‖ ≤ C * N p * dist y z ^ α) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p x, x ∈ K → ‖F p x‖ ≤ C * N p) ∧
      (∀ p x, x ∈ K → ∀ y, y ∈ K → ‖F p x - F p y‖ ≤ C * N p * dist x y ^ α) := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · subst K
    exact ⟨1, zero_lt_one, by simp, by simp⟩
  choose r C hr hC hloc using fun x : K => hlocal x x.property
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : X) (r x / 2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa using half_pos (hr ⟨x, hx⟩)⟩)
  have htn : t.Nonempty := by
    obtain ⟨x, hx⟩ := hKn
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i, hi⟩
  let δ := t.inf' htn (fun i => r i / 2)
  let C₀ := t.sup' htn C
  have hδ : 0 < δ := (Finset.lt_inf'_iff htn).2 (fun i _ => half_pos (hr i))
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ _
  have hC₀ : 0 < C₀ := by
    obtain ⟨i, hi⟩ := htn
    exact lt_of_lt_of_le (hC i) (Finset.le_sup' C hi)
  have hnorm : ∀ p y, y ∈ K → ‖F p y‖ ≤ C₀ * N p := by
    intro p y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    have hyi' : dist y (i : X) < r i / 2 := hyi
    exact (hloc i p y hy (by linarith [hr i])).1.trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' C hi) (hN p))
  let D := C₀ + 2 * C₀ / δ ^ α + 1
  have hterm : 0 ≤ 2 * C₀ / δ ^ α := by positivity
  have hCD : C₀ ≤ D := by dsimp [D]; linarith
  have hDD : 2 * C₀ / δ ^ α ≤ D := by dsimp [D]; linarith
  refine ⟨D, by dsimp [D]; positivity, ?_, ?_⟩
  · intro p x hx
    exact (hnorm p x hx).trans (mul_le_mul_of_nonneg_right hCD (hN p))
  · intro p x hx y hy
    by_cases hclose : dist x y < δ
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      have hδi : δ ≤ r i / 2 := Finset.inf'_le _ hi
      have hxi' : dist x (i : X) < r i / 2 := hxi
      have hyi : dist y (i : X) ≤ r i := by
        have ht' := dist_triangle y x (i : X)
        rw [dist_comm y x] at ht'
        linarith
      have hh := (hloc i p x hx (by linarith)).2 y hy hyi
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((Finset.le_sup' C hi).trans hCD) (hN p))
          (Real.rpow_nonneg dist_nonneg _))
    · have hfar : δ ≤ dist x y := le_of_not_gt hclose
      have hp : δ ^ α ≤ dist x y ^ α := Real.rpow_le_rpow hδ.le hfar hα.le
      calc
        ‖F p x - F p y‖ ≤ ‖F p x‖ + ‖F p y‖ := norm_sub_le _ _
        _ ≤ 2 * C₀ * N p := by linarith [hnorm p x hx, hnorm p y hy]
        _ = (2 * C₀ / δ ^ α) * N p * δ ^ α := by field_simp
        _ ≤ (2 * C₀ / δ ^ α) * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg hterm (hN p))
        _ ≤ D * N p * dist x y ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDD (hN p))
            (Real.rpow_nonneg dist_nonneg _)
theorem compact_family_fixed_holder_of_open_local
    {X E P : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) (F : P → X → E)
    (N : P → ℝ) (hN : ∀ p, 0 ≤ N p) {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x ∈ K, ∃ (U : Set X) (C : ℝ),
      IsOpen U ∧ x ∈ U ∧ 0 < C ∧
      (∀ p y, y ∈ K ∩ U → ‖F p y‖ ≤ C * N p) ∧
      (∀ p y, y ∈ K ∩ U → ∀ z, z ∈ K ∩ U →
        ‖F p y - F p z‖ ≤ C * N p * dist y z ^ α)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p x, x ∈ K → ‖F p x‖ ≤ C * N p) ∧
      (∀ p x, x ∈ K → ∀ y, y ∈ K → ‖F p x - F p y‖ ≤ C * N p * dist x y ^ α) := by
  apply compact_family_fixed_holder_of_local hK F N hN hα
  intro x hx
  obtain ⟨U, C, hU, hxU, hC, hn, hh⟩ := hlocal x hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨r/2, C, half_pos hr, hC, ?_⟩
  intro p y hy hyd
  have hyU : y ∈ U := hrU (show y ∈ ball x r by change dist y x < r; linarith)
  refine ⟨hn p y ⟨hy, hyU⟩, ?_⟩
  intro z hz hzd
  exact hh p y ⟨hy, hyU⟩ z ⟨hz, hrU (show z ∈ ball x r by change dist z x < r; linarith)⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.CompactSchauderAbsorption ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.Normed.Function.Holder
theorem compact_fixed_cover_holder_constant
    {X E : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup E]
    (r : X → ℝ) (hr : ∀ x, 0 < r x) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : X → E) M, 0 ≤ M →
      (∀ x y, dist y x ≤ r x → ‖f y‖ ≤ M ∧
        ∀ z, dist z x ≤ r x → ‖f y-f z‖ ≤ M * dist y z ^ α) →
      (∀ x, ‖f x‖ ≤ C * M) ∧
      (∀ x y, ‖f x-f y‖ ≤ C * M * dist x y ^ α) := by
  let P := {p : (X → E) × ℝ // 0 ≤ p.2 ∧
    ∀ x y, dist y x ≤ r x → ‖p.1 y‖ ≤ p.2 ∧
      ∀ z, dist z x ≤ r x → ‖p.1 y-p.1 z‖ ≤ p.2 * dist y z ^ α}
  have hloc : ∀ x ∈ (univ : Set X), ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (p : P) y, y ∈ (univ : Set X) → dist y x ≤ ρ →
        ‖p.val.1 y‖ ≤ C * p.val.2 ∧
        ∀ z, z ∈ (univ : Set X) → dist z x ≤ ρ →
          ‖p.val.1 y-p.val.1 z‖ ≤ C * p.val.2 * dist y z ^ α := by
    intro x _
    refine ⟨r x, 1, hr x, zero_lt_one, ?_⟩
    intro p y _ hy
    obtain ⟨hn, hh⟩ := p.property.2 x y hy
    refine ⟨by simpa only [one_mul] using hn, ?_⟩
    intro z _ hz
    simpa only [one_mul] using hh z hz
  obtain ⟨C, hC, hn, hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local
    (isCompact_univ : IsCompact (univ : Set X))
    (fun p : P => p.val.1) (fun p : P => p.val.2)
    (fun p => p.property.1) hα hloc
  refine ⟨C, hC, ?_⟩
  intro f M hM hlocal
  let p : P := ⟨(f, M), hM, hlocal⟩
  exact ⟨fun x => hn p x (mem_univ x),
    fun x y => hh p x (mem_univ x) y (mem_univ y)⟩
theorem compact_holder_norm_absorption
    {X E I : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : X → ℝ) (hr : ∀ x, 0 < r x) {α : ℝ} (hα : 0 < α)
    (u : I → OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ ε > 0, ∃ D > 0, ∀ i x y, dist y x ≤ r x →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value (u i) y‖ ≤ ε * ‖u i‖ + D * N i ∧
      ∀ z, dist z x ≤ r x →
        ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value (u i) y-OAI.Analysis.Normed.Function.Holder.HolderMap.value (u i) z‖ ≤
          (ε * ‖u i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖u i‖ ≤ C * N i := by
  obtain ⟨K, hK, hcover⟩ := compact_fixed_cover_holder_constant (E := E) r hr hα
  obtain ⟨D, hD, hloc⟩ := hlocal (1 / (2*K)) (by positivity)
  refine ⟨2*K*D, by positivity, ?_⟩
  intro i
  have hNi := hN i
  have hbudget : 0 ≤ (1 / (2*K)) * ‖u i‖ + D * N i := by positivity
  obtain ⟨hn, hh⟩ := hcover (OAI.Analysis.Normed.Function.Holder.HolderMap.value (u i))
    ((1 / (2*K)) * ‖u i‖ + D * N i) hbudget (hloc i)
  have hu := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le
    (mul_nonneg hK.le hbudget) (u i) hn hh
  have hid : K * ((1 / (2*K)) * ‖u i‖ + D * N i) =
      ‖u i‖ / 2 + K*D*N i := by field_simp
  rw [hid] at hu
  nlinarith only [hu]
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Periodic.SchauderAbsorption ===
section
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
omit [NormedSpace ℝ F] in
theorem lattice_norm_le_of_thickened_cell
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : E → F) (hg : LatticePeriodic e b g) {M : ℝ}
    (hn : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ‖g x‖ ≤ M) : ∀ x, r x ≤ 0 → ‖g x‖ ≤ M := by
  intro x hx
  let y := latticeRepresentative e b x
  have hy : y ∈ latticeSublevelCell e b K r :=
    latticeRepresentative_mem_sublevelCell e b hr hbounded hx
  have hb : closedBall y 1 ⊆ cthickening 1 (latticeSublevelCell e b K r) :=
    (closedBall_subset_cthickening_singleton _ _).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hy))
  have hys : y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} :=
    ⟨hb (by simp), hy.2⟩
  have h := hn y hys
  simpa only [y, hg.representative] using h
theorem lattice_holder_norm_le_of_thickened_cell
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (g : E → F) (hg : LatticePeriodic e b g)
    (v : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hv : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value v x = g x)
    (hn : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ‖g x‖ ≤ M)
    (hh : ∀ x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
      ∀ y, y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0} →
        ‖g x-g y‖ ≤ M * dist x y ^ α) :
    ‖v‖ ≤ 3 * M := by
  have hglobal := lattice_norm_le_of_thickened_cell e b hr hbounded g hg hn
  have hholder := lattice_holder_of_thickened_cell e b hr hbounded
    (fun _ : Unit => g) (fun _ => hg) hα hM hM
    (fun _ => hglobal) (fun _ => hh)
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity) v
  · intro x
    rw [hv]
    exact (hglobal x x.property).trans (by linarith)
  · intro x y
    rw [hv, hv]
    change ‖g (x : E)-g (y : E)‖ ≤ 3 * M * dist (x : E) (y : E) ^ α
    have h := hholder () x x.property y y.property
    convert h using 1 ; ring
theorem lattice_holder_norm_absorption [ProperSpace E]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (ρ : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}) → ℝ)
    (hρ : ∀ x, 0 < ρ x)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (g : I → E → F) (hg : ∀ i, LatticePeriodic e b (g i))
    (v : I → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hv : ∀ i x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (v i) x = g i x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ ε > 0, ∃ D > 0, ∀ i
      (x y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ x → ‖g i y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ x → ‖g i y-g i z‖ ≤
          (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨A, hA, hcover⟩ := OAI.Analysis.PDE.Schauder.compact_fixed_cover_holder_constant (E := F) ρ hρ hα
  obtain ⟨D, hD, hloc⟩ := hlocal (1 / (6*A)) (by positivity)
  refine ⟨6*A*D, by positivity, ?_⟩
  intro i
  have hNi := hN i
  let M := (1 / (6*A)) * ‖v i‖ + D * N i
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨hn, hh⟩ := hcover (fun x : S => g i x) M hM (hloc i)
  have hbound := lattice_holder_norm_le_of_thickened_cell e b hrp hbounded hα.le
    (mul_nonneg hA.le hM) (g i) (hg i) (v i) (hv i)
    (fun x hx => hn ⟨x, hx⟩) (fun x hx y hy => hh ⟨x, hx⟩ ⟨y, hy⟩)
  have heq : 3 * (A * M) = ‖v i‖ / 2 + 3*A*D*N i := by
    dsimp [M]
    field_simp
    ; ring
  rw [heq] at hbound
  nlinarith only [hbound]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Dirichlet.PointwiseSchauderCover ===
section
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Schauder
theorem compact_refined_ball_cover {X : Type*} [MetricSpace X] [CompactSpace X]
    (r : X → ℝ) (hr : ∀ x, 0 < r x) :
    ∃ s : X → ℝ, (∀ x, 0 < s x) ∧ ∃ t : Finset X,
      ∀ x, ∃ c ∈ t, ∀ y, dist y x ≤ s x → dist y c ≤ r c := by
  classical
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (univ : Set X)).elim_finite_subcover
    (fun x => ball x (r x / 2)) (fun _ => isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_ball_self (half_pos (hr x))⟩)
  have hcover : ∀ x : X, ∃ c, c ∈ t ∧ dist x c < r c / 2 := by
    intro x
    obtain ⟨c, hc⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hct, hxc⟩ := mem_iUnion.mp hc
    exact ⟨c, hct, mem_ball.mp hxc⟩
  choose c hc hxc using hcover
  refine ⟨fun x => r (c x) / 2, fun x => half_pos (hr (c x)), t, ?_⟩
  intro x
  refine ⟨c x, hc x, ?_⟩
  intro y hy
  exact (dist_triangle y x (c x)).trans (by linarith [hxc x])
public def JetBoundOnBall {X F₀ F₁ F₂ : Type*} [MetricSpace X]
    [NormedAddCommGroup F₀] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    (f₀ : X → F₀) (f₁ : X → F₁) (f₂ : X → F₂) (α : ℝ) (x : X) (r M : ℝ) : Prop :=
  ∀ y, dist y x ≤ r → ‖f₀ y‖ ≤ M ∧ ‖f₁ y‖ ≤ M ∧ ‖f₂ y‖ ≤ M ∧
    ∀ z, dist z x ≤ r → ‖f₂ y-f₂ z‖ ≤ M * dist y z ^ α
theorem compact_pointwise_jet_constants
    {X F₀ F₁ F₂ I : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup F₀] [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    (f₀ : I → X → F₀) (f₁ : I → X → F₁) (f₂ : I → X → F₂)
    (α : ℝ) (H N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ x : X, ∃ r > 0, ∀ ε > 0, ∃ D > 0, ∀ i,
      JetBoundOnBall (f₀ i) (f₁ i) (f₂ i) α x r (ε * H i + D * N i)) :
    ∃ r : X → ℝ, (∀ x, 0 < r x) ∧ ∀ ε > 0, ∃ D > 0, ∀ i x,
      JetBoundOnBall (f₀ i) (f₁ i) (f₂ i) α x (r x) (ε * H i + D * N i) := by
  classical
  choose r hr hloc using hlocal
  obtain ⟨s, hs, t, ht⟩ := compact_refined_ball_cover r hr
  refine ⟨s, hs, ?_⟩
  intro ε hε
  choose D hD hbound using (fun x => hloc x ε hε)
  let B := 1 + ∑ x ∈ t, D x
  have hsum : 0 ≤ ∑ x ∈ t, D x := Finset.sum_nonneg (fun x _ => (hD x).le)
  have hB : 0 < B := by dsimp only [B]; linarith
  refine ⟨B, hB, ?_⟩
  intro i x
  obtain ⟨c, hct, hc⟩ := ht x
  have hcB : D c ≤ B := by
    have hd := Finset.single_le_sum (fun z (_ : z ∈ t) => (hD z).le) hct
    dsimp only [B]
    linarith
  have hbudget : ε * H i + D c * N i ≤ ε * H i + B * N i :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hcB (hN i))
  intro y hy
  obtain ⟨h₀, h₁, h₂, hh⟩ := hbound c i y (hc y hy)
  refine ⟨h₀.trans hbudget, h₁.trans hbudget, h₂.trans hbudget, ?_⟩
  intro z hz
  exact (hh z (hc z hz)).trans
    (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg dist_nonneg _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.PointwiseHolderAbsorption ===
section
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
theorem lattice_holder_norm_absorption_of_pointwise
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 < α) {I : Type*}
    (g : I → E → F) (hg : ∀ i, LatticePeriodic e b (g i))
    (v : I → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hv : ∀ i x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (v i) x = g i x)
    (N : I → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hlocal : ∀ x : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
      ∃ ρ > 0, ∀ ε > 0, ∃ D > 0, ∀ i
      (y : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0})),
      dist y x ≤ ρ → ‖g i y‖ ≤ ε * ‖v i‖ + D * N i ∧
      ∀ z : ↥(cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}),
        dist z x ≤ ρ → ‖g i y-g i z‖ ≤
          (ε * ‖v i‖ + D * N i) * dist y z ^ α) :
    ∃ C > 0, ∀ i, ‖v i‖ ≤ C * N i := by
  let S := cthickening 1 (latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hjet : ∀ x : S, ∃ ρ > 0, ∀ ε > 0, ∃ D > 0, ∀ i,
      OAI.Analysis.PDE.Schauder.JetBoundOnBall
        (fun y : S => g i y) (fun y : S => g i y) (fun y : S => g i y)
        α x ρ (ε * ‖v i‖ + D * N i) := by
    intro x
    obtain ⟨ρ, hρ, h⟩ := hlocal x
    refine ⟨ρ, hρ, ?_⟩
    intro ε hε
    obtain ⟨D, hD, hb⟩ := h ε hε
    refine ⟨D, hD, ?_⟩
    intro i y hy
    obtain ⟨hn, hh⟩ := hb i y hy
    exact ⟨hn, hn, hn, hh⟩
  obtain ⟨ρ, hρ, huniform⟩ := OAI.Analysis.PDE.Schauder.compact_pointwise_jet_constants
    (fun i (x : S) => g i x) (fun i (x : S) => g i x) (fun i (x : S) => g i x)
    α (fun i => ‖v i‖) N hN hjet
  apply lattice_holder_norm_absorption e b hK hr hrp hbounded ρ hρ hα g hg v hv N hN
  intro ε hε
  obtain ⟨D, hD, hb⟩ := huniform ε hε
  exact ⟨D, hD, fun i x y hy => (hb i x y hy).2.2⟩
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderPositive ===
section
open Set
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
theorem fderiv_mooreDirichletOperator_positive {m s : ℕ}
    {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hα : 0 ≤ α) (e : Fin s → Q)
    (f w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    {x : CoordinateSpace m s} (hx : x ∈ Ω)
    (hpos : (OAI.LinearAlgebra.Moore.complexify
      (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x)).PosDef) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ (mooreDirichletOperator hα e) f w) ⟨x, hΩK hx⟩ =
      OAI.LinearAlgebra.Moore.mooreDet m (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x) *
        (((OAI.LinearAlgebra.Moore.complexify (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x))⁻¹ *
          OAI.LinearAlgebra.Moore.complexify (quaternionHessian e (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value w)) x)).trace.re / 2) := by
  rw [fderiv_mooreDirichletOperator_value hΩ hα e f w hx]
  apply OAI.LinearAlgebra.Moore.mooreDifferential_eq_complex_inverse _ _ hpos
  exact quaternionHessian_isHermitian e
    ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ w).contDiffAt (hΩ.mem_nhds hx))
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.Moore.RealOperator ===
section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder
public def detOperatorFunctional {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) →ₗ[ℝ] ℝ :=
  (OAI.LinearAlgebra.Moore.mooreDifferentialLinear n A).comp
    ((hessianMatrixLinear OAI.Analysis.Calculus.Quaternion.fourSlots).comp operatorCoordinateMatrix)
public def detRealOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (detOperatorFunctional A)
theorem detRealOperator_isSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (detRealOperator A).toLinearMap.IsSymmetric := OAI.Analysis.PDE.Elliptic.symmetricTraceDual_isSymmetric _ _
theorem contDiff_detRealOperator (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (detRealOperator (n := n)) := by
  unfold detRealOperator OAI.Analysis.PDE.Elliptic.symmetricTraceDual
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  change ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) Q ↦
    (OAI.LinearAlgebra.Moore.mooreDifferential n A
      (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix
        (rankOne ℝ ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) i)
          ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) j)))) / 2) • _)
  exact ((OAI.LinearAlgebra.Moore.contDiff_mooreDifferential_left n k _).div_const 2).smul contDiff_const
theorem detRealOperator_symbol {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) =
      OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots v)) := by
  rw [detRealOperator, OAI.Analysis.PDE.Elliptic.symmetricTraceDual_symbol]
  change OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots
    (operatorCoordinateMatrix (rankOne ℝ v v))) = _
  rw [operatorCoordinateMatrix_rankOne, OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne]
theorem detRealOperator_symbol_eq_log {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef) (v : CoordinateSpace n 4) :
    inner ℝ v (detRealOperator A v) = OAI.LinearAlgebra.Moore.mooreDet n A * logPrincipalSymbol A v := by
  rw [detRealOperator_symbol, logPrincipalSymbol]
  exact (mul_div_cancel₀ _ (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA).ne').symm
theorem detRealOperator_elliptic_bounds {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosDef)
    {a B lam L : ℝ} (_ : 0 ≤ a) (hlam : 0 ≤ lam) (hL : 0 ≤ L)
    (hdet : a ≤ OAI.LinearAlgebra.Moore.mooreDet n A ∧ OAI.LinearAlgebra.Moore.mooreDet n A ≤ B)
    (hell : ∀ v : CoordinateSpace n 4,
      lam * ‖v‖ ^ 2 ≤ logPrincipalSymbol A v ∧ logPrincipalSymbol A v ≤ L * ‖v‖ ^ 2)
    (v : CoordinateSpace n 4) :
    (a * lam) * ‖v‖ ^ 2 ≤ inner ℝ v (detRealOperator A v) ∧
      inner ℝ v (detRealOperator A v) ≤ (B * L) * ‖v‖ ^ 2 := by
  rw [detRealOperator_symbol_eq_log A hA]
  have hp : 0 ≤ OAI.LinearAlgebra.Moore.mooreDet n A := (OAI.LinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef A hA).le
  constructor
  · calc
      (a * lam) * ‖v‖ ^ 2 = a * (lam * ‖v‖ ^ 2) := by ring
      _ ≤ OAI.LinearAlgebra.Moore.mooreDet n A * logPrincipalSymbol A v :=
        mul_le_mul hdet.1 (hell v).1 (mul_nonneg hlam (sq_nonneg _)) hp
  · calc
      OAI.LinearAlgebra.Moore.mooreDet n A * logPrincipalSymbol A v ≤ OAI.LinearAlgebra.Moore.mooreDet n A * (L * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hell v).2 hp
      _ ≤ B * (L * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hdet.2 (mul_nonneg hL (sq_nonneg _))
      _ = (B * L) * ‖v‖ ^ 2 := by ring
theorem detRealOperator_linearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n 4) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ detRealOperator (A y)) f x = mooreLinearization A f x := by
  change OAI.Analysis.PDE.Elliptic.traceRight (fderiv ℝ (gradient f) x)
    (OAI.Analysis.PDE.Elliptic.symmetricTraceDual _ (detOperatorFunctional (A x))) = _
  rw [OAI.Analysis.PDE.Elliptic.symmetricTraceDual_represents _ _ _ (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hf x)]
  change OAI.LinearAlgebra.Moore.mooreDifferential n (A x)
    (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix (fderiv ℝ (gradient f) x))) = _
  rw [operatorCoordinateMatrix_fderiv_gradient hf]
  rfl
theorem detRealOperator_linearization_at {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {f : CoordinateSpace n 4 → ℝ} {x : CoordinateSpace n 4}
    (hf : ContDiffAt ℝ 2 f x) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ detRealOperator (A y)) f x = mooreLinearization A f x := by
  obtain ⟨g, hg, heq⟩ := exists_contDiff_extension_near_point hf
  have hgrad : gradient g =ᶠ[𝓝 x] gradient f := by
    filter_upwards [heq.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun L ↦ (toDual ℝ (CoordinateSpace n 4)).symm L) hy
  have hD := hgrad.fderiv_eq (𝕜 := ℝ)
  have hH := quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots heq
  have h := detRealOperator_linearization A hg x
  unfold OAI.Analysis.PDE.Elliptic.ellipticTrace at h ⊢
  unfold mooreLinearization at h ⊢
  rw [hD, hH] at h
  exact h
theorem fderiv_mooreDirichletOperator_ellipticTrace {n : ℕ}
    {Ω K : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hα : 0 ≤ α) (f w : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ (mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) f w) ⟨x, hΩK hx⟩ =
      OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ detRealOperator
        (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) y))
        (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value w)) x := by
  rw [fderiv_mooreDirichletOperator_value hΩ hα OAI.Analysis.Calculus.Quaternion.fourSlots f w hx]
  exact (detRealOperator_linearization_at _
    ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ w).contDiffAt (hΩ.mem_nhds hx))).symm
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.C2HolderCoefficient ===
section
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder
theorem exists_detRealCoefficient_bound {n : ℕ}
    {Ω K : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖f‖ ≤ R →
      ∃ a : OAI.Analysis.Normed.Function.Holder.HolderMap K (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α,
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x =
          detRealOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f) x)) ∧
        ‖a‖ ≤ C := by
  let J := quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots
  obtain ⟨C, hC, hcompose⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := K) (contDiff_detRealOperator n 1) hα (mul_nonneg (norm_nonneg J) hR)
  refine ⟨C * (1 + ‖J‖ * R), mul_nonneg hC (by positivity), ?_⟩
  intro f hf
  have hJ : ‖J f‖ ≤ ‖J‖ * R := (J.le_opNorm f).trans
    (mul_le_mul_of_nonneg_left hf (norm_nonneg J))
  obtain ⟨a, ha, hnorm⟩ := hcompose (J f) hJ
  refine ⟨a, ha, hnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hC
theorem exists_detRealCoefficient {n : ℕ}
    {Ω K : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :
    ∃ a : OAI.Analysis.Normed.Function.Holder.HolderMap K (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α,
      ∀ x : CoordinateSpace n 4, ∀ hx : x ∈ Ω,
        OAI.Analysis.Normed.Function.Holder.HolderMap.value a ⟨x, hΩK hx⟩ =
          detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots
            (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f)) x) := by
  obtain ⟨C, hC, hall⟩ := exists_detRealCoefficient_bound (hΩK := hΩK) hα (norm_nonneg f)
  obtain ⟨a, ha, hnorm⟩ := hall f le_rfl
  refine ⟨a, ?_⟩
  intro x hx
  rw [ha, quaternionHessianField_eq hΩ hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f hx]
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.Normed.Function.Holder.C2HolderIsometry ===
section
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder
public abbrev FullSpaceC2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) :=
  C2Holder (F := ℝ) (show (univ : Set E) ⊆ univ from Subset.rfl) α
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
local instance isometryFirstENormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance isometryFirstENormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance isometrySecondENormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isometrySecondENormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isometryFirstFNormedGroup : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance isometryFirstFNormedSpace : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance isometrySecondFNormedGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance isometrySecondFNormedSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
public def fullValue (u : FullSpaceC2 E α) (x : E) : ℝ := OAI.Analysis.Normed.Function.Holder.C2Holder.value u ⟨x, mem_univ x⟩
theorem fullValue_eq_extension (u : FullSpaceC2 E α) :
    fullValue u = boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u) := by
  funext x
  exact (boundedZeroExtension_apply _ (mem_univ x)).symm
theorem contDiff_fullValue (u : FullSpaceC2 E α) : ContDiff ℝ 2 (fullValue u) := by
  rw [fullValue_eq_extension]
  exact contDiffOn_univ.mp (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value isOpen_univ u)
theorem fullValue_first (u : FullSpaceC2 E α) (x : E) :
    fderiv ℝ (fullValue u) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative u ⟨x, mem_univ x⟩ := by
  rw [fullValue_eq_extension]
  exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives isOpen_univ u (mem_univ x)).1
theorem fullValue_second (u : FullSpaceC2 E α) (x : E) :
    fderiv ℝ (fderiv ℝ (fullValue u)) x = OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u ⟨x, mem_univ x⟩ := by
  rw [fullValue_eq_extension]
  exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives isOpen_univ u (mem_univ x)).2
theorem fullValue_norm_le (u : FullSpaceC2 E α) (x : E) : ‖fullValue u x‖ ≤ ‖u‖ :=
  ((OAI.Analysis.Normed.Function.Holder.C2Holder.value u).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le u)
theorem fullValue_first_norm_le (u : FullSpaceC2 E α) (x : E) :
    ‖fderiv ℝ (fullValue u) x‖ ≤ ‖u‖ := by
  rw [fullValue_first]
  exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative u).norm_coe_le_norm _).trans
    (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le u)
theorem fullValue_second_norm_le (u : FullSpaceC2 E α) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fullValue u)) x‖ ≤ ‖u‖ := by
  rw [fullValue_second]
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le u.val.2.2 _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
theorem fullValue_second_holder (u : FullSpaceC2 E α) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fullValue u)) x - fderiv ℝ (fderiv ℝ (fullValue u)) y‖ ≤
      ‖u‖ * (dist x y) ^ α := by
  rw [fullValue_second, fullValue_second]
  exact OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder u ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩
theorem bilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [h]
  calc
    _ ≤ ‖B (e v)‖ * ‖e w‖ := (B (e v)).le_opNorm _
    _ ≤ (‖B‖ * ‖e v‖) * ‖e w‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [e.norm_map, e.norm_map]
theorem exists_fullSpace_pullback (hα : 0 ≤ α) (e : E ≃ₗᵢ[ℝ] F)
    (u : FullSpaceC2 F α) :
    ∃ v : FullSpaceC2 E α, fullValue v = fullValue u ∘ e ∧ ‖v‖ ≤ ‖u‖ := by
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  let f : E → ℝ := fullValue u ∘ e
  have hf : ContDiff ℝ 2 f := (contDiff_fullValue u).comp e.contDiff
  have hfirst (x : E) : ‖fderiv ℝ f x‖ ≤ ‖u‖ := by
    have hd : fderiv ℝ f x = (fderiv ℝ (fullValue u) (e x)).comp L :=
      (((contDiff_fullValue u).differentiable (by norm_num) (e x)).hasFDerivAt.comp
        x L.hasFDerivAt).fderiv
    rw [hd]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    exact ((fderiv ℝ (fullValue u) (e x)).le_opNorm (e v)).trans
      (by rw [e.norm_map]; exact mul_le_mul_of_nonneg_right (fullValue_first_norm_le u (e x)) (norm_nonneg _))
  have hsecond (x : E) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖u‖ := by
    apply (bilinear_norm_le_isometric_pullback e _
      (fderiv ℝ (fderiv ℝ (fullValue u)) (e x)) ?_).trans (fullValue_second_norm_le u (e x))
    intro v w
    exact OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between (fullValue u) (contDiff_fullValue u) L x v w
  have hholder (x y : E) : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
      ‖u‖ * (dist x y) ^ α := by
    have hb := bilinear_norm_le_isometric_pullback e
      (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y)
      (fderiv ℝ (fderiv ℝ (fullValue u)) (e x) - fderiv ℝ (fderiv ℝ (fullValue u)) (e y))
      (by
        intro v w
        simp only [sub_apply]
        exact congrArg₂ (· - ·)
          (OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between (fullValue u) (contDiff_fullValue u) L x v w)
          (OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between (fullValue u) (contDiff_fullValue u) L y v w))
    exact hb.trans (by simpa only [e.isometry.dist_eq] using fullValue_second_holder u (e x) (e y))
  let v : FullSpaceC2 E α := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff isOpen_univ Subset.rfl hα f hf
    (fun x _ ↦ fullValue_norm_le u (e x)) (fun x _ ↦ hfirst x) (fun x _ ↦ hsecond x)
    (fun x _ y _ ↦ hholder x y)
  refine ⟨v, rfl, ?_⟩
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (norm_nonneg u)
  · intro x
    exact fullValue_norm_le u (e x)
  · intro x
    exact hfirst x
  · intro x
    exact hsecond x
  · intro x y
    exact hholder x y
end OAI.Analysis.Normed.Function.Holder
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SchauderIsometry ===
section
open Set
open scoped ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
local instance : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
theorem fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x v : E) :
    fderiv ℝ (u ∘ e) x v = fderiv ℝ u (e x) (e v) := by
  have hd := ((hu (e x)).hasFDerivAt.comp x
    e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd
theorem norm_fderiv_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x : E) :
    ‖fderiv ℝ (u ∘ e) x‖ ≤ ‖fderiv ℝ u (e x)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [fderiv_isometry_comp e u hu]
  simpa only [e.norm_map] using (fderiv ℝ u (e x)).le_opNorm (e v)
theorem norm_second_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ u) (e x)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e
  intro v w
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w
theorem norm_second_sub_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) (e x) - fderiv ℝ (fderiv ℝ u) (e y)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap y v w)
theorem bilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ = ‖B‖ := by
  apply le_antisymm (OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e A B h)
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e.symm B A
  intro v w
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (e.symm v) (e.symm w)).symm
theorem norm_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x : E) :
    ‖fderiv ℝ (u ∘ e) x‖ = ‖fderiv ℝ u (e x)‖ := by
  apply le_antisymm (norm_fderiv_isometry_comp_le e u hu x)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := (fderiv ℝ (u ∘ e) x).le_opNorm (e.symm v)
  simpa only [fderiv_isometry_comp e u hu, LinearIsometryEquiv.apply_symm_apply,
    e.symm.norm_map] using h
theorem norm_second_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ = ‖fderiv ℝ (fderiv ℝ u) (e x)‖ := by
  apply bilinear_norm_eq_isometric_pullback e
  intro v w
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w
theorem norm_second_sub_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ =
      ‖fderiv ℝ (fderiv ℝ u) (e x) - fderiv ℝ (fderiv ℝ u) (e y)‖ := by
  apply bilinear_norm_eq_isometric_pullback e
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap y v w)
theorem C2Holder_norm_le_isometry_pullback
    {Ω K : Set F} (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 2 u)
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (V : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) (preimage_mono hΩK : e ⁻¹' Ω ⊆ e ⁻¹' K) α)
    (h0 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (h1 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (h2 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (hv0 : ∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.value V x = u (e x))
    (hv1 : ∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V x = fderiv ℝ (u ∘ e) x)
    (hv2 : ∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative V x = fderiv ℝ (fderiv ℝ (u ∘ e)) x) :
    ‖U‖ ≤ ‖V‖ := by
  let lift (x : K) : e ⁻¹' K := ⟨e.symm x, by simpa only [mem_preimage,
    LinearIsometryEquiv.apply_symm_apply] using x.property⟩
  have he (x : K) : e (lift x) = (x : F) := e.apply_symm_apply x
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (norm_nonneg V)
  · intro x
    rw [h0, ← he x, ← hv0]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value V).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le V)
  · intro x
    rw [h1, ← he x, ← norm_fderiv_isometry_comp e u (hu.differentiable (by norm_num)), ← hv1]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V).norm_coe_le_norm _).trans
      (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le V)
  · intro x
    rw [h2, ← he x, ← norm_second_isometry_comp e u hu, ← hv2]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le V.val.2.2 _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro x y
    rw [h2, h2, ← he x, ← he y, ← norm_second_sub_isometry_comp e u hu, ← hv2, ← hv2]
    have h := OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder V (lift x) (lift y)
    have hd : dist (lift x) (lift y) = dist x y := by
      exact e.symm.isometry.dist_eq x y
    simpa only [hd, Subtype.dist_eq, e.isometry.dist_eq] using h
theorem norm_bounded_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) {K : Set F}
    (f : K →ᵇ ℝ) (g : (e ⁻¹' K) →ᵇ ℝ)
    (h : ∀ x : e ⁻¹' K, g x = f ⟨e x, x.property⟩) : ‖g‖ = ‖f‖ := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro x
    rw [h]
    exact f.norm_coe_le_norm _
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr
    intro x
    let y : e ⁻¹' K := ⟨e.symm x, by simpa only [mem_preimage,
      LinearIsometryEquiv.apply_symm_apply] using x.property⟩
    have heq : g y = f x := by
      rw [h]
      congr 1
      exact Subtype.ext (e.apply_symm_apply x)
    rw [← heq]
    exact g.norm_coe_le_norm y
theorem exists_C2Holder_isometry_pullback
    {Ω K : Set F} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 3 u)
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (h0 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (h1 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (h2 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) :
    ∃ V : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) (preimage_mono hΩK : e ⁻¹' Ω ⊆ e ⁻¹' K) α,
      ContDiff ℝ 3 (u ∘ e) ∧ ‖V‖ = ‖U‖ ∧
      (∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.value V x = u (e x)) ∧
      (∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V x = fderiv ℝ (u ∘ e) x) ∧
      (∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative V x = fderiv ℝ (fderiv ℝ (u ∘ e)) x) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have huv : ContDiff ℝ 3 (u ∘ e) := hu.comp e.contDiff
  have hval (x : E) (hx : x ∈ e ⁻¹' K) : ‖u (e x)‖ ≤ ‖U‖ := by
    rw [← h0 ⟨e x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  have hfirst (x : E) (hx : x ∈ e ⁻¹' K) : ‖fderiv ℝ (u ∘ e) x‖ ≤ ‖U‖ := by
    apply (norm_fderiv_isometry_comp_le e u (hu2.differentiable (by norm_num)) x).trans
    rw [← h1 ⟨e x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans
      (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  have hsecond (x : E) (hx : x ∈ e ⁻¹' K) : ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ ≤ ‖U‖ := by
    apply (norm_second_isometry_comp_le e u hu2 x).trans
    rw [← h2 ⟨e x, hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le U.val.2.2 _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hholder (x : E) (hx : x ∈ e ⁻¹' K) (y : E) (hy : y ∈ e ⁻¹' K) :
      ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ ≤
        ‖U‖ * dist x y ^ α := by
    apply (norm_second_sub_isometry_comp_le e u hu2 x y).trans
    rw [← h2 ⟨e x, hx⟩, ← h2 ⟨e y, hy⟩]
    simpa only [Subtype.dist_eq, e.isometry.dist_eq] using
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U ⟨e x, hx⟩ ⟨e y, hy⟩
  let V := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff (hΩ.preimage e.continuous) (preimage_mono hΩK)
    hα (u ∘ e) (huv.of_le (by norm_num)) hval hfirst hsecond hholder
  refine ⟨V, huv, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  apply le_antisymm ?_ (C2Holder_norm_le_isometry_pullback hΩK hα e u hu2 U V
    h0 h1 h2 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (norm_nonneg U)
  · intro x
    exact hval x x.property
  · intro x
    exact hfirst x x.property
  · intro x
    exact hsecond x x.property
  · intro x y
    exact hholder x x.property y y.property
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Dirichlet.SchauderIsometryEquation ===
section
open Set InnerProductSpace
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Elliptic
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
public def isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) : E →L[ℝ] E :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
@[simp] theorem isometryConjugate_apply (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v : E) :
    isometryConjugate e A v = e.symm (A (e v)) := rfl
theorem norm_isometryConjugate_le (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [isometryConjugate_apply, e.symm.norm_map, e.norm_map] using A.le_opNorm (e v)
@[simp] theorem isometryConjugate_symm (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    isometryConjugate e.symm (isometryConjugate e A) = A := by
  ext v
  simp only [isometryConjugate_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply]
@[simp] theorem norm_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ = ‖A‖ := by
  apply le_antisymm (norm_isometryConjugate_le e A)
  simpa only [isometryConjugate_symm] using norm_isometryConjugate_le e.symm (isometryConjugate e A)
@[simp] theorem isometryConjugate_sub (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    isometryConjugate e (A - B) = isometryConjugate e A - isometryConjugate e B := by
  ext v
  simp only [isometryConjugate_apply, sub_apply, map_sub]
theorem inner_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v w : E) :
    inner ℝ (isometryConjugate e A v) w = inner ℝ (A (e v)) (e w) := by
  rw [← e.inner_map_map]
  simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
theorem isometryConjugate_isSymmetric (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F)
    (hA : A.toLinearMap.IsSymmetric) : (isometryConjugate e A).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (isometryConjugate e A v) w = inner ℝ v (isometryConjugate e A w)
  have hr : inner ℝ v (isometryConjugate e A w) = inner ℝ (e v) (A (e w)) := by
    rw [← e.inner_map_map]
    simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [inner_isometryConjugate, hr]
  exact hA (e v) (e w)
theorem continuous_isometryConjugate_field (e : E ≃ₗᵢ[ℝ] F)
    (A : F → F →L[ℝ] F) (hA : Continuous A) :
    Continuous (fun x ↦ isometryConjugate e (A (e x))) := by
  exact continuous_const.clm_comp ((hA.comp e.continuous).clm_comp continuous_const)
theorem contDiff_isometryConjugate_field (e : E ≃ₗᵢ[ℝ] F)
    (A : F → F →L[ℝ] F) {k : WithTop ℕ∞} (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (fun x ↦ isometryConjugate e (A (e x))) := by
  exact contDiff_const.clm_comp ((hA.comp e.contDiff).clm_comp contDiff_const)
theorem isometryConjugate_elliptic (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) {lam : ℝ}
    (hA : ∀ v : F, lam * ‖v‖ ^ 2 ≤ inner ℝ (A v) v) (v : E) :
    lam * ‖v‖ ^ 2 ≤ inner ℝ (isometryConjugate e A v) v := by
  rw [inner_isometryConjugate]
  simpa only [e.norm_map] using hA (e v)
theorem isometryConjugate_holder (e : E ≃ₗᵢ[ℝ] F) (A : F → F →L[ℝ] F)
    {K : Set F} {M α : ℝ}
    (hA : ∀ x ∈ K, ∀ y ∈ K, ‖A x - A y‖ ≤ M * dist x y ^ α)
    {x y : E} (hx : x ∈ e ⁻¹' K) (hy : y ∈ e ⁻¹' K) :
    ‖isometryConjugate e (A (e x)) - isometryConjugate e (A (e y))‖ ≤
      M * dist x y ^ α := by
  rw [← isometryConjugate_sub, norm_isometryConjugate]
  simpa only [e.isometry.dist_eq] using hA (e x) hx (e y) hy
section FiniteDimensional
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem hessianOperator_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (gradient (u ∘ e)) x =
      isometryConjugate e (fderiv ℝ (gradient u) (e x)) := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [inner_isometryConjugate]
  rw [OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient_at (hu.comp e.contDiff).contDiffAt,
    OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient_at hu.contDiffAt]
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem isometryConjugate_comp (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    (isometryConjugate e A).comp (isometryConjugate e B) = isometryConjugate e (A.comp B) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, isometryConjugate_apply,
    LinearIsometryEquiv.apply_symm_apply]
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem trace_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    LinearMap.trace ℝ E (isometryConjugate e A).toLinearMap =
      LinearMap.trace ℝ F A.toLinearMap := by
  change LinearMap.trace ℝ E (e.symm.toLinearEquiv.conj A.toLinearMap) = _
  exact LinearMap.trace_conj' _ _
theorem ellipticTrace_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (A : F → F →L[ℝ] F)
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (x : E) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ isometryConjugate e (A (e y))) (u ∘ e) x =
      OAI.Analysis.PDE.Elliptic.ellipticTrace A u (e x) := by
  unfold OAI.Analysis.PDE.Elliptic.ellipticTrace
  rw [hessianOperator_isometry_pullback e u hu, isometryConjugate_comp,
    trace_isometryConjugate]
end FiniteDimensional
end OAI.Analysis.PDE.Dirichlet
end
end

-- === MOD: OAI.Analysis.PDE.Schauder.Calculus.Interior.MooreEquation ===
section
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem directional_isometry_comp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : Differentiable ℝ u) (v : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v = (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) ∘ e := by
  funext x
  exact OAI.Analysis.PDE.Dirichlet.fderiv_isometry_comp e u hu x v
theorem moore_directional_equation_isometry [FiniteDimensional ℝ E] {n : ℕ}
    (e : E ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hu : ContDiff ℝ 3 u) (x v : E) (hf : DifferentiableAt ℝ f (e x))
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (e x)] f) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace
      (fun y => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (e y))))
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) x = OAI.Analysis.PDE.Dirichlet.directionalDerivative f (e v) (e x) := by
  rw [directional_isometry_comp e u (hu.differentiable (by norm_num)) v,
    OAI.Analysis.PDE.Dirichlet.ellipticTrace_isometry_pullback e (fun y => OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      _ (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) (e v)),
    OAI.Analysis.PDE.Dirichlet.detRealOperator_linearization _ (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) (e v))]
  exact OAI.Analysis.PDE.Dirichlet.mooreLinearization_directional_eq hu (e v) hf heq
theorem moore_directional_equation_isometry_on_open [FiniteDimensional ℝ E] {n : ℕ}
    (e : E ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hu : ContDiff ℝ 3 u) {Ω : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℝ f Ω)
    (heq : ∀ y ∈ Ω, OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y) = f y)
    (x v : E) (hx : e x ∈ Ω) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace
      (fun y => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (e y))))
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v) x = OAI.Analysis.PDE.Dirichlet.directionalDerivative f (e v) (e x) := by
  apply moore_directional_equation_isometry e u f hu x v
    ((hf (e x) hx).differentiableAt (hΩ.mem_nhds hx))
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact heq y hy
theorem exists_actual_moore_coefficient_bound {n : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α R : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) :
    ∃ N ≥ 0, ∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α),
      ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x ∈ K, ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)‖ ≤ N) ∧
      (∀ x ∈ K, ∀ y ∈ K,
        ‖OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)-
          OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)‖ ≤ N*dist x y^α) := by
  obtain ⟨N,hN,hcoef⟩ := OAI.Analysis.PDE.Dirichlet.exists_detRealCoefficient_bound (hΩK := hΩK) hα hR
  refine ⟨N,hN,?_⟩
  intro u U hUn hU₂
  obtain ⟨a,ha,han⟩ := hcoef U hUn
  have hactual (x : K) : OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) := by
    rw [ha]
    congr 1
    change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j => OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x
      (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
    rw [hU₂]
    rfl
  constructor
  · intro x hx
    rw [← hactual ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le a ⟨x,hx⟩).trans han
  · intro x hx y hy
    rw [← hactual ⟨x,hx⟩, ← hactual ⟨y,hy⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le a ⟨x,hx⟩ ⟨y,hy⟩).trans
      (mul_le_mul_of_nonneg_right han (Real.rpow_nonneg dist_nonneg _))
end OAI.Analysis.PDE.Schauder
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.Average ===
section
noncomputable section
open Set Metric _root_.MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Normed.Function.Holder
public def segmentPoint {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) (t : ℝ) : E :=
  (1 - t) • a + t • b
public def segmentAverage {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E → F) (a b : E) : F :=
  ∫ t in (0 : ℝ)..1, g (segmentPoint a b t)
theorem segmentPoint_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} {t R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖segmentPoint a b t‖ ≤ R := by
  have h₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  calc
    _ ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
    _ = (1 - t) * ‖a‖ + t * ‖b‖ := by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg ht.1]
    _ ≤ (1 - t) * R + t * R := add_le_add (mul_le_mul_of_nonneg_left ha h₁) (mul_le_mul_of_nonneg_left hb ht.1)
    _ = R := by ring
theorem segmentPoint_sub_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c d : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖segmentPoint a b t - segmentPoint c d t‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  have he : segmentPoint a b t - segmentPoint c d t = (1 - t) • (a - c) + t • (b - d) := by
    simp only [segmentPoint, smul_sub]
    abel
  have h₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [he]
  calc
    _ ≤ ‖(1 - t) • (a - c)‖ + ‖t • (b - d)‖ := norm_add_le _ _
    _ = (1 - t) * ‖a - c‖ + t * ‖b - d‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg ht.1]
    _ ≤ 1 * ‖a - c‖ + 1 * ‖b - d‖ := add_le_add
      (mul_le_mul_of_nonneg_right (by linarith only [ht.1]) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
    _ = _ := by ring
theorem continuous_segmentPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : Continuous (segmentPoint a b) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
theorem segmentAverage_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) {R M : ℝ} (hg : ∀ x, ‖x‖ ≤ R → ‖g x‖ ≤ M)
    {a b : E} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖segmentAverage g a b‖ ≤ M := by
  have hi : ∀ t ∈ uIoc (0 : ℝ) 1, ‖g (segmentPoint a b t)‖ ≤ M := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simp only [uIoc_of_le zero_le_one, mem_Ioc] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact hg _ (segmentPoint_norm_le ha hb ht')
  simpa only [segmentAverage, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hi
theorem segmentAverage_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (hg : Continuous g) {R L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x, ‖x‖ ≤ R → ∀ y, ‖y‖ ≤ R → ‖g x - g y‖ ≤ L * ‖x - y‖)
    {a b c d : E} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (hc : ‖c‖ ≤ R) (hd : ‖d‖ ≤ R) :
    ‖segmentAverage g a b - segmentAverage g c d‖ ≤ L * (‖a - c‖ + ‖b - d‖) := by
  unfold segmentAverage
  have hab : IntervalIntegrable (fun t => g (segmentPoint a b t)) volume 0 1 :=
    (hg.comp (continuous_segmentPoint a b)).intervalIntegrable 0 1
  have hcd : IntervalIntegrable (fun t => g (segmentPoint c d t)) volume 0 1 :=
    (hg.comp (continuous_segmentPoint c d)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hab hcd]
  have hi : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖g (segmentPoint a b t) - g (segmentPoint c d t)‖ ≤ L * (‖a - c‖ + ‖b - d‖) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simp only [uIoc_of_le zero_le_one, mem_Ioc] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact (hLip _ (segmentPoint_norm_le ha hb ht') _ (segmentPoint_norm_le hc hd ht')).trans
      (mul_le_mul_of_nonneg_left (segmentPoint_sub_bound a b c d ht') hL)
  simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hi
theorem continuous_of_holder_bound {X F : Type*} [MetricSpace X] [NormedAddCommGroup F]
    {f : X → F} {α C : ℝ} (hα : 0 < α)
    (hf : ∀ x y, ‖f x - f y‖ ≤ C * (dist x y) ^ α) : Continuous f := by
  have he := OAI.Analysis.PDE.Dirichlet.equicontinuous_of_uniform_holder (u := fun _ : Unit => f) hα (fun _ => hf)
  exact he.continuous ()
end OAI.Analysis.PDE.Nonlinear
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.ConvexExtension ===
section
noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_nonexpansive_convex_retraction {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K) :
    ∃ p : E → K, LipschitzWith 1 p ∧ ∀ x : K, p x = x := by
  choose p hp hmin using exists_norm_eq_iInf_of_complete_convex hne hc hconv
  have hchar (x : E) : ∀ y ∈ K, inner ℝ (x-p x) (y-p x) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hp x)).mp (hmin x)
  have hdist (x y : E) : ‖p x-p y‖ ≤ ‖x-y‖ := by
    let d := p x-p y
    have hx := hchar x (p y) (hp y)
    have hy := hchar y (p x) (hp x)
    have hx' : 0 ≤ inner ℝ (x-p x) d := by
      have hd : p y-p x = -d := by dsimp only [d]; abel
      rw [hd, inner_neg_right] at hx
      linarith
    have hy' : inner ℝ (y-p y) d ≤ 0 := hy
    have hid : (x-p x)-(y-p y) = (x-y)-d := by dsimp only [d]; abel
    have hh : ‖d‖^2 ≤ inner ℝ (x-y) d := by
      have hh : 0 ≤ inner ℝ ((x-p x)-(y-p y)) d := by
        rw [inner_sub_left]
        linarith
      rw [hid, inner_sub_left, real_inner_self_eq_norm_sq] at hh
      linarith
    have hCS := real_inner_le_norm (x-y) d
    by_cases hd : ‖d‖ = 0
    · simpa only [d, hd] using norm_nonneg (x-y)
    · have hdp : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      apply (mul_le_mul_iff_right₀ hdp).mp
      nlinarith
  have hfix (x : K) : p x = (x : E) := by
    have h := hchar x x x.property
    rw [real_inner_self_eq_norm_sq] at h
    have hn : ‖(x:E)-p x‖ = 0 := by nlinarith [norm_nonneg ((x:E)-p x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  refine ⟨fun x => ⟨p x, hp x⟩, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using hdist x y
  · intro x
    exact Subtype.ext (hfix x)
theorem exists_convex_holder_extension {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K)
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K F α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x) ∧ ‖g‖ ≤ ‖f‖ := by
  obtain ⟨p, hp, hfix⟩ := exists_nonexpansive_convex_retraction hne hc hconv
  let v : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.value f (p x)) ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous.comp hp.continuous)
    ‖f‖ (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (p x))
  have hv : ∀ x y, ‖v x-v y‖ ≤ ‖f‖*(dist x y)^α := by
    intro x y
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (p x) (p y)).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.rpow_le_rpow dist_nonneg (by simpa using hp.dist_le_mul x y) hα
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hv, ?_, ?_⟩
  · intro x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value f (p x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x
    rw [hfix]
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v (norm_nonneg f) hv).trans
    apply max_le
    · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg f) _
    · exact le_rfl
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.LocalHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
theorem log_equation_boundary_chart_holder {n : ℕ} [Nonempty (Fin n)]
    {lam L mu V : ℝ} (hlam : 0 < lam) (hL : 0 < L) (hmu : 0 < mu) (hV : 0 < V)
    (P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hB : ContDiff ℝ 3 B) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), ‖v‖ = 1 →
      (∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ P (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ G z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G z‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G z‖ ≤ V) →
      ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u → Continuous f →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).PosDef) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, mu * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w)) →
      (∀ z ∈ closedHalfBall v, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) w) ≤ L * ‖w‖ ^ 2) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ closedHalfBall v, f (G z) ≠ 0) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨α, hα, hα1, hmixed⟩ := log_equation_chart_mixed_holder (n := n) hlam hL
  obtain ⟨M, hM, hmixed⟩ := hmixed P G B hP hG hB V hV.le
  obtain ⟨K, hK, hback⟩ := exists_compact_hessian_lipschitz
    (B := fun y => B (G y)) (hB.comp hG) (isCompact_closedBall (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) 1)
    (convex_closedBall _ _)
  let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (4 * M + K)
  let C := V ^ 2 * ((V ^ 2 + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * V * R) / (mu / V ^ 2)) + R
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro v hv hinv hP1 hG1 hG2 hG3 u f hu hf hDu hD2u hpos hA hAA hraw hlo hhi hdf hfne hf1 heq hzero
  have hopen (y) (hy : y ∈ openHalfBall v) : y ∈ closedHalfBall v := ⟨hy.1.le, hy.2.le⟩
  have hm := hmixed v hv hinv u f hu hDu hD2u hA hAA hlo hhi
    (fun y hy => hdf y (hopen y hy)) (fun y hy => hf1 y (hopen y hy)) heq hzero
  intro z z' hz hz' hvz hvz'
  have hzc : z ∈ closedHalfBall v := ⟨by linarith, hvz.ge⟩
  have hz'c : z' ∈ closedHalfBall v := ⟨by linarith, hvz'.ge⟩
  have hJ := chart_jacobians_inverse (hP.differentiable (by norm_num) (G z))
    (hG.differentiable (by norm_num) z) (hinv z hzc)
  have hlog := log_density_chart_lipschitz (convex_closedHalfBall v) hdf
    (fun y _ => hG.differentiable (by norm_num) y) hfne hV.le hV.le hf1 hG1 hzc hz'c
  have heqpoint (y) (hy : ‖y‖ < 1) (hvy : inner ℝ v y = 0) :
      OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G y)) = f (G y) :=
    moore_equation_chart_boundary (hu.of_le (by norm_num)) hf hG.continuous hv hy hvy
      (fun a ha => (heq a ha).eq_of_nhds)
  have hlog' : |Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) -
      Real.log (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')))| ≤ V ^ 2 * ‖z - z'‖ := by
    rw [heqpoint z (by linarith) hvz, heqpoint z' (by linarith) hvz']
    simpa only [pow_two] using hlog
  exact chart_hessian_holder_from_mixed (hu.of_le (by norm_num)) (hB.of_le (by norm_num)) hG
    hv hV hmu hα1.le hM.le hK.le (sq_nonneg V) hz hz' hvz hvz' hDu hD2u hG1 hG2 hG3
    (fderiv ℝ P (G z)) (hP1 z hzc) hJ.2 hJ.1
    (fun y hy hyv => hzero y (by linarith) hyv)
    (fun e he hve => hm e he hve z z' hz hz' hvz hvz')
    (hback z (by simpa using hzc.1) z' (by simpa using hz'c.1))
    (hpos z hzc) (hpos z' hz'c) (hraw z hzc) (hraw z' hz'c) (hA z hzc) (hA z' hz'c) hlog'
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.FixedChart ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder
theorem pullbackEllipticOperator_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T A : E →L[ℝ] E) :
    ‖pullbackEllipticOperator T A‖ ≤ ‖T‖ ^ 2 * ‖A‖ := by
  simpa only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint.norm_map] using hessianCongruence_norm T.adjoint A
theorem log_equation_boundary_fixed_chart_holder {n : ℕ} [Nonempty (Fin n)]
    {lam V C0 : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hC0 : 0 < C0)
    (P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hB : ContDiff ℝ 3 B)
    (v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (hv : ‖v‖ = 1)
    (hinv : ∀ z ∈ closedHalfBall v, (fun y => P (G y)) =ᶠ[𝓝 z] id)
    (hP1 : ∀ z ∈ closedHalfBall v, ‖fderiv ℝ P (G z)‖ ≤ C0)
    (hG1 : ∀ z ∈ closedHalfBall v, ‖fderiv ℝ G z‖ ≤ C0)
    (hG2 : ∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G z‖ ≤ C0)
    (hG3 : ∀ z ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G z‖ ≤ C0) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ), ContDiff ℝ 3 u → Continuous f →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ u (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G z)‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).PosDef) →
      (∀ z ∈ closedHalfBall v, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V) →
      (∀ z ∈ closedHalfBall v, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w)) →
      (∀ z ∈ closedHalfBall v, DifferentiableAt ℝ f (G z)) →
      (∀ z ∈ closedHalfBall v, f (G z) ≠ 0) →
      (∀ z ∈ closedHalfBall v, ‖fderiv ℝ f (G z)‖ / |f (G z)| ≤ V) →
      (∀ z ∈ openHalfBall v,
        (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 (G z)] f) →
      (∀ z, ‖z‖ ≤ 2 → inner ℝ v z = 0 → u (G z) = B (G z)) →
      ∀ z z', ‖z‖ ≤ 1 / 8 → ‖z'‖ ≤ 1 / 8 → inner ℝ v z = 0 → inner ℝ v z' = 0 →
        ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤ C * ‖z - z'‖ ^ α := by
  let W := V + C0 + C0 ^ 2 * V + 1
  have hW : 0 < W := by dsimp [W]; positivity
  have hCV : 0 ≤ C0 ^ 2 * V := mul_nonneg (sq_nonneg C0) hV.le
  have hVW : V ≤ W := by dsimp [W]; linarith
  have hCW : C0 ≤ W := by dsimp [W]; linarith
  have hC2W : C0 ^ 2 * V ≤ W := by dsimp [W]; linarith
  obtain ⟨α, C, hα, hα1, hC, hholder⟩ := log_equation_boundary_chart_holder
    (div_pos hlam (sq_pos_of_pos hC0)) (mul_pos hV (sq_pos_of_pos hC0)) hlam hW P G B hP hG hB
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro u f hu hf hDu hD2u hpos hA hlo hdf hfne hf1 heq hzero
  have hupper (z) (hz : z ∈ closedHalfBall v) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) :
      inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w) ≤ V * ‖w‖ ^ 2 := by
    apply (real_inner_le_norm _ _).trans
    have hh := (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hA z hz) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  have hb (z) (hz : z ∈ closedHalfBall v) := pullbackEllipticOperator_bounds_of_inverse
    (fderiv ℝ P (G z)) (fderiv ℝ G z) (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))
    hC0 hlam.le hV.le
    (chart_jacobians_inverse (hP.differentiable (by norm_num) (G z))
      (hG.differentiable (by norm_num) z) (hinv z hz)).1
    (hP1 z hz) (hG1 z hz) (hlo z hz) (hupper z hz)
  have hnorm (z) (hz : z ∈ closedHalfBall v) :
      ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))‖ ≤ W := by
    apply (pullbackEllipticOperator_norm_bound _ _).trans
    apply le_trans _ hC2W
    exact mul_le_mul (by nlinarith [norm_nonneg (fderiv ℝ P (G z)), hP1 z hz])
      (hA z hz) (norm_nonneg _) (sq_nonneg C0)
  exact hholder v hv hinv (fun z hz => (hP1 z hz).trans hCW)
    (fun z hz => (hG1 z hz).trans hCW) (fun z hz => (hG2 z hz).trans hCW)
    (fun z hz => (hG3 z hz).trans hCW) u f hu hf
    (fun z hz => (hDu z hz).trans hVW) (fun z hz => (hD2u z hz).trans hVW) hpos
    (fun z hz => (hA z hz).trans hVW) hnorm hlo
    (fun z hz w => (hb z hz w).1) (fun z hz w => (hb z hz w).2)
    hdf hfne (fun z hz => (hf1 z hz).trans hVW) heq hzero
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Coefficient ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem pullbackEllipticOperator_variation (J K A B : E →L[ℝ] E) :
    ‖pullbackEllipticOperator J A - pullbackEllipticOperator K B‖ ≤
      ‖J‖^2 * ‖A-B‖ + ‖J-K‖ * ‖B‖ * ‖J‖ + ‖K‖ * ‖B‖ * ‖J-K‖ := by
  have hid : pullbackEllipticOperator J A - pullbackEllipticOperator K B =
      hessianCongruence J.adjoint (A-B) +
        (hessianCongruence J.adjoint B - hessianCongruence K.adjoint B) := by
    rw [hessianCongruence_sub]
    simp only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint]
    abel
  rw [hid]
  have h1 := hessianCongruence_norm J.adjoint (A-B)
  have h2 := hessianCongruence_variation J.adjoint K.adjoint B
  have hJK : ‖J.adjoint-K.adjoint‖ = ‖J-K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simp only [ContinuousLinearMap.adjoint.norm_map, hJK] at h1 h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
theorem pullback_coefficient_holder_on_unit_diameter
    (A : E → E →L[ℝ] E) (G : E → E) (J : E → E →L[ℝ] E)
    {S : Set E} {L N α : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hAn : ∀ x ∈ S, ‖A (G x)‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L * ‖x-y‖)
    (hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L * ‖x-y‖) :
    (∀ x ∈ S, ‖pullbackEllipticOperator (J x) (A (G x))‖ ≤ L^2*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖pullbackEllipticOperator (J x) (A (G x)) -
        pullbackEllipticOperator (J y) (A (G y))‖ ≤
          (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    apply (pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x), hJn x hx]) (hAn x hx)
      (norm_nonneg _) (sq_nonneg L)
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy : ‖J x-J y‖ ≤ L * ‖x-y‖^α :=
      (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N * L^α * ‖x-y‖^α := by
      calc
        _ ≤ N * ‖G x-G y‖^α := hAh x hx y hy
        _ ≤ N * (L * ‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = N * L^α * ‖x-y‖^α := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2 * ‖A (G x)-A (G y)‖ + ‖J x-J y‖ * ‖A (G y)‖ * ‖J x‖ +
          ‖J y‖ * ‖A (G y)‖ * ‖J x-J y‖ := pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2 * (N * L^α * ‖x-y‖^α) + (L * ‖x-y‖^α) * N * L +
          L * N * (L * ‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hAn y hy
      _ = (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α := by ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Chart ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_chart_coefficient_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 2 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x)) -
          pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y))‖ ≤ C*N*‖x-y‖^α) := by
  let J := fun x => fderiv ℝ P (G x)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ M₂))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) (fun z hz => (hM₂ z hz).trans h₂) hSc hy hx
  let C := L^2 + (L^2 * L^α + 2*L^2) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm : L^2 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg L) (Real.rpow_nonneg hL.le α), sq_nonneg L]
  have hhold : L^2 * L^α + 2*L^2 ≤ C := by dsimp [C]; nlinarith [sq_nonneg L]
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hn, hh⟩ := pullback_coefficient_holder_on_unit_diameter A G J hL.le hN hα hα1
    hdiam hAn hAh hJn hJh hGh
  constructor
  · intro x hx
    exact (hn x hx).trans (mul_le_mul_of_nonneg_right hnorm hN)
  · intro x hx y hy
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhold hN) (Real.rpow_nonneg (norm_nonneg _) _))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Drift ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def chartDrift (A : E → E →L[ℝ] E) (P : E → E) (x : E) : E :=
  ∑ i, fderiv ℝ (fderiv ℝ P) x (A x (stdOrthonormalBasis ℝ E i))
    (stdOrthonormalBasis ℝ E i)
theorem ellipticTrace_linear_chart (A : E → E →L[ℝ] E) (P : E → E)
    (L : E →L[ℝ] ℝ) (x : E) (hP : ContDiffAt ℝ 2 P x) :
    ellipticTrace A (fun y => L (P y)) x = L (chartDrift A P x) := by
  let b := stdOrthonormalBasis ℝ E
  have hLP : ContDiffAt ℝ 2 (fun y => L (P y)) x := L.contDiff.contDiffAt.comp x hP
  change LinearMap.trace ℝ E ((A x).toLinearMap *
    (fderiv ℝ (gradient (fun y => L (P y))) x).toLinearMap) = _
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  simp only [chartDrift, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (fderiv ℝ (gradient (fun y => L (P y))) x (A x (b i))) = _
  rw [real_inner_comm, inner_fderiv_gradient_at hLP, second_fderiv_linear_comp L hP]
theorem chartDrift_norm (A : E → E →L[ℝ] E) (P : E → E) (x : E) :
    ‖chartDrift A P x‖ ≤ Module.finrank ℝ E * ‖fderiv ℝ (fderiv ℝ P) x‖ * ‖A x‖ := by
  let b := stdOrthonormalBasis ℝ E
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖fderiv ℝ (fderiv ℝ P) x (A x (b i)) (b i)‖) ≤
        ∑ _i : Fin (Module.finrank ℝ E), ‖fderiv ℝ (fderiv ℝ P) x‖ * ‖A x‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖b i‖ = 1 := b.norm_eq_one i
      have hA := (A x).le_opNorm (b i)
      have hD := (fderiv ℝ (fderiv ℝ P) x).le_opNorm (A x (b i))
      have hB := (fderiv ℝ (fderiv ℝ P) x (A x (b i))).le_opNorm (b i)
      rw [hn, mul_one] at hA hB
      exact hB.trans (hD.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
    _ = Module.finrank ℝ E * ‖fderiv ℝ (fderiv ℝ P) x‖ * ‖A x‖ := by simp; ring
public def inverseChartDrift (A : E → E →L[ℝ] E) (G P : E → E) (y : E) : E :=
  fderiv ℝ P (G y) (chartDrift
    (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) G y)
theorem ellipticTrace_inverse_chart_with_drift
    (A : E → E →L[ℝ] E) {G P : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (G y)) (hG : ContDiffAt ℝ 2 G y)
    (hu : ContDiffAt ℝ 2 u (G y))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z)))
      (fun z => u (G z)) y = ellipticTrace A u (G y) +
        fderiv ℝ (fun z => u (G z)) y (inverseChartDrift A G P y) := by
  rw [ellipticTrace_inverse_pullback A hP hG hu hinv,
    ellipticTrace_linear_chart _ _ _ _ hG]
  congr 1
  have hd := (hu.differentiableAt (by norm_num)).hasFDerivAt.comp y
    (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hde : fderiv ℝ (fun z => u (G z)) y =
      (fderiv ℝ u (G y)).comp (fderiv ℝ G y) := hd.fderiv
  rw [hde]
  simp only [ContinuousLinearMap.comp_apply, inverseChartDrift]
  have hJ := inverse_jacobian_of_local_right_inverse hP (hG.differentiableAt (by norm_num)) hinv
  have he := congrArg (fun T : E →L[ℝ] E => T (chartDrift
    (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) G y)) hJ
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    congrArg (fderiv ℝ u (G y)) he.symm
theorem inverseChartDrift_norm (A : E → E →L[ℝ] E) (G P : E → E) (y : E) :
    ‖inverseChartDrift A G P y‖ ≤
      ‖fderiv ℝ P (G y)‖ * (Module.finrank ℝ E * ‖fderiv ℝ (fderiv ℝ G) y‖ *
        ‖pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y))‖) := by
  exact ((fderiv ℝ P (G y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (chartDrift_norm _ G y) (norm_nonneg _))
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.Trace ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
public def secondTrace (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) : E :=
  ∑ i, D (A (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E i)
theorem secondTrace_norm (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) :
    ‖secondTrace D A‖ ≤ Module.finrank ℝ E * ‖D‖ * ‖A‖ := by
  let b := stdOrthonormalBasis ℝ E
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖D (A (b i)) (b i)‖) ≤
        ∑ _i : Fin (Module.finrank ℝ E), ‖D‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖b i‖ = 1 := b.norm_eq_one i
      have hA := A.le_opNorm (b i)
      have hD := D.le_opNorm (A (b i))
      have hB := (D (A (b i))).le_opNorm (b i)
      rw [hn, mul_one] at hA hB
      exact hB.trans (hD.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
    _ = Module.finrank ℝ E * ‖D‖ * ‖A‖ := by simp; ring
theorem secondTrace_sub (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    secondTrace D A - secondTrace H B = secondTrace D (A-B) + secondTrace (D-H) B := by
  simp only [secondTrace, sub_apply, map_sub, Finset.sum_sub_distrib]
  abel
theorem secondTrace_variation (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖secondTrace D A - secondTrace H B‖ ≤
      Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖ := by
  rw [secondTrace_sub]
  exact (norm_add_le _ _).trans (add_le_add (secondTrace_norm _ _) (secondTrace_norm _ _))
theorem composed_secondTrace_variation
    (J K : E →L[ℝ] E) (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖J (secondTrace D A) - K (secondTrace H B)‖ ≤
      ‖J‖ * (Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖) +
        ‖J-K‖ * (Module.finrank ℝ E * ‖H‖ * ‖B‖) := by
  have hid : J (secondTrace D A) - K (secondTrace H B) =
      J (secondTrace D A - secondTrace H B) + (J-K) (secondTrace H B) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_variation D H A B) (norm_nonneg _))
  · exact ((J-K).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm H B) (norm_nonneg _))
theorem secondTrace_holder_bound
    (J : E → E →L[ℝ] E) (D : E → E →L[ℝ] E →L[ℝ] E)
    (A : E → E →L[ℝ] E) {S : Set E} {L N α : ℝ}
    (hL : 0 ≤ L) (_ : 0 ≤ N) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L) (hDn : ∀ x ∈ S, ‖D x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖)
    (hDh : ∀ x ∈ S, ∀ y ∈ S, ‖D x-D y‖ ≤ L*‖x-y‖)
    (hAn : ∀ x ∈ S, ‖A x‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A x-A y‖ ≤ N*‖x-y‖^α) :
    (∀ x ∈ S, ‖J x (secondTrace (D x) (A x))‖ ≤ Module.finrank ℝ E * L^2 * N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖J x (secondTrace (D x) (A x)) - J y (secondTrace (D y) (A y))‖ ≤
        3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    have hb := ((J x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm (D x) (A x)) (norm_nonneg _))
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x‖) := hb
      _ ≤ L * (Module.finrank ℝ E * L * N) := by gcongr; exacts [hJn x hx, hDn x hx, hAn x hx]
      _ = Module.finrank ℝ E * L^2 * N := by ring
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy := (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hDxy := (hDh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x-A y‖ +
          Module.finrank ℝ E * ‖D x-D y‖ * ‖A y‖) +
          ‖J x-J y‖ * (Module.finrank ℝ E * ‖D y‖ * ‖A y‖) :=
        composed_secondTrace_variation _ _ _ _ _ _
      _ ≤ L * (Module.finrank ℝ E * L * (N*‖x-y‖^α) +
          Module.finrank ℝ E * (L*‖x-y‖^α) * N) +
          (L*‖x-y‖^α) * (Module.finrank ℝ E * L * N) := by
        gcongr
        all_goals first | exact hJn x hx | exact hDn x hx | exact hDn y hy |
          exact hAn y hy | exact hAh x hx y hy
      _ = 3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α := by ring
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.Boundary.Schauder.DriftHolder ===
section
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local instance driftHolderSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance driftHolderSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
theorem exists_inverseChartDrift_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖inverseChartDrift A G P x‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖inverseChartDrift A G P x - inverseChartDrift A G P y‖ ≤ C*N*‖x-y‖^α) := by
  obtain ⟨C₀, hC₀, hcoefficient⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  let J := fun x => fderiv ℝ P (G x)
  let H := fderiv ℝ (fderiv ℝ G)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  have hH : ContDiff ℝ 1 H := (hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂raw⟩ := hS.exists_bound_of_continuousOn hH.continuous.norm.continuousOn
  have hM₂ : ∀ x ∈ S, ‖H x‖ ≤ M₂ := by
    intro x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM₂raw x hx
  obtain ⟨M₃, hM₃⟩ := hS.exists_bound_of_continuousOn
    (hH.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ (max M₂ M₃)))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have h₃ : M₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hHn : ∀ x ∈ S, ‖H x‖ ≤ L := fun x hx => (hM₂ x hx).trans h₂
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hHh : ∀ x ∈ S, ∀ y ∈ S, ‖H x-H y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hH.differentiable one_ne_zero z) (fun z hz => (hM₃ z hz).trans h₃) hSc hy hx
  let C := 3 * Module.finrank ℝ E * L^2 * C₀ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hnorm : Module.finrank ℝ E * L^2 * C₀ ≤ C := by
    have hp : 0 ≤ (Module.finrank ℝ E : ℝ) * L^2 * C₀ := by positivity
    dsimp [C]; nlinarith
  have hhold : 3 * Module.finrank ℝ E * L^2 * C₀ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hBn, hBh⟩ := hcoefficient A N hN hAn hAh
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))
  obtain ⟨hn, hh⟩ := secondTrace_holder_bound J H B hL.le (mul_nonneg hC₀.le hN)
    hα1 hdiam hJn hHn hJh hHh hBn hBh
  constructor
  · intro x hx
    change ‖J x (secondTrace (H x) (B x))‖ ≤ C*N
    exact (hn x hx).trans (by nlinarith [mul_le_mul_of_nonneg_right hnorm hN])
  · intro x hx y hy
    change ‖J x (secondTrace (H x) (B x)) - J y (secondTrace (H y) (B y))‖ ≤ C*N*‖x-y‖^α
    exact (hh x hx y hy).trans (by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhold hN)
        (Real.rpow_nonneg (norm_nonneg (x-y)) α)
      nlinarith)
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Elliptic.DirichletChartHolderFields ===
section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic
open OAI.Analysis.Normed.Function.Holder
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem exists_convex_holder_extension_of_bounds {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K)
    {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M) (f : K → F) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x - f y‖ ≤ M * dist x y ^ α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α, (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = f x) ∧ ‖g‖ ≤ M := by
  let v : K →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hn
  let U := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  obtain ⟨g, hg, hgn⟩ := exists_convex_holder_extension hne hc hconv hα U
  refine ⟨g, hg, hgn.trans ?_⟩
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v hM hh).trans
  exact max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hM hn) le_rfl
variable [FiniteDimensional ℝ E]
theorem continuous_inverseChartDrift
    {A : E → E →L[ℝ] E} (hA : Continuous A)
    {G P : E → E} (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P) :
    Continuous (inverseChartDrift A G P) := by
  let J := fun x => fderiv ℝ P (G x)
  have hJ : Continuous J := (hP.continuous_fderiv (by norm_num)).comp hG.continuous
  have hH : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    ((hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuous
  have hB : Continuous (fun x => pullbackEllipticOperator (J x) (A (G x))) := by
    exact hJ.clm_comp ((hA.comp hG.continuous).clm_comp
      (ContinuousLinearMap.adjoint.continuous.comp hJ))
  unfold inverseChartDrift chartDrift
  apply hJ.clm_apply
  apply continuous_finsetSum
  intro i _
  exact (hH.clm_apply (hB.clm_apply continuous_const)).clm_apply continuous_const
theorem exists_chart_holder_fields
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ A : E → E →L[ℝ] E, Continuous A → ∀ N : ℝ, 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      ∃ (B : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] E) α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α),
        ‖B‖ ≤ C*N ∧ ‖b‖ ≤ C*N ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))) ∧
        (∀ x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value b x = inverseChartDrift A G P x) := by
  obtain ⟨C₁, hC₁, hprincipal⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  obtain ⟨C₂, hC₂, hdrift⟩ := exists_inverseChartDrift_holder_constant G P
    hG hP hS hSc hdiam hα hα1
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro A hA N hN hAn hAh
  obtain ⟨hBn, hBh⟩ := hprincipal A N hN hAn hAh
  obtain ⟨hbn, hbh⟩ := hdrift A N hN hAn hAh
  let B₀ := fun x => pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))
  have hJ : Continuous (fun x => fderiv ℝ P (G x)) :=
    (hP.continuous_fderiv (by norm_num)).comp hG.continuous
  have hB₀ : Continuous B₀ := hJ.clm_comp ((hA.comp hG.continuous).clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp hJ))
  obtain ⟨B, hB, hBn'⟩ := exists_convex_holder_extension_of_bounds hne hS.isComplete hSc
    hα (mul_nonneg hC₁.le hN) (fun x : S => B₀ x) (hB₀.comp continuous_subtype_val)
    (fun x => hBn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hBh x x.property y y.property)
  obtain ⟨b, hb, hbn'⟩ := exists_convex_holder_extension_of_bounds hne hS.isComplete hSc
    hα (mul_nonneg hC₂.le hN) (fun x : S => inverseChartDrift A G P x)
    ((continuous_inverseChartDrift hA hG hP).comp continuous_subtype_val)
    (fun x => hbn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hbh x x.property y y.property)
  exact ⟨B, b, hBn'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN),
    hbn'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN),
    fun x hx => hB ⟨x, hx⟩, fun x hx => hb ⟨x, hx⟩⟩
end OAI.Analysis.PDE.Elliptic
end
end

-- === MOD: OAI.Analysis.PDE.Nonlinear.Matrix ===
section
noncomputable section
open Set InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear
open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic
theorem trace_comp_eq_coordinate_contraction
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (A G : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    LinearMap.trace ℝ E (A.comp G).toLinearMap =
      ∑ i, ∑ j, inner ℝ (A (b i)) (b j) * inner ℝ (G (b i)) (b j) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (A (G (b i))) = _
  have hs : inner ℝ (A (b i)) (G (b i)) = inner ℝ (b i) (A (G (b i))) :=
    hA (b i) (G (b i))
  rw [← hs]
  have hh := b.sum_inner_mul_inner (A (b i)) (G (b i))
  simpa only [real_inner_comm (b _) (G (b i))] using hh.symm
theorem ellipticTrace_eq_indexedNondivergenceOperator {n s : ℕ}
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hu : ContDiff ℝ 2 u) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hA : (A x).toLinearMap.IsSymmetric) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace A u x = OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator
      (fun y => OAI.Analysis.PDE.Dirichlet.operatorCoordinateMatrix (A y)) u x := by
  rw [OAI.Analysis.PDE.Elliptic.ellipticTrace, trace_comp_eq_coordinate_contraction (EuclideanSpace.basisFun _ _) _ _ hA]
  unfold OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [EuclideanSpace.basisFun_apply]
  change inner ℝ (A x (OAI.Analysis.PDE.Dirichlet.coordinateVector i)) (OAI.Analysis.PDE.Dirichlet.coordinateVector j) *
    inner ℝ (fderiv ℝ (gradient u) x (OAI.Analysis.PDE.Dirichlet.coordinateVector i)) (OAI.Analysis.PDE.Dirichlet.coordinateVector j) = _
  rw [OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hu]
  rfl
end OAI.Analysis.PDE.Nonlinear
end
end

namespace OAI.LS_SM
open scoped Classical Topology ENNReal RealInnerProductSpace
public def m13 : Prop := ∀ v : ℝ, Convex ℝ (OAI.Analysis.PDE.Elliptic.closedHalfBall v)
end OAI.LS_SM

section
namespace OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.LS_SM.m13
def H2 : Prop := OAI.LS_SM.m1 → OAI.LS_SM.m2 → OAI.LS_SM.m3 → OAI.LS_SM.m4 → OAI.LS_SM.m5 → OAI.LS_SM.m6 → OAI.LS_SM.m7 → OAI.LS_SM.m8 → OAI.LS_SM.m9 → OAI.LS_SM.m10 → OAI.LS_SM.m11 → OAI.LS_SM.m12 → OAI.LS_SM.m13 → ∀ n : ℕ, 2 ≤ n → ∀ p α : ℝ, 2 * (n : ℝ) / ((n : ℝ) - 1) ≤ p → ((n : ℝ) - 1) * (1 / 2 - 1 / p) - 1 / p < α → ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (OMA.S_wpc_local_smoothing_conjecture.Space n) ℂ, MeasureTheory.MemLp (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) ∧ MeasureTheory.MemLp (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ∧ MeasureTheory.eLpNorm (fun z : OMA.S_wpc_local_smoothing_conjecture.Space n × ℝ ↦ OMA.S_wpc_local_smoothing_conjecture.halfWaveIntegral (-z.2) f z.1) (ENNReal.ofReal p) (OMA.S_wpc_local_smoothing_conjecture.observationMeasure n) ≤ ENNReal.ofReal C * MeasureTheory.eLpNorm (OMA.S_wpc_local_smoothing_conjecture.besselPotential α f) (ENNReal.ofReal p) MeasureTheory.volume
theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 hk
end OMA.R_wpc_local_smoothing_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
