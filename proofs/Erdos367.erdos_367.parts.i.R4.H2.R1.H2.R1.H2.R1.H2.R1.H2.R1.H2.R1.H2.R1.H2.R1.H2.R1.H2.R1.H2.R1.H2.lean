import OMAReductions.R_Erdos367_erdos_367_parts_i_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
This closed atomic reduction tree partitions the 506-module (~3.72 MB stripped)
proof of `Erdos367.erdos_367.parts.i` into 12 reductions and 13 leaf proofs,
each <= 450 KB and <= 260 local definitions per reduction.
(The `diag_bound` tactic / `Bound.lean` and all `set_option`, `attribute`,
`notation`, and disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

-- === MOD: OAI.NumberTheory.ABC.Cost.TailResult ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open Fintype (card)
open Real (log exp)
variable (σ : Scale)
private def thresh := σ.beta * σ.n / 2
private def labelCost := 1001 * σ.n * σ.B
private def adjust := 2 * σ.n + thresh σ * (-σ.lam * σ.B)
private def vertical := labelCost σ + (σ.n * σ.B + σ.n * (σ.cmask * σ.B))
private theorem common_rate :
    thresh σ * (-σ.lam * σ.B) = σ.n * (-(σ.S ^ 185) / 2) := by
  have hs := σ.S_pos
  unfold thresh Scale.beta Scale.lam Scale.B
  field_simp
private theorem rate_with_labels :
    labelCost σ + thresh σ * (-σ.kappa * σ.B) ≤ thresh σ * (-σ.lam * σ.B) := by
  have hs := σ.one_le_S
  have spos : 0 < σ.S := zero_lt_one.trans_le hs
  have left :
      labelCost σ + thresh σ * (-σ.kappa * σ.B) =
      σ.n * (1001 * σ.S ^ 200 - σ.S ^ 201 / 2) := by
    unfold labelCost thresh Scale.beta Scale.kappa Scale.B
    field_simp
    ring
  rw [left, common_rate]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have mono : σ.S ^ 185 ≤ σ.S ^ 200 := pow_le_pow_right₀ hs (by norm_num)
  linarith only [mono, pow_nonneg spos.le 200,
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg spos.le 200)]
private theorem net_rate :
    3 - σ.S ^ 185 / 2 + (1002 * σ.S ^ 160 + σ.S ^ 180) + σ.S ^ 25 ≤ -(σ.S ^ 180) := by
  have hs := σ.one_le_S
  have mono (i j : ℕ) (h : i ≤ j) : σ.S ^ i ≤ σ.S ^ j := pow_le_pow_right₀ hs h
  linarith only [mono 0 180 (by norm_num), mono 25 180 (by norm_num),
    mono 160 180 (by norm_num), mono 181 185 (by norm_num),
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg (zero_le_one.trans hs) 180)]
private theorem net :
    adjust σ + σ.scene.t * vertical σ + log 2 + σ.scene.g * (σ.n * σ.S ^ 5)
    ≤ -(σ.n * σ.S ^ 180) := by
  have short_side :
      σ.scene.t * vertical σ = σ.n * (1002 * σ.S ^ 160 + σ.S ^ 180) := by
    have hs := σ.S_pos
    change (1 / σ.S ^ 40) * vertical σ = _
    unfold vertical labelCost Scale.B Scale.cmask
    field_simp
    ring
  rw [adjust, common_rate, short_side, show σ.scene.g = σ.S ^ 20 from rfl]
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  linarith only [hn, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left (net_rate σ) (Nat.cast_nonneg σ.n)]
private theorem budget (x : ℝ) {b v : ℝ} (haspect : v ≤ σ.n * σ.S ^ 5 + b) :
    adjust σ + (x + b) + σ.scene.t * vertical σ + log 2 + (b + σ.scene.g * v) ≤
      dist σ.scene.L σ.scene.M * x + dist σ.scene.A σ.scene.T * b - σ.n * σ.S ^ 180 := by
  rw [σ.scene.dist_LM, σ.scene.dist_AT]
  linarith only [net σ, mul_le_mul_of_nonneg_left haspect (zero_le_one.trans σ.scene.gone)]
variable {σ} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
private abbrev stack :=
  tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
    r.Fminus r.Fplus
private theorem horizontal_rank [Fact OAI.ABC._milestoneProp_1] (hN : σ.N ≤ exp (labelCost σ)) :
    (hcut (stack d r)).rank ≤
      exp (adjust σ + (log (card d.DN) + log (card (Fin σ.n → r.B)))) := by
  have hlabels : card (Fin σ.N) * exp (thresh σ * (-σ.kappa * σ.B)) ≤
      exp (thresh σ * (-σ.lam * σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels σ)
  have hlam : -σ.lam * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
  have hkappa : -σ.kappa * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ((Fact.out (p := OAI.ABC._milestoneProp_1)) σ).le) σ.B_pos.le
  have hthresh : 2 * thresh σ ≤ σ.beta * σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail σ.beta d.minus d.plus
    (fun i j => Transport.red p (d.R i j)) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [stack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, Data.DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound
private theorem vertical_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (vcut (stack d r)).rank ≤ exp (vertical σ) := by
  unfold stack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus
private theorem aspect :
    log (card (Fin σ.n → r.V)) ≤ σ.n * σ.S ^ 5 + log (card (Fin σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)
theorem tailSpec [Fact OAI.ABC._milestoneProp_1] [Fact OAI.ABC._milestoneProp_4] : TailSpec := by
  intro K _ _ σ d p _ r R w n mid hw hn
  have ht : 0 ≤ σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg σ.S_pos.le _)
  have hN : σ.N ≤ exp (labelCost σ) := Real.le_exp_of_log_le ((Fact.out (p := OAI.ABC._milestoneProp_4)) σ)
  exact (R.cheap_rectangle σ.scene ht mid hw hn
    (horizontal_rank d r hN) (vertical_rank d r hN)).mono
    (budget σ _ (aspect d r))
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.RestoreDecoder ===
section
section
noncomputable section
open OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker
namespace OAI.NumberTheory.ABC.Cost.Restore
variable {F : Type} [Field F]
variable {n : ℕ} {B V H d : Type}
private lemma sum_left {I : Type} (s : Finset I) (A : I → Matrix V B F) (P : Matrix H d F) :
    (∑ i ∈ s, A i) ⊗ₖ P = ∑ i ∈ s, A i ⊗ₖ P :=
  map_sum ((kroneckerBilinear (R := F)).flip P) A s
private lemma split_tail (minus plus : Fin n → Matrix V B F) (β : ℝ) :
    piKronecker minus =
    (∑ J : Finset (Fin n) with (J.card : ℝ) ≤ β * n,
      piKronecker (J.piecewise (minus - plus) plus)) + tail β minus plus := by
  rw [add_comm]
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun J : Finset (Fin n) => β * n < J.card)
    (fun J => piKronecker (J.piecewise (minus - plus) plus))
  simp only [not_lt] at h
  refine Eq.trans ?_ h.symm
  simpa only [piKroneckerMulti_apply, sub_add_cancel] using
    piKroneckerMulti.map_add_univ (minus - plus) plus
variable [Fintype V] [Fintype H]
def Robust (β : ℝ)
    (D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F) (π : Matrix B V F)
    (plus : Fin n → Matrix V B F) (P Q : Matrix H d F) : Prop :=
  ∀ (g : Fin n → Matrix V B F) (J : Finset (Fin n)), (J.card : ℝ) ≤ β * n →
    (∀ j ∉ J, g j = plus j) →
    D * (piKronecker g ⊗ₖ P) = piKronecker (fun j => π * g j) ⊗ₖ Q
lemma decode_minus [DecidableEq B]
    {β : ℝ} (hβ : 0 ≤ β)
    {D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F} {π : Matrix B V F}
    {minus plus : Fin n → Matrix V B F} (hm : ∀ j, π * minus j = 1)
    (hp : ∀ j, π * plus j = 1) {P Q : Matrix H d F}
    (rob : Robust β D π plus P Q) :
    D * (piKronecker minus ⊗ₖ P) = (1 ⊗ₖ Q) + D * (tail β minus plus ⊗ₖ P) := by
  have he : ((∅ : Finset (Fin n)).card : ℝ) ≤ β * n := by
    simpa using mul_nonneg hβ (Nat.cast_nonneg n)
  rw [split_tail minus plus β, add_kronecker, Matrix.mul_add, add_left_inj, sum_left,
    Matrix.mul_sum]
  refine (Finset.sum_eq_single_of_mem ∅
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩) ?_).trans ?_
  · intro J hJ hne
    rw [rob _ J (Finset.mem_filter.1 hJ).2
      (fun _ hj => Finset.piecewise_eq_of_notMem _ _ _ hj)]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [piKronecker_eq_zero _ (i := j), zero_kronecker]
    rw [Finset.piecewise_eq_of_mem _ _ _ hj, Pi.sub_apply, Matrix.mul_sub, hm, hp, sub_self]
  · rw [Finset.piecewise_empty, rob _ ∅ he (fun _ _ => rfl), funext hp, piKronecker_one]
variable {β : ℝ} {π : Matrix B V F}
lemma Robust.zero (D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F)
    (plus : Fin n → Matrix V B F) :
    Robust β D π plus (0 : Matrix H d F) 0 := by
  intro g J _ _
  rw [kronecker_zero, Matrix.mul_zero, kronecker_zero]
lemma restoring_decoder [Fintype B] [Fintype d] [DecidableEq d]
    {I J C : Type} {S : I → J → Matrix H d F} {first : J}
    {g : I → Fin n → C → Matrix V B F}
    (h : Decoder.HasDecode β S first π g)
    (target : I) (δ : Fin n → C) :
    ∃ D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F,
      (∀ i j, Robust β D π (fun k => g i k (δ k)) (S i first - S i j) 0) ∧
      Robust β D π (fun k => g target k (δ k)) (S target first) (S target first) := by
  classical
  obtain ⟨dec, hd⟩ := h target δ
  have hma (A : Matrix ((Fin n → B) × H) ((Fin n → B) × d) F)
      (B' : Matrix ((Fin n → B) × d) ((Fin n → V) × H) F)
      (C : Matrix ((Fin n → V) × H) ((Fin n → B) × d) F) :
      (A * B') * C = A * (B' * C) := by
    ext x y
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  refine ⟨(1 ⊗ₖ S target first) * dec, ?_, ?_⟩
  · intro i j P E hE hP
    exact (hma (1 ⊗ₖ S target first) dec (piKronecker P ⊗ₖ (S i first - S i j))).trans (by
      rw [(hd i P E hE hP).1 j, Matrix.mul_zero, kronecker_zero])
  · intro P E hE hP
    exact (hma (1 ⊗ₖ S target first) dec (piKronecker P ⊗ₖ S target first)).trans (by
      rw [(hd target P E hE hP).2 rfl, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one])
end OAI.NumberTheory.ABC.Cost.Restore
end

-- === MOD: OAI.NumberTheory.ABC.Cost.RestoreRoute ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.Transcendence.Tensor
open Matrix
open scoped Kronecker Classical
abbrev quad {S : Type} (A L M T : S) (α X Y δ : Type) : Layout S (α × X × Y × δ) :=
  (Layout.atom A α).prod ((Layout.atom L X).prod ((Layout.atom M Y).prod (.atom T δ)))
variable {F : Type} [CommSemiring F]
  {I J X Y α δ B V H d : Type} [Fintype V] [Fintype H]
  (m : X → α) (l : Y → δ)
  (U : B × X × (I × Y) × V → F)
  (P : I → J → Matrix H d F)
  (D : δ → Matrix (B × H) (V × H) F)
def route : ((α × X × (I × J × Y × d) × δ) × H) × B × B → F :=
  fun (((a, x, (i, j, y, k), e), r), p, q) =>
    if a = m x ∧ e = l y then
      (D e * ((of fun v p => U (p, x, (i, y), v)) ⊗ₖ P i j)) (q, r) (p, k)
    else 0
variable {S : Type} (A L M T : S)
lemma route_res [Finite B] [Finite X] [Finite I] [Finite Y] [Finite α] [Finite δ] :
    ((((quad A L M T B X (I × Y) V).prod (.wire A L α)).prod
      (.wire M T δ)).prod (.wire M T H)).Res
      (tmul (tmul (tmul U (wire α F)) (wire δ F)) (wire H F))
      (((quad A L M T α X (I × J × Y × d) δ).prod (.atom T H)).prod
        (.wire A T B))
      (route m l U P D) := by
  let Aux := ((((quad A L M T α X (I × J × Y × d) δ).prod (.atom T H)).prod
    (.wire A T B)).prod ((Layout.atom T (V × H)).prod (.atom M H)))
  let pull : ((((α × X × (I × J × Y × d) × δ) × H) × B × B) × (V × H) × H) → _ :=
    fun ((((a, x, (i, _, y, _), e), _), p, _), (v, t), u) =>
      ((((p, x, (i, y), v), (a, m x)), (l y, e)), (u, t))
  have hpull : Aux.Local
      ((((quad A L M T B X (I × Y) V).prod (.wire A L α)).prod
        (.wire M T δ)).prod (.wire M T H)) pull := by
    rintro s _ _ ⟨⟨⟨⟨ha, hx, hy, he⟩, _⟩, hp, _⟩, hvt, hu⟩
    exact ⟨⟨⟨⟨hp, hx, fun h => congrArg (fun z => (z.1, z.2.2.1)) (hy h),
        fun h => congrArg (fun z : V × H => z.1) (hvt h)⟩, ha, fun h => congrArg m (hx h)⟩,
      fun h => congrArg (fun z => l z.2.2.1) (hy h), he⟩,
      hu, fun h => congrArg (fun z : V × H => z.2) (hvt h)⟩
  have decode : Aux.At T
      (fun z => D z.1.1.1.2.2.2 (z.1.2.2, z.1.1.2) z.2.1) := by
    rintro _ _ ⟨⟨⟨⟨_, _, _, he⟩, hr⟩, _, hq⟩, hvt, _⟩
    dsimp only
    rw [he rfl, hr rfl, hq rfl, hvt rfl]
  have probe : Aux.At M
      (fun z => let w := z.1.1.1.2.2.1; P w.1 w.2.1 z.2.2 w.2.2.2) := by
    rintro _ _ ⟨⟨⟨⟨_, _, hy, _⟩, _⟩, _⟩, _, hu⟩
    dsimp only
    rw [hy rfl, hu rfl]
  refine Eq.mp (congrArg _ ?_)
    (Layout.res_pull_contract _ hpull (decode.pure.mul probe.pure))
  funext ⟨⟨⟨a, x, ⟨i, j, y, k⟩, e⟩, r⟩, p, q⟩
  rw [Fintype.sum_prod_type]
  simp only [pull, tmul_apply, wire, route]
  by_cases ha : a = m x
  · by_cases he : l y = e
    · rw [if_pos ⟨ha, he.symm⟩, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun vt _ => ?_
      rw [Finset.sum_eq_single_of_mem vt.2 (Finset.mem_univ _)
        (by intro u _ hne; rw [if_neg hne, mul_zero, zero_mul])]
      rw [if_pos ha, if_pos he, if_pos rfl, mul_one, mul_one, mul_one]
      exact mul_left_comm _ _ _
    · simp [he, Ne.symm he]
  · simp [ha]
end OAI.NumberTheory.ABC.Cost.Restore
end

-- === MOD: OAI.NumberTheory.ABC.Cost.RestoreTest ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker Classical
variable {F : Type} [Field F] {n : ℕ}
variable {I J X α δ B V H d : Type}
def IsStack (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F)
    (P : I → J → Matrix H d F) (U : ((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ)) × H → F) : Prop :=
  ∀ a x i j y k e r, U ((a, x, (i, j, y, k), e), r) =
    if a = m ∘ x ∧ e = l ∘ y then
      (∏ t, R i t (y t) (x t)) * P i j r k
    else 0
lemma IsStack.zero (m : X → α) (l : X → δ) (R : I → Fin n → Matrix X X F) :
    IsStack m l R (fun _ (_ : J) => (0 : Matrix H d F)) 0 := by
  simp [IsStack]
def feed (f : α → Matrix V B F) (z : ((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ)) × H) (p : (Fin n → B)) (v : (Fin n → V)) : F :=
  piKronecker (f ∘ z.1.1) v p
def readKernel (D : ((Fin n → δ) → Matrix ((Fin n → B) × H) ((Fin n → V) × H) F)) (z : ((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ)) × H) (q : (Fin n → B)) (v : (Fin n → V)) (r : H) : F :=
  D z.1.2.2.2 (q, z.2) (v, r)
variable [Fintype V] [Fintype H] [DecidableEq B]
variable {m : X → α} {l : X → δ} {R : I → Fin n → Matrix X X F}
  {P Q : I → J → Matrix H d F}
  {f : α → Matrix V B F} {g : I → Fin n → δ → Matrix V B F}
  {β : ℝ} {π : Matrix B V F}
  {D : (Fin n → δ) → Matrix ((Fin n → B) × H) ((Fin n → V) × H) F}
lemma test_error {U U' : ((Fin n → α) × (Fin n → X) × ((I × J × (Fin n → X) × d)) × (Fin n → δ)) × H → F} (hU : IsStack m l R P U) (hU' : IsStack m l R Q U')
    (hβ : 0 ≤ β) (hf : ∀ a, π * f a = 1) (hg : ∀ i t c, π * g i t c = 1)
    (hd : ∀ e i j, Robust β (D e) π (fun t => g i t (e t)) (P i j) (Q i j)) :
    act (feed f) (readKernel D) U - tmul U' (wire ((Fin n → B)) F) =
      route (fun x => m ∘ x) (fun y => l ∘ y) (tailTensor β m l R f g) P D := by
  funext ⟨⟨⟨a, x, ⟨i, j, y, k⟩, e⟩, r⟩, p, q⟩
  simp only [Pi.sub_apply, act, feed, readKernel, tmul_apply, route, wire, hU _ _ _ _ _ _ _ _,
    hU' _ _ _ _ _ _ _ _]
  by_cases h : a = m ∘ x ∧ e = l ∘ y
  · simp only [if_pos h]
    let c := ∏ t, R i t (y t) (x t)
    have slice : (of fun v p => tailTensor β m l R f g (p, x, (i, y), v)) =
        c • tail β (f ∘ a) (fun t => g i t (e t)) := by
      rw [h.1, h.2]
      rfl
    rw [slice, smul_kronecker, Matrix.mul_smul, Matrix.smul_apply,
      eq_sub_of_add_eq' (decode_minus (minus := f ∘ a) hβ
        (fun _ => hf _) (fun _ => hg ..) (hd e i j)).symm]
    rw [smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      mul_sub, Finset.mul_sum]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => ?_) ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [mul_left_comm c, kroneckerMap_apply, mul_left_comm c]
    · rw [kroneckerMap_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · rw [if_pos hpq, if_pos hpq.symm, mul_one, one_mul]
      · rw [if_neg hpq, if_neg (Ne.symm hpq), mul_zero, zero_mul, mul_zero]
  · simp [if_neg h]
end OAI.NumberTheory.ABC.Cost.Restore
end

-- === MOD: OAI.NumberTheory.ABC.Cost.RestoreResult ===
section
namespace OAI.NumberTheory.ABC.Cost
open Restore NumberField OAI.NumberTheory.Transcendence.Tensor
section
variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
  {p : ℕ} [Fact p.Prime] (r : d.Residue p)
private lemma isStack (z : d.Blocks) :
    IsStack d.minus d.plus (fun i t => Transport.red p (d.R i t))
      (fun i j => (z i j).map r.red) (r.red ∘ d.stack z) := by
  intro a x i j y k e h
  rw [d.map_stack_apply]
  split_ifs <;> rfl
private lemma cheap_error (h : TailSpec) (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n)
    {P Q : Fin σ.N → d.Alt → Matrix d.Row d.Col (ZMod p)}
    {U U' : d.X → ZMod p}
    (hU : IsStack d.minus d.plus (fun i t => Transport.red p (d.R i t)) P U)
    (hU' : IsStack d.minus d.plus (fun i t => Transport.red p (d.R i t)) Q U')
    (D : d.PlusN → Matrix ((Fin σ.n → r.B) × d.Row) ((Fin σ.n → r.V) × d.Row) (ZMod p))
    (hd : ∀ e i j, Robust σ.beta (D e) r.π (fun t => r.Fplus i t (e t)) (P i j) (Q i j)) :
    R.Cheap (d.layout.prod (.wire σ.scene.A σ.scene.T (Fin σ.n → r.B)))
      (act (feed r.Fminus) (readKernel D) U - tmul U' (wire (Fin σ.n → r.B) (ZMod p)))
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180) := by
  have hβ : 0 ≤ σ.beta := by unfold Scale.beta; positivity
  rw [test_error hU hU' hβ r.proj_minus r.proj_plus hd]
  have ht := h d r R mid hw hn
  have ht1 := R.tmul' ht (R.wire σ.scene.A σ.scene.L d.MinusN)
  have ht2 := R.tmul' ht1 (R.wire σ.scene.M σ.scene.T d.PlusN)
  have ht3 := R.tmul' ht2 (R.wire σ.scene.M σ.scene.T d.Row)
  refine R.mono' (R.res' ht3 (route_res ..)) ?_
  simp only [Nat.card_eq_fintype_card, Data.P]
  exact le_of_eq (by abel)
end
theorem testSpec (h : TailSpec) : TestSpec := by
  intro K _ _ σ d p _ r R w n mid hw hn target
  choose D hD using restoring_decoder r.decode target
  refine ⟨feed r.Fminus, readKernel D, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    funext p v
    unfold feed
    rw [hxy.1.1 rfl]
  · intro x y hxy
    funext q v u
    unfold readKernel
    rw [hxy.1.2.2.2 rfl, hxy.2 rfl]
  · have z : tmul (0 : d.X → ZMod p) (wire (Fin σ.n → r.B) (ZMod p)) = 0 := by
      funext x
      simp
    rw [← sub_zero (act _ _ _), ← z]
    refine cheap_error d r h R mid hw hn (isStack d r (d.old target.val))
      (IsStack.zero _ _ _) D ?_
    intro e i j
    unfold Data.old
    split
    · rw [Matrix.map_sub (hf := r.red.map_sub)]
      exact (hD e).1 i j
    · rw [Matrix.map_zero (h := r.red.map_zero)]
      exact Robust.zero _ _
  · have hc := isStack d r (d.spike target (d.probe target d.first))
    refine cheap_error d r h R mid hw hn hc hc D ?_
    intro e i j
    unfold Data.spike
    split
    · next h => rw [h.1]; exact (hD e).2
    · rw [Matrix.map_zero (h := r.red.map_zero)]
      exact Robust.zero _ _
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.FocusPlay ===
section
namespace OAI.NumberTheory.ABC.Cost.Focus
open OAI.NumberTheory.Transcendence.Tensor
variable {S X B K : Type} {n : ℕ}
abbrev Output (n : ℕ) (X B : Type) :=
  FocusIdx (n + 1) X × B × B
abbrev scene (L : Layout S X) (M A T : S) (n : ℕ) (B : Type) :=
  (focal L M A T (n + 1)).prod (Layout.wire A T B)
noncomputable section
variable [CommRing K]
def word (U C : X → K) (k i : Fin (n + 1)) :=
  if i = k then C else U
def rest (U C : X → K) (k j : Fin (n + 1)) (x : Fin (n + 1) → X) : K :=
  ∏ i, word U C k (j.succAbove i) (x (j.succAbove i))
lemma markedTensor_split (U C : X → K) (k j : Fin (n + 1)) (x : Fin (n + 1) → X) :
    markedTensor (n + 1) U C (k, x) = word U C k j (x j) * rest U C k j x :=
  Fin.prod_univ_succAbove (fun i => word U C k i (x i)) j
lemma rest_hit (U C : X → K) (j : Fin (n + 1)) (x : Fin (n + 1) → X) :
    rest U C j j x = tpow U n (x ∘ j.succAbove) := by
  simp [rest, word, Fin.succAbove_ne]
def relabel [NeZero n] (j : Fin (n + 1)) : Fin (n + 1) → Fin n :=
  j.insertNth 0 id
lemma rest_miss [NeZero n] (U C : X → K) (k j : Fin (n + 1))
    (x : Fin (n + 1) → X) (h : k ≠ j) :
    rest U C k j x = markedTensor n U C (relabel j k, x ∘ j.succAbove) := by
  cases k using j.succAboveCases
  · exact (h rfl).elim
  · simp [rest, word, markedTensor, relabel]
section
variable (U C : X → K) (test : (X → K) → X × B × B → K)
def actual : Output n X B → K
  | (((k, x), a, t), bb) =>
    if a = t then test (word U C k a) (x a, bb) * rest U C k a x else 0
def term (j : Fin (n + 1)) (hit : Bool) (bad : X × B × B → K) :
    Output n X B → K
  | (((k, x), a, t), bb) =>
    if a = j ∧ t = j ∧ decide (k = j) = hit then
      bad (x j, bb) * rest U C k j x
    else 0
def flaw (p : Fin (n + 1) × Bool) : Output n X B → K :=
  term U C p.1 p.2
    (if p.2 then test C - tmul C (wire B K) else test U)
lemma sum_flaw :
    (∑ p : Fin (n + 1) × Bool, flaw U C test p) =
      actual U C test - tmul (focus (n + 1) U C) (wire B K) := by
  funext ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
  rw [Finset.sum_apply, Fintype.sum_eq_single (a, decide (k = a))]
  · simp only [flaw, term, Pi.sub_apply, actual, tmul_apply, focus]
    rcases eq_or_ne k a with rfl | h
    · rw [markedTensor_split U C k k]
      by_cases h : t = k
      · simp [word, h]
        rw [sub_mul, mul_right_comm _ (wire B K bb)]
      · simp [h, Ne.symm h]
    · simp [h, Ne.symm h, word, eq_comm]
  · rintro ⟨j, hit⟩ ne
    simp only [flaw, term]
    refine if_neg ?_
    rintro ⟨rfl, _, eq⟩
    exact ne (Prod.ext rfl eq.symm)
end
section
variable (L : Layout S X) (M A T : S)
def mask (j : Fin (n + 1)) (hit : Bool) : Output n X B → K
  | (((k, _), a, t), _) =>
    (if a = j then 1 else 0) *
    (if t = j then 1 else 0) *
    (if decide (k = j) = hit then 1 else 0)
lemma mask_pure (j : Fin (n + 1)) (hit : Bool) :
    (scene L M A T n B).Pure (mask (K := K) j hit) := by
  let layout := scene L M A T n B
  have hA : layout.At A (fun y => if y.1.2.1 = j then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.2.1 rfl]
  have hT : layout.At T (fun y => if y.1.2.2 = j then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.2.2 rfl]
  have hM : layout.At M
      (fun y => if decide (y.1.1.1 = j) = hit then 1 else (0 : K)) :=
    fun y z h => by dsimp only; rw [h.1.1.1 rfl]
  exact (hA.pure.mul hT.pure).mul hM.pure
variable [Finite X] [Finite B]
variable (U C : X → K)
lemma res_term
    (j : Fin (n + 1)) (hit : Bool) (bad : X × B × B → K)
    {Z : Type} [Finite Z] {N : Layout S Z} {r : Z → K}
    (readout : Fin (n + 1) × (Fin (n + 1) → X) → Z)
    (hl : (wave L M (n + 1)).Local N readout)
    (hr : ∀ k x, decide (k = j) = hit → rest U C k j x = r (readout (k, x))) :
    ((L.prod (Layout.wire A T B)).prod N).Res (tmul bad r)
      (scene L M A T n B) (term U C j hit bad) := by
  let f : Output n X B → (X × B × B) × Z :=
    fun (((k, x), _, _), bb) => ((x j, bb), readout (k, x))
  have loc : (scene L M A T n B).Local ((L.prod (Layout.wire A T B)).prod N) f :=
    fun s _ _ h => ⟨⟨h.1.1.2 j, h.2⟩, hl s h.1.1⟩
  have eq : term U C j hit bad = fun y => tmul bad r (f y) * mask j hit y := by
    funext ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
    by_cases h : decide (k = j) = hit
    · by_cases ht : t = j <;> simp [term, f, mask, h, hr k x h, ht]
    · simp [term, mask, h]
  rw [eq]
  exact Layout.res_pull_mul _ loc (mask_pure ..)
variable (test : (X → K) → X × B × B → K)
lemma res_hit (j : Fin (n + 1)) :
    ((L.prod (Layout.wire A T B)).prod (L.pow n)).Res
      (tmul (test C - tmul C (wire B K)) (tpow U n))
      (scene L M A T n B) (flaw U C test (j, true)) := by
  apply res_term L M A T U C j true _ (fun z => z.2 ∘ j.succAbove)
  · exact fun s _ _ h i => h.2 _
  · intro k x e; have := of_decide_eq_true e
    subst k
    exact rest_hit ..
lemma res_miss [NeZero n] (j : Fin (n + 1)) :
    ((L.prod (Layout.wire A T B)).prod (wave L M n)).Res
      (tmul (test U) (markedTensor n U C))
      (scene L M A T n B) (flaw U C test (j, false)) := by
  apply res_term L M A T U C j false _
    (fun z => (relabel j z.1, z.2 ∘ j.succAbove))
  · intro s y z h
    exact ⟨fun e => congrArg (relabel j) (h.1 e), fun _ => h.2 _⟩
  · exact fun k x e => rest_miss U C k j x (of_decide_eq_false e)
end
section
variable {H V : Type}
def replace (x : Fin (n + 1) → X × H) (t : Fin (n + 1)) (h : H)
    (i : Fin (n + 1)) : X × H :=
  ((x i).1, if i = t then h else (x i).2)
lemma replace_local {D : Layout S X} {T : S}
    {x x' : Fin (n + 1) → X × H} {t t' : Fin (n + 1)} {h h' : H} {s : S}
    (hx : ((D.prod (Layout.atom T H)).pow (n + 1)).rel s x x')
    (ht : s = T → t = t') (hh : s = T → h = h') :
    ((D.prod (Layout.atom T H)).pow (n + 1)).rel s (replace x t h) (replace x' t' h') := by
  intro i
  refine ⟨(hx i).1, fun e => ?_⟩
  simp only [replace, ht e, hh e, (hx i).2 e]
lemma rest_replace (U C : X × H → K) (k j : Fin (n + 1))
    (x : Fin (n + 1) → X × H) (h : H) :
    rest U C k j (replace x j h) = rest U C k j x := by
  simp [rest, replace, Fin.succAbove_ne]
variable (f : X × H → B → V → K) (g : X × H → B → V → H → K)
def feed :
    Output n (X × H) B × ((V × V) × H) →
      FocusIdx (n + 1) (X × H) × V × V
  | ((((k, x), a, t), _), (vv, h)) => (((k, replace x t h), a, t), vv)
def factorA : Output n (X × H) B × ((V × V) × H) → K
  | ((((_, x), a, _), bb), (vv, _)) => f (x a) bb.1 vv.1
def factorT : Output n (X × H) B × ((V × V) × H) → K
  | ((((_, x), _, t), bb), (vv, h)) => g (x t) bb.2 vv.2 h
variable {L : Layout S (X × H)} {A M T : S}
def jointly (L : Layout S (X × H)) (M A T : S) (n : ℕ) (B V : Type) :=
  (scene L M A T n B).prod ((Layout.wire A T V).prod (Layout.atom T H))
lemma feed_local (D : Layout S X) :
    let L := D.prod (Layout.atom T H)
    (jointly L M A T n B V).Local (scene L M A T n V) feed := by
  intro L s z z' hz
  have hc := hz.1.1.1
  have hp := hz.1.1.2
  exact ⟨⟨⟨hc.1, replace_local hc.2 hp.2 hz.2.2⟩, hp⟩, hz.2.1⟩
omit [CommRing K] in
lemma factorA_at (hf : L.At A f) :
    (jointly L M A T n B V).At A (factorA f) := by
  rintro ⟨⟨⟨⟨k, x⟩, a, t⟩, bb⟩, vv, h⟩ ⟨⟨⟨⟨k', x'⟩, a', t'⟩, bb'⟩, vv', h'⟩ hz
  have ef : f (x a) = f (x' a') := by
    have ea : a = a' := hz.1.1.2.1 rfl
    rw [ea]
    exact hf _ _ (hz.1.1.1.2 _)
  simp only [factorA]
  exact congr (congr ef (hz.1.2.1 rfl)) (hz.2.1.1 rfl)
omit [CommRing K] in
lemma factorT_at (hg : L.At T g) :
    (jointly L M A T n B V).At T (factorT g) := by
  rintro ⟨⟨⟨⟨k, x⟩, a, t⟩, bb⟩, vv, h⟩ ⟨⟨⟨⟨k', x'⟩, a', t'⟩, bb'⟩, vv', h'⟩ hz
  have eg : g (x t) = g (x' t') := by
    have et : t = t' := hz.1.1.2.2 rfl
    rw [et]
    exact hg _ _ (hz.1.1.1.2 _)
  simp only [factorT]
  exact congr (congr (congr eg (hz.1.2.2 rfl)) (hz.2.1.2 rfl)) (hz.2.2 rfl)
variable [Fintype V] [Fintype H]
lemma actual_eq (U C : X × H → K) (y : Output n (X × H) B) :
    actual U C (act f g) y =
      ∑ z, tmul (tmul (markedTensor (n + 1) U C) (wire (Fin (n + 1)) K)) (wire V K) (feed (y, z)) *
        (factorA f (y, z) * factorT g (y, z)) := by
  rcases y with ⟨⟨⟨k, x⟩, a, t⟩, bb⟩
  simp only [actual, Fintype.sum_prod_type, tmul_apply, feed, wire, factorA, factorT]
  rcases eq_or_ne a t with rfl | ne
  · simp [act, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_eq_single v]
    · rw [if_pos rfl, markedTensor_split U C k a, rest_replace]
      simp only [replace, ↓reduceIte]
      ac_rfl
    · exact fun _ ne => if_neg (Ne.symm ne)
  · simp [ne]
lemma res_actual [Finite X]
    (shape : ∃ D : Layout S X, L = D.prod (Layout.atom T H))
    (hf : L.At A f) (hg : L.At T g)
    (U C : X × H → K) :
    (scene L M A T n V).Res
      (tmul (tmul (markedTensor (n + 1) U C) (wire (Fin (n + 1)) K)) (wire V K))
      (scene L M A T n B) (actual U C (act f g)) := by
  obtain ⟨D, rfl⟩ := shape
  rw [funext (actual_eq f g U C)]
  exact Layout.res_pull_contract _ (feed_local D)
    ((factorA_at f hf).pure.mul (factorT_at g hg).pure)
end
end
end OAI.NumberTheory.ABC.Cost.Focus
end

-- === MOD: OAI.NumberTheory.ABC.Cost.FocusLower ===
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
noncomputable section
namespace Focus
variable {K X : Type} [Field K] {n : ℕ} {A M T : Plane}
  {L : Layout Plane X}
def block (U C : X → K) (j : Fin n) (y : FocusIdx n X) : K :=
  if y.1.1 = j then focus n U C y else 0
lemma blocks (U C : X → K) :
    focus n U C = ∑ j, block U C j := by
  funext y
  simp [Finset.sum_apply, block]
lemma block_ne {U C : X → K} {j : Fin n} {y : FocusIdx n X}
    (h : block U C j y ≠ 0) :
    y.1.1 = j ∧ y.2.1 = j ∧ y.2.2 = j := by
  rw [block, focus] at h
  split at h
  · rename_i e; subst j
    split at h
    · exact ⟨rfl, by assumption⟩
    · exact (h rfl).elim
  · exact (h rfl).elim
lemma isBlock (U C : X → K) :
    IsBlock {A, M, T} (focal L M A T n) (block U C) := by
  intro a ha i j y z hyz hy hz
  rcases block_ne hy with ⟨my, ay, ty⟩
  rcases block_ne hz with ⟨mz, az, tz⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · rw [← ay, ← az]; exact hyz.2.1 rfl
  · rw [← my, ← mz]; exact hyz.1.1 rfl
  · rw [← ty, ← tz]; exact hyz.2.2 rfl
def atTag (j : Fin (n + 1)) (z : (Fin n → X) × X) : FocusIdx (n + 1) X :=
  ((j, j.insertNth z.2 z.1), j, j)
lemma atTag_local (j : Fin (n + 1)) :
    ((L.pow n).prod L).Local (focal L M A T (n + 1)) (atTag j) := by
  intro a z z' h
  refine ⟨⟨fun _ => rfl, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  intro i
  cases i using j.succAboveCases
  · simpa only [atTag, Fin.insertNth_apply_same] using h.2
  · rename_i t
    simpa only [atTag, Fin.insertNth_apply_succAbove] using h.1 t
lemma atTag_get (U C : X → K) (j : Fin (n + 1)) (z : (Fin n → X) × X) :
    tmul (tpow U n) C z = block U C j (atTag j z) := by
  simp only [tmul_apply, block, atTag, focus, ↓reduceIte, and_self, markedTensor]
  rw [Fin.prod_univ_succAbove _ j]
  simp [Fin.succAbove_ne, mul_comm]
end Focus
open Focus
theorem focus_lower
    {K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
    (P : PlanePrice v)
    {A M T : Plane} {s : Finset Plane} (hb : Bonus s {A, M, T})
    (n : ℕ) {L : Layout Plane X} (hs : (focal L M A T (n + 1)).supp ⊆ s)
    {U C : X → K} {u c : ℝ} (hu : P.val L U = ↑u) (hc : (↑c : WithBot ℝ) ≤ P.val L C) :
    ((n * u + c + Flat.width {A, M, T} * Real.log (n + 1) : ℝ) : WithBot ℝ) ≤
      P.val (focal L M A T (n + 1)) (focus (n + 1) U C) := by
  have gain (j : Fin (n + 1)) :
      ((n * u + c : ℝ) : WithBot ℝ) ≤
        P.val (focal L M A T (n + 1)) (block U C j) := by
    apply le_trans _ (P.val_le_of_pull (atTag_local j) (atTag_get U C j))
    rw [P.val_tmul, P.val_tpow, hu, WithBot.coe_add, ← nsmul_eq_mul, WithBot.coe_nsmul]
    exact add_le_add le_rfl hc
  rw [blocks]
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hb P hs (isBlock U C) gain
end
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.FocusResult ===
section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
namespace Focus
variable {k : Type} [Field k]
variable {R : UpperPrice k} {n : ℕ} {s : Finset Plane} {A M T : Plane} {u fee err : ℝ}
lemma error [NeZero n]
    {X B : Type} [Finite X] [Finite B]
    {L : Layout Plane X} {U C : X → k}
    {test : (X → k) → X × B × B → k}
    (hs : s.Nonempty) (hsupp : (scene L M A T n B).supp ⊆ s)
    (hu : R.Cheap L U u) (hf : 0 ≤ fee)
    (hn : R.Cheap (wave L M n) (markedTensor n U C) (n * u + fee))
    (ha : R.Cheap (L.prod (Layout.wire A T B)) (test U) err)
    (hb : R.Cheap (L.prod (Layout.wire A T B))
      (test C - tmul C (wire B k)) err) :
    R.Cheap (scene L M A T n B)
      (actual U C test - tmul (focus (n + 1) U C) (wire B k))
      ((n * u + fee) + (err + Flat.width s * (Real.log (n + 1) + Real.log 2))) := by
  have terms (p : Fin (n + 1) × Bool) :
      R.Cheap (scene L M A T n B) (flaw U C test p) ((n * u + fee) + err) := by
    rw [add_comm _ err]
    rcases p with ⟨j, _ | _⟩
    · exact (ha.tmul hn).res (res_miss ..)
    · have power := (hu.tpow n).mono (le_add_of_nonneg_right hf)
      exact (hb.tmul power).res (res_hit ..)
  have allTerms := R.sum hs hsupp terms
  rw [sum_flaw, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by norm_num)] at allTerms
  rwa [← add_assoc]
lemma upper [NeZero n]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Fintype V]
    {L : Layout Plane (X × H)} {U C : X × H → k}
    (hs : s.Nonempty) (hsupp : (scene L M A T n B).supp ⊆ s)
    (shape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H))
    (hu : R.Cheap L U u) (hfee : 0 ≤ fee)
    (hn : R.Cheap (wave L M n) (markedTensor n U C) (n * u + fee))
    (hn' : R.Cheap (wave L M (n + 1)) (markedTensor (n + 1) U C) (((n + 1 : ℕ) : ℝ) * u + fee))
    (htest : HasTest R A T B V L U C err) :
    R.Cheap (scene L M A T n B)
      (tmul (focus (n + 1) U C) (wire B k))
      ((n * u + fee) + max
        (u + dist A T * Real.log (n + 1) + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log (n + 1) + Real.log 2)) +
        Flat.width s * Real.log 2) := by
  obtain ⟨f, g, hf, hg, huErr, hcErr⟩ := htest
  have tags := R.wire A T (Fin (n + 1))
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at tags
  have hactual := ((hn'.tmul tags).tmul (R.wire A T V)).res
    (res_actual f g shape hf hg U C)
  have reorg (x y : ℝ) :
      ((n + 1 : ℕ) : ℝ) * u + fee + x + y = (n * u + fee) + (u + x + y) := by
    push_cast; ring
  rw [reorg] at hactual
  have herror := error hs hsupp hu hfee hn huErr hcErr
  have both := hactual.sub herror hs hsupp
  rwa [sub_sub_cancel, ← add_max] at both
end Focus
theorem activation : Activation := by
  intro K k _ _ _ X H B V _ _ _ _ _ A M T s m L U C P R red u c fee err w d
    hm hA hM hT hbonus hshape hL hU hC hfee hMarked hRec hw hd htest
  obtain (_ | n) := m
  · omega
  have : NeZero n := ⟨by omega⟩
  have hs : s.Nonempty := ⟨_, hA⟩
  have hfocus := focal_supp (n + 1) hL hM hA hT
  have hsupp : (Focus.scene L M A T n B).supp ⊆ s :=
    (Layout.supp_prod ..).trans (Set.union_subset hfocus (FocusIdx.wire_supp hA hT))
  have coupons (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ n + 1) :
      R.Cheap (wave L M i) (markedTensor i (red ∘ U) (red ∘ C)) (i * u + fee) := by
    rw [← markedTensor_map]
    apply hRec.reduce
    rw [markedTensor_map]
    exact hMarked i hi hi'
  have upper := Focus.upper hs hsupp hshape (hRec.reduce hU.le) hfee
    (coupons n (by omega) (by omega))
    (coupons (n + 1) (by omega) le_rfl) htest
  rw [← focus_map] at upper
  have back := hRec.recover upper hs hfocus hA hT hw hd
  rw [focus_map] at back
  have lower := focus_lower P.toPrice hbonus n hfocus hU hC
  have both := (add_le_add lower le_rfl).trans back
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at both
  rw [Nat.cast_add, Nat.cast_one]
  linear_combination both
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.Main ===
section
namespace OAI.NumberTheory.ABC.Cost
theorem prices [Fact OAI.ABC._milestoneProp_12] (K : Type) [Field K] [NumberField K] :
    ∃ H : ExtendedRiemannHypothesis.ColdPrice K, HeightPrice.Menu H ∧ Recovery H := by
  obtain ⟨H, menu, pf⟩ := (Fact.out (p := OAI.ABC._milestoneProp_12)) K
  exact ⟨H, menu, recovery_of_productFormulaAt H pf⟩
theorem price_jump [Fact OAI.ABC._milestoneProp_1] [Fact OAI.ABC._milestoneProp_4] : PriceJump :=
  price_jump_of boundSpec markedBound (testSpec tailSpec) activation
theorem no_transport [Fact OAI.ABC._milestoneProp_1] [Fact OAI.ABC._milestoneProp_4] [Fact OAI.ABC._milestoneProp_12] : NoTransport :=
  noTransport_of prices boundSpec price_jump
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.FiniteObstruction ===
section
namespace OAI.NumberTheory.ABC
theorem finite_obstruction [Fact OAI.ABC._milestoneProp_1] [Fact OAI.ABC._milestoneProp_3] [Fact OAI.ABC._milestoneProp_4] [Fact OAI.ABC._milestoneProp_12] : FiniteObstruction :=
  (Fact.out (p := OAI.ABC._milestoneProp_3)) Cost.no_transport
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.ABC.Main ===
section
section
namespace OAI.NumberTheory.ABC
open Rational.Probes (radical_pos)
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log
theorem abc.variants.lt_constant_mul [Fact OAI.ABC._milestoneProp_1] [Fact OAI.ABC._milestoneProp_2] [Fact OAI.ABC._milestoneProp_3] [Fact OAI.ABC._milestoneProp_4] [Fact OAI.ABC._milestoneProp_12] (ε : ℝ) (hε : 0 < ε) : ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε) := by
  obtain ⟨K, _, bound⟩ := (Fact.out (p := OAI.ABC._milestoneProp_2)) finite_obstruction ε hε
  refine ⟨K + 1, ?_⟩
  intro a b c ha hb hc hp hs
  have hac : Nat.Coprime a c := hp (by simp) (by simp) (by omega)
  rw [← hs, Nat.coprime_self_add_right] at hac
  have hR : 0 < (radical (a * b * c) : ℝ) := Nat.cast_pos.mpr (radical_pos _)
  exact lt_of_le_of_lt (bound a b c ha hb hc hs hac)
    (mul_lt_mul_of_pos_right (lt_add_one K) (Real.rpow_pos_of_pos hR _))
theorem abc [Fact OAI.ABC._milestoneProp_1] [Fact OAI.ABC._milestoneProp_2] [Fact OAI.ABC._milestoneProp_3] [Fact OAI.ABC._milestoneProp_4] [Fact OAI.ABC._milestoneProp_12] (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite := by
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨K, bound⟩ := abc.variants.lt_constant_mul (ε / 2) hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (K * (K ^ (ε / 2)⁻¹) ^ (1 + ε / 2))
  refine (Set.finite_Iic (N, N, N)).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, hs, he⟩
  let R : ℝ := radical (a * b * c)
  have hR : 0 < R := Nat.cast_pos.mpr (radical_pos _)
  have hbound : (c : ℝ) < K * R ^ (1 + ε / 2) := bound a b c ha hb hc hp hs
  have hK : 0 < K :=
    pos_of_mul_pos_left ((Nat.cast_pos.mpr hc).trans hbound) (Real.rpow_pos_of_pos hR _).le
  have hsmall : R < K ^ (ε / 2)⁻¹ := by
    apply (Real.lt_rpow_inv_iff_of_pos hR.le hK.le hδ).mpr
    apply lt_of_mul_lt_mul_right _ (Real.rpow_pos_of_pos hR (1 + ε / 2)).le
    rw [← Real.rpow_add hR, show ε / 2 + (1 + ε / 2) = 1 + ε by ring]
    exact lt_trans he hbound
  have hcN : c < N := Nat.cast_lt.mp <| calc
    (c : ℝ) < K * R ^ (1 + ε / 2) := hbound
    _ < K * (K ^ (ε / 2)⁻¹) ^ (1 + ε / 2) :=
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hR.le hsmall (by positivity)) hK
    _ < N := hN
  exact ⟨show a ≤ N by omega, show b ≤ N by omega, hcN.le⟩
theorem abc.variants.quality [Fact OAI.ABC._milestoneProp_1] [Fact OAI.ABC._milestoneProp_2] [Fact OAI.ABC._milestoneProp_3] [Fact OAI.ABC._milestoneProp_4] [Fact OAI.ABC._milestoneProp_12] (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite := by
  apply (abc ε hε).subset
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, hs, hq⟩
  refine ⟨ha, hb, hc, hp, hs, ?_⟩
  unfold OAI.NumberTheory.ABC.quality at hq
  have hR : 0 < (radical (a * b * c) : ℝ) := Nat.cast_pos.mpr (radical_pos _)
  have hlog : 0 < Real.log (c : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < c))
  have hden : 0 < Real.log (radical (a * b * c) : ℝ) :=
    (div_pos_iff_of_pos_left hlog).mp (lt_trans (by positivity) hq)
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hR _) (Nat.cast_pos.mpr hc)).mp
  rw [Real.log_rpow hR]
  exact (lt_div_iff₀ hden).mp hq
end OAI.NumberTheory.ABC
end



namespace AbcCond

def radical (n : ℕ) : ℕ := n.primeFactors.prod id

def MasserOesterle : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ) ^ (1 + ε)

lemma one_le_radical {n : ℕ} : 1 ≤ radical n := by
  unfold radical
  exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero)

end AbcCond




/-!
# Erdős Problem 935, parts i and iii, from the abc conjecture

Statements: formal-conjectures `ErdosProblems/935.lean` (`erdos_935.parts.i`,
`erdos_935.parts.iii`), copied verbatim as `FC_parts_i`, `FC_parts_iii`, with the helper
`Erdos367.B` copied verbatim from `ErdosProblems/367.lean`.

Route (Shorey–Tijdeman, arXiv:1612.05438, Lemma 8.1); the result is de Weger–van de Woestijne,
Acta Arith. 90 (1999), Prop. 3.3. For `ℓ = k + 1` put
`P₊ = ∏_{i even} (X + i)^(ℓ choose i)` and `P₋ = ∏_{i odd} (X + i)^(ℓ choose i)`, built by the
Pascal recursion `P₊' = P₊ · P₋(X+1)`, `P₋' = P₋ · P₊(X+1)`. Both have degree `2^k`, and
`deg (P₋ - P₊) ≤ 2^k - ℓ`. One abc application to `P₊(n), P₋(n)` (no gcd bound needed: the gcd
cancels) gives `rad (n ⋯ (n+ℓ)) ≫ n^(ℓ-ε)` (`radical_consecutive_lower`). With
`Q₂(N) · rad(N)^2 ≤ N^2` this gives `Q₂ ≪ n^(2+ε)` (`powerful_part_consecutive_upper`),
hence part i; part iii follows from part i.
-/

open Filter Polynomial

namespace AbcCond

namespace Erdos367

/-- `Erdos367.B`, copied verbatim from formal-conjectures (`ErdosProblems/367.lean`):
`B r n` is the `r`-full part of `n`. -/
def B (r n : ℕ) : ℕ :=
  ∏ i ∈ n.factorization.support with r ≤ n.factorization i, i ^ n.factorization i

end Erdos367

namespace Erdos935

/-- formal-conjectures `Erdos935.erdos_935.parts.i`, copied verbatim. -/
def FC_parts_i : Prop :=
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

/-- formal-conjectures `Erdos935.erdos_935.parts.iii`, copied verbatim. -/
def FC_parts_iii : Prop :=
    ∀ ℓ : ℕ, 2 ≤ ℓ → Tendsto
      (fun n : ℕ ↦ ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) / (n : ℝ) ^ (ℓ + 1))
      atTop (nhds 0)

/-! ### Radical and powerful part -/

lemma radical_zero : radical 0 = 1 := by simp [radical]

lemma radical_le_self {n : ℕ} (hn : n ≠ 0) : radical n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

lemma radical_mono {m n : ℕ} (h : m.primeFactors ⊆ n.primeFactors) : radical m ≤ radical n :=
  Finset.prod_le_prod_of_subset_of_one_le' h
    (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

lemma radical_mul_le (a b : ℕ) : radical (a * b) ≤ radical a * radical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul, radical_zero, one_mul]; exact one_le_radical
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero, radical_zero, mul_one]; exact one_le_radical
  have h1 : 0 < ∏ x ∈ a.primeFactors ∩ b.primeFactors, id x :=
    Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos
  calc radical (a * b) = ∏ x ∈ a.primeFactors ∪ b.primeFactors, id x := by
        rw [radical, Nat.primeFactors_mul ha.ne' hb.ne']
    _ ≤ (∏ x ∈ a.primeFactors ∪ b.primeFactors, id x) *
          ∏ x ∈ a.primeFactors ∩ b.primeFactors, id x := Nat.le_mul_of_pos_right _ h1
    _ = radical a * radical b := Finset.prod_union_inter

/-- `Q₂(N) · rad(N)^2 ≤ N^2`. -/
lemma B_two_mul_radical_sq_le {N : ℕ} (hN : N ≠ 0) :
    Erdos367.B 2 N * radical N ^ 2 ≤ N ^ 2 := by
  classical
  have hN' := Nat.prod_factorization_pow_eq_self hN
  simp only [Finsupp.prod, Nat.support_factorization] at hN'
  unfold Erdos367.B radical
  rw [Nat.support_factorization, Finset.prod_filter]
  conv_rhs => rw [← hN']
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have hp1 : N.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
  have hpp : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs with h2
  · rw [sq (p ^ _)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpp h2)
  · have h1 : N.factorization p = 1 := by omega
    rw [h1]; simp

/-! ### abc for a pair at a given distance -/

/-- abc without coprimality: for `0 < u < v`, `v < K (rad(uv) (v - u))^(1+δ)`. -/
theorem abc_gap (h : MasserOesterle) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ u v : ℕ, 0 < u → u < v →
      (v : ℝ) < K * ((radical (u * v) : ℝ) * ((v - u : ℕ) : ℝ)) ^ (1 + δ) := by
  obtain ⟨K, hK⟩ := h δ hδ
  refine ⟨max K 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro u v hu huv
  obtain ⟨u', v', hcop, hu', hv'⟩ := Nat.exists_coprime u v
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd u v := ⟨_, rfl⟩
  rw [← hgdef] at hu' hv'
  have hg : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_left v hu
  have hu'pos : 0 < u' := by
    rcases Nat.eq_zero_or_pos u' with h0 | h0
    · rw [h0, zero_mul] at hu'; omega
    · exact h0
  have huv' : u' < v' := by
    rw [hu', hv'] at huv; exact Nat.lt_of_mul_lt_mul_right huv
  obtain ⟨w', hw'⟩ : ∃ w', v' = u' + w' := ⟨v' - u', by omega⟩
  have hw'pos : 0 < w' := by omega
  have hc1 : Nat.Coprime u' w' := by
    rw [hw'] at hcop; exact Nat.coprime_self_add_right.mp hcop
  have hc2 : Nat.Coprime w' v' := by
    rw [hw']; exact Nat.coprime_add_self_right.mpr hc1.symm
  have hc3 : Nat.Coprime u' v' := hcop
  have hpair : ({u', w', v'} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | assumption
      | exact Nat.Coprime.symm ‹_›
  have habc := hK u' w' v' hu'pos hw'pos (by omega) hpair hw'.symm
  have huv0 : u * v ≠ 0 := Nat.mul_ne_zero hu.ne' (by omega)
  have hdvd : u' * v' ∣ u * v := ⟨g * g, by rw [hu', hv']; ring⟩
  have hrad : radical (u' * w' * v') ≤ radical (u * v) * w' := by
    calc radical (u' * w' * v') = radical (u' * v' * w') := by rw [mul_right_comm]
      _ ≤ radical (u' * v') * radical w' := radical_mul_le _ _
      _ ≤ radical (u * v) * w' :=
          Nat.mul_le_mul (radical_mono (Nat.primeFactors_mono hdvd huv0))
            (radical_le_self hw'pos.ne')
  have hradR : (radical (u' * w' * v') : ℝ) ≤ (radical (u * v) : ℝ) * w' := by
    exact_mod_cast hrad
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hX0 : (0 : ℝ) ≤ (radical (u * v) : ℝ) * w' := by positivity
  have h1 : (v' : ℝ) < max K 1 * ((radical (u * v) : ℝ) * w') ^ (1 + δ) := by
    calc (v' : ℝ) < K * (radical (u' * w' * v') : ℝ) ^ (1 + δ) := habc
      _ ≤ max K 1 * (radical (u' * w' * v') : ℝ) ^ (1 + δ) := by
          gcongr; exact le_max_left _ _
      _ ≤ max K 1 * ((radical (u * v) : ℝ) * w') ^ (1 + δ) := by gcongr
  have hgpow : (g : ℝ) ≤ (g : ℝ) ^ (1 + δ) := by
    calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (g : ℝ) ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le hgR (by linarith)
  have hvu : v - u = w' * g := by
    rw [hu', hv', hw', Nat.add_mul, Nat.add_sub_cancel_left]
  have hvR : (v : ℝ) = v' * g := by rw [hv']; push_cast; ring
  rw [hvu, hvR]
  push_cast
  rw [← mul_assoc, Real.mul_rpow hX0 (by positivity)]
  have hgpos : (0 : ℝ) < g := by linarith
  calc (v' : ℝ) * g < max K 1 * ((radical (u * v) : ℝ) * w') ^ (1 + δ) * g := by gcongr
    _ ≤ max K 1 * ((radical (u * v) : ℝ) * w') ^ (1 + δ) * (g : ℝ) ^ (1 + δ) := by gcongr
    _ = max K 1 * (((radical (u * v) : ℝ) * w') ^ (1 + δ) * (g : ℝ) ^ (1 + δ)) := by ring

/-! ### The polynomials `P₊`, `P₋` -/

/-- `pab k = (P₊, P₋)` for `ℓ = k + 1`. -/
noncomputable def pab : ℕ → ℤ[X] × ℤ[X]
  | 0 => (X, X + 1)
  | k + 1 => ((pab k).1 * (pab k).2.comp (X + 1), (pab k).2 * (pab k).1.comp (X + 1))

/-- Values of `pab k` at natural numbers. -/
def nab : ℕ → ℕ → ℕ × ℕ
  | 0, n => (n, n + 1)
  | k + 1, n => ((nab k n).1 * (nab k (n + 1)).2, (nab k n).2 * (nab k (n + 1)).1)

lemma eval_pab (k n : ℕ) :
    (pab k).1.eval (n : ℤ) = ((nab k n).1 : ℤ) ∧ (pab k).2.eval (n : ℤ) = ((nab k n).2 : ℤ) := by
  induction k generalizing n with
  | zero => simp [pab, nab]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih n
    obtain ⟨h3, h4⟩ := ih (n + 1)
    push_cast at h3 h4
    simp only [pab, nab, eval_mul, eval_comp, eval_add, eval_X, eval_one, Nat.cast_mul]
    rw [h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

lemma pow_le_nab (k n : ℕ) : n ^ 2 ^ k ≤ (nab k n).1 ∧ n ^ 2 ^ k ≤ (nab k n).2 := by
  induction k generalizing n with
  | zero => simp [nab]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih n
    obtain ⟨h3, h4⟩ := ih (n + 1)
    have h5 : n ^ 2 ^ k ≤ (n + 1) ^ 2 ^ k := Nat.pow_le_pow_left (Nat.le_succ n) _
    have e : n ^ 2 ^ (k + 1) = n ^ 2 ^ k * n ^ 2 ^ k := by rw [pow_succ, pow_mul, sq]
    simp only [nab]
    rw [e]
    exact ⟨Nat.mul_le_mul h1 (h5.trans h4), Nat.mul_le_mul h2 (h5.trans h3)⟩

lemma nab_zero_fst (k : ℕ) : (nab k 0).1 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [nab, ih]

lemma nab_zero_snd_pos (k : ℕ) : 0 < (nab k 0).2 := by
  induction k with
  | zero => simp [nab]
  | succ k ih =>
    simp only [nab]
    have h := (pow_le_nab k 1).1
    rw [one_pow] at h
    exact Nat.mul_pos ih h

lemma dvd_of_dvd_nab {k n p : ℕ} (hp : p.Prime) (h : p ∣ (nab k n).1 ∨ p ∣ (nab k n).2) :
    ∃ i ≤ k + 1, p ∣ n + i := by
  induction k generalizing n with
  | zero =>
    rcases h with h | h
    · exact ⟨0, by omega, by simpa [nab] using h⟩
    · exact ⟨1, le_rfl, by simpa [nab] using h⟩
  | succ k ih =>
    simp only [nab] at h
    rcases h with h | h <;> rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
    · obtain ⟨i, hi, hd⟩ := ih (n := n) (Or.inl h'); exact ⟨i, by omega, hd⟩
    · obtain ⟨i, hi, hd⟩ := ih (n := n + 1) (Or.inr h')
      exact ⟨i + 1, by omega, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hd⟩
    · obtain ⟨i, hi, hd⟩ := ih (n := n) (Or.inr h'); exact ⟨i, by omega, hd⟩
    · obtain ⟨i, hi, hd⟩ := ih (n := n + 1) (Or.inl h')
      exact ⟨i + 1, by omega, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hd⟩

lemma prod_Icc_ne_zero {n l : ℕ} (hn : 1 ≤ n) : (∏ m ∈ Finset.Icc n (n + l), m) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun m hm => by
    have := (Finset.mem_Icc.mp hm).1; omega

lemma primeFactors_nab_subset (k n : ℕ) (hn : 1 ≤ n) :
    ((nab k n).1 * (nab k n).2).primeFactors ⊆
      (∏ m ∈ Finset.Icc n (n + (k + 1)), m).primeFactors := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨i, hi, hd⟩ := dvd_of_dvd_nab hpp ((Nat.Prime.dvd_mul hpp).mp hdvd)
  refine Nat.mem_primeFactors.mpr ⟨hpp, hd.trans (Finset.dvd_prod_of_mem _ ?_),
    prod_Icc_ne_zero hn⟩
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-! ### Degree of `P₋ - P₊` -/

lemma natDegree_X_add_one : (X + 1 : ℤ[X]).natDegree = 1 := by
  rw [show (X + 1 : ℤ[X]) = X + C 1 by simp]; exact natDegree_X_add_C 1

lemma natDegree_comp_X_add_one (q : ℤ[X]) : (q.comp (X + 1)).natDegree = q.natDegree := by
  rw [natDegree_comp, natDegree_X_add_one, mul_one]

lemma shift_sub_eq_zero {p : ℤ[X]} (hp : p.natDegree = 0) : p.comp (X + 1) - p = 0 := by
  rw [eq_C_of_natDegree_eq_zero hp, C_comp, sub_self]

lemma natDegree_shift_sub_lt {p : ℤ[X]} (hp : p.natDegree ≠ 0) :
    (p.comp (X + 1) - p).natDegree < p.natDegree := by
  have hdeg := natDegree_comp_X_add_one p
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : p.comp (X + 1) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; exact hp hdeg.symm
  have hlc : (p.comp (X + 1)).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [natDegree_X_add_one]; exact one_ne_zero),
      show (X + 1 : ℤ[X]) = X + C 1 by simp, leadingCoeff_X_add_C, one_pow, mul_one]
  have hd : (p.comp (X + 1)).degree = p.degree := by
    rw [degree_eq_natDegree hq0, degree_eq_natDegree hp0, hdeg]
  by_cases h0 : p.comp (X + 1) - p = 0
  · rw [h0, natDegree_zero]; omega
  · have := degree_sub_lt_left hd hq0 hlc
    rw [degree_eq_natDegree h0, degree_eq_natDegree hq0, hdeg] at this
    exact_mod_cast this

lemma natDegree_shift_sub_le (p : ℤ[X]) :
    (p.comp (X + 1) - p).natDegree ≤ p.natDegree - 1 := by
  by_cases h : p.natDegree = 0
  · rw [shift_sub_eq_zero h]; simp
  · have := natDegree_shift_sub_lt h; omega

lemma step_natDegree (a b : ℤ[X]) (k : ℕ) (ha : a.natDegree ≤ 2 ^ k)
    (hb : b.natDegree ≤ 2 ^ k) (hd : (b - a).natDegree + k + 1 ≤ 2 ^ k) :
    (a * b.comp (X + 1)).natDegree ≤ 2 ^ (k + 1) ∧
      (b * a.comp (X + 1)).natDegree ≤ 2 ^ (k + 1) ∧
      (b * a.comp (X + 1) - a * b.comp (X + 1)).natDegree + (k + 1) + 1 ≤ 2 ^ (k + 1) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_⟩
  · have := natDegree_mul_le (p := a) (q := b.comp (X + 1))
    rw [natDegree_comp_X_add_one] at this
    omega
  · have := natDegree_mul_le (p := b) (q := a.comp (X + 1))
    rw [natDegree_comp_X_add_one] at this
    omega
  · have hid : b * a.comp (X + 1) - a * b.comp (X + 1) =
        (b - a) * (b.comp (X + 1) - b) - b * ((b - a).comp (X + 1) - (b - a)) := by
      rw [sub_comp]; ring
    rw [hid]
    have hb' := natDegree_shift_sub_le b
    by_cases hD0 : (b - a).natDegree = 0
    · rw [shift_sub_eq_zero hD0, mul_zero, sub_zero]
      have := natDegree_mul_le (p := b - a) (q := b.comp (X + 1) - b)
      omega
    · have hD' := natDegree_shift_sub_le (b - a)
      have h1 := natDegree_mul_le (p := b - a) (q := b.comp (X + 1) - b)
      have h2 := natDegree_mul_le (p := b) (q := (b - a).comp (X + 1) - (b - a))
      have h3 := natDegree_sub_le ((b - a) * (b.comp (X + 1) - b))
        (b * ((b - a).comp (X + 1) - (b - a)))
      omega

lemma pab_natDegree (k : ℕ) :
    (pab k).1.natDegree ≤ 2 ^ k ∧ (pab k).2.natDegree ≤ 2 ^ k ∧
      ((pab k).2 - (pab k).1).natDegree + k + 1 ≤ 2 ^ k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [pab]
    · dsimp [pab]; rw [show (1 : ℤ[X]) = C 1 from rfl, Polynomial.natDegree_X_add_C]
    · simp [pab]
  | succ k ih =>
    obtain ⟨ha, hb, hd⟩ := ih
    exact step_natDegree _ _ k ha hb hd

lemma abs_eval_le (p : ℤ[X]) {n : ℕ} (hn : 1 ≤ n) :
    |p.eval (n : ℤ)| ≤
      (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * (n : ℤ) ^ p.natDegree := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    (abs_nonneg _)

/-! ### Real-number steps -/

lemma rad_lower_real {x r K C δ ε : ℝ} {B d k : ℕ} (hx : 1 ≤ x) (hK : 0 < K) (hC : 0 < C)
    (hδ : 0 < δ) (hε : 0 < ε) (hδB : δ * (B : ℝ) = ε) (hdk : d + k + 1 ≤ B) (hr : 0 ≤ r)
    (hmain : x ^ B < K * (r * (C * x ^ d)) ^ (1 + δ)) :
    (K * C ^ (1 + δ)) ^ (-(1 / (1 + δ))) * x ^ ((k : ℝ) + 1 - ε) ≤ r := by
  have hx0 : 0 < x := by linarith
  have hδ1 : 0 < 1 + δ := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L, L = K * C ^ (1 + δ) := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLdef]; positivity
  rw [← hLdef]
  obtain ⟨c, hcdef⟩ : ∃ c, c = L ^ (-(1 / (1 + δ))) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  rw [← hcdef]
  have hcL : L * c ^ (1 + δ) = 1 := by
    rw [hcdef, ← Real.rpow_mul hL.le, show -(1 / (1 + δ)) * (1 + δ) = -1 by field_simp,
      Real.rpow_neg_one, mul_inv_cancel₀ hL.ne']
  by_contra hlt
  rw [not_le] at hlt
  have hexp : ((k : ℝ) + 1 + d - ε) * (1 + δ) ≤ B := by
    have h1 : (k : ℝ) + 1 + d ≤ B := by exact_mod_cast (by omega : k + 1 + d ≤ B)
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ1.le, mul_pos hε hδ]
  have e0 : (c * x ^ ((k : ℝ) + 1 - ε)) * (C * x ^ d) = (c * C) * x ^ ((k : ℝ) + 1 + d - ε) := by
    rw [← Real.rpow_natCast x d, mul_mul_mul_comm, ← Real.rpow_add hx0]
    congr 2; ring
  have e1 : K * ((c * C) * x ^ ((k : ℝ) + 1 + d - ε)) ^ (1 + δ) =
      (L * c ^ (1 + δ)) * x ^ (((k : ℝ) + 1 + d - ε) * (1 + δ)) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ c * C)
        (by positivity : (0 : ℝ) ≤ x ^ ((k : ℝ) + 1 + d - ε)),
      Real.mul_rpow hc.le hC.le, ← Real.rpow_mul hx0.le, hLdef]
    ring
  have key : K * (r * (C * x ^ d)) ^ (1 + δ) ≤ x ^ B := by
    calc K * (r * (C * x ^ d)) ^ (1 + δ)
        ≤ K * ((c * x ^ ((k : ℝ) + 1 - ε)) * (C * x ^ d)) ^ (1 + δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hr (by positivity))
            (mul_le_mul_of_nonneg_right hlt.le (by positivity)) hδ1.le) hK.le
      _ = x ^ (((k : ℝ) + 1 + d - ε) * (1 + δ)) := by rw [e0, e1, hcL, one_mul]
      _ ≤ x ^ (B : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hexp
      _ = x ^ B := Real.rpow_natCast x B
  linarith

lemma Q_upper_real {x Q r N c ε : ℝ} {k : ℕ} (hx : 1 ≤ x) (hc : 0 < c) (hQ : 0 ≤ Q)
    (hr : c * x ^ ((k : ℝ) + 1 - ε) ≤ r) (hQr : Q * r ^ 2 ≤ N ^ 2) (hN0 : 0 ≤ N)
    (hN : N ≤ (2 * x) ^ (k + 2)) :
    Q ≤ ((2 : ℝ) ^ (k + 2)) ^ 2 / c ^ 2 * x ^ (2 + 2 * ε) := by
  have hx0 : 0 < x := by linarith
  have hP : 0 < x ^ ((k : ℝ) + 1 - ε) := Real.rpow_pos_of_pos hx0 _
  have hY : 0 < x ^ (2 + 2 * ε) := Real.rpow_pos_of_pos hx0 _
  have e : (x ^ ((k : ℝ) + 1 - ε)) ^ 2 * x ^ (2 + 2 * ε) = (x ^ (k + 2)) ^ 2 := by
    rw [← Real.rpow_natCast (x ^ ((k : ℝ) + 1 - ε)) 2, ← Real.rpow_mul hx0.le,
      ← Real.rpow_add hx0, ← pow_mul, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have h1 : Q * (c * x ^ ((k : ℝ) + 1 - ε)) ^ 2 ≤ Q * r ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) hQ
  have h2 : N ^ 2 ≤ ((2 * x) ^ (k + 2)) ^ 2 := pow_le_pow_left₀ hN0 hN 2
  have h3 : ((2 * x) ^ (k + 2)) ^ 2 =
      ((2 : ℝ) ^ (k + 2)) ^ 2 * ((x ^ ((k : ℝ) + 1 - ε)) ^ 2 * x ^ (2 + 2 * ε)) := by
    rw [e, mul_pow, mul_pow]
  have h4 : (Q * c ^ 2) * (x ^ ((k : ℝ) + 1 - ε)) ^ 2 ≤
      (((2 : ℝ) ^ (k + 2)) ^ 2 * x ^ (2 + 2 * ε)) * (x ^ ((k : ℝ) + 1 - ε)) ^ 2 := by
    calc (Q * c ^ 2) * (x ^ ((k : ℝ) + 1 - ε)) ^ 2 = Q * (c * x ^ ((k : ℝ) + 1 - ε)) ^ 2 := by
          ring
      _ ≤ Q * r ^ 2 := h1
      _ ≤ N ^ 2 := hQr
      _ ≤ ((2 * x) ^ (k + 2)) ^ 2 := h2
      _ = _ := by rw [h3]; ring
  have h5 := le_of_mul_le_mul_right h4 (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-! ### Core lemmas: radical and powerful part of `n (n+1) ⋯ (n+ℓ)` under abc -/

/-- abc ⇒ for `ℓ = k + 1` and `ε > 0`: `rad (n (n+1) ⋯ (n+ℓ)) ≥ c · n^(ℓ - ε)` for large `n`. -/
theorem radical_consecutive_lower (h : MasserOesterle) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ ((k : ℝ) + 1 - ε) ≤ (radical (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℝ) := by
  obtain ⟨-, -, hdeg⟩ := pab_natDegree k
  obtain ⟨D, hD⟩ : ∃ D, D = (pab k).2 - (pab k).1 := ⟨_, rfl⟩
  rw [← hD] at hdeg
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / ((2 ^ k : ℕ) : ℝ) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδB : δ * ((2 ^ k : ℕ) : ℝ) = ε := by rw [hδdef]; field_simp
  obtain ⟨K, hK, hKabc⟩ := abc_gap h hδ
  obtain ⟨Cs, hCsdef⟩ : ∃ Cs : ℝ, Cs = ∑ i ∈ Finset.range (D.natDegree + 1), |(D.coeff i : ℝ)| :=
    ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCsdef]; exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hC : 0 < Cs + 1 := by linarith
  refine ⟨(K * (Cs + 1) ^ (1 + δ)) ^ (-(1 / (1 + δ))), by positivity, ?_⟩
  have hD0 : D ≠ 0 := by
    intro h0
    have h1 := congrArg (eval (0 : ℤ)) h0
    have e0 := eval_pab k 0
    simp only [Nat.cast_zero] at e0
    rw [hD, eval_sub, e0.1, e0.2, nab_zero_fst, eval_zero] at h1
    have h2 := nab_zero_snd_pos k
    push_cast at h1
    omega
  have hev : ∀ᶠ n : ℕ in atTop, ¬ D.IsRoot (n : ℤ) := by
    refine Filter.eventually_atTop.mpr ⟨(D.roots.toFinset.image Int.natAbs).sup id + 1, fun n hn hr => ?_⟩
    have hmem : (n : ℤ) ∈ D.roots := (Polynomial.mem_roots hD0).mpr hr
    have hle : n ≤ (D.roots.toFinset.image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨(n : ℤ), Multiset.mem_toFinset.mpr hmem, by simp⟩)
    omega
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨hu, hv⟩ := pow_le_nab k n
  obtain ⟨he1, he2⟩ := eval_pab k n
  have hDn : D.eval (n : ℤ) = ((nab k n).2 : ℤ) - (nab k n).1 := by rw [hD, eval_sub, he1, he2]
  have hne : (nab k n).1 ≠ (nab k n).2 := by
    intro heq; apply hn; rw [IsRoot, hDn, heq, sub_self]
  have hbound := abs_eval_le D hn1
  rw [hDn] at hbound
  have hbR : |((nab k n).2 : ℝ) - (nab k n).1| ≤ (Cs + 1) * (n : ℝ) ^ D.natDegree := by
    have h' : |((nab k n).2 : ℝ) - (nab k n).1| ≤
        (∑ i ∈ Finset.range (D.natDegree + 1), |(D.coeff i : ℝ)|) * (n : ℝ) ^ D.natDegree := by
      exact_mod_cast hbound
    rw [← hCsdef] at h'
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ n) D.natDegree]
  have hrad : (radical ((nab k n).1 * (nab k n).2) : ℝ) ≤
      (radical (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℝ) := by
    exact_mod_cast radical_mono (primeFactors_nab_subset k n hn1)
  have hpow0 : 0 < n ^ 2 ^ k := pow_pos (by omega) _
  have huR : (n : ℝ) ^ 2 ^ k ≤ (nab k n).1 := by exact_mod_cast hu
  have hvR : (n : ℝ) ^ 2 ^ k ≤ (nab k n).2 := by exact_mod_cast hv
  have hmain : (n : ℝ) ^ 2 ^ k < K *
      ((radical (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℝ) * ((Cs + 1) * (n : ℝ) ^ D.natDegree))
        ^ (1 + δ) := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have habc := hKabc _ _ (lt_of_lt_of_le hpow0 hu) hlt
      have hgap : (((nab k n).2 - (nab k n).1 : ℕ) : ℝ) ≤ (Cs + 1) * (n : ℝ) ^ D.natDegree := by
        rw [Nat.cast_sub hlt.le]; exact (le_abs_self _).trans hbR
      calc (n : ℝ) ^ 2 ^ k ≤ (nab k n).2 := hvR
        _ < _ := habc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (mul_le_mul hrad hgap (by positivity) (by positivity)) (by linarith)) hK.le
    · have habc := hKabc _ _ (lt_of_lt_of_le hpow0 hv) hlt
      have hgap : (((nab k n).1 - (nab k n).2 : ℕ) : ℝ) ≤ (Cs + 1) * (n : ℝ) ^ D.natDegree := by
        rw [Nat.cast_sub hlt.le, ← abs_neg, neg_sub] at *; exact (le_abs_self _).trans hbR
      rw [mul_comm ((nab k n).2) ((nab k n).1)] at habc
      calc (n : ℝ) ^ 2 ^ k ≤ (nab k n).1 := huR
        _ < _ := habc
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (mul_le_mul hrad hgap (by positivity) (by positivity)) (by linarith)) hK.le
  exact rad_lower_real (B := 2 ^ k) hx hK hC hδ hε hδB hdeg (by positivity) hmain

/-- abc ⇒ for `ℓ = k + 1` and `ε > 0`: `Q₂ (n (n+1) ⋯ (n+ℓ)) ≤ C · n^(2 + 2ε)` for large `n`. -/
theorem powerful_part_consecutive_upper (h : MasserOesterle) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℕ) : ℝ) ≤
        C * (n : ℝ) ^ (2 + 2 * ε) := by
  obtain ⟨c, hc, hev⟩ := radical_consecutive_lower h k hε
  refine ⟨((2 : ℝ) ^ (k + 2)) ^ 2 / c ^ 2, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (k + 1)] with n hn hnk
  have hn1 : 1 ≤ n := by omega
  have hN0 := prod_Icc_ne_zero (l := k + 1) hn1
  have hQr := B_two_mul_radical_sq_le hN0
  have hNle : (∏ m ∈ Finset.Icc n (n + (k + 1)), m) ≤ (2 * n) ^ (k + 2) := by
    calc (∏ m ∈ Finset.Icc n (n + (k + 1)), m)
        ≤ (n + (k + 1)) ^ (Finset.Icc n (n + (k + 1))).card :=
          Finset.prod_le_pow_card _ _ _ fun m hm => (Finset.mem_Icc.mp hm).2
      _ = (n + (k + 1)) ^ (k + 2) := by rw [Nat.card_Icc]; congr 1; omega
      _ ≤ (2 * n) ^ (k + 2) := Nat.pow_le_pow_left (by omega) _
  have hQrR : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℕ) : ℝ) *
      (radical (∏ m ∈ Finset.Icc n (n + (k + 1)), m) : ℝ) ^ 2 ≤
        ((∏ m ∈ Finset.Icc n (n + (k + 1)), m : ℕ) : ℝ) ^ 2 := by exact_mod_cast hQr
  have hNleR : ((∏ m ∈ Finset.Icc n (n + (k + 1)), m : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ (k + 2) := by
    exact_mod_cast hNle
  exact Q_upper_real (by exact_mod_cast hn1) hc (by positivity) hn hQrR (by positivity) hNleR

/-! ### Erdős 935 -/

/-- abc ⇒ Erdős 935 part i. -/
theorem erdos_935_parts_i_of_abc (h : MasserOesterle) : FC_parts_i := by
  intro ε hε ℓ hℓ
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨C, hC⟩ := powerful_part_consecutive_upper h k (ε := ε / 4) (by positivity)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hC, hlim.eventually_gt_atTop C, eventually_ge_atTop 1] with n hn hbig hn1
  have hx0 : (0 : ℝ) < n := by exact_mod_cast hn1
  calc _ ≤ C * (n : ℝ) ^ (2 + 2 * (ε / 4)) := hn
    _ < (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (2 + 2 * (ε / 4)) :=
        mul_lt_mul_of_pos_right hbig (by positivity)
    _ = (n : ℝ) ^ (2 + ε) := by rw [← Real.rpow_add hx0]; congr 1; ring

/-- abc ⇒ Erdős 935 part iii. -/
theorem erdos_935_parts_iii_of_abc (h : MasserOesterle) : FC_parts_iii := by
  intro ℓ hℓ
  have hi := erdos_935_parts_i_of_abc h (1 / 2) (by norm_num) ℓ (by omega)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [hi, eventually_ge_atTop 1] with n hn hn1
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hx0 : (0 : ℝ) < n := by linarith
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (n : ℝ) ^ (2 + 1 / 2 : ℝ) := hn.le
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (ℓ + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (by positivity)

end Erdos935
end AbcCond




/-!
# Erdős Problem 367, part i, from the abc conjecture

Statement: formal-conjectures `ErdosProblems/367.lean` (`erdos_367.parts.i`), copied verbatim as
`FC_parts_i`; `B` is `AbcCond.Erdos367.B` from `AbcCond.Erdos935` (verbatim FC copy).

Route. `∏_{m ∈ [n, n+k)} B₂(m) ∣ ∏_{m ∈ [n, n+k]} B₂(m) ∣ B₂(∏_{m ∈ [n, n+k]} m)`, and the last is
`< n^(2+ε)` for large `n` by Erdős 935 part i (`ℓ = k`). The exponent
`e(n) = max 0 (log f(n) / log n - 2)` then satisfies `f(n) ≤ n^(2 + e(n))` for `n ≥ 2` and
`e(n) → 0`.
-/

open Asymptotics Filter

namespace AbcCond.Erdos367

/-- formal-conjectures `Erdos367.erdos_367.parts.i`, copied verbatim. -/
def FC_parts_i : Prop := ∀ k : ℕ, 1 ≤ k →
    ∃ e : ℕ → ℝ,
      e =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n in atTop,
        ((∏ m ∈ .Ico n (n + k), B 2 m : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 + e n)

lemma B_pos (n : ℕ) : 0 < B 2 n := by
  unfold B
  exact Finset.prod_pos fun i hi => pow_pos (Nat.prime_of_mem_primeFactors
    (by rw [← Nat.support_factorization]; exact (Finset.mem_filter.mp hi).1)).pos _

lemma B_eq_prod (n : ℕ) :
    B 2 n = (Finsupp.filter (fun i => 2 ≤ n.factorization i) n.factorization).prod (· ^ ·) := by
  classical
  unfold B
  rw [Finsupp.prod, Finsupp.support_filter]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finsupp.filter_apply, if_pos (Finset.mem_filter.mp hi).2]

lemma factorization_B (n p : ℕ) :
    (B 2 n).factorization p = if 2 ≤ n.factorization p then n.factorization p else 0 := by
  classical
  unfold B
  rw [Nat.factorization_prod (fun i hi => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact (Finset.mem_filter.mp hi).1)).ne_zero)]
  simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases h2 : 2 ≤ n.factorization p
  · rw [if_pos h2]
    have hp_mem : p ∈ n.factorization.support.filter (fun i => 2 ≤ n.factorization i) :=
      Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), h2⟩
    rw [Finset.sum_eq_single p]
    · have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors
        (by rw [← Nat.support_factorization]; exact (Finset.mem_filter.mp hp_mem).1)
      rw [hp_pr.factorization_self]; ring
    · intro q hq hqp
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors
        (by rw [← Nat.support_factorization]; exact (Finset.mem_filter.mp hq).1)
      rw [hq_pr.factorization, Finsupp.single_eq_of_ne hqp.symm, mul_zero]
    · intro hp'; exact (hp' hp_mem).elim
  · rw [if_neg h2]
    apply Finset.sum_eq_zero
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors
      (by rw [← Nat.support_factorization]; exact (Finset.mem_filter.mp hq).1)
    have hqp : q ≠ p := by
      intro heq; subst heq; exact h2 (Finset.mem_filter.mp hq).2
    rw [hq_pr.factorization, Finsupp.single_eq_of_ne hqp.symm, mul_zero]

lemma B_mul_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : B 2 a * B 2 b ∣ B 2 (a * b) := by
  rw [← Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (B_pos a).ne' (B_pos b).ne')
    (B_pos _).ne', Finsupp.le_def]
  intro p
  rw [Nat.factorization_mul (B_pos a).ne' (B_pos b).ne', Finsupp.add_apply, factorization_B,
    factorization_B, factorization_B, Nat.factorization_mul ha hb, Finsupp.add_apply]
  split_ifs <;> omega

lemma prod_B_dvd (s : Finset ℕ) (hs : ∀ m ∈ s, m ≠ 0) :
    ∏ m ∈ s, B 2 m ∣ B 2 (∏ m ∈ s, m) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs' : ∀ m ∈ s, m ≠ 0 := fun m hm => hs m (Finset.mem_insert_of_mem hm)
    exact (Nat.mul_dvd_mul_left _ (ih hs')).trans
      (B_mul_dvd (hs a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.mpr hs'))

/-- If `0 < f n` and `f n ≤ n^(2+ε)` eventually for every `ε > 0`, then `f n ≤ n^(2 + e n)`
eventually for some `e = o(1)`. -/
lemma exists_exponent (f : ℕ → ℝ) (hpos : ∀ n, 0 < f n)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ (n : ℝ) ^ (2 + ε)) :
    ∃ e : ℕ → ℝ, e =o[atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ n in atTop, f n ≤ (n : ℝ) ^ (2 + e n) := by
  refine ⟨fun n => max 0 (Real.log (f n) / Real.log n - 2), ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => (1 : ℝ) from rfl, isLittleO_one_iff, tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => lt_of_lt_of_le ha (le_max_left _ _),
      fun a ha => ?_⟩
    filter_upwards [hf (a / 2) (by positivity), eventually_ge_atTop 2] with n hn hn2
    have hx : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hlog : 0 < Real.log n := Real.log_pos hx
    have h1 : Real.log (f n) ≤ (2 + a / 2) * Real.log n := by
      calc Real.log (f n) ≤ Real.log ((n : ℝ) ^ (2 + a / 2)) := Real.log_le_log (hpos n) hn
        _ = (2 + a / 2) * Real.log n := Real.log_rpow (by linarith) _
    have h2 : Real.log (f n) / Real.log n ≤ 2 + a / 2 := by rwa [div_le_iff₀ hlog]
    exact max_lt ha (by linarith)
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    have hx : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hx0 : (0 : ℝ) < n := by linarith
    have hlog : 0 < Real.log n := Real.log_pos hx
    calc f n = Real.exp (Real.log (f n)) := (Real.exp_log (hpos n)).symm
      _ = (n : ℝ) ^ (Real.log (f n) / Real.log n) := by
          rw [Real.rpow_def_of_pos hx0, mul_div_cancel₀ _ hlog.ne']
      _ ≤ (n : ℝ) ^ (2 + max 0 (Real.log (f n) / Real.log n - 2)) :=
          Real.rpow_le_rpow_of_exponent_le hx.le
            (by linarith [le_max_right 0 (Real.log (f n) / Real.log n - 2)])

/-- abc ⇒ Erdős 367 part i. -/
theorem erdos_367_parts_i_of_abc (h : MasserOesterle) : FC_parts_i := by
  intro k hk
  refine exists_exponent (fun n => ((∏ m ∈ Finset.Ico n (n + k), B 2 m : ℕ) : ℝ)) ?_ ?_
  · intro n
    exact_mod_cast Finset.prod_pos fun m _ => B_pos m
  · intro ε hε
    filter_upwards [Erdos935.erdos_935_parts_i_of_abc h ε hε k hk, eventually_ge_atTop 1]
      with n hn hn1
    have hsub : Finset.Ico n (n + k) ⊆ Finset.Icc n (n + k) := by
      intro m hm
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢
      omega
    have hne : ∀ m ∈ Finset.Icc n (n + k), m ≠ 0 := by
      intro m hm
      have := (Finset.mem_Icc.mp hm).1
      omega
    refine le_trans ?_ hn.le
    exact_mod_cast Nat.le_of_dvd (B_pos _)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (prod_B_dvd _ hne))

end AbcCond.Erdos367


theorem OMA.solution : OMA.R_Erdos367_erdos_367_parts_i_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 hm12
  letI : Fact OAI.ABC._milestoneProp_1 := ⟨hm1⟩
  letI : Fact OAI.ABC._milestoneProp_2 := ⟨hm2⟩
  letI : Fact OAI.ABC._milestoneProp_3 := ⟨hm3⟩
  letI : Fact OAI.ABC._milestoneProp_4 := ⟨hm4⟩
  letI : Fact OAI.ABC._milestoneProp_5 := ⟨hm5⟩
  letI : Fact OAI.ABC._milestoneProp_6 := ⟨hm6⟩
  letI : Fact OAI.ABC._milestoneProp_7 := ⟨hm7⟩
  letI : Fact OAI.ABC._milestoneProp_8 := ⟨hm8⟩
  letI : Fact OAI.ABC._milestoneProp_9 := ⟨hm9⟩
  letI : Fact OAI.ABC._milestoneProp_10 := ⟨hm10⟩
  letI : Fact OAI.ABC._milestoneProp_11 := ⟨hm11⟩
  letI : Fact OAI.ABC._milestoneProp_12 := ⟨hm12⟩
  exact AbcCond.Erdos367.erdos_367_parts_i_of_abc (fun δ hδ => OAI.NumberTheory.ABC.abc.variants.lt_constant_mul δ hδ)
