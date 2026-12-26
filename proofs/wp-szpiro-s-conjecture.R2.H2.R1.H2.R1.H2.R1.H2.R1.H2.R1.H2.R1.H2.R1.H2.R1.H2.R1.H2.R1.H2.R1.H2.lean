import OMAReductions.R_wp_szpiro_s_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
This closed atomic reduction tree partitions the 506-module (~3.72 MB stripped)
proof of `wp-szpiro-s-conjecture` into 12 reductions and 13 leaf proofs,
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


namespace OAI.SzpiroBridge

open OMA.S_wp_szpiro_s_conjecture (N)
open scoped Classical

lemma c4_cube_sub_c6_sq (W : WeierstrassCurve ℤ) :
    W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma pow_dvd_int_of_natAbs {p k : ℕ} {x : ℤ} (h : p ^ k ∣ x.natAbs) :
    (p : ℤ) ^ k ∣ x := by
  rw [← Nat.cast_pow, Int.natCast_dvd]
  exact h

lemma isIntegral_short_change (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    {a4_int a6_int : ℤ_[p]}
    (ha4 : (algebraMap ℤ_[p] ℚ_[p]) a4_int = -((W.c₄ : ℚ_[p]) / (48 * (p : ℚ_[p]) ^ 4)))
    (ha6 : (algebraMap ℤ_[p] ℚ_[p]) a6_int = -((W.c₆ : ℚ_[p]) / (864 * (p : ℚ_[p]) ^ 6))) :
    let W' := W.map (algebraMap ℤ ℚ_[p])
    let C : WeierstrassCurve.VariableChange ℚ_[p] :=
      { u := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        r := -W'.b₂ / 12
        s := -W'.a₁ / 2
        t := -(W'.a₃ + (-W'.b₂ / 12) * W'.a₁) / 2 }
    (C • W').IsIntegral ℤ_[p] := by
  intro W' C
  refine ⟨⟨0, 0, 0, a4_int, a6_int⟩, ?_⟩
  ext
  · simp only [WeierstrassCurve.variableChange_a₁, C, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, map_zero]
    ring
  · simp only [WeierstrassCurve.variableChange_a₂, C, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₂, WeierstrassCurve.b₂, map_zero]
    ring
  · simp only [WeierstrassCurve.variableChange_a₃, C, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₃, map_zero]
    ring
  · simp only [WeierstrassCurve.variableChange_a₄, C, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₄, Units.val_inv_eq_inv_val, Units.val_mk0, ha4]
    have h48 : (48 : ℚ_[p]) ≠ 0 := by norm_num
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hc4 : (W.c₄ : ℚ_[p]) = W'.c₄ := (W.map_c₄ (algebraMap ℤ ℚ_[p])).symm
    rw [hc4]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₆, C, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₆, Units.val_inv_eq_inv_val, Units.val_mk0, ha6]
    have h864 : (864 : ℚ_[p]) ≠ 0 := by norm_num
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hc6 : (W.c₆ : ℚ_[p]) = W'.c₆ := (W.map_c₆ (algebraMap ℤ ℚ_[p])).symm
    rw [hc6]
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    field_simp
    ring

lemma not_isUnit_p_padicInt (p : ℕ) [hp : Fact p.Prime] : ¬ IsUnit (p : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  have hlt : ‖(p : ℤ_[p])‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).mpr (dvd_refl _)
  exact hlt.ne

lemma padic_val_p_lt_one (p : ℕ) [hp : Fact p.Prime] :
    (IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p])) (p : ℚ_[p]) < 1 := by
  have hp_mem : (p : ℤ_[p]) ∈ (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).asIdeal := by
    rw [IsDiscreteValuationRing.maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_isUnit_p_padicInt p
  have hlt := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
    (K := ℚ_[p]) (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (p : ℤ_[p])).mpr hp_mem
  have hmap : (algebraMap ℤ_[p] ℚ_[p]) (p : ℤ_[p]) = (p : ℚ_[p]) := map_natCast _ p
  rwa [← hmap]

lemma exists_padicInt_of_dvd {p : ℕ} [hp : Fact p.Prime] {x : ℤ} {c k : ℕ}
    (hc : ¬ p ∣ c) (hk : (p : ℤ) ^ k ∣ x) :
    ∃ z : ℤ_[p], (algebraMap ℤ_[p] ℚ_[p]) z = -((x : ℚ_[p]) / ((c : ℚ_[p]) * (p : ℚ_[p]) ^ k)) := by
  obtain ⟨q, rfl⟩ := hk
  have hc0 : (c : ℚ_[p]) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr ?_
    intro h0; subst h0; exact hc (dvd_zero p)
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hc_unit : IsUnit (c : ℤ_[p]) := by
    by_contra hnu
    have hlt : ‖(c : ℤ_[p])‖ < 1 :=
      lt_of_le_of_ne (PadicInt.norm_le_one _) (mt PadicInt.isUnit_iff.mpr hnu)
    have hdvd : (p : ℤ_[p]) ∣ (c : ℤ_[p]) := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
    have hcop : IsCoprime (p : ℤ) (c : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hp.out.coprime_iff_not_dvd.mpr hc)
    obtain ⟨a, b, hab⟩ := hcop
    have h1 : (p : ℤ_[p]) ∣ (1 : ℤ_[p]) := by
      have hab' : (a : ℤ_[p]) * (p : ℤ_[p]) + (b : ℤ_[p]) * (c : ℤ_[p]) = 1 := by
        exact_mod_cast hab
      rw [← hab']
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdvd _)
    exact not_isUnit_p_padicInt p (isUnit_of_dvd_one h1)
  obtain ⟨u, hu⟩ := hc_unit
  refine ⟨-(q : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ), ?_⟩
  have hu_map : (algebraMap ℤ_[p] ℚ_[p]) (u : ℤ_[p]) = (c : ℚ_[p]) := by
    rw [hu]; simp
  have hu_inv : (algebraMap ℤ_[p] ℚ_[p]) ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (c : ℚ_[p])⁻¹ := by
    apply mul_left_cancel₀ hc0
    rw [← hu_map, ← map_mul, Units.mul_inv, map_one, hu_map, mul_inv_cancel₀ hc0]
  rw [map_mul, map_neg, map_intCast, hu_inv]
  push_cast
  field_simp

lemma not_minimal_of_short_dvd (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (p : ℕ) [hp : Fact p.Prime]
    (hmin : (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    {a4_int a6_int : ℤ_[p]}
    (ha4 : (algebraMap ℤ_[p] ℚ_[p]) a4_int = -((W.c₄ : ℚ_[p]) / (48 * (p : ℚ_[p]) ^ 4)))
    (ha6 : (algebraMap ℤ_[p] ℚ_[p]) a6_int = -((W.c₆ : ℚ_[p]) / (864 * (p : ℚ_[p]) ^ 6))) :
    False := by
  set W' := W.map (algebraMap ℤ ℚ_[p])
  set C : WeierstrassCurve.VariableChange ℚ_[p] :=
    { u := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      r := -W'.b₂ / 12
      s := -W'.a₁ / 2
      t := -(W'.a₃ + (-W'.b₂ / 12) * W'.a₁) / 2 }
  have hintC : (C • W').IsIntegral ℤ_[p] := isIntegral_short_change W p ha4 ha6
  have hintW' : W'.IsIntegral ℤ_[p] := ⟨W.map (algebraMap ℤ ℤ_[p]), by
    ext <;> simp [W', WeierstrassCurve.baseChange]⟩
  have hmax := hmin.val_Δ_maximal
  set v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hΔ' : W'.Δ ≠ 0 := by
    rw [show W'.Δ = (W.Δ : ℚ_[p]) from W.map_Δ (algebraMap ℤ ℚ_[p])]
    exact Int.cast_ne_zero.mpr hΔ
  have hvp_lt : v (p : ℚ_[p]) < 1 := padic_val_p_lt_one p
  have hvp_pos : 0 < v (p : ℚ_[p]) := by
    rw [zero_lt_iff, map_ne_zero]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hlt : WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • W') <
      WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W') := by
    rw [Subtype.mk_lt_mk]
    simp only [WeierstrassCurve.valuation_Δ_aux, one_smul, hintW', hintC, ↓reduceDIte,
      WeierstrassCurve.variableChange_Δ, map_mul, map_pow, map_inv₀,
      Units.val_inv_eq_inv_val, Units.val_mk0, C]
    have hvΔ : 0 < v W'.Δ := zero_lt_iff.mpr ((map_ne_zero v).mpr hΔ')
    have h1 : (1 : WithZero (Multiplicative ℤ)) < (v (p : ℚ_[p]))⁻¹ :=
      one_lt_inv_iff₀.mpr ⟨hvp_pos, hvp_lt⟩
    have hpow : (1 : WithZero (Multiplicative ℤ)) < (v (p : ℚ_[p]))⁻¹ ^ 12 :=
      one_lt_pow₀ h1 (by decide)
    simpa only [one_mul, inv_pow] using mul_lt_mul_of_pos_right hpow hvΔ
  exact hlt.not_ge (hmax.2 hintC hlt.le)

lemma minimal_not_dvd_ge5 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (p : ℕ) [hp : Fact p.Prime]
    (hmin : (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ¬ ((p : ℤ) ^ 4 ∣ W.c₄ ∧ (p : ℤ) ^ 6 ∣ W.c₆) := by
  rintro ⟨h4, h6⟩
  have h48 : ¬ p ∣ 48 := by
    intro h
    have h' : p ∣ 2 ^ 4 * 3 := h
    rcases hp.out.dvd_mul.mp h' with h2 | h3
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h2))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h3)
  have h864 : ¬ p ∣ 864 := by
    intro h
    have h' : p ∣ 2 ^ 5 * 3 ^ 3 := h
    rcases hp.out.dvd_mul.mp h' with h2 | h3
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (hp.out.dvd_of_dvd_pow h2))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp (hp.out.dvd_of_dvd_pow h3))
  obtain ⟨a4, ha4⟩ := exists_padicInt_of_dvd (c := 48) (k := 4) h48 h4
  obtain ⟨a6, ha6⟩ := exists_padicInt_of_dvd (c := 864) (k := 6) h864 h6
  exact not_minimal_of_short_dvd W hΔ p hmin (a4_int := a4) (a6_int := a6)
    (by simpa using ha4) (by simpa using ha6)

lemma minimal_not_dvd_3 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : (W.map (algebraMap ℤ ℚ_[3])).IsMinimal ℤ_[3]) :
    ¬ ((3 : ℤ) ^ 5 ∣ W.c₄ ∧ (3 : ℤ) ^ 9 ∣ W.c₆) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rintro ⟨h4, h6⟩
  obtain ⟨a4, ha4⟩ := exists_padicInt_of_dvd (p := 3) (c := 16) (k := 5) (by decide) h4
  obtain ⟨a6, ha6⟩ := exists_padicInt_of_dvd (p := 3) (c := 32) (k := 9) (by decide) h6
  refine not_minimal_of_short_dvd W hΔ 3 hmin (a4_int := a4) (a6_int := a6) ?_ ?_
  · rw [ha4]; congr 1; congr 1; norm_num
  · rw [ha6]; congr 1; congr 1; norm_num

lemma minimal_not_dvd_2 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : (W.map (algebraMap ℤ ℚ_[2])).IsMinimal ℤ_[2]) :
    ¬ ((2 : ℤ) ^ 8 ∣ W.c₄ ∧ (2 : ℤ) ^ 11 ∣ W.c₆) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨h4, h6⟩
  obtain ⟨a4, ha4⟩ := exists_padicInt_of_dvd (p := 2) (c := 3) (k := 8) (by decide) h4
  obtain ⟨a6, ha6⟩ := exists_padicInt_of_dvd (p := 2) (c := 27) (k := 11) (by decide) h6
  refine not_minimal_of_short_dvd W hΔ 2 hmin (a4_int := a4) (a6_int := a6) ?_ ?_
  · rw [ha4]; congr 1; congr 1; norm_num
  · rw [ha6]; congr 1; congr 1; norm_num

lemma not_mult_of_dvd_c4 (W : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (h : (p : ℤ) ∣ W.c₄) :
    ¬ (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] := by
  intro hmult
  have hv1 := hmult.multiplicativeReduction
  rw [W.map_c₄ (algebraMap ℤ ℚ_[p])] at hv1
  obtain ⟨q, hq⟩ := h
  set v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hval_q : v (q : ℚ_[p]) ≤ 1 := by
    have hmap : (algebraMap ℤ_[p] ℚ_[p]) (q : ℤ_[p]) = (q : ℚ_[p]) := map_intCast _ q
    rw [← hmap]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (q : ℤ_[p])
  have hlt : v (W.c₄ : ℚ_[p]) < 1 := by
    rw [hq, Int.cast_mul, Int.cast_natCast, map_mul]
    calc v (p : ℚ_[p]) * v (q : ℚ_[p])
        ≤ v (p : ℚ_[p]) * 1 := mul_le_mul_of_nonneg_left hval_q zero_le
      _ = v (p : ℚ_[p]) := mul_one _
      _ < 1 := padic_val_p_lt_one p
  exact hlt.ne hv1

lemma N_pos (W : WeierstrassCurve ℤ) : 0 < N W := by
  unfold N
  refine Finset.prod_pos fun p _ => ?_
  split_ifs with h1 h2
  · exact h1.pos
  · exact pow_pos h1.pos 2
  · exact one_pos

lemma dvd_N_of_dvd_Δ (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ W.Δ.natAbs) : p ∣ N W := by
  have hmem : p ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvd, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold N
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  rw [dif_pos hp]
  split_ifs
  · exact dvd_refl p
  · exact dvd_pow_self p (by decide)

lemma sq_dvd_N_of_dvd_Δ_c4 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime)
    (hdvdΔ : p ∣ W.Δ.natAbs) (hdvdc4 : (p : ℤ) ∣ W.c₄) : p ^ 2 ∣ N W := by
  have hmem : p ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hdvdΔ, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold N
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  rw [dif_pos hp]
  have : Fact p.Prime := ⟨hp⟩
  rw [if_neg (not_mult_of_dvd_c4 W p hdvdc4)]

lemma factor_le_of_not_dvd {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : ¬ p ^ k ∣ n) :
    n.factorization p < k := by
  by_contra hge
  push Not at hge
  exact h ((hp.pow_dvd_iff_le_factorization hn).mpr hge)

lemma szpiro_c4_zero (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hc4 : W.c₄ = 0) :
    W.Δ.natAbs ∣ 2 ^ 14 * 3 ^ 13 * N W ^ 6 := by
  have heq : 1728 * W.Δ.natAbs = W.c₆.natAbs ^ 2 := by
    have h := c4_cube_sub_c6_sq W
    rw [hc4, zero_pow (by decide), zero_sub] at h
    have h1 : (1728 * W.Δ).natAbs = (-W.c₆ ^ 2).natAbs := congrArg Int.natAbs h.symm
    simpa [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow] using h1
  have hc6 : W.c₆ ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero, zero_pow (by decide)] at heq
    exact hΔ (Int.natAbs_eq_zero.mp (by omega))
  have hΔ0 : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hc60 : W.c₆.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc6
  have hN0 : N W ≠ 0 := (N_pos W).ne'
  rw [← Nat.factorization_le_iff_dvd hΔ0 (by positivity)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have hfac := congrArg (fun n => n.factorization p) heq
    rw [Nat.factorization_mul (by decide) hΔ0, Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at hfac
    by_cases hp2 : p = 2
    · subst hp2
      have hnot : ¬ (2 ^ 11 ∣ W.c₆.natAbs) := fun hd =>
        minimal_not_dvd_2 W hΔ (hmin 2) ⟨by simp [hc4], pow_dvd_int_of_natAbs hd⟩
      have hv6 : W.c₆.natAbs.factorization 2 ≤ 10 :=
        Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc60 Nat.prime_two hnot)
      have h1728 : (1728 : ℕ).factorization 2 = 6 := by
        rw [show (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 by norm_num,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
        simp
      have hrhs : 14 ≤ (2 ^ 14 * 3 ^ 13 * N W ^ 6).factorization 2 := by
        rw [Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two]
        simp; omega
      omega
    · by_cases hp3 : p = 3
      · subst hp3
        have hnot : ¬ (3 ^ 9 ∣ W.c₆.natAbs) := fun hd =>
          minimal_not_dvd_3 W hΔ (hmin 3) ⟨by simp [hc4], pow_dvd_int_of_natAbs hd⟩
        have hv6 : W.c₆.natAbs.factorization 3 ≤ 8 :=
          Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc60 Nat.prime_three hnot)
        have h1728 : (1728 : ℕ).factorization 3 = 3 := by
          rw [show (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 by norm_num,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
          simp
        have hrhs : 13 ≤ (2 ^ 14 * 3 ^ 13 * N W ^ 6).factorization 3 := by
          rw [Nat.factorization_mul (by positivity) (by positivity),
            Nat.factorization_mul (by positivity) (by positivity),
            Finsupp.add_apply, Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_three]
          simp; omega
        omega
      · by_cases hdvd : p ∣ W.Δ.natAbs
        · have hnot : ¬ (p ^ 6 ∣ W.c₆.natAbs) := fun hd =>
            minimal_not_dvd_ge5 W hΔ p (hmin p) hp2 hp3 ⟨by simp [hc4], pow_dvd_int_of_natAbs hd⟩
          have hv6 : W.c₆.natAbs.factorization p ≤ 5 :=
            Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc60 hp hnot)
          have hN2 : 2 ≤ (N W).factorization p :=
            (hp.pow_dvd_iff_le_factorization hN0).mp
              (sq_dvd_N_of_dvd_Δ_c4 W hΔ hp hdvd (by simp [hc4]))
          have hrhs : 12 ≤ (2 ^ 14 * 3 ^ 13 * N W ^ 6).factorization p := by
            rw [Nat.factorization_mul (by positivity) (by positivity),
              Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            omega
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
          exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma szpiro_c6_zero (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hc6 : W.c₆ = 0) :
    W.Δ.natAbs ∣ 2 ^ 15 * 3 ^ 9 * N W ^ 6 := by
  have heq : 1728 * W.Δ.natAbs = W.c₄.natAbs ^ 3 := by
    have h := c4_cube_sub_c6_sq W
    rw [hc6, zero_pow (by decide), sub_zero] at h
    have h1 : (1728 * W.Δ).natAbs = (W.c₄ ^ 3).natAbs := congrArg Int.natAbs h.symm
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hc4 : W.c₄ ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero, zero_pow (by decide)] at heq
    exact hΔ (Int.natAbs_eq_zero.mp (by omega))
  have hΔ0 : W.Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  have hc40 : W.c₄.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc4
  have hN0 : N W ≠ 0 := (N_pos W).ne'
  rw [← Nat.factorization_le_iff_dvd hΔ0 (by positivity)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    have hfac := congrArg (fun n => n.factorization p) heq
    rw [Nat.factorization_mul (by decide) hΔ0, Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at hfac
    by_cases hp2 : p = 2
    · subst hp2
      have hnot : ¬ (2 ^ 8 ∣ W.c₄.natAbs) := fun hd =>
        minimal_not_dvd_2 W hΔ (hmin 2) ⟨pow_dvd_int_of_natAbs hd, by simp [hc6]⟩
      have hv4 : W.c₄.natAbs.factorization 2 ≤ 7 :=
        Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc40 Nat.prime_two hnot)
      have h1728 : (1728 : ℕ).factorization 2 = 6 := by
        rw [show (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 by norm_num,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
        simp
      have hrhs : 15 ≤ (2 ^ 15 * 3 ^ 9 * N W ^ 6).factorization 2 := by
        rw [Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two]
        simp; omega
      omega
    · by_cases hp3 : p = 3
      · subst hp3
        have hnot : ¬ (3 ^ 5 ∣ W.c₄.natAbs) := fun hd =>
          minimal_not_dvd_3 W hΔ (hmin 3) ⟨pow_dvd_int_of_natAbs hd, by simp [hc6]⟩
        have hv4 : W.c₄.natAbs.factorization 3 ≤ 4 :=
          Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc40 Nat.prime_three hnot)
        have h1728 : (1728 : ℕ).factorization 3 = 3 := by
          rw [show (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 by norm_num,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
          simp
        have hrhs : 9 ≤ (2 ^ 15 * 3 ^ 9 * N W ^ 6).factorization 3 := by
          rw [Nat.factorization_mul (by positivity) (by positivity),
            Nat.factorization_mul (by positivity) (by positivity),
            Finsupp.add_apply, Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_three]
          simp; omega
        omega
      · by_cases hdvd : p ∣ W.Δ.natAbs
        · have hnot : ¬ (p ^ 4 ∣ W.c₄.natAbs) := fun hd =>
            minimal_not_dvd_ge5 W hΔ p (hmin p) hp2 hp3 ⟨pow_dvd_int_of_natAbs hd, by simp [hc6]⟩
          have hv4 : W.c₄.natAbs.factorization p ≤ 3 :=
            Nat.lt_succ_iff.mp (factor_le_of_not_dvd hc40 hp hnot)
          have hdvdc4 : p ∣ W.c₄.natAbs := by
            have : p ∣ W.c₄.natAbs ^ 3 := heq ▸ dvd_mul_of_dvd_right hdvd 1728
            exact hp.dvd_of_dvd_pow this
          have hdvdc4Z : (p : ℤ) ∣ W.c₄ := Int.natCast_dvd.mpr hdvdc4
          have hN2 : 2 ≤ (N W).factorization p :=
            (hp.pow_dvd_iff_le_factorization hN0).mp
              (sq_dvd_N_of_dvd_Δ_c4 W hΔ hp hdvd hdvdc4Z)
          have hrhs : 12 ≤ (2 ^ 15 * 3 ^ 9 * N W ^ 6).factorization p := by
            rw [Nat.factorization_mul (by positivity) (by positivity),
              Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            omega
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
          exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma radical_factorization_le_one (n p : ℕ) :
    (OAI.NumberTheory.ABC.radical n).factorization p ≤ 1 := by
  unfold OAI.NumberTheory.ABC.radical
  change (∏ q ∈ n.primeFactors, q).factorization p ≤ 1
  by_cases hp : p.Prime
  · by_cases hmem : p ∈ n.primeFactors
    · rw [Nat.factorization_prod fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero,
        Finsupp.finsetSum_apply]
      have : ∑ q ∈ n.primeFactors, q.factorization p = 1 := by
        rw [Finset.sum_eq_single p]
        · exact hp.factorization_self
        · intro q hq hne
          rw [Nat.Prime.factorization (Nat.prime_of_mem_primeFactors hq),
            Finsupp.single_eq_of_ne hne.symm]
        · intro h; exact absurd hmem h
      omega
    · have hnot : ¬ p ∣ ∏ q ∈ n.primeFactors, q := by
        intro hd
        obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
        have hqp := Nat.prime_of_mem_primeFactors hq
        exact hmem ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq ▸ hq)
      rw [Nat.factorization_eq_zero_of_not_dvd hnot]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma key_dvd_of_nonzero (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hmin : ∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p])
    (hc4 : W.c₄ ≠ 0) (hc6 : W.c₆ ≠ 0) :
    let A := W.c₄.natAbs ^ 3
    let B := W.c₆.natAbs ^ 2
    let D := 1728 * W.Δ.natAbs
    let g := Nat.gcd A B
    let a := A / g
    let b := B / g
    let c := D / g
    g * (OAI.NumberTheory.ABC.radical (a * b * c)) ^ 6 ∣
      2 ^ 24 * 3 ^ 24 * (N W) ^ 6 * a ^ 2 * b ^ 3 := by
  intro A B D g a b c
  have hA0 : A ≠ 0 := pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hc4)
  have hB0 : B ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc6)
  have hD0 : D ≠ 0 := mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hΔ)
  have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left hA0
  have hgA : g ∣ A := Nat.gcd_dvd_left A B
  have hgB : g ∣ B := Nat.gcd_dvd_right A B
  have hgD : g ∣ D := by
    have hZ : (g : ℤ) ∣ 1728 * W.Δ := by
      rw [← c4_cube_sub_c6_sq W]
      refine dvd_sub ?_ ?_
      · rw [Int.natCast_dvd]; simpa [A, Int.natAbs_pow] using hgA
      · rw [Int.natCast_dvd]; simpa [B, Int.natAbs_pow] using hgB
    simpa [D, Int.natAbs_mul] using Int.natCast_dvd.mp hZ
  have ha0 : a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hA0) hgA) (Nat.pos_of_ne_zero hg0)).ne'
  have hb0 : b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hB0) hgB) (Nat.pos_of_ne_zero hg0)).ne'
  have hc0 : c ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hgD) (Nat.pos_of_ne_zero hg0)).ne'
  have hrad0 : OAI.NumberTheory.ABC.radical (a * b * c) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hN0 : N W ≠ 0 := (N_pos W).ne'
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    set α := W.c₄.natAbs.factorization p
    set β := W.c₆.natAbs.factorization p
    set r := (OAI.NumberTheory.ABC.radical (a * b * c)).factorization p
    have hr1 : r ≤ 1 := radical_factorization_le_one (a * b * c) p
    have hA_fac : A.factorization p = 3 * α := by
      simp [A, α, Nat.factorization_pow]
    have hB_fac : B.factorization p = 2 * β := by
      simp [B, β, Nat.factorization_pow]
    have hg_fac : g.factorization p = min (3 * α) (2 * β) := by
      rw [show g = Nat.gcd A B from rfl, Nat.factorization_gcd hA0 hB0,
        Finsupp.inf_apply, hA_fac, hB_fac]
    have ha_fac : a.factorization p = 3 * α - min (3 * α) (2 * β) := by
      have := Nat.factorization_div hgA
      rw [show a = A / g from rfl, this, Finsupp.tsub_apply, hA_fac, hg_fac]
    have hb_fac : b.factorization p = 2 * β - min (3 * α) (2 * β) := by
      have := Nat.factorization_div hgB
      rw [show b = B / g from rfl, this, Finsupp.tsub_apply, hB_fac, hg_fac]
    have hlhs : (g * (OAI.NumberTheory.ABC.radical (a * b * c)) ^ 6).factorization p =
        min (3 * α) (2 * β) + 6 * r := by
      rw [Nat.factorization_mul hg0 (pow_ne_zero 6 hrad0), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hg_fac]
    have hrhs_base :
        (2 ^ 24 * 3 ^ 24 * (N W) ^ 6 * a ^ 2 * b ^ 3).factorization p =
        (2 ^ 24 : ℕ).factorization p + (3 ^ 24 : ℕ).factorization p +
        6 * (N W).factorization p + 2 * a.factorization p + 3 * b.factorization p := by
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
      simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [hlhs, hrhs_base, ha_fac, hb_fac]
    by_cases hp2 : p = 2
    · subst hp2
      have hnot : ¬ (8 ≤ α ∧ 11 ≤ β) := by
        rintro ⟨h8, h11⟩
        exact minimal_not_dvd_2 W hΔ (hmin 2)
          ⟨pow_dvd_int_of_natAbs ((Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc4)).mpr h8),
           pow_dvd_int_of_natAbs ((Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc6)).mpr h11)⟩
      have h2_24 : (2 ^ 24 : ℕ).factorization 2 = 24 := by
        rw [Nat.Prime.factorization_pow Nat.prime_two]; simp
      rw [h2_24]
      omega
    · by_cases hp3 : p = 3
      · subst hp3
        have hnot : ¬ (5 ≤ α ∧ 9 ≤ β) := by
          rintro ⟨h5, h9⟩
          exact minimal_not_dvd_3 W hΔ (hmin 3)
            ⟨pow_dvd_int_of_natAbs ((Nat.prime_three.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc4)).mpr h5),
             pow_dvd_int_of_natAbs ((Nat.prime_three.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc6)).mpr h9)⟩
        have h3_24 : (3 ^ 24 : ℕ).factorization 3 = 24 := by
          rw [Nat.Prime.factorization_pow Nat.prime_three]; simp
        rw [h3_24]
        omega
      · by_cases hdvdΔ : p ∣ W.Δ.natAbs
        · by_cases hα : α = 0
          · have hN1 : 1 ≤ (N W).factorization p := by
              simpa using (hp.pow_dvd_iff_le_factorization hN0).mp
                (show p ^ 1 ∣ N W by simpa using dvd_N_of_dvd_Δ W hΔ hp hdvdΔ)
            omega
          · have hdvdc4 : (p : ℤ) ∣ W.c₄ :=
              Int.natCast_dvd.mpr ((hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hc4)).mpr (by omega))
            have hN2 : 2 ≤ (N W).factorization p :=
              (hp.pow_dvd_iff_le_factorization hN0).mp
                (sq_dvd_N_of_dvd_Δ_c4 W hΔ hp hdvdΔ hdvdc4)
            have hnot : ¬ (4 ≤ α ∧ 6 ≤ β) := by
              rintro ⟨h4', h6'⟩
              exact minimal_not_dvd_ge5 W hΔ p (hmin p) hp2 hp3
                ⟨pow_dvd_int_of_natAbs ((hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc4)).mpr h4'),
                 pow_dvd_int_of_natAbs ((hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hc6)).mpr h6')⟩
            omega
        · have hpD : ¬ p ∣ D := by
            intro h
            rcases hp.dvd_mul.mp h with h1728 | hΔ'
            · have h' : p ∣ 2 ^ 6 * 3 ^ 3 := h1728
              rcases hp.dvd_mul.mp h' with h2 | h3
              · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
              · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))
            · exact hdvdΔ hΔ'
          have hgp0 : g.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (fun h => hpD (dvd_trans h hgD))
          have hmin0 : min (3 * α) (2 * β) = 0 := hg_fac ▸ hgp0
          by_cases hr0 : r = 0
          · omega
          · have hprad : p ∣ OAI.NumberTheory.ABC.radical (a * b * c) :=
              (hp.dvd_iff_one_le_factorization hrad0).mpr (by omega)
            have hpabc : p ∣ a * b * c := by
              unfold OAI.NumberTheory.ABC.radical at hprad
              obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hprad
              have hqp := Nat.prime_of_mem_primeFactors hq
              have heq := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
              subst heq
              exact Nat.dvd_of_mem_primeFactors hq
            have hpc : ¬ p ∣ c := fun h => hpD (dvd_trans h (Nat.div_dvd_of_dvd hgD))
            have hpab : p ∣ a * b := (hp.dvd_mul.mp hpabc).resolve_right hpc
            have hαβ : 1 ≤ α + β := by
              rcases hp.dvd_mul.mp hpab with hpa | hpb
              · have hpA : p ∣ W.c₄.natAbs ^ 3 := dvd_trans hpa (Nat.div_dvd_of_dvd hgA)
                have : 1 ≤ α := (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hc4)).mp
                  (hp.dvd_of_dvd_pow hpA)
                omega
              · have hpB : p ∣ W.c₆.natAbs ^ 2 := dvd_trans hpb (Nat.div_dvd_of_dvd hgB)
                have : 1 ≤ β := (hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hc6)).mp
                  (hp.dvd_of_dvd_pow hpB)
                omega
            omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma pairwise_coprime_of_add {a b c : ℕ} (hcop : Nat.Coprime a b) (hsum : a + b = c) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a c := hsum ▸ Nat.coprime_self_add_right.mpr hcop
  have hbc : Nat.Coprime b c := hsum ▸ Nat.coprime_add_self_right.mpr hcop.symm
  intro x hx y hy hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first | exact absurd rfl hne | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm

lemma abc_max_bound {η K : ℝ}
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + η))
    {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hcop : Nat.Coprime a b)
    (hsum : a + b = c ∨ a + c = b ∨ b + c = a) :
    ((max (max a b) c : ℕ) : ℝ) ≤ K * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + η) := by
  rcases hsum with h1 | h2 | h3
  · have hmax : max (max a b) c = c := by omega
    rw [hmax]
    exact (habc a b c (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc)
      (pairwise_coprime_of_add hcop h1) h1).le
  · have hmax : max (max a b) c = b := by omega
    rw [hmax]
    have hcop_ac : Nat.Coprime a c := by
      have : Nat.Coprime a (a + c) := h2 ▸ hcop
      exact (Nat.coprime_self_add_right).mp this
    have hrad : a * c * b = a * b * c := by ring
    rw [← hrad]
    exact (habc a c b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hb)
      (pairwise_coprime_of_add hcop_ac h2) h2).le
  · have hmax : max (max a b) c = a := by omega
    rw [hmax]
    have hcop_bc : Nat.Coprime b c := by
      have : Nat.Coprime b (b + c) := h3 ▸ hcop.symm
      exact (Nat.coprime_self_add_right).mp this
    have hrad : b * c * a = a * b * c := by ring
    rw [← hrad]
    exact (habc b c a (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero ha)
      (pairwise_coprime_of_add hcop_bc h3) h3).le

theorem szpiro_of_abc [Fact OAI.ABC._milestoneProp_1] [Fact OAI.ABC._milestoneProp_2] [Fact OAI.ABC._milestoneProp_3] [Fact OAI.ABC._milestoneProp_4] [Fact OAI.ABC._milestoneProp_12] :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
      (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
      (W.Δ.natAbs : ℝ) ≤ C * (N W : ℝ) ^ (6 + ε) := by
  intro ε hε
  set η : ℝ := ε / (36 + 5 * ε)
  have hη : 0 < η := by positivity
  have h5η : 5 * η < 1 := by
    rw [show 5 * η = (5 * ε) / (36 + 5 * ε) by ring]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have h1m5η : 0 < 1 - 5 * η := by linarith
  have hexp_eq : 6 * (1 + η) / (1 - 5 * η) = 6 + ε := by
    have hden : (36 + 5 * ε : ℝ) ≠ 0 := by linarith
    have h1 : 1 - 5 * η = 36 / (36 + 5 * ε) := by
      dsimp only [η]; field_simp; ring
    have h2 : 1 + η = (36 + 6 * ε) / (36 + 5 * ε) := by
      dsimp only [η]; field_simp; ring
    rw [h1, h2]
    field_simp
    ring
  obtain ⟨K0, habc0⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul η hη
  set K : ℝ := max K0 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K0 1)
  have habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
      (c : ℝ) < K * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + η) := by
    intro a b c ha hb hc hpw hsum
    refine (habc0 a b c ha hb hc hpw hsum).trans_le ?_
    exact mul_le_mul_of_nonneg_right (le_max_left K0 1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  set C0 : ℝ := ((2 ^ 24 * 3 ^ 24 : ℕ) : ℝ)
  have hC0 : 0 < C0 := by positivity
  set K1 : ℝ := K ^ 6 * C0 ^ (1 + η)
  have hK1 : 0 < K1 := by positivity
  set K2 : ℝ := K1 ^ (1 - 5 * η)⁻¹
  have hK2 : 0 < K2 := Real.rpow_pos_of_pos hK1 _
  set C_deg : ℝ := ((2 ^ 15 * 3 ^ 13 : ℕ) : ℝ)
  refine ⟨max K2 C_deg, lt_of_lt_of_le hK2 (le_max_left _ _), ?_⟩
  intro W hΔ hmin
  have hN1 : (1 : ℝ) ≤ N W := Nat.one_le_cast.mpr (N_pos W)
  have hNpos : (0 : ℝ) < N W := by linarith
  by_cases hc4 : W.c₄ = 0
  · have hdvd := szpiro_c4_zero W hΔ hmin hc4
    have hle : W.Δ.natAbs ≤ 2 ^ 14 * 3 ^ 13 * N W ^ 6 :=
      Nat.le_of_dvd (by have := N_pos W; positivity) hdvd
    have hleR : (W.Δ.natAbs : ℝ) ≤ C_deg * (N W : ℝ) ^ (6 : ℝ) := by
      have h1 : (W.Δ.natAbs : ℝ) ≤ ((2 ^ 14 * 3 ^ 13 : ℕ) : ℝ) * (N W : ℝ) ^ 6 := by
        exact_mod_cast hle
      have h2 : ((2 ^ 14 * 3 ^ 13 : ℕ) : ℝ) ≤ C_deg := by
        dsimp only [C_deg]; norm_num
      calc (W.Δ.natAbs : ℝ)
          ≤ ((2 ^ 14 * 3 ^ 13 : ℕ) : ℝ) * (N W : ℝ) ^ 6 := h1
        _ ≤ C_deg * (N W : ℝ) ^ 6 := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = C_deg * (N W : ℝ) ^ (6 : ℝ) := by
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (W.Δ.natAbs : ℝ)
        ≤ C_deg * (N W : ℝ) ^ (6 : ℝ) := hleR
      _ ≤ C_deg * (N W : ℝ) ^ (6 + ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
      _ ≤ max K2 C_deg * (N W : ℝ) ^ (6 + ε) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · by_cases hc6 : W.c₆ = 0
    · have hdvd := szpiro_c6_zero W hΔ hmin hc6
      have hle : W.Δ.natAbs ≤ 2 ^ 15 * 3 ^ 9 * N W ^ 6 :=
        Nat.le_of_dvd (by have := N_pos W; positivity) hdvd
      have hleR : (W.Δ.natAbs : ℝ) ≤ C_deg * (N W : ℝ) ^ (6 : ℝ) := by
        have h1 : (W.Δ.natAbs : ℝ) ≤ ((2 ^ 15 * 3 ^ 9 : ℕ) : ℝ) * (N W : ℝ) ^ 6 := by
          exact_mod_cast hle
        have h2 : ((2 ^ 15 * 3 ^ 9 : ℕ) : ℝ) ≤ C_deg := by
          dsimp only [C_deg]; norm_num
        calc (W.Δ.natAbs : ℝ)
            ≤ ((2 ^ 15 * 3 ^ 9 : ℕ) : ℝ) * (N W : ℝ) ^ 6 := h1
          _ ≤ C_deg * (N W : ℝ) ^ 6 := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = C_deg * (N W : ℝ) ^ (6 : ℝ) := by
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (W.Δ.natAbs : ℝ)
          ≤ C_deg * (N W : ℝ) ^ (6 : ℝ) := hleR
        _ ≤ C_deg * (N W : ℝ) ^ (6 + ε) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
        _ ≤ max K2 C_deg * (N W : ℝ) ^ (6 + ε) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · set A := W.c₄.natAbs ^ 3
      set B := W.c₆.natAbs ^ 2
      set D := 1728 * W.Δ.natAbs
      set g := Nat.gcd A B
      set a := A / g
      set b := B / g
      set c := D / g
      have hA0 : A ≠ 0 := pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hc4)
      have hB0 : B ≠ 0 := pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hc6)
      have hD0 : D ≠ 0 := mul_ne_zero (by decide) (Int.natAbs_ne_zero.mpr hΔ)
      have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left hA0
      have hgA : g ∣ A := Nat.gcd_dvd_left A B
      have hgB : g ∣ B := Nat.gcd_dvd_right A B
      have hgD : g ∣ D := by
        have hZ : (g : ℤ) ∣ 1728 * W.Δ := by
          rw [← c4_cube_sub_c6_sq W]
          refine dvd_sub ?_ ?_
          · rw [Int.natCast_dvd]; simpa [A, Int.natAbs_pow] using hgA
          · rw [Int.natCast_dvd]; simpa [B, Int.natAbs_pow] using hgB
        simpa [D, Int.natAbs_mul] using Int.natCast_dvd.mp hZ
      have ha0 : a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hA0) hgA) (Nat.pos_of_ne_zero hg0)).ne'
      have hb0 : b ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hB0) hgB) (Nat.pos_of_ne_zero hg0)).ne'
      have hc0 : c ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hgD) (Nat.pos_of_ne_zero hg0)).ne'
      have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd (Nat.pos_of_ne_zero hg0)
      have hsum_big : A + B = D ∨ A + D = B ∨ B + D = A := by
        have h := c4_cube_sub_c6_sq W
        have hB_eq : (B : ℤ) = W.c₆ ^ 2 := by
          dsimp only [B]; rw [Nat.cast_pow, Int.natAbs_sq]
        have hD_eq : (D : ℤ) = (1728 * W.Δ).natAbs := by
          dsimp only [D]; rw [Int.natAbs_mul]; rfl
        by_cases h4pos : 0 ≤ W.c₄
        · have hA_eq : (A : ℤ) = W.c₄ ^ 3 := by
            dsimp only [A]; rw [Nat.cast_pow, Int.natAbs_of_nonneg h4pos]
          by_cases hΔpos : 0 ≤ W.Δ
          · right; right
            have hD' : (D : ℤ) = 1728 * W.Δ := by
              rw [hD_eq, Int.natAbs_of_nonneg (by linarith)]
            zify; linarith
          · right; left
            have hD' : (D : ℤ) = -(1728 * W.Δ) := by
              rw [hD_eq, Int.ofNat_natAbs_of_nonpos (by linarith)]
            zify; linarith
        · left
          have hA_eq : (A : ℤ) = -(W.c₄ ^ 3) := by
            dsimp only [A]
            have hneg : (W.c₄.natAbs : ℤ) = -W.c₄ := Int.ofNat_natAbs_of_nonpos (by linarith)
            rw [Nat.cast_pow, hneg]; ring
          have hΔneg : 1728 * W.Δ ≤ 0 := by
            have : (A : ℤ) ≥ 0 := Nat.cast_nonneg A
            have : (B : ℤ) ≥ 0 := Nat.cast_nonneg B
            linarith
          have hD' : (D : ℤ) = -(1728 * W.Δ) := by
            rw [hD_eq, Int.ofNat_natAbs_of_nonpos hΔneg]
          zify; linarith
      have hsum : a + b = c ∨ a + c = b ∨ b + c = a := by
        have hae : g * a = A := Nat.mul_div_cancel' hgA
        have hbe : g * b = B := Nat.mul_div_cancel' hgB
        have hce : g * c = D := Nat.mul_div_cancel' hgD
        have hgpos : 0 < g := Nat.pos_of_ne_zero hg0
        rcases hsum_big with h1 | h2 | h3
        · left; exact Nat.eq_of_mul_eq_mul_left hgpos (by rw [mul_add, hae, hbe, hce, h1])
        · right; left; exact Nat.eq_of_mul_eq_mul_left hgpos (by rw [mul_add, hae, hce, hbe, h2])
        · right; right; exact Nat.eq_of_mul_eq_mul_left hgpos (by rw [mul_add, hbe, hce, hae, h3])
      set M : ℕ := max (max a b) c
      have hM_ge_a : a ≤ M := le_trans (le_max_left a b) (le_max_left _ c)
      have hM_ge_b : b ≤ M := le_trans (le_max_right a b) (le_max_left _ c)
      have hM_ge_c : c ≤ M := le_max_right _ c
      have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero ha0) hM_ge_a)
      have hMpos : (0 : ℝ) < M := by linarith
      have hg1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hg0)
      have hgpos : (0 : ℝ) < g := by linarith
      have habcM : (M : ℝ) ≤ K * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ (1 + η) :=
        abc_max_bound habc ha0 hb0 hc0 hcop hsum
      have hkey_dvd := key_dvd_of_nonzero W hΔ hmin hc4 hc6
      have hkey_nat : g * (OAI.NumberTheory.ABC.radical (a * b * c)) ^ 6 ≤
          2 ^ 24 * 3 ^ 24 * (N W) ^ 6 * a ^ 2 * b ^ 3 :=
        Nat.le_of_dvd (by have := N_pos W; have := Nat.pos_of_ne_zero ha0; have := Nat.pos_of_ne_zero hb0; positivity) hkey_dvd
      have hkey_real : (g : ℝ) * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ 6 ≤
          C0 * (N W : ℝ) ^ 6 * (M : ℝ) ^ 5 := by
        have h1 : (g : ℝ) * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ 6 ≤
            C0 * (N W : ℝ) ^ 6 * (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by
          dsimp only [C0]
          exact_mod_cast hkey_nat
        have haM : (a : ℝ) ≤ M := Nat.cast_le.mpr hM_ge_a
        have hbM : (b : ℝ) ≤ M := Nat.cast_le.mpr hM_ge_b
        calc (g : ℝ) * (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ) ^ 6
            ≤ C0 * (N W : ℝ) ^ 6 * (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := h1
          _ ≤ C0 * (N W : ℝ) ^ 6 * (M : ℝ) ^ 2 * (M : ℝ) ^ 3 := by gcongr
          _ = C0 * (N W : ℝ) ^ 6 * (M : ℝ) ^ 5 := by ring
      set R : ℝ := (OAI.NumberTheory.ABC.radical (a * b * c) : ℝ)
      have hRpos : 0 < R := Nat.cast_pos.mpr (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
      have hM6 : (M : ℝ) ^ 6 ≤ K ^ 6 * (R ^ 6) ^ (1 + η) := by
        have hpow := pow_le_pow_left₀ hMpos.le habcM 6
        rw [mul_pow, ← Real.rpow_natCast (R ^ (1 + η)) 6, ← Real.rpow_mul hRpos.le,
          mul_comm (1 + η) ((6 : ℕ) : ℝ), Real.rpow_mul hRpos.le, Real.rpow_natCast] at hpow
        exact hpow
      have hg_rpow : (g : ℝ) ≤ (g : ℝ) ^ (1 + η) := by
        conv_lhs => rw [← Real.rpow_one (g : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hg1 (by linarith)
      have hgM6 : (g : ℝ) * (M : ℝ) ^ 6 ≤
          K1 * (N W : ℝ) ^ (6 * (1 + η)) * (M : ℝ) ^ (5 * (1 + η)) := by
        calc (g : ℝ) * (M : ℝ) ^ 6
            ≤ (g : ℝ) * (K ^ 6 * (R ^ 6) ^ (1 + η)) := mul_le_mul_of_nonneg_left hM6 hgpos.le
          _ = K ^ 6 * ((g : ℝ) * (R ^ 6) ^ (1 + η)) := by ring
          _ ≤ K ^ 6 * ((g : ℝ) ^ (1 + η) * (R ^ 6) ^ (1 + η)) := by gcongr
          _ = K ^ 6 * ((g : ℝ) * R ^ 6) ^ (1 + η) := by
              rw [← Real.mul_rpow hgpos.le (pow_nonneg hRpos.le 6)]
          _ ≤ K ^ 6 * (C0 * (N W : ℝ) ^ 6 * (M : ℝ) ^ 5) ^ (1 + η) := by
              gcongr
          _ = K ^ 6 * ((C0 ^ (1 + η) * ((N W : ℝ) ^ 6) ^ (1 + η)) * ((M : ℝ) ^ 5) ^ (1 + η)) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow hC0.le (by positivity)]
          _ = K1 * (N W : ℝ) ^ (6 * (1 + η)) * (M : ℝ) ^ (5 * (1 + η)) := by
              rw [← Real.rpow_natCast (N W : ℝ) 6, ← Real.rpow_mul hNpos.le,
                ← Real.rpow_natCast (M : ℝ) 5, ← Real.rpow_mul hMpos.le]
              dsimp only [K1]; push_cast; ring
      have hM_split : (M : ℝ) ^ 6 = (M : ℝ) ^ (1 - 5 * η) * (M : ℝ) ^ (5 * (1 + η)) := by
        rw [← Real.rpow_add hMpos]
        have : (1 - 5 * η) + 5 * (1 + η) = (6 : ℝ) := by ring
        rw [this, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hgM_pow : ((g : ℝ) * (M : ℝ)) ^ (1 - 5 * η) ≤ K1 * (N W : ℝ) ^ (6 * (1 + η)) := by
        have hstep1 : (g : ℝ) * (M : ℝ) ^ (1 - 5 * η) ≤ K1 * (N W : ℝ) ^ (6 * (1 + η)) := by
          apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hMpos (5 * (1 + η)))
          calc (g : ℝ) * (M : ℝ) ^ (1 - 5 * η) * (M : ℝ) ^ (5 * (1 + η))
              = (g : ℝ) * ((M : ℝ) ^ (1 - 5 * η) * (M : ℝ) ^ (5 * (1 + η))) := by ring
            _ = (g : ℝ) * (M : ℝ) ^ 6 := by rw [← hM_split]
            _ ≤ K1 * (N W : ℝ) ^ (6 * (1 + η)) * (M : ℝ) ^ (5 * (1 + η)) := hgM6
        have hg_shrink : (g : ℝ) ^ (1 - 5 * η) ≤ (g : ℝ) := by
          conv_rhs => rw [← Real.rpow_one (g : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hg1 (by linarith)
        calc ((g : ℝ) * (M : ℝ)) ^ (1 - 5 * η)
            = (g : ℝ) ^ (1 - 5 * η) * (M : ℝ) ^ (1 - 5 * η) := Real.mul_rpow hgpos.le hMpos.le
          _ ≤ (g : ℝ) * (M : ℝ) ^ (1 - 5 * η) :=
              mul_le_mul_of_nonneg_right hg_shrink (Real.rpow_nonneg hMpos.le _)
          _ ≤ K1 * (N W : ℝ) ^ (6 * (1 + η)) := hstep1
      have hgM_le : (g : ℝ) * (M : ℝ) ≤ K2 * (N W : ℝ) ^ (6 + ε) := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hgpos.le hMpos.le) _)
          hgM_pow (inv_nonneg.mpr h1m5η.le)
        rw [← Real.rpow_mul (mul_nonneg hgpos.le hMpos.le), mul_inv_cancel₀ h1m5η.ne',
          Real.rpow_one] at hpow
        rw [Real.mul_rpow hK1.le (Real.rpow_nonneg hNpos.le _),
          ← Real.rpow_mul hNpos.le, ← div_eq_mul_inv, hexp_eq] at hpow
        exact hpow
      have hΔ_le_gM : (W.Δ.natAbs : ℝ) ≤ (g : ℝ) * (M : ℝ) := by
        have h1 : W.Δ.natAbs ≤ D := Nat.le_mul_of_pos_left _ (by decide)
        have h2 : D = g * c := (Nat.mul_div_cancel' hgD).symm
        have h3 : g * c ≤ g * M := Nat.mul_le_mul_left g hM_ge_c
        exact_mod_cast le_trans h1 (h2 ▸ h3)
      calc (W.Δ.natAbs : ℝ)
          ≤ (g : ℝ) * (M : ℝ) := hΔ_le_gM
        _ ≤ K2 * (N W : ℝ) ^ (6 + ε) := hgM_le
        _ ≤ max K2 C_deg * (N W : ℝ) ^ (6 + ε) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end OAI.SzpiroBridge

theorem OMA.solution : OMA.R_wp_szpiro_s_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  exact OAI.SzpiroBridge.szpiro_of_abc
