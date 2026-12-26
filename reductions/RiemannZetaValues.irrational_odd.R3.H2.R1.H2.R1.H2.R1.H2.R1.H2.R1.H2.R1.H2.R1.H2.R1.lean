import OMAReductions.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0a7d702,
path lean/OAI/NumberTheory/Transcendence/MixedTate, license Apache-2.0) with a brief bridge to FormalConjectures.Wikipedia.RiemannZetaValues.
This closed atomic reduction tree partitions the 649-module (~6.9 MB stripped)
proof of `RiemannZetaValues.irrational_odd` into 19 reductions and 20 leaf proofs,
each <= 460 KB and <= 290 local definitions per reduction.
(All `set_option`, `attribute`, `notation`, `scl`/`GenericPoint`, and
disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Grid.Mv ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open MvPolynomial
variable {B ι K : Type*} [Fintype B] [Fintype ι]
public def toExp {n : ℕ} (e : B → Fin n) : B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => (e b).val)
theorem toExp_apply {n : ℕ} (e : B → Fin n) (b : B) : toExp e b = (e b).val := rfl
theorem toExp_injective {n : ℕ} :
    Function.Injective (toExp (B := B) (n := n)) :=
  fun _ _ h => funext fun b => Fin.ext (DFunLike.congr_fun h b)
section
variable [Field K]
open Classical in
public def mvL (z : B → ι → K) (i : B → ι) : MvPolynomial B K :=
  ∑ e : B → Fin (Fintype.card ι), monomial (toExp e) (∏ b : B, lagrange (Fintype.card ι) (z b) (e b) (i b))
variable (z : B → ι → K) (i : B → ι)
theorem coeff_toExp_mvL (e : B → Fin (Fintype.card ι)) :
    coeff (toExp e) (mvL z i) = ∏ b : B, lagrange (Fintype.card ι) (z b) (e b) (i b) := by
  classical
  simp [mvL, coeff_sum, coeff_monomial, toExp_injective.eq_iff]
theorem support_mvL {m : B →₀ ℕ} (hm : m ∈ (mvL z i).support) :
    ∃ e : B → Fin (Fintype.card ι), toExp e = m := by
  classical
  by_contra! h
  rw [mem_support_iff] at hm
  exact hm (by simp [mvL, coeff_sum, coeff_monomial, h])
theorem degreeOf_mvL (b : B) : degreeOf b (mvL z i) < (Fintype.card ι) := by
  have hn : 0 < (Fintype.card ι) := Fintype.card_pos_iff.mpr ⟨i b⟩
  apply lt_of_le_of_lt _ (Nat.pred_lt hn.ne')
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  exact Nat.le_pred_of_lt (e b).isLt
theorem totalDegree_mvL : (mvL z i).totalDegree ≤ Fintype.card B * ((Fintype.card ι) - 1) := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.card_univ (α := B), ← smul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun b _ => Nat.le_pred_of_lt (e b).isLt
theorem eval_mvL (x : B → K) :
    eval x (mvL z i) =
      ∏ b, ∑ j : Fin (Fintype.card ι), x b ^ j.val * lagrange (Fintype.card ι) (z b) j (i b) := by
  classical
  rw [mvL, map_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm,
    ← Finset.prod_mul_distrib]
  rfl
variable {z}
theorem eval_mvL_grid [DecidableEq (B → ι)] (hz : ∀ b, Function.Injective (z b))
    (j : B → ι) :
    eval (fun b => z b (j b)) (mvL z i) = if j = i then 1 else 0 := by
  classical
  rw [eval_mvL]
  have h (b : B) :
      (∑ k : Fin (Fintype.card ι), z b (j b) ^ k.val * lagrange (Fintype.card ι) (z b) k (i b)) =
      if j b = i b then 1 else 0 := by
    change (vander (Fintype.card ι) (z b) * lagrange (Fintype.card ι) (z b)) (j b) (i b) = _
    rw [vander_mul_lagrange_of_le le_rfl (hz b), Matrix.one_apply]
  simp_rw [h]
  split
  · subst j; simp
  · rename_i hne
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)
theorem mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < (Fintype.card ι)) :
    ∑ i : B → ι, C (eval (fun b => z b (i b)) p) * mvL z i = p := by
  classical
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun b => Finset.univ.image (z b))
  · intro b
    rw [Finset.card_image_of_injective _ (hz b), Finset.card_univ]
    apply (degreeOf_sub_le ..).trans_lt
    refine max_lt ?_ (hp b)
    apply (degreeOf_sum_le ..).trans_lt
    have hn := (Nat.zero_le _).trans_lt (hp b)
    rw [Finset.sup_lt_iff hn]
    intro i _
    apply (degreeOf_mul_le ..).trans_lt
    rw [degreeOf_C, zero_add]
    exact degreeOf_mvL ..
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    choose i hi using hx
    rw [← show (fun b => z b (i b)) = x from funext hi]
    simp [eval_mvL_grid _ hz]
theorem eval_mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < (Fintype.card ι)) (x : B → K) :
    ∑ i : B → ι, eval (fun b => z b (i b)) p * eval x (mvL z i) = eval x p := by
  simpa only [map_sum, map_mul, eval_C] using congrArg (eval x) (mvL_interp hz hp)
end
open Real (exp)
theorem norm_coeff_mvL [NormedField K] {h : ℝ} {z : B → ι → K}
    (hz : ∀ b, Tame h (z b)) (i : B → ι) (m : B →₀ ℕ) :
    ‖coeff m (mvL z i)‖ ≤ exp (Fintype.card B * ((Fintype.card ι) * (2 * h + 1))) := by
  by_cases h0 : coeff m (mvL z i) = 0
  · rw [h0, norm_zero]; exact (Real.exp_pos _).le
  obtain ⟨e, rfl⟩ := support_mvL z i (mem_support_iff.mpr h0)
  rw [coeff_toExp_mvL, norm_prod, Real.exp_nat_mul,
    ← Finset.card_univ (α := B), ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b _ => (hz b).small_lagrange ..
end OAI.NumberTheory.Transcendence.Grid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Samples ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open MvPolynomial
open Fintype (card)
open Real (exp)
open scoped Matrix
namespace Grid
variable {B ι K : Type*} [Fintype B] [Fintype ι] [NormedField K]
  {z : B → ι → K} {x : B → K} {h t : ℝ}
theorem norm_eval_mvL (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t) (hx : ∀ b, ‖x b‖ ≤ exp t)
    (i : B → ι) :
    ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+2) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  rw [eval_mvL, norm_prod, Real.exp_nat_mul, ← Finset.card_univ (α := B),
    ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro b _
  let D := exp (((card ι - 1 : ℕ) : ℝ) * t) * exp (card ι * (2*h+1))
  refine (norm_sum_le _ _).trans ?_
  have hj (j : Fin (card ι)) : ‖x b‖ ^ j.val ≤ exp (((card ι - 1 : ℕ) : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hx b) _).trans
      (pow_le_pow_right₀ (Real.one_le_exp ht) (Nat.le_pred_of_lt j.isLt))
  refine (Finset.sum_le_card_nsmul _ _ D (fun j _ => ?term)).trans ?_
  case term =>
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hj j) ((hz b).small_lagrange j _) (norm_nonneg _) (Real.exp_nonneg _)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ D by unfold D; positivity)).trans ?_
  unfold D
  rw [← Real.exp_add, ← Real.exp_add]
  exact (congrArg exp (by ring)).le
theorem sum_norm_eval_mvL [DecidableEq B] (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t)
    (hx : ∀ b, ‖x b‖ ≤ exp t) :
    ∑ i : B → ι, ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+3) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => norm_eval_mvL hz ht hx i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact (congrArg exp (by ring)).le
end Grid
namespace Compiler.Samples
variable {A B S T : Type}
public def Recovers [Fintype S] (d : ℕ) (h : ℝ) (W : S → B → ℂ) (x : B → ℂ) : Prop :=
  ∃ a : S → ℂ,
    (∑ i, ‖a i‖) ≤ exp h ∧
    ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
      eval x p = ∑ i, a i * eval (W i) p
section
variable {W : S → B → ℂ} {x : B → ℂ} {d : ℕ} {h h' : ℝ} [Fintype S] [Fintype T]
theorem Recovers.mono {d' : ℕ} (r : Recovers d h W x) (hd : d' ≤ d) (hh : h ≤ h') :
    Recovers d' h' W x := by
  obtain ⟨a, ha, he⟩ := r
  exact ⟨a, ha.trans (Real.exp_le_exp.mpr hh), fun p hp => he p (hp.trans hd)⟩
theorem Recovers.trans {V : T → B → ℂ}
    (r : Recovers d h W x) (s : ∀ i, Recovers d h' V (W i)) :
    Recovers d (h+h') V x := by
  obtain ⟨a, ha, he⟩ := r
  choose b hb hf using s
  refine ⟨fun j => ∑ i, a i * b i j, ?_, ?_⟩
  · rw [Real.exp_add]
    refine (Finset.sum_le_sum (fun j _ => norm_sum_le _ _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Real.exp_nonneg h'))
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
  · intro p hp
    rw [he p hp]
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hf i p hp]
    simp only [Finset.mul_sum, mul_assoc]
theorem Recovers.point (i : S) : Recovers d 0 W (W i) := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_⟩
  · simp [apply_ite norm]
  · simp
variable [Fintype B]
theorem Resolves.recovers (r : Resolves d h W) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ b, ‖x b‖ ≤ exp t) :
    Recovers d (h + card B * (d : ℝ) * t) W x :=
  r _ ht x hx
theorem Resolves.mono (r : Resolves d h W) (hh : h ≤ h') : Resolves d h' W :=
  fun _ ht _ hx => (r.recovers ht hx).mono le_rfl (by gcongr)
theorem Resolves.of_comp (f : T → S) (r : Resolves d h (W ∘ f)) : Resolves d h W := by
  intro t ht x hx
  exact ((r.recovers ht hx).trans (fun j => Recovers.point (f j))).mono le_rfl (by simp)
omit [Fintype B] in
theorem Recovers.map (r : Recovers d h W x)
    (f : (B → ℂ) → (A → ℂ)) (g : A → MvPolynomial B ℂ)
    (hd : ∀ i, (g i).totalDegree ≤ 1)
    (hf : ∀ z i, eval z (g i) = f z i) :
    Recovers d h (f ∘ W) (f x) := by
  obtain ⟨a, ha, he⟩ := r
  refine ⟨a, ha, fun p hp => ?_⟩
  have e (z) : eval z (bind₁ g p) = eval (f z) p := by
    calc
      _ = eval (fun i => eval z (g i)) p := eval₂Hom_bind₁ ..
      _ = _ := by rw [show (fun i => eval z (g i)) = f z from funext (hf z)]
  rw [← e, he _ ((totalDegree_bind₁_le hd p).trans (by simpa using hp))]
  simp only [e, Function.comp_apply]
theorem Resolves.reindex [Fintype A] (r : Resolves d h W) (e : B ≃ A) :
    Resolves d h (fun i => W i ∘ e.symm) := by
  intro t ht z hz
  have s := (r.recovers (x := z ∘ e) ht (fun b => hz _)).map
    (fun q => q ∘ e.symm) (fun i => X (e.symm i))
    (by simp) (by simp)
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    Fintype.card_congr e] at s
  exact s
theorem Recovers.affine (r : Recovers d h W x) (M : Matrix A B ℂ) (c : A → ℂ) :
    Recovers d h (fun i => M *ᵥ W i + c) (M *ᵥ x + c) :=
  Recovers.map r (fun z => M *ᵥ z + c) (PolyAction.affine M c)
    (PolyAction.totalDegree_affine_le M c) (PolyAction.eval_affine M c)
omit [Fintype B] in
theorem Recovers.of_comp (f : T → S) (r : Recovers d h (W ∘ f) x) : Recovers d h W x :=
  (r.trans (fun j => Recovers.point (f j))).mono le_rfl (by simp)
theorem Resolves.prod [Fintype A] {V : S → T → A → ℂ}
    (r : Resolves d h W) (s : ∀ i, Resolves d h' (V i)) :
    Resolves d (h+h') (fun i : S × T => Sum.elim (W i.1) (V i.1 i.2)) := by
  intro t ht z hz
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have hz' : Sum.elim x y = z := funext (by rintro (_|_) <;> rfl)
  have r' := (r.recovers (x := x) ht (fun b => hz _)).map (fun p => Sum.elim p y)
    (Sum.elim X (fun a => C (y a))) (by rintro (_|_) <;> simp)
    (by rintro _ (_|_) <;> simp)
  rw [hz'] at r'
  rw [Fintype.card_sum, Nat.cast_add]
  rw [show h+h' + ((card B : ℝ) + card A) * d * t =
    (h + card B * (d : ℝ) * t) + (h' + card A * (d : ℝ) * t) by ring]
  refine r'.trans (fun i => Recovers.of_comp (Prod.mk i) ?_)
  exact ((s i).recovers (x := y) ht (fun a => hz _)).map (Sum.elim (W i))
    (Sum.elim (fun b => C (W i b)) X) (by rintro (_|_) <;> simp)
    (by rintro _ (_|_) <;> simp)
theorem Resolves.inv_of_affine [DecidableEq B] {M : Matrix B B ℂ} {c : B → ℂ}
    (r : Resolves d h (fun i => M *ᵥ W i + c)) (hd : 1 ≤ d) :
    ∃ N : Matrix B B ℂ, N * M = 1 := by
  have lift (x : B → ℂ) : ∃ y, M *ᵥ y = x := by
    have hx (b) : ‖(x+c) b‖ ≤ exp ‖x+c‖ :=
      (norm_le_pi_norm (x+c) b).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    obtain ⟨a, -, he⟩ := r _ (norm_nonneg _) _ hx
    refine ⟨∑ i, a i • W i, ?_⟩
    rw [Matrix.mulVec_sum]
    ext b
    have hp : (X b - C (c b)).totalDegree ≤ d :=
      (totalDegree_sub ..).trans (by simpa using hd)
    simpa [Matrix.mulVec_smul] using (he _ hp).symm
  let Id : Matrix B B ℂ := 1
  choose y hy using (fun b => lift (fun i => Id i b))
  refine ⟨Matrix.of (fun i b => y b i), mul_eq_one_comm.mpr ?_⟩
  ext i b
  exact congrFun (hy b) i
theorem Resolves.of_affine (M : Matrix B B ℂ) (c : B → ℂ) {u : ℝ}
    (r : Resolves d h (fun i => M *ᵥ W i + c)) (hu : 0 ≤ u)
    (hM : ∀ i j, ‖M i j‖ ≤ exp u) (hc : ∀ i, ‖c i‖ ≤ exp u) :
    Resolves d (h + card B * (d : ℝ) * (u + card B)) W := by
  classical
  intro t ht z hz
  have norm (b : B) : ‖(M *ᵥ z + c) b‖ ≤ exp (u+t+card B) := by
    have hs : ‖(M *ᵥ z) b‖ ≤ card B * exp (u+t) := by
      change ‖∑ j, M b j * z j‖ ≤ _
      have hj (j) : ‖M b j * z j‖ ≤ exp (u+t) := by
        rw [norm_mul, Real.exp_add]
        exact mul_le_mul (hM b j) (hz j) (norm_nonneg _) (Real.exp_nonneg _)
      simpa using norm_sum_le_of_le Finset.univ (fun j _ => hj j)
    have hc' := (hc b).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right ht))
    refine (norm_add_le _ _).trans ((add_le_add hs hc').trans ?_)
    rw [Real.exp_add (u+t), mul_comm (exp (u+t))]
    simpa [add_mul] using mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (card B : ℝ)) (Real.exp_nonneg (u+t))
  have rr := r.recovers (by positivity) norm
  rw [show h + card B * (d : ℝ) * (u + card B) + card B * (d : ℝ) * t =
    h + card B * (d : ℝ) * (u+t+card B) by ring]
  by_cases hd : d = 0
  · obtain ⟨a, ha, he⟩ := rr
    refine ⟨a, ha, fun p hp => ?_⟩
    have g := he p hp
    rw [totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree = 0 by omega)] at g ⊢
    simpa only [eval_C] using g
  · obtain ⟨N, hN⟩ := r.inv_of_affine (by omega)
    have g := rr.affine N (-(N *ᵥ c))
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hN, Matrix.one_mulVec,
      add_neg_cancel_right] at g
    exact g
end
open Grid
theorem resolves_grid [Fintype B] [DecidableEq B] {ι : Type} [Fintype ι]
    {z : B → ι → ℂ} {h : ℝ} (hz : ∀ b, Tame h (z b)) {d : ℕ} (hd : d < card ι) :
    Resolves d (card B * (((d : ℝ)+1) * (2*h+3))) (fun i : B → ι => fun b => z b (i b)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show card (Fin (d+1)) ≤ card ι by rw [Fintype.card_fin]; exact hd)
  let u (b) := z b ∘ e
  have hu (b) : Tame h (u b) :=
    ⟨(hz b).nonneg, fun i => (hz b).norm_le (e i),
      fun i j ne => (hz b).sep (e i) (e j) (e.injective.ne ne)⟩
  apply Resolves.of_comp (fun i : B → Fin (d+1) => e ∘ i)
  intro t ht x hx
  refine ⟨fun i => eval x (mvL u i), ?_, ?_⟩
  · have g := sum_norm_eval_mvL hu ht hx
    rw [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      mul_add (card B : ℝ), ← mul_assoc _ (d : ℝ)] at g
    exact g
  · intro p hp
    have deg (b : B) : degreeOf b p < card (Fin (d+1)) := by
      rw [Fintype.card_fin]
      exact ((degreeOf_le_totalDegree p b).trans hp).trans_lt (Nat.lt_succ_self d)
    rw [← eval_mvL_interp (fun b => (hu b).injective) deg x]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
end Compiler.Samples
namespace Grid
theorem exists_uniform_tame {K ι B : Type*} [NormedField K] [Finite ι] [Finite B]
    {z : B → ι → K} (hz : ∀ b, Function.Injective (z b)) :
    ∃ h : ℝ, ∀ b, Tame h (z b) := by
  obtain ⟨u, hu⟩ := (Set.finite_range (fun i : B × ι => ‖z i.1 i.2‖)).bddAbove
  obtain ⟨v, hv⟩ := (Set.finite_range
    (fun i : B × ι × ι => -Real.log ‖z i.1 i.2.1 - z i.1 i.2.2‖)).bddAbove
  refine ⟨max 0 (max u v), fun b => ⟨le_max_left _ _, fun i => ?_, fun i j hij => ?_⟩⟩
  · refine le_trans ?_ (Real.add_one_le_exp _)
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact ((hu ⟨(b,i), rfl⟩).trans (le_max_left u v)).trans (le_max_right ..)
  · rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr
      (sub_ne_zero.mpr ((hz b).ne hij))), neg_le]
    exact ((hv ⟨(b,i,j), rfl⟩).trans (le_max_right u v)).trans (le_max_right ..)
theorem norm_natCast_sub_ge_one (i j : ℕ) (hij : i ≠ j) :
    1 ≤ ‖(i : ℂ) - j‖ := by
  rcases lt_or_gt_of_ne hij with lt|gt
  · rw [norm_sub_rev, ← Nat.cast_sub lt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt lt
  · rw [← Nat.cast_sub gt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt gt
theorem tame_natCast (n : ℕ) : Tame n (fun i : Fin n => (i.val : ℂ)) where
  nonneg := by positivity
  norm_le i := by
    rw [Complex.norm_natCast]
    exact (Nat.cast_le.mpr i.isLt.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  sep i j h := (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans
    (norm_natCast_sub_ge_one _ _ (mt Fin.ext h))
public def unitPoint (n : ℕ) (i : Fin n) : ℂ := (i.val : ℂ) / n
theorem unitPoint_norm {n : ℕ} (i : Fin n) : ‖unitPoint n i‖ ≤ 1 := by
  rw [unitPoint, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr i.isLt.le) (by positivity)
theorem unitPoint_tame (n : ℕ) : Tame n (unitPoint n) where
  nonneg := by positivity
  norm_le i := (unitPoint_norm i).trans (Real.one_le_exp (by positivity))
  sep i j h := by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    rw [unitPoint, unitPoint, ← sub_div, norm_div, Complex.norm_natCast, Real.exp_neg,
      ← one_div]
    exact div_le_div₀ (norm_nonneg _) (norm_natCast_sub_ge_one _ _ (mt Fin.ext h)) hn
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
end Grid
namespace Compiler.Samples
open Grid
variable {A B S T : Type}
theorem Resolves.lower [Fintype B] [Fintype S] {W : S → B → ℂ} {d D : ℕ} {h : ℝ}
    (r : Resolves D h W) (hd : d ≤ D) :
    Resolves d (h + card B * (((d : ℝ)+1) * (2*(d+1 : ℝ)+3))) W := by
  classical
  have rg := resolves_grid (B := B) (fun _ => unitPoint_tame (d+1))
    (d := d) (by simp)
  rw [Nat.cast_add, Nat.cast_one] at rg
  intro t ht x hx
  refine ((rg.recovers ht hx).trans (h' := h) (fun i => ?_)).mono le_rfl (by linarith)
  exact (r.recovers (x := fun b => unitPoint (d+1) (i b)) (t := 0) le_rfl
    (fun b => by rw [Real.exp_zero]; exact unitPoint_norm _)).mono hd (by simp)
private theorem submodule_param [Fintype B] (V : Submodule ℂ (B → ℂ)) (d : ℕ)
    (h : Module.finrank ℂ V ≤ d) :
    ∃ M : Matrix B (Fin d) ℂ, ∀ x ∈ V, ∃ y, M *ᵥ y = x := by
  let e := (Module.finBasis ℂ V).equivFun
  let p : (Fin d → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    LinearMap.pi fun i => LinearMap.proj (Fin.castLE h i)
  refine ⟨LinearMap.toMatrix' (V.subtype.comp (e.symm.toLinearMap.comp p)), ?_⟩
  intro x hx
  let y := Function.extend (Fin.castLE h) (e ⟨x,hx⟩) (fun _ => 0)
  refine ⟨y, ?_⟩
  have py : p y = e ⟨x,hx⟩ := funext fun i =>
    (Fin.castLE_injective h).extend_apply (e ⟨x,hx⟩) (fun _ => 0) i
  rw [LinearMap.toMatrix'_mulVec]
  change (e.symm (p y) : B → ℂ) = x
  rw [py, e.symm_apply_apply]
variable {G : Type} {W : S → B → ℂ} {d : ℕ} {g : ℝ}
theorem covered_of_submodules [Fintype B] [Fintype G]
    (V : G → Submodule ℂ (B → ℂ)) (c : G → B → ℂ)
    (h : ∀ j, Module.finrank ℂ (V j) ≤ d) (count : (card G : ℝ) ≤ g)
    (cover : ∀ i, ∃ j, W i - c j ∈ V j) :
    Covered d g W := by
  choose M hM using (fun j => submodule_param (V j) d (h j))
  refine ⟨G, inferInstance, count, M, c, fun i => ?_⟩
  obtain ⟨j, hj⟩ := cover i
  obtain ⟨y, hy⟩ := hM j _ hj
  exact ⟨j, y, (sub_eq_iff_eq_add.mp hy.symm)⟩
theorem covered_of_rank [Fintype B] [Fintype G] [Fintype A]
    (M : G → Matrix B A ℂ) (c : G → B → ℂ)
    (h : ∀ j, (M j).rank ≤ d) (count : (card G : ℝ) ≤ g)
    (cover : ∀ i, ∃ j x, W i = M j *ᵥ x + c j) :
    Covered d g W := by
  apply covered_of_submodules (fun j => (M j).mulVecLin.range) c h count
  intro i
  obtain ⟨j, x, hx⟩ := cover i
  exact ⟨j, x, (sub_eq_iff_eq_add.mpr hx).symm⟩
theorem Covered.mono [Fintype B] (r : Covered d g W) {d' : ℕ} {g' : ℝ}
    (hd : d ≤ d') (hg : g ≤ g') :
    Covered d' g' W := by
  obtain ⟨G, f, count, M, c, cover⟩ := r
  refine covered_of_rank M c (fun j => ?_) (count.trans hg) cover
  exact le_trans (by simpa using Matrix.rank_le_card_width (M j)) hd
theorem Covered.comp (r : Covered d g W) (f : T → S) :
    Covered d g (W ∘ f) := by
  obtain ⟨G, fin, count, M, c, cover⟩ := r
  exact ⟨G, fin, count, M, c, fun i => cover (f i)⟩
theorem covered_of_hyperplanes [Fintype B]
    (f : B → ℂ) (hf : f ≠ 0) (vals : Finset ℂ) (count : (vals.card : ℝ) ≤ g)
    (cover : ∀ i, f ⬝ᵥ W i ∈ vals) :
    Covered (card B - 1) g W := by
  classical
  let L := dotProductBilin ℂ ℂ f
  have surj : Function.Surjective L := by
    intro x
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
    refine ⟨Pi.single i (x / f i), ?_⟩
    change f ⬝ᵥ _ = x
    rw [dotProduct_single, mul_div_cancel₀]
    exact hi
  choose c hc using surj
  refine covered_of_submodules (fun _ : vals => L.ker) (fun x => c x) (fun _ => ?_)
    (by simpa using count) (fun i => ⟨⟨L (W i), cover i⟩, ?_⟩)
  · have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from fun x => ⟨c x, hc x⟩), finrank_top, Module.finrank_self,
      Module.finrank_pi] at h
    omega
  · change L (W i - c (L (W i))) = 0
    rw [map_sub, hc, sub_self]
end Compiler.Samples
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Core.Encode ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Compiler
open MvPolynomial
open Fintype (card)
open Real (exp)
theorem norm_extend {A B V : Type} [SeminormedAddCommGroup V]
    {h : ℝ} (f : A → B) (g : A → V)
    (hg : ∀ a, ‖g a‖ ≤ exp h) (b : B) :
    ‖Function.extend f g (fun _ => 0) b‖ ≤ exp h := by
  rw [Function.extend]
  split
  · exact hg _
  · rw [norm_zero]
    exact (Real.exp_pos _).le
namespace Spans
open PolyAction
variable {σ U : Type} {d : ℕ} {a : U → σ →₀ ℕ} (h : Spans d a)
public def letter (h : Spans d a) (m : Mon σ d) : U := (h m.val m.le).choose
theorem letter_val (m : Mon σ d) : a (h.letter m) = m.val := (h m.val m.le).choose_spec
theorem inj : Function.Injective h.letter := by
  intro m n e
  apply Mon.ext
  rw [← letter_val h, ← letter_val h, e]
public def encode (h : Spans d a) (p : MvPolynomial σ ℂ) : U → ℂ :=
  Function.extend h.letter (fun m => coeff m.val p) (fun _ => 0)
theorem norm_encode {p : MvPolynomial σ ℂ} {t : ℝ} (hp : ∀ m, ‖coeff m p‖ ≤ exp t)
    (u : U) : ‖h.encode p u‖ ≤ exp t :=
  norm_extend _ _ (fun _ => hp _) u
theorem decode [Finite σ] [Fintype U] {p : MvPolynomial σ ℂ} (hp : p.totalDegree ≤ d)
    (x : σ → ℂ) :
    ∑ u, powMon (a u) x * h.encode p u = eval x p := by
  rw [← coeffVec_dotProduct x hp]
  symm
  unfold dotProduct
  refine Fintype.sum_of_injective h.letter h.inj _ _ ?_ ?_
  · intro u hu
    rw [encode, Function.extend_apply' _ _ _ hu, mul_zero]
  · intro m
    rw [h.letter_val, encode, h.inj.extend_apply, mul_comm]
    rfl
end Spans
theorem norm_powMon_le_one {σ : Type} (m : σ →₀ ℕ) {x : σ → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖powMon m x‖ ≤ 1 := by
  rw [powMon, Finsupp.prod, norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx _)
namespace Setup
open Classical Grid
variable (s : Setup) {σ : Type}
public def shortFin (i : Fin s.k) : Fin (3*s.k) := ⟨i, by have := i.isLt; omega⟩
public def tiny (i : Fin s.k) := unitPoint (3*s.k) (s.shortFin i)
theorem tiny_tame : Tame ((3*s.k : ℕ) : ℝ) s.tiny where
  nonneg := by positivity
  norm_le i := (unitPoint_tame _).norm_le _
  sep i j h := (unitPoint_tame _).sep _ _ (fun e => by
    have t := congrArg Fin.val e
    exact h (Fin.ext t))
public def node (x : σ → Fin s.k) : σ → ℂ := fun i => s.tiny (x i)
theorem node_norm (x : σ → Fin s.k) (i : σ) : ‖s.node x i‖ ≤ 1 := unitPoint_norm _
public def zShift (z : s.ZGrid) (i : s.B) : Fin (3*s.k) :=
  ⟨(z i).val + s.k, by have := (z i).isLt; omega⟩
public def zNode (z : s.ZGrid) : s.B → ℂ := fun i => unitPoint _ (s.zShift z i)
theorem zNode_norm (z : s.ZGrid) (i) : ‖s.zNode z i‖ ≤ 1 := unitPoint_norm _
public def joint (x : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(x i).val + s.k, by have := (x i).isLt; omega⟩)
    (fun i => s.shortFin (y i))
public def diff (z : s.ZGrid) (w : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(s.zShift z i).val - (w i).val,
    (Nat.sub_le ..).trans_lt (s.zShift z i).isLt⟩)
    (fun i => s.shortFin (y i))
theorem joint_diff (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    s.diff z w t = s.joint x y ↔ z = s.plus x w ∧ t = y := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inl i))
      simp only [diff, joint, zShift, Sum.elim_inl] at hi
      apply Fin.ext
      change (z i).val = (x i).val + (w i).val
      have := (w i).isLt
      omega
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inr i))
      exact Fin.ext hi
  · rintro ⟨rfl,rfl⟩
    funext i
    cases i with
    | inr => rfl
    | inl i =>
      apply Fin.ext
      simp only [diff, joint, Sum.elim_inl, zShift, plus]
      omega
theorem query_diff (z : s.ZGrid) (w : s.XGrid) (t : s.YGrid) :
    Sum.elim (s.zNode z - s.node w) (s.node t) =
      fun i => unitPoint _ (s.diff z w t i) := by
  funext i
  cases i with
  | inr => rfl
  | inl i =>
    have le : (w i).val ≤ (s.zShift z i).val :=
      (w i).isLt.le.trans (Nat.le_add_left ..)
    simp only [Sum.elim_inl, Pi.sub_apply, zNode, unitPoint, node, tiny, shortFin, diff,
      Nat.cast_sub le, sub_div]
variable [Fintype σ]
public def pin (x : σ → Fin s.k) : MvPolynomial σ ℂ := mvL (fun _ => s.tiny) x
public def ask (x : s.XGrid) (y : s.YGrid) : MvPolynomial (s.B ⊕ s.H) ℂ :=
  mvL (fun _ => unitPoint _) (s.joint x y)
theorem pin_eval (x w : σ → Fin s.k) :
    eval (s.node w) (s.pin x) = if w = x then 1 else 0 :=
  eval_mvL_grid x (fun _ => s.tiny_tame.injective) w
theorem ask_eval (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    eval (Sum.elim (s.zNode z - s.node w) (s.node t)) (s.ask x y) =
      if z = s.plus x w ∧ t = y then 1 else 0 := by
  rw [s.query_diff]
  exact (eval_mvL_grid (s.joint x y) (fun _ => (unitPoint_tame _).injective) (s.diff z w t)).trans
    (if_congr (s.joint_diff ..) rfl rfl)
theorem pin_deg (x : σ → Fin s.k) :
    (s.pin x).totalDegree ≤ card σ * s.k := by
  refine (totalDegree_mvL _ x).trans ?_
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
theorem ask_deg (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ (s.b+s.h) * (3*s.k) := by
  refine (totalDegree_mvL _ (s.joint x y)).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
theorem pin_ok (y : s.YGrid) : (s.pin y).totalDegree ≤ s.degree :=
  (s.pin_deg y).trans
    (Nat.mul_le_mul_right _ (show s.h ≤ 4 * (s.b+s.h) by omega))
theorem combined_deg :
    s.b * s.k + (s.b+s.h) * (3*s.k) ≤ s.degree := by
  calc
    _ ≤ (s.b+s.h) * s.k + (s.b+s.h) * (3*s.k) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) le_rfl
    _ = _ := by unfold degree; ring
theorem ask_ok (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ s.degree :=
  (s.ask_deg x y).trans ((Nat.le_add_left ..).trans s.combined_deg)
theorem response (w x : s.XGrid) (y : s.YGrid) (z : s.ZGrid) (t : s.YGrid) :
    ∃ p : MvPolynomial s.B ℂ, p.totalDegree ≤ s.degree ∧
      ∀ u, eval u p = eval u (s.pin w) *
        eval (Sum.elim (s.zNode z - u) (s.node t)) (s.ask x y) := by
  let f : s.B ⊕ s.H → MvPolynomial s.B ℂ :=
    Sum.elim (fun i => C (s.zNode z i) - X i) (fun i => C (s.node t i))
  refine ⟨s.pin w * bind₁ f (s.ask x y), ?_, fun u => ?_⟩
  · have hf (i) : (f i).totalDegree ≤ 1 := by
      cases i with
      | inl => exact (totalDegree_sub _ _).trans (by simp)
      | inr => simp [f]
    have hg := totalDegree_bind₁_le hf (s.ask x y)
    rw [mul_one] at hg
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (s.pin_deg w) (hg.trans (s.ask_deg x y))).trans s.combined_deg)
  · have e : Sum.elim (s.zNode z - u) (s.node t) = fun i => eval u (f i) := by
      funext i
      cases i <;> simp [f]
    rw [map_mul, e]
    exact congrArg (_ * ·) (eval₂Hom_bind₁ (.id ℂ) u f _)
namespace Valid
variable {s} (v : s.Valid) {q : ℝ}
include v
theorem pin_cost (hq : 0 ≤ q) (y : s.YGrid) (m) :
    ‖coeff m (s.pin y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => s.tiny_tame) y m).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq v.slack_h (by omega))
theorem ask_cost (hq : 0 ≤ q) (x : s.XGrid) (y : s.YGrid) (m) :
    ‖coeff m (s.ask x y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => unitPoint_tame _) (s.joint x y) m).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq (by rw [Nat.cast_add]; exact v.slack_sum) le_rfl)
theorem base_cost (hq : 0 ≤ q) (w : s.XGrid)
    {u : s.B → ℂ} (hu : ∀ i, ‖u i‖ ≤ exp (q / s.k)) :
    ‖eval u (s.pin w)‖ ≤ exp (s.fee q) := by
  refine (norm_eval_mvL (fun _ => s.tiny_tame)
    (div_nonneg hq v.k_pos.le) hu w).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.sample_cost hq)
end Valid
end Setup
end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Function
variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}
public def piKVec [CommMonoid R] (v : ∀ i, μ i → R) (x : ∀ i, μ i) : R :=
  ∏ i, v i (x i)
section
variable [CommMonoid R]
theorem piKVec_apply (v : ∀ i, μ i → R) (x : ∀ i, μ i) :
    piKVec v x = ∏ i, v i (x i) := rfl
theorem piKVec_mul (v w : ∀ i, μ i → R) :
    piKVec (fun i => v i * w i) = piKVec v * piKVec w := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_row (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).row x = piKVec (fun i => (A i).row (x i)) := rfl
theorem piKronecker_col (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).col x = piKVec (fun i => (A i).col (x i)) := rfl
theorem piKronecker_transpose (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᵀ) = (piKronecker A)ᵀ := rfl
theorem piKronecker_vecMulVec (v : ∀ i, μ i → R) (w : ∀ i, ν i → R) :
    piKronecker (fun i => vecMulVec (v i) (w i)) = vecMulVec (piKVec v) (piKVec w) := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul (c : ι → R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c i • v i) = (∏ i, c i) • piKVec v := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul_const (c : R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c • v i) = (c ^ Fintype.card ι) • piKVec v := by
  rw [piKVec_smul, Finset.prod_const, Finset.card_univ]
theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]
theorem piKVec_star [StarMul R] (v : ∀ i, μ i → R) :
    piKVec (fun i => star (v i)) = star (piKVec v) := by
  funext
  exact (star_prod _ _).symm
theorem piKronecker_conjTranspose [StarMul R] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᴴ) = (piKronecker A)ᴴ := by
  ext
  exact (star_prod _ _).symm
theorem piKVec_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (v : ∀ i, μ i → R) (f : F) :
    piKVec (fun i => f ∘ v i) = f ∘ piKVec v := by
  funext
  exact (map_prod f _ _).symm
theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm
theorem piKVec_comp (v : ∀ i, μ i → R) (f : ∀ i, ν i → μ i) :
    piKVec (fun i => v i ∘ f i) = (piKVec v) ∘ (fun x i => f i (x i)) := rfl
theorem piKronecker_submatrix {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (f : ∀ i, μ' i → μ i) (g : ∀ i, ν' i → ν i) :
    piKronecker (fun i => (A i).submatrix (f i) (g i)) =
      (piKronecker A).submatrix (fun x i => f i (x i)) (fun x i => g i (x i)) := rfl
theorem piKronecker_reindex {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ∀ i, μ i ≃ μ' i) (e' : ∀ i, ν i ≃ ν' i) :
    piKronecker (fun i => reindex (e i) (e' i) (A i)) =
      reindex (Equiv.piCongrRight e) (Equiv.piCongrRight e') (piKronecker A) := rfl
theorem piKVec_equiv {ι' : Type*} [Fintype ι'] (v : ∀ i, μ i → R) (e : ι' ≃ ι) :
    piKVec (fun i => v (e i)) = (piKVec v) ∘ e.piCongrLeft μ := by
  funext x
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => v i (x i))
theorem piKronecker_equiv {ι' : Type*} [Fintype ι'] (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ι' ≃ ι) :
    piKronecker (fun i => A (e i)) =
      (piKronecker A).submatrix (e.piCongrLeft μ) (e.piCongrLeft ν) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  obtain ⟨y, rfl⟩ := (e.piCongrLeft ν).symm.surjective y
  rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => A i (x i) (y i))
theorem piKVec_unique [Unique ι] (v : ∀ i, μ i → R) :
    piKVec v = v default ∘ Equiv.piUnique μ := by
  funext
  exact Fintype.prod_unique _
theorem piKronecker_unique [Unique ι] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A = (A default).submatrix (Equiv.piUnique μ) (Equiv.piUnique ν) := by
  ext
  exact Fintype.prod_unique _
theorem piKVec_sum_type {ι' : Type*} [Fintype ι'] {μ : ι ⊕ ι' → Type*}
    (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i => v (.inl i)) (fun i => x (.inl i)) *
      piKVec (fun i => v (.inr i)) (fun i => x (.inr i)) :=
  Fintype.prod_sum_type _
theorem piKronecker_sum_type {ι' : Type*} [Fintype ι'] {μ ν : ι ⊕ ι' → Type*}
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i => A (.inl i)))
        (piKronecker (fun i => A (.inr i)))).submatrix
          (Equiv.sumPiEquivProdPi μ) (Equiv.sumPiEquivProdPi ν) := by
  ext
  exact Fintype.prod_sum_type _
theorem piKVec_subtype (p : ι → Prop) [DecidablePred p] (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i : {i // p i} => v i) (fun i => x i) *
      piKVec (fun i : {i // ¬ p i} => v i) (fun i => x i) :=
  (Fintype.prod_subtype_mul_prod_subtype p _).symm
theorem piKronecker_subtype (p : ι → Prop) [DecidablePred p]
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i : {i // p i} => A i))
        (piKronecker (fun i : {i // ¬ p i} => A i))).submatrix
          (Equiv.piEquivPiSubtypeProd p μ) (Equiv.piEquivPiSubtypeProd p ν) := by
  ext
  exact (Fintype.prod_subtype_mul_prod_subtype p _).symm
variable [DecidableEq ι]
theorem piKVec_split (v : ∀ i, μ i → R) (i) (x) :
    piKVec v x = v i (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKronecker_split (A : ∀ i, Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKVec_update (v : ∀ i, μ i → R) (i w) (x) :
    piKVec (update v i w) x = w (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) := by
  rw [piKVec_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update v i w j) = (fun j : {j // j ≠ i} => v j) from
      funext fun j => update_of_ne j.prop ..]
theorem piKronecker_update (A : ∀ i, Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  rw [piKronecker_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update A i B j) = (fun j : {j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]
end
section
variable [CommMonoidWithZero R]
theorem piKVec_eq_zero (v : ∀ i, μ i → R) {i} (h : v i = 0) : piKVec v = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h (x i))
theorem piKronecker_eq_zero (A : ∀ i, Matrix (μ i) (ν i) R) {i} (h : A i = 0) :
    piKronecker A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M => M (x i) (y i)) h)
theorem piKVec_single [∀ i, DecidableEq (μ i)] (x : ∀ i, μ i) (c : ι → R) :
    piKVec (μ := μ) (fun i => Pi.single (x i) (c i)) = Pi.single x (∏ i, c i) := by
  funext
  simp only [piKVec_apply, Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff]
@[simp] theorem piKVec_one : piKVec (fun _ => 1 : ∀ i, μ i → R) = 1 := by
  funext
  exact Finset.prod_const_one
theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]
@[simp] theorem piKronecker_one [∀ i, DecidableEq (μ i)] :
    piKronecker (fun i => (1 : Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]
end
section
variable [CommSemiring R]
public def piKVecMulti : MultilinearMap R (fun i => μ i → R) ((∀ i, μ i) → R) where
  toFun := piKVec
  map_update_add' _ _ _ _ := by
    funext
    simp only [Pi.add_apply, piKVec_update, add_mul]
  map_update_smul' _ _ _ _ := by
    funext
    simp only [Pi.smul_apply, piKVec_update, smul_mul_assoc]
theorem piKVecMulti_apply (v : ∀ i, μ i → R) : piKVecMulti v = piKVec v := rfl
public def piKroneckerMulti : MultilinearMap R (fun i => Matrix (μ i) (ν i) R)
    (Matrix (∀ i, μ i) (∀ i, ν i) R) where
  toFun := piKronecker
  map_update_add' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact add_mul _ _ _
  map_update_smul' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact mul_assoc _ _ _
theorem piKroneckerMulti_apply (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKroneckerMulti A = piKronecker A := rfl
variable [DecidableEq ι]
theorem piKVec_dotProduct [∀ i, Fintype (μ i)] (v w : ∀ i, μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, piKVec_apply]
theorem piKronecker_mulVec [∀ i, Fintype (ν i)]
    (A : ∀ i, Matrix (μ i) (ν i) R) (v : ∀ i, ν i → R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i) := by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v
theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))
theorem piKronecker_mul [∀ i, Fintype (ν i)] (A : ∀ i, Matrix (μ i) (ν i) R)
    (B : ∀ i, Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i * B i) = piKronecker A * piKronecker B := by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm
variable [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
public def piKroneckerHom : (∀ i, Matrix (μ i) (μ i) R) →*
    Matrix (∀ i, μ i) (∀ i, μ i) R where
  toFun := piKronecker
  map_one' := piKronecker_one
  map_mul' := piKronecker_mul
theorem piKroneckerHom_apply (A : ∀ i, Matrix (μ i) (μ i) R) :
    piKroneckerHom A = piKronecker A := rfl
theorem piKronecker_pow (A : ∀ i, Matrix (μ i) (μ i) R) (n : ℕ) :
    piKronecker (fun i => A i ^ n) = piKronecker A ^ n :=
  map_pow piKroneckerHom A n
theorem isUnit_piKronecker {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom
end
theorem piKronecker_inv [CommRing R] [DecidableEq ι] [∀ i, Fintype (μ i)]
    [∀ i, DecidableEq (μ i)] {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    piKronecker (fun i => (A i)⁻¹) = (piKronecker A)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← piKronecker_mul, ← piKronecker_one]
  congr 1
  funext i
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA i))
section Tensor
open Module PiTensorProduct
variable [CommSemiring R]
variable {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]
theorem piKVec_repr (b : ∀ i, Basis (μ i) R (M i)) (x : ∀ i, M i) :
    piKVec (fun i => ⇑((b i).repr (x i))) =
      (Basis.piTensorProduct b).repr (PiTensorProduct.tprod R x) := by
  funext
  exact (Basis.piTensorProduct_repr_tprod_apply b x _).symm
theorem piKronecker_toMatrix [DecidableEq ι] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
    [∀ i, Finite (ν i)] (b : ∀ i, Basis (μ i) R (M i)) (c : ∀ i, Basis (ν i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    piKronecker (fun i => LinearMap.toMatrix (b i) (c i) (f i)) =
      LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct c)
        (PiTensorProduct.map f) := by
  ext
  simp only [piKronecker_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
variable [∀ i, Finite (μ i)]
public def piKVecEquiv :
    (PiTensorProduct R (fun i => μ i → R)) ≃ₗ[R] ((∀ i, μ i) → R) :=
  (Basis.piTensorProduct (fun i => Pi.basisFun R (μ i))).equivFun
theorem piKVecEquiv_tprod (v : ∀ i, μ i → R) :
    piKVecEquiv (PiTensorProduct.tprod R v) = piKVec v := by
  rw [piKVecEquiv, Basis.equivFun_apply]
  funext
  simp only [Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, piKVec_apply]
theorem piKVecEquiv_symm_piKVec (v : ∀ i, μ i → R) :
    piKVecEquiv.symm (piKVec v) = PiTensorProduct.tprod R v := by
  rw [← piKVecEquiv_tprod, LinearEquiv.symm_apply_apply]
variable {E : Type*} [AddCommMonoid E] [Module R E]
public def piKVecLift : MultilinearMap R (fun i => μ i → R) E ≃ₗ[R] (((∀ i, μ i) → R) →ₗ[R] E) :=
  PiTensorProduct.lift.trans (piKVecEquiv.arrowCongr (LinearEquiv.refl _ _))
theorem piKVecLift_piKVec (f : MultilinearMap R (fun i => μ i → R) E) (v : ∀ i, μ i → R) :
    piKVecLift f (piKVec v) = f v := by
  change PiTensorProduct.lift f (piKVecEquiv.symm _) = _
  rw [piKVecEquiv_symm_piKVec, PiTensorProduct.lift.tprod]
theorem piKVecLift_symm_apply (f : ((∀ i, μ i) → R) →ₗ[R] E) (v : ∀ i, μ i → R) :
    piKVecLift.symm f v = f (piKVec v) := by
  rw [← piKVecLift_piKVec, LinearEquiv.apply_symm_apply]
theorem piKVec_ext {f g : ((∀ i, μ i) → R) →ₗ[R] E}
    (h : ∀ v, f (piKVec v) = g (piKVec v)) : f = g := by
  apply piKVecLift.symm.injective
  exact MultilinearMap.ext fun v => by rw [piKVecLift_symm_apply, piKVecLift_symm_apply, h]
theorem piKVec_basisFun (x : ∀ i, μ i) :
    piKVec (fun i => Pi.basisFun R _ (x i)) = Pi.basisFun R _ x := by
  classical
  simp [Pi.basisFun_apply, piKVec_single]
theorem span_piKVec :
    Submodule.span R (Set.range (piKVec (μ := μ) (R := R))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun R _).span_eq]
  exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, piKVec_basisFun x⟩)
theorem piKVec_induction {motive : ((∀ i, μ i) → R) → Prop} (x : (∀ i, μ i) → R)
    (pure : ∀ v, motive (piKVec v))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x)) :
    motive x :=
  Submodule.span_induction (p := fun x _ => motive x)
    (by rintro _ ⟨v, rfl⟩; exact pure v)
    zero (fun x y _ _ => add x y) (fun c x _ => smul c x)
    (show x ∈ Submodule.span R (Set.range piKVec) by rw [span_piKVec]; trivial)
end Tensor
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Chain ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
section
variable {m n : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [DecidableEq (m 0)] [DecidableEq (n 0)]
variable {K L : Type}
export MumfordTate.L (msteps)
section
variable [Semiring K] (A : ∀ i, Matrix (m (i+1)) (m i) K)
theorem msteps_zero : msteps A 0 = 1 := rfl
theorem msteps_succ (i : ℕ) : msteps A (i+1) = A i * msteps A i := rfl
theorem msteps_add (a b : ℕ) [DecidableEq (m a)] :
    msteps A (a+b) =
      msteps (V:=fun i => m (a+i)) (fun i => A (a+i)) b * msteps A a := by
  induction b with
  | zero => simp [msteps_zero]
  | succ b ih =>
    change msteps A (a+b+1) = _
    rw [msteps_succ, msteps_succ, Matrix.mul_assoc, ih]
variable {A} {k : ℕ}
theorem msteps_congr {B : ∀ i, Matrix (m (i+1)) (m i) K}
    (h : ∀ i < k, A i = B i) :
    msteps A k = msteps B k := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, h _ (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]
theorem msteps_comm {B : ∀ i, Matrix (n (i+1)) (n i) K}
    (C : ∀ i, Matrix (n i) (m i) K)
    (h : ∀ i < k, C (i+1) * A i = B i * C i) :
    C k * msteps A k = msteps B k * C 0 := by
  induction k with
  | zero => simp [msteps_zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, ← Matrix.mul_assoc, h _ (Nat.lt_succ_self _),
        Matrix.mul_assoc, ih (fun i hi => h i (by omega)), Matrix.mul_assoc]
end
section
open Finset
variable {A B : ∀ i, Matrix (m (i+1)) (m i) K} {a r : ℕ → ℝ} {k : ℕ}
theorem LowRank.msteps_sub_msteps [Field K]
    (h : ∀ i < k, LowRank (r i) (A i - B i)) :
    LowRank (∑ i ∈ range k, r i) (msteps A k - msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, LowRank.zero]
  | succ k ih =>
    rw [msteps_succ, msteps_succ, sum_range_succ, add_comm _ (r k)]
    exact (h k (by omega)).mul_sub_mul (ih fun i hi => h i (by omega))
variable [NormedField K]
theorem MatSmall.msteps
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ range k, (a i + log (Fintype.card (m i)))) (msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, MatSmall.one]
  | succ k ih =>
    rw [msteps_succ, sum_range_succ]
    refine ((h k (by omega)).mul (ih fun i hi => h i (by omega))).mono ?_
    rw [add_comm (a k), add_assoc]
theorem Near.msteps {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ i < k, Near (r i) (a i - c) (A i) (B i))
    (ha : ∀ i < k, MatSmall (a i) (A i)) :
    Near (∑ i ∈ range k, r i)
      ((∑ i ∈ range k, (a i + log (Fintype.card (m i)) + 2)) - c)
      (msteps A k) (msteps B k) := by
  induction k with
  | zero => simp [msteps_zero, Near.refl]
  | succ k ih =>
    specialize ih (fun i hi => h i (by omega)) (fun i hi => ha i (by omega))
    rw [msteps_succ, msteps_succ, sum_range_succ, sum_range_succ]
    have he := Nat.lt_succ_self k
    refine ((h k he).mul_precision ih (ha k he) ?_ hc).mono (add_comm ..).le ?_
    · refine (MatSmall.msteps (fun i hi => ha i (by omega))).mono ?_
      exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (by norm_num))
    · rw [add_comm (a k)]; simp only [add_assoc, le_refl]
theorem msteps_small {a d : ℝ} (h : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    MatSmall (k * (a+d)) (msteps A k) := by
  refine (MatSmall.msteps h).mono ?_
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) ≤ a + d :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
theorem msteps_near {a d r c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i < k, Near r (a-c) (A i) (B i))
    (ha : ∀ i < k, MatSmall a (A i))
    (hd : ∀ i < k, log (Fintype.card (m i)) ≤ d) :
    Near (k*r) (k * (a+d+2) - c) (msteps A k) (msteps B k) := by
  refine (Near.msteps hc h ha).mono (by simp) (sub_le_sub ?_ le_rfl)
  have hs : ∀ i ∈ range k, a + log (Fintype.card (m i)) + 2 ≤ a + d + 2 :=
    fun i hi => by gcongr; exact hd i (mem_range.mp hi)
  simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hs
end
end
section list
variable {K : Type*}
variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}
theorem LowRank.list_prod_sub [Field K]
    (h : ∀ x ∈ l, LowRank r (A x - B x)) :
    LowRank (l.length*r) ((l.map A).prod - (l.map B).prod) := by
  induction l with
  | nil => simp [LowRank.zero]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact h.1.mul_sub_mul (ih h.2)
variable [NormedField K]
theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]
theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]
end list
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Coords ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]
namespace Coord
section
variable [Semiring K]
public def of [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) (B : Matrix n m K)
    (h : A * B = 1) (h' : B * A = 1) : Coord m n K where
  mat := A
  inv := B
  mat_inv := by intro; rw [h]; congr; exact Subsingleton.elim ..
  inv_mat := by intro; rw [h']; congr; exact Subsingleton.elim ..
theorem ext {G H : Coord m n K} (h : G.mat = H.mat) : G = H := by
  classical
  have e : G.inv = H.inv := by
    rw [← Matrix.mul_one G.inv, ← H.mat_inv, ← Matrix.mul_assoc, ← h,
        inv_mat, Matrix.one_mul]
  cases G; cases H
  exact Coord.mk.injEq .. |>.mpr ⟨h, e⟩
variable (G : Coord m n K)
@[simp] theorem symm_mat : G.symm.mat = G.inv := rfl
@[simp] theorem symm_inv : G.symm.inv = G.mat := rfl
@[simp] theorem symm_symm : G.symm.symm = G := rfl
theorem comp_mat (H : Coord n p K) :
    (G.comp H).mat = G.mat * H.mat := rfl
theorem comp_inv (H : Coord n p K) :
    (G.comp H).inv = H.inv * G.inv := rfl
theorem comp_symm_eq (H : Coord n p K) :
    (G.comp H).symm = H.symm.comp G.symm := rfl
theorem comp_assoc (H : Coord n p K) (J : Coord p q K) :
    (G.comp H).comp J = G.comp (H.comp J) :=
  ext (Matrix.mul_assoc ..)
variable (K) in
public def perm (e : n ≃ m) : Coord m n K where
  mat := basisMap K e
  inv := basisMap K e.symm
  mat_inv := by intro; rw [← basisMap_comp]; simp
  inv_mat := by intro; rw [← basisMap_comp]; simp
@[simp] theorem perm_mat (e : n ≃ m) : (perm K e).mat = basisMap K e := rfl
@[simp] theorem perm_inv (e : n ≃ m) : (perm K e).inv = basisMap K e.symm := rfl
variable (K m) in
public def refl : Coord m m K := perm K (.refl _)
@[simp]
theorem perm_symm (e : n ≃ m) : (perm K e).symm = perm K e.symm := rfl
theorem perm_trans (e : n ≃ m) (f : m ≃ p) :
    perm K (e.trans f) = (perm K f).comp (perm K e) :=
  ext (basisMap_comp K f e)
@[simp] theorem refl_mat [DecidableEq m] : (refl K m).mat = 1 := basisMap_id _
@[simp] theorem refl_inv [DecidableEq m] : (refl K m).inv = 1 := basisMap_id _
@[simp] theorem refl_symm : (refl K m).symm = refl K m := rfl
@[simp] theorem refl_comp : (refl K m).comp G = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.one_mul]
@[simp] theorem comp_refl : G.comp (refl K n) = G := by
  classical
  apply ext; rw [comp_mat, refl_mat, Matrix.mul_one]
@[simp] theorem comp_symm : G.comp G.symm = refl K m := by
  classical
  apply ext; rw [comp_mat, symm_mat, mat_inv, refl_mat]
@[simp] theorem symm_comp : G.symm.comp G = refl K n := G.symm.comp_symm
variable (H : Coord p q K)
theorem comp_change (G' : Coord n r K) (H' : Coord q s K)
    (A : Matrix r s K) :
    (G.comp G').change (H.comp H') A = G.change H (G'.change H' A) := by
  simp only [change, comp_mat, comp_inv, Matrix.mul_assoc]
@[simp] theorem refl_change (A : Matrix m n K) :
    (refl K m).change (refl K n) A = A := by
  classical
  simp [change]
@[simp] theorem change_symm_change (A : Matrix m p K) :
    G.change H (G.symm.change H.symm A) = A := by
  rw [← comp_change, comp_symm, comp_symm, refl_change]
@[simp] theorem symm_change_change (A : Matrix n q K) :
    G.symm.change H.symm (G.change H A) = A :=
  G.symm.change_symm_change H.symm A
theorem change_eq_iff (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ A = G.symm.change H.symm B := by
  constructor <;> rintro rfl <;> simp
theorem change_mul_mat (A : Matrix n q K) :
    G.change H A * H.mat = G.mat * A := by
  classical
  rw [change, Matrix.mul_assoc, inv_mat, Matrix.mul_one]
theorem change_eq_iff_comm (A : Matrix n q K) (B : Matrix m p K) :
    G.change H A = B ↔ G.mat * A = B * H.mat := by
  classical
  constructor
  · rintro rfl; rw [change_mul_mat]
  · intro h; rw [change, h, Matrix.mul_assoc, mat_inv, Matrix.mul_one]
theorem perm_change (e : n ≃ m) (f : q ≃ p) (A : Matrix n q K) :
    (perm K e).change (perm K f) A = reindex e f A := by
  rw [change, perm_mat, perm_inv, basisMap_mul, mul_basisMap]
  rfl
@[simp]
theorem change_one [DecidableEq m] [DecidableEq n] :
    G.change G 1 = 1 := by simp [change]
theorem change_mul (J : Coord r s K) (A : Matrix n q K) (B : Matrix q s K) :
    G.change J (A * B) = G.change H A * H.change J B := by
  rw [change_eq_iff_comm, Matrix.mul_assoc, change_mul_mat, ← Matrix.mul_assoc _ _ B,
      ← Matrix.mul_assoc, change_mul_mat]
theorem change_list_prod [DecidableEq m] [DecidableEq n] (l : List ι)
    (A : ι → Matrix n n K) :
    G.change G (l.map A).prod = (l.map fun i => G.change G (A i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
                        G.change_mul G, ih]
@[simp] theorem change_zero : G.change H 0 = 0 := by simp [change]
theorem change_add (A B : Matrix n q K) :
    G.change H (A + B) = G.change H A + G.change H B := by
  simp only [change, Matrix.mul_add, Matrix.add_mul]
theorem change_sum (t : Finset ι) (A : ι → Matrix n q K) :
    G.change H (∑ i ∈ t, A i) = ∑ i ∈ t, G.change H (A i) := by
  simp only [change, Matrix.mul_sum, Matrix.sum_mul]
variable [Semiring L] {F : Type*} [FunLike F K L] [RingHomClass F K L]
public def map (σ : F) : Coord m n L where
  mat := G.mat.map σ
  inv := G.inv.map σ
  mat_inv := by intro; rw [← Matrix.map_mul, mat_inv, Matrix.map_one] <;> simp
  inv_mat := by intro; rw [← Matrix.map_mul, inv_mat, Matrix.map_one] <;> simp
@[simp] theorem map_mat (σ : F) : (G.map σ).mat = G.mat.map σ := rfl
@[simp] theorem map_inv (σ : F) : (G.map σ).inv = G.inv.map σ := rfl
theorem map_change (A : Matrix n q K) (σ : F) :
    (G.change H A).map σ = (G.map σ).change (H.map σ) (A.map σ) := by
  rw [change, Matrix.map_mul, Matrix.map_mul]
  rfl
end
theorem change_msteps {R : Type} [Semiring R]
    {μ ν : ℕ → Type} [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    [DecidableEq (μ 0)] [DecidableEq (ν 0)]
    (G : ∀ i, Coord (μ i) (ν i) R)
    (A : ∀ i, Matrix (ν (i+1)) (ν i) R) (k : ℕ) :
    (G k).change (G 0) (msteps A k) =
      msteps (fun i => (G (i+1)).change (G i) (A i)) k := by
  rw [change_eq_iff_comm]
  apply msteps_comm (fun i => (G i).mat)
  exact fun i _ => ((G _).change_mul_mat (G _) (A i)).symm
theorem change_sub [Ring K] (G : Coord m n K) (H : Coord p q K)
    (A B : Matrix n q K) :
    G.change H (A - B) = G.change H A - G.change H B := by
  simp only [change, Matrix.mul_sub, Matrix.sub_mul]
section
variable [CommSemiring K]
public def toLinearEquiv (G : Coord m n K) : (n → K) ≃ₗ[K] (m → K) :=
  LinearEquiv.ofLinearMap G.mat.mulVecLin G.inv.mulVecLin
    (by classical rw [← mulVecLin_mul, mat_inv, mulVecLin_one])
    (by classical rw [← mulVecLin_mul, inv_mat, mulVecLin_one])
theorem toLinearEquiv_apply (G : Coord m n K) (v : n → K) :
    G.toLinearEquiv v = G.mat *ᵥ v := rfl
public def equivLinearEquiv [DecidableEq m] [DecidableEq n] :
    Coord m n K ≃ ((n → K) ≃ₗ[K] (m → K)) where
  toFun := toLinearEquiv
  invFun f := of (LinearMap.toMatrix' f) (LinearMap.toMatrix' f.symm)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
    (by rw [← LinearMap.toMatrix'_comp]; simp)
  left_inv G := ext (LinearMap.toMatrix'_toLin' G.mat)
  right_inv f := LinearEquiv.ext fun v =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f.toLinearMap) v
theorem card [StrongRankCondition K] (G : Coord m n K) :
    Fintype.card m = Fintype.card n := by
  simpa using G.toLinearEquiv.finrank_eq.symm
theorem change_smul (G : Coord m n K) (H : Coord p q K)
    (a : K) (A : Matrix n q K) :
    G.change H (a • A) = a • G.change H A := by
  rw [change, change, Matrix.mul_smul, Matrix.smul_mul]
public def kronecker (G : Coord m n K) (H : Coord p q K) :
    Coord (m × p) (n × q) K := by
  classical
  exact of (G.mat ⊗ₖ H.mat) (G.inv ⊗ₖ H.inv)
    (by rw [← mul_kronecker_mul, mat_inv, mat_inv, one_kronecker_one])
    (by rw [← mul_kronecker_mul, inv_mat, inv_mat, one_kronecker_one])
@[simp] theorem kronecker_mat (G : Coord m n K) (H : Coord p q K) : (G.kronecker H).mat = G.mat ⊗ₖ H.mat := rfl
@[simp] theorem kronecker_inv (G : Coord m n K) (H : Coord p q K) : (G.kronecker H).inv = G.inv ⊗ₖ H.inv := rfl
theorem kronecker_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (J : Coord r s K) (I : Coord t u K)
    (A : Matrix n s K) (B : Matrix q u K) :
    (G.kronecker H).change (J.kronecker I) (A ⊗ₖ B) =
      G.change J A ⊗ₖ H.change I B := by
  simp only [change, kronecker_mat, kronecker_inv, mul_kronecker_mul]
theorem kronecker_comp (G : Coord m n K) (H : Coord p q K)
    (J : Coord n r K) (I : Coord q s K) :
    (G.kronecker H).comp (J.kronecker I) =
      (G.comp J).kronecker (H.comp I) :=
  ext (mul_kronecker_mul ..).symm
public def transpose (G : Coord m n K) : Coord n m K where
  mat := G.matᵀ
  inv := G.invᵀ
  mat_inv := by intro; rw [← transpose_mul, inv_mat, transpose_one]
  inv_mat := by intro; rw [← transpose_mul, mat_inv, transpose_one]
@[simp] theorem transpose_mat (G : Coord m n K) : G.transpose.mat = G.matᵀ := rfl
@[simp] theorem transpose_inv (G : Coord m n K) : G.transpose.inv = G.invᵀ := rfl
theorem transpose_change (G : Coord m n K) (H : Coord p q K)
    (A : Matrix n q K) :
    (G.change H A)ᵀ = H.symm.transpose.change G.symm.transpose Aᵀ := by
  rw [change, transpose_mul, transpose_mul, ← Matrix.mul_assoc]; rfl
end
section
variable [Semiring K]
public def ofUnits [DecidableEq m] (U : (Matrix m m K)ˣ) : Coord m m K :=
  of U (↑U⁻¹) U.mul_inv U.inv_mul
@[simp] theorem ofUnits_mat [DecidableEq m] (U : (Matrix m m K)ˣ) : (ofUnits U).mat = U := rfl
@[simp] theorem ofUnits_inv [DecidableEq m] (U : (Matrix m m K)ˣ) : (ofUnits U).inv = (↑U⁻¹) := rfl
public def units [DecidableEq m] (G : Coord m m K) : (Matrix m m K)ˣ :=
  ⟨G.mat, G.inv, G.mat_inv, G.inv_mat⟩
variable [DecidableEq ι] [Fintype ι]
public def blockDiagonal (G : ι → Coord m n K) : Coord (m × ι) (n × ι) K := by
  classical
  refine of (Matrix.blockDiagonal fun i => (G i).mat)
    (Matrix.blockDiagonal fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem blockDiagonal_mat (G : ι → Coord m n K) : (blockDiagonal G).mat = Matrix.blockDiagonal (fun i => (G i).mat) := rfl
@[simp] theorem blockDiagonal_inv (G : ι → Coord m n K) : (blockDiagonal G).inv = Matrix.blockDiagonal (fun i => (G i).inv) := rfl
theorem blockDiagonal_change (G : ι → Coord m n K) (H : ι → Coord p q K)
    (A : ι → Matrix n q K) :
    (blockDiagonal G).change (blockDiagonal H) (Matrix.blockDiagonal A) =
      Matrix.blockDiagonal (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal_mat, blockDiagonal_inv,
    ← blockDiagonal_mul, ← blockDiagonal_mul]; rfl
variable {μ ν ρ τ : ι → Type*}
  [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
  [∀ i, Fintype (ρ i)] [∀ i, Fintype (τ i)]
public def blockDiagonal' (G : ∀ i, Coord (μ i) (ν i) K) :
    Coord (Σ i, μ i) (Σ i, ν i) K := by
  classical
  refine of (Matrix.blockDiagonal' fun i => (G i).mat)
    (Matrix.blockDiagonal' fun i => (G i).inv) ?_ ?_
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem blockDiagonal'_mat (G : ∀ i, Coord (μ i) (ν i) K) : (blockDiagonal' G).mat = Matrix.blockDiagonal' (fun i => (G i).mat) := rfl
@[simp] theorem blockDiagonal'_inv (G : ∀ i, Coord (μ i) (ν i) K) : (blockDiagonal' G).inv = Matrix.blockDiagonal' (fun i => (G i).inv) := rfl
theorem blockDiagonal'_change (G : ∀ i, Coord (μ i) (ν i) K)
    (H : ∀ i, Coord (ρ i) (τ i) K) (A : ∀ i, Matrix (ν i) (τ i) K) :
    (blockDiagonal' G).change (blockDiagonal' H) (Matrix.blockDiagonal' A) =
      Matrix.blockDiagonal' (fun i => (G i).change (H i) (A i)) := by
  rw [change, blockDiagonal'_mat, blockDiagonal'_inv,
    ← blockDiagonal'_mul, ← blockDiagonal'_mul]; rfl
end
section
variable [Field K]
public def ofRightInv [DecidableEq m] (A B : Matrix m m K) (h : A * B = 1) :
    Coord m m K :=
  of A B h (mul_eq_one_comm.mp h)
public def diagonal [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) :
    Coord m m K :=
  ofRightInv (Matrix.diagonal f) (Matrix.diagonal fun i => (f i)⁻¹)
    (by rw [diagonal_mul_diagonal]; simp [hf])
@[simp] theorem diagonal_mat [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) : (diagonal f hf).mat = Matrix.diagonal f := rfl
@[simp] theorem diagonal_inv [DecidableEq m] (f : m → K) (hf : ∀ i, f i ≠ 0) : (diagonal f hf).inv = Matrix.diagonal fun i => (f i)⁻¹ := rfl
theorem diagonal_change_apply [DecidableEq m] [DecidableEq n]
    (f : m → K) (g : n → K) (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (A : Matrix m n K) (i j) :
    (diagonal f hf).change (diagonal g hg) A i j = f i * A i j * (g j)⁻¹ := by
  rw [change, diagonal_mat, diagonal_inv, mul_diagonal, diagonal_mul]
theorem rank_change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) :
    (G.change H A).rank = A.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · conv_lhs => rw [← G.symm_change_change H A]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
end
section
variable [Fintype ι] [DecidableEq ι]
theorem kronecker_refl [CommSemiring K] (G : Coord m n K) :
    G.kronecker (refl K ι) = blockDiagonal (fun _ => G) := by
  apply ext; rw [kronecker_mat, refl_mat, kronecker_one]; rfl
theorem blockDiagonal_diagonal [Field K] [DecidableEq m] (d : ι → m → K)
    (hd : ∀ i x, d i x ≠ 0) :
    blockDiagonal (fun i => diagonal (d i) (hd i)) =
      diagonal (fun x : m × ι => d x.2 x.1) (fun x => hd x.2 x.1) :=
  ext (Matrix.blockDiagonal_diagonal d)
theorem blockDiagonal_comp [Semiring K] (G : ι → Coord m n K) (H : ι → Coord n p K) :
    blockDiagonal (fun i => (G i).comp (H i)) =
      (blockDiagonal G).comp (blockDiagonal H) :=
  ext (blockDiagonal_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
end Coord
omit [Fintype m] [Fintype r] [Fintype p] [Fintype s] in
theorem reindex_mul [Semiring K] (e : m ≃ p) (f : n ≃ q) (g : r ≃ s)
    (A : Matrix m n K) (B : Matrix n r K) :
    reindex e g (A * B) = reindex e f A * reindex f g B :=
  (submatrix_mul_equiv A B _ f.symm _).symm
omit [Fintype m] [Fintype n] in
theorem reindex_one [One K] [Zero K] [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    reindex e e (1 : Matrix m m K) = 1 := by
  ext; simp only [reindex_apply, submatrix_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem map_reindex (e : m ≃ p) (f : n ≃ q) (A : Matrix m n K) (σ : K → L) :
    (reindex e f A).map σ = reindex e f (A.map σ) := rfl
namespace Coord
section
variable [Semiring K]
public def reindex (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : Coord p q K := by
  classical
  exact of (Matrix.reindex e f G.mat) (Matrix.reindex f e G.inv)
    (by rw [← reindex_mul, mat_inv, reindex_one])
    (by rw [← reindex_mul, inv_mat, reindex_one])
@[simp] theorem reindex_mat (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : (G.reindex e f).mat = Matrix.reindex e f G.mat := rfl
@[simp] theorem reindex_inv (G : Coord m n K) (e : m ≃ p) (f : n ≃ q) : (G.reindex e f).inv = Matrix.reindex f e G.inv := rfl
theorem reindex_change {t u : Type*} [Fintype t] [Fintype u]
    (G : Coord m n K) (H : Coord p q K)
    (e : m ≃ r) (f : n ≃ s) (g : p ≃ t) (h : q ≃ u) (A : Matrix n q K) :
    (G.reindex e f).change (H.reindex g h) (Matrix.reindex f h A) =
      Matrix.reindex e g (G.change H A) := by
  rw [change, reindex_mat, reindex_inv, ← reindex_mul, ← reindex_mul]; rfl
end
end Coord
variable {a b c d : ℝ}
theorem LowRank.change [Field K] {A : Matrix n q K} (h : LowRank d A)
    (G : Coord m n K) (H : Coord p q K) :
    LowRank d (G.change H A) := by
  simpa only [LowRank, Coord.rank_change]
variable [NormedField K]
omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)
namespace Coord
variable {G : Coord m n K}
theorem Small.mono (h : G.Small a) (hab : a ≤ b) : G.Small b :=
  ⟨h.1.mono hab, h.2.mono hab⟩
theorem Small.symm (h : G.Small a) : G.symm.Small a :=
  ⟨h.2, h.1⟩
theorem Small.transpose (h : G.Small a) : G.transpose.Small a :=
  ⟨h.1.transpose, h.2.transpose⟩
theorem Small.comp {H : Coord n p K}
    (h : G.Small a) (h' : H.Small b) :
    (G.comp H).Small (a + b + log (Fintype.card n)) :=
  ⟨h.1.mul h'.1, by rw [add_comm a]; exact h'.2.mul h.2⟩
theorem Small.reindex (h : G.Small a) (e : m ≃ p) (f : n ≃ q) :
    (G.reindex e f).Small a :=
  ⟨h.1.reindex e f, h.2.reindex f e⟩
theorem Small.kronecker {H : Coord p q K}
    (h : G.Small a) (h' : H.Small b) :
    (G.kronecker H).Small (a + b) :=
  ⟨h.1.kronecker h'.1, h.2.kronecker h'.2⟩
theorem perm_small (e : n ≃ m) : (perm K e).Small 0 :=
  ⟨basisMap_small e, basisMap_small e.symm⟩
theorem refl_small : (refl K m).Small 0 := perm_small (.refl _)
theorem diagonal_small [DecidableEq m] {f : m → K} {hf : ∀ i, f i ≠ 0}
    (h : ∀ i, ‖f i‖ ≤ exp a) (h' : ∀ i, ‖(f i)⁻¹‖ ≤ exp a) :
    (diagonal f hf).Small a :=
  ⟨MatSmall.diagonal h, MatSmall.diagonal h'⟩
variable [DecidableEq ι] [Fintype ι]
theorem blockDiagonal_small {G : ι → Coord m n K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal G).Small a :=
  ⟨MatSmall.blockDiagonal (fun i => (h i).1), MatSmall.blockDiagonal (fun i => (h i).2)⟩
theorem blockDiagonal'_small {μ ν : ι → Type*}
    [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)]
    {G : ∀ i, Coord (μ i) (ν i) K}
    (h : ∀ i, (G i).Small a) :
    (blockDiagonal' G).Small a :=
  ⟨MatSmall.blockDiagonal' (fun i => (h i).1), MatSmall.blockDiagonal' (fun i => (h i).2)⟩
end Coord
variable {A B : Matrix n q K} {G : Coord m n K} {H : Coord p q K}
theorem MatSmall.change (h : MatSmall a A) (hG : G.Small b) (hH : H.Small c) :
    MatSmall (b + a + log (Fintype.card n) + c + log (Fintype.card q)) (G.change H A) :=
  (hG.1.mul h).mul hH.2
theorem Near.change (h : Near d a A B) (hG : G.Small b) (hH : H.Small c) :
    Near d (b + a + log (Fintype.card n) + c + log (Fintype.card q))
      (G.change H A) (G.change H B) :=
  (h.mul_left hG.1).mul_right hH.2
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Tensor ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
open scoped Kronecker
variable {K : Type*}
section binary
variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}
theorem map_kronecker {L : Type*} [Mul K] [Mul L]
    {F : Type*} [FunLike F K L] [MulHomClass F K L]
    (A : Matrix m n K) (B : Matrix p q K) (σ : F) :
    (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _
theorem sub_kronecker [Ring K] (A A' : Matrix m n K) (B : Matrix p q K) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B :=
  Matrix.ext fun _ _ => sub_mul ..
theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]
namespace LowRank
variable [Field K]
theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg
theorem kronecker_sub_kronecker (h : LowRank r (A - A')) (h' : LowRank s (B - B')) :
    LowRank (r * Fintype.card q + Fintype.card n * s) (A ⊗ₖ B - A' ⊗ₖ B') := by
  simpa only [sub_kronecker, kronecker_sub, sub_add_sub_cancel] using
    (h.kronecker (width B)).add ((width A').kronecker h')
end LowRank
namespace Near
variable [NormedField K]
theorem kronecker_right_of_rank (h : Near r e A A') (hB : MatSmall b B) (kB : LowRank s B) :
    Near (r * s) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, hX.kronecker kB, by simpa only [sub_kronecker] using g.kronecker hB⟩
theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩
theorem kronecker_right (h : Near r e A A') (hB : MatSmall b B) :
    Near (r * Fintype.card q) (e + b) (A ⊗ₖ B) (A' ⊗ₖ B) :=
  h.kronecker_right_of_rank hB (LowRank.width B)
theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)
theorem kronecker_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (a + f) + 1) (A ⊗ₖ B) (A' ⊗ₖ B') :=
  (h.kronecker_right hB).trans (h'.kronecker_left hA)
theorem kronecker (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r * Fintype.card q + Fintype.card n * s)
      (max (e + b) (max (a + f) (e + f)) + 2) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.kronecker_sub_kronecker rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.kronecker hB).add (hCs.kronecker hD)
  rw [sub_kronecker, kronecker_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (by simpa only [add_zero] using error_arithmetic a b e f 0)
theorem kronecker_rel {c : ℝ}
    (h : Near (r * Fintype.card n) (a - c) A A')
    (h' : Near (s * Fintype.card q) (b - c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near ((r + s) * Fintype.card (n × q)) (a + b + 2 - c) (A ⊗ₖ B) (A' ⊗ₖ B') := by
  refine (h.kronecker h' hA hB).mono ?_ ?_
  · rw [Fintype.card_prod, Nat.cast_mul]; exact le_of_eq (by ring)
  · rw [max_eq_left (show a - c + (b - c) ≤ a + (b - c) by linarith),
        max_eq_left (show a + (b - c) ≤ a - c + b by linarith)]
    linarith
end Near
end binary
section pi
variable {ι : Type*} [Fintype ι] {m n : ι → Type*}
variable {A B : ∀ i, Matrix (m i) (n i) K} {r a : ι → ℝ}
theorem telescoping {M : ι → Type*} {N : Type*}
    [Semiring K] [∀ i, AddCommGroup (M i)] [AddCommGroup N]
    [∀ i, Module K (M i)] [Module K N]
    (f : MultilinearMap K M N) (A B : ∀ i, M i) :
    ∃ D : ι → ∀ i, M i,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      f A - f B = ∑ i, f (D i) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  have := f.map_sub_map_piecewise A B Finset.univ
  rw [Finset.piecewise_univ] at this
  refine ⟨_, ?_, ?_, this⟩
  · intro i; simp
  · intro i j hij; split <;> simp [Ne.symm hij]
theorem piKronecker_telescoping [CommRing K]
    (A B : ∀ i, Matrix (m i) (n i) K) :
    ∃ D : ι → ∀ i, Matrix (m i) (n i) K,
      (∀ i, D i i = A i - B i) ∧
      (∀ i j, j ≠ i → D i j = A j ∨ D i j = B j) ∧
      piKronecker A - piKronecker B = ∑ i, piKronecker (D i) :=
  telescoping piKroneckerMulti A B
section rank
variable [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem rank_piKronecker (A : ∀ i, Matrix (m i) (n i) K) :
    (piKronecker A).rank = ∏ i, (A i).rank := by
  calc
    _ = Fintype.card (∀ i, Fin (A i).rank) := ?_
    _ = _ := by simp only [Fintype.card_pi, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (A i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (piKronecker_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (A i))
    refine (le_rank_iff_op _).mpr ⟨piKronecker L, piKronecker R, ?_⟩
    rw [← piKronecker_mul, ← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext e)
theorem LowRank.piKronecker (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∏ i, r i) (piKronecker A) := by
  rw [LowRank, rank_piKronecker, Nat.cast_prod]
  exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => h i)
open Finset
theorem piKronecker_lowRank_diff (h : ∀ i, LowRank (r i) (A i - B i))
    (hA : ∀ i, LowRank (a i) (A i)) (hB : ∀ i, LowRank (a i) (B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, a j)
      (piKronecker A - piKronecker B) := by
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply LowRank.sum
  intro i
  rw [LowRank, rank_piKronecker, Nat.cast_prod, ← mul_prod_erase _ _ (mem_univ i), hd]
  refine mul_le_mul (h i) ?_ (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (h i).nonneg
  refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun j hj => ?_)
  rcases hd' i j (mem_erase.mp hj).1 with he | he
  · rw [he]; exact hA j
  · rw [he]; exact hB j
theorem piKronecker_lowRank_width (h : ∀ i, LowRank (r i) (A i - B i)) :
    LowRank (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (piKronecker A - piKronecker B) :=
  piKronecker_lowRank_diff h (fun _ => .width _) (fun _ => .width _)
end rank
open Finset
theorem pi_rank_cost_relative [DecidableEq ι] [∀ i, Fintype (n i)] (r : ι → ℝ) :
    (∑ i, r i * Fintype.card (n i) * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ)) =
      (∑ i, r i) * Fintype.card (∀ i, n i) := by
  rw [sum_mul, Fintype.card_pi, Nat.cast_prod]
  exact sum_congr rfl fun i hi => by
    rw [mul_assoc, mul_prod_erase _ (fun j => (Fintype.card (n j) : ℝ)) hi]
theorem piKronecker_lowRank_rel
    [Field K] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    (h : ∀ i, LowRank (r i * Fintype.card (n i)) (A i - B i)) :
    LowRank ((∑ i, r i) * Fintype.card (∀ i, n i)) (piKronecker A - piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact piKronecker_lowRank_width h
section small
variable [NormedField K]
theorem MatSmall.piKronecker (h : ∀ i, MatSmall (a i) (A i)) :
    MatSmall (∑ i, a i) (piKronecker A) := by
  intro x y
  rw [piKronecker_apply, norm_prod, Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i _ _)
variable {c : ℝ}
theorem piKronecker_small_diff (h : ∀ i, MatSmall (a i - c) (A i - B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hB : ∀ i, MatSmall (a i) (B i)) :
    MatSmall ((∑ i, a i) - c + log (Fintype.card ι))
      (piKronecker A - piKronecker B) := by
  classical
  obtain ⟨D, hd, hd', e⟩ := piKronecker_telescoping A B
  rw [e]
  apply MatSmall.sum
  intro i
  have he : (∑ j, a j) - c = ∑ j, (a j - if j = i then c else 0) := by simp
  rw [he]
  apply MatSmall.piKronecker
  intro j
  by_cases hij : j = i
  · subst j; rw [hd, if_pos rfl]; exact h i
  · rw [if_neg hij, sub_zero]
    rcases hd' i j hij with he | he
    · rw [he]; exact hA j
    · rw [he]; exact hB j
variable [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
theorem Near.piKronecker (h : ∀ i, Near (r i) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  choose C hC kC using (fun i => (h i).corrected)
  refine of_corrected ?_ (piKronecker_lowRank_width kC)
  have e (i) : MatSmall (a i + 1) (C i) := by
    simpa [max_eq_left (sub_le_self (a i) hc)] using (hA i).sub (hC i)
  refine (piKronecker_small_diff (c := c) ?_ ?_ e).mono ?_
  · intro i; exact (hC i).mono (by linarith)
  · intro i; exact (hA i).mono (by linarith)
  · simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have : log (Fintype.card ι) ≤ (Fintype.card ι : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
    linarith
theorem piKronecker_near_rel (h : ∀ i, Near (r i * Fintype.card (n i)) (a i - c) (A i) (B i))
    (hA : ∀ i, MatSmall (a i) (A i)) (hc : 0 ≤ c) :
    Near ((∑ i, r i) * Fintype.card (∀ i, n i))
      ((∑ i, (a i + 2)) - c) (piKronecker A) (piKronecker B) := by
  rw [← pi_rank_cost_relative]
  exact Near.piKronecker h hA hc
theorem piKronecker_near {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p)
    (h : ∀ i, Near (r i) (-(p + Fintype.card ι * (u + 2))) (A i) (B i))
    (hA : ∀ i, MatSmall u (A i)) :
    Near (∑ i, r i * ∏ j ∈ univ.erase i, (Fintype.card (n j) : ℝ))
      (-p) (piKronecker A) (piKronecker B) := by
  refine (Near.piKronecker (c := p + Fintype.card ι * (u + 2))
    (fun i => (h i).mono le_rfl ?_) hA (by positivity)).mono le_rfl ?_
  · linarith
  · rw [sum_const, card_univ, nsmul_eq_mul]
    linarith
end small
namespace Coord
variable [DecidableEq ι] {p q : ι → Type*}
variable [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [∀ i, Fintype (p i)] [∀ i, Fintype (q i)]
section
variable [CommSemiring K]
public def piKronecker (G : ∀ i, Coord (m i) (n i) K) :
    Coord (∀ i, m i) (∀ i, n i) K := by
  classical
  refine of (MatrixApprox.piKronecker fun i => (G i).mat)
    (MatrixApprox.piKronecker fun i => (G i).inv) ?_ ?_
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).mat_inv)
  · rw [← piKronecker_mul, ← piKronecker_one]
    exact congrArg _ (funext fun i => (G i).inv_mat)
@[simp] theorem piKronecker_mat (G : ∀ i, Coord (m i) (n i) K) : (piKronecker G).mat = MatrixApprox.piKronecker (fun i => (G i).mat) := rfl
@[simp] theorem piKronecker_inv (G : ∀ i, Coord (m i) (n i) K) : (piKronecker G).inv = MatrixApprox.piKronecker (fun i => (G i).inv) := rfl
theorem piKronecker_change (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (p i) (q i) K) (A : ∀ i, Matrix (n i) (q i) K) :
    (piKronecker G).change (piKronecker H) (MatrixApprox.piKronecker A) =
      MatrixApprox.piKronecker (fun i => (G i).change (H i) (A i)) := by
  rw [change, piKronecker_mat, piKronecker_inv, ← piKronecker_mul, ← piKronecker_mul]; rfl
theorem piKronecker_comp (G : ∀ i, Coord (m i) (n i) K)
    (H : ∀ i, Coord (n i) (p i) K) :
    piKronecker (fun i => (G i).comp (H i)) = (piKronecker G).comp (piKronecker H) :=
  ext (piKronecker_mul (fun i => (G i).mat) (fun i => (H i).mat))
end
theorem piKronecker_small [NormedField K]
    {G : ∀ i, Coord (m i) (n i) K} (h : ∀ i, (G i).Small (a i)) :
    (piKronecker G).Small (∑ i, a i) :=
  ⟨MatSmall.piKronecker (fun i => (h i).1), MatSmall.piKronecker (fun i => (h i).2)⟩
end Coord
end pi
variable [NormedField K] [IsUltrametricDist K]
  {m n p ι : Type*} {A B : Matrix m n K} {a b : ℝ}
namespace MatSmall
theorem add_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A + B) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem sub_ultra (h : MatSmall a A) (h' : MatSmall a B) :
    MatSmall a (A - B) := by rw [sub_eq_add_neg]; exact h.add_ultra h'.neg
theorem finset_sum_ultra {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall a (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k hk => h k hk i j)
theorem sum_ultra [Fintype ι] {A : ι → Matrix m n K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (∑ i, A i) :=
  finset_sum_ultra (fun i _ => h i)
theorem mul_ultra [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A * B) := by
  intro i j; rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Real.exp_pos _).le (fun k _ => norm_mul_le_exp (h i k) (h' k j))
theorem list_prod_ultra [Fintype n] [DecidableEq n] {l : List ι} {A : ι → Matrix n n K}
    (h : ∀ i ∈ l, MatSmall a (A i)) :
    MatSmall (l.length * a) (l.map A).prod := by
  induction l with
  | nil => simp [one]
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
        List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_ultra (ih (fun j hj => h j (by simp [hj])))
theorem msteps_ultra {F : Type} [NormedField F] [IsUltrametricDist F]
    {μ : ℕ → Type} [∀ i, Fintype (μ i)] [DecidableEq (μ 0)]
    {A : ∀ i, Matrix (μ (i + 1)) (μ i) F} {a : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, MatSmall (a i) (A i)) :
    MatSmall (∑ i ∈ Finset.range k, a i) (MatrixApprox.msteps A k) := by
  induction k with
  | zero => simp [msteps_zero, one]
  | succ k ih =>
    rw [msteps_succ, Finset.sum_range_succ, add_comm _ (a k)]
    exact (h k (by omega)).mul_ultra (ih fun i hi => h i (by omega))
end MatSmall
namespace Near
variable [Fintype n] {r s : ℝ} {C : Matrix m n K}
theorem trans_ultra (h : Near r a A B) (h' : Near s a B C) : Near (r + s) a A C := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  exact ⟨_, hX.add hY, by
    rw [show A - C - (X + Y) = (A - B - X) + (B - C - Y) by abel]; exact e.add_ultra f⟩
theorem sum_ultra [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) a (∑ i, A i) (∑ i, B i) := by
  unfold Near at h
  choose X hX e using h
  exact ⟨_, LowRank.sum hX, by simpa only [Finset.sum_sub_distrib] using MatSmall.sum_ultra e⟩
theorem mul_left_ultra [Fintype m] {L : Matrix p m K}
    (h : Near r a A B) (hL : MatSmall b L) :
    Near r (b + a) (L * A) (L * B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left L, by simpa only [Matrix.mul_sub] using hL.mul_ultra e⟩
theorem mul_right_ultra [Fintype p] {R : Matrix n p K}
    (h : Near r a A B) (hR : MatSmall b R) :
    Near r (a + b) (A * R) (B * R) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right R, by simpa only [Matrix.sub_mul] using e.mul_ultra hR⟩
theorem mul_ultra [Fintype p] {C D : Matrix n p K} {c : ℝ}
    (h : Near r (a - c) A B) (h' : Near s (b - c) C D)
    (hA : MatSmall a A) (hC : MatSmall b C) (hc : 0 ≤ c) :
    Near (r + s) (a + b - c) (A * C) (B * D) := by
  obtain ⟨X, e, hX⟩ := h.corrected
  obtain ⟨Y, f, hY⟩ := h'.corrected
  refine of_corrected ?_ (hX.mul_sub_mul hY)
  have hx : MatSmall a X := by simpa using hA.sub_ultra (e.mono (sub_le_self a hc))
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    ((e.mul_ultra hC).mono (show a - c + b ≤ a + b - c by linarith)).add_ultra
      ((hx.mul_ultra f).mono (by linarith))
end Near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Core.Extract ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Compiler
open Classical
open Tensor.Sensor MatrixApprox MvPolynomial
open MumfordTate.L (layout)
open Real (exp)
variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
variable {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
theorem Plays.contract {i j : S} {x y}
    (h : Plays A i x j y)
    {U : Type} (R : Matrix ((S × Y) × M) U ℂ) (u : U) :
    ∑ v : Y' × M', x v * (layout A * R) ((i,v.1),v.2) u =
      ∑ b, ∑ m, y (b,m) * R ((j,b),m) u := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [layout, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Prod.mk.eta,
    ← mul_assoc, ← Finset.sum_mul, h.coeff, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
namespace Setup.Demonstration
variable {s : Setup} {q : ℝ} (d : s.Demonstration A q)
theorem recovers (i : s.I) (w : s.XGrid) :
    Samples.Recovers s.degree q (d.sample i) (s.node w) := by
  simpa [Samples.Recovers] using d.solves i 0 le_rfl (s.node w)
    (fun b => (s.node_norm w b).trans (Real.exp_zero.symm.le))
public def weight (i : s.I) (w : s.XGrid) : d.J → ℂ := (d.recovers i w).choose
public def sector (i : s.I) (j : d.J) := d.pick (i,j)
theorem sector_inj (i : s.I) : Function.Injective (d.sector i) :=
  fun _ _ e => (Prod.mk.inj (d.inj e)).2
public def extraction (d : s.Demonstration A q) :
    Restr ⟨S × Y, M, S × Y', M'⟩ s.raw.ports ℂ where
  a := Matrix.of fun ky iwh =>
    Function.extend d.pick
      (fun ij =>
        if ij.1 = iwh.1 then
          eval (d.sample ij.1 ij.2) (s.pin iwh.2.1) *
          d.states.encode (s.pin iwh.2.2) ky.2
        else 0)
      (fun _ => 0) ky.1
  w := Matrix.of fun m xy => d.memory.encode (s.ask xy.1 xy.2) m
  c := Matrix.of fun iwt ky =>
    Function.extend (d.sector iwt.1)
      (fun j => d.weight iwt.1 iwt.2.1 j * powMon (d.y' ky.2) (s.node iwt.2.2))
      (fun _ => 0) ky.1
  b := Matrix.of fun zv m =>
    powMon (d.m' m) (Sum.elim (s.zNode zv.1) (s.node zv.2))
theorem decode (i : s.I) (w : s.XGrid) (t : s.YGrid) (z : s.ZGrid) (v : s.YGrid)
    {U : Type} (T : Matrix ((S × Y') × M') U ℂ) (u : U) :
    (d.extraction.c.kronecker d.extraction.b * T) ((i,w,t), z,v) u =
      ∑ j, d.weight i w j *
        ∑ m : Y' × M',
          ev₂ d.y' d.m' (s.node t) (Sum.elim (s.zNode z) (s.node v)) m *
          T ((d.sector i j,m.1),m.2) u := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [extraction, Matrix.kroneckerMap_apply, Matrix.kronecker, Matrix.of_apply]
  symm
  refine Fintype.sum_of_injective (d.sector i) (d.sector_inj i) _ _ ?_ ?_
  · intro k hk
    simp [Function.extend_apply' _ _ _ (show ¬∃ j, d.sector i j = k from hk)]
  · intro j
    simp only [(d.sector_inj i).extend_apply, Fintype.sum_prod_type, Finset.mul_sum,
      ev₂, mul_assoc]
theorem play (i : s.I) (j : d.J) (r : s.H → ℂ) (p : s.B → ℂ) (l : s.H → ℂ)
    (k : s.I) (w : s.XGrid) (h : s.YGrid) (x : s.XGrid) (y : s.YGrid) :
    ∑ m : Y' × M',
      ev₂ d.y' d.m' r (Sum.elim p l) m *
      (layout A * d.extraction.a.kronecker d.extraction.w)
        ((d.sector i j,m.1),m.2) ((k,w,h), x,y) =
    if i = k then
      (eval (d.sample i j) (s.pin w) *
        eval (Sum.elim (p - d.sample i j) r) (s.ask x y)) *
      eval l (s.pin h)
    else 0 := by
  rw [sector, (d.action i j r p l).contract]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, extraction, Matrix.of_apply,
    d.inj.extend_apply, ev₂]
  by_cases e : i = k
  · simp only [if_pos e]
    rw [← d.memory.decode (s.ask_ok x y), ← d.states.decode (s.pin_ok h)]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · simp [e]
theorem at_node (i k : s.I) (w u : s.XGrid) (t : s.YGrid) (z : s.ZGrid)
    (v h : s.YGrid) (x : s.XGrid) (y : s.YGrid) :
    d.extraction.act (layout A) ((i,w,t), z,v) ((k,u,h), x,y) =
    if i = k then
      (eval (s.node w) (s.pin u) *
        eval (Sum.elim (s.zNode z - s.node w) (s.node t)) (s.ask x y)) *
      eval (s.node v) (s.pin h)
    else 0 := by
  rw [Restr.act, Matrix.mul_assoc, d.decode]
  simp_rw [d.play]
  by_cases e : i = k
  · obtain ⟨p,hp,h⟩ := s.response u x y z t
    simp only [if_pos e, ← h]
    rw [(d.recovers i w).choose_spec.2 p hp, Finset.sum_mul]
    simp only [weight, mul_assoc]
  · simp [e]
theorem extraction_eq : d.extraction.act (layout A) = s.raw.ideal ℂ := by
  apply Matrix.ext
  rintro ⟨⟨i,w,t⟩, z,v⟩ ⟨⟨k,u,h⟩, x,y⟩
  rw [d.at_node, s.pin_eval, s.ask_eval, s.pin_eval]
  simp only [Target.ideal, raw, Target.ports, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  simp only [← ite_and]
  split_ifs with left right right <;> try rfl
  · obtain ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩ := left
    exact (right rfl).elim
  · cases right
    exact (left ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩).elim
theorem weight_cost (i : s.I) (w : s.XGrid) (j : d.J) :
    ‖d.weight i w j‖ ≤ exp q :=
  (Finset.single_le_sum (f := fun k => ‖d.weight i w k‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (d.recovers i w).choose_spec.1
theorem c_cost : MatSmall q d.extraction.c := by
  rintro ⟨i,w,t⟩ ⟨k,m⟩
  rw [extraction]
  simp only [Matrix.of_apply]
  refine norm_extend _ _ (fun j => ?_) k
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (norm_powMon_le_one _ (s.node_norm t))).trans (d.weight_cost i w j)
theorem b_cost : MatSmall 0 d.extraction.b := by
  rintro ⟨z,v⟩ m
  rw [Real.exp_zero]
  change ‖powMon _ (Sum.elim (s.zNode z) (s.node v))‖ ≤ 1
  apply norm_powMon_le_one
  rintro (i|i)
  · exact s.zNode_norm z i
  · exact s.node_norm v i
theorem a_cost (v : s.Valid) : MatSmall (s.fee q + s.fee q) d.extraction.a := by
  rintro ⟨k,m⟩ ⟨i,w,h⟩
  rw [extraction]
  simp only [Matrix.of_apply]
  refine norm_extend _ _ (fun ij => ?_) k
  split
  · exact norm_mul_le_exp
      (v.base_cost d.sufficient w (d.size _ _))
      (d.states.norm_encode (v.pin_cost d.sufficient h) m)
  · rw [norm_zero]
    exact (Real.exp_pos _).le
theorem w_cost (v : s.Valid) : MatSmall (s.fee q) d.extraction.w := by
  rintro m ⟨x,y⟩
  exact d.memory.norm_encode (v.ask_cost d.sufficient x y) m
open Fintype (card)
private theorem log_format (hq : 0 ≤ q)
    (hs : (card S : ℝ) ≤ exp q) (hy : (card Y : ℝ) ≤ exp q) (hm : (card M : ℝ) ≤ exp q) :
    Real.log (card ((S × Y) × M)) ≤ q + q + q := by
  rcases (Nat.cast_nonneg (α := ℝ) (card ((S × Y) × M))).eq_or_lt with e|p
  · rw [← e, Real.log_zero]
    positivity
  rw [Real.log_le_iff_le_exp p, Real.exp_add, Real.exp_add,
    Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  gcongr
theorem stable (v : s.Valid)
    {T : Matrix ((S × Y') × M') ((S × Y) × M) ℂ}
    (he : MatSmall (-s.threshold q) (layout A - T)) :
    MatSmall (-(s.R^100 * s.L)) (d.extraction.act T - s.raw.ideal ℂ) := by
  rw [← d.extraction_eq, Restr.act, Restr.act, ← Matrix.sub_mul, ← Matrix.mul_sub,
    ← neg_sub (layout A) T]
  apply (((d.c_cost.kronecker d.b_cost).mul he.neg).mul
    ((d.a_cost v).kronecker (d.w_cost v))).mono
  have Li := log_format d.sufficient d.sectors d.stateIn d.memIn
  have Lo := log_format d.sufficient d.sectors d.stateOut d.memOut
  linarith [d.sufficient, v.fee_ge d.sufficient, v.threshold_fee d.sufficient]
include d in
theorem good (v : s.Valid) (G : Defender s.sensor)
    {N : Matrix ((S × Y') × M') ((S × Y) × M) ℂ} {r : ℝ}
    (hn : Near r (-s.threshold q) N (layout A)) :
    ¬ (s.inducedGame G).lost 0 r N := by
  intro h
  obtain ⟨T,hT,he⟩ := h.near hn.symm (show 0 + r ≤ r by simp)
  apply Idle.good s.Extra (s := s.raw) G (M := d.extraction.act T)
  · exact (s.inducedGame G).restrict d.extraction hT
  · exact d.stable v he
end Setup.Demonstration
end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Core.Pack ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Compiler
namespace Setup
open Classical
open Tensor.Sensor MvPolynomial Grid PolyAction
open MumfordTate.L (layout)
open Fintype (card)
open Real (exp log)
open scoped Matrix
theorem wired_cell {p : Ports}
    {P U V : Type} [Fintype P] [Fintype U] [Fintype V]
    (ok : P → Prop) [DecidablePred ok]
    (ai : p.A → P) (ci : p.C → P) (ax : p.A → U) (cy : p.C → U)
    (α : p.A → ℂ) (β : p.C → ℂ)
    (D : P → P → V → ℂ)
    (E : p.B → p.W → U → U → V → ℂ)
    {T : Gate p ℂ}
    (h : ∀ c b a w, T (c,b) (a,w) =
      if ok (ai a) ∧ ok (ci c) then
        ∑ v, α a * β c * D (ai a) (ci c) v * E b w (ax a) (cy c) v
      else 0) :
    IsCell ⟨Subtype ok, U, V⟩ T := by
  let A (a) (i : Subtype ok) (x) :=
    if ha : ok (ai a) then
      if (⟨ai a,ha⟩ : Subtype ok) = i then
        if ax a = x then α a else 0
      else 0
    else 0
  let C (c) (j : Subtype ok) (y) :=
    if hc : ok (ci c) then
      if (⟨ci c,hc⟩ : Subtype ok) = j then
        if cy c = y then β c else 0
      else 0
    else 0
  refine ⟨A, C, fun i j => D i.val j.val, E, fun c b a w => ?_⟩
  rw [h]
  by_cases ha : ok (ai a)
  · by_cases hc : ok (ci c)
    · rw [if_pos ⟨ha,hc⟩]
      simp only [C, dif_pos hc, mul_ite, mul_zero, ite_mul, zero_mul, ← Finset.ite_sum_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [A, dif_pos ha, ite_mul, zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    · simp [C, hc]
  · simp [A, ha]
namespace Tiny
variable {d k n : ℕ}
public abbrev Point (d k : ℕ) := Fin d → Fin k
public def std (_ : Fin d) (i : Fin k) : ℂ := i.val
public def axis (z : Fin d → ℂ) (ε : ℂ) (b : Fin d) (i : Fin k) : ℂ :=
  z b + ε * i.val
public def coord (m : Point d k) : Fin d → ℂ := fun b => std b (m b)
public def shift (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) : Fin d → ℂ :=
  fun b => axis z ε b (a b)
theorem shift_zero (z : Fin d → ℂ) (a : Point d k) : shift z 0 a = z := by
  funext b; simp [shift, axis]
theorem cont_shift (z : Fin d → ℂ) (a : Point d k) :
    Continuous (fun ε => shift z ε a) :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)
public def left (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) (m : Point d (k+n)) :=
  eval (coord m) (mvL (axis z ε) a)
public def right (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) (m : Point d (k+n)) :=
  eval (shift z ε a) (mvL std m)
theorem pack {ε : ℂ} (hε : ε ≠ 0) (z : Fin d → ℂ) (x : ℂ)
    (p : MvPolynomial (Fin d) ℂ) (hp : p.totalDegree ≤ n) (a b : Point d k) :
    ∑ m : Point d (k+n), left z ε a m * right z ε b m * x * eval (coord m) p =
      if b = a then x * eval (shift z ε b) p else 0 := by
  have hs i : Function.Injective (@std d (k+n) i) := by
    intro u v h
    apply Fin.ext
    unfold std at h
    exact_mod_cast h
  have ht i : Function.Injective (@axis d k z ε i) := by
    intro u v h
    apply Fin.ext
    unfold axis at h
    have e := mul_left_cancel₀ hε (add_left_cancel h)
    exact_mod_cast e
  let f := mvL (axis z ε) a
  have hd i : degreeOf i (f * p) < card (Fin (k+n)) := by
    have hi : degreeOf i f < k := by
      simpa using degreeOf_mvL (axis z ε) a i
    rw [Fintype.card_fin]
    exact (degreeOf_mul_le ..).trans_lt
      (Nat.add_lt_add_of_lt_of_le hi ((degreeOf_le_totalDegree ..).trans hp))
  calc
    _ = x * eval (shift z ε b) (f*p) := by
      rw [← eval_mvL_interp hs hd, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [left, right, f, map_mul]
      unfold coord
      ring
    _ = _ := by
      have e : eval (shift z ε b) f = if b = a then 1 else 0 := eval_mvL_grid a ht b
      rw [map_mul, e]
      split <;> simp
end Tiny
variable {D S Y M Y' M' : Type}
variable {W : S → D → ℂ}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
public structure Plan (s : Setup) (E : Expansion W (Y' × M') (Y × M)) where
  terminal : s.Terminal E
  n : ℕ
  hn : (n : ℝ) ≤ exp s.Λ * s.k
  d : ℕ
  hd : d ≤ s.b
  G : Type
  [finiteG : Fintype G]
  hg : card G * (s.k : ℝ)^d ≤ exp (((s.b : ℝ) - s.Λ⁻¹) * log s.k)
  group : S → G
  pos : S → Fin d → ℂ
  consistent : ∀ t i j, E.aux t i j ≠ 0 → group i = group j ∧ pos i = pos j
  poly : G → E.Tag → Y' × M' → Y × M → MvPolynomial (Fin d) ℂ
  deg : ∀ g t u v, (poly g t u v).totalDegree ≤ n
  center : ∀ i t u v, eval (pos i) (poly (group i) t u v) = eval (W i) (E.ker t u v)
public instance _mtInst_10 : {D S Y M Y' M' : Type} → {W : S → D → ℂ} → [inst : Fintype.{0} S] → [inst_1 : Fintype.{0} Y] → [inst_2 : Fintype.{0} Y'] → {s : OAI.NumberTheory.Transcendence.Compiler.Setup} → {E : OAI.NumberTheory.Transcendence.Compiler.Expansion W (Prod.{0, 0} Y' M') (Prod.{0, 0} Y M)} → (self : s.Plan E) → Fintype.{0} self.G := @_root_.OAI.NumberTheory.Transcendence.Compiler.Setup.Plan.finiteG
variable {s : Setup} {E : Expansion W (Y' × M') (Y × M)}
omit [Fintype M] [Fintype M'] in
theorem Terminal.plan (h : s.Terminal E) : Nonempty (Plan s E) := by
  obtain ⟨n,hn,hk⟩ := h.kernel
  obtain ⟨d,hd,_,hg,G,hG,hc,L,c,hl⟩ := h.planes
  have lift (w : Set.range W) : ∃ g z, w.val = L g *ᵥ z + c g := by
    rcases w with ⟨_,i,rfl⟩
    exact hl i
  choose group pos spec using lift
  let a : S → Set.range W := fun i => ⟨W i,i,rfl⟩
  exact ⟨{
    terminal := h
    n := n
    hn := hn
    d := d
    hd := hd
    G := G
    hg := (mul_le_mul_of_nonneg_right hc (by positivity)).trans hg
    group := fun i => group (a i)
    pos := fun i => pos (a i)
    consistent := fun t i j ne => by
      have eq : a i = a j := Subtype.ext (E.respect t i j ne)
      exact ⟨congrArg group eq, congrArg pos eq⟩
    poly := fun g t u v => bind₁ (affine (L g) (c g)) (E.ker t u v)
    deg := fun _ t u v => (totalDegree_bind₁_affine_le ..).trans (hk t u v)
    center := fun i t u v => by
      have e : W i = fun j => eval (pos (a i)) (affine (L (group (a i))) (c (group (a i))) j) :=
        (spec (a i)).trans (funext fun j => (eval_affine ..).symm)
      rw [e]
      exact eval₂Hom_bind₁ (.id ℂ) _ _ _
  }⟩
public abbrev portsOf (s : Setup) (_E : Expansion W (Y' × M') (Y × M)) : Ports :=
  Idle.ports s.Extra ⟨S × Y, M, S × Y', M'⟩
namespace Plan
variable (p : Plan s E)
public abbrev Rest := Fin (s.k^(s.b-p.d))
public def idle : s.Extra ≃ p.Rest × Tiny.Point p.d s.k :=
  Fintype.equivOfCardEq (by
    simp [Extra, Rest, Tiny.Point, ← pow_add, Nat.sub_add_cancel p.hd])
public def perturbed (ε : ℂ) : Gate (s.portsOf E) ℂ :=
  Matrix.of fun ((b,i,y'),w') ((a,j,y),w) =>
    if b = a then
      ∑ t, E.aux t i j * eval (Tiny.shift (p.pos i) ε (p.idle b).2)
        (p.poly (p.group i) t (y',w') (y,w))
    else 0
theorem perturbed_zero :
    p.perturbed 0 =
      Idle.inflate s.Extra (p := ⟨S × Y, M, S × Y', M'⟩) (layout E.mat) := by
  apply Matrix.ext
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  simp only [perturbed, Matrix.of_apply, Tiny.shift_zero, p.center, Idle.inflate, Idle.ports,
    stack_apply, portsOf]
  rfl
theorem continuous : Continuous p.perturbed := by
  apply continuous_matrix
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  simp only [perturbed, Matrix.of_apply]
  by_cases e : b = a
  · simp only [if_pos e]
    exact continuous_finsetSum _ fun t _ =>
      continuous_const.mul ((continuous_eval _).comp (Tiny.cont_shift _ _))
  · simp only [if_neg e]
    exact continuous_const
public abbrev Index := p.G × Tiny.Point p.d (s.k+p.n)
public abbrev Wire := p.Rest × S
public def shape (l : p.Index) : CellShape where
  P := {w : p.Wire // p.group w.2 = l.1}
  U := Y ⊕ Y'
  V := E.Tag
public def wireCoeff (j i : p.Wire) (t : E.Tag) : ℂ :=
  if i.1 = j.1 then E.aux t i.2 j.2 else 0
public def cell (ε : ℂ) (l : p.Index) : Gate (s.portsOf E) ℂ :=
  Matrix.of fun ((b,i,y'),w') ((a,j,y),w) =>
    if p.group i = l.1 then
      ∑ t,
        Tiny.left (p.pos i) ε (p.idle a).2 l.2 *
        Tiny.right (p.pos i) ε (p.idle b).2 l.2 *
        p.wireCoeff ((p.idle a).1,j) ((p.idle b).1,i) t *
        eval (Tiny.coord l.2) (p.poly (p.group i) t (y',w') (y,w))
    else 0
theorem isCell (ε : ℂ) (l : p.Index) : IsCell (p.shape l) (p.cell ε l) := by
  refine wired_cell (p := s.portsOf E) (U := Y ⊕ Y')
    (fun i : p.Wire => p.group i.2 = l.1)
    (fun a => ((p.idle a.1).1,a.2.1))
    (fun b => ((p.idle b.1).1,b.2.1))
    (fun a => .inl a.2.2) (fun b => .inr b.2.2)
    (fun a => Tiny.left (p.pos a.2.1) ε (p.idle a.1).2 l.2)
    (fun b => Tiny.right (p.pos b.2.1) ε (p.idle b.1).2 l.2)
    p.wireCoeff
    (fun w' w x y t =>
      Sum.elim (fun a => Sum.elim (fun _ => 0)
        (fun b => eval (Tiny.coord l.2) (p.poly l.1 t (b,w') (a,w))) y)
        (fun _ => 0) x) ?_
  rintro ⟨b,i,y'⟩ w' ⟨a,j,y⟩ w
  simp only [cell, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.ite_sum_zero, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases e : E.aux t i j = 0
  · simp [wireCoeff, e]
  obtain ⟨eg,ez⟩ := p.consistent t i j e
  simp only [← eg, and_self, ← ez]
  split
  · rename_i eq; rw [eq]
  · rfl
theorem sum_cells {ε : ℂ} (hε : ε ≠ 0) : ∑ l, p.cell ε l = p.perturbed ε := by
  apply Matrix.ext
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [cell, perturbed, Matrix.of_apply, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Tiny.pack hε _ _ _ (p.deg ..)]
  simp only [wireCoeff, ite_mul, zero_mul, ← ite_and]
  apply if_congr _ rfl rfl
  exact ⟨fun e => p.idle.injective (Prod.ext e.2 e.1), by rintro rfl; exact ⟨rfl,rfl⟩⟩
omit [Fintype M] [Fintype M'] in
include p in
theorem slant :
    (card (Y ⊕ Y') : ℝ) ≤ 2 * exp s.Λ * (s.k : ℝ)^s.h := by
  rw [Fintype.card_sum, Nat.cast_add]
  linarith [p.terminal.slopeIn, p.terminal.slopeOut]
omit [Fintype M] [Fintype M'] in
theorem wire_sum :
    ∑ l, (card (p.shape l).P : ℝ) =
      ((s.k : ℝ) + p.n)^p.d * ((s.k : ℝ)^(s.b - p.d) * card S) := by
  have h : ∑ g, (card {w : p.Wire // p.group w.2 = g} : ℝ) = card p.Wire := by
    rw [← Nat.cast_sum, ← Fintype.card_sigma,
      Fintype.card_congr (Equiv.sigmaFiberEquiv (fun w : p.Wire => p.group w.2))]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change ∑ _ : Tiny.Point p.d (s.k+p.n),
    ∑ g, (card {w : p.Wire // p.group w.2 = g} : ℝ) = _
  rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Tiny.Point, Wire, Rest]
omit [Fintype M] [Fintype M'] in
theorem bounds (v : s.Valid) : CellBounds s.sensor p.shape where
  count := by
    simpa [Index, Tiny.Point] using v.count p.hn p.hd (by positivity) p.hg
  slant _ := p.slant.trans v.slant
  vertical _ := (v.vertical p.terminal.alphabet).1
  tag _ := (v.vertical p.terminal.alphabet).2
  mass := by
    change ∑ l, (card (p.shape l).P : ℝ) * card (Y ⊕ Y') ≤ _
    rw [← Finset.sum_mul, p.wire_sum]
    apply le_trans _ (v.mass p.hn p.hd)
    gcongr
    · exact p.terminal.sectors
    · exact p.slant
theorem seam (v : s.Valid) {ε : ℂ} (hε : ε ≠ 0) :
    Seam s.sensor (p.perturbed ε) :=
  ⟨p.Index, inferInstance, p.shape, p.cell ε,
    p.bounds v, p.isCell ε, (p.sum_cells hε).symm⟩
end Plan
theorem Terminal.lost (h : s.Terminal E) (v : s.Valid) (G : Defender s.sensor)
    {t r : ℝ} (ht : t ≤ 1) (hr : r ≤ s.budget) :
    (s.inducedGame G).lost t r (layout E.mat) := by
  obtain ⟨p⟩ := h.plan
  rw [inducedGame, Game.lost]
  erw [Idle.defeated, ← p.perturbed_zero]
  let r' : ℝ := card s.Extra * r
  have hr' : r' ≤ s.sensor.rankBudget :=
    (mul_le_mul_of_nonneg_left hr (by positivity)).trans v.budget_sensor
  have c : IsClosed {ε | G.defeated t r' (p.perturbed ε)} :=
    G.toGame.isClosed_defeated.preimage p.continuous
  refine closure_minimal ?_ c (dense_compl_singleton (0 : ℂ) 0)
  exact fun ε hε => G.terminal ht hr' (p.seam v hε)
end Setup
end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Def ===
section
section
noncomputable section
namespace PadicComplex
public structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n+1) / ((n : K) + 1)) (f (1+x))
public def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)
end PadicComplex
public def Padic.log {p : ℕ} [Fact p.Prime] : ℚ_[p] → ℚ_[p] :=
  Classical.epsilon (PadicComplex.IsLog p)
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
public def LogCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    (∀ f : ℂ_[p] → ℂ_[p], PadicComplex.IsLog p f ↔ f = PadicComplex.log) ∧
    (∀ f : ℚ_[p] → ℚ_[p], PadicComplex.IsLog p f ↔ f = Padic.log)
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.GrossKuzmin ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open NumberField Arith
public def normLog {F : Type*} [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (u : F) (v : PPlace F p) : ℚ_[p] :=
  Padic.log (Algebra.norm ℚ_[p] (algebraMap F v.place.Completion u))
public def GrossKuzmin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (x : PPlace F p → ℚ_[p]),
    x ∈ Submodule.span ℚ_[p] (Set.range
      (fun u : (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ => normLog p (u.val : F))) ↔
    ∑ v, x v = 0
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Disc ===
section
section
public noncomputable def PadicComplex.expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))
public def OAI.NumberTheory.Transcendence.PadicLogarithms.ExpRadiusCorrect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : ℂ_[p]),
    HasSum (fun n : ℕ => x^n / (n.factorial : ℂ_[p])) (NormedSpace.exp x) ↔
    ‖x‖ < PadicComplex.expRadius p
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Main ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial
public abbrev cpAlg (p : ℕ) [Fact p.Prime] := algebraicClosure ℚ ℂ_[p]
public def Independence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a)
public def Relations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    RingHom.ker (aeval (R := cpAlg p) (log ∘ a)) =
      Ideal.span {A | ∃ n : ι → ℤ, A = ∑ i : ι, (n i : MvPolynomial ι (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i)^m = (p : ℂ_[p]) ^ z}
public def MeasureBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial ι ℤ, A ≠ 0 → A.totalDegree ≤ k → (∀ m, ‖A.coeff m‖ ≤ H) →
        aeval (log ∘ a) A ≠ 0 ∧
        -Real.logb 2 ‖aeval (log ∘ a) A‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C)
public def FourExponentials : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x y : Fin 2 → ℂ_[p]),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    (∀ i j, ‖x i * y j‖ < expRadius p) →
    ∃ i j, Transcendental ℚ (NormedSpace.exp (x i * y j))
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Specialization ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
variable {p : ℕ} [Fact p.Prime]
public def logs (p : ℕ) [Fact p.Prime] : Set ℂ_[p] :=
  {x | ∃ a : ℂ_[p], a ≠ 0 ∧ IsAlgebraic ℚ a ∧ PadicComplex.log a = x}
public abbrev logRing (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [Algebra k ℂ_[p]] :
    Subalgebra k ℂ_[p] :=
  Algebra.adjoin k (logs p)
public def Specialization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra k ℂ_[p]],
    (∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x)) →
    ∀ {G : Type} [AddCommGroup G] {A : Type} [CommRing A] [Algebra k A]
      (g : G →+ ℂ_[p]) (h : G →+ A), (∀ x, g x = 0 → h x = 0) →
      ∃ φ : logRing p k →ₐ[k] A, ∀ x (hx : g x ∈ logs p),
        φ ⟨g x, Algebra.subset_adjoin hx⟩ = h x
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Series ===
section
noncomputable section
namespace PadicComplex
open Topology Filter
namespace LogTheory
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [NormedField K]
  [NormedAlgebra ℚ_[p] K]
include p
lemma norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
lemma norm_p_lt_one : ‖(p : K)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
  exact Padic.norm_p_lt_one
lemma norm_natCast {n : ℕ} (hn : 0 < n) :
    ‖(n : K)‖ = ((p : ℝ) ^ padicValNat p n)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn.ne'),
    Padic.valuation_natCast, zpow_neg, zpow_natCast]
lemma inv_norm_natCast_le (n : ℕ) :
    ‖(n : K)‖⁻¹ ≤ (n : ℝ) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  rw [norm_natCast p K hn, inv_inv]
  exact_mod_cast Nat.le_of_dvd hn (pow_padicValNat_dvd (p := p))
lemma tendsto_pow_p : Tendsto (fun n : ℕ => (p : K)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt_one p K)
variable {K}
omit p in
private lemma summable_bound {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖x‖^(n+1)) := by
  have := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖‖x‖‖ < 1 from by simpa)
  simpa using (summable_nat_add_iff 1).mpr this
private lemma norm_term_le {c : K} (hc : ‖c‖ ≤ 1) (x : K) (n : ℕ) :
    ‖c * x ^ (n+1) / ((n : K) + 1)‖ ≤ ((n : ℝ) + 1) * ‖x‖^(n+1) := by
  rw [norm_div, norm_mul, norm_pow, div_eq_inv_mul]
  nth_rw 2 [← one_mul (‖x‖^(n+1))]
  gcongr
  simpa using inv_norm_natCast_le p K (n+1)
private lemma sum_series [CompleteSpace K] {x : K} (h : ‖x‖ < 1) :
    Summable (fun n : ℕ => (-1)^n * x^(n+1) / ((n : K) + 1)) :=
  (summable_bound h).of_norm_bounded fun n => norm_term_le p (by simp) x n
variable [CharZero K]
omit p in
private lemma choose_shift {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (m.choose (k+1) : K) = m * ((m-1).choose k : K) / ((k : K) + 1) := by
  cases m with
  | zero => cases hm
  | succ m =>
    rw [Nat.succ_sub_one]
    apply (eq_div_iff (show (k : K) + 1 ≠ 0 by exact_mod_cast k.succ_ne_zero)).mpr
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
private lemma choose_limit (k : ℕ) :
    Tendsto (fun n => ((p^n-1).choose k : K)) atTop (𝓝 ((-1)^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_neg_one, ← zero_sub]
    have little := ((tendsto_pow_p p K).mul ih).div_const ((k : K)+1)
    rw [zero_mul, zero_div] at little
    refine (little.sub ih).congr fun n => ?_
    have hp' : 0 < p^n := pow_pos hp.out.pos n
    rw [← Nat.cast_pow, ← choose_shift hp', Nat.choose_succ_right _ _ hp', Nat.cast_add,
      add_sub_cancel_left]
omit p in
private lemma tsum_choose {m : ℕ} (hm : 0 < m) (x : K) :
    (∑' k : ℕ, ((m-1).choose k : K) * x^(k+1) / ((k : K) + 1)) =
    ((1+x)^m - 1) / m := by
  rw [tsum_eq_sum (s := Finset.range m)]
  · rw [add_comm 1 x, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [add_sub_cancel_right, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [choose_shift hm]
    have : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  · intro k hk
    rw [Finset.mem_range] at hk
    simp [Nat.choose_eq_zero_of_lt (show m-1 < k by omega)]
variable [CompleteSpace K] [IsUltrametricDist K]
private lemma limit_series {x : K} (h : ‖x‖ < 1) :
    Tendsto (fun n : ℕ => ((1+x) ^ (p^n) - 1) / (p : K)^n) atTop
      (𝓝 (∑' k : ℕ, (-1)^k * x^(k+1) / ((k : K)+1))) := by
  refine (tendsto_tsum_of_dominated_convergence (summable_bound h)
    (fun k => ((choose_limit p k).mul_const (x^(k+1))).div_const ((k : K)+1))
    (Eventually.of_forall fun n k =>
      norm_term_le p (IsUltrametricDist.norm_natCast_le_one _ _) x k)).congr ?_
  intro n
  rw [tsum_choose (pow_pos hp.out.pos n), Nat.cast_pow]
public def localLog {L : Type*} [NormedField L] (x : L) : L :=
  ∑' k : ℕ, (-1)^k * (x-1)^(k+1) / ((k : L)+1)
omit [CharZero K] [IsUltrametricDist K] in
lemma hasSum_localLog {x : K} (h : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (-1)^k * x^(k+1) / ((k : K)+1)) (localLog (1+x)) := by
  rw [localLog, add_sub_cancel_left]
  exact (sum_series p h).hasSum
lemma tendsto_localLog {x : K} (h : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => (x ^ (p^n) - 1) / (p : K)^n) atTop (𝓝 (localLog x)) := by
  simpa only [localLog, add_sub_cancel] using limit_series p h
section
omit p [CharZero K] [CompleteSpace K]
open IsUltrametricDist
lemma norm_eq_of_sub_lt {x y : K} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa only [sub_add_cancel, max_eq_right h.le] using norm_add_eq_max_of_norm_ne_norm h.ne
lemma close_norm {x : K} (hx : ‖x-1‖ < 1) : ‖x‖ = 1 := by
  simpa using norm_eq_of_sub_lt (x := x) (y := 1) (by simpa using hx)
lemma close_ne {x : K} (hx : ‖x-1‖ < 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [close_norm hx]; exact one_ne_zero)
lemma close_mul {r : ℝ} (hr : r ≤ 1) {x y : K} (hx : ‖x-1‖ < r) (hy : ‖y-1‖ < r) :
    ‖x*y-1‖ < r := by
  rw [show x*y-1 = (x-1)*y + (y-1) by ring]
  refine (norm_add_le_max ..).trans_lt (max_lt ?_ hy)
  rwa [norm_mul, close_norm (hy.trans_le hr), mul_one]
lemma close_inv {r : ℝ} (hr : r ≤ 1) {x : K} (hx : ‖x-1‖ < r) : ‖x⁻¹-1‖ < r := by
  have hne := close_ne (hx.trans_le hr)
  rwa [show x⁻¹-1 = -(x-1)/x by field_simp; ring, norm_div, norm_neg, close_norm (hx.trans_le hr),
    div_one]
end
lemma tendsto_pow_pow {x : K} (hx : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => x ^ (p^n)) atTop (𝓝 1) := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_p p K)).add_const 1
  rw [mul_zero, zero_add] at h
  refine h.congr fun n => ?_
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)), sub_add_cancel]
lemma localLog_mul {x y : K} (hx : ‖x-1‖ < 1) (hy : ‖y-1‖ < 1) :
    localLog (x*y) = localLog x + localLog y := by
  have h := ((tendsto_localLog p hx).mul (tendsto_pow_pow p hy)).add (tendsto_localLog p hy)
  rw [mul_one] at h
  refine tendsto_nhds_unique (tendsto_localLog p (close_mul le_rfl hx hy)) (h.congr fun n => ?_)
  rw [mul_pow]
  ring
end LogTheory
end PadicComplex
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Approximation ===
section
namespace PadicComplex
namespace LogTheory
public def Approximation (p : ℕ) (K : Type*) [NormedField K] : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (x : K), x ≠ 0 →
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : K) ^ z - 1‖ < r
variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]
section Compact
variable [NormedAlgebra ℚ_[p] K]
private lemma shell (x : K) (hx : x ≠ 0) :
    ∃ z : ℤ, ‖x * (p : K) ^ z‖ ∈ Set.Icc 1 (p : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨z, lo, hi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx) h
  refine ⟨z, ?_⟩
  rw [norm_mul, norm_zpow, norm_p, inv_zpow, ← div_eq_mul_inv]
  have : 0 < (p : ℝ) := zero_lt_one.trans h
  have hz : 0 < (p : ℝ)^z := by positivity
  rw [zpow_add₀ this.ne', zpow_one, mul_comm] at hi
  exact ⟨(one_le_div hz).mpr lo, (div_le_iff₀ hz).mpr hi.le⟩
lemma approximation_of_proper [ProperSpace K] : Approximation p K := by
  intro r hr x hx
  choose z hz using fun n : ℕ => shell p (x^n) (pow_ne_zero _ hx)
  let u (n : ℕ) := x ^ n * (p : K) ^ z n
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : K) (p : ℝ)).tendsto_subseq
    (x := u) (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hz n).2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq r hr
  have hlt := hφ (Nat.lt_succ_self N)
  refine ⟨_, Nat.sub_pos_of_lt hlt, z (φ (N+1)) - z (φ N), ?_⟩
  have lo : 1 ≤ ‖u (φ N)‖ := (hz _).1
  have hne := norm_pos_iff.mp (zero_lt_one.trans_le lo)
  have hpne : (p : K) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_p]
    have := hp.out.pos
    positivity
  rw [pow_sub₀ x hx hlt.le, ← div_eq_mul_inv, zpow_sub₀ hpne, div_mul_div_comm]
  change ‖u _ / u _ - 1‖ < r
  rw [div_sub_one hne, norm_div, ← dist_eq_norm]
  exact (div_le_self dist_nonneg lo).trans_lt (hN (N+1) (Nat.le_succ _))
end Compact
lemma close_pow [IsUltrametricDist K] {r : ℝ} (hr : r ≤ 1)
    {x : K} (hx : ‖x-1‖ < r) (n : ℕ) : ‖x^n-1‖ < r := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans_lt hx
  | succ n ih => rw [pow_succ]; exact close_mul hr ih hx
open IntermediateField in
lemma approximation_of_algebraic [NormedAlgebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] :
    Approximation p K := by
  intro r hr x hx
  let L := ℚ_[p]⟮x⟯
  let y : L := AdjoinSimple.gen ℚ_[p] x
  have : FiniteDimensional ℚ_[p] L :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have := FiniteDimensional.proper ℚ_[p] L
  have hy : y ≠ 0 := fun h => hx (congrArg L.val h)
  obtain ⟨n, hn, z, hz⟩ := approximation_of_proper p r hr y hy
  refine ⟨n, hn, z, ?_⟩
  change ‖L.val _‖ < r at hz
  rw [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at hz
  exact hz
lemma approximation_padics : Approximation p ℚ_[p] :=
  approximation_of_proper p
lemma approximation_cp : Approximation p ℂ_[p] := by
  intro r hr x hx
  let ε := min r 1
  have hpos : 0 < ε := lt_min hr zero_lt_one
  have hle : ε ≤ 1 := min_le_right _ _
  have hx' := norm_pos_iff.mpr hx
  let f := algebraMap (PadicAlgCl p) ℂ_[p]
  have hd : DenseRange f := UniformSpace.Completion.denseRange_coe
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (mul_pos hpos hx')
  have h1 : ‖f y / x - 1‖ < ε := by
    rwa [div_sub_one hx, norm_div, div_lt_iff₀ hx', ← dist_eq_norm, dist_comm]
  have hfy : f y ≠ 0 := (div_ne_zero_iff.mp (close_ne (h1.trans_le hle))).1
  obtain ⟨n, hn, z, hz⟩ := approximation_of_algebraic p ε hpos y
    (fun h => hfy (by rw [h, map_zero]))
  have h2 : ‖f y ^ n * (p : ℂ_[p]) ^ z - 1‖ < ε := by
    have : ‖f (y ^ n * (p : PadicAlgCl p) ^ z - 1)‖ < ε := by
      change ‖((_ : PadicAlgCl p) : ℂ_[p])‖ < ε
      rwa [norm_extends]
    rwa [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at this
  have h := close_mul hle (close_pow hle (close_inv hle h1) n) h2
  rw [inv_div, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hfy] at h
  exact ⟨n, hn, z, h.trans_le (min_le_left ..)⟩
end LogTheory
lemma exists_power_close {p : ℕ} [Fact p.Prime]
    {x : ℂ_[p]} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : ℂ_[p]) ^ z - 1‖ < r :=
  LogTheory.approximation_cp p r hr x hx
end PadicComplex
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Basic ===
section
noncomputable section
namespace PadicComplex
open LogTheory
variable {K : Type*} [NormedField K]
section Extension
variable [IsUltrametricDist K]
private def small (K : Type*) [NormedField K] [IsUltrametricDist K] : Subgroup Kˣ where
  carrier := {x | ‖(x : K) - 1‖ < 1}
  mul_mem' := close_mul le_rfl
  inv_mem' {x} hx := by
    show ‖((x⁻¹ : Kˣ) : K) - 1‖ < 1
    rw [Units.val_inv_eq_inv_val]
    exact close_inv le_rfl hx
  one_mem' := by show ‖(1 : K) - 1‖ < 1; simp
private theorem injective_small (t : Kˣ) (ht : ‖(t : K)‖ < 1) :
    Function.Injective
      ((QuotientGroup.mk' (Subgroup.zpowers t)).comp (small K).subtype) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
    ((QuotientGroup.eq_one_iff (N := Subgroup.zpowers t) x.val).mp hx)
  have heq : ‖(x.val : K)‖ = 1 := close_norm x.property
  rw [← hz, Units.val_zpow_eq_zpow_val, norm_zpow] at heq
  have : z = 0 := by
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr t.ne_zero) ht).injective
    exact heq.trans (zpow_zero _).symm
  apply Subtype.ext
  rw [← hz, this, zpow_zero]
  rfl
theorem exists_log (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [CharZero K] [CompleteSpace K] : ∃ f : K → K, IsLog p f := by
  classical
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let t := Units.mk0 (p : K) hpne
  let q := QuotientGroup.mk' (Subgroup.zpowers t)
  let g : Additive (small K) →+ K := AddMonoidHom.mk'
    (fun x => localLog (x.toMul.val : K))
    (fun x y => localLog_mul p x.toMul.property y.toMul.property)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom
    (M := Additive (small K)) (N := Additive (Kˣ ⧸ Subgroup.zpowers t))
    (MonoidHom.toAdditive (q.comp (small K).subtype))
    (by exact injective_small t (norm_p_lt_one p K)) g
  refine ⟨(fun x => if hx : x ≠ 0 then h (.ofMul (q (Units.mk0 x hx))) else 0), ?_⟩
  constructor
  · simp
  · intro x y hx hy
    rw [dif_pos hx, dif_pos hy, dif_pos (mul_ne_zero hx hy), Units.mk0_mul, map_mul,
      ← map_add]
    rfl
  · have : q t = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    rw [dif_pos hpne, this]
    exact h.map_zero
  · intro x hx
    have h' : ‖1+x-1‖ < 1 := by simpa
    rw [dif_pos (close_ne h')]
    have he := DFunLike.congr_fun hh (.ofMul ⟨Units.mk0 _ (close_ne h'), h'⟩)
    change h (.ofMul (q (Units.mk0 _ (close_ne h')))) = localLog (1+x) at he
    rw [he]
    exact hasSum_localLog p hx
end Extension
namespace IsLog
variable {p : ℕ} {f : K → K} (hf : IsLog p f)
include hf
lemma one : f 1 = 0 := by
  simpa using (hf.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero)
lemma pow (x : K) (n : ℕ) : f (x^n) = n * f x := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, hf.at_zero]
    rw [pow_succ, hf.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]
lemma inv (x : K) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp [hx, hf.at_zero]
  rw [eq_neg_iff_add_eq_zero, ← hf.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, hf.one]
lemma zpow (x : K) (z : ℤ) : f (x^z) = z * f x := by
  cases z using Int.rec with
  | ofNat n => simp [hf.pow]
  | negSucc n => simp [hf.inv, hf.pow]; ring
variable [hp : Fact p.Prime] [CharZero K]
lemma balanced {x : K} (hx : x ≠ 0) (n : ℕ) (z : ℤ) :
    f (x ^ n * (p : K) ^ z) = n * f x := by
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hf.mul (pow_ne_zero _ hx) (zpow_ne_zero _ hpne), hf.pow, hf.zpow, hf.at_p, mul_zero, add_zero]
lemma map {L : Type*} [NormedField L] [CharZero L] {g : L → L}
    (hg : IsLog p g) (hap : Approximation p K) (i : K →+* L) (hi : Isometry i) (x : K) :
    i (f x) = g (i x) := by
  have small {y : K} (hy : ‖y-1‖ < 1) : i (f y) = g (i y) := by
    have h := (hf.series hy).map i hi.continuous
    rw [add_sub_cancel] at h
    simp only [Function.comp_def, map_div₀, map_add, map_mul, map_pow, map_natCast, map_neg,
      map_one] at h
    refine h.unique ?_
    have hy' : ‖i (y-1)‖ < 1 := by rwa [hi.norm_map_of_map_zero (map_zero i)]
    have := hg.series hy'
    rwa [show 1 + i (y-1) = i y by rw [map_sub, map_one, add_sub_cancel]] at this
  by_cases hx : x = 0
  · rw [hx, hf.at_zero, map_zero, hg.at_zero]
  obtain ⟨n, hn, z, hz⟩ := hap 1 zero_lt_one x hx
  have h := small hz
  rw [hf.balanced hx, map_mul, map_mul, map_pow, map_zpow₀, map_natCast, map_natCast,
    hg.balanced ((map_ne_zero i).mpr hx)] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h
lemma unique (hap : Approximation p K) {g} (hg : IsLog p g) : f = g :=
  funext (hf.map hg hap (.id K) isometry_id)
end IsLog
variable {p : ℕ} [Fact p.Prime]
variable (p) in
lemma isLog : IsLog p (log : ℂ_[p] → ℂ_[p]) :=
  Classical.epsilon_spec (PadicComplex.exists_log p)
lemma log_zero : log (0 : ℂ_[p]) = 0 := (isLog p).at_zero
lemma log_one : log (1 : ℂ_[p]) = 0 := (isLog p).one
lemma log_p : log (p : ℂ_[p]) = 0 := (isLog p).at_p
lemma log_mul {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy
lemma log_inv (x : ℂ_[p]) : log x⁻¹ = -log x := (isLog p).inv x
lemma log_pow (x : ℂ_[p]) (n : ℕ) : log (x^n) = n * log x := (isLog p).pow x n
lemma log_zpow (x : ℂ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z
lemma hasSum_log {x : ℂ_[p]} (h : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (-1)^n * x^(n+1)/((n : ℂ_[p])+1)) (log (1+x)) :=
  (isLog p).series h
end PadicComplex
namespace Padic
open PadicComplex (IsLog)
variable {p : ℕ} [Fact p.Prime]
variable (p) in
lemma isLog : IsLog p (log : ℚ_[p] → ℚ_[p]) :=
  Classical.epsilon_spec (PadicComplex.exists_log p)
lemma log_zero : log (0 : ℚ_[p]) = 0 := (isLog p).at_zero
lemma log_one : log (1 : ℚ_[p]) = 0 := (isLog p).one
lemma log_p : log (p : ℚ_[p]) = 0 := (isLog p).at_p
lemma log_mul {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy
lemma log_inv (x : ℚ_[p]) : log x⁻¹ = -log x := (isLog p).inv x
lemma log_pow (x : ℚ_[p]) (n : ℕ) : log (x^n) = n * log x := (isLog p).pow x n
lemma log_zpow (x : ℚ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z
lemma hasSum_log {x : ℚ_[p]} (h : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (-1)^n * x^(n+1)/((n : ℚ_[p])+1)) (log (1+x)) :=
  (isLog p).series h
end Padic
open PadicComplex PadicComplex.LogTheory
lemma PadicComplex.log_algebraMap {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    log (algebraMap ℚ_[p] ℂ_[p] x) = algebraMap ℚ_[p] ℂ_[p] (Padic.log x) := by
  symm
  refine (Padic.isLog p).map (isLog p) (approximation_padics p) _ ?_ x
  refine Isometry.of_dist_eq fun _ _ => ?_
  rw [dist_eq_norm, ← map_sub, norm_algebraMap', dist_eq_norm]
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
theorem logCorrect : LogCorrect := by
  intro p _
  constructor
  · exact fun f => ⟨fun h => h.unique (approximation_cp p) (isLog p), by rintro rfl; exact isLog p⟩
  · exact fun f => ⟨fun h => h.unique (approximation_padics p) (Padic.isLog p),
      by rintro rfl; exact Padic.isLog p⟩
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp ===
section
noncomputable section
namespace PadicComplex
open Filter NormedSpace Topology
variable (p : ℕ) [hp : Fact p.Prime]
include hp in
private lemma p_real : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
lemma expRadius_pos : 0 < expRadius p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (p_real p)) _
lemma expRadius_lt_one : expRadius p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (p_real p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (p_real p)))
lemma expRadius_pow : expRadius p ^ (p-1) = (p : ℝ)⁻¹ := by
  rw [expRadius, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub hp.out.one_le,
    Nat.cast_one, div_mul_cancel₀ _ (sub_pos.mpr (p_real p)).ne', Real.rpow_neg_one]
lemma inv_p_le_expRadius : (p : ℝ)⁻¹ ≤ expRadius p := by
  rw [← expRadius_pow]
  exact pow_le_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.sub_pos_of_lt hp.out.one_lt).ne'
namespace LogTheory
variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]
private lemma norm_factorial (n : ℕ) :
    ‖(n.factorial : K)‖ = expRadius p ^ ((p-1) * padicValNat p n.factorial) := by
  rw [norm_natCast p K n.factorial_pos, pow_mul, expRadius_pow, inv_pow]
lemma le_norm_factorial (n : ℕ) :
    expRadius p ^ (n-1) ≤ ‖(n.factorial : K)‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [norm_factorial p]
  exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.le_sub_one_of_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn))
private lemma norm_factorial_pow (k : ℕ) :
    ‖((p^k).factorial : K)‖ = expRadius p ^ (p^k-1) := by
  have h : (p.digits (p ^ k)).sum = 1 := by
    rw [← mul_one (p^k), Nat.digits_base_pow_mul hp.out.one_lt zero_lt_one]
    simp [Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt]
  rw [norm_factorial p, sub_one_mul_padicValNat_factorial, h]
lemma le_radius :
    ENNReal.ofReal (expRadius p) ≤ (expSeries ℚ_[p] K).radius := by
  change ((expRadius p).toNNReal : ENNReal) ≤ _
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm, norm_inv,
    Real.coe_toNNReal _ (expRadius_pos p).le, ← div_eq_inv_mul]
  have hp' := expRadius_pos p
  exact div_le_one_of_le₀
    ((pow_le_pow_of_le_one hp'.le (expRadius_lt_one p).le
      (Nat.sub_le n 1)).trans (le_norm_factorial p _ n))
    (norm_nonneg _)
variable {p K}
lemma mem_exp_ball {x : K} (hx : ‖x‖ < expRadius p) :
    x ∈ Metric.eball 0 (expSeries ℚ_[p] K).radius := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (expRadius_pos p)).mpr hx)
    (le_radius p K)
variable [CompleteSpace K]
lemma hasSum_exp {x : K} (hx : ‖x‖ < expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : K)) (exp x) :=
  expSeries_div_hasSum_exp_of_mem_ball _ x (mem_exp_ball hx)
omit [CompleteSpace K] in
lemma norm_lt_of_exp_summable {x : K}
    (hx : Summable (fun n : ℕ => x^n / (n.factorial : K))) :
    ‖x‖ < expRadius p := by
  by_contra! h
  have lim := hx.tendsto_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)
  obtain ⟨k, hk⟩ := (lim.eventually (Metric.ball_mem_nhds _ (expRadius_pos p))).exists
  rw [dist_zero_right, Function.comp_apply, norm_div, norm_pow,
    norm_factorial_pow, div_lt_iff₀ (pow_pos (expRadius_pos p) _),
    ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)] at hk
  exact hk.not_ge (pow_le_pow_left₀ (expRadius_pos p).le h _)
lemma exp_add {x y : K} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    exp (x+y) = exp x * exp y :=
  exp_add_of_mem_ball (mem_exp_ball hx) (mem_exp_ball hy)
variable [IsUltrametricDist K]
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K] hp in
private lemma nat_mul_close {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    ‖(m : K)*x‖ < expRadius p := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg x)
    (IsUltrametricDist.norm_natCast_le_one K m)).trans_lt hx
lemma exp_nat_mul {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    exp ((m : K)*x) = exp x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, exp_add (nat_mul_close hx m) hx, ih, pow_succ]
section
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K]
lemma norm_hasSum_le {f : ℕ → K} {y : K} (hf : HasSum f y)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖f n‖ ≤ r) : ‖y‖ ≤ r := by
  refine le_of_tendsto' hf.tendsto_sum_nat.norm fun n => ?_
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (hb n))
omit [IsUltrametricDist K] in
private lemma error_le {x : K} (hx : ‖x‖ < expRadius p)
    (n : ℕ) {d : K} (hd : expRadius p ^ (n+1) ≤ ‖d‖) :
    ‖x‖^(n+2) / ‖d‖ ≤ ‖x‖^2 / expRadius p := by
  have hp' := expRadius_pos p
  rw [div_le_div_iff₀ ((pow_pos hp' _).trans_le hd) hp', pow_add, mul_comm (‖x‖^n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hd) (sq_nonneg _)
  rw [pow_succ]
  gcongr
private lemma norm_of_quadratic {x z : K} (hx : ‖x‖ < expRadius p)
    (hz : ‖z-x‖ ≤ ‖x‖^2 / expRadius p) : ‖z‖ = ‖x‖ := by
  by_cases h : x = 0
  · simpa [h] using hz
  refine norm_eq_of_sub_lt (hz.trans_lt ?_)
  rw [div_lt_iff₀ (expRadius_pos p), sq]
  gcongr
end
lemma norm_exp_error {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1 - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h0 := LogTheory.hasSum_exp hx
  have h := (hasSum_nat_add_iff' (f := fun n => x^n / (n.factorial : K)) 2).mpr h0
  simp [Finset.sum_range_succ, ← sub_sub] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_pow]
  exact error_le hx n (le_norm_factorial p K (n+2))
lemma norm_exp_sub_one {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1‖ = ‖x‖ :=
  norm_of_quadratic hx (norm_exp_error hx)
section
omit [CompleteSpace K]
variable {f : K → K}
lemma norm_log_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (1+x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h := (hasSum_nat_add_iff' 1).mpr (hf.series (hx.trans (expRadius_lt_one p)))
  simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul, Nat.cast_zero,
    div_one] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    ← Nat.cast_add_one]
  refine error_le hx n ((le_norm_factorial p K (n+2)).trans ?_)
  rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
lemma norm_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    ‖f x‖ = ‖x-1‖ := by
  simpa only [add_sub_cancel] using norm_of_quadratic hx (norm_log_error hf hx)
lemma norm_log_sub_log (hf : IsLog p f) {x y : K}
    (hx : ‖x-1‖ < expRadius p) (hy : ‖y-1‖ < expRadius p) :
    ‖f x - f y‖ = ‖x-y‖ := by
  have h := expRadius_lt_one p
  have hy' := close_inv h.le hy
  rw [sub_eq_add_neg, ← hf.inv, ← hf.mul (close_ne (hx.trans h)) (close_ne (hy'.trans h)),
    norm_log hf (close_mul h.le hx hy'), ← div_eq_mul_inv,
    div_sub_one (close_ne (hy.trans h)), norm_div, close_norm (hy.trans h), div_one]
end
variable {f : K → K}
private lemma norm_log_exp_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (exp x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have he := norm_exp_sub_one hx
  have h := norm_log_error hf (he.trans_lt hx)
  rw [add_sub_cancel, he] at h
  rw [← sub_add_sub_cancel (f (exp x)) (exp x - 1) x]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (norm_exp_error hx))
lemma log_exp (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    f (exp x) = x := by
  have lim := (tendsto_pow_p p K).norm.mul_const (‖x‖^2 / expRadius p)
  rw [norm_zero, zero_mul] at lim
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto' lim fun n => ?_
  have h := norm_log_exp_error hf (nat_mul_close hx (p^n))
  rw [exp_nat_mul hx, hf.pow, ← mul_sub, Nat.cast_pow, norm_mul, norm_mul,
    mul_pow, mul_div_assoc, sq, mul_assoc] at h
  refine le_of_mul_le_mul_left h ?_
  rw [norm_pow, norm_p]
  have := hp.out.pos
  positivity
lemma exp_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    exp (f x) = x := by
  have h := (norm_log hf hx).trans_lt hx
  have := norm_log_sub_log hf ((norm_exp_sub_one h).trans_lt h) hx
  rw [log_exp hf h, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
  exact this
section
omit [CompleteSpace K]
lemma kernel [CharZero K] (hf : IsLog p f) (ha : Approximation p K)
    {x : K} (hx : x ≠ 0) :
    f x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, x ^ m = (p : K)^z := by
  constructor
  · intro h
    obtain ⟨m, hm, z, hz⟩ := ha _ (expRadius_pos p) x hx
    refine ⟨m, hm, -z, ?_⟩
    have := (norm_log hf hz).symm
    rw [hf.balanced hx, h, mul_zero, norm_zero, norm_eq_zero, sub_eq_zero] at this
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  · rintro ⟨m, hm, z, h⟩
    apply_fun f at h
    rw [hf.pow, hf.zpow, hf.at_p, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
lemma continuousAt_log (hf : IsLog p f) {x : K} (hx : x ≠ 0) :
    ContinuousAt f x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min ε (expRadius p) * ‖x‖, mul_pos (lt_min hε (expRadius_pos p)) (by positivity), ?_⟩
  intro y hy
  have h : ‖y/x-1‖ < min ε (expRadius p) := by
    rwa [div_sub_one hx, norm_div, div_lt_iff₀ (by positivity), ← dist_eq_norm]
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  rw [← div_mul_cancel₀ y hx, hf.mul (close_ne (h₂.trans (expRadius_lt_one p))) hx,
    dist_eq_norm, add_sub_cancel_right, norm_log hf h₂]
  exact h₁
end
end LogTheory
variable {p}
lemma hasSum_exp {x : ℂ_[p]} (hx : ‖x‖ < expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : ℂ_[p])) (exp x) :=
  LogTheory.hasSum_exp hx
lemma log_exp {x : ℂ_[p]} (hx : ‖x‖ < expRadius p) : log (exp x) = x :=
  LogTheory.log_exp (isLog p) hx
lemma exp_log {x : ℂ_[p]} (hx : ‖x-1‖ < expRadius p) : exp (log x) = x :=
  LogTheory.exp_log (isLog p) hx
lemma norm_log {x : ℂ_[p]} (hx : ‖x-1‖ < expRadius p) : ‖log x‖ = ‖x-1‖ :=
  LogTheory.norm_log (isLog p) hx
lemma log_eq_zero {x : ℂ_[p]} (hx : x ≠ 0) :
    log x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, x ^ m = (p : ℂ_[p])^z :=
  LogTheory.kernel (isLog p) (LogTheory.approximation_cp p) hx
lemma continuousAt_log {x : ℂ_[p]} (hx : x ≠ 0) : ContinuousAt log x :=
  LogTheory.continuousAt_log (isLog p) hx
lemma exp_ne_zero {x : ℂ_[p]} (hx : ‖x‖ < expRadius p) : exp x ≠ 0 :=
  LogTheory.close_ne ((LogTheory.norm_exp_sub_one hx).trans_lt (hx.trans (expRadius_lt_one p)))
end PadicComplex
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex
theorem expRadiusCorrect : ExpRadiusCorrect :=
  fun _ _ _ => ⟨fun h => LogTheory.norm_lt_of_exp_summable h.summable, hasSum_exp⟩
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Centered ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
section Center
variable {E : Type} [NormedField E] [CharZero E]
public def logMean (x : E) : ℝ :=
  Real.log ‖((minpoly ℚ x).aroots E).prod‖ / (minpoly ℚ x).natDegree
public def logCentered (x : E) : ℝ :=
  Real.log ‖x‖ - logMean x
variable [IsAlgClosed E]
open IntermediateField
lemma logMean_apply {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (i : F →ₐ[ℚ] E) (x : F) :
    logMean (i x) =
      Real.log ‖algebraMap ℚ E (Algebra.norm ℚ x)‖ / Module.finrank ℚ F := by
  have hne : (Module.finrank ℚ⟮x⟯ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [logMean, minpoly.algHom_eq i i.injective, Algebra.norm_eq_prod_roots E (IsAlgClosed.splits _),
    ← Module.finrank_mul_finrank ℚ ℚ⟮x⟯, Nat.cast_mul,
    adjoin.finrank (Algebra.IsIntegral.isIntegral x), norm_pow, Real.log_pow,
    mul_comm _ (Real.log _), mul_div_mul_right _ _ hne]
private lemma logMean_mul_aux {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (i : F →ₐ[ℚ] E) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logMean (i x * i y) = logMean (i x) + logMean (i y) := by
  rw [← map_mul, logMean_apply, logMean_apply, logMean_apply, map_mul, map_mul,
    norm_mul, Real.log_mul, add_div]
  all_goals simp [Algebra.norm_eq_zero_iff, hx, hy]
lemma logMean_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (ax : IsAlgebraic ℚ x) (ay : IsAlgebraic ℚ y) :
    logMean (x*y) = logMean x + logMean y := by
  let F := ℚ⟮x,y⟯
  have := finiteDimensional_adjoin_pair ax.isIntegral ay.isIntegral
  let x' : F := ⟨x, subset_adjoin ℚ _ (by simp)⟩
  let y' : F := ⟨y, subset_adjoin ℚ _ (by simp)⟩
  exact logMean_mul_aux F.val (x := x') (y := y')
    (fun h => hx (congrArg Subtype.val h)) (fun h => hy (congrArg Subtype.val h))
lemma logCentered_rat (q : ℚ) : logCentered (algebraMap ℚ E q) = 0 := by
  have h := logMean_apply (Algebra.ofId ℚ E) q
  rw [logCentered, show logMean (algebraMap ℚ E q) = _ from h]
  simp
lemma logCentered_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (ax : IsAlgebraic ℚ x) (ay : IsAlgebraic ℚ y) :
    logCentered (x*y) = logCentered x + logCentered y := by
  rw [logCentered, norm_mul, Real.log_mul (by simpa) (by simpa), logMean_mul hx hy ax ay,
    logCentered, logCentered]
  ring
end Center
variable {p : ℕ} [hp : Fact p.Prime]
open PadicComplex
public def logElt (x : ℂ_[p]) (hx : IsAlgebraic ℚ x) : logRing p ℚ :=
  ⟨log x, by
    by_cases h : x = 0
    · rw [h, log_zero]
      exact zero_mem _
    · exact Algebra.subset_adjoin ⟨x, h, hx, rfl⟩⟩
lemma specialize_field (hs : Specialization) {L : Type} [Field L] (j : L →+* ℂ_[p])
    {A : Type} [Field A] [CharZero A] (f : L → A)
    (hf : ∀ x y, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y) (hfp : f p = 0) :
    ∃ φ : logRing p ℚ →ₐ[ℚ] A, ∀ x : L, x ≠ 0 → ∀ h, φ (logElt (j x) h) = f x := by
  have := j.charZero
  have ne (x : Lˣ) : j x ≠ 0 := (map_ne_zero _).mpr x.ne_zero
  let g : Additive Lˣ →+ ℂ_[p] := AddMonoidHom.mk' (fun x => log (j x.toMul)) (by
    intro x y
    change log (j (_ * _)) = _
    rw [map_mul, log_mul (ne _) (ne _)])
  let h : Additive Lˣ →+ A := AddMonoidHom.mk' (fun x => f x.toMul)
    (fun x y => hf _ _ x.toMul.ne_zero y.toMul.ne_zero)
  have hk (x) (hx : g x = 0) : h x = 0 := by
    obtain ⟨n, hn, z, hz⟩ := (log_eq_zero (ne x.toMul)).mp hx
    let t : Additive Lˣ := .ofMul (Units.mk0 (p : L) (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    have he : n • x = z • t := by
      change x.toMul ^ n = t.toMul ^ z
      apply Units.ext
      apply j.injective
      simpa [t] using hz
    have hh := congrArg h he
    rw [map_nsmul, map_zsmul, show h t = 0 from hfp, smul_zero, nsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨φ, hφ⟩ := hs p ℚ isAlgebraic_algebraMap g h hk
  exact ⟨φ, fun x hx ha => hφ (.ofMul (Units.mk0 x hx))
    ⟨j x, (map_ne_zero _).mpr hx, ha, rfl⟩⟩
lemma specialize_centered (hs : Specialization) {E : Type} [NormedField E]
    [CharZero E] [IsAlgClosed E] (j : algebraicClosure ℚ E →+* ℂ_[p]) :
    ∃ φ : logRing p ℚ →ₐ[ℚ] ℝ, ∀ x : algebraicClosure ℚ E, x ≠ 0 →
      ∀ h, φ (logElt (j x) h) = logCentered (x : E) := by
  refine specialize_field hs j (fun x => logCentered (x : E)) (fun x y hx hy =>
    logCentered_mul (by exact_mod_cast hx) (by exact_mod_cast hy)
      (mem_algebraicClosure_iff.mp x.property) (mem_algebraicClosure_iff.mp y.property)) ?_
  simpa using logCentered_rat (E := E) p
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.SUnit ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open NumberField
section
variable (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes)
public def SIntegers : Subalgebra (𝓞 K) K where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1}
  add_mem' hx hy v h := (v.isNonarchimedean _ _).trans (max_le (hx v h) (hy v h))
  mul_mem' hx hy v h := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) (hx v h)).trans (hy v h)
  algebraMap_mem' x v _ := v.abv_le_one x
variable {K S}
lemma mem_SIntegers {x : K} :
    x ∈ SIntegers K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x ≤ 1 :=
  Iff.rfl
lemma SIntegers_mono {T : Set Nat.Primes} (h : S ⊆ T) :
    SIntegers K S ≤ SIntegers K T :=
  fun _ hx v hv => hx v (fun he => hv (h he))
lemma mem_SIntegers_empty {x : K} :
    x ∈ SIntegers K ∅ ↔ IsIntegral ℤ x := by
  simp [mem_SIntegers, FinPlace.isIntegral_iff]
lemma mem_SIntegers_of_integral {x : K} (h : IsIntegral ℤ x) : x ∈ SIntegers K S :=
  SIntegers_mono (Set.empty_subset _) (mem_SIntegers_empty.mpr h)
public def SDenoms (S : Set Nat.Primes) : Submonoid ℕ :=
  Submonoid.closure (Subtype.val '' S)
lemma prime_mem_SDenoms {p : Nat.Primes} (hp : p ∈ S) : p.val ∈ SDenoms S :=
  Submonoid.subset_closure ⟨_, hp, rfl⟩
lemma SDenoms_ne_zero {d : ℕ} (h : d ∈ SDenoms S) : d ≠ 0 := by
  induction h using Submonoid.closure_induction with
  | mem _ h => obtain ⟨p, _, rfl⟩ := h; exact p.property.ne_zero
  | one => exact one_ne_zero
  | mul _ _ _ _ h₁ h₂ => exact mul_ne_zero h₁ h₂
lemma FinPlace.abv_nat_le_one' (v : FinPlace K) (d : ℕ) :
    v.abv d ≤ 1 := by
  simpa using v.abv_le_one d
lemma abv_SDenoms {v : FinPlace K} (hv : v.resPrime ∉ S) {d : ℕ} (h : d ∈ SDenoms S) :
    v.abv d = 1 := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨p, hp, rfl⟩ := h
    have ne : v.resPrime.val ≠ p.val := fun e => hv ((Subtype.ext e).symm ▸ hp)
    simpa using (v.abv_eq_one_iff p.val).mpr ((v.prime_mem_iff _ p.property).not.mpr ne)
  | one => simp
  | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, map_mul, h₁, h₂, one_mul]
private lemma exists_SDenominator (x : K) (hx : x ∈ SIntegers K S)
    (t : Finset (FinPlace K)) :
    ∃ d ∈ SDenoms S, ∀ v ∈ t, v.abv (d * x) ≤ 1 := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert v t _ ih =>
    obtain ⟨d, hd, hi⟩ := ih
    by_cases hle : v.abv (d * x) ≤ 1
    · exact ⟨d, hd, by simpa using And.intro hle hi⟩
    have hv : v.resPrime ∈ S := by
      by_contra h
      apply hle
      rw [map_mul, abv_SDenoms h hd, one_mul]
      exact hx v h
    have hpos := zero_lt_one.trans (not_le.mp hle)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hpos) v.abv_resPrime_lt_one
    refine ⟨_, mul_mem (pow_mem (prime_mem_SDenoms hv) n) hd, fun w hw => ?_⟩
    rw [Nat.cast_mul, mul_assoc, map_mul]
    rcases Finset.mem_insert.mp hw with he | he
    · rw [he, Nat.cast_pow, map_pow]
      exact ((lt_div_iff₀ hpos).mp hn).le
    · exact (mul_le_of_le_one_left (w.abv.nonneg _) (w.abv_nat_le_one' _)).trans (hi w he)
lemma mem_SIntegers_iff_exists {x : K} :
    x ∈ SIntegers K S ↔ ∃ d ∈ SDenoms S, IsIntegral ℤ (d * x) := by
  constructor
  · intro hx
    have hf : {v : FinPlace K | ¬v.abv x ≤ 1}.Finite :=
      Place.eventually_iff_fin.mp (Place.eventually_le_one x)
    obtain ⟨d, hd, hi⟩ := exists_SDenominator x hx hf.toFinset
    refine ⟨d, hd, (FinPlace.isIntegral_iff _).mpr fun v => ?_⟩
    by_cases h : v.abv x ≤ 1
    · rw [map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_nat_le_one' _)).trans h
    · exact hi _ (hf.mem_toFinset.mpr h)
  · rintro ⟨d, hd, hi⟩ v hv
    simpa only [map_mul, abv_SDenoms hv hd, one_mul] using (FinPlace.isIntegral_iff _).mp hi v
lemma SIntegers_eq_adjoin (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) :
    SIntegers K S = Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S) := by
  let A := Algebra.adjoin (𝓞 K) ((fun p => (p.val : K)⁻¹) '' S)
  apply le_antisymm
  · have hinv (d : ℕ) (hd : d ∈ SDenoms S) : (d : K)⁻¹ ∈ A := by
      induction hd using Submonoid.closure_induction with
      | mem _ h =>
        obtain ⟨p, hp, rfl⟩ := h
        exact Algebra.subset_adjoin ⟨p, hp, rfl⟩
      | one => simp
      | mul _ _ _ _ h₁ h₂ => rw [Nat.cast_mul, mul_inv]; exact mul_mem h₁ h₂
    intro x hx
    obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp hx
    rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (SDenoms_ne_zero hd)) x]
    exact mul_mem (hinv d hd) (A.algebraMap_mem ⟨_, hi⟩)
  · apply Algebra.adjoin_le
    rintro _ ⟨p, hp, rfl⟩ v hv
    rw [map_inv₀, abv_SDenoms hv (prime_mem_SDenoms hp), inv_one]
variable {L : Type*} [Field L] [NumberField L]
lemma map_mem_SIntegers (i : K →+* L) (x : K) :
    i x ∈ SIntegers L S ↔ x ∈ SIntegers K S := by
  rw [mem_SIntegers_iff_exists, mem_SIntegers_iff_exists]
  refine exists_congr (fun d => and_congr Iff.rfl ?_)
  rw [← map_natCast i, ← map_mul]
  exact isIntegral_algHom_iff i.toIntAlgHom i.injective
lemma norm_mem_SIntegers (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : L} (h : x ∈ SIntegers L S) :
    Algebra.norm K x ∈ SIntegers K S := by
  obtain ⟨d, hd, hi⟩ := mem_SIntegers_iff_exists.mp h
  refine mem_SIntegers_iff_exists.mpr ⟨_, pow_mem hd (Module.finrank K L), ?_⟩
  simpa only [map_mul, Algebra.norm_natCast, Nat.cast_pow] using Algebra.isIntegral_norm K hi
public def SUnits (K : Type*) [Field K] [NumberField K] (S : Set Nat.Primes) : Subgroup Kˣ where
  carrier := {x | ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1}
  one_mem' _ _ := map_one _
  mul_mem' hx hy v h := by rw [Units.val_mul, map_mul, hx v h, hy v h, one_mul]
  inv_mem' hx v h := by rw [Units.val_inv_eq_inv_val, map_inv₀, hx v h, inv_one]
lemma mem_SUnits {x : Kˣ} :
    x ∈ SUnits K S ↔ ∀ v : FinPlace K, v.resPrime ∉ S → v.abv x = 1 :=
  Iff.rfl
lemma SUnits_mono {T : Set Nat.Primes} (h : S ⊆ T) : SUnits K S ≤ SUnits K T :=
  fun _ hx v hv => hx v (fun he => hv (h he))
lemma mem_SUnits_iff {x : Kˣ} :
    x ∈ SUnits K S ↔ (x : K) ∈ SIntegers K S ∧ ((x⁻¹ : Kˣ) : K) ∈ SIntegers K S := by
  constructor
  · intro h
    have hi := (SUnits K S).inv_mem h
    exact ⟨fun v hv => (h v hv).le, fun v hv => (hi v hv).le⟩
  · rintro ⟨h,hi⟩ v hv
    refine le_antisymm (h v hv) ((inv_le_one₀ (v.abv.pos x.ne_zero)).mp ?_)
    simpa using hi v hv
lemma map_mem_SUnits (i : K →+* L) (x : Kˣ) :
    Units.map i.toMonoidHom x ∈ SUnits L S ↔ x ∈ SUnits K S := by
  rw [mem_SUnits_iff, mem_SUnits_iff]
  exact and_congr (map_mem_SIntegers i _) (map_mem_SIntegers i _)
lemma norm_mem_SUnits (K : Type*) [Field K] [NumberField K]
    [Algebra K L] {x : Lˣ} (h : x ∈ SUnits L S) :
    Units.map (Algebra.norm K) x ∈ SUnits K S :=
  mem_SUnits_iff.mpr ⟨norm_mem_SIntegers K (mem_SUnits_iff.mp h).1,
    norm_mem_SIntegers K (mem_SUnits_iff.mp h).2⟩
namespace SUnits
lemma subgroup_eq_units (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S = A.units :=
  Subgroup.ext fun _ => mem_SUnits_iff.trans (and_congr (h _) (h _))
public def equivUnitsOf (A : Submonoid K) (h : ∀ x : K, x ∈ SIntegers K S ↔ x ∈ A) :
    SUnits K S ≃* Aˣ :=
  (MulEquiv.subgroupCongr (subgroup_eq_units A h)).trans A.unitsEquivUnitsType
public def equivUnits : SUnits K S ≃* (SIntegers K S)ˣ :=
  equivUnitsOf (SIntegers K S).toSubmonoid (fun _ => Iff.rfl)
public def emptyEquiv : SUnits K ∅ ≃* (𝓞 K)ˣ :=
  equivUnitsOf (integralClosure ℤ K).toSubmonoid (fun _ => mem_SIntegers_empty)
public def map (i : K →+* L) : SUnits K S →* SUnits L S :=
  ((Units.map i.toMonoidHom).comp (SUnits K S).subtype).codRestrict _
    (fun x => (map_mem_SUnits i _).mpr x.property)
public def norm (K : Type*) [Field K] [NumberField K] [Algebra K L] :
    SUnits L S →* SUnits K S :=
  ((Units.map (Algebra.norm K)).comp (SUnits L S).subtype).codRestrict _
    (fun x => norm_mem_SUnits K x.property)
end SUnits
section P
public abbrev PUnits (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :=
  SUnits K {⟨p,hp.out⟩}
public abbrev puncturedIntegers (K : Type*) [Field K] (p : ℕ) : Subalgebra (𝓞 K) K :=
  Algebra.adjoin (𝓞 K) {(p : K)⁻¹}
variable {p : ℕ} [hp : Fact p.Prime]
lemma mem_PUnits {x : Kˣ} :
    x ∈ PUnits K p ↔ ∀ v : FinPlace K, v.resPrime.val ≠ p → v.abv x = 1 := by
  exact mem_SUnits.trans (forall_congr' fun _ => imp_congr (not_congr Subtype.ext_iff) Iff.rfl)
lemma puncturedIntegers_eq (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :
    puncturedIntegers K p = SIntegers K {⟨p,hp.out⟩} := by
  rw [SIntegers_eq_adjoin]
  exact congrArg (Algebra.adjoin (𝓞 K))
    (show (fun q : Nat.Primes => (q.val : K)⁻¹) '' {⟨p, hp.out⟩} =
      {(p : K)⁻¹} from Set.image_singleton).symm
public def PUnits.equivUnits : PUnits K p ≃* (puncturedIntegers K p)ˣ :=
  SUnits.equivUnitsOf (puncturedIntegers K p).toSubmonoid (by rw [puncturedIntegers_eq]; exact fun _ => Iff.rfl)
lemma mem_puncturedIntegers {x : K} :
    x ∈ puncturedIntegers K p ↔ ∃ n : ℕ, IsIntegral ℤ ((p : K)^n * x) := by
  rw [puncturedIntegers_eq, mem_SIntegers_iff_exists]
  erw [SDenoms, Set.image_singleton]
  simp [Submonoid.mem_closure_singleton]
lemma PUnits.rat {x : ℚˣ} (hx : x ∈ PUnits ℚ p) :
    ∃ z : ℤ, (x : ℚ) = (p : ℚ)^z ∨ (x : ℚ) = -(p : ℚ)^z := by
  have num (y : ℚ) (hy : y ∈ SIntegers ℚ {⟨p,hp.out⟩}) :
      ∃ (n : ℕ) (r : ℤ), (r : ℚ) = (p : ℚ)^n * y := by
    rw [← puncturedIntegers_eq, mem_puncturedIntegers] at hy
    obtain ⟨n, hi⟩ := hy
    exact ⟨n, (isIntegrallyClosed_iff ℚ).mp (by infer_instance) hi⟩
  obtain ⟨n,r,hr⟩ := num x (mem_SUnits_iff.mp hx).1
  obtain ⟨m,s,hs⟩ := num _ (mem_SUnits_iff.mp hx).2
  have he : r.natAbs ∣ p ^ (n+m) := by
    rw [← Int.natCast_dvd_natCast, Int.natAbs_dvd]
    use s
    apply_fun (fun t : ℤ => (t : ℚ))
    · push_cast
      rw [hr, hs, mul_mul_mul_comm, Units.mul_inv, mul_one, pow_add]
    · exact Int.cast_injective
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp.out).mp he
  have pne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  use (k:ℤ) - n
  rw [zpow_sub₀ pne, zpow_natCast, zpow_natCast, ← neg_div, eq_div_iff (pow_ne_zero n pne),
    eq_div_iff (pow_ne_zero n pne), mul_comm, ← hr]
  exact_mod_cast Int.natAbs_eq_iff.mp hk
lemma PUnits.norm_rat {x : Kˣ} (hx : x ∈ PUnits K p) :
    ∃ z : ℤ, Algebra.norm ℚ (x : K) = (p : ℚ)^z ∨ Algebra.norm ℚ (x : K) = -(p : ℚ)^z :=
  rat (norm_mem_SUnits ℚ hx)
end P
public def IsUniformizerPower (v : FinPlace K) (a : 𝓞 K) (n : ℕ) : Prop :=
  0 < n ∧ Ideal.span {a} = v.asIdeal ^ n
lemma FinPlace.exists_power_principal (v : FinPlace K) :
    ∃ a n, IsUniformizerPower v a n := by
  obtain ⟨n,hn,h⟩ := FinPlace.exists_common_principal_pow K
  obtain ⟨a,ha⟩ := h v
  exact ⟨a,n,hn,ha⟩
namespace IsUniformizerPower
variable {v : FinPlace K} {a : 𝓞 K} {n : ℕ} (ha : IsUniformizerPower v a n)
include ha
omit [NumberField K] in
lemma ne_zero : a ≠ 0 := by
  intro he
  have := pow_ne_zero n (show v.asIdeal ≠ 0 from v.ne_bot)
  rw [← ha.2, he, Ideal.span_singleton_eq_bot.mpr rfl] at this
  exact this rfl
omit [NumberField K] in
lemma coe_ne_zero : (a : K) ≠ 0 := by exact_mod_cast ha.ne_zero
lemma abv : v.abv a = (v.step ^ n)⁻¹ :=
  v.abv_of_span_eq_pow ha.2
lemma abv_lt : v.abv a < 1 := by
  rw [ha.abv]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step ha.1.ne')
lemma abv_ne {w : FinPlace K} (hw : w ≠ v) : w.abv a = 1 :=
  FinPlace.abv_of_span_eq_pow_ne ha.2 hw
lemma mem_SUnits (h : v.resPrime ∈ S) : Units.mk0 _ ha.coe_ne_zero ∈ SUnits K S :=
  fun _ hw => ha.abv_ne (fun e => hw (e.symm ▸ h))
lemma mem_PUnits {p : ℕ} [Fact p.Prime] (h : v.resPrime.val = p) :
    Units.mk0 _ ha.coe_ne_zero ∈ PUnits K p :=
  ha.mem_SUnits (Set.mem_singleton_iff.mpr (Subtype.ext h))
end IsUniformizerPower
end
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw ===
section
section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
public def LocalLaw : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ) (_ : 0 < s) (a : Fin s → ℂ_[p]),
    (∀ i, IsAlgebraic ℚ (a i)) →
    (∀ i, ‖a i - 1‖ < ((p : ℝ) ^ 4)⁻¹) →
    (∀ n : Fin s → ℤ, ∏ i, a i ^ n i = 1 → n = 0) →
    ∀ d : ℕ, 2 ≤ d →
    ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → ∀ A : MvPolynomial (Fin s) ℤ, A ≠ 0 →
      A.totalDegree ≤ d → (∀ m, ‖A.coeff m‖ ≤ H) →
      H ^ (-C) ≤ ‖MvPolynomial.aeval (PadicComplex.log ∘ a) A‖
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Reduction ===
section
noncomputable section
namespace PadicComplex
lemma log_prod {ι : Type*} {p : ℕ} [Fact p.Prime]
    {s : Finset ι} {x : ι → ℂ_[p]} (hne : ∀ i ∈ s, x i ≠ 0) :
    log (∏ i ∈ s, x i) = ∑ i ∈ s, log (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_one]
  | @insert i s hi IH =>
    rw [Finset.forall_mem_insert] at hne
    rw [Finset.prod_insert hi, Finset.sum_insert hi, log_mul hne.1
      (Finset.prod_ne_zero_iff.mpr hne.2), IH hne.2]
end PadicComplex
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem rescale_bound (h : LocalLaw) {s : ℕ} (hs : 0 < s)
    (a : Fin s → ℂ_[p]) (hne : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hli : LinearIndependent ℚ (log ∘ a)) :
    ∃ m : Fin s → ℕ, (∀ i, 0 < m i) ∧
      ∀ d : ℕ, ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → ∀ A : MvPolynomial (Fin s) ℤ,
        A ≠ 0 → A.totalDegree ≤ d → (∀ k, ‖A.coeff k‖ ≤ H) →
        H ^ (-C) ≤ ‖aeval (fun i => (m i : ℂ_[p]) * log (a i)) A‖ := by
  have hp' := hp.out.pos
  have hr : 0 < ((p : ℝ)^4)⁻¹ := by positivity
  choose m hm z hz using fun i => exists_power_close (hne i) hr
  let b (i : Fin s) := a i ^ m i * (p : ℂ_[p]) ^ z i
  have bne (i) : b i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hne i)) (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp'.ne'))
  have bl (i) : log (b i) = m i * log (a i) :=
    (isLog p).balanced (hne i) (m i) (z i)
  have balg (i) : IsAlgebraic ℚ (b i) :=
    mem_algebraicClosure_iff.mp (mul_mem
      (pow_mem (mem_algebraicClosure_iff.mpr (halg i)) _) (zpow_mem (natCast_mem _ _) _))
  have bindep (n : Fin s → ℤ) (hn : ∏ i, b i ^ n i = 1) : n = 0 := by
    have hen := congrArg log hn
    rw [log_prod (fun i _ => zpow_ne_zero (n i) (bne i)), log_one] at hen
    funext i
    have hi := Fintype.linearIndependent_iff.mp hli (fun i => (n i : ℚ) * m i)
    have hne' : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    refine Int.cast_eq_zero.mp ((mul_eq_zero.mp (hi ?_ i)).resolve_right hne')
    simpa [log_zpow, bl, Algebra.smul_def, mul_assoc] using hen
  refine ⟨m, hm, fun d => ?_⟩
  obtain ⟨C, Cpos, hC⟩ := h p s hs b balg hz bindep (max 2 d) (le_max_left ..)
  rw [← show log ∘ b = _ from funext bl]
  exact ⟨C, Cpos, fun H hH A hA hd => hC H hH A hA (hd.trans (le_max_right ..))⟩
end
private lemma unscale {ι K E : Type*} [Field K] [Field E] [Algebra K E]
    (m : ι → K) (hm : ∀ i, m i ≠ 0) (x : ι → E)
    (h : AlgebraicIndependent K (fun i => m i • x i)) :
    AlgebraicIndependent K x := by
  let f := aeval (R := K) (fun i => C (m i) * X i)
  let g := aeval (R := K) (fun i => C (m i)⁻¹ * X i)
  have hfg : f.comp g = AlgHom.id _ _ := by
    ext1 i
    simp only [f, g, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq,
      AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm i), map_one, one_mul]
  have he : (aeval (fun i => m i • x i)).comp g = aeval x := by
    ext i
    simp only [g, AlgHom.comp_apply, aeval_X, map_mul, aeval_C]
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm i), map_one, one_mul]
  have hg : Function.Injective g :=
    (show Function.LeftInverse f g from DFunLike.congr_fun hfg).injective
  unfold AlgebraicIndependent at *
  rw [← he]
  exact h.comp hg
private lemma bound_coeff {ι : Type*} (A : MvPolynomial ι ℤ) :
    ∃ H : ℝ, 2 ≤ H ∧ ∀ k, ‖A.coeff k‖ ≤ H := by
  refine ⟨max 2 (∑ k ∈ A.support, ‖A.coeff k‖), le_max_left .., fun k => ?_⟩
  by_cases hk : A.coeff k = 0
  · rw [hk, norm_zero]
    exact le_max_of_le_left (by norm_num)
  exact le_max_of_le_right (Finset.single_le_sum (fun _ _ => norm_nonneg _) (mem_support_iff.mpr hk))
section
variable {p : ℕ} [hp : Fact p.Prime]
local instance (priority := 2000) : SMul ℚ ℂ_[p] := Algebra.toSMul
private lemma independence_fin (h : LocalLaw) {s : ℕ} (hs : 0 < s)
    (a : Fin s → ℂ_[p]) (hne : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hli : LinearIndependent ℚ (log ∘ a)) :
    AlgebraicIndependent (cpAlg p) (log ∘ a) := by
  obtain ⟨m, hm, hbound⟩ := rescale_bound h hs a hne halg hli
  have hi : AlgebraicIndependent ℤ (fun i => (m i : ℂ_[p]) * log (a i)) := by
    rw [algebraicIndependent_iff]
    intro A hroot
    by_contra hA
    obtain ⟨C, _, hl⟩ := hbound A.totalDegree
    obtain ⟨H, hH, hcoeff⟩ := bound_coeff A
    have hb := hl H hH A hA le_rfl hcoeff
    rw [hroot, norm_zero] at hb
    exact (Real.rpow_pos_of_pos (by linarith : 0 < H) (-C)).not_ge hb
  have : Algebra.IsAlgebraic ℤ ℚ :=
    IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  apply AlgebraicIndependent.algebraicClosure
  apply unscale (fun i => (m i : ℚ)) (fun i => Nat.cast_ne_zero.mpr (hm i).ne')
  simpa only [Function.comp_apply, Algebra.smul_def, map_natCast] using hi.extendScalars ℚ
end
theorem Independence.assemblyStep : LocalLaw → Independence := by
  intro h p hp ι a hne halg hli
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  rcases isEmpty_or_nonempty t with hempty | hnon
  · exact algebraicIndependent_empty_type
  let e := Fintype.equivFin t
  have hi := independence_fin h Fintype.card_pos (fun i => a (e.symm i))
    (fun _ => hne _) (fun _ => halg _)
    (hli.comp _ (Subtype.val_injective.comp e.symm.injective))
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using hi.comp _ e.injective
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.GrossKuzmin ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open NumberField Arith PadicComplex
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]
namespace NormLog
public abbrev Fiber (v : PPlace F p) :=
  {σ : F →+* ℂ_[p] // PPlace.ofHom p σ = v}
lemma sum_fiber (x : F) (v : PPlace F p) :
    algebraMap ℚ_[p] ℂ_[p] (normLog p x v) = ∑ σ : Fiber v, log (σ.val x) := by
  by_cases hx : x = 0
  · simp [hx, normLog, Padic.log_zero, log_zero]
  rw [normLog, ← log_algebraMap, Algebra.norm_eq_prod_embeddings,
    ← Equiv.prod_comp (v.extensionEquiv _),
    ← log_prod (fun (σ : Fiber v) _ => (map_ne_zero σ.val).mpr hx)]
  exact congrArg log (Finset.prod_congr rfl (fun σ _ => v.extension_apply _ σ.property _))
private lemma log_negation (x : ℂ_[p]) : log (-x) = log x := by
  have h : (-x)^2 = x^2 := by ring
  replace h := congrArg log h
  rw [log_pow, log_pow] at h
  exact mul_left_cancel₀ (by norm_num) h
lemma sum_eq_zero {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v, normLog p (x : F) v = 0 := by
  apply (algebraMap ℚ_[p] ℂ_[p]).injective
  rw [map_zero, map_sum]
  simp_rw [sum_fiber]
  rw [Fintype.sum_fiberwise (PPlace.ofHom p) (fun σ : F →+* ℂ_[p] => log (σ x)),
    ← log_prod (fun (σ : F →+* ℂ_[p]) _ => (map_ne_zero σ).mpr x.ne_zero)]
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ_[p] (x : F)
  rw [← Equiv.prod_comp (RingHom.equivRatAlgHom F ℂ_[p])] at h
  change _ = ∏ σ : F →+* ℂ_[p], σ x at h
  rw [← h]
  obtain ⟨z, hz|hz⟩ := PUnits.norm_rat hx <;>
    simp only [hz, map_neg, map_zpow₀, map_natCast, log_negation, log_zpow, log_p, mul_zero]
lemma alg (σ : F →+* ℂ_[p]) (x : F) : IsAlgebraic ℚ (σ x) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map σ.toRatAlgHom).isAlgebraic
public def elt (x : F) (v : PPlace F p) : logRing p ℚ :=
  ∑ σ : Fiber v, logElt (σ.val x) (alg σ.val x)
lemma val_elt (x : F) (v : PPlace F p) :
    (elt x v).val = algebraMap ℚ_[p] ℂ_[p] (normLog p x v) := by
  rw [elt, sum_fiber]
  exact map_sum (logRing p ℚ).val _ _
lemma sum_elt {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v : PPlace F p, elt (x : F) v = 0 := by
  apply show Function.Injective (logRing p ℚ).val from Subtype.val_injective
  rw [map_zero, map_sum]
  simp_rw [Subalgebra.val_apply, val_elt]
  rw [← map_sum, sum_eq_zero hx, map_zero]
public def column (x : F) (v : PPlace F p) : ℝ :=
  v.val.deg * (Real.log (v.val.abv x) -
    Real.log ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ x)‖ / Module.finrank ℚ F)
lemma sum_centered (x : F) (v : PPlace F p) :
    ∑ σ : Fiber v, logCentered (σ.val x) = column x v := by
  unfold column
  rw [← v.card_fiber ℂ_[p], Nat.card_eq_fintype_card, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [logCentered, (PPlace.ofHom_eq_iff _ _).mp σ.property x]
  exact congrArg (_ - ·) (logMean_apply σ.val.toRatAlgHom x)
lemma specialize (hs : Specialization) (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    ∃ φ : logRing p ℚ →ₐ[ℚ] ℝ, ∀ x : F, x ≠ 0 → ∀ v : PPlace F p,
      φ (elt x v) = column x v := by
  obtain ⟨φ,hφ⟩ := specialize_centered hs (algebraicClosure ℚ ℂ_[p]).val.toRingHom
  refine ⟨φ, fun x hx v => ?_⟩
  rw [elt, map_sum, ← sum_centered]
  exact Finset.sum_congr rfl (fun σ _ =>
    hφ ⟨_, mem_algebraicClosure_iff.mpr (alg σ.val x)⟩
      (fun h => (map_ne_zero σ.val).mpr hx (congrArg Subtype.val h)) _)
lemma sum_column (hs : Specialization) {x : Fˣ} (hx : x ∈ PUnits F p) :
    ∑ v : PPlace F p, column (x : F) v = 0 := by
  obtain ⟨φ,hφ⟩ := specialize hs F p
  simp_rw [← hφ _ x.ne_zero]
  rw [← map_sum, sum_elt hx, map_zero]
public def Principal (x : F) (w : PPlace F p) : Prop :=
  ∃ (a : 𝓞 F) (n : ℕ), IsUniformizerPower w.val a n ∧ (a : F) = x
variable {x : F} {w : PPlace F p}
omit hp in
lemma Principal.ne_zero (h : Principal x w) : x ≠ 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact ha.coe_ne_zero
lemma Principal.unit (h : Principal x w) :
    Units.mk0 _ h.ne_zero ∈ PUnits F p := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact ha.mem_PUnits w.property
omit hp in
lemma Principal.abv (h : Principal x w) :
    Real.log (w.val.abv x) ≠ 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  exact (Real.log_neg (w.val.abv.pos ha.coe_ne_zero) ha.abv_lt).ne
omit hp in
lemma Principal.abv_ne (h : Principal x w) (v : PPlace F p) (hv : v ≠ w) :
    Real.log (v.val.abv x) = 0 := by
  obtain ⟨_,_,ha,rfl⟩ := h
  rw [ha.abv_ne (fun h => hv (Subtype.ext h)), Real.log_one]
omit hp in
lemma exists_principal (w : PPlace F p) : ∃ x, Principal x w := by
  obtain ⟨a,n,ha⟩ := w.val.exists_power_principal
  exact ⟨_,a,n,ha,rfl⟩
private lemma eq_of_sum {I G : Type} [Fintype I] [AddCommGroup G]
    {a b : I → G} (h : ∑ i, a i = ∑ i, b i)
    (i₀ : I) (he : ∀ i, i ≠ i₀ → a i = b i) : a = b := by
  funext i
  by_cases hi : i = i₀
  · rw [← Finset.add_sum_erase _ a (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ b (Finset.mem_univ i₀),
        Finset.sum_congr rfl (fun j hj => he j (Finset.mem_erase.mp hj).1)] at h
    exact hi.symm ▸ add_right_cancel h
  · exact he i hi
variable {I : Type} [Fintype I] [DecidableEq I]
lemma det_column_ne (hs : Specialization)
    (a : I → F) (r₀ c₀ : PPlace F p)
    (r : I ≃ {v // v ≠ r₀}) (c : I ≃ {v // v ≠ c₀})
    (ha : ∀ j, Principal (a j) (c j).val) :
    (Matrix.of fun i j => column (a j) (r i).val).det ≠ 0 := by
  intro h
  obtain ⟨y,hy,hry⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hfull : (fun v : PPlace F p => ∑ j, column (a j) v * y j) = 0 := by
    refine eq_of_sum ?_ r₀ (fun v hv => ?_)
    · simp only [Pi.zero_apply, Finset.sum_const_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hz : ∑ v : PPlace F p, column (a j) v = 0 :=
        sum_column (x := Units.mk0 _ (ha j).ne_zero) hs (ha j).unit
      rw [← Finset.sum_mul, hz, zero_mul]
    · have hi : ∑ j, column (a j) (r (r.symm ⟨v,hv⟩)).val * y j = 0 :=
        congrFun hry (r.symm ⟨v,hv⟩)
      rwa [Equiv.apply_symm_apply] at hi
  let z := ∑ j, Real.log ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ (a j))‖ /
    Module.finrank ℚ F * y j
  have he (v : PPlace F p) : ∑ j, Real.log (v.val.abv (a j)) * y j = z := by
    have hv : ∑ j, column (a j) v * y j = 0 := congrFun hfull v
    simp only [column, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib] at hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
      (Nat.cast_ne_zero.mpr v.val.deg_pos.ne'))
  have hz : z = 0 := by
    rw [← he c₀]
    exact Finset.sum_eq_zero fun j _ => by rw [(ha j).abv_ne _ (c j).property.symm, zero_mul]
  apply hy
  funext j
  have hj := (he (c j).val).trans hz
  rw [Finset.sum_eq_single j] at hj
  · exact (mul_eq_zero.mp hj).resolve_left (ha j).abv
  · intro k _ hkj
    rw [(ha k).abv_ne _ (fun h => hkj (c.injective (Subtype.ext h.symm))), zero_mul]
  · simp
lemma det_ne (hs : Specialization)
    (a : I → F) (r₀ c₀ : PPlace F p)
    (r : I ≃ {v // v ≠ r₀}) (c : I ≃ {v // v ≠ c₀})
    (ha : ∀ j, Principal (a j) (c j).val) :
    (Matrix.of fun i j => normLog p (a j) (r i).val).det ≠ 0 := by
  obtain ⟨φ,hφ⟩ := specialize hs F p
  let M := Matrix.of fun i j => elt (a j) (r i).val
  have hne : M.det ≠ 0 := by
    have he : φ.mapMatrix M = Matrix.of fun i j => column (a j) (r i).val :=
      Matrix.ext fun _ j => hφ _ (ha j).ne_zero _
    intro h
    apply det_column_ne hs a r₀ c₀ r c ha
    rw [← he, ← φ.map_det, h, map_zero]
  intro h
  apply hne
  apply show Function.Injective (logRing p ℚ).val from Subtype.val_injective
  have he : (logRing p ℚ).val.mapMatrix M = (algebraMap ℚ_[p] ℂ_[p]).mapMatrix
      (Matrix.of fun i j => normLog p (a j) (r i).val) :=
    Matrix.ext fun _ _ => val_elt _ _
  rw [AlgHom.map_det, he, ← RingHom.map_det, h, map_zero, map_zero]
private def image (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :=
  Submodule.span ℚ_[p] (Set.range (fun u : (puncturedIntegers F p)ˣ => normLog p (u.val : F)))
private lemma sum_zero {y : PPlace F p → ℚ_[p]} (hy : y ∈ image F p) :
    ∑ v, y v = 0 := by
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨u,rfl⟩ := h
    exact sum_eq_zero (x := (PUnits.equivUnits.symm u).val) (PUnits.equivUnits.symm u).property
  | zero => simp
  | add _ _ _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul _ _ _ hx => simp only [Pi.smul_apply, ← Finset.smul_sum, hx, smul_zero]
private lemma mem_image (hs : Specialization) (y : PPlace F p → ℚ_[p])
    (hy : ∑ v, y v = 0) : y ∈ image F p := by
  let v₀ : PPlace F p := Classical.arbitrary _
  let J := {v // v ≠ v₀}
  choose a ha using fun j : J => exists_principal j.val
  let M := Matrix.of fun (i j : J) => normLog p (a j) i.val
  have hne : M.det ≠ 0 :=
    det_ne hs a v₀ v₀ (Equiv.refl _) (Equiv.refl _) ha
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne)) (fun i : J => y i.val)
  have hm : ∑ j, z j • normLog p (a j) ∈ image F p :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨PUnits.equivUnits ⟨_, (ha j).unit⟩, rfl⟩)
  suffices y = ∑ j, z j • normLog p (a j) by rwa [this]
  refine eq_of_sum (hy.trans (sum_zero hm).symm) v₀ (fun v hv => ?_)
  have hi : ∑ j, normLog p (a j) v * z j = y v := congrFun hz ⟨v,hv⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hi]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
end NormLog
theorem GrossKuzmin.assemblyStep : Specialization → GrossKuzmin :=
  fun hs _ _ _ _ _ x => ⟨NormLog.sum_zero, NormLog.mem_image hs x⟩
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Leopoldt ===
section
section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
local instance (priority := 2000) _mtInst_128.{_w0} : {G : Type _w0} → [self : AddCommGroup.{_w0} G] → AddCommMonoid.{_w0} G := @_root_.AddCommGroup.toAddCommMonoid.{_w0}
open NumberField PadicComplex
public def Leopoldt : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (ι : Type) [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))),
    (∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) →
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (ε i))).rank = Units.rank F
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Matrix.RankMinor ===
section
namespace Matrix
variable {m n K : Type*} [Fintype m] [Fintype n] [Field K]
variable {R L : Type*} [CommRing R] [Field L]
lemma rank_map_le_of_ker_le (M : Matrix m n R) (f : R →+* K) (g : R →+* L)
    (h : RingHom.ker f ≤ RingHom.ker g) : (M.map g).rank ≤ (M.map f).rank := by
  obtain ⟨r, c, hne⟩ := ((M.map g).le_rank_iff_minor _).mp le_rfl
  refine ((M.map f).le_rank_iff_minor _).mpr ⟨r, c, fun he => hne ?_⟩
  exact (g.map_det (M.submatrix r c)).symm.trans (RingHom.mem_ker.mp
    (h (RingHom.mem_ker.mpr ((f.map_det (M.submatrix r c)).trans he))))
lemma rank_map_le_of_injective (M : Matrix m n R) (f : R →+* K) (g : R →+* L)
    (h : Function.Injective f) : (M.map g).rank ≤ (M.map f).rank :=
  M.rank_map_le_of_ker_le f g (by rw [(RingHom.injective_iff_ker_eq_bot _).mp h]; exact bot_le)
end Matrix
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Leopoldt ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open NumberField PadicComplex
variable {F : Type} [Field F] [NumberField F]
  {ι : Type}
private lemma arch_centered_unit (σ : F →ₐ[ℚ] ℂ) (u : (𝓞 F)ˣ) :
    logCentered (σ u) = Real.log ‖σ u‖ := by
  have hu : |Algebra.norm ℚ (u : F)| = 1 := isUnit_iff_norm.mp u.isUnit
  rw [logCentered, logMean_apply]
  rcases (abs_eq (by norm_num)).mp hu with he | he <;> simp [he]
private lemma rank_arch_le (hs : Specialization) (p : ℕ) [Fact p.Prime]
    [Fintype ι] (ε : ι → (𝓞 F)ˣ) :
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ) i => Real.log ‖σ (ε i)‖).rank ≤
    (Matrix.of fun (τ : F →ₐ[ℚ] ℂ_[p]) i => log (τ (ε i))).rank := by
  let j : qbar →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  let σbar (σ : F →ₐ[ℚ] ℂ) : F →+* qbar :=
    σ.toRingHom.codRestrict qbar (fun x =>
      mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom σ))
  let τ (σ : F →ₐ[ℚ] ℂ) : F →ₐ[ℚ] ℂ_[p] :=
    (j.toRingHom.comp (σbar σ)).toRatAlgHom
  obtain ⟨φ, hφ⟩ := specialize_centered hs j.toRingHom
  have alg (σ) (i) : IsAlgebraic ℚ (τ σ (ε i)) :=
    (Algebra.IsAlgebraic.isAlgebraic _).algHom (τ σ)
  let M := Matrix.of fun σ i => logElt _ (alg σ i)
  have he : M.map φ.toRingHom = Matrix.of fun σ i => Real.log ‖σ (ε i)‖ := by
    ext σ i
    exact (hφ (σbar σ (ε i)) ((map_ne_zero _).mpr (Units.coe_ne_zero _))
      (alg σ i)).trans
      (arch_centered_unit σ (ε i))
  rw [← he]
  refine (M.rank_map_le_of_injective (logRing p ℚ).val.toRingHom φ.toRingHom
    Subtype.val_injective).trans ?_
  let N := Matrix.of fun (e : F →ₐ[ℚ] ℂ_[p]) i => log (e (ε i))
  have hm : M.map (logRing p ℚ).val.toRingHom = N.submatrix τ id := rfl
  rw [hm]
  exact N.rank_submatrix_le τ id
open NumberField.Units NumberField.Units.dirichletUnitTheorem
local instance (priority := 2000) _mtInst_126.{_w0} : {G : Type _w0} → [self : AddCommGroup.{_w0} G] → AddCommMonoid.{_w0} G := @_root_.AddCommGroup.toAddCommMonoid.{_w0}
private lemma dirichlet_independent
    (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ torsion F)))
    (hB : ∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) :
    LinearIndependent ℝ (fun i => logEmbedding F (Additive.ofMul (ε i))) := by
  classical
  let b := B.map (logEmbeddingEquiv F)
  convert! (b.ofZLatticeBasis ℝ (unitLattice F)).linearIndependent
  rw [Module.Basis.ofZLatticeBasis_apply]
  unfold b
  rw [Module.Basis.map_apply, ← hB]
  exact (logEmbeddingEquiv_apply F _).symm
private lemma rank_of_dirichlet_independent [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (hli : LinearIndependent ℝ (fun i => logEmbedding F (Additive.ofMul (ε i)))) :
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ) i => Real.log ‖σ (ε i)‖).rank = Fintype.card ι := by
  rw [Matrix.rank_eq_finrank_span_cols]
  symm
  refine linearIndependent_iff_card_eq_finrank_span.mp ?_
  let T : ((F →ₐ[ℚ] ℂ) → ℝ) →ₗ[ℝ] NumberField.Units.dirichletUnitTheorem.logSpace F :=
    { toFun := fun f w => w.val.mult * f w.val.embedding.toRatAlgHom
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp [mul_left_comm] }
  apply LinearIndependent.of_comp T
  refine (congrArg (fun x : ι → NumberField.Units.dirichletUnitTheorem.logSpace F => LinearIndependent ℝ x) ?_).mp hli
  funext i w
  change _ = w.val.mult * Real.log ‖w.val.embedding (ε i)‖
  rw [logEmbedding_component, InfinitePlace.norm_embedding_eq]
theorem Leopoldt.assemblyStep : Specialization → Leopoldt := by
  intro hs F _ _ p hp ι _ ε B hB
  have he := Module.finrank_eq_card_basis B
  have hcard : Units.rank F = Fintype.card ι := (finrank_modTorsion F).symm.trans he
  rw [hcard]
  exact le_antisymm (Matrix.rank_le_card_width _)
    ((rank_of_dirichlet_independent ε (dirichlet_independent ε B hB)).ge.trans
      (rank_arch_le hs p ε))
lemma Leopoldt.fundSystem (h : Leopoldt) (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (Units.fundSystem F i))).rank =
      Units.rank F :=
  h F p _ _ (basisModTorsion F) (fundSystem_mk F)
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.Algebraic ===
section
section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial
public def AlgebraicMeasureBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∀ D : ℕ,
      ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
        ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ_[p]),
          Module.finrank ℚ K ≤ D → ∀ A : MvPolynomial ι K, A ≠ 0 → A.totalDegree ≤ k →
          (∀ m, Height.mulHeight₁ (A.coeff m) ≤ H ^ Module.finrank ℚ K) →
            let v := eval₂ σ (log ∘ a) A
            v ≠ 0 ∧ -Real.logb 2 ‖v‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C)
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Measure ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial Arith
public def LogsFiniteType : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], FiniteDiophantineType (logs p)
section FiniteType
variable {p : ℕ} [hp : Fact p.Prime]
lemma exists_nonzero_log (p : ℕ) [hp : Fact p.Prime] :
    ∃ z ∈ logs p, z ≠ 0 := by
  let n := 1 + p^2
  have hn : ‖(n : ℂ_[p])-1‖ = ((p : ℝ)⁻¹)^2 := by
    simp only [n, Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_sub_cancel_left, norm_pow]
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have h : ‖(n : ℂ_[p])-1‖ < expRadius p := by
    rw [hn]
    apply lt_of_lt_of_le _ (inv_p_le_expRadius _)
    rw [sq]
    exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨_, ⟨n, Nat.cast_ne_zero.mpr (by unfold n; omega), ?_, rfl⟩, ?_⟩
  · exact mem_algebraicClosure_iff.mp (natCast_mem _ _)
  · rw [← norm_pos_iff, norm_log h, hn]
    positivity
theorem LogsFiniteType.assemblyStep : LocalLaw → FiniteTransfer → LogsFiniteType := by
  intro h ft p hp ι _ x hx
  obtain ⟨z,hz,hne⟩ := exists_nonzero_log p
  let S := insert z (Set.range x)
  obtain ⟨b,hb,hspan,hlin⟩ := exists_linearIndependent ℚ S
  have := ((Set.finite_range x).insert z |>.subset hb).fintype
  have hbne : b.Nonempty := by
    by_contra! he
    have : z ∈ Submodule.span ℚ b := hspan.symm ▸ Submodule.subset_span (Set.mem_insert _ _)
    simp [he, hne] at this
  have := hbne.coe_sort
  let e := (Fintype.equivFin b).symm
  have he (i) : (e i).val ∈ logs p := Set.insert_subset hz (Set.range_subset_iff.mpr hx) (hb (e i).property)
  choose a ane aalg ha using he
  have hi : LinearIndependent ℚ (log ∘ a) := by
    rw [show log ∘ a = _ from funext ha]
    exact hlin.comp _ e.injective
  obtain ⟨m,hm,hbound⟩ := rescale_bound h Fintype.card_pos a ane aalg hi
  let y i := (m i : ℂ_[p]) * log (a i)
  have hy : HasFiniteMeasure y := by
    apply (hasFiniteMeasure_iff_int _).mpr
    intro d
    obtain ⟨C,hC,hbnd⟩ := hbound d
    exact ⟨C,hC, fun H hH f hd hc hv =>
      hbnd H hH f (fun h => hv (by rw [h,map_zero])) hd hc⟩
  let K := IntermediateField.adjoin ℚ (Set.range y)
  have heb (i) : (e i).val ∈ K := by
    have hm' : (m i : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    rw [← ha, ← inv_mul_cancel_left₀ hm' (log (a i))]
    exact K.mul_mem (K.inv_mem (natCast_mem K _))
      (IntermediateField.subset_adjoin ℚ (Set.range y) (Set.mem_range_self i))
  have hsub : Submodule.span ℚ S ≤ K.toSubalgebra.toSubmodule := by
    rw [← hspan, Submodule.span_le]
    intro t ht
    simpa using heb (e.symm ⟨t, ht⟩)
  exact hy.fdt_adjoin _ _ (fun i => hsub (Submodule.subset_span (Set.mem_insert_of_mem _
    (Set.mem_range_self i))))
end FiniteType
open Filter in
private lemma weaken (C : ℝ) :
    ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → 2 ≤ H ∧
      ∀ r : ℝ, H ^ (-C) ≤ r → -Real.logb 2 r ≤ (2 : ℝ) ^ (Real.logb 2 H ^ (1 : ℝ)) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, (Real.isLittleO_log_id_atTop.const_mul_left
    (C / Real.log 2)).bound zero_lt_one] with H hH hlog
  refine ⟨hH, fun r hr => ?_⟩
  have hH0 : 0 < H := by linarith
  rw [Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hH0]
  apply le_trans (neg_le_neg (Real.logb_le_logb_of_le (by norm_num) (by positivity) hr))
  rw [Real.logb, Real.log_rpow hH0, neg_mul, neg_div, neg_neg, ← div_mul_eq_mul_div]
  rw [id_eq, Real.norm_of_nonneg hH0.le, one_mul] at hlog
  exact (le_abs_self _).trans hlog
theorem MeasureBound.assemblyStep :
    LogsFiniteType → Independence → FiniteTransfer → MeasureBound := by
  intro h hi ft p hp ι _ a ane aalg hlin k _
  have hm := h p _ (log ∘ a) (fun i => ⟨_, ane i, aalg i, rfl⟩)
  obtain ⟨C,_,hb⟩ := ((hasFiniteMeasure_iff_int _).mp hm) k
  obtain ⟨H₀,h₀⟩ := weaken C
  refine ⟨1,zero_lt_one,H₀, fun H hH A hne hd hc => ?_⟩
  have hai : AlgebraicIndependent ℤ (log ∘ a) :=
    (hi p _ a ane aalg hlin).restrictScalars (FaithfulSMul.algebraMap_injective _ _)
  have hv := mt (algebraicIndependent_iff.mp hai A) hne
  exact ⟨hv, (h₀ H hH).2 _ (hb H (h₀ H hH).1 A hd hc hv)⟩
private lemma coeff_estimates
    {K L : Type} [Field K] [Field L] [NumberField K] [CharZero L] (σ : K →+* L) (x : K)
    {H : ℝ} (hH : 0 < H) (hx : Height.mulHeight₁ x ≤ H ^ Module.finrank ℚ K) (D : ℕ)
    (hd : Module.finrank ℚ K ≤ D) :
    (minpoly ℚ (σ x)).natDegree ≤ D ∧ Real.exp (height (σ x)) ≤ H := by
  constructor
  · rw [show minpoly ℚ (σ x) = _ from minpoly.algHom_eq σ.toRatAlgHom σ.injective x]
    exact (minpoly.natDegree_le x).trans hd
  · rw [height_map, height_eq, ← Real.le_log_iff_exp_le hH, Height.logHeight₁_eq_log_mulHeight₁,
      div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (Height.mulHeight₁_pos _) hx
theorem AlgebraicMeasureBound.assemblyStep :
    LogsFiniteType → Independence → FiniteTransfer →
      AlgebraicMeasureBound := by
  intro h hi ft p hp ι _ a ane aalg hlin k _ D
  have hm := h p _ (log ∘ a) (fun i => ⟨_, ane i, aalg i, rfl⟩)
  obtain ⟨C,_,hb⟩ := hm.individual k D
  obtain ⟨H₀,h₀⟩ := weaken C
  refine ⟨1,zero_lt_one,H₀, ?_⟩
  intro H hH K _ _ σ hD A hne hd hc
  let τ := σ.codRestrict (cpAlg p) (fun x => mem_algebraicClosure_iff.mpr
    (((Algebra.IsIntegral.isIntegral (R := ℚ) x).map σ.toRatAlgHom).isAlgebraic))
  have hval : aeval (log ∘ a) (map τ A) = eval₂ σ (log ∘ a) A :=
    eval₂_map τ _ (algebraMap (cpAlg p) ℂ_[p]) A
  have hv := mt (algebraicIndependent_iff.mp (hi p _ a ane aalg hlin) (map τ A))
    (fun h => hne (map_injective τ τ.injective (h.trans (map_zero _).symm)))
  obtain ⟨hH',hw⟩ := h₀ H hH
  rw [← hval]
  have hdeg : (map τ A).totalDegree ≤ A.totalDegree :=
    Finset.sup_mono (support_map_subset τ A)
  refine ⟨hv, hw _ (hb H hH' _ (hdeg.trans hd) (fun m => ?_) hv)⟩
  rw [coeff_map]
  exact coeff_estimates τ _ (by linarith) (hc m) D hD
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Relations ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial
variable {p : ℕ} [Fact p.Prime]
private def comb {ι A : Type*} [Fintype ι] [CommRing A] (x : ι → A) : (ι → ℤ) →+ A where
  toFun n := ∑ i, (n i : A) * x i
  map_zero' := by simp
  map_add' := by simp [add_mul, Finset.sum_add_distrib]
private lemma comb_single {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] (x : ι → A)
    (i : ι) : comb x (Pi.single i 1) = x i := by
  simp [comb, Pi.single_apply]
private lemma relations (hs : Specialization) (k : Type) [Field k] [Algebra k ℂ_[p]]
    (hk : ∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x))
    {ι : Type} [Fintype ι] (L : ι → ℂ_[p]) (hL : ∀ i, L i ∈ logs p) :
    RingHom.ker (aeval (R := k) L) =
      Ideal.span {A | ∃ n : ι → ℤ, A = comb X n ∧ comb L n = 0} := by
  classical
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  case refine_2 =>
    rintro _ ⟨n, rfl, hn⟩
    have : aeval (R := k) L (comb X n) = comb L n := by simp [comb]
    exact RingHom.mem_ker.mpr (this.trans hn)
  let I : Ideal (MvPolynomial ι k) := Ideal.span {A | ∃ n : ι → ℤ, A = comb X n ∧ comb L n = 0}
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨φ, hφ⟩ := hs p k hk (comb L) (q.toLinearMap.toAddMonoidHom.comp (comb X))
    (fun n hn => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨n, rfl, hn⟩))
  let y (i : ι) : logRing p k := ⟨L i, Algebra.subset_adjoin (hL i)⟩
  have hfac : q = φ.comp (aeval y) := by
    refine algHom_ext fun i => ?_
    have := hφ (Pi.single i 1) (by rw [comb_single]; exact hL i)
    change φ _ = q (comb X _) at this
    simp only [comb_single] at this
    rw [AlgHom.comp_apply, aeval_X]
    exact this.symm
  have he : aeval (R := k) L = (logRing p k).val.comp (aeval y) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  rw [he]
  intro A hA
  have hzero : aeval y A = 0 := Subtype.ext (RingHom.mem_ker.mp hA)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q A = 0
  rw [hfac, AlgHom.comp_apply, hzero, map_zero]
theorem Relations.assemblyStep : Specialization → Relations := by
  intro hs p hp ι hι a hne halg
  rw [relations hs (cpAlg p) (fun x => mem_algebraicClosure_iff.mp x.property)
    (log ∘ a) (fun i => ⟨_, hne i, halg i, rfl⟩)]
  apply congrArg Ideal.span
  ext A
  refine exists_congr fun n => and_congr_right fun _ => ?_
  have hne' (i) (_ : i ∈ Finset.univ) : a i ^ n i ≠ 0 := zpow_ne_zero _ (hne i)
  rw [← log_eq_zero (Finset.prod_ne_zero_iff.mpr hne'), log_prod hne']
  simp [comb, log_zpow]
lemma four_logs (hs : Specialization) {a b c d : ℂ_[p]}
    (ha : a ∈ logs p) (hb : b ∈ logs p) (hc : c ∈ logs p) (hd : d ∈ logs p)
    (h : a*d = b*c) :
    b ∈ Submodule.span ℚ {a} ∨ c ∈ Submodule.span ℚ {a} := by
  let S := Submodule.span ℚ {a}
  obtain ⟨T, ht⟩ := S.exists_isCompl
  let f := T.projection S ht.symm
  have hf (x) : f x = 0 ↔ x ∈ S := by simp [f]
  obtain ⟨φ, hφ⟩ := hs p ℚ isAlgebraic_algebraMap (.id _) f.toAddMonoidHom
    (fun x hx => by rw [show x = 0 from hx, map_zero])
  have spec (x : ℂ_[p]) (hx : x ∈ logs p) :
      f x = φ ⟨x, Algebra.subset_adjoin hx⟩ :=
    (hφ x hx).symm
  have h' : f a * f d = f b * f c := by
    rw [spec _ ha, spec _ hb, spec _ hc, spec _ hd, ← map_mul, ← map_mul]
    exact congrArg φ (Subtype.ext h)
  rw [(hf a).mpr (Submodule.mem_span_singleton_self a), zero_mul, eq_comm,
    mul_eq_zero, hf, hf] at h'
  exact h'
theorem FourExponentials.assemblyStep : Specialization → FourExponentials := by
  intro hs p hp x y hx hy hsmall
  by_contra hn
  have hall (i j : Fin 2) : x i * y j ∈ logs p :=
    ⟨_, exp_ne_zero (hsmall i j), by_contra (fun h => hn ⟨i,j,h⟩), log_exp (hsmall i j)⟩
  have h := four_logs hs (hall 1 1) (hall 0 1) (hall 1 0) (hall 0 0) (by ring)
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton] at h
  rcases h with ⟨q,hq⟩ | ⟨q,hq⟩
  · refine (linearIndependent_fin2.mp hx).2 q (mul_right_cancel₀ (hy.ne_zero 1) ?_)
    simpa only [Algebra.smul_def, mul_assoc] using hq
  · refine (linearIndependent_fin2.mp hy).2 q (mul_left_cancel₀ (hx.ne_zero 1) ?_)
    rw [Algebra.smul_def] at hq ⊢
    rwa [mul_left_comm]
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.Specialization ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex
variable {p : ℕ} [Fact p.Prime]
local instance (priority := 2000) instSMulRatPadicComplex_spec : SMul ℚ ℂ_[p] := Algebra.toSMul
lemma Independence.base (hi : Independence) (k : Type) [Field k] [Algebra k ℂ_[p]]
    (hk : ∀ x : k, IsAlgebraic ℚ (algebraMap k ℂ_[p] x))
    {ι : Type} {x : ι → ℂ_[p]} (hx : ∀ i, x i ∈ logs p)
    (hli : LinearIndependent ℚ x) :
    AlgebraicIndependent k x := by
  choose a hne halg ha using hx
  have : log ∘ a = x := funext ha
  subst x
  let i : k →+* cpAlg p :=
    (algebraMap k ℂ_[p]).codRestrict (cpAlg p) (fun y => mem_algebraicClosure_iff.mpr (hk y))
  let := i.toAlgebra
  have : IsScalarTower k (cpAlg p) ℂ_[p] :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (hi p _ a hne halg hli).restrictScalars i.injective
private lemma extend_additive {G E A : Type*} [AddCommGroup G] [AddCommGroup E]
    [AddCommGroup A] [DivisibleBy A ℤ] (g : G →+ E) (h : G →+ A)
    (hk : ∀ x, g x = 0 → h x = 0) :
    ∃ f : E →+ A, ∀ x, f (g x) = h x := by
  have hk' : g.rangeRestrict.ker ≤ h.ker := fun x hx =>
    hk x (congrArg Subtype.val (show g.rangeRestrict x = 0 from hx))
  let k := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ⟨h, hk'⟩
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom
    g.range.subtype Subtype.val_injective k
  refine ⟨f, fun x => (DFunLike.congr_fun hf (g.rangeRestrict x)).trans ?_⟩
  simp [k]
private abbrev divByInt (A : Type*) [AddCommGroup A] [Module ℚ A] : DivisibleBy A ℤ where
  div a n := (n : ℚ)⁻¹ • a
  div_zero := by simp
  div_cancel {n} a hn := by
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn), one_smul]
theorem Specialization.assemblyStep : Independence → Specialization := by
  intro hi p hp k _ _ hk G _ A _ _ g h hker
  have := (algebraMap k ℂ_[p]).charZero
  let : Algebra ℚ A := RestrictScalars.algebra ℚ k A
  let := divByInt A
  obtain ⟨f, hf⟩ := extend_additive g h hker
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℚ (logs p)
  let x : b → ℂ_[p] := Subtype.val
  have hind : AlgebraicIndependent k x :=
    Independence.base hi k hk (fun i => hb i.property) hli
  let R := Algebra.adjoin k (Set.range x)
  let φ : R →ₐ[k] A := (MvPolynomial.aeval (f ∘ x)).comp hind.aevalEquiv.symm.toAlgHom
  have hw (y : ℂ_[p]) (hy : y ∈ logs p) : ∃ z : R, R.val z = y ∧ φ z = f y := by
    have hy' : y ∈ Submodule.span ℚ b := hspan.symm ▸ Submodule.subset_span hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hmem =>
      refine ⟨hind.aevalEquiv (MvPolynomial.X ⟨y, hmem⟩), ?_, ?_⟩
      · exact (hind.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X ..)
      · simp [φ, x]
    | zero => exact ⟨0, map_zero _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨za, ea, fa⟩ := ha
      obtain ⟨zb, eb, fb⟩ := hb
      exact ⟨za+zb, by rw [map_add, ea, eb], by rw [map_add, map_add, fa, fb]⟩
    | smul c y _ hy =>
      obtain ⟨z, ez, fz⟩ := hy
      exact ⟨c • z, by rw [map_rat_smul, ez], by rw [map_rat_smul, map_rat_smul, fz]⟩
  have hle : logRing p k ≤ R := by
    refine Algebra.adjoin_le fun y hy => ?_
    obtain ⟨z, rfl, _⟩ := hw y hy
    exact z.property
  refine ⟨φ.comp (Subalgebra.inclusion hle), fun y hy => ?_⟩
  obtain ⟨z, ez, fz⟩ := hw _ hy
  rw [AlgHom.comp_apply, ← hf, ← fz]
  exact congrArg φ (Subtype.ext ez.symm)
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.AffRep ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open scoped Matrix
public structure AffRep (I B : Type) [Fintype B] [DecidableEq B] where
  mat {R : Type} [CommRing R] (c : Rˣ) (a : I → R) : Matrix B B R
  map_mat {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (c : Rˣ) (a : I → R) :
    (mat c a).map f = mat (Units.map f.toMonoidHom c) (fun i => f (a i))
  mat_one {R : Type} [CommRing R] : mat (1 : Rˣ) 0 = 1
  mul_mat {R : Type} [CommRing R] (c : Rˣ) (a : I → R) (d : Rˣ) (b : I → R) :
    mat c a * mat d b = mat (c * d) (a + (c : R) • b)
  reader : B
  read_mat {R : Type} [CommRing R] (c : Rˣ) (x : B → R) : (mat c 0 *ᵥ x) reader = x reader
  probe : B → I → ℤ
  probe_det : (Matrix.of fun b b' => mat 1 (probe b) reader b').det ≠ 0
namespace AffRep
@[simp] theorem _mtSimp_124 : ∀ {I B : Type} [inst : Fintype.{0} B] [inst_1 : DecidableEq.{1} B] (self : OAI.NumberTheory.Transcendence.PadicLogarithms.AffRep I B) {R : Type} [inst_2 : CommRing.{0} R], Eq.{1} (self.mat (1 : Units.{0} R) 0) 1 := @_root_.OAI.NumberTheory.Transcendence.PadicLogarithms.AffRep.mat_one
@[simp] theorem _mtSimp_125 : ∀ {I B : Type} [inst : Fintype.{0} B] [inst_1 : DecidableEq.{1} B] (self : OAI.NumberTheory.Transcendence.PadicLogarithms.AffRep I B) {R : Type} [inst_2 : CommRing.{0} R] (c : Units.{0} R) (x : B → R), Eq.{1} (Matrix.mulVec.{0, 0, 0} (self.mat c 0) x self.reader) (x self.reader) := @_root_.OAI.NumberTheory.Transcendence.PadicLogarithms.AffRep.read_mat
variable {I B : Type} [Fintype B] [DecidableEq B] (A : AffRep I B)
variable {R S : Type} [CommRing R] [CommRing S]
lemma map_mat_apply (f : R →+* S) (c : Rˣ) (a : I → R) (b b' : B) :
    f (A.mat c a b b') =
      A.mat (Units.map f.toMonoidHom c) (fun i => f (a i)) b b' :=
  congrFun (congrFun (A.map_mat f c a) b) b'
public def gl (c : Rˣ) (a : I → R) : Matrix.GeneralLinearGroup B R where
  val := A.mat c a
  inv := A.mat c⁻¹ (-((↑(c⁻¹) : R) • a))
  val_inv := by rw [mul_mat]; simp [smul_smul]
  inv_val := by rw [mul_mat]; simp
@[simp] lemma val_gl (c : Rˣ) (a : I → R) : (A.gl c a).val = A.mat c a := rfl
lemma isUnit_mat (c : Rˣ) (a : I → R) : IsUnit (A.mat c a) := ⟨_, val_gl A c a⟩
@[simp] lemma gl_one : A.gl (1 : Rˣ) 0 = 1 := Units.ext A.mat_one
lemma mul_gl (c : Rˣ) (a : I → R) (d : Rˣ) (b : I → R) :
    A.gl c a * A.gl d b = A.gl (c * d) (a + (c : R) • b) :=
  Units.ext (A.mul_mat c a d b)
lemma inv_gl (c : Rˣ) (a : I → R) :
    (A.gl c a)⁻¹ = A.gl c⁻¹ (-((↑(c⁻¹) : R) • a)) :=
  Units.ext rfl
lemma inv_mat (c : Rˣ) (a : I → R) :
    (A.mat c a)⁻¹ = A.mat c⁻¹ (-((↑(c⁻¹) : R) • a)) :=
  (Matrix.GeneralLinearGroup.coe_inv (A.gl c a)).symm
lemma map_gl (f : R →+* S) (c : Rˣ) (a : I → R) :
    Matrix.GeneralLinearGroup.map f (A.gl c a) =
      A.gl (Units.map f.toMonoidHom c) (fun i => f (a i)) :=
  Units.ext (A.map_mat f c a)
end AffRep
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse ===
section
section
noncomputable section
variable {σ : Type*}
namespace Finsupp
 theorem induction_add_single_one {motive : (σ →₀ ℕ) → Prop}
    (n : σ →₀ ℕ) (zero : motive 0)
    (add_single : ∀ n i, motive n → motive (n + single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm
public def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose
variable (n k : σ →₀ ℕ)
theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _
theorem choose_fintype [Fintype σ] : n.choose k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)
@[simp] theorem choose_zero_right : n.choose 0 = 1 := by simp [choose]
@[simp] theorem choose_self : n.choose n = 1 := by simp [choose, prod]
theorem choose_single (i : σ) (m : ℕ) : n.choose (single i m) = (n i).choose m := by
  rw [choose_of_support_subset _ _ support_single_subset]
  simp
variable {n k}
theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi
@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)
theorem choose_symm (h : k ≤ n) : n.choose (n - k) = n.choose k := by
  rw [choose_of_support_subset _ _ support_tsub, choose_of_support_subset _ _ (support_mono h)]
  exact Finset.prod_congr rfl fun i _ => (tsub_apply n k i) ▸ Nat.choose_symm (h i)
theorem choose_symm_add : (n + k).choose n = (n + k).choose k := by
  rw [← choose_symm (show k ≤ n + k from le_add_self), add_tsub_cancel_right]
theorem choose_mul {s : σ →₀ ℕ} (hs : s ≤ k) :
    n.choose k * k.choose s = n.choose s * (n - s).choose (k - s) := by
  rw [choose_of_support_subset _ _ (Finset.Subset.refl k.support),
    choose_of_support_subset k _ (support_mono hs), choose_of_support_subset n _ (support_mono hs),
    choose_of_support_subset _ _ support_tsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tsub_apply, tsub_apply, Nat.choose_mul (hs i)]
variable (n k)
theorem choose_le_two_pow : n.choose k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]
theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]
end Finsupp
namespace MvPolynomial
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)
public def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i
@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..
@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..
public def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap
@[simp] theorem coeff_hasseSeries : coeff k (hasseSeries p) = hasse k p := rfl
@[simp] theorem mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff
theorem hasse_mul [DecidableEq σ] :
    hasse k (p * q) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, hasse ij.1 p * hasse ij.2 q := by
  rw [← coeff_hasseSeries, map_mul, coeff_mul_apply]
  rfl
theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]
theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]
theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]
theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
theorem hasse_monomial_eq_zero {k n : σ →₀ ℕ} (h : ¬ k ≤ n) (a : R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial, Finsupp.choose_eq_zero_iff.mpr h]
theorem coeff_hasse :
    coeff n (hasse k p) = (n + k).choose k * coeff (n + k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h : k ≤ m
    · rw [hasse_monomial, coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm : m ≠ n + k := by rintro rfl; exact h le_add_self
    rw [if_neg hm, hasse_monomial_eq_zero h, coeff_zero_apply, mul_zero]
  | add p q hp hq =>
    rw [map_add, coeff_add_apply, hp, hq, coeff_add_apply, mul_add]
@[simp] theorem constantCoeff_hasse : constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq, coeff_hasse]
@[simp] theorem hasse_zero_apply : hasse 0 p = p := by ext; simp [coeff_hasse]
theorem hasse_zero : hasse 0 = (LinearMap.id : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply
theorem hasse_hasse :
    hasse k (hasse n p) = (k + n).choose n • hasse (k + n) p := by
  ext i
  change coeff i (hasse k (hasse n p)) = coeff i ((k + n).choose n • hasse (k + n) p)
  rw [coeff_hasse, coeff_hasse, coeff_smul_apply, coeff_hasse, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    ← Nat.cast_mul, ← Nat.cast_mul, add_assoc, mul_comm ((k + n).choose n),
    Finsupp.choose_mul le_add_self, ← add_assoc, add_tsub_cancel_right, add_tsub_cancel_right,
    mul_comm ((i + k).choose k)]
theorem hasse_comm : hasse k (hasse n p) = hasse n (hasse k p) := by
  rw [hasse_hasse, hasse_hasse, add_comm k n, Finsupp.choose_symm_add]
theorem hasse_map (f : R →+* S) :
    hasse k (map f p) = map f (hasse k p) := by
  ext; simp [coeff_hasse, coeff_map_apply]
theorem hasseSeries_map (f : R →+* S) :
    hasseSeries (map f p) = map (map f) (hasseSeries p) := by
  ext1 i
  change coeff i (hasseSeries (map f p)) = coeff i (map (map f) (hasseSeries p))
  rw [coeff_hasseSeries, hasse_map, coeff_map_apply, coeff_hasseSeries]
section Support
variable {k n p}
theorem mem_support_of_mem_support_hasse (h : n ∈ (hasse k p).support) :
    n + k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)
theorem exists_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : ∃ n ∈ p.support, k ≤ n := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  exact ⟨_, mem_support_of_mem_support_hasse hn, le_add_self⟩
theorem degree_le_of_hasse_ne_zero (h : hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n, hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n + k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem hasse_eq_zero_of_lt (h : p.totalDegree < k.degree) : hasse k p = 0 := by
  by_contra hp
  exact h.not_ge (degree_le_of_hasse_ne_zero hp)
variable (k p)
theorem totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree + _ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)
theorem degreeOf_hasse_le (i : σ) :
    degreeOf i (hasse k p) ≤ degreeOf i p - k i :=
  degreeOf_le_iff.mpr fun _ h => Nat.le_sub_of_add_le
    (degreeOf_le_iff.mp le_rfl _ (mem_support_of_mem_support_hasse h))
theorem support_subset_support_hasseSeries : p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
@[simp] theorem totalDegree_hasseSeries : (hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)
end Support
section Taylor
theorem eval₂Hom_hasseSeries (f : R →+* S) (a b : σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a + b) p := by
  have : (eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a + b) := by ext : 2 <;> simp
  exact RingHom.congr_fun this p
theorem eval₂Hom_add_vars (f : R →+* S) (a b : σ → S) :
    eval₂Hom f (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval₂Hom f a (hasse k p) * k.prod fun i n => b i ^ n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum, map_sum]
  simp only [eval₂Hom_monomial, coeff_hasseSeries]
theorem eval_add_vars (a b : σ → R) :
    eval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, eval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (RingHom.id R) a b
theorem aeval_add_vars [Algebra R S] (a b : σ → S) :
    aeval (a + b) p =
      ∑ k ∈ (hasseSeries p).support, aeval a (hasse k p) * k.prod fun i n => b i ^ n :=
  eval₂Hom_add_vars p (algebraMap R S) a b
theorem bind₁_add {τ : Type*} (a b : σ → MvPolynomial τ R) :
    bind₁ (a + b) p =
      ∑ k ∈ (hasseSeries p).support, bind₁ a (hasse k p) * k.prod fun i n => b i ^ n :=
  aeval_add_vars p a b
theorem bind₁_X_add (b : σ → MvPolynomial σ R) :
    bind₁ (X + b) p =
      ∑ k ∈ (hasseSeries p).support, hasse k p * k.prod fun i n => b i ^ n := by
  rw [bind₁_add, bind₁_X_left]; rfl
end Taylor
section Translate
public def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i
variable (a b : σ → R)
@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..
@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..
@[simp] theorem MvPolynomial.translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp
theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]
theorem MvPolynomial.translate_translate : translate a (translate b p) = translate (a + b) p := by
  rw [translate_add]; rfl
theorem eval₂Hom_translate (f : R →+* S) (b : σ → S) :
    eval₂Hom f b (translate a p) = eval₂Hom f (f ∘ a + b) p := by
  rw [translate, eval₂Hom_bind₁]
  simp
  rfl
theorem eval_translate : eval b (translate a p) = eval (a + b) p :=
  eval₂Hom_translate p a (RingHom.id R) b
theorem map_translate (f : R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate, map_bind₁, Function.comp]
theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]
@[simp] theorem constantCoeff_translate : constantCoeff (translate a p) = eval a p := by
  rw [constantCoeff_eq]
  change coeff 0 (translate a p) = eval a p
  rw [coeff_translate, hasse_zero_apply]
theorem hasse_translate : hasse k (translate a p) = translate a (hasse k p) := by
  ext n
  change coeff n (hasse k (translate a p)) = coeff n (translate a (hasse k p))
  rw [coeff_hasse, coeff_translate, coeff_translate, hasse_hasse, map_nsmul, nsmul_eq_mul]
theorem translate_eq_sum : translate a p =
    ∑ k ∈ (hasseSeries p).support, (k.prod fun i n => a i ^ n) • hasse k p := by
  rw [translate, show (fun i => C (a i) + X i) = ((C ∘ a) + X) by rfl]
  rw [add_comm, bind₁_X_add]
  exact Finset.sum_congr rfl fun k _ => by
    simp only [smul_eq_C_mul, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    exact mul_comm ..
theorem coeff_translate_monomial (c : R) :
    coeff k (translate a (monomial n c)) =
      (n.choose k * c) * (n - k).prod fun i j => a i ^ j := by
  rw [coeff_translate, hasse_monomial, eval_monomial]
theorem support_translate_subset : (translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h, map_zero])
theorem totalDegree_translate_le : (translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)
end Translate
end MvPolynomial
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.PolyRep ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open scoped Matrix
open MvPolynomial
variable {I : Type}
public structure Box (d : I →₀ ℕ) where
  val : I →₀ ℕ
  le : val ≤ d
theorem _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Box.ext : ∀ {I : Type} {d : Finsupp.{0, 0} I ℕ} {x y : OAI.NumberTheory.Transcendence.PadicLogarithms.Box d}, Eq.{1} x.val y.val → Eq.{1} x y := by intros; rename_i _x _y _h1; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Box.ext_iff : ∀ {I : Type} {d : Finsupp.{0, 0} I ℕ} {x y : OAI.NumberTheory.Transcendence.PadicLogarithms.Box d}, Eq.{1} x y ↔ Eq.{1} x.val y.val := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Box.ext; exact _h⟩
namespace Box
variable {d : I →₀ ℕ}
lemma val_injective : Function.Injective (val (d := d)) := fun _ _ => Box.ext
public instance : Zero (Box d) := ⟨⟨0, bot_le⟩⟩
public instance : Top (Box d) := ⟨⟨d, le_rfl⟩⟩
@[simp] lemma val_zero : (0 : Box d).val = 0 := rfl
@[simp] lemma val_top : (⊤ : Box d).val = d := rfl
public instance : Inhabited (Box d) := ⟨0⟩
public instance : DecidableEq (Box d) := Classical.typeDecidableEq _
theorem finite : Finite (Box d) := by
  classical
  let e : Set.Iic d ≃ Box d :=
    ⟨fun x => ⟨x, x.property⟩, fun x => ⟨x.val, x.le⟩, fun _ => rfl, fun _ => rfl⟩
  exact Finite.of_equiv _ e
public instance : Fintype (Box d) := @Fintype.ofFinite _ finite
variable {R S : Type} [CommRing R] [CommRing S]
public def pt (d : I →₀ ℕ) (x : I → R) (u : Box d) : R :=
  u.val.prod (fun i n => x i ^ n)
@[simp] lemma pt_apply_zero (x : I → R) : pt d x 0 = 1 := by simp [pt]
lemma pt_smul (c : R) (x : I → R) (u : Box d) :
    pt d (c • x) u = c ^ u.val.degree * pt d x u := by
  simp [pt, mul_pow, Finsupp.prod, Finsupp.degree_apply,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
@[simp] lemma pt_zero : pt d (0 : I → R) = Pi.single 0 1 := by
  ext u
  by_cases hu : u = 0
  · simp [hu]
  have hu' : u.val.degree ≠ 0 := fun h => hu (Box.ext ((Finsupp.degree_eq_zero_iff _).mp h))
  simpa [hu, zero_pow hu'] using pt_smul (0 : R) 0 u
public def poly (v : Box d → R) : MvPolynomial I R :=
  ∑ u : Box d, monomial u.val (v u)
lemma coeff_poly (v : Box d → R) (u : Box d) : coeff u.val (poly v) = v u := by
  classical
  simp [poly, coeff_sum, coeff_monomial, val_injective.eq_iff]
lemma coeff_poly_eq_zero (v : Box d → R) {m : I →₀ ℕ} (hm : ¬ m ≤ d) : coeff m (poly v) = 0 := by
  classical
  rw [poly, coeff_sum_apply]
  exact Finset.sum_eq_zero fun u _ => by
    rw [coeff_monomial_apply, if_neg]
    exact fun h => hm (h ▸ u.le)
lemma poly_coeff {f : MvPolynomial I R} (hf : ∀ m, ¬ m ≤ d → coeff m f = 0) :
    poly (fun u : Box d => coeff u.val f) = f := by
  ext m
  change coeff m (poly fun u => coeff u.val f) = coeff m f
  by_cases hm : m ≤ d
  · exact coeff_poly _ ⟨m, hm⟩
  · rw [coeff_poly_eq_zero _ hm, hf _ hm]
lemma eval₂Hom_poly (v : Box d → R) (f : R →+* S) (x : I → S) :
    eval₂Hom f x (poly v) = (fun u => f (v u)) ⬝ᵥ pt d x := by
  simp only [poly, map_sum, eval₂Hom_monomial]; rfl
lemma eval_poly (v : Box d → R) (x : I → R) :
    eval x (poly v) = v ⬝ᵥ pt d x :=
  eval₂Hom_poly _ (.id _) _
lemma poly_eq (v : Box d → R) :
    poly v = (fun u => C (v u)) ⬝ᵥ pt d X := by
  simp only [poly, monomial_eq]; rfl
lemma eq_of_pt {v w : Box d → R}
    (h : (fun u => C (v u)) ⬝ᵥ pt d X = (fun u => C (w u)) ⬝ᵥ pt d X) : v = w := by
  rw [← poly_eq, ← poly_eq] at h
  ext u
  rw [← coeff_poly v u, h, coeff_poly]
lemma matrix_ext {M N : Matrix (Box d) (Box d) R}
    (h : (M.map C) *ᵥ pt d X = (N.map C) *ᵥ pt d X) : M = N :=
  Matrix.ext fun u v => congrFun (eq_of_pt (v := M u) (w := N u) (congrFun h u)) v
public def raw (d : I →₀ ℕ) (c : R) (a : I → R) : Matrix (Box d) (Box d) R :=
  .of fun u v => coeff v.val (translate a (monomial u.val 1)) * c ^ v.val.degree
lemma raw_apply (c : R) (a : I → R) (u v : Box d) :
    raw d c a u v =
      u.val.choose v.val * ((u.val - v.val).prod fun i n => a i ^ n) * c ^ v.val.degree := by
  simp [raw, coeff_translate_monomial]
lemma map_raw (f : R →+* S) (c : R) (a : I → R) :
    (raw d c a).map f = raw d (f c) (fun i => f (a i)) := by
  ext u v
  simp [raw_apply, Finsupp.prod]
lemma raw_mulVec_pt (c : R) (a x : I → R) :
    raw d c a *ᵥ pt d x = pt d (a + c • x) := by
  ext u
  let p := translate a (monomial u.val 1)
  have hp : poly (fun v : Box d => coeff v.val p) = p := by
    apply poly_coeff
    intro m hm
    have : ¬ m ≤ u.val := fun h => hm (h.trans u.le)
    simp [p, coeff_translate_monomial, Finsupp.choose_eq_zero_iff.mpr this]
  have h := congrArg (eval (c • x)) hp
  rw [eval_poly] at h
  unfold p at h
  rw [eval_translate, eval_monomial, one_mul] at h
  unfold Matrix.mulVec dotProduct
  simp only [dotProduct, pt_smul] at h
  simpa only [raw, Matrix.of_apply, mul_assoc] using! h
lemma mul_raw (c : R) (a : I → R) (c' : R) (a' : I → R) :
    raw d c a * raw d c' a' = raw d (c*c') (a + c • a') := by
  apply matrix_ext
  rw [Matrix.map_mul, map_raw, map_raw, map_raw, ← Matrix.mulVec_mulVec]
  rw [raw_mulVec_pt, raw_mulVec_pt, raw_mulVec_pt]
  congr 1
  ext
  simp [mul_assoc, add_assoc]
lemma raw_diag (c : R) :
    raw d c 0 = Matrix.diagonal (fun u => c ^ u.val.degree) := by
  classical
  ext u v
  by_cases h : u = v <;>
    simp [raw, coeff_monomial, val_injective.eq_iff, h]
@[simp] lemma raw_one : raw d (1 : R) 0 = 1 := by
  ext
  simp [raw_diag, Matrix.diagonal_apply, Matrix.one_apply]
lemma raw_const (a : I → R) (x : Box d → R) :
    raw d 0 a *ᵥ x = x 0 • pt d a := by
  rw [show raw d 0 a = raw d 0 a * raw d 0 0 by simp [mul_raw],
    ← Matrix.mulVec_mulVec]
  have h : raw d 0 0 *ᵥ x = x 0 • pt d 0 := by
    ext u
    rw [raw_diag, Matrix.mulVec_diagonal]
    by_cases hu : u = 0
    · simp [hu]
    have : u.val.degree ≠ 0 := fun h => hu (Box.ext ((Finsupp.degree_eq_zero_iff _).mp h))
    simp [hu, zero_pow this]
  rw [h, Matrix.mulVec_smul, raw_mulVec_pt, zero_smul, add_zero]
public def grid (u : Box d) (i : I) : ℤ := u.val i
lemma eq_zero_of_pt [IsDomain R] [Infinite R] {v : Box d → R}
    (h : ∀ x, v ⬝ᵥ pt d x = 0) : v = 0 := by
  have hp : poly v = 0 := MvPolynomial.funext fun x => by rw [eval_poly, h, map_zero]
  ext u; rw [← coeff_poly v u, hp, coeff_zero_apply, Pi.zero_apply]
private lemma eq_zero_of_grid [Finite I] {v : Box d → ℤ}
    (h : ∀ u : Box d, v ⬝ᵥ pt d (grid u) = 0) : v = 0 := by
  have hp : poly v = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun i => Finset.Icc 0 (d i : ℤ))
    · intro i
      rw [Int.card_Icc]
      suffices degreeOf i (poly v) ≤ d i by omega
      apply degreeOf_le_iff.mpr
      intro m hm
      have : m ≤ d := by
        by_contra hmd; exact (mem_support_iff.mp hm) (coeff_poly_eq_zero _ hmd)
      exact this i
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      let m : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (x i).toNat
      have hm : m ≤ d := by
        intro i
        simpa [m] using Int.toNat_le.mpr (hx i).2
      have hg : grid (d := d) ⟨m, hm⟩ = x := by
        ext i; simpa [grid, m] using Int.toNat_of_nonneg (hx i).1
      rw [eval_poly, ← hg]
      exact h _
  ext u; rw [← coeff_poly v u, hp, coeff_zero_apply, Pi.zero_apply]
lemma probe_det [Finite I] :
    (Matrix.of fun u v : Box d => raw d 1 (grid u) ⊤ v).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let r (v : Box d) : Box d := ⟨d - v.val, tsub_le_self⟩
  have hr : Function.Involutive r := fun v => Box.ext (tsub_tsub_cancel_of_le v.le)
  let y (v : Box d) := (d.choose (r v).val : ℤ) * x (r v)
  have hy : y = 0 := by
    apply eq_zero_of_grid
    intro u
    rw [dotProduct, ← Equiv.sum_comp (hr.toPerm r)]
    refine Eq.trans ?_ (congrFun hx' u)
    apply Finset.sum_congr rfl
    intro v _
    change ((d.choose (r (r v)).val : ℤ) * x (r (r v))) * pt d (grid u) (r v) =
      raw d 1 (grid u) ⊤ v * x v
    rw [hr, mul_right_comm, raw_apply, one_pow, mul_one]
    rfl
  apply hx
  ext v
  have hv : (d.choose v.val : ℤ) * x v = 0 := by
    simpa [y, hr v] using congrFun hy (r v)
  have : (d.choose v.val : ℤ) ≠ 0 := by
    exact_mod_cast Finsupp.choose_ne_zero_iff.mpr v.le
  exact (mul_eq_zero.mp hv).resolve_left this
variable [Finite I]
public def rep (d : I →₀ ℕ) : AffRep I (Box d) where
  mat {R} _ c a := (↑(c⁻¹) : R) ^ d.degree • raw d (c : R) a
  map_mat f c a := by
    rw [← map_inv]
    change _ = (f ↑(c⁻¹)) ^ d.degree • raw d (f c) _
    rw [← map_raw f]
    ext u v
    simp
  mat_one := by simp
  mul_mat c a c' a' := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_raw, smul_smul, mul_inv, Units.val_mul, mul_pow]
    rfl
  reader := ⊤
  read_mat c x := by
    rw [Matrix.smul_mulVec, Pi.smul_apply, raw_diag, Matrix.mulVec_diagonal,
      smul_eq_mul, val_top, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  probe := grid
  probe_det := by simpa using probe_det (d := d)
lemma mat_eq (c : Rˣ) (a : I → R) :
    (rep d).mat c a = (↑(c⁻¹) : R) ^ d.degree • raw d (c : R) a := rfl
lemma raw_eq (c : Rˣ) (a : I → R) :
    raw d (c : R) a = (c : R) ^ d.degree • (rep d).mat c a := by
  rw [mat_eq, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]
lemma mat_mulVec_origin (c : Rˣ) (a : I → R) :
    (rep d).mat c a *ᵥ Pi.single 0 1 = (↑(c⁻¹) : R) ^ d.degree • pt d a := by
  rw [mat_eq, Matrix.smul_mulVec, ← pt_zero, raw_mulVec_pt, smul_zero, add_zero]
public def cube (I : Type) [Finite I] (k : ℕ) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => k
@[simp] lemma cube_apply (k : ℕ) (i : I) : cube I k i = k := by simp [cube]
lemma poly_coeff_cube {k : ℕ} {f : MvPolynomial I R} (hf : f.totalDegree ≤ k) :
    poly (fun u : Box (cube I k) => coeff u.val f) = f := by
  apply poly_coeff
  intro m hm
  by_contra h
  apply hm
  intro i
  rw [cube_apply]
  exact (Finsupp.le_degree i m).trans ((le_totalDegree (mem_support_iff.mpr h)).trans hf)
public instance {k : ℕ} [NeZero k] [Nonempty I] : Nontrivial (Box (cube I k)) := by
  refine ⟨⊤, 0, fun h => NeZero.ne k ?_⟩
  simpa using DFunLike.congr_fun (congrArg val h) (Classical.ofNonempty : I)
omit [Finite I] in
lemma map_dot_raw (f : R →+* S) (v w : Box d → R) (c : R) (a : I → R) :
    f (v ⬝ᵥ raw d c a *ᵥ w) =
      (fun i => f (v i)) ⬝ᵥ raw d (f c) (fun i => f (a i)) *ᵥ (fun i => f (w i)) := by
  rw [RingHom.map_dotProduct, ← map_raw]
  congr 1
  exact _root_.funext (f.map_mulVec _ _)
omit [Finite I] in
lemma dot_raw_eq_zero [IsDomain R] {v w : Box d → R}
    {s t : Set R} (hs : s.Infinite) (ht : t.Infinite)
    (h : ∀ c ∈ s, ∀ a, (∀ i, a i ∈ t) → v ⬝ᵥ raw d c a *ᵥ w = 0)
    (c : R) (a : I → R) : v ⬝ᵥ raw d c a *ᵥ w = 0 := by
  let p : MvPolynomial (Option I) R :=
    (fun i => C (v i)) ⬝ᵥ raw d (X none) (fun i => X (some i)) *ᵥ (fun i => C (w i))
  have he (x : Option I → R) :
      eval x p = v ⬝ᵥ raw d (x none) (fun i => x (some i)) *ᵥ w := by simp [p, map_dot_raw]
  have hp : p = 0 := by
    apply MvPolynomial.funext_set (Option.elim · s (fun _ => t)) (by rintro (_|i); exact hs; exact ht)
    intro x hx
    rw [he, map_zero]
    exact h _ (hx none (Set.mem_univ _)) _ fun i => hx (some i) (Set.mem_univ _)
  simpa only [hp, map_zero] using! (he (Option.elim · c a)).symm
end Box
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.TorusData ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open Matrix
variable {K : IntermediateField ℚ ℂ} {I B : Type}
public structure LogData.Split (L : LogData K I) (p : ℕ) [Fact p.Prime] (n : ℕ) where
  tau : qbar →+* ℂ_[p]
  ell : I → ℂ_[p]
  shift : I → ZMod n
  small (i : I) : ‖ell i‖ < ((p : ℝ) ^ 4)⁻¹
  exp_ell (i : I) : NormedSpace.exp (ell i) = tau (L.alpha i)
  root (i : I) : tau (L.root n i) =
    NormedSpace.exp (ell i / (n : ℂ_[p])) * tau (tateChar n (shift i))
  coprime : n.Coprime p
namespace AffRep
variable [Fintype B] [DecidableEq B] (A : AffRep I B) (L : LogData K I)
public def period : GL B ℂ := A.gl tatePeriodUnit L.ell
public def gal (n : ℕ) : GK K →* GL B (ZMod n) where
  toFun σ := A.gl (modCyc n σ) (L.kum n σ)
  map_one' := by simp
  map_mul' σ τ := by rw [Subgroup.coe_mul, map_mul, LogData.kum_mul, mul_gl]
theorem gal_apply (n : ℕ) (σ : GK K) :
    A.gal L n σ = A.gl (modCyc n σ) (L.kum n σ) := rfl
theorem isLocallyConstant_gal [Finite I] (n : ℕ) :
    IsLocallyConstant (A.gal L n) := by
  have h := L.isLocallyConstant_kum n
  have h' := isLocallyConstant_modCyc n
  rw [IsLocallyConstant.iff_eventually_eq] at *
  intro σ
  filter_upwards [h σ, (continuous_subtype_val.tendsto σ).eventually (h' σ)] with τ hτ hτ'
  rw [gal_apply, gal_apply, hτ, hτ']
theorem map_gal {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) :
    GeneralLinearGroup.map (ZMod.castHom h (ZMod m)) (A.gal L n σ) = A.gal L m σ := by
  rw [gal_apply, gal_apply, map_gl]
  congr 1
  · exact Units.ext (cast_modCyc h _)
  · exact funext fun _ => L.cast_kum h _ _
end AffRep
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Trial ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open Filter
open Real (exp)
open Box
variable {I : Type} [Fintype I]
public structure Trial (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ) (d : I →₀ ℕ) where
  logData : LogData K I
  independent : ∀ e : I → ℤ, ∏ i, logData.alpha i ^ e i = 1 → e = 0
  z : I → ℂ_[p]
  tau : qbar →+* ℂ_[p]
  small (i : I) : ‖z i‖ < ((p : ℝ)^4)⁻¹
  exp_z (i : I) : NormedSpace.exp (z i) = tau (logData.alpha i)
  b : ℕ → ℝ
  tendsto_b : Tendsto b atTop atTop
  f : ℕ → Box d → ℤ
  f_ne (m) : f m ≠ 0
  f_zero (m) : f m 0 = 0
  f_bound (m u) : ‖f m u‖ ≤ exp (b m)
  tiny (C : ℝ) : ∀ᶠ m in atTop, ‖(fun i => (f m i : ℂ_[p])) ⬝ᵥ pt d z‖ ≤ exp (-(C * b m))
namespace Trial
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ ℂ} {d : I →₀ ℕ}
variable (T : Trial p K d)
public def row (R : Type) [CommRing R] (m : ℕ) : Box d → R := fun i => T.f m i
lemma row_apply (R : Type) [CommRing R] (m : ℕ) (i : Box d) :
    T.row R m i = T.f m i := rfl
lemma map_row {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (i : Box d) :
    f (T.row R m i) = T.row S m i := by simp [row_apply]
lemma row_ne (R : Type) [CommRing R] [CharZero R] (m : ℕ) : T.row R m ≠ 0 := by
  intro h
  apply T.f_ne
  ext i; simpa [row_apply] using congrFun h i
@[simp] lemma row_zero (R : Type) [CommRing R] (m : ℕ) : T.row R m 0 = 0 := by
  simp [row_apply, f_zero]
public def P := (rep d).period T.logData
include hp in
private lemma radius_le : ((p : ℝ)^4)⁻¹ ≤ PadicComplex.expRadius p := by
  refine le_trans ?_ (PadicComplex.inv_p_le_expRadius p)
  have : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  exact inv_anti₀ (by positivity) (le_self_pow₀ this.le (by decide))
lemma norm_z_lt_one (i : I) : ‖T.z i‖ < 1 :=
  (T.small i).trans (radius_le.trans_lt (PadicComplex.expRadius_lt_one p))
lemma exists_split (n : ℕ) (hn : n.Coprime p) :
    ∃ S : T.logData.Split p n, S.tau = T.tau ∧ S.ell = T.z := by
  have : NeZero n := by
    refine ⟨fun h => ?_⟩
    subst n; exact hp.out.ne_one (by simpa using hn)
  have hnorm : ‖(n : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact hn.symm
  suffices h : ∀ i, ∃ s, T.tau (T.logData.root n i) =
      NormedSpace.exp (T.z i / n) * T.tau (tateChar n s) by
    choose shift hs using h
    exact ⟨⟨_, _, shift, T.small, T.exp_z, hs, hn⟩, rfl, rfl⟩
  intro i
  have hi : ‖T.z i / (n : ℂ_[p])‖ < PadicComplex.expRadius p := by
    rw [norm_div, hnorm, div_one]; exact (T.small i).trans_le radius_le
  have h : (T.tau (T.logData.root n i) / NormedSpace.exp (T.z i / n)) ^ n = 1 := by
    rw [div_pow, ← PadicComplex.LogTheory.exp_nat_mul hi, ← map_pow,
      mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), LogData.root_pow, exp_z]
    simp
  obtain ⟨s, -, hs⟩ := ((isPrimitiveRoot_tateRoot n).map_of_injective
    T.tau.injective).eq_pow_of_pow_eq_one h
  exact ⟨s, by rw [tateChar_natCast, map_pow, hs,
    mul_div_cancel₀ _ (PadicComplex.exp_ne_zero hi)]⟩
private lemma exists_log (a : I → ℂ_[p]) (ha : ∀ i, IsAlgebraic ℚ (a i)) (hn : ∀ i, a i ≠ 0) :
    ∃ (K : IntermediateField ℚ ℂ), NumberField K ∧
      ∃ (L : LogData K I) (tau : qbar →+* ℂ_[p]), ∀ i, tau (L.alpha i) = a i := by
  let F := algebraicClosure ℚ ℂ_[p]
  have : IsAlgClosure ℚ F := algebraicClosure.isAlgClosure ..
  let e := IsAlgClosure.equiv ℚ qbar F
  let tau := (F.val.comp e.toAlgHom).toRingHom
  let α (i : I) := e.symm ⟨_, mem_algebraicClosure_iff.mpr (ha i)⟩
  have he (i : I) : tau (α i) = a i :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let K := IntermediateField.adjoin ℚ (Set.range (fun i => (α i : ℂ)))
  have hK : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact (α i).property
  refine ⟨K, @NumberField.mk _ _ _ hK, ⟨α, ?_, fun i => Complex.log (α i), ?_⟩, tau, he⟩
  · exact fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  · intro i; refine Complex.exp_log fun h => hn i ?_
    have : α i = 0 := Subtype.ext h
    rw [← he, this, map_zero]
open MvPolynomial
private lemma bad_step [Nonempty I] (z : I → ℂ_[p]) (hz : ∀ i, ‖z i‖ ≤ 1) (k : ℕ)
    (h : ∀ C : ℝ, 0 < C → ∃ H : ℝ, 2 ≤ H ∧ ∃ A : MvPolynomial I ℤ, A ≠ 0 ∧
      A.totalDegree ≤ k ∧ (∀ m, ‖A.coeff m‖ ≤ H) ∧ ‖aeval z A‖ < H ^ (-C))
    (r : ℝ) (hr : 0 < r) :
    ∃ b : ℝ, r ≤ b ∧ ∃ f : Box (cube I (k+1)) → ℤ, f ≠ 0 ∧ f 0 = 0 ∧
      (∀ u, ‖f u‖ ≤ exp b) ∧ ‖(fun i => (f i : ℂ_[p])) ⬝ᵥ pt _ z‖ ≤ exp (-(r*b)) := by
  classical
  let s := 1 + r / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  obtain ⟨H, hH, A, hA, hd, ha, hv⟩ := h (r * s) (by positivity)
  have hH' : 0 < H := by linarith
  have hl := Real.log_le_log (by norm_num) hH
  let i : I := Classical.ofNonempty
  have hdeg : totalDegree (X i * A) ≤ k + 1 := by
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_X, add_comm]
    omega
  let f (u : Box (cube I (k+1))) := coeff u.val (X i * A)
  have hf : poly f = X i * A := poly_coeff_cube hdeg
  refine ⟨s * Real.log H, ?_, f, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s))
    unfold s; rw [add_mul, div_mul_cancel₀ _ h2.ne']
    linarith
  · intro h0
    apply mul_ne_zero (X_ne_zero i) hA
    rw [← hf, h0]
    simp [poly]
  · simp [f, coeff_X_mul_apply]
  · intro u
    have : H ≤ exp (s * Real.log H) := by
      rw [← Real.log_le_iff_le_exp hH']
      exact le_mul_of_one_le_left (by linarith) hs
    unfold f; rw [coeff_X_mul_apply]
    split
    · exact (ha _).trans this
    · rw [norm_zero]; positivity
  · have he : aeval z (poly f) = (fun i => (f i : ℂ_[p])) ⬝ᵥ pt _ z := by
      simpa using! eval₂Hom_poly f (algebraMap ℤ ℂ_[p]) z
    rw [← he, hf, map_mul, aeval_X, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hz i)).trans (hv.le.trans ?_)
    rw [Real.rpow_def_of_pos hH', mul_comm, neg_mul, mul_assoc]
end Trial
theorem localLaw_of_no_trial
    (h : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ ℂ) [NumberField K]
        (I : Type) [Fintype I] [DecidableEq I] (d : I →₀ ℕ) [Nontrivial (Box d)],
        Trial p K d → False) :
    LocalLaw := by
  intro p hp s hs a ha hsmall hind k _
  by_contra! hbad
  have hrad i := (hsmall i).trans_le Trial.radius_le
  have hn (i) : a i ≠ 0 := by
    have := (hrad i).trans (PadicComplex.expRadius_lt_one p)
    intro he; simp [he] at this
  obtain ⟨K, hK, L, tau, he⟩ := Trial.exists_log a ha hn
  let z := PadicComplex.log ∘ a
  have hz (i) : ‖z i‖ < ((p : ℝ) ^ 4)⁻¹ :=
    (PadicComplex.norm_log (hrad i)).trans_lt (hsmall i)
  have hz' (i) : ‖z i‖ ≤ 1 :=
    (hz i).le.trans (Trial.radius_le.trans (PadicComplex.expRadius_lt_one p).le)
  have : NeZero s := ⟨hs.ne'⟩
  choose b hb f hf hf0 hfbd hv using
    (fun m : ℕ => Trial.bad_step z hz' k hbad (m+1) (by positivity))
  have hlim : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine h p K _ (cube _ (k+1)) ⟨L, ?_, z, tau, hz, ?_, b, tendsto_atTop_mono hb hlim,
    f, hf, hf0, hfbd, ?_⟩
  · intro e heq
    apply hind
    simpa only [map_prod, map_zpow₀, he, map_one] using congrArg tau heq
  · intro i; rw [he]; exact PadicComplex.exp_log (hrad i)
  · intro C
    filter_upwards [hlim.eventually (eventually_ge_atTop C)] with m hm
    exact (hv m).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hm
      (le_trans (by positivity) (hb m)))))
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Horizontal ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open Filter Matrix Box
open Real (exp)
section Cast
variable {A B : Type}
public def ivec (R : Type) [CommRing R] : (B → ℤ) →+ (B → R) where
  toFun v i := v i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
variable (R : Type) [CommRing R]
lemma ivec_apply (v : B → ℤ) (i : B) : ivec R v i = v i := rfl
lemma ivec_int (v : B → ℤ) : ivec ℤ v = v := by ext; simp [ivec_apply]
lemma ivec_single [DecidableEq B] (i : B) (x : ℤ) :
    ivec R (Pi.single i x) = Pi.single i (x : R) := by
  ext j
  by_cases h : j = i <;> simp [ivec_apply, h]
lemma ivec_dot [Fintype B] (x y : B → ℤ) :
    ivec R x ⬝ᵥ ivec R y = (x ⬝ᵥ y : ℤ) := by
  simp [ivec_apply, dotProduct]
lemma ivec_mulVec [Fintype B] (M : Matrix A B ℤ) (x : B → ℤ) :
    ivec R (M *ᵥ x) = M.map (Int.castRingHom R) *ᵥ ivec R x :=
  funext ((Int.castRingHom R).map_mulVec M x)
variable {R} [Fintype B]
public def Kills (W : Submodule ℤ (B → ℤ)) (f : B → R) : Prop :=
  ∀ x ∈ W, f ⬝ᵥ ivec R x = 0
lemma kills_ivec (W : Submodule ℤ (B → ℤ)) (f : B → ℤ)
    (h : ∀ x ∈ W, f ⬝ᵥ x = 0) : Kills W (ivec R f) :=
  fun x hx => by rw [ivec_dot, h x hx, Int.cast_zero]
end Cast
namespace Trial
public def tail : Filter ℕ := ↑(Ultrafilter.of (atTop : Filter ℕ))
public instance : tail.NeBot := by unfold tail; infer_instance
lemma tail_le : tail ≤ atTop := Ultrafilter.of_le atTop
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {I : Type} [Fintype I] {d : I →₀ ℕ}
variable (T : Trial p K d)
lemma tail_b : Tendsto T.b tail atTop := T.tendsto_b.mono_left tail_le
private lemma absorb (A C : ℝ) :
    ∀ᶠ m in tail, A * exp (-((C+1)*T.b m)) ≤ exp (-(C*T.b m)) := by
  filter_upwards [(Real.tendsto_exp_atTop.comp T.tail_b).eventually
    (eventually_ge_atTop A)] with m hm
  apply le_trans (mul_le_mul_of_nonneg_right (show A ≤ exp (T.b m) from hm) (Real.exp_pos _).le)
  rw [← Real.exp_add, add_mul]
  exact le_of_eq (congrArg exp (by ring))
public def horizontal : Submodule ℂ (Box d → ℂ) where
  carrier := {x | ∀ C, ∀ᶠ m in tail, ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ x‖ ≤ exp (-(C*T.b m))}
  zero_mem' _ := Eventually.of_forall fun _ => by simpa using (Real.exp_pos _).le
  add_mem' {x y} hx hy C := by
    filter_upwards [hx (C+1), hy (C+1), T.absorb 2 C] with m hm hn hb
    rw [mulVec_add, dotProduct_add]
    exact (norm_add_le _ _).trans ((add_le_add hm hn).trans (by rwa [← two_mul]))
  smul_mem' c x hx C := by
    filter_upwards [hx (C+1), T.absorb ‖c‖ C] with m hm hb
    rw [mulVec_smul, dotProduct_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans hb
public def W : Submodule ℤ (Box d → ℤ) :=
  Submodule.comap (ivec ℂ).toIntLinearMap (T.horizontal.restrictScalars ℤ)
lemma mem_W (x : Box d → ℤ) : x ∈ T.W ↔
    ∀ C, ∀ᶠ m in tail, ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ ivec ℂ x‖ ≤ exp (-(C*T.b m)) := Iff.rfl
lemma separation {x : Box d → ℤ} (hx : x ∉ T.W) :
    ∃ C, ∀ᶠ m in tail, exp (-(C*T.b m)) ≤ ‖T.row ℂ m ⬝ᵥ T.P.val *ᵥ ivec ℂ x‖ := by
  rw [mem_W, not_forall] at hx
  obtain ⟨C, h⟩ := hx
  unfold tail at h
  exact ⟨C, (Ultrafilter.eventually_not.mpr h).mono fun m hm => (not_le.mp hm).le⟩
public def Stable : Prop :=
  ∃ s t : Set ℤ, s.Infinite ∧ t.Infinite ∧
    ∀ c ∈ s, ∀ a : I → ℤ, (∀ i, a i ∈ t) →
      ∀ x ∈ T.W, raw d c a *ᵥ x ∈ T.W
variable {T} {R : Type} [CommRing R] [IsDomain R] [CharZero R]
lemma Stable.kills_raw (h : T.Stable) {f : Box d → R} (hf : Kills T.W f)
    (c : R) (a : I → R) : Kills T.W (f ᵥ* raw d c a) := by
  obtain ⟨s, t, hs, ht, hw⟩ := h
  intro x hx
  rw [← dotProduct_mulVec]
  have hi : Function.Injective (Int.castRingHom R) := Int.cast_injective
  refine dot_raw_eq_zero (hs.image hi.injOn) (ht.image hi.injOn) ?_ c a
  rintro _ ⟨c, hc, rfl⟩ a ha
  choose b hb hb' using ha
  rw [← funext hb', ← map_raw, ← ivec_mulVec]
  exact hf _ (hw c hc b hb x hx)
lemma Stable.kills_mat (h : T.Stable) {f : Box d → R} (hf : Kills T.W f)
    (c : Rˣ) (a : I → R) : Kills T.W (f ᵥ* (rep d).mat c a) := by
  intro x hx
  rw [mat_eq, vecMul_smul, smul_dotProduct, h.kills_raw hf _ _ _ hx, smul_zero]
private lemma Stable.inverse_mem (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) :
    (T.P⁻¹).val *ᵥ ivec ℂ x ∈ T.horizontal := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro f hf
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℂ (Box d)).surjective f
  have hv : Kills T.W v := fun y hy => (Submodule.mem_dualAnnihilator _).mp hf _ hy
  change v ⬝ᵥ _ = 0
  rw [dotProduct_mulVec, P, AffRep.period, AffRep.inv_gl, AffRep.val_gl]
  exact h.kills_mat hv _ _ _ hx
private lemma Stable.eventually_dot_eq_zero (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) :
    ∀ᶠ m in tail, T.f m ⬝ᵥ x = 0 := by
  filter_upwards [h.inverse_mem hx 1, T.tail_b.eventually (eventually_gt_atTop 0)] with m hm hb
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec, show T.row ℂ m = ivec ℂ (T.f m) by rfl,
    ivec_dot, one_mul, Complex.norm_intCast] at hm
  have hlt := hm.trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  by_contra hn
  apply hlt.not_ge
  exact_mod_cast Int.one_le_abs hn
lemma Stable.eventually_kills (h : T.Stable) :
    ∀ᶠ m in tail, ∀ x ∈ T.W, T.f m ⬝ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := isNoetherian_def.mp inferInstance T.W
  have : ∀ᶠ m in tail, ∀ x : s, T.f m ⬝ᵥ x.val = 0 :=
    eventually_all.mpr fun x =>
      h.eventually_dot_eq_zero (hs ▸ Submodule.subset_span x.property)
  filter_upwards [this] with m hm
  rw [← hs]
  change Submodule.span ℤ _ ≤ LinearMap.ker (dotProductEquiv ℤ (Box d) (T.f m))
  exact Submodule.span_le.mpr fun x hx => hm ⟨x, hx⟩
lemma Stable.zero_coord (h : T.Stable) {x : Box d → ℤ} (hx : x ∈ T.W) : x 0 = 0 := by
  obtain ⟨m, hm⟩ := h.eventually_kills.exists
  have hf : Kills T.W (T.f m) := fun y hy => by rw [ivec_int]; exact hm _ hy
  by_contra hn
  apply T.f_ne m
  apply eq_zero_of_pt
  intro a
  have := h.kills_raw hf 0 a x hx
  rw [ivec_int, ← dotProduct_mulVec, raw_const, dotProduct_smul, smul_eq_mul] at this
  exact (mul_eq_zero.mp this).resolve_left hn
variable (T)
public def zap : (Box d → ℤ) →ₗ[ℤ] (Box d → ℤ) :=
  LinearMap.id - (LinearMap.single ℤ (fun _ : Box d => ℤ) 0).comp (LinearMap.proj 0)
public def W' : Submodule ℤ (Box d → ℤ) := T.W.comap zap
lemma mem_W' (x : Box d → ℤ) : x ∈ T.W' ↔ x - Pi.single 0 (x 0) ∈ T.W := Iff.rfl
lemma single_mem_W' (a : ℤ) : Pi.single 0 a ∈ T.W' := by simp [mem_W']
variable {T}
lemma Stable.W_le_W' (h : T.Stable) : T.W ≤ T.W' := by
  intro x hx
  simpa [mem_W', h.zero_coord hx] using hx
omit [IsDomain R] [CharZero R] in
lemma Stable.kills_W'_iff (h : T.Stable) (f : Box d → R) :
    Kills T.W' f ↔ Kills T.W f ∧ f 0 = 0 := by
  constructor
  · intro hf
    exact ⟨fun x hx => hf _ (h.W_le_W' hx),
      by simpa [ivec_single] using hf _ (T.single_mem_W' 1)⟩
  · rintro ⟨hf, h0⟩ x hx
    simpa [ivec_single, h0] using hf _ ((T.mem_W' x).mp hx)
omit [IsDomain R] [CharZero R] in
lemma Stable.kills_W'_zap (h : T.Stable) {f : Box d → R} (hf : Kills T.W f) :
    Kills T.W' (f - Pi.single 0 (f 0)) := by
  rw [h.kills_W'_iff]
  refine ⟨fun x hx => ?_, by simp⟩
  rw [sub_dotProduct, hf x hx, single_dotProduct, ivec_apply, h.zero_coord hx]
  simp
lemma Stable.kills_W'_mat (h : T.Stable) {f : Box d → R}
    (hf : Kills T.W' f) (c : Rˣ) :
    Kills T.W' (f ᵥ* (rep d).mat c 0) := by
  rw [h.kills_W'_iff] at *
  refine ⟨h.kills_mat hf.1 _ _, ?_⟩
  rw [mat_eq, raw_diag, vecMul_smul, Pi.smul_apply, vecMul_diagonal, hf.2, zero_mul, smul_zero]
lemma Stable.exists_nonzero_kills (h : T.Stable) :
    ∃ f : Box d → ℂ, f ≠ 0 ∧ Kills T.W' f := by
  obtain ⟨m, hm⟩ := h.eventually_kills.exists
  exact ⟨T.row ℂ m, T.row_ne ℂ m, (h.kills_W'_iff _).mpr
    ⟨kills_ivec _ _ hm, T.row_zero _ _⟩⟩
variable (T)
lemma free_W' : Module.Free ℤ ((Box d → ℤ) ⧸ T.W') := by
  let f := (T.horizontal.mkQ.toAddMonoidHom.comp
    ((ivec ℂ).comp zap.toAddMonoidHom)).toIntLinearMap
  have hf : T.W' = LinearMap.ker f := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero T.horizontal (x := ivec ℂ (zap x))).symm
  rw [hf]
  have : Module.IsTorsionFree ℤ ((Box d → ℂ) ⧸ T.horizontal) := Module.IsTorsionFree.trans ℂ
  have : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  exact Module.Free.of_equiv f.quotKerEquivRange.symm
end Trial
section Frame
variable {B : Type} [Fintype B] [DecidableEq B] {W : Submodule ℤ (B → ℤ)} {r : ℕ}
public structure Frame (W : Submodule ℤ (B → ℤ)) (r : ℕ) where
  proj : Matrix (Fin r) B ℤ
  lift : Matrix B (Fin r) ℤ
  proj_lift : proj * lift = 1
  ker (x) : proj *ᵥ x = 0 ↔ x ∈ W
lemma Frame.exists_of_free (W : Submodule ℤ (B → ℤ)) [Module.Free ℤ ((B → ℤ) ⧸ W)] :
    ∃ r, Nonempty (Frame W r) := by
  have : Module.Finite ℤ ((B → ℤ) ⧸ W) := Module.Finite.of_surjective W.mkQ W.mkQ_surjective
  let e := (Module.finBasis ℤ ((B → ℤ) ⧸ W)).equivFun
  let f := e.toLinearMap.comp W.mkQ
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id
    (e.surjective.comp W.mkQ_surjective)
  refine ⟨_, ⟨LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_, ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    change e (Submodule.Quotient.mk x) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective, Submodule.Quotient.mk_eq_zero]
variable (F : Frame W r) {R : Type} [CommRing R]
omit [DecidableEq B] in
lemma Frame.kills (κ : Fin r → R) :
    Kills W (κ ᵥ* F.proj.map (Int.castRingHom R)) := by
  intro x hx
  rw [← dotProduct_mulVec, ← ivec_mulVec, (F.ker x).mpr hx, map_zero, dotProduct_zero]
lemma Frame.factor {f : B → R} (hf : Kills W f) :
    ∃ κ, f = κ ᵥ* F.proj.map (Int.castRingHom R) := by
  use f ᵥ* F.lift.map (Int.castRingHom R)
  have h (x : B → ℤ) := hf (x - F.lift *ᵥ (F.proj *ᵥ x)) ((F.ker _).mp (by
    rw [mulVec_sub, mulVec_mulVec, F.proj_lift, one_mulVec, sub_self]))
  ext i
  specialize h (Pi.single i 1)
  rw [map_sub, ivec_mulVec, ivec_mulVec, ivec_single, dotProduct_sub, dotProduct_mulVec,
    dotProduct_mulVec] at h
  simpa [sub_eq_zero] using h
end Frame
lemma Trial.exists_frame {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
    {I : Type} [Fintype I] {d : I →₀ ℕ} (T : Trial p K d) :
    ∃ r, Nonempty (Frame T.W' r) :=
  have := T.free_W'
  Frame.exists_of_free T.W'
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
open Mobile Matrix Filter
variable {K : IntermediateField ℚ ℂ} {I B : Type} [Fintype B] [DecidableEq B]
  {c : Config} {J : Type}
public structure Ready (A : AffRep I B) (L : LogData K I)
    [Fintype J] [DecidableEq J] (w : World B c J) : Prop where
  period : w.P false = A.period L
  height : w.H ≤ Real.exp ((c.s : ℝ)^40) * c.goodPrec
  valid : w.Valid
  good : w.Good
  localizes : w.Localizes
  remarks (σ : GK K) : w.Remarks σ (A.gal L c.n σ)
public def Splits (A : AffRep I B) (L : LogData K I)
    [Fintype J] [DecidableEq J] (w w' : World B c J) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : L.Split p c.n) (σ : GK K),
    MoveBridge w w' (s.tau.comp (σ : GQ).toRingEquiv.toRingHom) s.tau
      (fun v => if v then 1 else A.gl 1 (-s.ell))
      (A.gl 1 s.shift * A.gal L c.n σ)
public def HasWorlds (A : AffRep I B) (L : LogData K I) (c : Config) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J),
    (Fintype.card J : ℝ) ≤ Real.exp c.ℓ ∧
    ∃ w w' : World B c J,
      Ready A L w ∧ Ready A (LogData.zero K I) w' ∧ Splits A L w w'
public def Spec : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (I B : Type) [Fintype I] [Fintype B] [DecidableEq B]
    (A : AffRep I B) (L : LogData K I),
  ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k n : ℕ,
    Real.log n ≤ Real.exp s → Real.log k ≤ Real.exp s →
    ∀ᶠ ℓ : ℝ in atTop,
      let c : Config := {s, k, n, ℓ}
      c.Valid B → HasWorlds A L c
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.SplitDrop ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Trial
open Mobile Filter Matrix Box
open Arith
open Real (exp log)
section Helpers
variable {A B : Type} [Fintype A] [Fintype B]
private def stretch (M : Matrix A B ℤ) : ℝ := ∑ i, ∑ j, ‖M i j‖
private lemma mulVec_bound (M : Matrix A B ℤ) {x : B → ℤ} {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ i, ‖x i‖ ≤ R) (i : A) :
    ‖(M *ᵥ x) i‖ ≤ stretch M * R := by
  change ‖∑ j, M i j * x j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖M i j‖ * R := norm_sum_le_of_le _ fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hx _) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
          (by intros; positivity) (Finset.mem_univ i)) hR
omit [Fintype B] in
private lemma frac_eq (n : ℕ) (x : B → ℤ) :
    frac n x = (n : ℂ)⁻¹ • ivec ℂ x :=
  funext fun _ => div_eq_inv_mul ..
omit [Fintype B] in
private lemma frac_le {n : ℕ} (hn : 0 < n) {x : B → ℤ} {i : B} {R : ℝ}
    (hx : ‖x i‖ ≤ R * n) : ‖frac n x i‖ ≤ R := by
  simpa only [frac, norm_div, Complex.norm_intCast, Complex.norm_natCast,
    div_le_iff₀ (show (0 : ℝ) < n by positivity)] using! hx
private lemma eventually_all_le {X : Type} {L : Filter X} {g : X → ℝ}
    (hg : Tendsto g L atTop) (f : B → ℝ) :
    ∀ᶠ x in L, ∀ i, f i ≤ g x :=
  eventually_all.mpr fun _ => hg.eventually (eventually_ge_atTop _)
private abbrev series {c : Config} (M : Matrix A B ℤ) (l : Labels B c) :=
  family c (M.map (Int.castRingHom qbar)) l
private lemma series_valid {c : Config} (M : Matrix A B ℤ) (l : Labels B c)
    {b : ℝ} (hb : ∀ i j, ‖M i j‖ ≤ exp b) (h0 : 0 ≤ c.ℓ)
    (hℓ : b + log (Fintype.card A) + log (Fintype.card B) + 1 ≤ c.ℓ) :
    (series M l).Valid := by
  refine ⟨_, Emb.light_arch c.ℓ, fun v => v.arch_nonneg h0, (Emb.mean_arch _).le, ?_⟩
  intro v u hu s i
  unfold Emb.arch
  split
  · refine (family_bound v.cHom ?_ hu s i).trans (Real.exp_le_exp.mpr hℓ)
    intro i j
    rw [map_apply, Int.coe_castRingHom, map_intCast]
    apply le_trans _ (hb i j)
    simpa using (norm_zsmul_le (M i j) (1 : completedAt v.base))
  · rename_i hv
    have := completedAt.isUltrametricDist hv
    refine family_bound_ultra v.cHom ?_ hu s i
    intro i j
    rw [map_apply, Int.coe_castRingHom, map_intCast, Real.exp_zero]
    exact IsUltrametricDist.norm_intCast_le_one _ _
private lemma series_apply {R : Type} [Field R] {c : Config}
    (M : Matrix A B ℤ) (l : Labels B c) (σ : qbar →+* R)
    (u : A ⊕ (Sample B c × Bool × B) → R) (s : Sample B c) :
    (series M l).atPlace σ u s =
      skew ((fun i => u (Sum.inl i)) ᵥ* M.map (Int.castRingHom R))
        (fun i => u (Sum.inr (s, false, i))) (fun i => u (Sum.inr (s, true, i))) := by
  change MvPolynomial.eval₂Hom σ u ∘ skew _ _ _ = _
  rw [map_skew]
  congr 1 <;> funext i <;>
    simp only [Function.comp_apply, vecMul, dotProduct, map_apply, map_sum, map_mul,
      MvPolynomial.eval₂Hom_X', Int.coe_castRingHom, map_intCast]
end Helpers
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {I : Type} [Fintype I] {d : I →₀ ℕ} {T : Trial p K d}
  {r : ℕ} (F : Frame T.W' r) {c : Config}
section Lift
variable {n : ℕ} [NeZero n]
private def stdLift {B : Type} (x : B → ZMod n) : B → ℤ := fun i => (x i).val
private lemma reduce_stdLift {B : Type} (x : B → ZMod n) :
    ivec (ZMod n) (stdLift x) = x := by ext; simp [ivec_apply, stdLift]
private lemma stdLift_bound {B : Type} (x : B → ZMod n) (i : B) :
    ‖stdLift x i‖ ≤ n := by
  unfold stdLift
  generalize hy : (x i).val = y
  simpa using (Nat.cast_le (α := ℝ)).mpr (hy ▸ (x i).val_lt.le : y ≤ n)
private def projectMod (x : Box d → ZMod n) :=
  F.proj.map (Int.castRingHom (ZMod n)) *ᵥ x
private def corrected (x : Box d → ZMod n) : Box d → ℤ :=
  (1 - F.lift * F.proj) *ᵥ stdLift x + F.lift *ᵥ stdLift (projectMod F x)
private lemma reduce_corrected (x : Box d → ZMod n) :
    reduce n (corrected F x) = x := by
  change ivec (ZMod n) _ = _
  rw [corrected, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, ivec_mulVec,
      ivec_mulVec, ivec_mulVec, reduce_stdLift, reduce_stdLift]
  exact sub_add_cancel _ _
omit [NeZero n] in
private lemma proj_corrected (x : Box d → ZMod n) :
    F.proj *ᵥ corrected F x = stdLift (projectMod F x) := by
  rw [corrected, mulVec_add, mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, mulVec_mulVec,
    F.proj_lift]
  simp
private def terminalCost := stretch (1 - F.lift * F.proj) + stretch F.lift
private lemma frac_corrected (x : Box d → ZMod n) (i : Box d) :
    ‖frac n (corrected F x) i‖ ≤ terminalCost F := by
  apply frac_le (NeZero.pos n)
  rw [corrected, Pi.add_apply, terminalCost, add_mul]
  exact (norm_add_le ..).trans (add_le_add (mulVec_bound _ (by positivity) (stdLift_bound _) _)
    (mulVec_bound _ (by positivity) (stdLift_bound _) _))
end Lift
private lemma terminal (h : T.Stable) (hn : 0 < c.n) (hs : terminalCost F ≤ exp c.frameBound)
    (hr : (c.n : ℝ)^r ≤ c.planeCount) (l : Labels (Box d) c)
    (σ : GQ) (g : GL (Box d) (ZMod c.n)) :
    Terminal (series F.proj l) ((rep d).period (LogData.zero K I)) σ g := by
  intro u _
  have : NeZero c.n := ⟨hn.ne'⟩
  let P := (rep d).period (LogData.zero K I)
  obtain ⟨f, hf, hfW, hf0⟩ : ∃ f, f ≠ 0 ∧ Kills T.W' f ∧
      ∀ s, f ⬝ᵥ (series F.proj l).atPlace (conjHom σ) u s = 0 := by
    by_cases hz : (fun i => u (Sum.inl i)) ᵥ* F.proj.map (Int.castRingHom ℂ) = 0
    · obtain ⟨f, hf, hfW⟩ := h.exists_nonzero_kills
      exact ⟨f, hf, hfW, fun s => by erw [series_apply, hz]; simp [skew]⟩
    · exact ⟨_, hz, F.kills _, fun s => by erw [series_apply]; exact dotProduct_skew ..⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, f ᵥ* P.val = κ ᵥ* F.proj.map (Int.castRingHom ℂ) :=
    F.factor (h.kills_W'_mat hfW tatePeriodUnit)
  let vals (x : Fin r → ZMod c.n) := (c.n : ℂ)⁻¹ • (κ ⬝ᵥ ivec ℂ (stdLift x))
  let y s := g.val *ᵥ l s
  refine ⟨fun s => corrected F (y s), f ᵥ* P.val, Finset.univ.image vals,
    fun s => reduce_corrected F _, fun s i => (frac_corrected F _ _).trans hs, ?_, ?_, ?_⟩
  · intro he
    apply hf
    rw [← vecMul_one f, ← P.mul_inv, ← vecMul_vecMul, he, zero_vecMul]
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simpa using hr
  · intro s
    rw [← dotProduct_mulVec, P_sumPoint, dotProduct_add, hf0, zero_add,
      dotProduct_mulVec, hκ, frac_eq, dotProduct_smul, ← dotProduct_mulVec, ← ivec_mulVec,
      proj_corrected]
    exact Finset.mem_image_of_mem vals (Finset.mem_univ _)
private def D (T : Trial p K d) := (rep d).gl 1 (-T.z)
private lemma D_bound {x : Box d → ℂ_[p]} (hx : UnitBound x) :
    UnitBound (T.D.val *ᵥ x) := by
  intro i
  change ‖∑ j, _‖ ≤ 1
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  change ‖(rep d).mat 1 (-T.z) i j * x j‖ ≤ 1
  rw [mat_eq, inv_one, Units.val_one, one_pow, one_smul, raw_apply, one_pow, mul_one, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hx j)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one _ _)).trans ?_
  rw [Finsupp.prod, norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro a _
  rw [norm_pow, Pi.neg_apply, norm_neg]
  exact pow_le_one₀ (norm_nonneg _) (T.norm_z_lt_one a).le
private abbrev start (T : Trial p K d) (m : ℕ) (l : Labels (Box d) c) :=
  graph c (T.row qbar m) l
private lemma start_apply (m : ℕ) (l : Labels (Box d) c) (σ : qbar →+* ℂ_[p])
    (u : (T.start m l).Param → ℂ_[p]) (s : Sample (Box d) c) :
    (T.start m l).atPlace σ u s =
      skew (u (Sum.inl ()) • T.row ℂ_[p] m)
        (fun i => u (Sum.inr (s, false, i))) (fun i => u (Sum.inr (s, true, i))) := by
  refine (series_apply (replicateRow Unit (T.f m)) l σ u s).trans ?_
  congr 1
  ext i
  simp [vecMul, dotProduct, row_apply]
private lemma skew_sub {B R : Type} [Fintype B] [CommRing R] (f g x y : B → R) :
    skew f x y - skew g x y = skew (f - g) x y := by
  simp only [skew, sub_dotProduct, sub_smul]; abel
private lemma skew_GL {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (D : GL B R) (f x y : B → R) :
    D.val *ᵥ skew f x y = skew (f ᵥ* (D⁻¹).val) (D.val *ᵥ x) (D.val *ᵥ y) := by
  simp [skew, mulVec_sub, dotProduct_mulVec, vecMul_vecMul, mulVec_smul]
private lemma bridge (h : T.Stable) (m : ℕ) (H : ℝ)
    (hW : Kills T.W (T.row ℂ_[p] m))
    (ht : ‖T.row ℂ_[p] m ⬝ᵥ pt d T.z‖ ≤ exp (-c.stepPrec H))
    (l : Labels (Box d) c) (σ τ : qbar →+* ℂ_[p]) (g : GL (Box d) (ZMod c.n)) :
    SampleBridge (T.start m l) (series F.proj (fun s => g.val *ᵥ l s)) σ τ T.D g H := by
  refine ⟨fun _ => rfl, ?_⟩
  intro u hu
  let a := u (Sum.inl ())
  let f := (a • T.row ℂ_[p] m) ᵥ* (T.D⁻¹).val
  have hd : (T.D⁻¹).val = (rep d).mat 1 T.z := by simp [D, AffRep.inv_gl]
  have hf : Kills T.W f := by
    unfold f
    rw [hd]
    apply h.kills_mat
    intro x hx
    rw [smul_dotProduct, hW x hx, smul_zero]
  have herr : ‖f 0‖ ≤ exp (-c.stepPrec H) := by
    rw [← mul_one (f 0), ← dotProduct_single]
    unfold f
    rw [hd, ← dotProduct_mulVec, mat_mulVec_origin, inv_one, Units.val_one, one_pow,
      one_smul, smul_dotProduct, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans ht
  obtain ⟨κ, hκ⟩ := F.factor (h.kills_W'_zap hf)
  let v (s : Sample (Box d) c) (b : Bool) := T.D.val *ᵥ (fun i => u (Sum.inr (s,b,i)))
  refine ⟨Sum.elim κ (fun t => v t.1 t.2.1 t.2.2), fun s i => ?_⟩
  rw [series_apply, start_apply, skew_GL]
  change ‖(skew (κ ᵥ* _) (v s false) (v s true) - skew f (v s false) (v s true)) i‖ ≤ _
  rw [skew_sub, ← hκ, sub_right_comm, sub_self, zero_sub]
  have hv (b : Bool) : UnitBound (v s b) := D_bound (fun _ => hu _)
  refine norm_skew_ultra ?_ (hv _) (hv _) _
  intro j
  by_cases hj : j = 0
  · simpa [hj] using herr
  · simp [hj]; positivity
private lemma collapse [NumberField K] (h : T.Stable)
    (hn : 0 < c.n) (hs : terminalCost F ≤ exp c.frameBound)
    (hr : (c.n : ℝ)^r ≤ c.planeCount) (hcp : c.n.Coprime p)
    (hmass : c.mass ≤ (Module.finrank ℚ K : ℝ)⁻¹)
    (valid_end : ∀ l : Labels (Box d) c, (series F.proj l).Valid)
    {J : Type} [Fintype J] [DecidableEq J]
    {w w' : World (Box d) c J}
    (hw : Torus.Ready (rep d) T.logData w)
    (hw' : Torus.Ready (rep d) (LogData.zero K I) w')
    (hb : Torus.Splits (rep d) T.logData w w')
    (m : ℕ) (hW : Kills T.W (T.row ℂ_[p] m))
    (ht : ‖T.row ℂ_[p] m ⬝ᵥ pt d T.z‖ ≤ exp (-c.stepPrec w.H))
    (l : Labels (Box d) c) (valid_start : (T.start m l).Valid) :
    Collapse w (T.start m l) 1 := by
  have hterm (l' : Labels (Box d) c) : Collapse w' (series F.proj l') 0 := by
    rw [Collapse]
    refine ⟨hw'.valid, valid_end _, hw'.localizes, (Often.fixing K).mono hmass fun σ hσ => ?_⟩
    refine ⟨_, hw'.remarks ⟨σ, hσ⟩, ?_⟩
    rw [hw'.period]
    exact terminal F h hn hs hr l' _ _
  obtain ⟨S, -, hell⟩ := T.exists_split c.n hcp
  rw [Collapse]
  refine ⟨hw.valid, valid_start, .inr ⟨p, inferInstance, S.tau, ?_⟩⟩
  refine (Often.fixing K).mono hmass fun σ hσ => ?_
  have hb' := hb p S ⟨σ, hσ⟩
  rw [hell] at hb'
  exact ⟨_, _, ⟨_, _, _, hb', bridge F h m _ hW ht l _ _ _⟩, hterm _⟩
private abbrev Grid (n r : ℕ) := Fin n × (Fin r → Fin n)
private lemma card_grid (n r : ℕ) : Fintype.card (Grid n r) = n ^ (r+1) := by
  simp [Grid, pow_succ']
private def offset {n : ℕ} (x : Grid n r) : Box d → ℤ :=
  Pi.single 0 x.1.val + F.lift *ᵥ (fun i => (x.2 i).val)
private lemma offset_bound {n : ℕ} (hn : 0 < n) (x : Grid n r) (i : Box d) :
    ‖frac n (offset F x) i‖ ≤ 1 + stretch F.lift := by
  have hv (v : Fin n) : ‖(v.val : ℤ)‖ ≤ n := by simp
  apply frac_le hn
  rw [offset, Pi.add_apply, add_mul, one_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ (mulVec_bound _ (by positivity) (fun _ => hv _) _))
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]
private lemma proj_offset {n : ℕ} (x : Grid n r) :
    F.proj *ᵥ offset F x = fun i => ((x.2 i).val : ℤ) := by
  rw [offset, mulVec_add, mulVec_mulVec, F.proj_lift, one_mulVec,
    (F.ker _).mpr (T.single_mem_W' _), zero_add]
private lemma offset_sep {n : ℕ} (h : T.Stable) {x y : Grid n r} (hne : x ≠ y) :
    offset F x - offset F y ∉ T.W := by
  intro hxy
  have hp := (F.ker _).mpr (h.W_le_W' hxy)
  rw [mulVec_sub, proj_offset, proj_offset, sub_eq_zero] at hp
  have hv : x.2 = y.2 := by
    funext i; exact Fin.ext (Int.ofNat_inj.mp (congrFun hp i))
  have h0 := h.zero_coord hxy
  rw [offset, offset, hv, add_sub_add_right_eq_sub] at h0
  simp [sub_eq_zero] at h0
  exact hne (Prod.ext (Fin.ext h0) hv)
private def readAt (n m : ℕ) (x : Grid n r) : ℂ :=
  T.row ℂ m ⬝ᵥ T.P.val *ᵥ frac n (offset F x)
private lemma read_sep_one {n : ℕ} (hn : 0 < n) (h : T.Stable) {x y : Grid n r} (hne : x ≠ y) :
    ∃ C, ∀ᶠ m in tail,
      exp (-(C*T.b m)) ≤ ‖readAt F n m x - readAt F n m y‖ := by
  obtain ⟨C, hC⟩ := T.separation (offset_sep F h hne)
  use C + 1
  filter_upwards [hC, (Real.tendsto_exp_atTop.comp T.tail_b).eventually
    (eventually_ge_atTop (n : ℝ))] with m hm hn'
  rw [readAt, readAt, ← dotProduct_sub, ← mulVec_sub, frac_eq, frac_eq, ← smul_sub,
    ← map_sub, mulVec_smul, dotProduct_smul, norm_smul, norm_inv, Complex.norm_natCast]
  have hi := inv_anti₀ (by positivity) (show (n : ℝ) ≤ exp (T.b m) from hn')
  rw [add_mul, one_mul, neg_add_rev, Real.exp_add, Real.exp_neg (T.b m)]
  exact mul_le_mul hi hm (Real.exp_pos _).le (by positivity)
private lemma read_sep {n : ℕ} (hn : 0 < n) (h : T.Stable) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ m in tail,
      ∀ x y : Grid n r, x ≠ y →
        exp (T.b m - C*T.b m) ≤ ‖readAt F n m x - readAt F n m y‖ := by
  simp only [eventually_all]
  intro x y hne
  obtain ⟨c, hc⟩ := read_sep_one F hn h hne
  filter_upwards [eventually_ge_atTop (c+1)] with C hC
  filter_upwards [hc, T.tail_b.eventually (eventually_ge_atTop 0)] with m hm hb
  refine (Real.exp_le_exp.mpr ?_).trans hm
  linarith only [mul_le_mul_of_nonneg_right hC hb]
private lemma good (m : ℕ)
    (hn : 0 < c.n)
    (hs : 1 + stretch F.lift ≤ exp c.s)
    (hD : c.D (Box d) ≤ c.n ^ (r+1))
    (hP : GLBound c.s T.P)
    (hb : 1 ≤ T.b m) (hsb : (c.s : ℝ) ≤ T.b m)
    (hcard : log (Fintype.card (Box d)) ≤ T.b m)
    (hell : 10 * T.b m ≤ c.ℓ)
    (hsep : ∀ x y : Grid c.n r, x ≠ y →
      exp (T.b m - c.ℓ) ≤ ‖readAt F c.n m x - readAt F c.n m y‖) :
    ∃ l : Labels (Box d) c, (T.start m l).Good T.P ∧ (T.start m l).Valid := by
  obtain ⟨e⟩ : Nonempty (Fin (c.D (Box d)) ↪ Grid c.n r) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_grid, Fintype.card_fin]; exact hD)
  have hm := Real.exp_le_exp.mpr hsb
  have hPb : GLBound (T.b m) T.P :=
    ⟨fun i j => (hP.1 i j).trans hm, fun i j => (hP.2 i j).trans hm⟩
  have hf : ∀ i, ‖refHom (T.row qbar m i)‖ ≤ exp (T.b m) := by
    intro i; rw [map_row, row_apply, Complex.norm_intCast]; exact T.f_bound _ _
  have heq : refHom ∘ T.row qbar m = T.row ℂ m := funext (T.map_row refHom m)
  obtain ⟨l, -, hl⟩ := exists_good_graph (U := c.ℓ) hsb hb hcard hell hPb (T.row_ne _ _) hf
    (offset F ∘ e) (fun j i => (offset_bound F hn _ i).trans hs)
    (fun j k hjk => by rw [heq]; exact hsep _ _ (e.injective.ne hjk))
  refine ⟨l, hl.good, series_valid (replicateRow Unit (T.f m)) l (fun _ => T.f_bound m)
    (by linarith only [hb, hell]) ?_⟩
  simp; linarith only [hb, hell, hcard]
private structure Levels (p b r s k n : ℕ) : Prop where
  many : 200 * b * k ≤ n ^ (r+1)
  few : (n : ℝ)^r ≤ (k : ℝ) ^ (1 - (s : ℝ)⁻¹)
  coprime : n.Coprime p
  minN : exp ((s : ℝ)^250) ≤ n
  minK : exp ((s : ℝ)^1000) ≤ k
  logN : log n ≤ exp s
  logK : log k ≤ exp s
private lemma levels_exist (p b r : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ s in atTop, ∃ k n, Levels p b r s k n := by
  obtain ⟨z, hz⟩ := exists_nat_gt (exp 1)
  let q := p*z+1
  have hq : 0 < q := Nat.succ_pos _
  have hp2 : 1 ≤ log (q : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hz.le.trans (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left z hp.out.pos).trans (Nat.le_succ _)))
  filter_upwards [eventually_ge_atTop (2*r+1), eventually_ge_atTop (200*b),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((Real.tendsto_exp_div_pow_atTop 1000).eventually
        (eventually_ge_atTop ((2*r+2)* log (q : ℝ))))] with s hs hsb he
  have hs' : (2:ℝ)*r+1 ≤ s := by exact_mod_cast hs
  have hs1 : 1 ≤ (s:ℝ) := by linarith only [hs', Nat.cast_nonneg (α := ℝ) r]
  let m := q^(s^1000)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by exact pow_pos hq _)
  have hmpos : (0 : ℝ) < m := by positivity
  have hl : log (m : ℝ) = (s : ℝ)^1000 * log (q : ℝ) := by simp [m, Real.log_pow]
  have hx : exp ((s : ℝ)^1000) ≤ m := by
    rw [← Real.le_log_iff_exp_le hmpos, hl]
    exact le_mul_of_one_le_right (by positivity) hp2
  have hlog (j : ℕ) (hj : (j : ℝ) ≤ 2*r+2) : log (↑(m^j) : ℝ) ≤ exp s := by
    rw [Nat.cast_pow, Real.log_pow]
    refine (mul_le_mul_of_nonneg_right hj (Real.log_nonneg hm)).trans ?_
    rw [hl, mul_comm ((s : ℝ)^1000), ← mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp he
  have hc : m.Coprime p := by
    apply Nat.Coprime.pow_left
    simp [q]
  clear_value m
  refine ⟨m^(2*r+1), m^2, ?_, ?_, ?_, ?_, ?_,
    hlog 2 (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) r]),
    hlog _ (by push_cast; linarith only)⟩
  · rw [← pow_mul, show 2*(r+1) = (2*r+1)+1 by omega, pow_succ' m (2*r+1)]
    apply Nat.mul_le_mul_right
    refine hsb.trans (Nat.cast_le (α := ℝ) |>.mp ?_)
    exact (le_self_pow₀ hs1 (by decide : (1000:ℕ) ≠ 0)).trans
      ((le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans hx))
  · rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast_mul hmpos.le, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hm ?_
    push_cast
    rw [mul_sub, mul_one, ← div_eq_mul_inv]
    linarith only [show ((2:ℝ)*r+1)/s ≤ 1 from (div_le_one (by positivity)).mpr hs']
  · exact hc.pow_left _
  · rw [Nat.cast_pow]
    refine le_trans ?_ (hx.trans (le_self_pow₀ hm (by decide)))
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by decide))
  · rw [Nat.cast_pow]
    exact hx.trans (le_self_pow₀ hm (by omega))
private lemma valid_end (s k n : ℕ) :
    ∀ᶠ ℓ in atTop, ∀ l : Labels (Box d) {s,k,n,ℓ}, (series F.proj l).Valid := by
  obtain ⟨b, hb⟩ := (eventually_all_le Real.tendsto_exp_atTop
    (fun x : Fin r × Box d => ‖F.proj x.1 x.2‖)).exists
  filter_upwards [eventually_ge_atTop 0,
    eventually_ge_atTop (b + log (Fintype.card (Fin r)) + log (Fintype.card (Box d)) + 1)] with
    ℓ h0 hℓ l
  exact series_valid _ _ (fun i j => hb (i,j)) h0 hℓ
private lemma false_of_stable [NumberField K] (h : T.Stable)
    (torus : Torus.Spec) (mobile : MobilePrinciple) : False := by
  obtain ⟨r, ⟨F⟩⟩ := T.exists_frame
  obtain ⟨s₁, hs₁⟩ := torus K _ _ (rep d) T.logData
  obtain ⟨s₂, hs₂⟩ := mobile
  let b := Fintype.card (Box d)
  have nat : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmass : ∀ᶠ s : ℕ in atTop,
      exp (-((s:ℝ)^2)) ≤ (Module.finrank ℚ K : ℝ)⁻¹ := by
    have : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp nat))
        (Iic_mem_nhds (by positivity : 0 < (Module.finrank ℚ K : ℝ)⁻¹))
  suffices ∀ᶠ _ : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [eventually_ge_atTop s₁, eventually_ge_atTop s₂, eventually_ge_atTop b,
    (Real.tendsto_exp_atTop.comp nat).eventually (eventually_ge_atTop (1 + stretch F.lift)),
    (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 200 ≠ 0)).comp nat)).eventually
      (eventually_ge_atTop (terminalCost F)), hmass, levels_exist p b r]
    with s htor hmob hdim hoff hcost hmass' lev
  obtain ⟨k, n, H⟩ := lev
  have hn := (Real.exp_pos _).trans_le H.minN
  have hn' : 0 < n := Nat.cast_pos.mp hn
  obtain ⟨C, hsep, hC⟩ := ((read_sep F hn' h).and (eventually_ge_atTop 10)).exists
  have hel : Tendsto (fun m => C*T.b m) tail atTop :=
    T.tail_b.const_mul_atTop (lt_of_lt_of_le (by norm_num) hC)
  let prec := exp ((s:ℝ)^10) * (exp ((s:ℝ)^40) * ((k:ℝ)^1000 * C))
  suffices ∀ᶠ _ in tail, False from this.exists.choose_spec
  filter_upwards [hsep, (T.tiny prec).filter_mono tail_le, h.eventually_kills,
    T.tail_b.eventually (eventually_ge_atTop 1),
    T.tail_b.eventually (eventually_ge_atTop (s : ℝ)),
    T.tail_b.eventually (eventually_ge_atTop (log (b:ℝ))),
    hel.eventually (eventually_ge_atTop (log n)),
    hel.eventually (eventually_ge_atTop ((k:ℝ)^(b+10))),
    hel.eventually (valid_end F s k n),
    hel.eventually (hs₁ s htor k n H.logN H.logK)]
    with m hm ht hW hb hsb hcard hlog hk hend hworld
  let c : Config := {s, k, n, ℓ := C*T.b m}
  have hc : c.Valid (Box d) :=
    ⟨Fintype.card_pos, hdim, H.minK, H.minN, (Real.log_le_iff_le_exp hn).mp hlog, hk⟩
  obtain ⟨J, _, _, _, hJ, w, w', hw, hw', hbridge⟩ := hworld hc
  have hP : w.P false = T.P := hw.period
  obtain ⟨l, hl, hl'⟩ := good F (c := c) m hn' hoff H.many
    (hP ▸ hw.valid.P_bound false) hb hsb hcard
    (mul_le_mul_of_nonneg_right hC (by positivity)) hm
  refine hs₂ _ c hmob hc J hJ w (T.start m l) hw.good (hP.symm ▸ hl) 1 ?_ ?_
  · rw [Nat.cast_one, Config.maxDepth]; exact Real.one_le_exp (by positivity)
  refine collapse (c := c) F h hn' hcost H.few H.coprime hmass' hend hw hw' hbridge m
    (kills_ivec _ _ hW) (ht.trans ?_) l hl'
  rw [Real.exp_le_exp, neg_le_neg_iff]
  rw [Config.stepPrec]
  refine (mul_le_mul_of_nonneg_left hw.height (Real.exp_pos _).le).trans ?_
  rw [Config.goodPrec]
  unfold prec
  rw [mul_assoc _ _ (T.b m), mul_assoc _ _ (T.b m), mul_assoc _ _ (T.b m)]
end OAI.NumberTheory.Transcendence.PadicLogarithms.Trial
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
theorem Trial.Stable.impossible {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
    [NumberField K] {I : Type} [Fintype I] {d : I →₀ ℕ} {T : Trial p K d}
    (h : T.Stable) (torus : Torus.Spec) (mobile : Mobile.MobilePrinciple) : False :=
  Trial.false_of_stable h torus mobile
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Proof ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open Trial Box
open Arith Mobile MixedTate.Kalman LoopD
open Matrix Filter
open Real (exp)
private def two : Nat.Primes := ⟨2, Nat.prime_two⟩
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {I : Type} [Fintype I] {d : I →₀ ℕ} (T : Trial p K d)
private abbrev gal (s : ℕ) :=
  (rep d).gal T.logData (level s two)
variable [NumberField K]
private lemma eventually_rigid
    (torus : Torus.Spec) (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw) :
    ∀ᶠ s : ℕ in atTop,
      ((2:ℝ)^s * (alphabet s:ℝ)^100 ≤ level s two) ∧
      ∀ᶠ B : ℝ in atTop, Rigid s two K T.P (gal T s) B := by
  obtain ⟨s₀, hs₀⟩ := torus K _ _ (rep d) T.logData
  filter_upwards [law, scale, ctrl, eventually_ge_atTop s₀,
    eventually_ge_atTop two.val, eventually_ge_atTop (Fintype.card (Box d))]
    with s law scale ctrl hs ht hd
  have sc := scale two ht 1 le_rfl (Box d) hd
  refine ⟨sc.fixed_lift, ?_⟩
  have hov : Tendsto (overhead s) atTop atTop := by
    rw [show overhead s = (fun b => exp ((s:ℝ)^25000) * b) by funext; rw [overhead_def]]
    exact (tendsto_id.const_mul_atTop (Real.exp_pos ((s:ℝ)^25000)))
  filter_upwards [eventually_ge_atTop 1, hov.eventually
    (hs₀ s hs _ _ sc.log_level sc.log_alphabet)] with B hB wh
  have sc := scale two ht B hB (Box d) hd
  change (cfg s two B).Valid _ → Torus.HasWorlds _ _ (cfg s two B) at wh
  obtain ⟨J, _, _, _, hJ, w, w', hw, -⟩ := wh sc.valid
  have wp : w.P false = T.P := hw.period
  rw [← wp]
  refine ctrl two K _ _ _ ((rep d).isLocallyConstant_gal _ _).continuous B ?_
  exact law two B K _ J w (gal T s)
    ⟨hJ, hw.valid, hw.height.trans sc.cap_margin, hw.localizes, hw.remarks⟩ hw.good
private lemma of_reachable
    (torus : Torus.Spec) (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw)
    (x y : Box d → ℤ) (hx : x ∈ T.W)
    (hr : ∀ s, ivec _ y ∈ reachable s two K (gal T s) x) : y ∈ T.W := by
  by_contra hy
  obtain ⟨C, hsep⟩ := T.separation hy
  let C' := max 1 C
  have lim : Tendsto (fun m => C' * T.b m) tail atTop :=
    T.tail_b.const_mul_atTop (by unfold C'; positivity)
  have e : Tendsto (fun s : ℕ => (2:ℝ)^s) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  suffices ∀ᶠ _ : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [eventually_rigid T torus law scale ctrl,
    eventually_ge_atTop two.val, eventually_ge_atTop (Fintype.card (Box d) ^ 2),
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually
      (eventually_ge_atTop (Module.finrank ℚ K)),
    eventually_all.mpr (fun i => e.eventually (eventually_ge_atTop ‖x i‖)),
    eventually_all.mpr (fun i => e.eventually (eventually_ge_atTop ‖y i‖))]
    with s rigid tp dim deg xshort yshort
  suffices ∀ᶠ _ in tail, False from this.exists.choose_spec
  filter_upwards [lim.eventually rigid.2,
    T.tail_b.eventually (eventually_ge_atTop 1),
    (T.mem_W x).mp hx (precision s * C'), hsep]
    with m rigid' hb tiny sep
  have bB : T.b m ≤ C' * T.b m := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have map : (fun i => (T.row qbar m i : ℂ)) = T.row ℂ m :=
    funext (T.map_row qbar.val.toRingHom m)
  refine rigid' (T.row qbar m) x y
    ⟨dim, tp, deg, hb.trans bB, ?_, ?_, xshort, ?_, ?_, ?_⟩ (hr s)
  · intro i
    rw [congrFun map i, T.row_apply]
    exact K.intCast_mem _
  · exact (affineHeight_intCast_le qbar (by positivity) (T.f_bound m)).trans bB
  · rw [map, ← mul_assoc]
    exact tiny
  · intro i
    exact (mul_le_mul_of_nonneg_right (yshort i) (by positivity)).trans rigid.1
  · rw [map]
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) sep
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
private lemma stable
    (torus : Torus.Spec) (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw) :
    T.Stable := by
  obtain ⟨D, hD, E, hE, kum⟩ := T.logData.exists_gal T.independent
  refine ⟨Set.range (fun j : ℕ => (↑(2*j+1) : ℤ) ^ E),
    Set.range (fun x : ℤ => D * x), ?_, ?_, ?_⟩
  · apply Set.infinite_range_of_injective
    apply StrictMono.injective
    intro x y h
    exact pow_left_strictMonoOn₀ hE.ne' (by simp; omega) (by simp; omega) (by omega)
  · exact Set.infinite_range_of_injective (mul_right_injective₀ (by positivity))
  rintro _ ⟨j, rfl⟩ a ha x hx
  choose b hb using ha
  refine of_reachable T torus law scale ctrl x _ hx fun s => ?_
  let n := primary s two
  let c : (ZMod n)ˣ := ZMod.unitOfCoprime (2*j+1)
    ((Nat.coprime_two_right.mpr ⟨j, rfl⟩).pow_right _)
  obtain ⟨σ, ha', hc⟩ := kum n (NeZero.pos _) (ivec _ b) c
  have hg : ((gal T s σ).val.map (project s two)) =
      (rep d).mat (c ^ E) (D • ivec (ZMod n) b) := by
    have he := (rep d).map_gal T.logData (primary_dvd_level s two) σ
    rw [AffRep.gal_apply (n := primary s two), ha', hc] at he
    exact congrArg Units.val he
  have cc : (Int.castRingHom (ZMod n)) ((↑(2*j+1) : ℤ)^E) = (c ^ E : (ZMod n)ˣ) := by
    rw [map_pow, Units.val_pow_eq_pow_val]
    dsimp only [c]
    erw [ZMod.coe_unitOfCoprime]
    simp
  have ab : (fun i => Int.castRingHom (ZMod n) (a i)) = D • ivec _ b := by
    funext i
    rw [← hb]
    simp [ivec_apply]
  rw [ivec_mulVec, map_raw, cc, ab, raw_eq, ← hg, smul_mulVec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
theorem LocalLaw.assemblyStep
    (torus : Torus.Spec) (mobile : MobilePrinciple)
    (law : WorldLaw) (scale : WorldScales) (ctrl : ControlLaw) :
    LocalLaw := by
  apply localLaw_of_no_trial
  intro p _ K _ I _ _ d _ T
  exact (stable T torus law scale ctrl).impossible torus mobile
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Fourier ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Fourier
open Complex Finset
public def freq (k : ℤ) (z : ℂ) : ℂ := exp (tatePeriod * k * z)
@[simp] theorem freq_zero (z : ℂ) : freq 0 z = 1 := by simp [freq]
theorem freq_add (k j : ℤ) (z : ℂ) :
    freq (k+j) z = freq k z * freq j z := by
  simp [freq, mul_add, add_mul, exp_add]
theorem freq_nat (k : ℕ) (z : ℂ) :
    freq k z = freq 1 z ^ k := by
  simp [freq, ← exp_nat_mul]; congr 1; ring
public abbrev band (n : ℕ) := Icc (-(n:ℤ)) (n:ℤ)
public def Trig (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ z, f z = ∑ k ∈ band n, c k * freq k z
namespace Trig
variable {n m : ℕ} {f g : ℂ → ℂ}
theorem differentiable (hf : Trig n f) : Differentiable ℂ f := by
  rcases hf with ⟨c,hc⟩
  rw [funext hc]
  unfold freq
  fun_prop
theorem eq_const (hf : Trig 0 f) (z : ℂ) : f z = f 0 := by
  rcases hf with ⟨c,hc⟩
  simp [hc, band]
theorem zero : Trig n (fun _ => 0) := ⟨fun _ => 0, by simp⟩
theorem atom (c : ℂ) {k : ℤ} (hk : k ∈ band n) :
    Trig n (fun z => c * freq k z) :=
  ⟨fun i => if i = k then c else 0, by simp [ite_mul, hk]⟩
theorem const (c : ℂ) : Trig n (fun _ => c) := by
  simpa using atom (n := n) c (k := 0) (by simp [band])
theorem add (hf : Trig n f) (hg : Trig n g) : Trig n (fun z => f z + g z) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  exact ⟨fun k => c k + d k, by simp [hc, hd, add_mul, sum_add_distrib]⟩
theorem sum {ι : Type*} {s : Finset ι} {x : ι → ℂ → ℂ} (hx : ∀ i ∈ s, Trig n (x i)) :
    Trig n (fun z => ∑ i ∈ s, x i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (n := n))
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact add (hx i (mem_insert_self ..)) (ih (fun _ hj => hx _ (mem_insert_of_mem hj)))
theorem mono (hf : Trig n f) (h : n ≤ m) : Trig m f := by
  rcases hf with ⟨c,hc⟩
  rw [funext hc]
  refine sum fun k hk => atom (c k) ?_
  rw [mem_Icc] at hk ⊢
  omega
theorem const_mul (hf : Trig n f) (b : ℂ) : Trig n (fun z => b * f z) := by
  rcases hf with ⟨c,hc⟩
  exact ⟨fun k => b * c k, by simp [hc, mul_sum, mul_assoc]⟩
theorem mul (hf : Trig n f) (hg : Trig m g) : Trig (n+m) (fun z => f z * g z) := by
  rcases hf with ⟨c,hc⟩
  rcases hg with ⟨d,hd⟩
  simp only [hc, hd, sum_mul]
  simp only [mul_sum]
  refine sum fun i hi => sum fun j hj => ?_
  simp only [mul_mul_mul_comm (c i) _ (d j), ← freq_add]
  refine atom _ ?_
  rw [mem_Icc] at hi hj ⊢
  omega
theorem pow (hf : Trig n f) (k : ℕ) : Trig (n*k) (fun z => f z ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const _
  | succ k ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact ih.mul hf
theorem shift (hf : Trig n f) (w : ℂ) : Trig n (fun z => f (z+w)) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨fun k => c k * freq k w, fun z => ?_⟩
  dsimp only
  rw [add_comm, hc]
  simp [freq, mul_add, exp_add, mul_assoc]
theorem neg (hf : Trig n f) : Trig n (fun z => f (-z)) := by
  rcases hf with ⟨c,hc⟩
  have h (k : ℤ) (z : ℂ) : freq k (-z) = freq (-k) z := by simp [freq]
  simp only [hc, h]
  refine sum fun i hi => atom _ ?_
  rw [mem_Icc] at hi ⊢
  omega
end Trig
theorem freq_one_eq_one (z : ℂ) :
    freq 1 z = 1 ↔ ∃ k : ℤ, z = k := by
  simp only [freq, Int.cast_one, mul_one, exp_eq_one_iff]
  change (∃ k : ℤ, tatePeriod * z = k * tatePeriod) ↔ _
  simp_rw [mul_comm _ tatePeriod, mul_right_inj' tatePeriod_ne_zero]
theorem Trig.divide {f : ℂ → ℂ} {n L : ℕ} (hf : Trig n f) (hL : 0 < L) :
    Trig (n/L) (fun z => ∑ i ∈ range L, f ((z+i)/L)) := by
  rcases hf with ⟨c,hc⟩
  have he (k : ℤ) (z : ℂ) (i : ℕ) :
      freq k ((z+i)/L) = freq k (z/L) * freq 1 (k/L) ^ i := by
    simp only [freq, ← exp_nat_mul, ← exp_add, Int.cast_one]
    congr 1; ring
  simp only [hc, he, ← mul_assoc]
  simp_rw [sum_comm (s := range L), ← mul_sum]
  refine Trig.sum fun k hk => ?_
  by_cases h : freq 1 (k/L) = 1
  · simp only [h, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    obtain ⟨j,hj⟩ := (freq_one_eq_one _).mp h
    have hz (z : ℂ) : c k * freq k (z/L) * L = (L * c k) * freq j z := by
      unfold freq; rw [← hj, show tatePeriod * k * (z/L) = tatePeriod * (k/L) * z by ring]
      ring
    simp only [hz]
    apply Trig.atom
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have hj' : k = j * (L : ℤ) := by exact_mod_cast (div_eq_iff hL').mp hj
    rw [mem_Icc] at hk ⊢
    have hk' : k.natAbs ≤ n := by omega
    have : j.natAbs ≤ n/L :=
      (Nat.le_div_iff_mul_le hL).mpr (by simpa [hj', Int.natAbs_mul] using hk')
    omega
  · have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have he' : freq 1 (k/L) ^ L = 1 := by
      rw [freq, ← exp_nat_mul, show (L:ℂ) * _ = k * tatePeriod by push_cast; field_simp,
        exp_int_mul, exp_tatePeriod, one_zpow]
    simp only [geom_sum_eq h, he', sub_self, zero_div, mul_zero]
    exact Trig.zero
open Metric
public def disk := closedBall (0 : ℂ) (3/4)
theorem center : 0 ∈ disk := by norm_num [disk]
public def gap (z : ℂ) : ℂ := freq 1 z - 1
theorem gapTrig : Trig 1 gap := by
  have h := Trig.atom (n := 1) 1 (k := 1) (by decide)
  unfold gap
  simpa [sub_eq_add_neg] using h.add (Trig.const (-1))
@[simp] theorem gap_zero : gap 0 = 0 := by simp [gap, freq]
theorem gap_ne {z : ℂ} (hz : z ∈ disk) (h : z ≠ 0) : gap z ≠ 0 := by
  intro he
  obtain ⟨k,rfl⟩ := (freq_one_eq_one z).mp (sub_eq_zero.mp he)
  have hh : |k| < 1 := by
    simp [disk, Complex.norm_intCast] at hz
    exact_mod_cast hz.trans_lt (by norm_num : (3:ℝ)/4 < 1)
  rw [abs_lt] at hh
  exact h (by rw [show k = 0 by omega, Int.cast_zero])
public def divideDiff (f : ℂ → ℂ) (z : ℂ) := dslope f 0 z / dslope gap 0 z
theorem divideDiff_eq (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    divideDiff f z = (f z - f 0) / gap z := by
  simp [divideDiff, dslope_of_ne _ hz, slope, mul_div_mul_left _ _ (inv_ne_zero hz)]
theorem divideDiff_spec (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ disk) :
    divideDiff f z * gap z = f z - f 0 := by
  by_cases h : z = 0
  · simp [h]
  rw [divideDiff_eq _ h, div_mul_cancel₀ _ (gap_ne hz h)]
theorem divideDiff_diff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk) :
    DifferentiableOn ℂ (divideDiff f) disk := by
  have h0 : disk ∈ nhds 0 := closedBall_mem_nhds _ (by norm_num)
  refine ((differentiableOn_dslope h0).mpr hf).div
    ((differentiableOn_dslope h0).mpr gapTrig.differentiable.differentiableOn) ?_
  intro z hz
  by_cases h : z = 0
  · rw [h, dslope_same]
    unfold gap freq
    have hd : HasDerivAt (fun z => exp (tatePeriod*z)) tatePeriod 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul tatePeriod).cexp
    simp [hd.deriv]
  · simp [dslope_of_ne _ h, slope, h, gap_ne hz h]
public structure Bounded (B : ℝ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f disk
  le : ∀ z ∈ disk, ‖f z‖ ≤ B
theorem Bounded.nonneg {B : ℝ} {f : ℂ → ℂ} (h : Bounded B f) : 0 ≤ B :=
  (norm_nonneg _).trans (h.le 0 center)
theorem divideDiff_bound :
    ∃ C > (0 : ℝ), ∀ B f, Bounded B f → Bounded (B*C) (divideDiff f) := by
  have hr : (3:ℝ)/4 ≠ 0 := by norm_num
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : ℂ) (3/4)).exists_bound_of_continuousOn
    (gapTrig.differentiable.continuous.continuousOn.inv₀ (fun z hz =>
      gap_ne (sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr)))
  refine ⟨2 * max C 1, by positivity, fun B f h => ⟨divideDiff_diff h.diff, fun z hz => ?_⟩⟩
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((divideDiff_diff h.diff).diffContOnCl_ball Set.Subset.rfl) ?_
    (by rwa [closure_ball _ hr])
  rw [frontier_ball _ hr]
  intro x hx
  rw [divideDiff_eq _ (ne_of_mem_sphere hx hr), div_eq_mul_inv, norm_mul]
  have hss := (norm_sub_le _ _).trans
    (add_le_add (h.le _ (sphere_subset_closedBall hx)) (h.le _ center))
  exact (mul_le_mul hss ((hC x hx).trans (le_max_left _ 1)) (norm_nonneg _)
    (add_nonneg h.nonneg h.nonneg)).trans_eq (by ring)
theorem local_approx :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) B f, Bounded B f →
    ∃ p, Trig n p ∧ ∀ z ∈ disk, ‖f z - p z‖ ≤ B * (C * ‖gap z‖)^n := by
  obtain ⟨C,hC,h⟩ := divideDiff_bound
  refine ⟨C,hC, ?_⟩
  intro n
  induction n with
  | zero =>
    intro B f hf
    exact ⟨_, Trig.zero, by simpa using hf.le⟩
  | succ n ih =>
    intro B f hf
    obtain ⟨p,hp,hz⟩ := ih _ _ (h _ _ hf)
    refine ⟨_, (Trig.const (f 0)).add (hp.mul gapTrig), fun z hz' => ?_⟩
    rw [← sub_sub, ← divideDiff_spec _ hz', ← sub_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hz z hz') (norm_nonneg _)).trans_eq (by ring)
open scoped ComplexConjugate ComplexOrder
public def dirichlet (m : ℕ) (z : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ k ∈ range m, freq k z
public def fejer (m : ℕ) (z : ℂ) : ℂ :=
  dirichlet m z * dirichlet m (-z)
theorem fejer_trig (m : ℕ) : Trig (m+m) (fejer m) := by
  have hd : Trig m (dirichlet m) := by
    unfold dirichlet
    simp only [mul_sum]
    refine Trig.sum fun i hi => Trig.atom _ ?_
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  exact hd.mul hd.neg
theorem fejer_nonneg (m : ℕ) (x : ℝ) : 0 ≤ fejer m x := by
  have he : dirichlet m (-x) = conj (dirichlet m x) := by
    simp [dirichlet, freq, ← exp_conj, tatePeriod, map_ofNat]
  rw [fejer, he, mul_conj]
  exact_mod_cast normSq_nonneg _
theorem fejer_one {m : ℕ} (hm : 0 < m) : fejer m 0 = 1 := by
  have : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [fejer, dirichlet, freq, this]
theorem norm_freq (k : ℤ) (x : ℝ) : ‖freq k x‖ = 1 := by
  simp [freq, norm_exp, tatePeriod]
theorem norm_dirichlet {m : ℕ} (hm : 0 < m) (x : ℝ) : ‖dirichlet m x‖ ≤ 1 := by
  rw [dirichlet, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (norm_sum_le ..).trans_eq (by simp [norm_freq])
theorem fejer_le {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ‖gap x‖ * ‖fejer m x‖ ≤ 2 / m := by
  rw [fejer, norm_mul, ← ofReal_neg, ← mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) (norm_dirichlet hm _)).trans ?_
  rw [← norm_mul, dirichlet, mul_left_comm, gap]
  simp only [freq_nat]
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_geom_sum, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le ..).trans_eq (by simp [norm_freq]; norm_num)) (by positivity)
theorem cutoff {C : ℝ} (hC : 0 < C) :
    ∃ (m : ℕ), 0 < m ∧ ∃ δ > (0 : ℝ),
    ∀ (x : ℝ), |x| ≤ 1/2 → ∀ (z t : ℂ), ‖z-x‖ ≤ δ → ‖t‖ ≤ δ →
      z ∈ disk ∧ C * ‖gap z‖ * ‖fejer m (z+t)‖ ≤ 1/4 := by
  obtain ⟨m,hm'⟩ := exists_nat_gt (8*C)
  have hmp : (0:ℝ) < m := by linarith
  have hm : 0 < m := by exact_mod_cast hmp
  let K := (fun x : ℝ => ((x:ℂ), (0:ℂ))) '' Set.Icc (-(1/2)) (1/2)
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  let U := {p : ℂ × ℂ | ‖p.1‖ < 3/4} ∩ {p | C * ‖gap p.1‖ * ‖fejer m (p.1+p.2)‖ < 1/4}
  have hU : IsOpen U := by
    have := gapTrig.differentiable.continuous
    have := (fejer_trig m).differentiable.continuous
    apply IsOpen.inter <;> exact isOpen_lt (by fun_prop) continuous_const
  have hs : K ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
      add_zero, mul_assoc]
    refine ⟨(abs_le.mpr hx).trans_lt (by norm_num),
      (mul_le_mul_of_nonneg_left (fejer_le hm x) hC.le).trans_lt ?_⟩
    rw [← mul_div_assoc, div_lt_iff₀ hmp]; linarith
  obtain ⟨δ,hδ,hu⟩ := hK.exists_cthickening_subset_open hU hs
  refine ⟨m,hm,δ,hδ,fun x hx z t hz ht => ?_⟩
  have hxt : ((x:ℂ),(0:ℂ)) ∈ K := ⟨x, abs_le.mp hx, rfl⟩
  obtain ⟨h,h'⟩ := hu (mem_cthickening_of_dist_le (z,t) _ _ _ hxt
    (by simpa [Prod.dist_eq, dist_eq_norm] using And.intro hz ht))
  exact ⟨mem_closedBall_zero_iff.mpr h.le, h'.le⟩
public def offset (L i : ℕ) : ℤ := i - (L/2:ℕ)
theorem two_offset {L i : ℕ} (hi : i ∈ range L) :
    2 * |offset L i| ≤ L := by
  rw [mem_range] at hi
  unfold offset
  cases abs_cases ((i:ℤ) - (L/2:ℕ)) <;> omega
theorem offset_le {L i : ℕ} (hi : i ∈ range L) : |offset L i| ≤ L := by
  have := two_offset hi
  omega
public def point (L i : ℕ) (z : ℂ) : ℂ := (z + offset L i) / L
public def periodize (L : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ range L, f (point L i z)
theorem Trig.periodize {L n : ℕ} {f : ℂ → ℂ} (hf : Trig n f) (hL : 0 < L) :
    Trig (n/L) (periodize L f) := by
  unfold Fourier.periodize point offset
  simp only [Int.cast_sub, Int.cast_natCast]
  simp only [sub_eq_add_neg]
  have hr (a b c : ℂ) : a + (b + -c) = a + -c + b := by abel
  simp_rw [hr]
  exact (hf.divide hL).shift _
public def mesh (L Q : ℕ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∑ j ∈ range Q, f (x + j / Q / L)
theorem Trig.mesh {n : ℕ} {f : ℂ → ℂ} (hf : Trig n f) (L Q : ℕ) :
    Trig n (mesh L Q f) :=
  Trig.sum fun _ _ => hf.shift _
theorem const_total {L Q n : ℕ} {f : ℂ → ℂ} (hf : Trig n f)
    (hL : 0 < L) (hQ : n / L < Q) (z : ℂ) :
    periodize L (mesh L Q f) z = periodize L (mesh L Q f) 0 := by
  have hQ' : 0 < Q := Nat.zero_le _ |>.trans_lt hQ
  have h := (hf.periodize hL).divide hQ'
  rw [Nat.div_eq_of_lt hQ] at h
  have he (x : ℂ) :
      periodize L (mesh L Q f) x =
      ∑ j ∈ range Q, periodize L f ((x * Q + j)/Q) := by
    unfold periodize mesh point
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    have hQ'' : (Q:ℂ) ≠ 0 := by exact_mod_cast hQ'.ne'
    rw [add_div (x * Q), mul_div_cancel_right₀ _ hQ'']
    ring_nf
  rw [he z, he 0, zero_mul]
  exact h.eq_const (z * Q)
theorem one_le_total {L Q : ℕ} {f : ℂ → ℂ}
    (hf : ∀ x : ℝ, 0 ≤ f x) (h1 : f 0 = 1) (hL : 0 < L) (hQ : 0 < Q) :
    1 ≤ ‖periodize L (mesh L Q f) 0‖ := by
  suffices h : (1:ℂ) ≤ periodize L (mesh L Q f) 0 by
    exact h.1.trans (re_le_norm _)
  unfold periodize mesh
  have h(i j : ℕ) : 0 ≤ f (point L i 0 + j/Q/L) := by
    simpa [point] using hf ((offset L i) / L + j/Q/L)
  refine le_trans ?_ (single_le_sum
    (fun i _ => Finset.sum_nonneg (fun j _ => h i j)) (mem_range.mpr (show L/2 < L by omega)))
  refine le_trans ?_ (single_le_sum (fun j _ => h _ j) (mem_range.mpr hQ))
  simp [point, offset, h1]
public structure Window (L n D : ℕ) (C E : ℝ) (w : ℂ → ℂ) : Prop where
  trig : Trig D w
  total (z : ℂ) : periodize L w z = 1
  bound (z : ℂ) (hz : ‖z‖ ≤ 2) (i : ℕ) (hi : i ∈ range L) :
    point L i z ∈ disk ∧
    ‖w (point L i z)‖ * (C * ‖gap (point L i z)‖)^n ≤ E
theorem exists_window (C : ℝ) (hC : 0 < C) :
    ∃ d L₀ : ℕ, ∀ (L n : ℕ), L₀ ≤ L →
    ∃ w, Window L n (d*n) C (((d*n/L+1 : ℕ) : ℝ) * (1/4)^n) w := by
  obtain ⟨m,hm,δ,hδ,h⟩ := cutoff hC
  obtain ⟨L₀,h₀⟩ := exists_nat_gt (2/δ)
  let d := m+m
  refine ⟨d,L₀,fun L n hL => ?_⟩
  have hL' : (0:ℝ) < L := lt_trans (by positivity) (h₀.trans_le (by exact_mod_cast hL))
  have hL'' : 0 < L := by exact_mod_cast hL'
  have hsmall : (2:ℝ)/L ≤ δ := by
    rw [div_le_iff₀ hL', mul_comm, ← div_le_iff₀ hδ]
    exact h₀.le.trans (by exact_mod_cast hL)
  let f (x : ℂ) := fejer m x ^ n
  let Q := d*n/L+1
  let S := periodize L (mesh L Q f) 0
  have hQ : 0 < Q := Nat.succ_pos _
  have hS : 1 ≤ ‖S‖ :=
    one_le_total (fun x => pow_nonneg (fejer_nonneg _ x) _) (by simp [f, fejer_one hm]) hL'' hQ
  have hS' : S ≠ 0 := norm_pos_iff.mp (by linarith)
  have hf : Trig (d*n) f := (fejer_trig _).pow _
  refine ⟨_, (hf.mesh L Q).const_mul S⁻¹, ?_, ?_⟩
  · intro z
    unfold periodize
    simp only [← mul_sum]
    change S⁻¹ * periodize L (mesh L Q f) z = 1
    rw [const_total hf hL'' (Nat.lt_succ_self _)]
    exact inv_mul_cancel₀ hS'
  intro z hz i hi
  let y := point L i z
  let x : ℝ := offset L i / L
  have hx : |x| ≤ 1/2 := by
    rw [show x = _ from rfl, abs_div, abs_of_pos hL', div_le_div_iff₀ hL' (by norm_num),
      one_mul, mul_comm]
    exact_mod_cast two_offset hi
  have hy : ‖y - x‖ ≤ δ := by
    unfold y point x
    push_cast
    rw [add_div, add_sub_cancel_right, norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right hz hL'.le).trans hsmall
  refine ⟨(h x hx y 0 hy (by simpa using hδ.le)).1, ?_⟩
  change ‖S⁻¹ * mesh L Q f y‖ * (C * ‖gap y‖)^n ≤ (Q:ℝ) * (1/4)^n
  rw [norm_mul, norm_inv, mul_assoc]
  refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hS)).trans ?_
  unfold mesh
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ ((1/4)^n) ?_).trans_eq (by simp)
  intro j hj
  unfold f
  rw [norm_pow, ← mul_pow, mul_comm]
  refine pow_le_pow_left₀ (by positivity) (h x hx y _ hy ?_).2 _
  rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right ?_ hL'.le).trans hsmall
  have : (j:ℝ) < Q := by exact_mod_cast mem_range.mp hj
  rw [div_le_iff₀ (by positivity)]; linarith
open Filter
public def average (L : ℕ) (w : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ range L, w i z * f (z + offset L i)
public structure Averager (L K : ℕ) (E : ℝ) where
  w : ℕ → ℂ → ℂ
  diff (i : ℕ) : Differentiable ℂ (w i)
  total (z : ℂ) : ∑ i ∈ range L, w i z = 1
  approx (B : ℝ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
      (hb : ∀ z, ‖z‖ ≤ L → ‖f z‖ ≤ B) :
    ∃ p, Trig K p ∧ ∀ z : ℂ, ‖z‖ ≤ 2 → ‖average L w f z - p z‖ ≤ B * E
theorem average_eq {L : ℕ} (hL : 0 < L) (w f : ℂ → ℂ) :
    average L (fun i z => w (point L i z)) f =
      periodize L (fun x => w x * f (x * L)) := by
  have h : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext z
  simp [average, periodize, point, h]
theorem decay (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, L ≤ n →
      (L:ℝ) * (((d*n/L+1:ℕ) : ℝ) * (1/4)^n) ≤ Real.exp (-(n:ℝ)/2) := by
  have he : Real.exp (1/2) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
  have ht := (tendsto_self_mul_const_pow_of_lt_one (r := (1/4)*Real.exp (1/2))
    (by positivity) (by linarith)).const_mul ((d+1:ℕ):ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  intro L hL
  have : L * (d*n/L+1) ≤ (d+1)*n := by
    rw [mul_add, mul_one, add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_div_le _ _) hL
  rw [show -(n:ℝ)/2 = -(n*(1/2)) by ring, Real.exp_neg, Real.exp_nat_mul,
      ← one_div, le_div_iff₀ (by positivity),
      ← mul_assoc (L:ℝ), mul_assoc, ← mul_pow]
  rw [← mul_assoc] at hn
  refine le_trans ?_ hn.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
theorem averaging :
    ∃ d L₀ : ℕ, ∀ L n : ℕ, L₀ ≤ L → L ≤ n →
    Nonempty (Averager L (d*n/L) (Real.exp (-(n:ℝ)/2))) := by
  obtain ⟨C,hC,hp⟩ := local_approx
  obtain ⟨d,L₀,hw⟩ := exists_window C hC
  obtain ⟨N,hN⟩ := eventually_atTop.1 (decay d)
  refine ⟨d+1,max (max N L₀) 1, fun L n hL hn => ?_⟩
  obtain ⟨w,h⟩ := hw L n (by omega)
  refine ⟨⟨fun i z => w (point L i z), ?_, h.total, ?_⟩⟩
  · exact fun i => h.trig.differentiable.comp (by unfold point; fun_prop)
  intro B f hf hb
  have hb' : Bounded B (fun x => f (x * L)) := by
    refine ⟨by fun_prop, fun x hx => hb _ ?_⟩
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_of_le_one_left (by positivity)
      ((mem_closedBall_zero_iff.mp hx).trans (by norm_num))
  obtain ⟨p,hp',he⟩ := hp n _ _ hb'
  have hl : 0 < L := by omega
  rw [add_mul, one_mul]
  refine ⟨_, (h.trig.mul hp').periodize hl, fun z hz => ?_⟩
  rw [average_eq hl]
  unfold periodize
  rw [← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hN n (by omega) L hn) hb'.nonneg)
  rw [mul_left_comm B]
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  refine (sum_le_card_nsmul _ _ _ ?_).trans_eq (by rw [card_range])
  intro i hi
  rw [← mul_sub, norm_mul]
  obtain ⟨hx, hw'⟩ := h.bound z hz i hi
  refine (mul_le_mul_of_nonneg_left (he _ hx) (norm_nonneg _)).trans ?_
  rw [mul_left_comm _ B]
  exact mul_le_mul_of_nonneg_left hw' hb'.nonneg
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Fourier
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Lcm ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open Finset Chebyshev
open Nat (lcmUpto lcmUpto_pos factorization_lcmUpto)
public def denom (m k : ℕ) : ℕ := ∏ i ∈ range k, lcmUpto (m / (i+1))
namespace denom
variable {m k n l : ℕ}
theorem pos (m k : ℕ) : 0 < denom m k := prod_pos fun _ _ => lcmUpto_pos _
@[simp] theorem ne_zero (m k : ℕ) : denom m k ≠ 0 := (pos m k).ne'
@[simp] theorem zero (m : ℕ) : denom m 0 = 1 := prod_range_zero _
@[simp] theorem one (m : ℕ) : denom m 1 = lcmUpto m := by simp [denom]
theorem succ (m k : ℕ) : denom m (k+1) = denom m k * lcmUpto (m / (k+1)) :=
  prod_range_succ _ _
theorem log_bound (m k : ℕ) :
    Real.log (denom m k) ≤ 7 * m * (1 + Real.log k) := by
  rw [denom, Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (lcmUpto_pos _).ne')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (by positivity :
    0 ≤ 7 * (m:ℝ)))
  rw [harmonic, Rat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← psi_eq_log_lcmUpto, Rat.cast_inv, Rat.cast_natCast, mul_assoc, ← div_eq_mul_inv]
  refine (psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_
  refine mul_le_mul ?_ Nat.cast_div_le (by positivity) (by norm_num)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
private theorem layerSum {ι : Type*} {s : Finset ι} {f : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, f i = ∑ b ∈ range M, #{i ∈ s | b < f i} := by
  trans ∑ b ∈ range M, ∑ i ∈ s, if b < f i then 1 else 0
  swap; · simp
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have : {b ∈ range M | b < f i} = range (f i) := by
    ext; simp; specialize h i hi; omega
  simp [sum_boole, this]
theorem factorization (k : ℕ) {M p : ℕ} (h : m ≤ M) (hp : p.Prime) :
    (denom m k).factorization p =
      ∑ b ∈ range M, min k (m / p^(b+1)) := by
  rw [denom, Nat.factorization_prod (fun _ _ => (lcmUpto_pos _).ne'), Finsupp.finsetSum_apply]
  simp_rw [factorization_lcmUpto _ hp]
  rw [layerSum (M := M) (fun _ _ =>
    (Nat.log_le_self _ _).trans ((Nat.div_le_self _ _).trans h))]
  refine sum_congr rfl fun b _ => ?_
  have hs (x : ℕ) : b < Nat.log p x ↔ p^(b+1) ≤ x := by
    obtain rfl | hx := eq_or_ne x 0
    · simp [hp.ne_zero]
    · exact Nat.le_log_iff_pow_le hp.one_lt hx
  have : {i ∈ range k | b < Nat.log p (m/(i+1))} = range (min k (m/p^(b+1))) := by
    have hz := hp.pos
    ext i
    simp only [mem_filter, mem_range, hs, lt_min_iff]
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm,
      ← Nat.le_div_iff_mul_le (by positivity)]
    rfl
  rw [this, card_range]
theorem dvd_mono (hm : m ≤ n) (hk : k ≤ l) : denom m k ∣ denom n l := by
  refine (Nat.factorization_prime_le_iff_dvd (ne_zero _ _) (ne_zero _ _)).mp fun p hp => ?_
  rw [factorization _ hm hp, factorization _ le_rfl hp]
  gcongr
theorem mul_dvd_add (m k n l : ℕ) :
    denom m k * denom n l ∣ denom (m+n) (k+l) := by
  refine (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (ne_zero _ _) (ne_zero _ _))
    (ne_zero _ _)).mp fun p hp => ?_
  rw [Nat.factorization_mul (ne_zero _ _) (ne_zero _ _), Finsupp.add_apply,
    factorization _ (Nat.le_add_right m n) hp, factorization _ (Nat.le_add_left n m) hp,
    factorization _ le_rfl hp, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have : m / p^(b+1) + n / p^(b+1) ≤ (m + n) / p^(b+1) := Nat.div_add_div_le_add_div
  omega
theorem dvd_self (hm : 0 < m) : m ∣ denom m 1 := by
  rw [one, Nat.lcmUpto]
  exact dvd_lcm (f := id) (mem_Icc.mpr ⟨hm,le_rfl⟩)
theorem prod_dvd {ι : Type*} {s : Finset ι} {f : ι → ℕ} (h : ∀ i ∈ s, 0 < f i)
    (hm : ∑ i ∈ s, f i ≤ m) (hk : #s ≤ k) :
    ∏ i ∈ s, f i ∣ denom m k := by
  classical
  refine dvd_trans ?_ (dvd_mono hm hk)
  clear hm hk
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [forall_mem_insert] at h
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi, add_comm #s]
    exact (mul_dvd_mul (dvd_self h.1) (ih h.2)).trans (mul_dvd_add _ _ _ _)
theorem prod_dvd_of_injOn {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hinj : Set.InjOn f s)
    (h : ∀ i ∈ s, 0 < f i) (hm : ∀ i ∈ s, f i ≤ m) (hk : #s ≤ k) :
    ∏ i ∈ s, f i ∣ denom m k := by
  have hz := fun i hi => (h i hi).ne'
  refine (Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.mpr hz) (ne_zero _ _)).mp
    fun p hp => ?_
  rw [Nat.factorization_prod hz, Finsupp.finsetSum_apply, factorization _ le_rfl hp,
    layerSum (fun i hi => (Nat.factorization_lt p (hz i hi)).le.trans (hm i hi))]
  refine sum_le_sum fun b _ => le_min ((card_filter_le _ _).trans hk) ?_
  refine le_trans (b := #(Icc 1 (m/p^(b+1)))) ?_ (by simp)
  refine card_le_card_of_injOn (fun i => f i / p^(b+1)) ?_ ?_
  · intro i hi
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    replace hd := (hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h i hi) hd) (pow_pos hp.pos _),
      Nat.div_le_div_right (hm i hi)⟩
  · intro i hi j hj eq
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    apply hinj hi hj
    simpa only [Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd),
      Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz j hj)).mpr he)] using
      congrArg (· * p^(b+1)) eq
end denom
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Binom ===
section
section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
open OAI.NumberTheory.Transcendence.Arith Finset Polynomial
variable {K : Type*} [Field K] [CharZero K]
variable {R : Type*} [CommRing R]
public def Cleared (S : Subring R) (n : ℕ) (x : R) : Prop := n * x ∈ S
namespace Cleared
variable {S : Subring R} {n m : ℕ} {x y : R}
theorem of_mem (h : x ∈ S) : Cleared S n x := S.mul_mem (natCast_mem _ _) h
theorem one_iff : Cleared S 1 x ↔ x ∈ S := by simp [Cleared]
theorem zero : Cleared S n 0 := of_mem (S.zero_mem)
theorem mono (h : Cleared S n x) (e : n ∣ m) : Cleared S m x := by
  obtain ⟨d,rfl⟩ := e
  unfold Cleared
  rw [mul_comm n, Nat.cast_mul, mul_assoc]
  exact S.mul_mem (natCast_mem _ _) h
theorem mul (hx : Cleared S n x) (hy : Cleared S m y) : Cleared S (n*m) (x*y) := by
  unfold Cleared
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact S.mul_mem hx hy
theorem mul_mem (hx : Cleared S n x) (hy : y ∈ S) : Cleared S n (x*y) := by
  simpa using hx.mul (one_iff.mpr hy)
theorem add (hx : Cleared S n x) (hy : Cleared S n y) : Cleared S n (x+y) := by
  unfold Cleared; rw [mul_add]; exact S.add_mem hx hy
theorem sub (hx : Cleared S n x) (hy : Cleared S n y) : Cleared S n (x-y) := by
  unfold Cleared; rw [mul_sub]; exact S.sub_mem hx hy
theorem sum {ι : Type*} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, Cleared S n (f i)) :
    Cleared S n (∑ i ∈ s, f i) := by
  unfold Cleared; rw [mul_sum]; exact S.sum_mem h
theorem absorb (h : Cleared S n (m * x)) : Cleared S (n*m) x := by
  unfold Cleared; rw [Nat.cast_mul, mul_assoc]; exact h
theorem mem_bot (h : Cleared (⊥ : Subring R) n x) : ∃ z : ℤ, n * x = z := by
  obtain ⟨z,hz⟩ := Subring.mem_bot.mp h
  exact ⟨z,hz.symm⟩
end Cleared
theorem choose_intCast_mem [BinomialRing R] (S : Subring R) (c : ℤ) (j : ℕ) :
    Ring.choose (c : R) j ∈ S := by
  change Ring.choose (Int.castRingHom R c) j ∈ S
  rw [← Ring.map_choose]
  exact intCast_mem S _
theorem choose_cleared' [BinomialRing R] (S : Subring R) {a : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (j : ℕ) : Cleared S (n ^ (2*j-1)) (Ring.choose a j) := by
  induction j using Nat.strong_induction_on generalizing a with
  | h j ih =>
  cases j with
  | zero =>
    rw [Ring.choose_zero_right]
    exact .of_mem (S.one_mem)
  | succ j =>
    have add (k : ℕ) : Cleared S (n ^ (2*j))
        (Ring.choose (a * k) (j+1) - k * Ring.choose a (j+1)) := by
      induction k with
      | zero =>
        rw [Nat.cast_zero, mul_zero, Ring.choose_zero_succ, zero_mul, sub_zero]
        exact .zero
      | succ k hk =>
        rw [Nat.cast_succ, mul_add, mul_one, Ring.add_choose_eq _ (.all ..),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          sum_range_succ, sum_range_succ']
        simp only [Nat.sub_self, tsub_zero, Ring.choose_zero_right, one_mul, mul_one]
        rw [add_mul, one_mul, add_right_comm _ (Ring.choose a (j+1)), add_sub_add_right_eq_sub,
          add_sub_assoc]
        refine Cleared.add (.sum fun i hi => ?_) hk
        rw [mem_range] at hi
        exact ((ih _ (by omega) (ha.mul_mem (natCast_mem _ _))).mul
          (ih _ (by omega) ha)).mono (by rw [← pow_add]; apply pow_dvd_pow; omega)
    obtain ⟨z,hz⟩ := ha.mem_bot
    specialize add n
    rw [mul_comm a, hz] at add
    have h := (Cleared.of_mem (choose_intCast_mem S z (j+1))).sub add
    rw [sub_sub_cancel] at h
    rw [show 2*(j+1)-1=2*j+1 by omega, pow_succ]
    exact h.absorb
theorem choose_cleared [BinomialRing R] (S : Subring R) {a : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (j : ℕ) : Cleared S (n ^ (2*j)) (Ring.choose a j) :=
  (choose_cleared' S ha j).mono (pow_dvd_pow _ (by omega))
theorem denom_succ_dvd (m k : ℕ) :
    denom m k * (m+1) ∣ denom (m+1) (k+1) := by
  have hz : m+1 ≠ 0 := Nat.succ_ne_zero m
  refine (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (denom.ne_zero _ _) hz) (denom.ne_zero _ _)).mp fun p hp => ?_
  have hcnt : ∑ b ∈ range (m+1), (if p^(b+1) ∣ m+1 then 1 else 0) = (m+1).factorization p := by
    have : {b ∈ range (m+1) | p^(b+1) ∣ m+1} = range ((m+1).factorization p) := by
      ext
      rw [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hz, mem_range]
      have := Nat.factorization_lt p hz
      omega
    rw [sum_boole, this, card_range, Nat.cast_id]
  rw [Nat.factorization_mul (denom.ne_zero _ _) hz, Finsupp.add_apply,
    denom.factorization _ (Nat.le_succ m) hp, denom.factorization _ le_rfl hp,
    ← hcnt, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [Nat.succ_div]
  split <;> omega
theorem succ_mul_choose [BinomialRing R] (r : R) (j : ℕ) :
    ((j+1:ℕ) : R) * Ring.choose r (j+1) = Ring.choose r j * (r-j) := by
  simpa using Ring.choose_smul_choose r (Nat.le_succ j)
theorem coeff_choose_sub_one [BinomialRing R] [BinomialRing R[X]] {S : Subring R} {b : R}
    (hb : b ∈ S) (j h : ℕ) :
    Cleared S (denom j h) ((Ring.choose (X * C b - 1) j).coeff h) := by
  induction j generalizing h with
  | zero =>
    rw [Ring.choose_zero_right, coeff_one]
    split
    · exact .of_mem S.one_mem
    · exact .zero
  | succ j ih =>
    set p := X * C b - 1
    have heq : (↑(j+1:ℕ) : R[X]) * (Ring.choose p (j+1) + Ring.choose p j) =
        Ring.choose p j * X * C b := by
      rw [mul_add, succ_mul_choose, Nat.cast_add, Nat.cast_one]
      unfold p
      ring
    rw [← map_natCast (C (R := R))] at heq
    replace heq := congrArg (fun q => Polynomial.coeff q h) heq
    rw [coeff_C_mul, coeff_add, coeff_mul_C] at heq
    suffices cur : Cleared S (denom (j+1) h)
        ((Ring.choose p (j+1)).coeff h + (Ring.choose p j).coeff h) by
      have := cur.sub ((ih h).mono (denom.dvd_mono (by omega) le_rfl))
      rwa [add_sub_cancel_right] at this
    cases h with
    | zero =>
      rw [← constantCoeff_apply, ← constantCoeff_apply, ← map_add,
        add_comm _ (Ring.choose p j), ← Ring.choose_succ_succ, Ring.map_choose]
      have : constantCoeff (p + 1) = 0 := by simp [p]
      rw [this, Ring.choose_zero_succ]
      exact .zero
    | succ h =>
      refine Cleared.mono (Cleared.absorb ?_) (denom_succ_dvd j h)
      rw [heq, coeff_mul_X]
      exact (ih h).mul_mem hb
theorem coeff_choose_cleared [BinomialRing R] [BinomialRing R[X]]
    {S : Subring R} {a b : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (hb : b ∈ S) (j h : ℕ) :
    Cleared S (n^(2*j) * denom j h) ((Ring.choose (C a + X * C b) j).coeff h) := by
  rw [show C a + X * C b = C (a+1) + (X * C b - 1) by rw [map_add, map_one]; ring,
    Ring.add_choose_eq _ (.all ..), finsetSum_coeff]
  refine Cleared.sum fun ij hij => ?_
  rw [← Ring.map_choose, coeff_C_mul]
  have := mem_antidiagonal.mp hij
  refine ((choose_cleared S (ha.add (.of_mem (one_mem _))) ij.1).mul
    (coeff_choose_sub_one hb ij.2 h)).mono ?_
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (denom.dvd_mono (by omega) le_rfl)
public def binDen (n j h : ℕ) : ℕ := n^(2*j) * denom j h
theorem binDen.pos {n : ℕ} (hn : 0 < n) (j h : ℕ) : 0 < binDen n j h :=
  mul_pos (pow_pos hn _) (denom.pos ..)
theorem binDen.mono {n j h j' h' : ℕ} (hj : j ≤ j') (hh : h ≤ h') :
    binDen n j h ∣ binDen n j' h' :=
  mul_dvd_mul (pow_dvd_pow _ (by omega)) (denom.dvd_mono hj hh)
public def ClearsJet (S : Subring R) (r d : ℕ) (p : R[X]) : Prop :=
  ∀ h, h < r → Cleared S d (p.coeff h)
namespace ClearsJet
variable {S : Subring R} {p q : R[X]} {r d e : ℕ}
theorem mono (hp : ClearsJet S r d p) (h : d ∣ e) :
    ClearsJet S r e p :=
  fun i hi => (hp i hi).mono h
theorem mul (hp : ClearsJet S r d p) (hq : ClearsJet S r e q) :
    ClearsJet S r (d*e) (p*q) := by
  intro h hh
  rw [coeff_mul]
  refine Cleared.sum fun ij hij => ?_
  have := mem_antidiagonal.mp hij
  exact (hp _ (by omega)).mul (hq _ (by omega))
theorem sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (h : ∀ i ∈ s, ClearsJet S r d (f i)) :
    ClearsJet S r d (∑ i ∈ s, f i) := by
  intro j hj
  rw [finsetSum_coeff]
  exact Cleared.sum fun i hi => h i hi j hj
theorem C_mul {x : R} (hx : Cleared S d x) (hp : ClearsJet S r e p) :
    ClearsJet S r (d*e) (C x * p) := by
  intro h hh
  rw [coeff_C_mul]
  exact hx.mul (hp h hh)
theorem C_mul_mem {x : R} (hx : x ∈ S) (hp : ClearsJet S r e p) :
    ClearsJet S r e (C x * p) := by
  simpa only [one_mul] using hp.C_mul (Cleared.one_iff.mpr hx)
theorem choose [BinomialRing R] [BinomialRing R[X]]
    {a b : R} {n m j : ℕ} (ha : Cleared ⊥ n a) (hb : b ∈ S) (hj : j ≤ m) :
    ClearsJet S r (binDen n m r) (Ring.choose (C a + X * C b) j) :=
  fun h hh => (coeff_choose_cleared ha hb j h).mono (binDen.mono hj hh.le)
end ClearsJet
variable {m : ℕ}
section
variable [BinomialRing R]
public noncomputable def cardinal (i : Fin m) (x : R) : R :=
  Ring.choose x i * Ring.choose ((↑(m-1 : ℕ) : R) - x) (m-1-i)
theorem map_cardinal {R' F : Type*} [CommRing R'] [BinomialRing R']
    [FunLike F R R'] [RingHomClass F R R']
    (f : F) (i : Fin m) (x : R) : f (cardinal i x) = cardinal i (f x) := by
  rw [cardinal, cardinal, map_mul, Ring.map_choose, Ring.map_choose, map_sub, map_natCast]
theorem cardinal_fin (i j : Fin m) :
    cardinal i (j.val : R) = if i = j then (1 : R) else 0 := by
  rw [cardinal, ← Nat.cast_sub (by omega), Ring.choose_natCast, Ring.choose_natCast]
  split
  next h => simp [h]
  next h =>
    obtain lt|lt := lt_or_gt_of_ne h
    · rw [Nat.choose_eq_zero_of_lt (show m-1-j < m-1-i by omega), Nat.cast_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (show j.val < i.val by omega), Nat.cast_zero, zero_mul]
variable [BinomialRing R[X]]
theorem ClearsJet.cardinal {S : Subring R} {a b : R} {n r : ℕ}
    (ha : Cleared ⊥ n a) (hb : b ∈ S) (i : Fin m) :
    ClearsJet S r (binDen n m r ^ 2) (cardinal i (C a + X * C b)) := by
  rw [sq, Torus.cardinal,
    show ↑(m-1 : ℕ) - (C a + X * C b) =
      C (↑(m-1 : ℕ) - a) + X * C (-b) by simp only [map_sub, map_natCast, map_neg]; ring]
  exact (ClearsJet.choose ha hb i.isLt.le).mul (.choose
    ((Cleared.of_mem (natCast_mem _ _)).sub ha) (S.neg_mem hb) (by omega))
end
noncomputable section
public def interp (p : Fin m → K) : K[X] :=
  ∑ i, C (p i) * cardinal i X
theorem eval_cardinal (i : Fin m) (x : K) (p : K[X]) :
    (cardinal i p).eval x = cardinal i (p.eval x) :=
  map_cardinal (evalRingHom x) i p
theorem comp_cardinal (i : Fin m) (p q : K[X]) :
    (cardinal i p).comp q = cardinal i (p.comp q) :=
  map_cardinal (compRingHom q) i p
variable {L : Type*} [Field L] [CharZero L]
theorem polyMap_cardinal (i : Fin m) (p : K[X]) (f : K →+* L) :
    (cardinal i p).map f = cardinal i (p.map f) :=
  map_cardinal (mapRingHom f) i p
theorem interp_eval (p : Fin m → K) (x : K) :
    (interp p).eval x = ∑ i, p i * cardinal i x := by
  simp only [interp, eval_finsetSum, eval_mul, eval_C, eval_cardinal, eval_X]
theorem interp_comp (p : Fin m → K) (q : K[X]) :
    (interp p).comp q = ∑ i, C (p i) * cardinal i q := by
  simp only [interp, Polynomial.sum_comp, mul_comp, C_comp, comp_cardinal, X_comp]
theorem interp_map (p : Fin m → K) (f : K →+* L) :
    (interp p).map f = interp (fun i => f (p i)) := by
  simp only [interp, Polynomial.map_sum, Polynomial.map_mul, map_C, polyMap_cardinal, map_X]
theorem interp_eval_fin (p : Fin m → K) (i : Fin m) :
    (interp p).eval (i.val : K) = p i := by
  simp [interp_eval, cardinal_fin]
theorem natDegree_choose {q : K[X]} (hq : q.natDegree ≤ 1) (j : ℕ) :
    (Ring.choose q j).natDegree ≤ j := by
  induction j with
  | zero => rw [Ring.choose_zero_right, natDegree_one]
  | succ j ih =>
    have hu : IsUnit (↑(j+1:ℕ) : K) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    rw [← natDegree_C_mul_of_isUnit hu, map_natCast, succ_mul_choose]
    exact natDegree_mul_le.trans (Nat.add_le_add ih
      ((natDegree_sub_le ..).trans (max_le hq (by simp))))
theorem natDegree_cardinal (i : Fin m) {q : K[X]} (hq : q.natDegree ≤ 1) :
    (cardinal i q).natDegree ≤ m-1 :=
  natDegree_mul_le.trans ((Nat.add_le_add (natDegree_choose hq _)
    (natDegree_choose ((natDegree_sub_le ..).trans (max_le (by simp) hq)) _)).trans (by omega))
theorem natDegree_interp (hm : 0 < m) (p : Fin m → K) :
    (interp p).natDegree < m := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_C_mul_le ..).trans (natDegree_cardinal i (le_of_eq natDegree_X)))) ?_
  omega
theorem interp_eq {q : K[X]} (hq : q.natDegree < m) :
    interp (fun i : Fin m => q.eval (i.val : K)) = q := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin m => (i.val : K))
    (fun i j h => Fin.ext (Nat.cast_injective h))
    (fun i => interp_eval_fin ..) ?_
  rw [Fintype.card_fin]
  exact max_lt (natDegree_interp (by omega) _) hq
theorem cardinal_add (i : Fin m) (x y : K) :
    cardinal i (x+y) = ∑ j : Fin m, cardinal i (x+j.val) * cardinal j y := by
  have := i.isLt
  have deg : (cardinal i (C x + X)).natDegree < m :=
    (natDegree_cardinal i ((natDegree_add_le ..).trans (by simp))).trans_lt (by omega)
  simpa only [interp_eval, eval_cardinal, eval_add, eval_C, eval_X] using
    congrArg (eval y) (interp_eq deg).symm
theorem ClearsJet.interp {S : Subring K} {p : Fin m → K} (hp : ∀ i, p i ∈ S)
    {a b : K} {n r : ℕ} (ha : Cleared ⊥ n a) (hb : b ∈ S) :
    ClearsJet S r (binDen n m r ^ 2) ((interp p).comp (C a + X * C b)) := by
  rw [interp_comp]
  exact .sum fun i _ => ClearsJet.C_mul_mem (hp i) (.cardinal ha hb i)
end
theorem norm_choose (x : ℂ) (j : ℕ) :
    ‖Ring.choose x j‖ ≤ Real.exp (‖x‖ + j) := by
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) j)
  rw [le_div_iff₀' (by positivity)]
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (↑(j+1:ℕ) : ℝ) * ‖Ring.choose x (j+1)‖ =
        ‖Ring.choose x j‖ * ‖x-j‖ := by
      rw [← Complex.norm_natCast, ← norm_mul, succ_mul_choose, norm_mul]
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ (j.factorial : ℝ), mul_assoc, h,
      ← mul_assoc, pow_succ]
    have hx : ‖x-j‖ ≤ ‖x‖ + j := by simpa using norm_sub_le x (j:ℂ)
    exact (mul_le_mul ih hx (by positivity) (by positivity)).trans (by gcongr <;> omega)
theorem norm_cardinal (i : Fin m) (x : ℂ) :
    ‖cardinal i x‖ ≤ Real.exp (2 * (‖x‖ + m)) := by
  rw [cardinal, norm_mul]
  refine (mul_le_mul (norm_choose ..) (norm_choose ..) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := norm_sub_le (↑(m-1 : ℕ) : ℂ) x
  rw [Complex.norm_natCast] at h
  rw [Nat.cast_sub (show i.val ≤ m-1 by omega)]
  have : (↑(m-1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le ..
  linarith
theorem norm_interp_eval {p : Fin m → ℂ} {a : ℝ} (h : ∀ i, ‖p i‖ ≤ Real.exp a)
    (x : ℂ) :
    ‖(interp p).eval x‖ ≤ Real.exp (m + (a + 2 * (‖x‖ + m))) := by
  rw [interp_eval, Real.exp_add, Real.exp_add]
  refine (norm_sum_le_of_le _ (fun i _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i) (norm_cardinal ..) (by positivity) (by positivity)))).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (by linarith)) (by positivity)
theorem binDen.log_le {n : ℕ} (hn : 0 < n) (j h : ℕ) :
    Real.log (binDen n j h) ≤ 2 * j * Real.log n + 7 * j * (1 + Real.log h) := by
  rw [binDen, Nat.cast_mul, Real.log_mul (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero _ _)), Nat.cast_pow,
    Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact denom.log_bound ..
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Flow ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
open Finset Polynomial
public structure Flow (Z : Type) [Fintype Z] [DecidableEq Z] where
  step {R : Type} [CommRing R] : R → Matrix Z Z R
  map_step {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    (step x).map f = step (f x)
  step_zero {R : Type} [CommRing R] : step (0 : R) = 1
  step_add {R : Type} [CommRing R] (x y : R) : step (x+y) = step x * step y
namespace Flow
variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)
variable {R S : Type} [CommRing R] [CommRing S]
theorem map_apply (f : R →+* S) (x : R) (i j : Z) :
    f (F.step x i j) = F.step (f x) i j :=
  congrArg (fun A => A i j) (F.map_step f x)
public def gen (R : Type) [CommRing R] : Matrix Z Z R :=
  .of fun i j => (F.step (X : R[X]) i j).coeff 1
theorem map_gen (f : R →+* S) :
    (F.gen R).map f = F.gen S := by
  ext i j
  simp only [gen, Matrix.map_apply, Matrix.of_apply, ← Polynomial.coeff_map]
  have h := F.map_apply (mapRingHom f) X i j
  simp only [coe_mapRingHom, map_X] at h
  rw [h]
theorem eval_step (x : R) (i j : Z) :
    (F.step (X : R[X]) i j).eval x = F.step x i j := by
  have h := F.map_apply (evalRingHom x) X i j
  simpa using h
theorem gen_power_mem (A : Subring R) (h : ℕ) (i j : Z) :
    (F.gen R ^ h) i j ∈ A := by
  rw [← F.map_gen A.subtype, ← Matrix.map_pow _ _ _, Matrix.map_apply]
  exact Subtype.property _
theorem derivative_step [IsDomain R] [Infinite R] (i j : Z) :
    derivative (F.step (X : R[X]) i j) =
      ∑ k, C (F.gen R i k) * F.step X k j := by
  refine Polynomial.funext fun x => ?_
  have h : taylor x (F.step X i j) = F.step (taylor x X) i j :=
    F.map_apply (taylorAlgHom x).toRingHom X i j
  rw [← taylor_coeff_one, h, taylor_X, step_add, ← F.map_step C x,
    Matrix.mul_apply, finsetSum_coeff, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.map_apply, coeff_mul_C, eval_mul, eval_C, eval_step]
  rfl
theorem gen_pow [IsDomain R] [Infinite R] (i j : Z) (h : ℕ) :
    (F.gen R ^ h) i j =
      (h.factorial : R) * (F.step (X : R[X]) i j).coeff h := by
  induction h generalizing i with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, coeff_zero_eq_eval_zero,
      eval_step, step_zero]
  | succ h ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have heq := coeff_derivative (F.step (X : R[X]) i j) h
    rw [derivative_step, finsetSum_coeff] at heq
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm _ (h.factorial : R), mul_assoc, mul_comm _ ((F.step X i j).coeff _),
      ← heq, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [coeff_C_mul, mul_left_comm]
theorem gen_pow_card :
    F.gen ℤ ^ Fintype.card Z = 0 := by
  have hnil : IsNilpotent (F.gen ℤ) := by
    refine ⟨univ.sup (fun ij : Z × Z =>
      (F.step (X : ℤ[X]) ij.1 ij.2).natDegree) + 1, ?_⟩
    ext i j
    rw [gen_pow, coeff_eq_zero_of_natDegree_lt, mul_zero, Matrix.zero_apply]
    refine Nat.lt_succ_of_le ?_
    exact le_sup (f := fun ij : Z × Z => (F.step (X : ℤ[X]) ij.1 ij.2).natDegree)
      (mem_univ (i,j))
  have cp : (F.gen ℤ).charpoly = X ^ Fintype.card Z :=
    sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
  have h := Matrix.aeval_self_charpoly (F.gen ℤ)
  rwa [cp, map_pow, aeval_X] at h
theorem gen_pow_of_card_le (R : Type) [CommRing R] {h : ℕ} (hle : Fintype.card Z ≤ h) :
    F.gen R ^ h = 0 := by
  refine pow_eq_zero_of_le hle ?_
  rw [← F.map_gen (Int.castRingHom R), ← Matrix.map_pow, gen_pow_card]
  simp
public def jet : R[X] →ₐ[R] Matrix Z Z R := aeval (F.gen R)
theorem jet_eq_sum (p : R[X]) :
    F.jet p = ∑ h ∈ range (Fintype.card Z), p.coeff h • F.gen R ^ h := by
  rw [jet, aeval_eq_sum_range' (n := Fintype.card Z + p.natDegree + 1) (by omega)]
  refine (sum_subset (range_mono (by omega)) (fun h hh hn => ?_)).symm
  rw [F.gen_pow_of_card_le R (not_lt.mp (mt mem_range.mpr hn)), smul_zero]
theorem jet_apply (p : R[X]) (i j : Z) :
    F.jet p i j = ∑ h ∈ range (Fintype.card Z), p.coeff h * (F.gen R ^ h) i j := by
  rw [jet_eq_sum, Matrix.sum_apply]
  rfl
theorem jet_mem (A : Subring R) {p : R[X]} (h : ∀ h < Fintype.card Z, p.coeff h ∈ A)
    (i j : Z) : F.jet p i j ∈ A := by
  rw [jet_apply]
  exact A.sum_mem fun h₀ h₁ => A.mul_mem (h _ (mem_range.mp h₁)) (F.gen_power_mem ..)
theorem map_jet (f : R →+* S) (p : R[X]) :
    (F.jet p).map f = F.jet (p.map f) := by
  ext i j
  rw [Matrix.map_apply, jet_apply, jet_apply, _root_.map_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [coeff_map, _root_.map_mul, ← F.map_gen f, ← Matrix.map_pow, Matrix.map_apply]
theorem jet_congr {p q : R[X]} (h : ∀ h < Fintype.card Z, p.coeff h = q.coeff h) :
    F.jet p = F.jet q := by
  rw [jet_eq_sum, jet_eq_sum]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem jet_C_mul (x : R) (p : R[X]) :
    F.jet (C x * p) = x • F.jet p := by
  rw [← smul_eq_C_mul, map_smul]
theorem commute_gen [IsDomain R] [Infinite R] {T : Matrix Z Z R}
    (h : ∀ x, Commute T (F.step x)) : Commute T (F.gen R) := by
  ext i j
  have eq : ∑ k, C (T i k) * F.step X k j = ∑ k, F.step X i k * C (T k j) := by
    refine Polynomial.funext fun x => ?_
    simp only [eval_finsetSum, eval_mul, eval_C, eval_step]
    exact congrArg (fun A => A i j) (h x)
  replace eq := congrArg (fun p => Polynomial.coeff p 1) eq
  simp only [finsetSum_coeff, coeff_C_mul, coeff_mul_C] at eq
  exact eq
theorem commute_jet [IsDomain R] [Infinite R] {T : Matrix Z Z R}
    (h : ∀ x, Commute T (F.step x)) (p : R[X]) : Commute T (F.jet p) := by
  rw [jet_eq_sum]
  exact Commute.sum_right _ _ _ fun i _ => ((F.commute_gen h).pow_right i).smul_right _
variable {K : Type} [Field K] [CharZero K]
theorem jet_exp {p : K[X]} {x : K}
    (hp : ∀ h < Fintype.card Z, p.coeff h = x ^ h / h.factorial) :
    F.jet p = F.step x := by
  ext i j
  rw [jet_apply, ← eval_step]
  set q := F.step (X : K[X]) i j
  rw [eval_eq_sum_range' (n := Fintype.card Z + q.natDegree + 1) (by omega)]
  have hf (h : ℕ) : (h.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  trans ∑ h ∈ range (Fintype.card Z), q.coeff h * x ^ h
  · refine sum_congr rfl fun h hh => ?_
    rw [hp h (mem_range.mp hh), gen_pow, ← mul_assoc, div_mul_cancel₀ _ (hf h), mul_comm]
  · refine sum_subset (range_mono (by omega)) (fun h _ hn => ?_)
    have hh := F.gen_pow (R := K) i j h
    rw [gen_pow_of_card_le _ _ (not_lt.mp (mt mem_range.mpr hn)), Matrix.zero_apply] at hh
    have : q.coeff h = 0 := (mul_eq_zero.mp hh.symm).resolve_left (hf h)
    rw [this, zero_mul]
end Flow
public def pref {R : Type*} [Semiring R] (t : ℕ) (a : ℕ → R) : R[X] :=
  ∑ h ∈ range t, monomial h (a h)
theorem coeff_pref {R : Type*} [Semiring R] {t h : ℕ} (a : ℕ → R) (hh : h < t) :
    (pref t a).coeff h = a h := by
  simp [pref, finsetSum_coeff, coeff_monomial, hh]
theorem natDegree_pref {R : Type*} [Semiring R] {t : ℕ} (a : ℕ → R) (ht : 0 < t) :
    (pref t a).natDegree < t := by
  have : (pref t a).natDegree ≤ t-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun h hh =>
      (natDegree_monomial_le ..).trans (by rw [mem_range] at hh; omega))
  omega
theorem eval_pref {R : Type*} [Semiring R] (t : ℕ) (a : ℕ → R) (x : R) :
    (pref t a).eval x = ∑ h ∈ range t, a h * x^h := by
  simp [pref, eval_finsetSum]
public def expPoly {K : Type*} [Field K] (t : ℕ) (x : K) : K[X] :=
  pref t (fun h => x ^ h / h.factorial)
public def taylorPoly (t : ℕ) (f : ℂ → ℂ) (x : ℂ) : ℂ[X] :=
  pref t (fun h => iteratedDeriv h f x / h.factorial)
theorem coeff_taylorPoly {t h : ℕ} (f : ℂ → ℂ) (x : ℂ) (hh : h < t) :
    (taylorPoly t f x).coeff h = iteratedDeriv h f x / h.factorial :=
  coeff_pref _ hh
theorem iteratedDeriv_wave (h : ℕ) (a x : ℂ) :
    iteratedDeriv h (fun z => Complex.exp (a*z)) x = a ^ h * Complex.exp (a*x) := by
  have he : iteratedDeriv h Complex.exp = Complex.exp := by
    induction h with
    | zero => simp
    | succ h ih => rwa [iteratedDeriv_succ', Complex.deriv_exp]
  rw [iteratedDeriv_comp_const_mul Complex.contDiff_exp, he]
theorem taylorPoly_wave_zero (t : ℕ) (a : ℂ) :
    taylorPoly t (fun z => Complex.exp (a*z)) 0 = expPoly t a := by
  simp only [taylorPoly, iteratedDeriv_wave, mul_zero, Complex.exp_zero, mul_one, expPoly]
public def entire : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  add_mem' hf hg := Differentiable.add hf hg
  mul_mem' hf hg := Differentiable.mul hf hg
  algebraMap_mem' _ := differentiable_const _
public abbrev Entire := ↥entire
public def ev (x : ℂ) : Entire →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ _ x).comp entire.val
namespace Entire
theorem ext {f g : Entire} (h : ∀ x, ev x f = ev x g) : f = g :=
  Subtype.ext (funext h)
theorem diff (f : Entire) : Differentiable ℂ (fun x => ev x f) := f.property
public def z : Entire := ⟨id, differentiable_id⟩
@[simp] theorem ev_z (x : ℂ) : ev x z = x := rfl
public def poly : ℂ[X] →ₐ[ℂ] Entire := aeval z
@[simp] theorem ev_poly (x : ℂ) (p : ℂ[X]) : ev x (poly p) = p.eval x := by
  rw [poly, ← aeval_algHom_apply, ev_z]
  rfl
public def shift (a : ℂ) : Entire →ₐ[ℂ] Entire where
  toFun f := ⟨fun x => ev (x+a) f, (diff f).comp (differentiable_id.add_const a)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
@[simp] theorem ev_shift (x a : ℂ) (f : Entire) : ev x (shift a f) = ev (x+a) f := rfl
end Entire
public def wave (a : ℂ) : Entire :=
  ⟨fun x => Complex.exp (a*x), by
    show Differentiable ℂ _
    fun_prop⟩
@[simp] theorem ev_wave (x a : ℂ) : ev x (wave a) = Complex.exp (a*x) := rfl
theorem wave_add (a b : ℂ) : wave (a+b) = wave a * wave b := by
  refine Entire.ext fun x => ?_
  rw [ev_wave, add_mul, Complex.exp_add, _root_.map_mul, ev_wave, ev_wave]
theorem coeff_taylorPoly_mul {t h : ℕ} (f g : ℂ → ℂ) (x : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hh : h < t) :
    (taylorPoly t (f*g) x).coeff h =
      (taylorPoly t f x * taylorPoly t g x).coeff h := by
  rw [coeff_taylorPoly _ _ hh, iteratedDeriv_mul hf.contDiff.contDiffAt hg.contDiff.contDiffAt,
    Finset.sum_div, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  simp only
  rw [Nat.cast_choose _ (by omega), coeff_taylorPoly _ _ (by omega),
    coeff_taylorPoly _ _ (by omega)]
  have : (↑h.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.factorial_ne_zero
  field_simp
namespace Flow
variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)
theorem jet_const (x a : ℂ) :
    F.jet (taylorPoly (Fintype.card Z) (fun _ => a) x) =
      algebraMap ℂ (Matrix Z Z ℂ) a := by
  rw [← F.jet.commutes]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh, iteratedDeriv_const, algebraMap_eq, coeff_C]
  split
  next he => simp [he]
  next => simp
public def eval (x : ℂ) : Entire →ₐ[ℂ] Matrix Z Z ℂ where
  toFun f := F.jet (taylorPoly (Fintype.card Z) (fun y => ev y f) x)
  map_one' := (F.jet_const x 1).trans (_root_.map_one _)
  map_zero' := (F.jet_const x 0).trans (_root_.map_zero _)
  commutes' := F.jet_const x
  map_mul' f g := by
    rw [← _root_.map_mul]
    exact F.jet_congr fun _ hh =>
      coeff_taylorPoly_mul _ _ x (Entire.diff f) (Entire.diff g) hh
  map_add' f g := by
    rw [← _root_.map_add]
    refine F.jet_congr fun h hh => ?_
    rw [coeff_add, coeff_taylorPoly _ _ hh, coeff_taylorPoly _ _ hh, coeff_taylorPoly _ _ hh,
      ← add_div, ← iteratedDeriv_add (Entire.diff f).contDiff.contDiffAt
        (Entire.diff g).contDiff.contDiffAt]
    rfl
theorem eval_eq (x : ℂ) (f : Entire) :
    F.eval x f = F.jet (taylorPoly (Fintype.card Z) (fun y => ev y f) x) := rfl
theorem eval_z (x : ℂ) : F.eval x Entire.z = F.jet (X + C x) := by
  rw [eval_eq]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh]
  change iteratedDeriv h id x / _ = _
  rw [iteratedDeriv_id, coeff_add, coeff_X, coeff_C]
  match h with
  | 0 | 1 => simp
  | _ + 2 => simp
theorem eval_poly (x : ℂ) (p : ℂ[X]) :
    F.eval x (Entire.poly p) = F.jet (p.comp (X + C x)) := by
  rw [Entire.poly, ← aeval_algHom_apply, eval_z, aeval_algHom_apply]
  rfl
theorem jet_expPoly {K : Type} [Field K] [CharZero K] {t : ℕ}
    (ht : Fintype.card Z ≤ t) (a : K) : F.jet (expPoly t a) = F.step a :=
  F.jet_exp fun _ hh => coeff_pref _ (hh.trans_le ht)
theorem eval_wave (x a : ℂ) :
    F.eval x (wave a) = Complex.exp (a*x) • F.step a := by
  rw [eval_eq, ← F.jet_expPoly le_rfl, ← jet_C_mul]
  refine F.jet_congr fun h hh => ?_
  rw [coeff_taylorPoly _ _ hh, coeff_C_mul, expPoly, coeff_pref _ hh]
  simp only [ev_wave, iteratedDeriv_wave]
  ring
public def evalCost : ℝ :=
  1 + ∑ h ∈ range (Fintype.card Z), ∑ i, ∑ j, ‖(F.gen ℂ ^ h) i j‖
theorem evalCost_ge : 1 ≤ F.evalCost := by
  rw [evalCost]
  exact le_add_of_nonneg_right (by positivity)
theorem norm_eval_le {x : ℂ} (hx : ‖x‖ ≤ 1) {f : Entire} {b : ℝ}
    (hf : ∀ y, ‖y‖ ≤ 2 → ‖ev y f‖ ≤ b) (i j : Z) :
    ‖F.eval x f i j‖ ≤ b * F.evalCost := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hf 0 (by simp))
  have hs : ∀ y ∈ Metric.sphere x 1, ‖ev y f‖ ≤ b := by
    intro y hy
    apply hf
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    simpa using (norm_add_le (y-x) x).trans (show _ ≤ 2 by linarith)
  rw [eval_eq, jet_apply, evalCost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hb)
  rw [mul_sum]
  refine norm_sum_le_of_le _ (fun h hh => ?_)
  rw [coeff_taylorPoly _ _ (mem_range.mp hh), norm_mul, norm_div, Complex.norm_natCast]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) hb
  · rw [div_le_iff₀' (by positivity)]
    simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le h one_pos
      (Entire.diff f).diffContOnCl hs
  · trans ∑ j, ‖(F.gen ℂ ^ h) i j‖
    · exact single_le_sum (f := fun j => ‖(F.gen ℂ ^ h) i j‖) (by intros; positivity)
        (mem_univ j)
    · exact single_le_sum (f := fun i => ∑ j, ‖(F.gen ℂ ^ h) i j‖) (by intros; positivity)
        (mem_univ i)
end Flow
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel
open Finset Polynomial
variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
variable {n m : ℕ}
public def layer (α : K) (Q : K[X]) (i k j : Fin m) : K[X] :=
  C (α⁻¹ ^ j.val) * (cardinal i ((X : K[X])+j.val) * cardinal j (-(X : K[X])+k.val) *
    Q.comp ((X : K[X])+j.val))
public def datum (m : ℕ) (α : K) (Q : K[X]) : Matrix (Fin m) (Fin m) K[X] :=
  .of fun i k => ∑ j, layer α Q i k j
public def coord (a : Fin n) : K := (a.val : K) / n
public def shift (a : Fin n) : K[X] := X + C (coord a)
public def weight (y : K) (a : Fin n) : K := y⁻¹ ^ a.val / n
public def term (α : K) (Q : K[X]) (y : K) (i k : Fin m) (a : Fin n) (j : Fin m) : K[X] :=
  C (weight y a) * (layer α Q i k j).comp (shift a)
variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)
public def block (n : ℕ) (α : K) (Q : K[X]) (y : K) (i k : Fin m) : Matrix Z Z K :=
  ∑ a : Fin n, ∑ j, F.jet (term α Q y i k a j)
theorem block_datum (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    block F n α Q y i k =
      ∑ a : Fin n, weight y a • F.jet ((datum m α Q i k).comp (shift a)) := by
  unfold datum block
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.of_apply, Polynomial.sum_comp, _root_.map_sum, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => F.jet_C_mul ..
theorem term_map (f : K →+* L) (α : K) (Q : K[X]) (y : K) (i k : Fin m) (a : Fin n)
    (j : Fin m) :
    (term α Q y i k a j).map f = term (f α) (Q.map f) (f y) i k a j := by
  simp only [term, layer, shift, coord, weight, Polynomial.map_mul, map_comp, polyMap_cardinal,
    Polynomial.map_add, Polynomial.map_neg, Polynomial.map_natCast, map_X, map_C, map_div₀,
    _root_.map_pow, Polynomial.map_pow, map_inv₀, _root_.map_natCast]
theorem block_map (f : K →+* L) (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    (block F n α Q y i k).map f = block F n (f α) (Q.map f) (f y) i k := by
  ext z z'
  simp only [Matrix.map_apply, block, Matrix.sum_apply, _root_.map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  rw [← term_map, ← F.map_jet, Matrix.map_apply]
theorem block_commute {T : Matrix Z Z K} (h : ∀ x, Commute T (F.step x))
    (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    Commute T (block F n α Q y i k) :=
  Commute.sum_right _ _ _ fun _ _ =>
    Commute.sum_right _ _ _ fun _ _ => F.commute_jet h _
theorem term_poly_mul (α : K) (P Q : K[X]) (y : K) (i k : Fin m) (a : Fin n) (j : Fin m) :
    term α (P * Q) y i k a j =
      P.comp ((shift a : K[X]) + j.val) * term α Q y i k a j := by
  simp only [term, layer, mul_comp, comp_assoc, add_comp, X_comp, natCast_comp]
  ring
theorem term_C_mul (α c : K) (Q : K[X]) (y : K) (i k : Fin m) (a : Fin n) (j : Fin m) :
    term α (C c * Q) y i k a j = C c * term α Q y i k a j := by
  rw [term_poly_mul, C_comp]
theorem block_C_mul (α c : K) (Q : K[X]) (y : K) (i k : Fin m) :
    block F n α (C c * Q) y i k = c • block F n α Q y i k := by
  simp only [block, term_C_mul, Flow.jet_C_mul, Finset.smul_sum]
theorem block_sum {ι : Type*} (s : Finset ι) (α : K) (Q : ι → K[X]) (y : K) (i k : Fin m) :
    block F n α (∑ l ∈ s, Q l) y i k = ∑ l ∈ s, block F n α (Q l) y i k := by
  unfold block
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := s)]
  simp only [term, layer, Polynomial.sum_comp, mul_sum, _root_.map_sum]
variable {t : ℕ}
public def param (s : ℕ) (p : Fin t → K) : K[X] :=
  C (s : K) * interp p
theorem param_map (s : ℕ) (p : Fin t → K) (f : K →+* L) :
    (param s p).map f = param s (fun j => f (p j)) := by
  rw [param, Polynomial.map_mul, map_C, interp_map, param, _root_.map_natCast]
theorem natDegree_param (s : ℕ) (ht : 0 < t) (p : Fin t → K) :
    (param s p).natDegree < t :=
  (natDegree_C_mul_le ..).trans_lt (natDegree_interp ht p)
theorem exists_param {s : ℕ} (hs : 0 < s) {Q : K[X]} (hQ : Q.natDegree < t) :
    ∃ p : Fin t → K, param s p = Q := by
  let P := C (s : K)⁻¹ * Q
  refine ⟨fun i => P.eval (i.val : K), ?_⟩
  rw [param, interp_eq ((natDegree_C_mul_le ..).trans_lt hQ), ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hs.ne'), C_1, one_mul]
public def basis (s : ℕ) (l : Fin t) : K[X] :=
  C (s : K) * cardinal l X
theorem basis_map (s : ℕ) (l : Fin t) (f : K →+* L) :
    (basis s l).map f = basis s l := by
  rw [basis, Polynomial.map_mul, map_C, _root_.map_natCast, polyMap_cardinal,
    map_X, basis]
theorem block_param (s : ℕ) (α : K) (p : Fin t → K) (y : K) (i k : Fin m) :
    block F n α (param s p) y i k =
      ∑ l, p l • block F n α (basis s l) y i k := by
  have h : param s p = ∑ l, C (p l) * basis s l := by
    rw [param, interp, mul_sum]
    exact sum_congr rfl fun l _ => mul_left_comm _ _ _
  rw [h, block_sum]
  exact sum_congr rfl fun l _ => block_C_mul ..
public def symbolic {ι : Type} (n s : ℕ) (α : K) (v : Fin t → ι) (y : K) (i k : Fin m) :
    Matrix Z Z (MvPolynomial ι K) :=
  .of fun z z' =>
    ∑ l : Fin t, MvPolynomial.X (v l) *
      MvPolynomial.C (block F n α (basis s l) y i k z z')
theorem eval_symbolic {ι : Type} (s : ℕ) (α : K) (v : Fin t → ι)
    (f : K →+* L) (u : ι → L) (y : K) (i k : Fin m) :
    (symbolic F n s α v y i k).map (MvPolynomial.eval₂Hom f u) =
      block F n (f α) (param s (u ∘ v)) (f y) i k := by
  ext z z'
  rw [block_param, Matrix.map_apply, symbolic, Matrix.of_apply, Matrix.sum_apply, _root_.map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [_root_.map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    ← basis_map _ _ f, ← block_map]
  rfl
public def scale (n m t r d : ℕ) : ℕ :=
  (n*d) * (d^m * (binDen n m r^2 * binDen n m r^2 * binDen n t r^2))
theorem scale_pos {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (m t r : ℕ) :
    0 < scale n m t r d := by
  unfold scale
  have := binDen.pos hn m r
  have := binDen.pos hn t r
  positivity
variable {d : ℕ} {S : Subring K}
theorem coord_cleared (a : Fin n) :
    Cleared ⊥ n (coord (K := K) a) := by
  have := a.isLt
  rw [Cleared, coord, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact natCast_mem _ _
theorem weight_cleared (a : Fin n) {y : K}
    (hy : Cleared S d (y⁻¹ ^ a.val)) :
    Cleared S (n*d) (weight y a) := by
  have := a.isLt
  rw [Cleared, weight, Nat.cast_mul, mul_comm (n : K), mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact hy
theorem term_clearsJet {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (a : Fin n) (hy : Cleared S d (y⁻¹ ^ a.val))
    (i k j : Fin m) (r : ℕ) :
    ClearsJet S r (scale n m t r d) (term α (interp p) y i k a j) := by
  have e₁ : shift a + (j.val : K[X]) =
      C (coord a + (j.val : K)) + X * C 1 := by
    simp only [shift, _root_.map_add, _root_.map_natCast, _root_.map_one]; ring
  have e₂ : -shift a + (k.val : K[X]) =
      C ((k.val : K) - coord a) + X * C (-1) := by
    simp only [shift, _root_.map_sub, _root_.map_natCast, _root_.map_neg, _root_.map_one]; ring
  have h₁ : Cleared ⊥ n (coord a + (j.val : K)) :=
    (coord_cleared a).add (.of_mem (natCast_mem _ _))
  have h₂ : Cleared ⊥ n ((k.val : K) - coord a) :=
    (Cleared.of_mem (natCast_mem _ _)).sub (coord_cleared a)
  have hpow : Cleared S (d^m) (α⁻¹ ^ j.val) := by
    refine Cleared.mono ?_ (pow_dvd_pow d j.isLt.le)
    rw [Cleared, Nat.cast_pow, ← mul_pow]
    exact S.pow_mem hα _
  refine ClearsJet.C_mul (weight_cleared a hy) ?_
  simp only [layer, mul_comp, C_comp, comp_assoc, comp_cardinal, add_comp, neg_comp,
    X_comp, natCast_comp, e₁, e₂]
  exact ClearsJet.C_mul hpow (((ClearsJet.cardinal h₁ S.one_mem i).mul
    (.cardinal h₂ (S.neg_mem S.one_mem) j)).mul (.interp hp h₁ S.one_mem))
omit [CharZero K] in
theorem y_cleared (a : Fin n)
    (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α) :
    Cleared S d (y⁻¹ ^ a.val) := by
  have := a.isLt
  refine hpow _ (by omega) ?_
  rw [mul_pow, pow_right_comm, inv_pow, hy]
  have he : (d : K)^n = (d : K)^(n-a.val) * (d : K)^a.val := by
    rw [← pow_add, Nat.sub_add_cancel a.isLt.le]
  rw [he, mul_assoc, ← mul_pow]
  exact S.mul_mem (S.pow_mem (natCast_mem _ _) _) (S.pow_mem hα _)
theorem term_mem (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α)
    (i k j : Fin m) (a : Fin n) (z z' : Z) :
    F.jet (term α (param (scale n m t (Fintype.card Z) d) p) y i k a j) z z' ∈ S := by
  refine F.jet_mem _ (fun h hh => ?_) _ _
  rw [param, term_C_mul, coeff_C_mul]
  exact term_clearsJet hp hα a (y_cleared a hpow hα hy) i k j _ _ hh
theorem block_mem (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α)
    (i k : Fin m) (z z' : Z) :
    block F n α (param (scale n m t (Fintype.card Z) d) p) y i k z z' ∈ S := by
  simp only [block, Matrix.sum_apply]
  exact S.sum_mem fun a _ => S.sum_mem fun j _ => term_mem F hpow hp hα hy i k j a z z'
public def V (m : ℕ) (x : K) : Matrix (Fin m) (Fin m) K :=
  .of fun i j => cardinal i (x+j.val)
theorem V_zero : V m (0 : K) = 1 := by
  ext i j
  rw [V, Matrix.of_apply, zero_add, cardinal_fin, Matrix.one_apply]
theorem V_add (x y : K) : V m (x+y) = V m x * V m y := by
  ext i j
  simp only [V, Matrix.of_apply, Matrix.mul_apply]
  rw [add_assoc, cardinal_add]
theorem V_inv (x : K) : V m x * V m (-x) = 1 := by
  rw [← V_add, add_neg_cancel, V_zero]
public def dataset (m : ℕ) (α : K) (Q : K[X]) (x : K) : Matrix (Fin m) (Fin m) K :=
  (datum m α Q).map (eval x)
public def eig (α : K) (Q : K[X]) (x : K) (j : Fin m) : K :=
  α⁻¹ ^ j.val * Q.eval (x+j.val)
theorem dataset_eq (α : K) (Q : K[X]) (x : K) :
    dataset m α Q x = V m x * Matrix.diagonal (eig α Q x) * V m (-x) := by
  ext i k
  rw [dataset, datum, Matrix.map_apply, Matrix.of_apply, eval_finsetSum, Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  simp only [layer, eval_mul, eval_C, eval_comp, eval_cardinal, eval_add, eval_X, eval_neg,
    eval_natCast, Matrix.mul_diagonal, V, Matrix.of_apply, eig]
  ring
theorem dataset_sub (α : K) (Q : K[X]) (x c : K) (i k : Fin m) :
    (dataset m α Q x - c • 1) i k =
      ∑ j, V m x i j * (eig α Q x j - c) * V m (-x) j k := by
  rw [dataset_eq, ← V_inv x, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.mul_apply, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  ring
theorem dataset_mul (α : K) (Q : K[X]) (x : K) (i j : Fin m) :
    (dataset m α Q x * V m x) i j = V m x i j * eig α Q x j := by
  rw [dataset_eq, Matrix.mul_assoc, ← V_add, neg_add_cancel, V_zero, Matrix.mul_one,
    Matrix.mul_diagonal]
open Complex (exp)
public def peeled (m : ℕ) (l : ℂ) (Q : ℂ[X]) (x : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  exp (-l*x) • dataset m (exp l) Q x
theorem peeled_mul (l : ℂ) (Q : ℂ[X]) (x : ℂ) (i j : Fin m) :
    (peeled m l Q x * V m x) i j =
      V m x i j * (exp (-l*(x+j.val)) * Q.eval (x+j.val)) := by
  rw [peeled, smul_mul_assoc, Matrix.smul_apply, dataset_mul, smul_eq_mul, eig,
    mul_add, Complex.exp_add, mul_comm (-l) (j.val : ℂ), Complex.exp_nat_mul, Complex.exp_neg]
  ring
theorem peeled_shift (l : ℂ) (Q : ℂ[X]) (x : ℂ) (d : ℤ) (i j : Fin m)
    (h : (j.val : ℤ) - d ∈ Set.Ico 0 (m : ℤ)) :
    (peeled m l Q (x+d) * V m x) i j =
      (peeled m l Q x * V m x) i j := by
  obtain ⟨hl,hu⟩ := h
  let j' : Fin m := ⟨((j.val : ℤ)-d).toNat, by omega⟩
  have he : x + d + j'.val = x + j.val := by
    rw [add_assoc]
    congr 1
    exact_mod_cast (show d + j'.val = j.val by dsimp [j']; omega)
  have hv (k : Fin m) : V m (x+d) k j' = V m x k j := by
    simp [V, he]
  trans (peeled m l Q (x+d) * V m (x+d)) i j'
  · simp only [Matrix.mul_apply, hv]
  · rw [peeled_mul, peeled_mul, he, hv]
public def transform (n : ℕ) (y : ℂ) : Entire →ₗ[ℂ] Matrix Z Z ℂ :=
  ∑ a : Fin n, weight y a • (F.eval (coord a)).toLinearMap
theorem transform_eq (y : ℂ) (f : Entire) :
    transform F n y f =
      ∑ a : Fin n, weight y a • F.eval (coord a) f := by
  rw [transform, LinearMap.sum_apply]
  rfl
public def kernel (m : ℕ) (α : ℂ) (Q : ℂ[X]) : Matrix (Fin m) (Fin m) Entire :=
  (datum m α Q).map Entire.poly
theorem kernel_eval (α : ℂ) (Q : ℂ[X]) (x : ℂ) (i k : Fin m) :
    ev x (kernel m α Q i k) = dataset m α Q x i k :=
  Entire.ev_poly ..
theorem transform_kernel (α : ℂ) (Q : ℂ[X]) (y : ℂ) (i k : Fin m) :
    transform F n y (kernel m α Q i k) = block F n α Q y i k := by
  rw [transform_eq, block_datum, kernel, Matrix.map_apply]
  exact sum_congr rfl fun a _ => by rw [Flow.eval_poly]; rfl
variable [NeZero n]
theorem transform_wave {l y : ℂ} (hy : y^n = exp l) :
    transform F n y (wave l) = if y = exp (l / n) then F.step l else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne _)] at hy
    exact Complex.exp_ne_zero _ hy.symm
  set r := exp (l / n) / y
  have hr : r^n = 1 := by
    unfold r
    rw [div_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn, hy,
      div_self (Complex.exp_ne_zero _)]
  rw [transform_eq]
  trans ((∑ a ∈ range n, r^a) / (n : ℂ)) • F.step l
  · rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div, Finset.sum_smul]
    refine sum_congr rfl fun a _ => ?_
    rw [Flow.eval_wave, smul_smul, weight, coord,
      show l * (a.val / (n : ℂ)) = a.val * (l / (n : ℂ)) by ring, Complex.exp_nat_mul]
    congr 1
    dsimp [r]
    rw [div_eq_mul_inv (exp _), mul_pow]
    ring
  · have : r = 1 ↔ y = exp (l/n) := (div_eq_one_iff_eq hy0).trans eq_comm
    simp only [← this]
    split
    next h => simp [h]
    next h => simp [geom_sum_eq h, hr]
theorem norm_transform_le {y α : ℂ} {A b : ℝ} (hA : 1 ≤ A)
    (hy : y^n = α) (hα : ‖α⁻¹‖ ≤ A)
    {f : Entire} (hf : ∀ x, ‖x‖ ≤ 2 → ‖ev x f‖ ≤ b) (z z' : Z) :
    ‖transform F n y f z z'‖ ≤ A * (b * F.evalCost) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have w (a : Fin n) : ‖weight y a‖ ≤ A/n := by
    rw [weight, norm_div, norm_pow, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ hn.le
    obtain h|h := le_total ‖y⁻¹‖ 1
    · exact (pow_le_one₀ (norm_nonneg _) h).trans hA
    · exact (pow_le_pow_right₀ h a.isLt.le).trans (by rw [← norm_pow, inv_pow, hy]; exact hα)
  rw [transform_eq, Matrix.sum_apply]
  have e : A * (b * F.evalCost) =
      ∑ _a : Fin n, (A/n) * (b * F.evalCost) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc (n : ℝ),
      mul_div_cancel₀ _ hn.ne']
  rw [e]
  refine norm_sum_le_of_le _ (fun a _ => ?_)
  rw [Matrix.smul_apply, norm_smul]
  have hc : ‖(coord a : ℂ)‖ ≤ 1 := by
    rw [coord, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hn]
    exact_mod_cast a.isLt.le
  exact mul_le_mul (w a) (F.norm_eval_le hc hf ..) (norm_nonneg _) (by positivity)
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Padic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
open Finset Polynomial
open IsUltrametricDist
section Ultrametric
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
public structure PCong (t : ℕ) (x y : K) : Prop where
  le : ‖x‖ ≤ 1
  error : ‖x - y‖ ≤ Real.exp (-t)
namespace PCong
variable {t : ℕ} {x y z w : K}
omit [IsUltrametricDist K] in
theorem refl (h : ‖x‖ ≤ 1) : PCong t x x := ⟨h, by simp; positivity⟩
omit [IsUltrametricDist K] in
theorem zero : PCong t (0:K) 0 := refl (by simp)
theorem right (h : PCong t x y) : ‖y‖ ≤ 1 := by
  rw [← sub_sub_cancel x y, sub_eq_add_neg]
  exact (norm_add_le_max ..).trans (max_le h.le (by
    rw [norm_neg]
    exact h.error.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
theorem add (h : PCong t x y) (h' : PCong t z w) : PCong t (x+z) (y+w) where
  le := (norm_add_le_max ..).trans (max_le h.le h'.le)
  error := by
    rw [add_sub_add_comm]
    exact (norm_add_le_max ..).trans (max_le h.error h'.error)
theorem mul (h : PCong t x y) (h' : PCong t z w) : PCong t (x*z) (y*w) where
  le := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) h.le).trans h'.le)
  error := by
    rw [show x*z-y*w=(x-y)*z+y*(z-w) by ring]
    refine (norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · exact (mul_le_of_le_one_right (norm_nonneg _) h'.le).trans h.error
    · exact (mul_le_of_le_one_left (norm_nonneg _) h.right).trans h'.error
theorem sum {ι : Type*} {s : Finset ι} {f g : ι → K} (h : ∀ i ∈ s, PCong t (f i) (g i)) :
    PCong t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero : PCong t (0 : K) 0)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    rw [forall_mem_insert] at h
    exact h.1.add (ih h.2)
variable {I J L : Type*}
public def Mat (t : ℕ) (A B : Matrix I J K) : Prop := ∀ i j, PCong t (A i j) (B i j)
omit [IsUltrametricDist K] in
theorem Mat.refl {A : Matrix I J K} (h : ∀ i j, ‖A i j‖ ≤ 1) : Mat t A A :=
  fun i j => PCong.refl (h i j)
theorem Mat.mul [Fintype J] {A B : Matrix I J K} {C D : Matrix J L K}
    (h : Mat t A B) (h' : Mat t C D) : Mat t (A*C) (B*D) :=
  fun _ _ => PCong.sum fun _ _ => (h _ _).mul (h' _ _)
theorem Mat.sum {s : Finset L} {A B : L → Matrix I J K} (h : ∀ i ∈ s, Mat t (A i) (B i)) :
    Mat t (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact PCong.sum fun k hk => h k hk i j
end PCong
variable (K) in
public def integers : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := show ‖(0:K)‖ ≤ 1 by simp
  one_mem' := show ‖(1:K)‖ ≤ 1 by simp
  neg_mem' {x} hx := (norm_neg x).trans_le hx
  add_mem' hx hy := (norm_add_le_max ..).trans (max_le hx hy)
  mul_mem' hx hy := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)
theorem of_pow_mem_integers {n : ℕ} (x : K) (hn : 0 < n) (h : x^n ∈ integers K) :
    x ∈ integers K := by
  show ‖x‖ ≤ 1
  change ‖x ^ n‖ ≤ 1 at h
  rw [norm_pow] at h
  by_contra! hh
  exact not_le.mpr (one_lt_pow₀ hh hn.ne') h
end Ultrametric
namespace Flow
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)
theorem jet_pCong {t : ℕ} {P Q : K[X]}
    (h : ∀ i < Fintype.card Z, PCong t (P.coeff i) (Q.coeff i)) :
    PCong.Mat t (F.jet P) (F.jet Q) := by
  intro i j
  rw [jet_apply, jet_apply]
  exact PCong.sum fun a ha =>
    (h _ (mem_range.mp ha)).mul (.refl (F.gen_power_mem (integers K) a i j))
theorem step_integral {x : K} (hx : ‖x‖ ≤ 1) (i j : Z) : ‖F.step x i j‖ ≤ 1 :=
  F.map_apply (integers K).subtype ⟨x,hx⟩ i j ▸ (F.step (⟨x,hx⟩ : integers K) i j).property
end Flow
theorem coeff_expPoly_comp {K : Type*} [Field K] [CharZero K] (x z : K) (h t : ℕ) :
    ((expPoly t x).comp (X + C z)).coeff h =
      x^h / h.factorial * ∑ j ∈ range (t-h), (x*z)^j / j.factorial := by
  simp only [expPoly, pref, Polynomial.sum_comp, finsetSum_coeff,
    ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul,
    coeff_X_add_C_pow]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih]
    by_cases ht : h ≤ t
    · rw [show t+1-h = t-h+1 by omega, sum_range_succ, mul_add]
      congr 1
      rw [Nat.cast_choose K ht, mul_pow,
        show x^t = x^h * x^(t-h) by rw [← pow_add, Nat.add_sub_of_le ht]]
      have fact : (t.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
      field_simp
    · rw [show t+1-h = t-h by omega, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
        mul_zero, mul_zero, add_zero]
namespace PBridge
open PadicComplex
open NormedSpace (exp)
variable {p : ℕ} [hp : Fact p.Prime]
public def Small (x : ℂ_[p]) : Prop :=
  ‖x‖ ≤ Real.exp (-1) * expRadius p
namespace Small
variable {x y : ℂ_[p]}
theorem of_bound (h : ‖x‖ ≤ ((p : ℝ)^4)⁻¹) : Small x := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have he : Real.exp 1 ≤ (p : ℝ)^3 := by
    calc Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      _ ≤ (2 : ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr
  rw [show (4 : ℕ) = 3+1 by rfl, pow_succ, mul_inv] at h
  rw [Small, Real.exp_neg]
  exact h.trans (mul_le_mul (inv_anti₀ (by positivity) he) (inv_p_le_expRadius p)
    (by positivity) (by positivity))
theorem lt (h : Small x) : ‖x‖ < expRadius p :=
  h.trans_lt (mul_lt_of_lt_one_left (expRadius_pos p)
    (Real.exp_lt_one_iff.mpr (by norm_num)))
theorem le_one (h : Small x) : ‖x‖ ≤ 1 := (h.lt.trans (expRadius_lt_one p)).le
theorem neg (h : Small x) : Small (-x) := (norm_neg _).trans_le h
theorem mul_right (h : Small x) (hy : ‖y‖ ≤ 1) : Small (x*y) :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans h)
theorem norm_exp_le (h : Small x) : ‖exp x‖ ≤ 1 := by
  rw [← sub_add_cancel (exp x) 1]
  refine (norm_add_le_max ..).trans (max_le ?_ (norm_one.le))
  exact (LogTheory.norm_exp_sub_one h.lt).trans_le h.le_one
theorem exp_add (hx : Small x) (hy : Small y) : exp (x+y) = exp x * exp y :=
  LogTheory.exp_add hx.lt hy.lt
theorem exp_nat_mul (h : Small x) (n : ℕ) : exp (n*x) = exp x ^ n :=
  LogTheory.exp_nat_mul h.lt n
theorem mul_exp_neg (h : Small x) : exp x * exp (-x) = 1 := by
  rw [← h.exp_add h.neg, add_neg_cancel, NormedSpace.exp_zero]
theorem exp_neg (h : Small x) : exp (-x) = (exp x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right h.mul_exp_neg).symm
theorem norm_exp_inv_le (h : Small x) : ‖(exp x)⁻¹‖ ≤ 1 := by
  rw [← h.exp_neg]; exact h.neg.norm_exp_le
theorem norm_coeff (h : Small x) (n : ℕ) :
    ‖x^n / n.factorial‖ ≤ Real.exp (-n) := by
  have hf : (n.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr hf),
    ← mul_neg_one (n : ℝ), Real.exp_nat_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) h n).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (LogTheory.le_norm_factorial p _ n))
    (by positivity)
  exact pow_le_pow_of_le_one (expRadius_pos _).le (expRadius_lt_one _).le (by omega)
theorem norm_error (h : Small x) (t : ℕ) :
    ‖exp x - ∑ n ∈ range t, x^n / n.factorial‖ ≤ Real.exp (-t) := by
  have hs := (hasSum_nat_add_iff' (f := fun n => x^n / n.factorial) t).mpr (hasSum_exp h.lt)
  refine LogTheory.norm_hasSum_le hs
    (by positivity) (fun n => (h.norm_coeff (n+t)).trans ?_)
  gcongr; omega
theorem norm_mul_error (h : Small x) (t : ℕ) :
    ‖1 - exp x * ∑ n ∈ range t, (-x)^n / n.factorial‖ ≤ Real.exp (-t) := by
  rw [← h.mul_exp_neg, ← mul_sub]
  exact (norm_mul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h.norm_exp_le).trans (h.neg.norm_error t))
end Small
public def adjust (t : ℕ) (l z : ℂ_[p]) : (ℂ_[p])[X] :=
  C (exp (l*z)) * (expPoly t (-l)).comp (X + C z)
variable {l z : ℂ_[p]}
theorem adjust_coeff (hl : Small l) (hz : ‖z‖ ≤ 1) (t h : ℕ) :
    PCong t ((-l)^h / h.factorial) ((adjust t l z).coeff h) := by
  refine ⟨(hl.neg.norm_coeff h).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))), ?_⟩
  rw [adjust, coeff_C_mul, coeff_expPoly_comp, neg_mul, mul_left_comm,
    ← mul_one_sub]
  refine (norm_mul_le ..).trans ((mul_le_mul (hl.neg.norm_coeff h)
    ((hl.mul_right hz).norm_mul_error (t-h)) (norm_nonneg _) (by positivity)).trans ?_)
  rw [← Real.exp_add, ← neg_add, Real.exp_le_exp, neg_le_neg_iff]
  exact_mod_cast (show t ≤ h + (t-h) by omega)
variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)
theorem adjust_jet (hl : Small l) (hz : ‖z‖ ≤ 1) (t : ℕ) :
    PCong.Mat t (F.step (-l)) (F.jet (adjust t l z)) := by
  rw [← F.jet_expPoly le_rfl]
  refine F.jet_pCong (fun i hi => ?_)
  rw [expPoly, coeff_pref _ hi]
  exact adjust_coeff hl hz t i
open Kernel
variable {n m : ℕ} {y y' : ℂ_[p]}
public def point (p : ℕ) [Fact p.Prime] (a : Fin n) (j : Fin m) : ℂ_[p] :=
  coord a + (j.val : ℂ_[p])
theorem norm_point (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (a : Fin n) (j : Fin m) :
    ‖point p a j‖ ≤ 1 := by
  show point p a j ∈ integers _
  rw [point, coord, div_eq_mul_inv]
  exact add_mem (mul_mem (natCast_mem _ _) hn) (natCast_mem _ _)
theorem exp_point (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l)
    (a : Fin n) (j : Fin m) :
    exp (l * point p a j) = exp (l / n) ^ a.val * exp l ^ j.val := by
  have ha : Small (l / (n : ℂ_[p])) := by rw [div_eq_mul_inv]; exact hl.mul_right hn
  rw [show l * point p a j = (l/n)*a.val + l*j.val by unfold point coord; ring,
    (ha.mul_right (natCast_mem (integers _) _)).exp_add
      (hl.mul_right (natCast_mem (integers _) _)),
    mul_comm (l/n), mul_comm l, ha.exp_nat_mul, hl.exp_nat_mul]
theorem split_term (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l)
    (hy : y = y' * exp (l / n)) (t : ℕ) (Q : (ℂ_[p])[X]) (i k j : Fin m) (a : Fin n) :
    term 1 (expPoly t (-l) * Q) y' i k a j =
      adjust t l (point p a j) * term (exp l) Q y i k a j := by
  have hwt : weight y' a =
      exp (l * point p a j) * (weight y a * (exp l)⁻¹ ^ j.val) := by
    have ha : Small (l / (n : ℂ_[p])) := by rw [div_eq_mul_inv]; exact hl.mul_right hn
    rw [weight, weight, exp_point hn hl, hy, mul_inv, mul_pow]
    have cancel {x : ℂ_[p]} (hx : Small x) (b : ℕ) : exp x ^ b * (exp x)⁻¹ ^ b = 1 := by
      rw [← mul_pow, ← hx.exp_neg, hx.mul_exp_neg, one_pow]
    conv_lhs => rw [← mul_one (y'⁻¹ ^ a.val), ← cancel ha a.val]
    conv_lhs => rw [← mul_one (_ / _), ← cancel hl j.val]
    ring
  have hz : shift a + (j.val : (ℂ_[p])[X]) = X + C (point p a j) := by
    rw [point, _root_.map_add, _root_.map_natCast, shift, add_assoc]
  rw [term_poly_mul, hz, adjust, term, term, layer, layer, hwt, inv_one, one_pow, _root_.map_one,
    one_mul, _root_.map_mul, _root_.map_mul]
  simp only [mul_comp, C_comp]
  ring
theorem split_block (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l) (d t : ℕ)
    {T : ℕ} {u : Fin T → ℂ_[p]} (hu : ∀ i, ‖u i‖ ≤ 1)
    (hy : y = y' * exp (l / n)) (hr : y ^ n = exp l) (i k : Fin m) :
    let Q := param (scale n m T (Fintype.card Z) d) u
    PCong.Mat t
      (F.step (-l) * block F n (exp l) Q y i k)
      (block F n 1 (expPoly t (-l) * Q) y' i k) := by
  dsimp only
  simp only [block, Finset.mul_sum]
  refine PCong.Mat.sum fun a _ => PCong.Mat.sum fun j _ => ?_
  rw [split_term hn hl hy, _root_.map_mul]
  refine (adjust_jet F hl (norm_point hn a j) t).mul (PCong.Mat.refl fun z z' => ?_)
  have hs : ∀ i, u i ∈ integers _ := hu
  exact term_mem F of_pow_mem_integers hs (.of_mem hl.norm_exp_inv_le) hr i k j a z z'
end PBridge
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Moves ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
open Mobile Matrix Kernel
section Products
variable {I R S : Type} [Fintype I]
public def run [Monoid R] (x : I → R) : R :=
  (Finset.univ.toList.map x).prod
theorem run_rel [Monoid R] [Monoid S] (r : R → S → Prop)
    (hr : r 1 1) (hm : ∀ a b c d, r a c → r b d → r (a*b) (c*d))
    {x : I → R} {y : I → S} (h : ∀ i, r (x i) (y i)) :
    r (run x) (run y) := by
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simpa
  | cons i _ ih => simpa using hm _ _ _ _ (h i) ih
theorem run_property [Monoid R] (r : R → Prop)
    (hr : r 1) (hm : ∀ a b, r a → r b → r (a*b)) {x : I → R} (h : ∀ i, r (x i)) :
    r (run x) :=
  run_rel (y := x) (fun a _ => r a) hr (fun a b _ _ => hm a b) h
theorem run_eq_prod [CommMonoid R] (x : I → R) : run x = ∏ i, x i := by
  exact Finset.prod_map_toList _ x
theorem commute_run [Monoid R] {a : R} {x : I → R} (h : ∀ i, Commute a (x i)) :
    Commute a (run x) :=
  run_property _ (Commute.one_right _) (fun _ _ => Commute.mul_right) h
theorem run_mul [Monoid R] {x y : I → R} (h : ∀ i j, Commute (x i) (y j)) :
    run (fun i => x i * y i) = run x * run y := by
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simp
  | cons i l ih =>
    have hc : Commute (y i) (l.map x).prod := by
      apply Commute.list_prod_right
      intro a ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      exact (h j i).symm
    simp only [List.map_cons, List.prod_cons, ih, mul_assoc]
    rw [hc.left_comm]
theorem run_smul [CommSemiring R] [Semiring S] [Algebra R S] (x : I → R) (y : I → S) :
    run (fun i => x i • y i) = (∏ i, x i) • run y := by
  rw [← run_eq_prod]
  unfold run
  induction (Finset.univ.toList : List I) with
  | nil => simp
  | cons => simp only [List.map_cons, List.prod_cons, *, smul_mul_smul_comm]
end Products
section Blocks
variable {I J Z R : Type}
public abbrev Blocks (J Z R : Type) := J → J → Matrix Z Z R
public abbrev Big (J Z R : Type) := Matrix (J × Z) (J × Z) R
public def flat (A : Blocks J Z R) : Big J Z R :=
  .of fun i j => A i.1 j.1 i.2 j.2
public def part (A : Big J Z R) (i j : J) : Matrix Z Z R :=
  .of fun x y => A (i,x) (j,y)
@[simp] theorem part_flat (A : Blocks J Z R) (i j : J) :
    part (flat A) i j = A i j := rfl
theorem part_ext {A B : Big J Z R} (h : ∀ i j, part A i j = part B i j) : A = B :=
  Matrix.ext fun i j => congrArg (fun M => M i.2 j.2) (h i.1 j.1)
open scoped Kronecker
variable [Semiring R]
theorem part_mul [Fintype J] [Fintype Z] (A B : Big J Z R) (i j : J) :
    part (A * B) i j = ∑ k, part A i k * part B k j := by
  ext
  simp [part, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
theorem part_kronecker_one [DecidableEq J] (M : Matrix Z Z R) (i j : J) :
    part ((1 : Matrix J J R) ⊗ₖ M) i j = if i = j then M else 0 := by
  by_cases h : i = j <;> ext <;> simp [part, h]
theorem part_kron_mul [DecidableEq J] [Fintype J] [Fintype Z]
    (M : Matrix Z Z R) (A : Big J Z R) (i j : J) :
    part (((1 : Matrix J J R) ⊗ₖ M) * A) i j = M * part A i j := by
  simp [part_mul, part_kronecker_one, ite_mul]
theorem part_mul_kron [DecidableEq J] [Fintype J] [Fintype Z]
    (M : Matrix Z Z R) (A : Big J Z R) (i j : J) :
    part (A * ((1 : Matrix J J R) ⊗ₖ M)) i j = part A i j * M := by
  simp [part_mul, part_kronecker_one, mul_ite]
variable [Fintype Z] [DecidableEq Z] [Fintype I]
public def thread (x : I → Blocks J Z R) : Big (I → J) Z R :=
  flat fun j k => run fun i => x i (j i) (k i)
theorem part_thread (x : I → Blocks J Z R) (j k : I → J) :
    part (thread x) j k = run fun i => x i (j i) (k i) := rfl
theorem map_thread {S : Type} [Semiring S] (f : R →+* S)
    {x : I → Blocks J Z R} {y : I → Blocks J Z S}
    (h : ∀ i j k, (x i j k).map f = y i j k) :
    (thread x).map f = thread y := by
  refine part_ext fun j k => ?_
  change (part (thread x) j k).map f = _
  rw [part_thread, part_thread]
  apply run_rel (fun (a : Matrix Z Z R) b => a.map f = b)
  · simp
  · rintro a b _ _ rfl rfl
    exact Matrix.map_mul
  · exact fun i => h i _ _
end Blocks
variable {K : IntermediateField ℚ ℂ} {I B : Type} [Fintype B] [DecidableEq B]
  {n m : ℕ}
section
variable (A : AffRep I B) (c : Config) {R S : Type} [CommRing R] [CommRing S]
public def shiftReg (x : I → R) : Matrix (Joint B c) (Joint B c) R :=
  registerMat c (A.mat 1 x)
theorem reg_zero : shiftReg A c (0 : I → R) = 1 := by
  simp [shiftReg, registerMat]
theorem reg_add (x y : I → R) :
    shiftReg A c (x+y) = shiftReg A c x * shiftReg A c y := by
  unfold shiftReg registerMat
  rw [← PolyAction.affMat_mul_linear, fromBlocks_multiply, A.mul_mat]
  simp
theorem map_reg (f : R →+* S) (x : I → R) :
    (shiftReg A c x).map f = shiftReg A c (f ∘ x) := by
  unfold shiftReg registerMat
  rw [PolyAction.map_affMat_linear, fromBlocks_map, A.map_mat]
  simp [Function.comp_def]
theorem reg_commute (x y : I → R) : Commute (shiftReg A c x) (shiftReg A c y) := by
  unfold Commute SemiconjBy
  rw [← reg_add, ← reg_add, add_comm]
variable [DecidableEq I]
public def flow (i : I) : Flow (Joint B c) where
  step x := shiftReg A c (Pi.single i x)
  step_zero := by simp [reg_zero]
  step_add x y := by rw [Pi.single_add, reg_add]
  map_step f x := by
    rw [map_reg]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
theorem run_step [Fintype I] (x : I → R) :
    (run fun i => (flow A c i).step (x i)) = shiftReg A c x := by
  suffices ∀ l : List I,
      (l.map fun i => (flow A c i).step (x i)).prod =
      shiftReg A c ((l.map fun i => Pi.single i (x i)).sum) by
    rw [run, this, Finset.sum_map_toList, Finset.univ_sum_single]
  intro l
  induction l with
  | nil => simp [reg_zero]
  | cons _ _ ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, reg_add]
    rfl
end
section
public def vertex {R : Type} [Zero R] (x : I → R) (v : Bool) : I → R :=
  if v then 0 else x
public def edge {R : Type} [Neg R] (x : I → R) (v : Bool) : I → R :=
  if v then x else -x
theorem edge_sub {R : Type} [AddGroup R] (x : I → R) (v : Bool) :
    edge x v = vertex x (!v) - vertex x v := by
  cases v <;> simp [vertex, edge]
variable (L : LogData K I)
public def alpha (v : Bool) (i : I) : qbar := if v then L.alpha i else (L.alpha i)⁻¹
public def beta (n : ℕ) (v : Bool) (i : I) : qbar := if v then L.root n i else (L.root n i)⁻¹
public def twist (v : Bool) (i : I) (j k : ZMod n) : qbar :=
  beta L n v i * tateChar n (j-k)
theorem ref_alpha (v : Bool) (i : I) :
    refHom (alpha L v i) = Complex.exp (edge L.ell v i) := by
  cases v <;> simp [alpha, edge, Complex.exp_neg, refHom]
theorem ref_beta (n : ℕ) (v : Bool) (i : I) :
    refHom (beta L n v i) = Complex.exp (edge L.ell v i / n) := by
  cases v <;> simp [beta, edge, LogData.coe_root, neg_div, Complex.exp_neg, refHom]
theorem twist_pow [NeZero n] (v : Bool) (i : I) (j k : ZMod n) :
    twist L v i j k ^ n = alpha L v i := by
  rw [twist, mul_pow, tateChar_pow, mul_one]
  cases v <;> simp [alpha, beta]
theorem gal_alpha (σ : GK K) (v : Bool) (i : I) :
    (σ : GQ) (alpha L v i) = alpha L v i := by
  cases v <;> simp [alpha]
theorem gal_beta (σ : GK K) (n : ℕ) (v : Bool) (i : I) :
    (σ : GQ) (beta L n v i) =
      beta L n v i * tateChar n (edge (L.kum n σ) v i) := by
  cases v <;> simp [beta, LogData.gal_root, edge, mul_comm, AddChar.map_neg_eq_inv]
@[simp] theorem zero_alpha (K : IntermediateField ℚ ℂ) (v : Bool) (i : I) :
    alpha (LogData.zero K I) v i = 1 := by simp [alpha]
@[simp] theorem zero_beta (K : IntermediateField ℚ ℂ) (n : ℕ) (v : Bool) (i : I) :
    beta (LogData.zero K I) n v i = 1 := by simp [beta]
end
public abbrev Slot (n m : ℕ) := ZMod n × Fin m
public abbrev Pos (I : Type) (n m : ℕ) := I → Slot n m
public def mark (j : Pos I n m) : I → ZMod n := fun i => (j i).1
public structure Model (A : AffRep I B) (L : LogData K I) (c : Config) (m : ℕ) where
  t : ℕ
  d : ℕ
  H : ℝ
variable {A : AffRep I B} {L : LogData K I} {c : Config}
namespace Model
variable (M : Model A L c m) {R : Type} [Field R] [CharZero R]
public def factor : ℕ := scale c.n m M.t (Fintype.card (Joint B c)) M.d
theorem factor_pos [NeZero c.n] (hd : 0 < M.d) : 0 < M.factor :=
  scale_pos (NeZero.pos _) hd ..
public abbrev Param := Bool × B × I × Fin M.t
public def Q (u : M.Param → R) (v : Bool) (a : B) (i : I) : Polynomial R :=
  param M.factor fun j => u (v, a, i, j)
theorem exists_Q (hf : 0 < M.factor) (P : Bool → B → I → Polynomial R)
    (h : ∀ v a i, (P v a i).natDegree < M.t) :
    ∃ u, ∀ v a i, M.Q u v a i = P v a i := by
  choose p hp using fun v a i => exists_param hf (h v a i)
  exact ⟨fun (v,a,i,j) => p v a i j, hp⟩
variable [DecidableEq I]
public def oneMove (σ : qbar →+* R) (u : M.Param → R) (v : Bool) (a : B) (i : I) :
    Blocks (Slot c.n m) (Joint B c) R := fun j k =>
  block (flow A c i) c.n (σ (alpha L v i)) (M.Q u v a i)
    (σ (twist L v i j.1 k.1)) j.2 k.2
theorem oneMove_commute (x : I → R) (σ : qbar →+* R) (u : M.Param → R)
    (v : Bool) (a : B) (i : I) (j k : Slot c.n m) :
    Commute (shiftReg A c x) (M.oneMove σ u v a i j k) :=
  Kernel.block_commute _ (fun _ => reg_commute ..) ..
variable [Fintype I]
public def world : World B c (Pos I c.n m) where
  P v := A.gl tatePeriodUnit (vertex L.ell v)
  r := A.reader
  handle _ j := A.gl 1 (mark j)
  Param := M.Param
  move v a := thread fun i j k =>
    symbolic (flow A c i) c.n M.factor (alpha L v i) (fun l => (v,a,i,l))
      (twist L v i j.1 k.1) j.2 k.2
  H := M.H
theorem atPlace (σ : qbar →+* R) (u : M.Param → R) (v : Bool) (a : B) :
    M.world.atPlace σ u v a = thread (M.oneMove σ u v a) := by
  simp only [World.atPlace, world]
  apply map_thread
  exact fun i j k => eval_symbolic ..
theorem reg_commute_part (x : I → R) (σ : qbar →+* R) (u : M.Param → R) (v : Bool) (a : B)
    (j k : Pos I c.n m) :
    Commute (shiftReg A c x) (part (M.world.atPlace σ u v a) j k) := by
  rw [M.atPlace, part_thread]
  exact commute_run (fun i => M.oneMove_commute ..)
end Model
section
variable (d : (ZMod n)ˣ)
public def rot (b : ZMod n) : Equiv.Perm (Slot n m) where
  toFun j := (b + d * j.1, j.2)
  invFun j := ((d⁻¹).val * (j.1 - b), j.2)
  left_inv _ := by simp
  right_inv _ := by simp
public def rotate (b : I → ZMod n) : Equiv.Perm (Pos I n m) :=
  Equiv.piCongrRight fun i => rot d (b i)
theorem mark_rotate (b : I → ZMod n) (j : Pos I n m) :
    mark (rotate d b j) = b + d.val • mark j := rfl
theorem rotate_symm (b : I → ZMod n) :
    (rotate 1 b : Equiv.Perm (Pos I n m)).symm = rotate 1 (-b) := by
  refine Equiv.ext fun j => funext fun i => Prod.ext ?_ rfl
  change (1⁻¹ : (ZMod n)ˣ).val * ((j i).1 - b i) = -b i + 1 * (j i).1
  simp [sub_eq_add_neg, add_comm]
public def relabel (b : I → ZMod n) (v : Bool) := rotate (m := m) d (vertex b v)
public def newSlot (b : I → ZMod n) (v : Bool) (i : I) := rot (m := m) d (vertex b v i)
theorem twist_new (L : LogData K I) (b : I → ZMod n) (v : Bool) (i : I) (j k : Slot n m) :
    twist L v i (newSlot d b (!v) i j).1 (newSlot d b v i k).1 =
    beta L n v i * tateChar n (edge b v i) * tateChar n (d * (j.1 - k.1)) := by
  rw [twist, mul_assoc, ← AddChar.map_add_eq_mul, edge_sub]
  congr 2
  change vertex b (!v) i + d * j.1 - (vertex b v i + d * k.1) = _
  rw [Pi.sub_apply]; ring
theorem twist_gal (L : LogData K I) (σ : GK K) (v : Bool) (i : I) (j k : ZMod n) :
    (σ : GQ) (twist L v i j k) =
    beta L n v i * tateChar n (edge (L.kum n σ) v i) * tateChar n (modCyc n σ * (j - k)) := by
  rw [twist, map_mul, gal_beta, gal_tateChar]
omit [DecidableEq B] in
theorem part_reindexed {J R : Type} (p : Bool → Equiv.Perm J) (v : Bool)
    (M : Big J (Joint B c) R) (i j : J) :
    part (reindexed p v M) i j = part M (p (!v) i) (p v j) := rfl
end
namespace Model
variable [DecidableEq I] (M : Model A L c m)
theorem handleMatch [Fintype I] {L' : LogData K I} (M' : Model A L' c m)
    (d : (ZMod c.n)ˣ) (b : I → ZMod c.n) :
    HandleMatch M.world M'.world (A.gl d b) (relabel d b) := by
  refine ⟨A.gl d 0, A.gl d 0, ?_, ?_, A.read_mat _⟩
  all_goals simp [world, AffRep.mul_gl, relabel, mark_rotate, vertex]
theorem remarks_one (σ : GK K) (u : M.Param → ℂ) (v : Bool) (a : B) (i : I)
    (j k : Slot c.n m) :
    let p := newSlot (m := m) (modCyc c.n σ) (L.kum c.n σ)
    M.oneMove (conjHom σ) u v a i j k = M.oneMove refHom u v a i (p (!v) i j) (p v i k) := by
  simp only [oneMove, conjHom, RingHom.comp_apply, twist_new]
  rw [show ⇑((σ : GQ).toRingEquiv.toRingHom) = ⇑(σ : GQ) from rfl, twist_gal, gal_alpha]
  rfl
theorem remarks [Fintype I] (σ : GK K) :
    M.world.Remarks σ (A.gal L c.n σ) := by
  rw [AffRep.gal_apply]
  refine ⟨_, M.handleMatch M _ _, fun u hu => ⟨u, hu, fun v a => part_ext fun j k => ?_⟩⟩
  let u' : M.Param → ℂ := u
  change part (M.world.atPlace (conjHom σ) u' v a) j k =
    part (reindexed (relabel (modCyc c.n σ) (L.kum c.n σ)) v (M.world.atPlace refHom u' v a)) j k
  rw [part_reindexed, M.atPlace (conjHom σ) u' v a, M.atPlace refHom u' v a, part_thread, part_thread]
  exact congrArg run (funext fun i => M.remarks_one σ u' v a i (j i) (k i))
end Model
section
variable {R Z : Type} [Fintype Z] [DecidableEq Z] [NormedField R] [IsUltrametricDist R]
theorem run_pCong [Fintype I] {x y : I → Matrix Z Z R} {t : ℕ}
    (h : ∀ i, PCong.Mat t (x i) (y i)) : PCong.Mat t (run x) (run y) :=
  run_rel _ (PCong.Mat.refl (by simp [Matrix.one_apply]; intros; split <;> simp))
    (fun _ _ _ _ => PCong.Mat.mul) h
theorem integral_reg (A : AffRep I B) (c : Config) {x : I → R} (hx : UnitBound x)
    (i j : Joint B c) :
    ‖shiftReg A c x i j‖ ≤ 1 := by
  let y : I → integers R := fun k => ⟨x k, hx k⟩
  change shiftReg A c ((integers R).subtype ∘ y) i j ∈ integers R
  rw [← map_reg]
  exact (shiftReg A c y i j).property
theorem integral_mat (A : AffRep I B) {x : I → R} (hx : UnitBound x) (i j : B) :
    ‖A.mat 1 x i j‖ ≤ 1 := by
  let y : I → integers R := fun k => ⟨x k, hx k⟩
  have h := A.map_mat_apply (integers R).subtype 1 y i j
  rw [map_one] at h
  change _ = A.mat 1 x i j at h
  rw [← h]
  exact (A.mat 1 y i j).property
theorem integral_gl (A : AffRep I B) {x : I → R} (hx : UnitBound x)
    {h : ℝ} (hh : 0 ≤ h) : GLBound h (A.gl 1 x) := by
  have h' := Real.one_le_exp hh
  constructor
  · exact fun _ _ => (integral_mat _ hx ..).trans h'
  · rw [A.inv_gl, inv_one, Units.val_one, one_smul]
    have hx' : UnitBound (-x) := fun i => (norm_neg _).trans_le (hx i)
    exact fun _ _ => (integral_mat _ hx' ..).trans h'
theorem Model.integral [DecidableEq I] [Fintype I] [CharZero R] [NeZero c.n]
    (M : Model A L c m) (σ : qbar →+* R) {u : M.Param → R} (hu : UnitBound u)
    (v : Bool) (a : B)
    (h : ∀ i, Cleared (integers R) M.d (σ (alpha L v i))⁻¹) :
    MatrixApprox.MatSmall 0 (M.world.atPlace σ u v a) := by
  rintro ⟨j,j'⟩ ⟨k,k'⟩
  change ‖part (M.world.atPlace σ u v a) j k j' k'‖ ≤ _
  rw [Real.exp_zero, M.atPlace, part_thread]
  let x (i : I) := M.oneMove σ u v a i (j i) (k i)
  have hx (i : I) : PCong.Mat 0 (x i) (x i) := by
    refine PCong.Mat.refl ?_
    exact Kernel.block_mem _ of_pow_mem_integers (fun _ => hu _) (h i)
      (by rw [← map_pow, twist_pow]) _ _
  exact (run_pCong hx j' k').1
end
namespace Split
open PBridge
open NormedSpace (exp)
variable {p : ℕ} [Fact p.Prime]
section
variable (s : L.Split p n) (σ : GK K)
public def inc : qbar →+* ℂ_[p] := s.tau.comp (σ : GQ).toRingEquiv.toRingHom
public def delta : I → ZMod n := s.shift + L.kum n σ
theorem ell_small (i : I) : Small (s.ell i) := Small.of_bound (s.small i).le
theorem edge_small (v : Bool) (i : I) : Small (edge s.ell v i) := by
  cases v
  · exact (ell_small ..).neg
  · exact ell_small ..
include s in
theorem n_unit : ‖(n : ℂ_[p])⁻¹‖ ≤ 1 := by
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff.mpr s.coprime.symm, inv_one]
theorem inc_alpha (v : Bool) (i : I) :
    inc s σ (alpha L v i) = exp (edge s.ell v i) := by
  change s.tau ((σ : GQ) _) = _
  rw [gal_alpha]
  cases v <;> simp [alpha, edge, (ell_small s i).exp_neg, s.exp_ell]
theorem beta_eq (v : Bool) (i : I) :
    s.tau (beta L n v i) =
      exp (edge s.ell v i / n) * s.tau (tateChar n (edge s.shift v i)) := by
  have h : PBridge.Small (s.ell i / (n : ℂ_[p])) := by
    rw [div_eq_mul_inv]
    exact (ell_small s i).mul_right (n_unit s)
  cases v <;> simp [edge, beta, s.root, neg_div, h.exp_neg, AddChar.map_neg_eq_inv, mul_comm]
public def new := newSlot (m := m) (modCyc n σ) (delta s σ)
public def relab := relabel (m := m) (modCyc n σ) (delta s σ)
theorem inc_twist (v : Bool) (i : I) (j k : Slot n m) :
    inc s σ (twist L v i j.1 k.1) =
      s.tau (twist (LogData.zero K I) v i (new s σ (!v) i j).1 (new s σ v i k).1)
      * exp (edge s.ell v i / n) := by
  have he : edge (delta s σ) v i = edge s.shift v i + edge (L.kum n σ) v i := by
    cases v <;> simp [edge, delta, add_comm]
  change s.tau ((σ : GQ) _) = _
  unfold new
  rw [twist_gal, twist_new, zero_beta, one_mul, he, AddChar.map_add_eq_mul]
  simp only [map_mul, beta_eq]
  ac_rfl
public def splitGauge (v : Bool) : I → ℂ_[p] := -(vertex s.ell v)
theorem splitGauge_bound (v : Bool) : UnitBound (splitGauge s v) := by
  intro i
  cases v
  · exact (ell_small s i).neg.le_one
  · simp [splitGauge, vertex]
theorem splitGauge_step (v : Bool) :
    splitGauge s (!v) = splitGauge s v + -edge s.ell v := by
  rw [edge_sub, splitGauge, splitGauge]
  abel
end
variable (s : L.Split p c.n) (σ : GK K)
public def Target (M : Model A L c m) (N : Model A (LogData.zero K I) c m)
    (t : ℕ) (u : M.Param → ℂ_[p]) (u' : N.Param → ℂ_[p]) : Prop :=
  ∀ v a i, N.Q u' v a i = expPoly t (-edge s.ell v i) * M.Q u v a i
variable {M : Model A L c m} {N : Model A (LogData.zero K I) c m}
  {t : ℕ} [NeZero c.n]
theorem exists_target (ht : 0 < t) (hM : 0 < M.t) (hd : 0 < N.d) (h : t + M.t ≤ N.t)
    (u : M.Param → ℂ_[p]) :
    ∃ u', Target s M N t u u' := by
  apply N.exists_Q (N.factor_pos hd)
  intro v a i
  refine (Polynomial.natDegree_mul_le.trans_lt ?_).trans_le h
  exact Nat.add_lt_add (natDegree_pref _ ht) (natDegree_param _ hM _)
variable [DecidableEq I] {s : L.Split p c.n} {u : M.Param → ℂ_[p]} {u' : N.Param → ℂ_[p]}
theorem split_one (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (i : I) (j k : Slot c.n m) :
    PCong.Mat t
      ((flow A c i).step (-edge s.ell v i) * M.oneMove (inc s σ) u v a i j k)
      (N.oneMove s.tau u' v a i (new s σ (!v) i j) (new s σ v i k)) := by
  rw [Model.oneMove, Model.oneMove, inc_alpha, zero_alpha, map_one, h]
  exact split_block (T := M.t) _ (n_unit s) (edge_small s v i) M.d t
    (fun _ => hu _) (inc_twist s σ v i j k)
    (by rw [← map_pow, twist_pow, inc_alpha]) j.2 k.2
variable [Fintype I]
theorem split_run (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (j k : Pos I c.n m) :
    PCong.Mat t
      (shiftReg A c (-edge s.ell v) * part (M.world.atPlace (inc s σ) u v a) j k)
      (part (N.world.atPlace s.tau u' v a) (relab s σ (!v) j) (relab s σ v k)) := by
  rw [M.atPlace, N.atPlace, part_thread, part_thread, ← run_step, ← run_mul]
  · exact run_pCong fun i => split_one σ hu h v a i (j i) (k i)
  · exact fun _ _ => M.oneMove_commute ..
theorem split_with_gauge (hu : UnitBound u) (h : Target s M N t u u')
    (v : Bool) (a : B) (j k : Pos I c.n m) :
    PCong.Mat t
      (shiftReg A c (splitGauge s (!v)) * part (M.world.atPlace (inc s σ) u v a) j k)
      (part (reindexed (relab s σ) v (N.world.atPlace s.tau u' v a)) j k *
        shiftReg A c (splitGauge s v)) := by
  rw [splitGauge_step, reg_add, mul_assoc, part_reindexed, ← (N.reg_commute_part ..).eq]
  exact PCong.Mat.mul (PCong.Mat.refl (integral_reg A c (splitGauge_bound s v)))
    (split_run σ hu h v a j k)
end Split
open Split MatrixApprox
theorem small_parts {R J Z : Type} [Norm R] {t : ℝ} {M : Big J Z R}
    (h : ∀ j k, MatSmall t (part M j k)) : MatSmall t M := fun _ _ => h ..
theorem part_sub {R J Z : Type} [Sub R] (M N : Big J Z R) (j k : J) :
    part (M - N) j k = part M j k - part N j k := rfl
theorem Model.splits [NeZero c.n] [Fintype I] [DecidableEq I]
    (M : Model A L c m) (N : Model A (LogData.zero K I) c m)
    {t : ℕ} (ht : 0 < t) (hM : 0 < M.t) (hd : 0 < N.d) (h : t + M.t ≤ N.t)
    (hℓ : 0 ≤ c.ℓ) (hp : c.stepPrec M.H ≤ t) :
    Splits A L M.world N.world := by
  intro p _ s σ
  have he : (fun v : Bool => if v then 1 else A.gl 1 (-s.ell)) =
      fun v => A.gl 1 (splitGauge s v) := by
    funext v
    cases v <;> simp [splitGauge, vertex]
  rw [he, AffRep.gal_apply, A.mul_gl, one_mul, Units.val_one, one_smul]
  refine ⟨fun v => integral_gl A (splitGauge_bound s v) hℓ, ?_, relab s σ,
    M.handleMatch N _ (delta s σ), fun u hu => ?_⟩
  · simp [splitGauge, vertex, world]
  obtain ⟨u',hu'⟩ := exists_target s ht hM hd h u
  refine ⟨u', fun v a => small_parts fun j k => ?_⟩
  rw [part_sub, part_kron_mul, part_mul_kron]
  intro z z'
  rw [Matrix.sub_apply]
  exact (split_with_gauge σ hu hu' v a j k z z').2.trans (Real.exp_le_exp.mpr (neg_le_neg hp))
public def periodShift (l : ℂ) (b : ℤ) : ℂ := l + tatePeriod * b
theorem exp_periodShift (l : ℂ) (b : ℤ) :
    Complex.exp (periodShift l b) = Complex.exp l := by
  rw [periodShift, Complex.exp_add, mul_comm tatePeriod, Complex.exp_int_mul, exp_tatePeriod,
      _root_.one_zpow, mul_one]
public def path (A : AffRep I B) (b : I → ℤ) : GL B ℤ := A.gl 1 b
theorem path_inv (A : AffRep I B) (b : I → ℤ) :
    (path A b)⁻¹ = path A (-b) := by simp [path, A.inv_gl]
theorem cast_path (A : AffRep I B) (b : I → ℤ) (R : Type) [CommRing R] :
    glCast R (path A b) = A.gl 1 (fun i => (b i : R)) := by
  rw [glCast, path, A.map_gl, map_one]
  rfl
public def jump (m n : ℕ) (b : I → ℤ) : Equiv.Perm (Pos I n m) :=
  rotate 1 (fun i => b i)
theorem jump_symm (b : I → ℤ) : (jump m n b).symm = jump m n (-b) := by
  simp [jump, rotate_symm]
  rfl
variable {Z : Type} [Fintype Z] [DecidableEq Z]
public def pureSlot (F : Flow Z) (l : ℂ) (b : ℤ) : Blocks (Slot n m) Z ℂ := fun j k =>
  (if j = rot 1 b k then (1:ℂ) else 0) • F.step (periodShift l b)
public def localSlot (F : Flow Z) (l : ℂ) (r : ZMod n → ℤ) (U : Matrix (Slot n m) (Slot n m) ℂ) :
    Blocks (Slot n m) Z ℂ := fun j k =>
  U j k • F.step (periodShift l (r j.1 - r k.1))
public def coherent (r : ZMod n → ℤ) (U : Matrix (Slot n m) (Slot n m) ℂ) : Prop :=
  ∀ j k, U j k ≠ 0 → (r j.1 : ZMod n) - r k.1 = j.1 - k.1
public def frame (A : AffRep I B) (r : ZMod n → ℤ) (_ : Bool) (j : Pos I n m) : GL B ℤ :=
  path A (r ∘ mark j)
theorem frame_diff (A : AffRep I B) (r : ZMod n → ℤ) (v : Bool) (j k : Pos I n m) :
    frame A r (!v) j * (frame A r v k)⁻¹ = path A (r ∘ mark j - r ∘ mark k) := by
  rw [frame, frame, path_inv]
  simp [path, AffRep.mul_gl, sub_eq_add_neg]
namespace Model
variable [Fintype I] [DecidableEq I] (M : Model A L c m)
theorem path_handle (b : I → ℤ) (j : Pos I c.n m) :
    M.world.handle true (jump m c.n b j) =
      glCast _ (path A b) * M.world.handle false j := by
  rw [cast_path]
  simp [world, jump, mark_rotate, AffRep.mul_gl]
theorem action (v : Bool) (b : I → ℤ) :
    M.world.action v (path A b) =
      A.gl 1 (fun i => periodShift (edge L.ell v i) (b i)) := by
  rw [World.action, cast_path, mul_inv_eq_iff_eq_mul]
  simp only [world, A.mul_gl, mul_one, one_mul, Units.val_one, one_smul,
    val_tatePeriodUnit, edge_sub]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodShift, Pi.sub_apply]
  abel
theorem path_reg (v : Bool) (b : I → ℤ) :
    registerMat c (M.world.action v (path A b)).val =
      run (fun i => (flow A c i).step (periodShift (edge L.ell v i) (b i))) := by
  rw [M.action, run_step]
  rfl
theorem ideal (v : Bool) (b : I → ℤ) :
    M.world.ideal v (path A b) (jump m c.n b) =
      thread (fun i => pureSlot (flow A c i) (edge L.ell v i) (b i)) := by
  refine part_ext fun j k => ?_
  rw [part_thread]
  unfold pureSlot
  rw [run_smul, ← M.path_reg]
  change _ = (∏ i, if j i = jump m c.n b k i then (1:ℂ) else 0) • _
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_true_left, Finset.prod_const_one]
  simp only [← funext_iff]
  ext
  by_cases h : j = jump m c.n b k <;> simp [part, World.ideal, h]
theorem frames (v : Bool) (r : ZMod c.n → ℤ)
    (U : I → Matrix (Slot c.n m) (Slot c.n m) ℂ) (hU : ∀ i, coherent r (U i)) :
    ∃ V : Matrix (Pos I c.n m) (Pos I c.n m) ℂ,
    (∀ j k, V j k ≠ 0 →
      glCast _ (frame A r (!v) j * (frame A r v k)⁻¹) =
        M.world.handle (!v) j * (M.world.handle v k)⁻¹) ∧
    M.world.fromFrames v (frame A r) V =
      thread (fun i => localSlot (flow A c i) (edge L.ell v i) r (U i)) := by
  refine ⟨.of fun j k => ∏ i, U i (j i) (k i), ?_, ?_⟩
  · intro j k h
    rw [Matrix.of_apply, Finset.prod_ne_zero_iff] at h
    rw [frame_diff, cast_path]
    simp only [world, AffRep.inv_gl, AffRep.mul_gl, inv_one, mul_one, Units.val_one, one_smul]
    congr 1
    funext i
    rw [Pi.sub_apply, Int.cast_sub, ← sub_eq_add_neg, Pi.sub_apply]
    exact hU i _ _ (h i (Finset.mem_univ _))
  · refine part_ext fun j k => ?_
    rw [part_thread]
    unfold localSlot
    rw [run_smul]
    ext
    simp only [part, World.fromFrames, Matrix.of_apply, frame_diff, M.path_reg]
    rfl
end Model
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Localization ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel
open Matrix MatrixApprox Fourier
variable {Z : Type} [Fintype Z] [DecidableEq Z]
  {n m K L R : ℕ}
public abbrev fringe (L : ℕ) (j : Fin m) : Prop := j.val < L ∨ m ≤ j.val + L
theorem card_fringe (m L : ℕ) : Fintype.card {j : Fin m // fringe L j} ≤ 2 * L := by
  let f (j : Fin m) := if j.val < L then j.val else 2 * L - (m - j.val)
  have hf (j : Fin m) (h : fringe L j) : f j < 2 * L := by
    unfold fringe at h
    unfold f
    split <;> omega
  refine (Fintype.card_le_of_injective
    (fun (j : {j : Fin m // fringe L j}) => (⟨f j, hf j j.property⟩ : Fin (2 * L))) ?_).trans_eq
    (Fintype.card_fin _)
  rintro ⟨j,hj⟩ ⟨k,hk⟩ h
  have h' : f j = f k := congrArg Fin.val h
  apply Subtype.ext
  change j = k
  unfold fringe at hj hk
  unfold f at h'
  split_ifs at h' <;> omega
public def digit (R : ℕ) (j : ZMod n) : ℤ := j.val % R
theorem abs_digit (hR : 0 < R) (j : ZMod n) : |digit R j| < R := by
  have h : (0:ℤ) < R := by positivity
  rw [digit, abs_of_nonneg (Int.emod_nonneg _ h.ne')]
  exact Int.emod_lt_of_pos _ h
section
variable [NeZero n] [NeZero R]
public abbrev bad (K R : ℕ) [NeZero R] (j : ZMod n) : Prop :=
  fringe K ⟨j.val, j.val_lt⟩ ∨
  fringe K ⟨j.val % R, Nat.mod_lt _ (NeZero.pos R)⟩
theorem card_bad (K : ℕ) :
    Fintype.card {j : ZMod n // bad K R j} ≤ 2*K + 2*K * (n/R+1) := by
  rw [Fintype.card_subtype]
  unfold bad
  rw [Finset.filter_or]
  refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ ?_)
  · rw [← Fintype.card_subtype]
    refine le_trans ?_ (card_fringe n K)
    refine Fintype.card_le_of_injective
      (fun j => ⟨⟨j.val.val,j.val.val_lt⟩,j.property⟩) ?_
    intro i j h
    exact Subtype.ext (ZMod.val_injective n (congrArg (fun x => x.val.val) h))
  · rw [← Fintype.card_subtype]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (card_fringe R K))
    let q (j : ZMod n) : Fin (n/R+1) := ⟨j.val / R, Nat.lt_succ_of_le
      (Nat.div_le_div_right j.val_lt.le)⟩
    suffices _ from (Fintype.card_le_of_injective
      (fun j => ((⟨_,j.property⟩, q j.val) : {i : Fin R // fringe K i} × Fin (n/R+1)))
      this).trans_eq (by simp)
    intro i j h
    have h₁ : i.val.val % R = j.val.val % R := congrArg (fun x => x.1.val.val) h
    have h₂ : i.val.val / R = j.val.val / R := congrArg (fun x => x.2.val) h
    refine Subtype.ext (ZMod.val_injective n ?_)
    rw [← Nat.mod_add_div i.val.val R, h₁, h₂, Nat.mod_add_div]
theorem digit_sub {j k : ZMod n} (hk : ¬ bad K R k) {b : ℤ} (hb : b ∈ band K)
    (h : j-k = b) : digit R j - digit R k = b := by
  simp only [bad, fringe, not_or, not_lt, not_le] at hk
  rw [Finset.mem_Icc] at hb
  have hval : (j.val:ℤ) = b + k.val := by
    have : j = ((b + k.val:ℤ):ZMod n) := by simp [sub_eq_iff_eq_add.mp h]
    rw [this, ZMod.val_intCast, Int.emod_eq_of_lt] <;> omega
  rw [digit, hval, ← Int.add_emod_emod, digit, ← Int.natCast_mod, Int.emod_eq_of_lt]
    <;> omega
end
open Complex (exp)
open Mobile (refHom)
public def target (l : ℂ) (j k : ZMod n) : ℂ :=
  exp (l/n) * refHom (tateChar n (j-k))
theorem target_pow [NeZero n] (l : ℂ) (j k : ZMod n) :
    target l j k ^ n = exp l := by
  rw [target, mul_pow, ← map_pow, tateChar_pow, map_one, mul_one,
    ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
theorem target_eq_iff [NeZero n] (l : ℂ) (j k : ZMod n) (b : ℤ) :
    target l j k = exp (periodShift l b / n) ↔ j-k = b := by
  have : exp (tatePeriod * b / n) = refHom (tateChar n b) := by
    rw [tateChar_intCast, map_zpow₀, show refHom (tateRoot n) = exp (tatePeriod / n) from
      coe_tateRoot n, ← Complex.exp_int_mul]
    ring_nf
  rw [target, periodShift, add_div, Complex.exp_add, this,
    mul_right_inj' (Complex.exp_ne_zero _), refHom.injective.eq_iff, (injective_tateChar n).eq_iff]
theorem weight_split (l : ℂ) (j k : ZMod n) (a : Fin n) :
    weight (target l j k) a =
      weight (target l j 0) a * refHom (tateChar n k)^a.val := by
  simp only [weight, target, sub_zero, AddChar.map_sub_eq_div, map_div₀]
  rw [← mul_div_assoc, inv_div, div_eq_mul_inv _ (exp _ * _), mul_pow]
  ring
public abbrev Modes (m : ℕ) := Matrix (Fin m) (Fin m) Entire
variable (F : Flow Z)
public def realize (n : ℕ) (l : ℂ) (A : Modes m) : Blocks (Slot n m) Z ℂ := fun j k =>
  transform F n (target l j.1 k.1) (A j.2 k.2)
theorem realize_sub (n : ℕ) (l : ℂ) (A B : Modes m) :
    flat (realize F n l A) - flat (realize F n l B) = flat (realize F n l (A-B)) := by
  ext; simp [flat, realize]
theorem rank_realize [NeZero n] (l : ℂ) {T : Type} [Fintype T]
    (A : Matrix (Fin m) T Entire) (B : Matrix T (Fin m) Entire) :
    LowRank ((n:ℝ) * Fintype.card T * Fintype.card Z) (flat (realize F n l (A*B))) := by
  let X := Matrix.of fun (i : Slot n m × Z) (q : Fin n × T × Z) =>
    weight (target l i.1.1 0) q.1 *
      F.eval (coord q.1) (A i.1.2 q.2.1) i.2 q.2.2
  let Y := Matrix.of fun (q : Fin n × T × Z) (j : Slot n m × Z) =>
    refHom (tateChar n j.1.1)^q.1.val *
      F.eval (coord q.1) (B q.2.1 j.1.2) q.2.2 j.2
  suffices flat (realize F n l (A*B)) = X * Y by
    rw [this]
    exact (LowRank.mul X Y).mono (by simp [mul_assoc])
  ext i j
  simp only [flat, of_apply, realize, transform_eq, Matrix.sum_apply, Matrix.mul_apply, map_sum,
    Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, Fintype.sum_prod_type, X, Y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [weight_split]
  ring
theorem small_realize [NeZero n] {l : ℂ} {A : Modes m} {B h : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ 2 → ∀ i j, ‖ev x (A i j)‖ ≤ B)
    (he : Real.exp ‖l‖ * (B * F.evalCost) ≤ Real.exp h) :
    MatSmall h (flat (realize F n l A)) := by
  intro i j
  refine (norm_transform_le _ (Real.one_le_exp (norm_nonneg _)) (target_pow ..) ?_
    (fun x hx => hb x hx i.1.2 j.1.2) i.2 j.2).trans he
  rw [← Complex.exp_neg, Complex.norm_exp, Real.exp_le_exp, ← norm_neg l]
  exact Complex.re_le_norm _
theorem path_wave [NeZero n] (l : ℂ) (b : ℤ) (j k : ZMod n) :
    transform F n (target l j k) (wave (periodShift l b)) =
      if j-k = b then F.step (periodShift l b) else 0 := by
  rw [transform_wave _ (by rw [target_pow, exp_periodShift])]
  simp only [target_eq_iff]
public def pathKernel (m : ℕ) (l : ℂ) (b : ℤ) : Modes m :=
  wave (periodShift l b) • (1 : Modes m)
theorem realize_path [NeZero n] (l : ℂ) (b : ℤ) :
    realize F n l (pathKernel m l b) = pureSlot F l b := by
  funext j k
  have he : j = rot 1 b k ↔ j.1 - k.1 = b ∧ j.2 = k.2 := by
    simp [Prod.ext_iff, rot, sub_eq_iff_eq_add]
  by_cases h : j.2 = k.2 <;>
    simp [pureSlot, realize, pathKernel, he, h, path_wave, ite_smul]
public def actual (n m : ℕ) (l : ℂ) (Q : Polynomial ℂ) : Blocks (Slot n m) Z ℂ :=
  realize F n l (kernel m (exp l) Q)
theorem actual_apply (l : ℂ) (Q : Polynomial ℂ) (j k : Slot n m) :
    actual F n m l Q j k =
      block F n (exp l) Q (target l j.1 k.1) j.2 k.2 :=
  transform_kernel ..
public def atX (x : ℂ) (A : Modes m) := A.map (ev x)
@[simp] theorem atX_mul (x : ℂ) (A B : Modes m) :
    atX x (A*B) = atX x A * atX x B := Matrix.map_mul
@[simp] theorem atX_one (x : ℂ) : atX x (1 : Modes m) = 1 := by simp [atX]
theorem atX_ext {A B : Modes m} (h : ∀ x, atX x A = atX x B) : A = B :=
  Matrix.ext fun i j => Entire.ext fun x => congrArg (fun M => M i j) (h x)
public def modal (m : ℕ) (p : Polynomial ℂ) : Modes m :=
  .of fun i j => Entire.poly (cardinal i (p+j.val))
@[simp] theorem atX_modal (x : ℂ) (p : Polynomial ℂ) :
    atX x (modal m p) = V m (p.eval x) := by
  ext; simp [atX, modal, eval_cardinal, V]
theorem rank_fringe [NeZero n] (l : ℂ) {A : Modes m}
    (h : ∀ x i j, ¬ fringe L j → (atX x A * V m x) i j = 0) :
    LowRank ((n:ℝ) * (2*L) * Fintype.card Z) (flat (realize F n l A)) := by
  let B := A * modal m Polynomial.X
  let C := modal m (-Polynomial.X)
  have hz (i j : Fin m) (hj : ¬ fringe L j) : B i j = 0 := by
    refine Entire.ext fun x => ?_
    rw [map_zero]
    change atX x (A * modal m Polynomial.X) i j = 0
    rw [atX_mul, atX_modal, Polynomial.eval_X]
    exact h x i j hj
  have he : A = B * C := by
    exact atX_ext fun x => by simp [B, C, mul_assoc, V_inv]
  let e : {j : Fin m // fringe L j} → Fin m := Subtype.val
  have he' : A = (B.submatrix id e) * (C.submatrix e id) := by
    rw [he]
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (fringe L)]
    suffices (∑ j : {j : Fin m // ¬ fringe L j}, B i j * C j k) = 0 by
      rw [this, add_zero]
      rfl
    exact Finset.sum_eq_zero fun j _ => by rw [hz i j j.property, zero_mul]
  rw [he']
  refine (rank_realize ..).mono ?_
  gcongr
  exact_mod_cast card_fringe m L
variable {E : ℝ}
section
variable (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ)
theorem peeled_diff (i j : Fin m) :
    Differentiable ℂ (fun x => peeled m l Q x i j) := by
  simp only [peeled, Matrix.smul_apply, smul_eq_mul, ← kernel_eval]
  exact (by fun_prop : Differentiable ℂ (fun x => exp (-l*x))).mul (Entire.diff _)
public def averaged (m : ℕ) : Modes m :=
  Matrix.of fun i j =>
    wave l * ⟨average L w.w (fun x => peeled m l Q x i j), by
      change Differentiable ℂ _
      unfold average
      exact Differentiable.fun_sum fun _ _ =>
        (w.diff _).mul ((peeled_diff l Q i j).comp (differentiable_id.add_const _))⟩
theorem ev_averaged (x : ℂ) (i j : Fin m) :
    ev x (averaged w l Q m i j) =
      exp (l*x) * average L w.w (fun y => peeled m l Q y i j) x := rfl
theorem atX_averaged (x : ℂ) :
    atX x (averaged w l Q m) =
      exp (l*x) • (∑ i ∈ Finset.range L, w.w i x • peeled m l Q (x + offset L i)) := by
  ext; simp [atX, ev_averaged, average, Matrix.sum_apply]
theorem atX_kernel (x : ℂ) :
    atX x (kernel m (exp l) Q) = exp (l*x) • peeled m l Q x := by
  rw [peeled, smul_smul, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_smul]
  exact Matrix.ext fun _ _ => kernel_eval ..
theorem averaged_column (x : ℂ) (i j : Fin m) (hj : ¬ fringe L j) :
    (atX x (averaged w l Q m) * V m x) i j = (atX x (kernel m (exp l) Q) * V m x) i j := by
  rw [atX_averaged, atX_kernel, smul_mul_assoc, smul_mul_assoc, Matrix.smul_apply,
    Matrix.smul_apply]
  congr 1
  rw [Finset.sum_mul, Matrix.sum_apply]
  trans (∑ a ∈ Finset.range L, w.w a x) • (peeled m l Q x * V m x) i j
  · rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [smul_mul_assoc, Matrix.smul_apply, peeled_shift]
    have := abs_le.mp (offset_le ha)
    unfold fringe at hj
    constructor <;> omega
  · rw [w.total, one_smul]
end
public def waves (K : ℕ) (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ) : Modes m :=
  .of fun i j => ∑ b ∈ band K, c i j b • wave (periodShift l b)
theorem ev_waves (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ) (i j : Fin m) (x : ℂ) :
    ev x (waves K l c i j) = exp (l*x) * ∑ b ∈ band K, c i j b * freq b x := by
  rw [waves, of_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [map_smul, ev_wave, periodShift, add_mul, Complex.exp_add, smul_eq_mul, freq]
    ring
theorem approx_waves (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ) {B : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B) :
    ∃ c : Fin m → Fin m → ℤ → ℂ, ∀ x : ℂ, ‖x‖ ≤ 2 → ∀ i j,
      ‖ev x ((averaged w l Q m - waves K l c) i j)‖ ≤ Real.exp (‖l‖ * 2) * (B * E) := by
  choose p hp he using fun i j : Fin m => w.approx B _ (peeled_diff l Q i j)
    (fun x hx => hb x hx i j)
  choose c hc using hp
  refine ⟨c, fun x hx i j => ?_⟩
  rw [Matrix.sub_apply, map_sub, ev_averaged, ev_waves, ← mul_sub, ← hc, norm_mul,
      Complex.norm_exp]
  refine mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_))
    (he i j x hx) (norm_nonneg _) (Real.exp_pos _).le
  rw [norm_mul]
  gcongr
theorem near_waves [NeZero n] (w : Averager L K E) (l : ℂ) (Q : Polynomial ℂ) {B h : ℝ}
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B)
    (he : Real.exp ‖l‖ * (Real.exp (‖l‖ * 2) * (B * E) * F.evalCost) ≤ Real.exp h) :
    ∃ c, Near ((n:ℝ) * (2*L) * Fintype.card Z) h
      (flat (actual F n m l Q)) (flat (realize F n l (waves K l c))) := by
  obtain ⟨c,hc⟩ := approx_waves w l Q hb
  refine ⟨c, (Near.of_corrected
    (C := flat (realize F n l (averaged w l Q m))) ?_ ?_).symm⟩
  · rw [← neg_sub, realize_sub]
    exact (small_realize F hc he).neg
  · rw [actual, realize_sub]
    apply rank_fringe
    intro x i j hj
    have hsub (A B : Modes m) : atX x (A-B) = atX x A - atX x B := by
      ext; simp [atX]
    rw [hsub, sub_mul, Matrix.sub_apply, averaged_column _ _ _ _ _ _ hj, sub_self]
public def coeffMat (K R : ℕ) (c : Fin m → Fin m → ℤ → ℂ) :
    Matrix (Slot n m) (Slot n m) ℂ :=
  Matrix.of fun j k =>
    ∑ b ∈ band K,
      if j.1 - k.1 = b ∧ digit R j.1 - digit R k.1 = b then c j.2 k.2 b else 0
theorem coherent_coeffMat (K R : ℕ) (c : Fin m → Fin m → ℤ → ℂ) :
    coherent (digit R) (coeffMat (n := n) K R c) := by
  intro j k h
  rw [coeffMat, Matrix.of_apply] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at hb
  next he => rw [← Int.cast_sub, he.2, he.1]
  next => contradiction
theorem on_frame [NeZero n] [NeZero R] (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ)
    (j k : Slot n m) (hk : ¬ bad K R k.1) :
    realize F n l (waves K l c) j k =
      localSlot F l (digit R) (coeffMat K R c) j k := by
  rw [realize, waves, Matrix.of_apply, map_sum,
      localSlot, coeffMat, Matrix.of_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_smul, path_wave]
  by_cases h : j.1 - k.1 = b
  · simp [h, digit_sub hk hb h]
  · simp [h]
theorem bad_le [NeZero n] [NeZero R] (hR : R ≤ n)
    {e : ℝ} (hK : 6 * (K:ℝ) ≤ e * R) :
    (Fintype.card {j : ZMod n // bad K R j} : ℝ) ≤ e * n := by
  rw [← mul_le_mul_iff_left₀ (by exact_mod_cast NeZero.pos R : (0:ℝ) < R)]
  calc
    _ ≤ 6 * (K:ℝ) * n := by
      norm_cast
      calc
        _ ≤ (2*K + 2*K * (n/R+1)) * R := by gcongr; exact card_bad K
        _ = 2*K * (2*R + n/R*R) := by ring
        _ ≤ 2*K * (2*n + n) := by gcongr; exact Nat.div_mul_le_self _ _
        _ = _ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by ring)
theorem lowRank_cut [NeZero n] [NeZero R] (hR : R ≤ n) {e : ℝ} (hK : 6 * (K:ℝ) ≤ e * R)
    (l : ℂ) (c : Fin m → Fin m → ℤ → ℂ) :
    LowRank (e * Fintype.card (Slot n m × Z))
      (flat (realize F n l (waves K l c)) -
        flat (localSlot F l (digit R) (coeffMat K R c))) := by
  refine (LowRank.of_cols (fun k => bad K R k.1.1) ?_).mono ?_
  · rintro ⟨j,z⟩ ⟨k,z'⟩ h
    rw [Matrix.sub_apply, flat, flat, Matrix.of_apply, Matrix.of_apply, on_frame _ _ _ _ _ h,
      sub_self]
  · let f : {k : Slot n m × Z // bad K R k.1.1} ≃ ({j : ZMod n // bad K R j} × Fin m) × Z :=
      { toFun := fun ⟨((j,i),z), h⟩ => ((⟨j,h⟩,i),z)
        invFun := fun ((⟨j,h⟩,i),z) => ⟨((j,i),z),h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr f]
    simp only [Slot, Fintype.card_prod, ZMod.card, Nat.cast_mul, ← mul_assoc]
    gcongr
    exact bad_le hR hK
theorem localization [NeZero n] [NeZero R] (w : Averager L K E)
    (l : ℂ) (Q : Polynomial ℂ) {B h e : ℝ} (hR : R ≤ n)
    (hL : 4 * (L:ℝ) ≤ e * m) (hK : 12 * (K:ℝ) ≤ e * R)
    (hb : ∀ x : ℂ, ‖x‖ ≤ L → ∀ i j, ‖peeled m l Q x i j‖ ≤ B)
    (he : Real.exp ‖l‖ * (Real.exp (‖l‖ * 2) * (B * E) * F.evalCost) ≤ Real.exp h) :
    ∃ U, coherent (digit R) U ∧
      Near (e * Fintype.card (Slot n m × Z)) h
        (flat (actual F n m l Q)) (flat (localSlot F l (digit R) U)) := by
  obtain ⟨c,hc⟩ := near_waves F (n := n) w l Q hb he
  refine ⟨_, coherent_coeffMat K R c, (hc.trans_lowRank
    (lowRank_cut F hR (e := e/2) (by linarith) l c)).mono ?_ le_rfl⟩
  rw [← sub_nonneg]
  simp only [Slot, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_mul]
  linear_combination (n:ℝ) * (Fintype.card Z : ℝ) / 2 * hL
theorem expPoly_error (t : ℕ) (a z : ℂ) :
    ‖(expPoly t a).eval z - exp (a*z)‖ ≤ (Real.exp) (-t + 4*‖a*z‖) := by
  let f (j : ℕ) := if j < t then (a*z)^j / j.factorial else 0
  have hp : HasSum f ((expPoly t a).eval z) := by
    suffices (expPoly t a).eval z = ∑ j ∈ Finset.range t, f j by
      rw [this]
      exact hasSum_sum_of_ne_finset_zero (fun _ hj => if_neg (mt Finset.mem_range.mpr hj))
    rw [expPoly, eval_pref]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold f
    rw [if_pos (Finset.mem_range.mp hj), mul_pow]
    ring
  rw [Complex.exp_eq_exp_ℂ, Real.exp_add, Real.exp_eq_exp_ℝ]
  refine (hp.sub (NormedSpace.expSeries_div_hasSum_exp (a*z))).norm_le_of_bounded
    ((NormedSpace.expSeries_div_hasSum_exp (4*‖a*z‖)).mul_left (NormedSpace.exp (-(t:ℝ))))
    (fun j => ?_)
  rw [← Real.exp_eq_exp_ℝ]
  unfold f
  split
  · rw [sub_self, norm_zero]; positivity
  next h =>
    rw [zero_sub, norm_neg, norm_div, norm_pow, Complex.norm_natCast,
      mul_pow (4:ℝ), ← mul_div_assoc, ← mul_assoc]
    gcongr
    refine le_mul_of_one_le_left (by positivity) ?_
    have h1 : (Real.exp) 1 ≤ 4 := by
      have h' : (Real.exp) (1/2) ≤ 2 :=
        (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
      rw [show (1:ℝ) = 1/2 + 1/2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1/2)]
    rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_one,
      ← mul_one (t:ℝ), Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 t).trans
      (pow_le_pow_right₀ (by norm_num) (not_lt.mp h))
variable {x α : ℂ}
theorem norm_node (hx : ‖x‖ ≤ m) (j : Fin m) :
    ‖x+j.val‖ ≤ 2 * m := by
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_natCast, two_mul]
  exact add_le_add hx (by exact_mod_cast j.isLt.le)
theorem small_V (hx : ‖x‖ ≤ m) : MatSmall (6*m) (V m x) := by
  intro i j
  exact (norm_cardinal i _).trans (Real.exp_le_exp.mpr (by linarith [norm_node hx j]))
theorem norm_eigenPow {s : ℝ} (hs : 0 ≤ s) (hα : ‖α⁻¹‖ ≤ (Real.exp) s) (j : Fin m) :
    ‖α⁻¹ ^ j.val‖ ≤ (Real.exp) (m*s) := by
  rw [norm_pow, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hα _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hs) j.isLt.le)
theorem dataset_error (hx : ‖x‖ ≤ m) {Q : Polynomial ℂ} {y : ℂ} {a : ℝ}
    (h : ∀ j : Fin m, ‖eig α Q x j - y‖ ≤ (Real.exp) a) :
    MatSmall (a + 13*m) (dataset m α Q x - y • 1) := by
  intro i k
  rw [dataset_sub]
  refine (norm_sum_le_exp (fun j => norm_mul_le_exp
    (norm_mul_le_exp (small_V hx i j) (h j))
    (small_V ((norm_neg _).trans_le hx) j k))).trans ?_
  rw [Fintype.card_fin, Real.exp_le_exp]
  linarith [Real.log_le_self (show (0:ℝ) ≤ m by positivity)]
theorem small_dataset {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ} (hs : 0 ≤ s)
    (hα : ‖α⁻¹‖ ≤ (Real.exp) s) (hd : (d:ℝ) ≤ (Real.exp) A) (hp : Mobile.UnitBound p) (hx : ‖x‖ ≤ m) :
    MatSmall (A + 3*t + (17+s)*m) (dataset m α (param d p) x) := by
  let a := m*s + (A + ((t:ℝ) + (0 + 2*(2*m + t))))
  rw [show A + 3*t + (17+s)*m = a + 13*m by unfold a; ring]
  rw [← sub_zero (dataset _ _ _ _), ← zero_smul ℂ (1 : Matrix (Fin m) (Fin m) ℂ)]
  apply dataset_error hx
  intro j
  rw [eig, sub_zero, param, Polynomial.eval_mul, Polynomial.eval_C]
  apply norm_mul_le_exp (norm_eigenPow hs hα j)
  apply norm_mul_le_exp ((Complex.norm_natCast d).trans_le hd)
  refine (norm_interp_eval (a := 0) (fun i => by simpa using hp i) _).trans ?_
  gcongr
  exact norm_node hx j
theorem norm_exp_inv {s : ℝ} {l : ℂ} (hl : ‖l‖ ≤ s) : ‖(exp l)⁻¹‖ ≤ (Real.exp) s := by
  rw [← Complex.exp_neg]
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by simpa using hl))
theorem small_peeled {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ}
    {l : ℂ} (hl : ‖l‖ ≤ s) (hd : (d:ℝ) ≤ (Real.exp) A) (hp : Mobile.UnitBound p) (hx : ‖x‖ ≤ m) :
    MatSmall (s*m + (A + 3*t + (17+s)*m)) (peeled m l (param d p) x) := by
  intro i j
  rw [peeled, Matrix.smul_apply, smul_eq_mul]
  have hs : 0 ≤ s := (norm_nonneg _).trans hl
  refine norm_mul_le_exp ?_ (small_dataset hs (norm_exp_inv hl) hd hp hx i j)
  refine (Complex.norm_exp_le_exp_norm _).trans ?_
  rw [norm_mul, norm_neg, Real.exp_le_exp]
  gcongr
theorem small_block [NeZero n] {t d : ℕ} {p : Fin t → ℂ} {s A : ℝ} (hs : 0 ≤ s)
    (hm : 2 ≤ (m:ℝ)) (hc : F.evalCost ≤ (Real.exp) m)
    (hα : ‖α⁻¹‖ ≤ (Real.exp) s) {y : ℂ} (hy : y^n = α) (hd : (d:ℝ) ≤ (Real.exp) A)
    (hp : Mobile.UnitBound p) (i j : Fin m) :
    MatSmall (s + ((A + 3*t + (17+s)*m) + m)) (block F n α (param d p) y i j) := by
  rw [← transform_kernel]
  intro z z'
  refine (norm_transform_le F (Real.one_le_exp hs) hy hα (fun x hx => by
      rw [kernel_eval]
      exact small_dataset hs hα hd hp (hx.trans hm) i j) z z').trans ?_
  rw [Real.exp_add s, Real.exp_add _ (m:ℝ)]
  gcongr
theorem eig_error {s : ℝ} {a : ℂ} (ha : ‖a‖ ≤ s) (hx : ‖x‖ ≤ m) (t : ℕ) (j : Fin m) :
    ‖eig (exp a) (expPoly t a) x j - exp (a*x)‖ ≤ (Real.exp) (-t + 9*s*m) := by
  have h : exp (a*x) = (exp a)⁻¹ ^ j.val * exp (a*(x+j.val)) := by
    rw [mul_add, Complex.exp_add, mul_comm a (j.val:ℂ), Complex.exp_nat_mul,
      inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), mul_one]
  rw [eig, h, ← mul_sub]
  have hs := (norm_nonneg _).trans ha
  rw [show -t + 9*s*m = m*s + (-t + 4*(s*(2*m))) by ring]
  refine norm_mul_le_exp (norm_eigenPow hs (norm_exp_inv ha) j)
    ((expPoly_error ..).trans ?_)
  rw [norm_mul]
  gcongr
  exact norm_node hx _
theorem ev_pathKernel (l : ℂ) (b : ℤ) (x : ℂ) (i j : Fin m) :
    ev x (pathKernel m l b i j) = (exp (periodShift l b * x) • (1 : Matrix _ _ ℂ)) i j := by
  by_cases h : i = j <;> simp [h, pathKernel]
theorem good_path [NeZero n] {s : ℝ} {l : ℂ} {b : ℤ} (hl : ‖l‖ ≤ s)
    (hb : ‖periodShift l b‖ ≤ s) (hm : 2 ≤ (m:ℝ)) (hc : F.evalCost ≤ (Real.exp) m) (t : ℕ) :
    Near 0 (s + ((-t + 9*s*m + 13*m) + m))
      (flat (actual F n m l (expPoly t (periodShift l b)))) (flat (pureSlot F l b)) := by
  apply MatSmall.near
  rw [actual, ← realize_path, realize_sub]
  refine small_realize (B := (Real.exp) (-t + 9*s*m + 13*m)) F ?_ ?_
  · intro x hx i j
    rw [Matrix.sub_apply, map_sub, kernel_eval, ev_pathKernel,
      ← exp_periodShift l b, ← Matrix.sub_apply]
    exact dataset_error (hx.trans hm) (eig_error hb (hx.trans hm) t) i j
  · rw [Real.exp_add s, Real.exp_add _ (m:ℝ)]
    have : 0 ≤ F.evalCost := zero_le_one.trans F.evalCost_ge
    gcongr
theorem small_step {s D : ℝ} {a : ℂ} (ha : ‖a‖ ≤ s) (hc : F.evalCost ≤ (Real.exp) D) :
    MatSmall (s*2 + D) (F.step a) := by
  have : F.step a = F.eval 0 (wave a) := by simp [Flow.eval_wave]
  rw [this]
  intro i j
  rw [Real.exp_add]
  refine (F.norm_eval_le (b := (Real.exp) (s*2)) (by simp) ?_ i j).trans
    (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
  intro y hy
  rw [ev_wave]
  have hs : 0 ≤ s := (norm_nonneg _).trans ha
  exact (Complex.norm_exp_le_exp_norm _).trans (by rw [norm_mul]; gcongr)
theorem small_path {s D : ℝ} {l : ℂ} {b : ℤ} (hb : ‖periodShift l b‖ ≤ s)
    (hc : F.evalCost ≤ (Real.exp) D) :
    MatSmall (s*2 + D) (flat (pureSlot (n := n) (m := m) F l b)) := by
  intro i j
  rw [flat, Matrix.of_apply, pureSlot]
  split
  · rw [one_smul]; exact small_step F hb hc _ _
  · simp [(Real.exp_pos _).le]
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Certification ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
open Mobile Matrix MatrixApprox
namespace Thread
open scoped Kronecker
variable {I J Z : Type}
public abbrev Idle (i : I) (J : Type) := {t // t ≠ i} → J
variable [DecidableEq I]
public def unpair (i : I) : ((I → J) × Z) ≃ (Idle i J × J × Z) :=
  (Equiv.prodCongr
    ((Equiv.piSplitAt i (fun _ => J)).trans (Equiv.prodComm _ _))
    (Equiv.refl _)).trans (Equiv.prodAssoc ..)
variable [Fintype I] [DecidableEq J]
public def lift (i : I) (A : Blocks J Z ℂ) : Big (I → J) Z ℂ :=
  ((1 : Matrix (Idle i J) (Idle i J) ℂ) ⊗ₖ flat A).submatrix (unpair i) (unpair i)
theorem part_lift (i : I) (A : Blocks J Z ℂ) (j k : I → J) :
    part (lift i A) j k = if ∀ t, t ≠ i → j t = k t then A (j i) (k i) else 0 := by
  ext z z'
  change (1 : Matrix (Idle i J) (Idle i J) ℂ) (fun t => j t) (fun t => k t)
      * A (j i) (k i) z z' = _
  rw [Matrix.one_apply]
  simp only [funext_iff, Subtype.forall]
  split <;> simp
theorem small_lift (i : I) {A : Blocks J Z ℂ} {a : ℝ} (h : MatSmall a (flat A)) :
    MatSmall a (lift i A) := by
  unfold lift
  apply MatSmall.submatrix
  exact (MatSmall.one.kronecker h).mono (zero_add a).le
variable [Fintype J] [Fintype Z]
theorem near_lift (i : I) {A B : Blocks J Z ℂ} {a r : ℝ}
    (h : Near (r * Fintype.card (J × Z)) a (flat A) (flat B)) :
    Near (r * Fintype.card ((I → J) × Z)) a (lift i A) (lift i B) := by
  unfold lift
  apply Near.submatrix
  refine (h.kronecker_left MatSmall.one).mono ?_ (zero_add a).le
  rw [Fintype.card_congr (unpair i), Fintype.card_prod (α := Idle i J), Nat.cast_mul]
  exact (mul_left_comm ..).le
variable [DecidableEq Z]
theorem part_partial (A : I → Blocks J Z ℂ) {l : List I} (hl : l.Nodup)
    (j k : I → J) :
    part (l.map (fun i => lift i (A i))).prod j k =
      if ∀ t, t ∉ l → j t = k t then
        (l.map (fun i => A i (j i) (k i))).prod else 0 := by
  induction l generalizing j with
  | nil =>
    ext
    simp [part, ← funext_iff, Matrix.one_apply]
    by_cases h : j = k <;> simp [h, Matrix.one_apply]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let m : I → J := Function.update j i (k i)
    have hmi : m i = k i := Function.update_self ..
    have hm (t) (h : t ≠ i) : j t = m t := (Function.update_of_ne h _ _).symm
    rw [List.map_cons, List.prod_cons, part_mul, Finset.sum_eq_single m]
    · have hu : (∀ t, t ∉ l → m t = k t) ↔ (∀ t, t ∉ i::l → j t = k t) := by
        simp only [List.mem_cons, not_or]
        constructor
        · exact fun h t ht => (hm t ht.1).trans (h t ht.2)
        · intro h t ht
          by_cases he : t = i
          · simpa [he] using hmi
          · exact (hm t he).symm.trans (h t ⟨he,ht⟩)
      have hv : l.map (fun t => A t (m t) (k t)) = l.map (fun t => A t (j t) (k t)) := by
        refine List.map_congr_left fun t ht => ?_
        rw [hm t (by rintro rfl; contradiction)]
      simp only [part_lift, if_pos hm, hmi, ih hl, hu, hv, List.map_cons, List.prod_cons]
      split
      · rfl
      · exact mul_zero _
    · intro x _ hx
      rw [part_lift, ih hl]
      split
      next h =>
        rw [if_neg, mul_zero]
        intro h'
        apply hx
        funext t
        by_cases he : t = i
        · subst t; exact (h' i hi).trans hmi.symm
        · exact (h t he).symm.trans (hm t he)
      next => exact zero_mul _
    · simp
theorem lift_thread (A : I → Blocks J Z ℂ) :
    run (fun i => lift i (A i)) = thread A := by
  refine part_ext fun j k => ?_
  rw [part_thread, run, part_partial A (Finset.nodup_toList _), if_pos (by simp)]
  rfl
variable {A B : I → Blocks J Z ℂ} {a r D p : ℝ}
public def loss (I : Type) [Fintype I] (a D : ℝ) : ℝ :=
  Fintype.card I * (a + D + 2)
theorem small (hD : Real.log (Fintype.card ((I → J) × Z)) ≤ D)
    (ha : ∀ i, MatSmall a (flat (A i))) :
    MatSmall (loss I a D) (thread A) := by
  rw [← lift_thread, run]
  refine (MatSmall.list_prod (fun i _ => small_lift i (ha i))).mono ?_
  rw [Finset.length_toList, Finset.card_univ, loss]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem near (hD : Real.log (Fintype.card ((I → J) × Z)) ≤ D) (hd : 0 ≤ D)
    (ha : ∀ i, MatSmall a (flat (A i))) (ha0 : 0 ≤ a) (hp : 0 ≤ p)
    (h : ∀ i, Near (r * Fintype.card (J × Z)) (-(p + loss I a D)) (flat (A i)) (flat (B i))) :
    Near ((Fintype.card I * r) * Fintype.card ((I → J) × Z)) (-p) (thread A) (thread B) := by
  rw [← lift_thread, ← lift_thread, run, run]
  have hc : 0 ≤ a + (p + loss I a D) := by unfold loss; positivity
  refine (Near.list_prod hc
    (fun i _ => (near_lift i (h i)).mono le_rfl (by linarith))
    (fun i _ => small_lift i (ha i))).mono ?_ ?_
  · rw [Finset.length_toList, Finset.card_univ, mul_assoc]
  · rw [Finset.length_toList, Finset.card_univ, loss]
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
end Thread
open Real (exp)
variable {I B : Type} [Fintype B] [DecidableEq B]
    {K : IntermediateField ℚ ℂ} {A : AffRep I B} {L : LogData K I}
    {c : Config} {m : ℕ}
public def probePath (A : AffRep I B) (a : B) : GL B ℤ := path A (A.probe a)
public def probeWind (A : AffRep I B) (v : Bool) (a : B) : I → ℤ :=
  if v then -A.probe a else A.probe a
public def probeLog (A : AffRep I B) (L : LogData K I) (v : Bool) (a : B) (i : I) : ℂ :=
  periodShift (edge L.ell v i) (probeWind A v a i)
public structure Den (L : LogData K I) (d : ℕ) : Prop where
  pos : 0 < d
  cleared {F : Type} [NormedField F] [IsUltrametricDist F] (σ : qbar →+* F) (v : Bool) (i : I) :
    Cleared (integers F) d (σ (alpha L v i))⁻¹
public structure Fixed (A : AffRep I B) (L : LogData K I) (s : ℝ) : Prop where
  ell (v : Bool) (i : I) : ‖edge L.ell v i‖ ≤ s
  alphaBound (σ : qbar →+* ℂ) (v : Bool) (i : I) : ‖(σ (alpha L v i))⁻¹‖ ≤ exp s
  P (v : Bool) : GLBound s (A.gl tatePeriodUnit (vertex L.ell v))
  probe (a : B) : GLBound s (probePath A a)
  probeLog_le (v : Bool) (a : B) (i : I) : ‖probeLog A L v a i‖ ≤ s
  probeReads : ∃ U, MatSmall s U ∧ U * reads A.reader (probePath A) = 1
  frame (b : I → ℤ) : (∀ i, |(b i : ℝ)| ≤ exp (s^110)) → GLBound (s^200) (path A b)
public structure Cover where
  len : ℕ
  freq : ℕ
  prec : ℝ
  width : ℕ
  rank : ℝ
public structure Cover.Valid (C : Cover) (I : Type) [Fintype I] (c : Config) (m : ℕ) : Prop where
  averaging : Nonempty (Fourier.Averager C.len C.freq (exp (-C.prec)))
  len : (C.len : ℝ) ≤ m
  width_pos : 0 < C.width
  width_le : (C.width : ℝ) ≤ exp ((c.s:ℝ)^110)
  level : C.width ≤ c.n
  rankLen : 4 * (C.len:ℝ) ≤ C.rank * m
  rankFreq : 12 * (C.freq:ℝ) ≤ C.rank * C.width
  rank : Fintype.card I * C.rank ≤ c.rankRatio
namespace Model
variable [Fintype I] [DecidableEq I]
section
variable (M : Model A L c m)
public def slotCost (b : ℝ) : ℝ :=
  c.s + ((b + 3*M.t + (17+(c.s:ℝ))*m) + m)
public def peelCost (b : ℝ) : ℝ :=
  (c.s:ℝ)*m + (b + 3*M.t + (17+(c.s:ℝ))*m)
public structure Criteria [NeZero c.n] (C : Cover) (b : ℝ) : Prop where
  hm : 2 ≤ (m:ℝ)
  ht : 0 < M.t
  goodPrec : 0 ≤ c.goodPrec
  fixed : Fixed A L c.s
  den : Den L M.d
  cover : C.Valid I c m
  dim : Real.log (Fintype.card (Pos I c.n m × Joint B c)) ≤ m
  eval (i : I) : (flow A c i).evalCost ≤ exp m
  nonneg : 0 ≤ b
  factor : (M.factor:ℝ) ≤ exp b
  charge : Thread.loss I (M.slotCost b) m ≤ M.H
  goodCost : (c.s:ℝ) + (9*(c.s:ℝ)*m + 13*(m:ℝ)) + m +
    (c.goodPrec + Thread.loss I ((c.s:ℝ)*2+m) m) ≤ M.t
  localCost : (c.s:ℝ) + (c.s:ℝ)*2 + M.peelCost b + m +
    (c.stepPrec M.H + Thread.loss I (M.slotCost b) m) ≤ C.prec
  lower : c.goodPrec ≤ M.H
  upper : M.H ≤ exp ((c.s:ℝ)^40) * c.goodPrec
omit [Fintype I] in
theorem oneMove_ref (u : M.Param → ℂ) (v : Bool) (a : B) (i : I) :
    M.oneMove refHom u v a i =
      Kernel.actual (flow A c i) c.n m (edge L.ell v i) (M.Q u v a i) := by
  funext j k
  rw [oneMove, Kernel.actual_apply, ref_alpha, twist, map_mul, ref_beta]
  rfl
end
namespace Criteria
variable {M : Model A L c m} [NeZero c.n] {C : Cover} {b : ℝ} (h : M.Criteria C b)
include h
theorem small_slot (σ : qbar →+* ℂ) {u : M.Param → ℂ} (hu : UnitBound u)
    (v : Bool) (a : B) (i : I) :
    MatSmall (M.slotCost b) (flat (M.oneMove σ u v a i)) := by
  intro j k
  rw [flat, of_apply, oneMove, Q]
  exact Kernel.small_block _ (by positivity : 0 ≤ (c.s:ℝ)) h.hm (h.eval i)
    (h.fixed.alphaBound σ v i) (by rw [← map_pow, twist_pow]) h.factor
    (fun _ => hu _) _ _ _ _
theorem arch (σ : qbar →+* ℂ) {u : M.Param → ℂ} (hu : UnitBound u) (v : Bool) (a : B) :
    MatSmall M.H (M.world.atPlace σ u v a) := by
  rw [M.atPlace]
  exact (Thread.small h.dim (h.small_slot σ hu v a)).mono h.charge
theorem H_nonneg : 0 ≤ M.H := h.goodPrec.trans h.lower
open Arith in
theorem valid : M.world.Valid where
  P_bound := h.fixed.P
  reader := A.read_mat _
  H_ge := h.lower
  height := by
    refine ⟨_, Emb.light_arch M.H, fun v => v.arch_nonneg h.H_nonneg, (Emb.mean_arch _).le,
      fun v u hu p a => ?_⟩
    unfold Emb.arch
    split
    next he =>
      rcases v with ⟨base,σ⟩
      change base = none at he
      subst base
      exact h.arch _ hu _ _
    next he =>
      have := completedAt.isUltrametricDist he
      exact M.integral _ hu _ _ (fun i => h.den.cleared ..)
theorem exists_probeParam :
    ∃ u, ∀ v a i, M.Q u v a i = expPoly M.t (probeLog A L v a i) :=
  M.exists_Q (M.factor_pos h.den.pos) _ (fun _ _ _ => natDegree_pref _ h.ht)
theorem near_probe {u : M.Param → ℂ}
    (hu : ∀ v a i, M.Q u v a i = expPoly M.t (probeLog A L v a i)) (v : Bool) (a : B) :
    let w := probeWind A v a
    Near (c.moveRank B (Pos I c.n m)) (-c.goodPrec) (M.world.atPlace refHom u v a)
      (M.world.ideal v (path A w) (jump m c.n w)) := by
  dsimp only
  rw [M.ideal, M.atPlace]
  refine (Thread.near (r := 0) (a := (c.s:ℝ)*2 + m) h.dim (by positivity)
    (fun i => Kernel.small_path _ (h.fixed.probeLog_le v a i) (h.eval i))
    (by positivity) h.goodPrec ?_).symm.mono ?_ le_rfl
  · intro i
    rw [zero_mul, M.oneMove_ref, hu]
    exact (Kernel.good_path _ (h.fixed.ell v i) (h.fixed.probeLog_le v a i) h.hm (h.eval i)
      M.t).symm.mono le_rfl (by linarith [h.goodCost])
  · rw [mul_zero, zero_mul, Config.moveRank, Config.rankRatio]
    positivity
theorem good : M.world.Good := by
  obtain ⟨u,hu⟩ := h.exists_probeParam
  refine ⟨probePath A, fun a => jump m c.n (A.probe a), u, h.fixed.probe, h.fixed.probeReads,
    fun a j => M.path_handle _ j, h.near_probe hu false, fun a => ?_⟩
  rw [probePath, path_inv, jump_symm]
  exact h.near_probe hu true a
open Kernel
theorem frame_bound (v : Bool) (j : Pos I c.n m) :
    GLBound c.frameBound (frame A (digit C.width) v j) := by
  apply h.fixed.frame
  intro i
  exact le_trans (by exact_mod_cast (abs_digit h.cover.width_pos _).le) h.cover.width_le
theorem local_slot {u : M.Param → ℂ} (hu : UnitBound u) (v : Bool) (a : B) (i : I) :
    ∃ U, coherent (digit C.width) U ∧
      Near (C.rank * Fintype.card (Slot c.n m × Joint B c))
        (-(c.stepPrec M.H + Thread.loss I (M.slotCost b) m))
        (flat (M.oneMove refHom u v a i))
        (flat (localSlot (flow A c i) (edge L.ell v i) (digit C.width) U)) := by
  obtain ⟨w⟩ := h.cover.averaging
  have : NeZero C.width := ⟨h.cover.width_pos.ne'⟩
  rw [M.oneMove_ref]
  have he := h.fixed.ell v i
  refine localization (B := exp (M.peelCost b)) _ w _ _ h.cover.level h.cover.rankLen
    h.cover.rankFreq (fun x hx => ?_) ?_
  · unfold Q
    exact small_peeled he h.factor (fun _ => hu _) (hx.trans h.cover.len)
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.eval i) (by positivity)) (by positivity)).trans ?_
    simp only [← Real.exp_add, Real.exp_le_exp]
    linarith [h.localCost]
theorem localizes : M.world.Localizes := by
  intro u hu
  refine ⟨_, h.frame_bound, fun v a => ?_⟩
  choose U hU hnear using h.local_slot hu v a
  obtain ⟨V,hV,hf⟩ := M.frames v _ U hU
  refine ⟨V, hV, ?_⟩
  erw [hf, M.atPlace]
  refine (Thread.near h.dim (by positivity) (h.small_slot refHom hu v a) ?_ ?_
    hnear).mono (mul_le_mul_of_nonneg_right h.cover.rank (by positivity)) le_rfl
  · have := h.nonneg
    unfold slotCost
    positivity
  · exact mul_nonneg (Real.exp_pos _).le h.H_nonneg
theorem ready : Ready A L M.world where
  period := rfl
  height := h.upper
  valid := h.valid
  good := h.good
  localizes := h.localizes
  remarks := M.remarks
theorem worlds {N : Model A (LogData.zero K I) c m} {b' : ℝ}
    (h' : N.Criteria C b')
    (hpos : (Fintype.card (Pos I c.n m) : ℝ) ≤ exp c.ℓ)
    (hℓ : 0 ≤ c.ℓ)
    (ht : c.stepPrec M.H + 1 + M.t ≤ N.t) :
    HasWorlds A L c := by
  have : NeZero m := by
    have : 2 ≤ m := by exact_mod_cast h.hm
    exact ⟨by omega⟩
  refine ⟨Pos I c.n m, inferInstance, inferInstance, inferInstance, hpos,
    M.world, N.world, h.ready, h'.ready, ?_⟩
  refine M.splits N (t := ⌊c.stepPrec M.H⌋₊ + 1) (Nat.succ_pos _)
    h.ht h'.den.pos ?_ hℓ ?_
  · have hs : 0 ≤ c.stepPrec M.H := mul_nonneg (Real.exp_pos _).le h.H_nonneg
    exact_mod_cast (add_le_add (add_le_add (Nat.floor_le hs) le_rfl) le_rfl).trans ht
  · push_cast
    exact (Nat.lt_floor_add_one _).le
end Criteria
end Model
open Arith Filter
variable (A L)
theorem exists_den [Finite I] : ∃ d, Den L d := by
  obtain ⟨d,hd,-,hd'⟩ := exists_nat_denom
    (Set.finite_range fun x : Bool × I => (alpha L x.1 x.2)⁻¹)
  refine ⟨d, hd, ?_⟩
  intro F _ _ σ v i
  have h := (hd' (v,i)).map σ.toIntAlgHom
  change IsIntegral ℤ (σ (d * (alpha L v i)⁻¹)) at h
  rw [map_mul, map_natCast, map_inv₀] at h
  exact abv_le_one_of_isIntegral (w := NormedField.toAbsoluteValue F)
    (fun x y => IsUltrametricDist.norm_add_le_max x y) h
theorem reads_det : (reads A.reader (probePath A)).det ≠ 0 := by
  let T : Matrix B B ℤ := .of fun a i => A.mat 1 (A.probe a) A.reader i
  change ((Int.castRingHom ℂ).mapMatrix T).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr A.probe_det
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
private theorem eventually_eval (p : MvPolynomial I ℤ) :
    ∀ᶠ s : ℝ in atTop, ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ exp (s^110)) →
      ‖MvPolynomial.eval b p‖ ≤ exp (s^200) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ‖p‖,
    eventually_ge_atTop ((p.totalDegree:ℝ) + 1)] with s hs hp hd b hb
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hb' (i : I) : ‖b i‖ ≤ exp (s^110) := by simpa [Int.norm_eq_abs] using hb i
  calc
    _ ≤ ‖p‖ * exp (s^110) ^ p.totalDegree :=
      MvPolynomial.norm_eval_le_pow (Real.one_le_exp (by positivity)) hb' _
    _ ≤ exp (s^110) * exp (s^110) ^ p.totalDegree := by
      rw [← pow_one s] at hp
      gcongr
      exact hp.trans ((pow_le_pow_right₀ hs (by decide : 1 ≤ 110)).trans (by
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
    _ ≤ exp (s^200) := by
      rw [mul_comm, ← pow_succ, ← Real.exp_nat_mul, Nat.cast_add_one, Real.exp_le_exp]
      refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ hs (by decide)
theorem eventually_frame :
    ∀ᶠ s : ℝ in atTop, ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ exp (s^110)) →
      GLBound (s^200) (path A b) := by
  have h : ∀ᶠ s : ℝ in atTop, ∀ (i j : B) (b : I → ℤ),
      (∀ k, |(b k : ℝ)| ≤ exp (s^110)) → ‖A.mat 1 b i j‖ ≤ exp (s^200) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_eval (A.mat 1 MvPolynomial.X i j)] with s hs b hb
    simpa [A.map_mat_apply] using hs b hb
  filter_upwards [h] with s hs b hb
  refine ⟨fun i j => hs i j b hb, fun i j => ?_⟩
  rw [path_inv]
  exact hs i j (-b) fun k => by simpa using hb k
theorem eventually_fixed [Finite I] : ∀ᶠ s : ℝ in atTop, Fixed A L s := by
  have he (a : ℝ) : ∀ᶠ s : ℝ in atTop, a ≤ exp s :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hg {F : Type} [CommRing F] [Norm F] (g : GL B F) :
      ∀ᶠ s : ℝ in atTop, GLBound s g := by
    unfold GLBound
    simp only [eventually_and, eventually_all]
    exact ⟨fun _ _ => he _, fun _ _ => he _⟩
  have hm : ∀ᶠ s : ℝ in atTop, MatSmall s (reads A.reader (probePath A))⁻¹ :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => he _
  have hell : ∀ᶠ s : ℝ in atTop, ∀ v i, ‖edge L.ell v i‖ ≤ s :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hl : ∀ᶠ s : ℝ in atTop, ∀ v a i, ‖probeLog A L v a i‖ ≤ s :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => eventually_ge_atTop _
  have ha : ∀ᶠ s : ℝ in atTop, ∀ v i (σ : qbar →+* ℂ), ‖(σ (alpha L v i))⁻¹‖ ≤ exp s := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun i => ?_
    exact (eventually_ge_atTop _).mono fun s hs σ => by
      rw [← map_inv₀]
      exact (norm_map_le _ _).trans (Real.exp_le_exp.mpr hs)
  have hp : ∀ᶠ s : ℝ in atTop, ∀ v, GLBound s (A.gl tatePeriodUnit (vertex L.ell v)) :=
    eventually_all.mpr fun _ => hg _
  have ht : ∀ᶠ s : ℝ in atTop, ∀ a, GLBound s (probePath A a) :=
    eventually_all.mpr fun _ => hg _
  filter_upwards [hm, hell, hl, ha, hp, ht, eventually_frame A] with s hm hell hl ha hp ht hf
  exact ⟨hell, fun σ v i => ha v i σ, hp, ht, hl, ⟨_, hm,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (reads_det A))⟩, hf⟩
open Real (log)
theorem log_scale {n m t r d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {X : ℝ} (hx : 1 ≤ X) (hm : m ≤ t) (ht : 0 < t)
    (hxn : log n ≤ X) (hxd : log d ≤ X) (hxr : log r ≤ X) :
    log (Kernel.scale n m t r d) ≤ 99 * X * t := by
  have hx0 := zero_le_one.trans hx
  have h (j : ℕ) (hj : j ≤ t) : log (binDen n j r) ≤ 16 * X * t := by
    refine (binDen.log_le hn j r).trans ?_
    calc
      _ ≤ 2 * j * X + 7 * j * (X + X) := by gcongr
      _ = 16 * X * j := by ring
      _ ≤ _ := by gcongr
  have p := binDen.pos hn m r
  have q := binDen.pos hn t r
  unfold Kernel.scale
  push_cast
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat]
  have hm' : (m:ℝ) * log d ≤ t * X :=
    (mul_le_mul_of_nonneg_left hxd (by positivity)).trans (by gcongr)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  linarith [h m hm, h t le_rfl, show X ≤ X * t by exact le_mul_of_one_le_right hx0 ht']
theorem log_joint (B : Type) [Fintype B] [DecidableEq B] (c : Config) (hk : 0 < c.k) :
    log (Fintype.card (Joint B c)) ≤
      (3 * Fintype.card B) * (log (200 * Fintype.card B + 1) + log c.k) := by
  have hk' : 1 ≤ (c.k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ log (((c.D B:ℝ)+1)^Fintype.card (B ⊕ B ⊕ B)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast PolyAction.Mon.card_le (B ⊕ B ⊕ B) (c.D B)
    _ ≤ _ := by
      rw [Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
      simp only [Config.D, Fintype.card_sum]
      push_cast
      rw [show (Fintype.card B:ℝ) + (_ + _) = 3 * Fintype.card B by ring]
      gcongr
      rw [add_mul, one_mul]
      gcongr
theorem evalCost_change [DecidableEq I] (i : I) (ℓ : ℝ) :
    (flow A {c with ℓ} i).evalCost = (flow A c i).evalCost := rfl
end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end
end

namespace OAI.MT
public def M9 : Prop := ∀ [OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple], OAI.NumberTheory.Transcendence.Compiler.Principle
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.MT.M9
def H2 : Prop := OAI.MT.M1 → OAI.MT.M2 → OAI.MT.M3 → OAI.MT.M4 → OAI.MT.M5 → OAI.MT.M6 → OAI.MT.M7 → OAI.MT.M8 → OAI.MT.M9 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 h1
end OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
