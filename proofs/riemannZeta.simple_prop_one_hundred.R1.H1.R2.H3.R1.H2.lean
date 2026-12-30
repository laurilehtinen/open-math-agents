import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H1_R2_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
-- Folded single-file step proof (<= 1,850 KiB) combining reduction + child proofs.

section

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

namespace OMAFold.N9e4dba0423e1

open OAI.NumberTheory.ExtendedRiemannHypothesis

def H1 : Prop := Mask.Law
def H2 : Prop := Mask.Law → LocalData.EnvelopeLaw
def H3 : Prop :=
  Price.HeightInput → ∀ (A : Type) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A],
    ∃ H : ColdPrice A, H.ProductFormula

theorem main : H1 → H2 → H3 → OMA.R_riemannZeta_simple_prop_one_hundred_R1_H1_R2_H3_R1.H2 :=
  fun h1 h2 h3 => ⟨h1, h2 h1, h3⟩

end OMAFold.N9e4dba0423e1
end


-- === FOLDED CHILD H1 ===
section

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Count ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open Filter Real Asymptotics
open scoped Topology
variable {X I : Type*} [DecidableEq X] [DecidableEq I]
private theorem block_count (x : X →₀ ℕ) :
    Tendsto (fun n : ℕ => log (Finset.Iic (n • x)).card / n) atTop (𝓝 0) := by
  have h (i) (hi : i ∈ x.support) :
      Tendsto (fun n : ℕ => log (x i * (n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => x i * (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ <| tendsto_natCast_atTop_atTop.const_mul_atTop
        (by have := Finsupp.mem_support_iff.mp hi; positivity)
    apply IsLittleO.tendsto_div_nhds_zero
    apply (isLittleO_log_id_atTop.comp_tendsto ht).trans_isBigO
    refine ((isBigO_refl _ _).const_mul_left _).add
      (isLittleO_const_left.mpr (.inr ?_)).isBigO
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := tendsto_finsetSum x.support h
  rw [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Finsupp.card_Iic, Finsupp.support_smul_eq hn.ne', Nat.cast_prod]
  simp only [Nat.card_Iic, Finsupp.smul_apply, smul_eq_mul, mul_comm n, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one]
  rw [log_prod (by intros; positivity)]
  simp only [div_eq_mul_inv, Finset.sum_mul]
theorem count (d : Deg X I) :
    Tendsto (fun n : ℕ => log (Finset.Iic (n • d)).card / n) atTop (𝓝 0) := by
  have h := (block_count d.1).add (block_count d.2)
  rw [add_zero] at h
  refine h.congr (fun n => ?_)
  have e : Finset.Iic (n • d) = Finset.Iic (n • d.1) ×ˢ Finset.Iic (n • d.2) := by
    ext
    simp only [Finset.mem_Iic, Finset.mem_product]
    rfl
  rw [e, Finset.card_product, Nat.cast_mul, log_mul, add_div]
  all_goals
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, Finset.mem_Iic.mpr le_rfl⟩)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Geometric ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
open Real Filter
open scoped Topology
variable {n : ℕ}
theorem card (n d : ℕ) :
    Nat.card (Word n d) = (n + d - 1).choose d := by
  let s := (Finset.univ : Finset (Fin n))
  let e : Word n d ≃ (s.finsuppAntidiag d) :=
    { toFun w := ⟨Finsupp.equivFunOnFinite.symm w.val, by
        simp [Finset.mem_finsuppAntidiag, s]⟩
      invFun f := ⟨f.val, (Finset.mem_finsuppAntidiag.mp f.property).1⟩
      left_inv _ := ext fun i => by simp
      right_inv _ := Subtype.ext (Finsupp.ext fun i => by simp) }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp [s]
theorem card_pos (hn : 0 < n) (d : ℕ) : 0 < Nat.card (Word n d) := by
  rw [card]
  exact Nat.choose_pos (by omega)
theorem hasSum_card (hn : 0 < n) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) :
    HasSum (fun d : ℕ => Nat.card (Word n d) * q ^ d) ((1 / (1 - q)) ^ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp_rw [card, show ∀ d, m.succ + d - 1 = d + m from by omega, Nat.choose_symm_add]
  rw [div_pow, one_pow]
  exact hasSum_choose_mul_geometric_of_norm_lt_one m (by rwa [norm_of_nonneg hq₀])
theorem card_weight_le (hn : 0 < n) {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (d : ℕ) :
    Nat.card (Word n d) * q ^ d ≤ (1 / (1 - q)) ^ n :=
  le_hasSum (hasSum_card hn hq₀ hq) d (fun _ _ => by positivity)
theorem sharp_card_weight {q B : ℝ} (hq₀ : 0 < q) (hq : q < 1) (hB : 0 < B)
    (h : ∀ n, 0 < n → ∀ d : ℕ, Nat.card (Word n d) * q ^ d ≤ B ^ n) :
    1 / (1 - q) ≤ B := by
  have hid : Tendsto (fun x => x) (𝓝[<] q) (𝓝 q) := tendsto_id'.mpr nhdsWithin_le_nhds
  apply le_of_tendsto (tendsto_const_nhds.div (tendsto_const_nhds.sub hid)
    (sub_ne_zero.mpr hq.ne'))
  filter_upwards [Ioo_mem_nhdsLT hq₀] with x ⟨hx₀, hx⟩
  by_contra! hlt
  obtain ⟨m, _, hm⟩ := exists_nat_pow_near (le_max_left 1 (1 - x / q)⁻¹)
    ((one_lt_div₀ hB).mpr hlt)
  rw [div_pow, lt_div_iff₀' (by positivity)] at hm
  refine hm.not_ge (le_trans (b := B ^ (m + 1) * (1 - x / q)⁻¹) ?_ ?_)
  · have hn : 0 < m + 1 := Nat.succ_pos m
    have hs := hasSum_geometric_of_lt_one (by positivity) ((div_lt_one hq₀).mpr hx)
    refine hasSum_le (fun d => ?_) (hasSum_card hn hx₀.le (hx.trans hq)) (hs.mul_left _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h _ hn d) (by positivity))
    rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hq₀.ne']
  · exact mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
theorem wire_le_iff {r b z : ℝ} (hr : 0 ≤ r) (hb : b < 0) :
    r * log (1 / (1 - exp (b / r))) ≤ z ↔
    ∀ n, 0 < n → ∀ d : ℕ, (r * log (Nat.card (Word n d)) + b * d) / n ≤ z := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_mul, zero_add]
    constructor
    · exact fun h _ _ _ => le_trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hb.le (by positivity)) (by positivity)) h
    · intro h
      simpa using h 1 Nat.zero_lt_one 0
  have hq := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hb hr)
  have hpos : 0 < 1 / (1 - exp (b / r)) := one_div_pos.mpr (sub_pos.mpr hq)
  rw [← le_div_iff₀' hr, log_le_iff_le_exp hpos]
  have key (n) (hn : 0 < n) (d : ℕ) :
      (r * log (Nat.card (Word n d)) + b * d) / n ≤ z ↔
      Nat.card (Word n d) * exp (b / r) ^ d ≤ exp (z / r) ^ n := by
    have := card_pos hn d
    rw [← exp_nat_mul _ n, ← log_le_iff_le_exp (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_exp]
    field_simp
  constructor
  · exact fun h n hn d => (key n hn d).mpr <| le_trans
      (card_weight_le hn (exp_pos _).le hq d) (pow_le_pow_left₀ hpos.le h n)
  · exact fun h => sharp_card_weight (exp_pos _) hq (exp_pos _)
      (fun n hn d => (key n hn d).mp (h n hn d))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.Word
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks ===
section
noncomputable section
open Function
variable {σ τ R : Type*}
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
open MvPowerSeries
def sumIndex : ((σ →₀ ℕ) × (τ →₀ ℕ)) ≃+ (σ ⊕ τ →₀ ℕ) where
  toEquiv := Finsupp.sumFinsuppEquivProdFinsupp.symm
  map_add' x y := by ext i; cases i <;> rfl
@[simp] lemma sumIndex_inl (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inl i) = x.1 i := rfl
@[simp] lemma sumIndex_inr (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inr i) = x.2 i := rfl
lemma sumIndex_zero (i : σ →₀ ℕ) (j : τ →₀ ℕ) : sumIndex (i, j) = 0 ↔ i = 0 ∧ j = 0 := by
  rw [EmbeddingLike.map_eq_zero_iff]
  simp
open Finset in
private lemma antidiag [DecidableEq σ] [DecidableEq τ] [AddCommMonoid R]
    (i : σ →₀ ℕ) (j : τ →₀ ℕ) (f : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) → R) :
    ∑ p ∈ antidiagonal (sumIndex (i, j)), f p =
      ∑ a ∈ antidiagonal i, ∑ b ∈ antidiagonal j,
        f (sumIndex (a.1, b.1), sumIndex (a.2, b.2)) := by
  symm; rw [← sum_product']
  refine sum_equiv ((Equiv.prodProdProdComm ..).trans
    (Equiv.prodCongr sumIndex.toEquiv sumIndex.toEquiv)) ?_ (fun _ _ ↦ rfl)
  simp [← map_add]
section
variable [CommSemiring R]
def sumFn (f : MvPowerSeries (σ ⊕ τ) R) : MvPowerSeries σ (MvPowerSeries τ R) :=
  fun i j ↦ coeff (sumIndex (i, j)) f
def sumEquiv : MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ R) where
  toFun := sumFn
  invFun g k := coeff (sumIndex.symm k).2 (coeff (sumIndex.symm k).1 g)
  left_inv f := by
    ext k
    change f (sumIndex (sumIndex.symm k)) = f k
    rw [sumIndex.apply_symm_apply]
  right_inv g := by
    ext i j
    change g (sumIndex.symm (sumIndex (i, j))).1 (sumIndex.symm (sumIndex (i, j))).2 = g i j
    rw [sumIndex.symm_apply_apply]
  map_add' _ _ := rfl
  map_mul' f g := by
    classical
    apply MvPowerSeries.ext; intro i
    apply MvPowerSeries.ext; intro j
    conv => rhs; rw [coeff_mul, map_sum]; simp only [coeff_mul]
    exact (coeff_mul (sumIndex (i, j)) f g).trans (antidiag ..)
  commutes' r := by
    classical
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    ext i j
    change coeff (sumIndex (i, j)) (C r) = coeff j (coeff i (C (C r)))
    simp only [coeff_C, sumIndex_zero]
    split_ifs <;> simp_all [coeff_C]
lemma ext_blocks {f g : MvPowerSeries σ (MvPowerSeries τ R)}
    (h : ∀ i j, coeff j (coeff i f) = coeff j (coeff i g)) : f = g :=
  ext (fun i ↦ ext (h i))
@[simp] lemma coeff_sumEquiv (f : MvPowerSeries (σ ⊕ τ) R) (i j) :
    coeff j (coeff i (sumEquiv f)) = coeff (sumIndex (i, j)) f := rfl
@[simp] lemma coeff_sumEquiv_symm (f : MvPowerSeries σ (MvPowerSeries τ R)) (i j) :
    coeff (sumIndex (i, j)) (sumEquiv.symm f) = coeff j (coeff i f) := by
  rw [← coeff_sumEquiv, AlgEquiv.apply_symm_apply]
@[simp] lemma sumEquiv_C (x : R) : sumEquiv (σ := σ) (τ := τ) (C x) = C (C x) := by
  simpa [MvPowerSeries.algebraMap_apply] using (sumEquiv (σ := σ) (τ := τ)).commutes x
@[simp] lemma sumEquiv_monomial (i : σ →₀ ℕ) (j : τ →₀ ℕ) (x : R) :
    sumEquiv (monomial (sumIndex (i, j)) x) = monomial i (monomial j x) := by
  classical
  apply ext_blocks; intro k l
  by_cases e : k = i <;> simp [coeff_monomial, e]
lemma sumIndex_single_left (i : σ) (k : ℕ) :
    sumIndex (Finsupp.single i k, (0 : τ →₀ ℕ)) = Finsupp.single (.inl i) k := by
  classical ext x; cases x <;> simp [Finsupp.single_apply]
lemma sumIndex_single_right (i : τ) (k : ℕ) :
    sumIndex ((0 : σ →₀ ℕ), Finsupp.single i k) = Finsupp.single (.inr i) k := by
  classical ext x; cases x <;> simp [Finsupp.single_apply]
@[simp] lemma sumEquiv_X_inl (i : σ) :
    sumEquiv (R := R) (τ := τ) (X (.inl i)) = X i := by
  rw [X, ← sumIndex_single_left, sumEquiv_monomial, X]
  change monomial _ (C 1) = _
  rw [map_one]
@[simp] lemma sumEquiv_X_inr (i : τ) :
    sumEquiv (R := R) (σ := σ) (X (.inr i)) = C (X i) := by
  rw [X, ← sumIndex_single_right, sumEquiv_monomial]
  rfl
@[simp] lemma renameEquiv_C (e : σ ≃ τ) (x : R) : renameEquiv R e (C x) = C x := rename_C ..
@[simp] lemma renameEquiv_X (e : σ ≃ τ) (i) : renameEquiv R e (X i) = X (e i) := rename_X ..
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Split ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
open MvPowerSeries
variable {σ τ R : Type*} [CommSemiring R]
def sumEquivRight :
    MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries τ (MvPowerSeries σ R) :=
  (renameEquiv R (Equiv.sumComm σ τ)).trans sumEquiv
lemma coeff_sumEquivRight (a : MvPowerSeries (σ ⊕ τ) R) (s t) :
    coeff s (coeff t (sumEquivRight a)) = coeff (sumIndex (s, t)) a := by
  rw [sumEquivRight, AlgEquiv.trans_apply, coeff_sumEquiv, renameEquiv_apply]
  let e := Equiv.sumComm σ τ
  have h : (sumIndex (s, t)).embDomain e.toEmbedding = sumIndex (t, s) := by
    rw [Finsupp.embDomain_eq_mapDomain]
    ext i
    obtain ⟨i, rfl⟩ := e.surjective i
    refine (Finsupp.mapDomain_apply e.injective _ i).trans ?_
    cases i <;> rfl
  rw [← h]
  exact coeff_embDomain_rename e.toEmbedding _ _
@[simp] lemma sumEquivRight_X_inl (i : σ) :
    sumEquivRight (X (Sum.inl i) : MvPowerSeries (σ ⊕ τ) R) = C (X i) := by
  simp [sumEquivRight]
@[simp] lemma sumEquivRight_X_inr (j : τ) :
    sumEquivRight (X (Sum.inr j) : MvPowerSeries (σ ⊕ τ) R) = X j := by
  simp [sumEquivRight]
@[simp] lemma sumEquivRight_C (r : R) :
    sumEquivRight (C r : MvPowerSeries (σ ⊕ τ) R) = C (C r) := by
  simp [sumEquivRight]
private lemma map_inl (s : σ →₀ ℕ) :
    s.mapDomain Sum.inl = sumIndex (s, (0 : τ →₀ ℕ)) := by
  ext (i|i)
  · exact Finsupp.mapDomain_apply Sum.inl_injective _ i
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
@[simp] lemma sumEquivRight_rename_inl [Finite σ] (a : MvPowerSeries σ R) :
    sumEquivRight (τ := τ) (rename Sum.inl a) = C a := by
  classical
  apply ext_blocks
  intro t s
  rw [coeff_sumEquivRight, coeff_rename, coeff_C]
  split
  · subst t
    rw [Finset.sum_eq_single s]
    · simp [map_inl]
    · simp [map_inl]
  · rw [map_zero]
    rw [Finset.sum_eq_zero]
    simp [map_inl]
    grind
private lemma map_inr (t : τ →₀ ℕ) :
    t.mapDomain Sum.inr = sumIndex ((0 : σ →₀ ℕ), t) := by
  ext (i|i)
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  · exact Finsupp.mapDomain_apply Sum.inr_injective _ i
@[simp] lemma sumEquivRight_rename_inr [Finite τ] (a : MvPowerSeries τ R) :
    sumEquivRight (σ := σ) (rename Sum.inr a) = map C a := by
  classical
  apply ext_blocks
  intro t s
  rw [coeff_sumEquivRight, coeff_rename, coeff_map, coeff_C]
  split
  · subst s
    rw [Finset.sum_eq_single t]
    · simp [map_inr]
    · simp [map_inr]
  · rw [Finset.sum_eq_zero]
    simp [map_inr]
    grind
lemma coeff_block_mul [Finite σ] [Finite τ] (s t)
    (a : MvPowerSeries σ R) (b : MvPowerSeries τ R) :
    coeff (sumIndex (s, t)) (rename Sum.inl a * rename Sum.inr b) =
      coeff s a * coeff t b := by
  rw [← coeff_sumEquivRight, map_mul, sumEquivRight_rename_inl,
    sumEquivRight_rename_inr, coeff_C_mul, coeff_map, coeff_mul_C]
end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient ===
section
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem coeff_add_apply (m : σ →₀ ℕ) (p q : MvPolynomial σ R) :
    coeff m (p + q) = coeff m p + coeff m q := by
  simp [coeff]
@[simp] theorem coeff_zero_apply (m : σ →₀ ℕ) : coeff m (0 : MvPolynomial σ R) = 0 := by
  simp [coeff]
theorem coeff_X_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ) :
    coeff m (X i : MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m
@[simp]
theorem coeff_monomial_apply [DecidableEq σ] (m n : σ →₀ ℕ) (a : R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
theorem coeff_mul_apply [DecidableEq σ] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (p * q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, coeff ij.1 p * coeff ij.2 q :=
  coeff_mul p q m
theorem coeff_smul_apply {S : Type*} [SMulZeroClass S R]
    (m : σ →₀ ℕ) (a : S) (p : MvPolynomial σ R) :
    coeff m (a • p) = a • coeff m p :=
  coeff_smul m a p
theorem coeff_neg_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p : MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p
theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]
theorem coeff_one_apply [DecidableEq σ] (m : σ →₀ ℕ) :
    coeff m (1 : MvPolynomial σ R) = if 0 = m then 1 else 0 :=
  coeff_one m
theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
theorem coeff_sum_apply {I : Type*} (s : Finset I) (f : I → MvPolynomial σ R)
    (m : σ →₀ ℕ) : coeff m (∑ i ∈ s, f i) = ∑ i ∈ s, coeff m (f i) :=
  coeff_sum s f m
theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p
theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p
end MvPolynomial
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
def choose (n k : σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose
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
def hasseSeries : MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i) + X i
@[simp] theorem hasseSeries_C (a : R) :
    hasseSeries (C a : MvPolynomial σ R) = C (C a) := aeval_C ..
@[simp] theorem hasseSeries_X (i : σ) :
    hasseSeries (X i : MvPolynomial σ R) = C (X i) + X i := aeval_X ..
def hasse (k : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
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
def translate (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i) + X i
variable (a b : σ → R)
@[simp] theorem translate_X (i : σ) : translate a (X i) = C (a i) + X i :=
  bind₁_X_right ..
@[simp] theorem translate_C (c : R) : translate a (C c) = C c := bind₁_C_right ..
@[simp] theorem translate_zero :
    translate (0 : σ → R) = AlgHom.id R _ := by ext; simp
theorem translate_add : translate (a + b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm, add_assoc]
theorem translate_translate : translate a (translate b p) = translate (a + b) p := by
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

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Slices ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Slices
open MvPowerSeries WithPiTopology
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
variable {K X Y : Type} [CommSemiring K]
def embed :
    MvPolynomial Y (MvPowerSeries X K) →+* MvPowerSeries (X ⊕ Y) K :=
  sumEquivRight.symm.toAlgHom.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom
def slice (F : MvPowerSeries (X ⊕ Y) K) (e : Y →₀ ℕ) : MvPowerSeries X K :=
  coeff e (sumEquivRight F)
lemma coeff_flat (F : MvPowerSeries (X ⊕ Y) K) (d : X →₀ ℕ) (e : Y →₀ ℕ) :
    coeff (d.sumElim e) F = coeff d (slice F e) :=
  (coeff_sumEquivRight F d e).symm
lemma sumEquivRight_embed (p : MvPolynomial Y (MvPowerSeries X K)) :
    sumEquivRight (embed p) = ↑p :=
  sumEquivRight.apply_symm_apply _
lemma slice_embed (p : MvPolynomial Y (MvPowerSeries X K)) (e : Y →₀ ℕ) :
    slice (embed p) e = MvPolynomial.coeff e p := by
  rw [slice, sumEquivRight_embed]
  rfl
lemma embed_X (y : Y) :
    embed (X := X) (K := K) (MvPolynomial.X y) = MvPowerSeries.X (.inr y) := by
  apply sumEquivRight.injective
  rw [sumEquivRight_embed, MvPolynomial.coe_X, sumEquivRight_X_inr]
lemma embed_C [Finite X] (p : MvPowerSeries X K) :
    embed (Y := Y) (MvPolynomial.C p) = rename Sum.inl p := by
  apply sumEquivRight.injective
  rw [sumEquivRight_embed, MvPolynomial.coe_C, sumEquivRight_rename_inl]
lemma slice_mul_rename [Finite X]
    (F : MvPowerSeries (X ⊕ Y) K) (p : MvPowerSeries X K) (e : Y →₀ ℕ) :
    slice (F * rename Sum.inl p) e = slice F e * p := by
  rw [slice, map_mul, sumEquivRight_rename_inl, coeff_mul_C, slice]
variable [TopologicalSpace K]
lemma hasSum_slice (F : MvPowerSeries (X ⊕ Y) K) :
    HasSum (fun e => embed (MvPolynomial.monomial e (slice F e))) F := by
  classical
  rw [hasSum_iff_hasSum_coeff]
  intro i
  obtain ⟨⟨d, e⟩, rfl⟩ := sumIndex.surjective i
  rw [show sumIndex (d, e) = d.sumElim e from rfl]
  simp only [coeff_flat, slice_embed, MvPolynomial.coeff_monomial]
  let f n := coeff d (if n = e then slice F n else 0)
  rw [show coeff d (slice F e) = f e by simp [f]]
  exact hasSum_single (f := f) e fun n hn => by simp [f, hn]
def HasShift (a : Y → MvPowerSeries X K) (F G : MvPowerSeries (X ⊕ Y) K) : Prop :=
  HasSum (fun e =>
    embed (MvPolynomial.translate a (MvPolynomial.monomial e (slice F e)))) G
namespace HasShift
lemma of_poly (a : Y → MvPowerSeries X K) (p : MvPolynomial Y (MvPowerSeries X K)) :
    HasShift a (embed p) (embed (MvPolynomial.translate a p)) := by
  simp only [HasShift, slice_embed]
  have h := congrArg (fun q => embed (MvPolynomial.translate a q)) (MvPolynomial.as_sum p)
  simp only [map_sum] at h
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun e he => ?_
  simp only [MvPolynomial.mem_support_iff, not_not] at he
  simp [he]
variable [Finite X] {a : Y → MvPowerSeries X K}
lemma of_continuous (f : MvPowerSeries (X ⊕ Y) K →+* MvPowerSeries (X ⊕ Y) K)
    (hf : Continuous f)
    (hc : ∀ p, f (rename Sum.inl p) = rename Sum.inl p)
    (hx : ∀ y, f (MvPowerSeries.X (.inr y)) = MvPowerSeries.X (.inr y) + rename Sum.inl (a y))
    (F : MvPowerSeries (X ⊕ Y) K) : HasShift a F (f F) := by
  have h (p) : embed (MvPolynomial.translate a p) = f (embed p) := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.translate_C, embed_C, hc]
    | add _ _ i j => simp only [map_add, i, j]
    | mul_X _ _ i =>
      simp only [map_mul, i, MvPolynomial.translate_X, map_add, embed_X, embed_C, hx, add_comm]
  exact ((hasSum_slice F).map f hf).congr_fun fun _ => h _
lemma coeff_formula {F G : MvPowerSeries (X ⊕ Y) K} (h : HasShift a F G)
    (d : X →₀ ℕ) (e : Y →₀ ℕ) :
    HasSum (fun j =>
      coeff (d.sumElim (e + j)) (F * rename Sum.inl (j.prod fun y n => a y ^ n)) *
        ((e + j).choose e : K)) (coeff (d.sumElim e) G) := by
  have hs := hasSum_iff_hasSum_coeff.mp h (d.sumElim e)
  simp only [coeff_flat, slice_embed, MvPolynomial.coeff_translate_monomial] at hs
  simp only [coeff_flat, slice_mul_rename]
  refine (((add_right_injective e).hasSum_iff ?_).mpr hs).congr_fun (fun j => ?_)
  · intro i hi
    have hle : ¬ e ≤ i := fun h => hi ⟨i - e, add_tsub_cancel_of_le h⟩
    rw [Finsupp.choose_eq_zero_iff.mpr hle]
    simp
  · rw [Function.comp_apply, add_tsub_cancel_left, mul_assoc, ← nsmul_eq_mul, map_nsmul,
      nsmul_eq_mul, mul_comm]
end HasShift
end OAI.NumberTheory.ExtendedRiemannHypothesis.Slices
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' X Y K : Type} {V : View S X} {W : View S Y}
theorem Has.exists_extend {A : Type*} [Nonempty A] {s : S}
    {f : X → Y} {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' : Y → A, W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  classical
  let e (y : Y) : Quotient (W.setoid s) := W.encode y s
  have he (y z : Y) : e y = e z ↔ W.rel s y z := W.rel_layout_encode ..
  let k (q : Quotient (W.setoid s)) : A :=
    if hq : ∃ x, e (f x) = q then g hq.choose else Classical.ofNonempty
  refine ⟨fun y => k (e y), fun _ _ h => congrArg k ((he ..).mpr h), ?_⟩
  intro x
  have hx : ∃ x', e (f x') = e (f x) := ⟨x, rfl⟩
  exact (dif_pos hx : k (e (f x)) = g hx.choose).trans (h ((he ..).mp hx.choose_spec))
section Monoid
variable [CommMonoid K] {T U : X → K}
theorem Pure.congr (h : V.Pure T) (e : ∀ x, T x = U x) : V.Pure U :=
  funext e ▸ h
theorem pure_const (V : View S X) (c : K) : V.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ => has_const .., by simp⟩
theorem Has.pure {s : S} (h : V.Has s T) : V.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h e
  · rfl
theorem Pure.mul (h : V.Pure T) (k : V.Pure U) :
    V.Pure (fun x => T x * U x) := by
  classical
  obtain ⟨s, c, f, hf, he⟩ := h
  obtain ⟨t, d, g, hg, he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i e, hg i e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp
theorem pure_prod {I : Type*} {s : Finset I} {T : I → X → K}
    (h : ∀ i ∈ s, V.Pure (T i)) : V.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using V.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem Pure.pow (h : V.Pure T) (n : ℕ) : V.Pure (fun x => T x ^ n) := by
  induction n with
  | zero => simpa using V.pure_const (1 : K)
  | succ n ih => simpa only [pow_succ] using ih.mul h
theorem Pure.mono (h : V.Pure T) {V' : View S X} (he : V ≤ V') : V'.Pure T := by
  obtain ⟨s, c, f, hf, e⟩ := h
  exact ⟨s, c, f, fun i => (hf i).mono he, e⟩
theorem Pure.comap (h : V.Pure T) (f : Y → X) :
    (V.comap f).Pure (fun y => T (f y)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, c, fun i y => g i (f y), fun i => (hg i).comap f, fun y => e (f y)⟩
theorem Pure.pull (h : V.Pure T) {f : Y → X} (hf : V.comap f ≤ W) :
    W.Pure (fun y => T (f y)) :=
  (h.comap f).mono hf
theorem Pure.exists_extend {f : X → Y} (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  refine ⟨fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [e, fun i => (hg' i).2 x]
theorem Pure.map (h : V.Pure T) (p : S → S') : (V.map p).Pure T := by
  obtain ⟨s, c, g, hg, e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map p).pure)
theorem Pure.tmul (h : V.Pure T) {U : Y → K} (k : W.Pure U) :
    (V.prod W).Pure (tmul T U) :=
  ((h.comap Prod.fst).mono le_sup_left).mul ((k.comap Prod.snd).mono le_sup_right)
theorem pure_tpi {I : Type} [Fintype I] {A : I → Type} {V : ∀ i, View S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (V i).Pure (T i)) : (pi V).Pure (tpi T) :=
  pure_prod (fun i _ => ((h i).comap (fun x : ∀ i, A i => x i)).mono (le_join _ i))
theorem Pure.hom {K' : Type} [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : V.Pure T) (f : F) : V.Pure (fun x => f (T x)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).comp f,
    fun x => by simp only [e, map_mul, _root_.map_prod]⟩
end Monoid
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : W.comap f ≤ V) (hg : W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        simp [h]
    simp only [one_mul, Finset.prod_boole, he]
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
theorem pure_view_iff {S X K : Type} [CommMonoid K] [Finite X] (L : Layout S X) (T : X → K) :
    L.view.Pure T ↔ L.Pure T := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.IResAPI ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S X Y Z K : Type} [CommRing K] {R : Subring K}
  {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {T : X → K} {U : Y → K} {V : Z → K}
theorem ires_iff [Fintype X] :
    L.IRes R T M U ↔ ∃ f : X × Y → R,
      (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x, y) := by
  simp only [IRes, finsum_eq_sum_of_fintype]
theorem IRes.trans [Finite X] [Finite Y]
    (h : L.IRes R T M U) (k : M.IRes R U N V) : L.IRes R T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [ires_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
theorem IRes.res (h : L.IRes R T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h
  exact ⟨_, hf.hom R.subtype, e⟩
theorem ires_top : L.IRes ⊤ T M U ↔ L.Res T M U := by
  refine ⟨IRes.res, ?_⟩
  rintro ⟨_, hf, e⟩
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ⟨_, hf.hom i, e⟩
theorem IRes.map {S' : Type} (h : L.IRes R T M U) (p : S → S') :
    (L.map p).IRes R T (M.map p) U := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, by rw [← map_prod]; exact hf.map p, e⟩
theorem IRes.pull [Finite X] (R : Subring K) (T : X → K)
    {f : Y → X} (hf : M.Local L f) : L.IRes R T M (fun y => T (f y)) := by
  classical
  let := Fintype.ofFinite X
  refine ires_iff.mpr ⟨_, pure_eq (L.local_fst M) (hf.comp (L.local_snd M)), fun y => ?_⟩
  simp [apply_ite (fun x : R => (x : K))]
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Restrictions ===
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis View
variable {S X Y Z K : Type} [CommRing K]
theorem ires_push_kernel [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} {L : Layout S Y} {M : Layout S Z} {f : X → Y}
    {T : X → K} {U : Z → K} {k : X × Z → R}
    (hk : ((L.view.comap f).prod M.view).Pure k)
    (h : ∀ z, U z = ∑ x, T x * k (x, z)) :
    L.IRes R (push f T) M U := by
  let := Fintype.ofFinite Y
  change ((L.prod M).view.comap (Prod.map f id)).Pure k at hk
  obtain ⟨k', hk', h'⟩ := hk.exists_extend
  refine ires_iff.mpr ⟨k', hk', fun z => ?_⟩
  rw [sum_push_mul, h]
  exact Finset.sum_congr rfl fun x _ => congrArg (fun c : R => T x * (c : K)) (h' (x, z)).symm
theorem ires_push_push [Finite X] [Finite Y] [Finite Z]
    (R : Subring K) {L : Layout S Y} {M : Layout S Z} {f : X → Y} {g : X → Z}
    (T : X → K) (h : M.view.comap g ≤ L.view.comap f) :
    L.IRes R (push f T) M (push g T) := by
  classical
  let := Fintype.ofFinite X
  apply ires_push_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq M.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro z
    rw [push_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = z <;> simp [hx]
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
variable {S X Y Z K : Type} [CommRing K]
section
variable [Finite X] [Finite Y] {R : Subring K} {V : View S X} {W : View S Y}
theorem ires_to_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : V ≤ L.view.comap f) :
    L.IRes R (push f T) V.layout (V.expand T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])
theorem ires_of_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : L.view.comap f ≤ V) :
    V.layout.IRes R (V.expand T) L (push f T) :=
  Layout.ires_push_push R T (by rwa [comap_encode])
theorem IRes.trans {T : X → K} {U : Y → K} {P : View S Z} {u : Z → K}
    (h : V.IRes R T W U) (k : W.IRes R U P u) : V.IRes R T P u :=
  Layout.IRes.trans h k
theorem ires_mono (R : Subring K) (T : X → K) {V' : View S X} (h : V' ≤ V) :
    V.IRes R T V' T :=
  ires_of_expand R T V'.layout V'.encode (by rwa [comap_encode])
theorem ires_refl (R : Subring K) (V : View S X) (T : X → K) : V.IRes R T V T :=
  ires_mono R T le_rfl
theorem ires_push (R : Subring K) (T : X → K) (f : X → Y) (h : W.comap f ≤ V) :
    V.IRes R T W (push f T) := by
  unfold IRes expand
  rw [push_push]
  exact ires_of_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)
theorem ires_of_push (R : Subring K) (T : X → K) (f : X → Y) (h : V ≤ W.comap f) :
    W.IRes R (push f T) V T := by
  unfold IRes expand
  rw [push_push]
  exact ires_to_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)
theorem ires_equiv (R : Subring K) {T : X → K} {U : Y → K}
    (e : X ≃ Y) (h : W.comap e ≤ V) (hT : ∀ x, U (e x) = T x) :
    V.IRes R T W U := by
  have hU : U = push e T := by simp [← funext hT, push_equiv, Function.comp_def]
  rw [hU]
  exact ires_push R T e h
theorem ires_mul (T : X → K) {m : X → R} (hm : V.Pure m) :
    V.IRes R T V (fun x => T x * m x) := by
  classical
  let := Fintype.ofFinite X
  apply Layout.ires_push_kernel
    (k := fun p => m p.1 * if V.encode p.1 = p.2 then 1 else 0)
  · rw [comap_encode]
    exact (hm.pull le_sup_left).mul (pure_eq V.layout.separates_view
      (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1) le_sup_right)
  · intro z
    rw [expand, push_apply]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : V.encode x = z <;> simp [hx]
theorem IRes.map {T : X → K} {U : Y → K} {S' : Type}
    (h : V.IRes R T W U) (p : S → S') :
    (V.map p).IRes R T (W.map p) U :=
  Layout.IRes.trans
    (ires_of_expand R T (V.layout.map p) V.encode
      (by rw [Layout.view_map, comap_map, comap_encode]))
    ((Layout.IRes.map h p).trans
      (ires_to_expand R U (W.layout.map p) W.encode
        (by rw [Layout.view_map, comap_map, comap_encode])))
end
theorem ires_append [Finite X] [Finite Y] {R : Subring K} {V : View S X}
    (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    V.IRes R T (V.prod L.view) (fun p => T p.1 * k p) := by
  classical
  let := Fintype.ofFinite X
  let M := V.layout.prod L
  let g := Prod.map V.encode (id : Y → Y)
  have hg : M.view.comap g = V.prod L.view := by
    apply View.ext; intro _ _ _
    simp [M, g]
  refine Layout.IRes.trans ?_ (ires_to_expand R _ M g hg.ge)
  apply Layout.ires_push_kernel
    (k := fun p => k (p.1, p.2.2) * if V.encode p.1 = p.2.1 then 1 else 0)
  · rw [comap_encode]
    apply Pure.mul
    · exact hk.pull (fun _ _ _ h => ⟨h.1, h.2.2⟩)
    · exact pure_eq V.layout.separates_view
        (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1)
        (fun _ _ _ h => h.2.1)
  · rintro ⟨x, y⟩
    rw [push_prod_left, push_apply]
    exact Finset.sum_congr rfl fun a _ => by by_cases ha : V.encode a = x <;> simp [ha]
theorem ires_kernel_image [Fintype X] [Finite Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : W.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    V.IRes R T (W.prod L.view) U := by
  have e : U = push (Prod.map f id) (fun p => T p.1 * k p) := by
    funext ⟨y, z⟩
    rw [push_prod_left, push_apply_filter]
    exact h y z
  rw [e]
  exact (ires_append T hk).trans (ires_push R _ _ (prod_mono hf le_rfl))
theorem ires_kernel [Finite X] [Fintype Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (W.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    (V.prod W).IRes R T (V.prod L.view) U := by
  classical
  let := Fintype.ofFinite X
  apply ires_kernel_image (f := Prod.fst) (k := fun p => k (p.1.1, p.1.2, p.2))
    le_sup_left (hk.pull (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩))
  intro x z
  rw [← push_apply_filter Prod.fst _ x, push_fst]
  exact h x z
theorem ires_center_comap [Zero S] [Finite X] [Finite Y] (R : Subring K)
    (V : View S X) (f : Y → X) (T : X → K) :
    V.center.IRes R T (V.comap f).center (T ∘ f) := by
  classical
  let := Fintype.ofFinite Y
  let k (p : X × Y) : R := if f p.2 = p.1 then 1 else 0
  have hk : (V.center.prod (Layout.atom 0 Y).view).Pure k := by
    apply Has.pure (s := 0)
    intro p q h
    exact congrArg k (Prod.ext (h.1.2 rfl) (h.2 rfl))
  apply (ires_append T hk).trans
  have e : (fun p => T p.1 * k p) = push (fun y => (f y, y)) (T ∘ f) := by
    funext ⟨x, y⟩
    rw [push_apply, Finset.sum_eq_single y]
    · by_cases h : f y = x <;> simp [k, h]
    · intro b _ hb; simp [hb]
    · simp
  rw [e]
  exact ires_of_push R _ _ fun _ _ _ h => ⟨h.1.1, h.2⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis View
variable {S X Y K : Type} [CommRing K] [Finite X] [Finite Y] {R : Subring K}
theorem ires_expand (R : Subring K) (L : Layout S X) (T : X → K) :
    L.IRes R T L.view.layout (L.view.expand T) := by
  simpa only [push_id] using ires_to_expand R T L id (V := L.view) le_rfl
theorem ires_of_expansion (R : Subring K) (L : Layout S X) (T : X → K) :
    L.view.layout.IRes R (L.view.expand T) L T := by
  simpa only [push_id] using ires_of_expand R T L id (V := L.view) le_rfl
theorem ires_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.IRes R T M.view U ↔ L.IRes R T M U := by
  unfold View.IRes
  exact ⟨fun h => (ires_expand ..).trans (h.trans (ires_of_expansion ..)),
         fun h => (ires_of_expansion ..).trans (h.trans (ires_expand ..))⟩
theorem res_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.Res T M.view U ↔ L.Res T M U :=
  ires_view_iff.trans ires_top
end OAI.NumberTheory.Transcendence.Tensor.Layout
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hyperbolic ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real Filter Set
open scoped Topology
def axis (t x : ℝ) : ℝ := 1 / (4 * t ^ 2 * sinh (x / (2 * t)) ^ 2)
def tail (t x : ℝ) : ℝ := (1 / (exp (x / t) - 1)) / t
def potential (t x : ℝ) : ℝ := -log (1 - exp (-(x / t)))
variable {t x : ℝ}
theorem kernel_nonneg (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ kernel t x := by
  unfold kernel
  have : 0 ≤ sinh (x / (2 * t)) := sinh_nonneg_iff.mpr (by positivity)
  positivity
theorem hasDerivAt_neg_axis (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -axis t x) (2 * π * x * kernel t x) x := by
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! ((hasDerivAt_const x (1 : ℝ)).div
    (((((hasDerivAt_id' x).div_const (2 * t)).sinh).fun_pow 2).const_mul (4 * t ^ 2))
    (by dsimp; positivity)).neg using 1
  unfold kernel
  field_simp
  ring
theorem hasDerivAt_neg_tail (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -tail t x) (axis t x) x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  have hs : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr (by positivity)
  convert! (((hasDerivAt_const x (1 : ℝ)).div
    (((hasDerivAt_id' x).div_const t).exp.sub_const 1) he.ne').div_const t).neg using 1
  unfold axis
  field_simp
  rw [sinh_eq, exp_neg, show exp (x / t) = exp (x / (2 * t)) ^ 2 by
    rw [← exp_nat_mul]; congr 1; ring]
  field_simp
  ring
theorem tail_nonneg (ht : 0 < t) (hx : 0 < x) : 0 ≤ tail t x := by
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  unfold tail
  positivity
theorem hasDerivAt_neg_potential (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun x => -potential t x) (tail t x) x := by
  have h : 0 < x / t := by positivity
  have he : 0 < exp (x / t) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
  have he' : 0 < 1 - exp (-(x / t)) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
  simp only [potential, neg_neg]
  convert! (((hasDerivAt_id' x).div_const t).neg.exp.const_sub 1).log he'.ne' using 1
  unfold tail
  dsimp
  field_simp
  rw [exp_neg]
  field_simp
theorem tendsto_axis (ht : 0 < t) : Tendsto (axis t) atTop (𝓝 0) := by
  have hs : Tendsto sinh atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact self_le_sinh_iff.mpr hx
  refine tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) ?_)
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (hs.comp (tendsto_id.atTop_div_const (by positivity)))
theorem tendsto_tail (ht : 0 < t) : Tendsto (tail t) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right _ (-1) (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const ht)))
  unfold tail
  simpa [sub_eq_add_neg] using h.div_const t
theorem tendsto_potential (ht : 0 < t) : Tendsto (potential t) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const ht))
  unfold potential
  simpa using ((h.const_sub 1).log (by norm_num)).neg
private theorem mul_cosh_le (hx : 0 ≤ x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  let r (x : ℝ) := cosh x ^ (1 / 3 : ℝ)
  have rc (x) : r x ^ 3 = cosh x := by
    unfold r
    rw [← rpow_mul_natCast (cosh_pos x).le]; norm_num
  have rp (x) : 0 < r x := rpow_pos_of_pos (cosh_pos x) _
  have rd (x) : HasDerivAt r (sinh x * (1 / 3) * (r x / cosh x)) x := by
    convert! (hasDerivAt_cosh x).rpow_const (p := 1 / 3) (.inl (cosh_pos x).ne') using 1
    rw [rpow_sub_one (cosh_pos x).ne']
  have d (x) : HasDerivAt (fun x => sinh x / r x - x)
      ((r x ^ 2 - 1) ^ 2 * (2 * r x ^ 2 + 1) / (3 * cosh x * r x)) x := by
    convert! ((hasDerivAt_sinh x).div (rd x) (rp x).ne').sub (hasDerivAt_id' x) using 1
    rw [← rc]
    have := rp x
    field_simp
    have h := cosh_sq_sub_sinh_sq x
    rw [← rc] at h
    linear_combination -h
  have h := monotone_of_hasDerivAt_nonneg d (fun x => by have := rp x; dsimp; positivity) hx
  simp only [sinh_zero, zero_div, sub_zero, sub_nonneg] at h
  rw [← rc, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hx (rp x).le) ((le_div_iff₀ (rp x)).mp h) _
theorem kernel_le (ht : 0 < t) (hx : 0 < x) :
    kernel t x ≤ 1 / (π * x ^ 4) := by
  have hy : 0 < x / (2 * t) := by positivity
  have : 0 < sinh (x / (2 * t)) := sinh_pos_iff.mpr hy
  have h := mul_cosh_le hy.le
  unfold kernel
  field_simp at h ⊢
  linear_combination h
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Projection ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace ENNReal
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {t a x : ℝ}
private theorem ftc {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -f x) (g x) x)
    (hp : ∀ x ∈ Ioi a, 0 ≤ g x) (hl : Tendsto f atTop (𝓝 0)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (g x) = ENNReal.ofReal (f a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hl.neg)
    ((ae_restrict_mem measurableSet_Ioi).mono hp), integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl.neg]
  simp
private theorem radial_sq {f : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (f (y ^ 2 + z ^ 2)) =
      ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (2 * π * r * f (r ^ 2)) := by
  rw [← lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (f (p.1 ^ 2 + p.2 ^ 2))) (by fun_prop),
    ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm, polarCoord_target]
  simp only [polarCoord_symm_apply, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, smul_eq_mul]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  dsimp only
  rw [setLIntegral_const, volume_Ioo, sub_neg_eq_add, ← two_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π * r), ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π)]
  ac_rfl
private theorem measurable_kernel (t) : Measurable (kernel t) := by
  unfold kernel
  fun_prop
private theorem lintegral_kernel (ht : 0 < t) (hx : x ≠ 0) :
    ∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(x ^ 2 + y ^ 2 + z ^ 2))) =
      ENNReal.ofReal (axis t |x|) := by
  simp_rw [add_assoc]
  rw [radial_sq (f := fun r => kernel t (√(x ^ 2 + r))) ((measurable_kernel t).comp (by fun_prop)),
    ftc (f := fun r => axis t (√(x ^ 2 + r ^ 2)))]
  · simp [sqrt_sq_eq_abs]
  · intro r hr
    have h : 0 < x ^ 2 + r ^ 2 := by positivity
    convert! (hasDerivAt_neg_axis ht (sqrt_pos_of_pos h)).comp r
      ((((hasDerivAt_id' r).fun_pow 2).const_add (x ^ 2)).sqrt h.ne') using 1
    dsimp
    field_simp
  · intro r (hr : 0 < r)
    exact mul_nonneg (by positivity) (kernel_nonneg ht (sqrt_nonneg _))
  · exact (tendsto_axis ht).comp (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop (by decide))))
variable {u : Plane}
private theorem coordinates (hu : ‖u‖ = 1) {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ P, f ⟪u, P⟫ (‖P‖ ^ 2) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, f x (x ^ 2 + y ^ 2) := by
  obtain ⟨e, he⟩ : ∃ e : Plane ≃ₗᵢ[ℝ] ℂ, e u = 1 := by
    let e := Complex.orthonormalBasisOneI.repr.symm
    exact ⟨e.trans (ℝ ∙ (e u - 1))ᗮ.reflection, Submodule.reflection_sub (by simp [hu])⟩
  have hm : Measurable (fun p : ℝ × ℝ => f p.1 (p.1 ^ 2 + p.2 ^ 2)) :=
    hf.comp (f := fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
  rw [← lintegral_prod _ hm.aemeasurable, ← Measure.volume_eq_prod,
    ← (Complex.volume_preserving_equiv_real_prod.comp e.measurePreserving).lintegral_comp hm]
  refine lintegral_congr fun P => ?_
  rw [← e.inner_map_map, he, Complex.inner, map_one, mul_one, ← e.norm_map P,
    Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  rfl
private theorem measurable_int_kernel (t : ℝ) :
    Measurable (fun r : ℝ => ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) :=
  Measurable.lintegral_prod_right'
    (f := fun p : ℝ × ℝ => ENNReal.ofReal (kernel t (√(p.1 + p.2 ^ 2))))
    (ENNReal.measurable_ofReal.comp ((measurable_kernel t).comp
      (Real.continuous_sqrt.measurable.comp (measurable_fst.add (measurable_snd.pow_const 2)))))
theorem measurable_density (t) : Measurable (density t) :=
  (measurable_int_kernel t).comp (continuous_norm.measurable.pow_const 2)
theorem projection (ht : 0 < t) (hu : ‖u‖ = 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ P, f ⟪u, P⟫ ∂(bose t) = ∫⁻ x, ENNReal.ofReal (axis t |x|) * f x := by
  rw [bose_def ht, lintegral_withDensity_eq_lintegral_mul _ (measurable_density t) (by fun_prop)]
  apply (coordinates hu (f := fun x r =>
    (∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(r + z ^ 2)))) * f x)
    (((measurable_int_kernel t).comp measurable_snd).mul (hf.comp measurable_fst))).trans
  apply lintegral_congr_ae
  have : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with x hx
  have hm_y : Measurable (fun y : ℝ => ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(x ^ 2 + y ^ 2 + z ^ 2)))) :=
    (measurable_int_kernel t).comp (measurable_const.add (measurable_id.pow_const 2))
  rw [lintegral_mul_const _ hm_y, lintegral_kernel ht hx]
theorem mass (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    bose t {P | a < ⟪u, P⟫} = ENNReal.ofReal (tail t a) := by
  have h := projection ht hu (f := (Ioi a).indicator 1) (measurable_one.indicator measurableSet_Ioi)
  simp only [← indicator_comp_right (fun P => ⟪u, P⟫),
    ← indicator_mul_right _ (fun x => ENNReal.ofReal (axis t |x|)), Pi.one_apply, mul_one] at h
  rw [lintegral_indicator measurableSet_Ioi] at h
  refine (lintegral_indicator_one (by measurability)).symm.trans (h.trans ?_)
  apply ftc _ _ (tendsto_tail ht)
  · intro x hx
    rw [abs_of_pos (ha.trans_le hx)]
    exact hasDerivAt_neg_tail ht (ha.trans_le hx)
  · intro x _
    unfold axis
    positivity
private theorem unit_hinge (ht : 0 < t) (hu : ‖u‖ = 1) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (potential t a) := by
  rw [lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop)]
  calc
    _ = ∫⁻ x in Ioi 0, ENNReal.ofReal (tail t (x + a)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      simp only [posPart_def, lt_sup_iff, lt_sub_iff_add_lt, hx.not_gt, or_false]
      exact mass ht hu (by positivity)
    _ = _ := by
      rw [ftc (f := fun x => potential t (x + a)), zero_add]
      · intro x hx
        exact (hasDerivAt_neg_potential ht (add_pos_of_nonneg_of_pos hx ha)).comp_add_const x a
      · exact fun _ hx => tail_nonneg ht (add_pos hx ha)
      · exact (tendsto_potential ht).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
theorem lintegral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫⁻ P, ENNReal.ofReal (⟪u, P⟫ - a)⁺ ∂(bose t) = ENNReal.ofReal (‖u‖ * potential t (a / ‖u‖)) := by
  by_cases h : u = 0
  · simp [h, posPart_eq_zero.mpr (neg_nonpos.mpr ha.le)]
  have hu : 0 < ‖u‖ := by positivity
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hu.ne']
  rw [ENNReal.ofReal_mul hu.le, ← unit_hinge ht h1 (div_pos ha hu), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun P => ?_
  simp only [← ENNReal.ofReal_mul hu.le, posPart_def, real_inner_smul_left]
  rw [mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hu.ne',
    mul_div_cancel₀ _ hu.ne']
theorem integrable_hinge (t : ℝ) (u : Plane) (ha : 0 < a) :
    Integrable (fun P => (⟪u, P⟫ - a)⁺) (bose t) := by
  rcases le_or_gt t 0 with ht | ht
  · simp [bose_of_nonpos ht]
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => posPart_nonneg _)).mpr ?_⟩
  rw [lintegral_hinge ht u ha]
  exact ENNReal.ofReal_lt_top
theorem potential_nonneg (ht : 0 < t) (ha : 0 ≤ a) : 0 ≤ potential t a :=
  neg_nonneg.mpr (log_nonpos
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (sub_le_self _ (by positivity)))
theorem integral_hinge (ht : 0 < t) (u : Plane) (ha : 0 < a) :
    ∫ P, (⟪u, P⟫ - a)⁺ ∂(bose t) = ‖u‖ * potential t (a / ‖u‖) := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop),
    lintegral_hinge ht u ha, ENNReal.toReal_ofReal
      (mul_nonneg (norm_nonneg _) (potential_nonneg ht (by positivity)))]
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Unique ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {t : ℝ} {μ : Measure Plane}
private def cost (t : ℝ) (v : Plane) (a : ℝ) : ℝ := ‖v‖ * potential t (a / ‖v‖)
private theorem integrable_cost (ht : 0 < t) (v : Plane) : IntegrableOn (cost t v) (Ioi 0) := by
  by_cases hv : v = 0
  · unfold cost; simp [hv, IntegrableOn]
  apply Integrable.const_mul
  simp only [potential, div_eq_inv_mul, ← mul_assoc]
  rw [← IntegrableOn, integrableOn_Ioi_comp_mul_left_iff (fun x => -log (1 - exp (-x))) _ (by positivity),
    mul_zero]
  refine Integrable.mono' ((integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (by norm_num)
    (zero_lt_one : 0 < (1 : ℝ)) one_half_pos).const_mul 2) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have h : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hx' : x * exp (-x) ≤ 1 - exp (-x) := by
    rw [exp_neg]
    field_simp
    linarith [add_one_le_exp x]
  rw [rpow_one, rpow_neg hx.le, ← sqrt_eq_rpow, Real.norm_of_nonneg
    (neg_nonneg.mpr (log_nonpos h.le (by linarith [exp_pos (-x)])))]
  calc
    _ ≤ 2 * ((√(1 - exp (-x)))⁻¹ - 1) := by
      have := one_sub_inv_le_log_of_pos (sqrt_pos_of_pos h)
      rw [log_sqrt h.le] at this
      linarith
    _ ≤ 2 * (exp (-x) / √(1 - exp (-x))) := by
      field_simp
      nlinarith [sq_sqrt h.le, sqrt_nonneg (1 - exp (-x)), exp_pos (-x)]
    _ ≤ 2 * (exp (-x) / √(x * exp (-x))) := by gcongr
    _ = _ := by
      rw [sqrt_mul hx.le, show exp (-x) = exp (-(1 / 2) * x) ^ 2 by rw [← exp_nat_mul]; congr 1; ring,
        sqrt_sq (exp_pos _).le]
      field_simp
open Complex (I)
open scoped ComplexConjugate
private def phase (x : ℝ) : ℂ := Complex.exp (x * I)
private def compExp (x : ℝ) : ℂ := 1 + x * I - phase x
private def half (x : ℝ) : ℂ := ∫ a in Ioi 0, phase a * ((x - a)⁺ : ℝ)
private theorem half_zero {x : ℝ} (h : x ≤ 0) : half x = 0 := by
  unfold half
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro a (ha : 0 < a)
  simp [posPart_eq_zero.mpr (sub_nonpos.mpr (h.trans ha.le))]
private theorem half_pos {x : ℝ} (h : 0 ≤ x) : half x = compExp x := by
  rw [half, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 x)
      measurableSet_Ioi Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le h]
  swap
  · rintro a ⟨ha, hax⟩
    have : x ≤ a := le_of_not_ge (fun h => hax ⟨ha, h⟩)
    simp [posPart_eq_zero.mpr (sub_nonpos.mpr this)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun a : ℝ => phase a * (-1 - (x - (a : ℂ)) * I))]
  · simp [phase, compExp]
    ring
  · intro a ha
    rw [uIcc_of_le h] at ha
    rw [posPart_eq_self.mpr (sub_nonneg.mpr ha.2)]
    have d := (hasDerivAt_id' a).ofReal_comp
    convert! (d.mul_const I).cexp.mul (((d.const_sub (x : ℂ)).mul_const I).const_sub (-1)) using 1
    simp only [phase, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination Complex.exp ((a : ℂ) * I) * ((x : ℂ) - a) * Complex.I_sq
  · apply Continuous.intervalIntegrable
    unfold phase
    fun_prop
private theorem compExp_half (x) : compExp x = half x + conj (half (-x)) := by
  rcases le_total 0 x with h | h
  · rw [half_zero (neg_nonpos.mpr h), half_pos h, map_zero, add_zero]
  · rw [half_zero h, half_pos (neg_nonneg.mpr h)]
    simp [compExp, phase, ← Complex.exp_conj]
private def Law (μ : Measure Plane) (t : ℝ) : Prop :=
  ∀ (v : Plane) (a : ℝ), 0 < a →
    Integrable (fun P => (⟪v, P⟫ - a)⁺) μ ∧
    ∫ P, (⟪v, P⟫ - a)⁺ ∂μ = cost t v a
variable [SFinite μ]
private def halfCost (t : ℝ) (v : Plane) : ℂ :=
  ∫ a in Ioi 0, phase a * (cost t v a : ℂ)
private theorem half_formula (ht : 0 < t) (hμ : Law μ t) (v : Plane) :
    Integrable (fun P => half ⟪v, P⟫) μ ∧ ∫ P, half ⟪v, P⟫ ∂μ = halfCost t v := by
  have h : Integrable (Function.uncurry (fun a P => phase a * ((⟪v, P⟫ - a)⁺ : ℝ)))
      ((volume.restrict (Ioi 0)).prod μ) := by
    apply (integrable_prod_iff (by unfold phase; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      exact (hμ v a ha).1.ofReal.const_mul (phase a)
    · apply (integrable_cost ht v).integrable.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      simp only [Function.uncurry_apply_pair, norm_mul, phase, Complex.norm_exp_ofReal_mul_I,
        one_mul, Complex.norm_real, Real.norm_of_nonneg (posPart_nonneg _)]
      exact (hμ v a ha).2.symm
  refine ⟨h.integral_prod_right, (integral_integral_swap h).symm.trans ?_⟩
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only
  rw [integral_const_mul, integral_complex_ofReal, (hμ v a ha).2]
private def transform (t : ℝ) (v : Plane) : ℂ := halfCost t v + conj (halfCost t (-v))
private theorem compExp_formula (ht : 0 < t) (hμ : Law μ t) (v : Plane) :
    Integrable (fun P => compExp ⟪v, P⟫) μ ∧
    ∫ P, compExp ⟪v, P⟫ ∂μ = transform t v := by
  simp only [compExp_half, ← inner_neg_left]
  obtain ⟨h, eh⟩ := half_formula ht hμ v
  obtain ⟨k, ek⟩ := half_formula ht hμ (-v)
  have k' : Integrable (fun P => conj (half ⟪-v, P⟫)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp k
  exact ⟨h.add k', by rw [integral_add h k', integral_conj, eh, ek]; rfl⟩
private def weight (s P : Plane) : NNReal :=
  ⟨2 * (1 - cos ⟪s, P⟫), mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))⟩
private theorem continuous_weight (s) : Continuous (weight s) := by
  unfold weight
  fun_prop
private theorem weight_eq (s P) : (weight s P : ℝ) = 2 * (compExp ⟪s, P⟫).re := by
  simp [weight, compExp, phase]
  rfl
private theorem weight_mul_phase (s v P : Plane) :
    weight s P • phase ⟪P, v⟫ =
      compExp ⟪v + s, P⟫ + compExp ⟪v - s, P⟫ - 2 * compExp ⟪v, P⟫ := by
  rw [real_inner_comm v P, inner_add_left, inner_sub_left]
  change (↑(2 * (1 - cos ⟪s, P⟫)) : ℂ) * _ = _
  unfold compExp phase
  push_cast
  rw [sub_eq_add_neg (↑⟪v, P⟫ : ℂ), add_mul (↑⟪v, P⟫ : ℂ), add_mul (↑⟪v, P⟫ : ℂ)]
  rw [Complex.exp_add, Complex.exp_add]
  linear_combination -(Complex.exp (↑⟪v, P⟫ * I)) * Complex.two_cos (↑⟪s, P⟫)
private def weighted (μ : Measure Plane) (s : Plane) : Measure Plane :=
  μ.withDensity fun P => weight s P
private theorem finite_weighted (ht : 0 < t) (hμ : Law μ t) (s : Plane) :
    IsFiniteMeasure (weighted μ s) := by
  have h : Integrable (fun P => (weight s P : ℝ)) μ := by
    simp_rw [weight_eq]
    exact (compExp_formula ht hμ s).1.re.const_mul 2
  apply isFiniteMeasure_withDensity
  simpa only [ENNReal.ofReal_coe_nnreal] using h.lintegral_lt_top.ne
private theorem char_weighted (ht : 0 < t) (hμ : Law μ t) (s v : Plane) :
    charFun (weighted μ s) v = transform t (v + s) + transform t (v - s) - 2 * transform t v := by
  change ∫ P, phase ⟪P, v⟫ ∂(weighted μ s) = _
  rw [weighted, integral_withDensity_eq_integral_smul (continuous_weight s).measurable]
  simp_rw [weight_mul_phase]
  obtain ⟨h, eh⟩ := compExp_formula ht hμ (v + s)
  obtain ⟨k, ek⟩ := compExp_formula ht hμ (v - s)
  obtain ⟨l, el⟩ := compExp_formula ht hμ v
  rw [integral_sub, integral_add h k, eh, ek, integral_const_mul, el]
  · exact h.add k
  · exact l.const_mul _
theorem unique (ht : 0 < t) (h0 : μ {0} = 0)
    (h : ∀ (v : Plane) (a : ℝ), 0 < a →
      Integrable (fun P => (⟪v, P⟫ - a)⁺) μ ∧
      ∫ P, (⟪v, P⟫ - a)⁺ ∂μ = ∫ P, (⟪v, P⟫ - a)⁺ ∂(bose t)) :
    μ = bose t := by
  have : SFinite (bose t) := by rw [bose_def ht]; infer_instance
  have hμ : Law μ t := fun v a ha =>
    ⟨(h v a ha).1, (h v a ha).2.trans (integral_hinge ht v ha)⟩
  have hb : Law (bose t) t := fun v a ha =>
    ⟨integrable_hinge t v ha, integral_hinge ht v ha⟩
  have hw (s) : weighted μ s = weighted (bose t) s := by
    have := finite_weighted ht hμ s
    have := finite_weighted ht hb s
    exact Measure.ext_of_charFun
      (funext fun v => (char_weighted ht hμ s v).trans (char_weighted ht hb s v).symm)
  let U (s) := {P | weight s P ≠ 0}
  have hU (s) : IsOpen (U s) := isOpen_ne_fun (continuous_weight s) continuous_const
  have hcover {ν : Measure Plane} (hz : ν {0} = 0) : ν.restrict (⋃ s, U s) = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    have : ∀ᵐ P ∂ν, P ≠ 0 := by simpa [ae_iff] using hz
    filter_upwards [this] with P hP
    apply mem_iUnion.mpr
    refine ⟨(π / ‖P‖ ^ 2) • P, (NNReal.coe_pos.mp ?_).ne'⟩
    change 0 < 2 * (1 - cos _)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity), cos_pi]
    norm_num
  have hb0 : bose t {0} = 0 := by
    rw [bose_def ht]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hU
  rw [← hcover h0, ← hcover hb0, ← hTU, Measure.restrict_biUnion_congr hT]
  intro s _
  have undo (ν : Measure Plane) :
      ((weighted ν s).restrict (U s)).withDensity (fun P => (weight s P : ENNReal)⁻¹)
      = ν.restrict (U s) := by
    rw [weighted, restrict_withDensity (hU s).measurableSet]
    exact withDensity_inv_same (by have := continuous_weight s; fun_prop)
      ((ae_restrict_mem (hU s).measurableSet).mono fun _ => ENNReal.coe_ne_zero.mpr)
      (Eventually.of_forall fun _ => ENNReal.coe_ne_top)
  rw [← undo, ← undo (bose t), hw]
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hinge ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure
section
variable {p : Pair} {t : ℝ}
theorem eventually_hinge_eq_zero (hb : p.b < 0) : ∀ᶠ P in 𝓝 0, (p P)⁺ = 0 :=
  (p.lipschitz.continuous.continuousAt.eventually
    (gt_mem_nhds (by simpa using hb))).mono fun _ h => posPart_eq_zero.mpr (le_of_lt h)
theorem integrable_pair_bose (t : ℝ) (hb : p.b < 0) :
    Integrable (fun P => (p P)⁺) (bose t) := by
  simpa only [Pair.apply_def, sub_neg_eq_add] using
    integrable_hinge t p.site (neg_pos.mpr hb)
theorem integral_pair_bose (ht : 0 < t) (hb : p.b < 0) :
    ∫ P, (p P)⁺ ∂(bose t) = ‖p.site‖ * log (1 / (1 - exp (p.b / t / ‖p.site‖))) := by
  simpa only [Pair.apply_def, sub_neg_eq_add, potential, neg_div, neg_neg, one_div, log_inv,
    div_right_comm p.b t] using integral_hinge ht p.site (neg_pos.mpr hb)
def hinges (s : List Pair) : PL := (s.map fun p => p.pl⁺).sum
@[simp] theorem hinges_nil : hinges [] = 0 := by simp [hinges]
@[simp] theorem hinges_cons (p : Pair) (s : List Pair) :
    hinges (p :: s) = p.pl⁺ + hinges s := by simp [hinges]
@[simp] theorem hinges_append (s t : List Pair) :
    hinges (s ++ t) = hinges s + hinges t := by simp [hinges]
namespace BoseMeasure
inductive IsSum : PL → Prop
| zero : IsSum 0
| hinge {p : Pair} : p.b < 0 → IsSum p.pl⁺
| add {f g} : IsSum f → IsSum g → IsSum (f + g)
namespace IsSum
variable {f : PL}
theorem of_list {s : List Pair} (h : ∀ p ∈ s, p.b < 0) : IsSum (hinges s) := by
  induction s with
  | nil => rw [hinges_nil]; exact zero
  | cons p s ih =>
    simp only [List.forall_mem_cons] at h
    rw [hinges_cons]
    exact (hinge h.1).add (ih h.2)
theorem exists_list (hf : IsSum f) : ∃ s, (∀ p : Pair, p ∈ s → p.b < 0) ∧ f = hinges s := by
  induction hf with
  | zero => exact ⟨[], by simp⟩
  | @hinge p hp => exact ⟨[p], by simp [hp]⟩
  | add _ _ ih jh =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨t, ht, rfl⟩ := jh
    exact ⟨s ++ t, fun p h => (List.mem_append.mp h).elim (hs p) (ht p), (hinges_append ..).symm⟩
theorem smul (hf : IsSum f) {c : ℝ} (hc : 0 ≤ c) : IsSum (c • f) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul]
    exact zero
  induction hf with
  | zero => rw [smul_zero]; exact zero
  | @hinge p hp =>
    convert hinge (p := c • p) (mul_neg_of_pos_of_neg hc hp) using 1
    apply PL.ext; intro P
    simp [posPart_def, mul_max_of_nonneg _ _ hc.le]
  | add _ _ ih jh => rw [smul_add]; exact ih.add jh
theorem nonneg (hf : IsSum f) : 0 ≤ f := by
  induction hf with
  | zero => exact le_rfl
  | hinge _ => exact posPart_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh
theorem eventually_eq_zero (hf : IsSum f) : ∀ᶠ P in 𝓝 0, f P = 0 := by
  induction hf with
  | zero => simp
  | hinge hp => exact eventually_hinge_eq_zero hp
  | add _ _ ih jh =>
    filter_upwards [ih, jh] with P h k
    simp [h, k]
theorem integrable (hf : IsSum f) (t : ℝ) : Integrable f (bose t) := by
  induction hf with
  | zero => exact integrable_zero _ _ _
  | hinge hp => exact integrable_pair_bose t hp
  | add _ _ ih jh => exact ih.add jh
end IsSum
def buffer (a : ℝ) : PL := ∑ i, ((Pair.mk ((EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺ + (Pair.mk (-(EuclideanSpace.basisFun (Fin 2) ℝ) i) (-a)).pl⁺)
private theorem buffer_apply (a : ℝ) (P : Plane) :
    buffer a P = ∑ i, ((⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ - a)⁺ + (⟪-(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ - a)⁺) := by
  rw [buffer, PL.sum_apply]
  simp [posPart_def, sub_eq_add_neg]
variable {a : ℝ} {P : Plane}
theorem buffer_sum (ha : 0 < a) : IsSum (buffer a) := by
  rw [buffer, Fin.sum_univ_two]
  exact .add (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
    (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
theorem buffer_antitone : Antitone buffer := by
  intro a b hab P
  simp only [buffer_apply, posPart_def]
  gcongr
theorem buffer_zero (h : ‖P‖ ≤ a) : buffer a P = 0 := by
  have key (u : Plane) (hu : ‖u‖ = 1) : (⟪u, P⟫ - a)⁺ = 0 :=
    posPart_eq_zero.mpr (sub_nonpos.mpr ((real_inner_le_norm ..).trans (by rwa [hu, one_mul])))
  rw [buffer_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [key _ (((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one i), key _ (by rw [norm_neg, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one]), add_zero]
theorem buffer_bound (h : 4 * a ≤ ‖P‖) : ‖P‖ ≤ 2 * buffer a P := by
  have : ‖P‖ ≤ buffer a P + 2 * a := by
    nth_rw 1 [← ((EuclideanSpace.basisFun (Fin 2) ℝ)).sum_repr' P]
    refine (norm_sum_le ..).trans ?_
    rw [buffer_apply, show 2*a = ∑ _i : Fin 2, a by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one, mul_one, Real.norm_eq_abs, inner_neg_left]
    generalize ⟪(EuclideanSpace.basisFun (Fin 2) ℝ) i, P⟫ = x
    exact abs_le'.mpr ⟨by linarith [le_posPart (x-a), posPart_nonneg (-x-a)],
      by linarith [le_posPart (-x-a), posPart_nonneg (x-a)]⟩
  linarith
theorem integral_buffer (ht : 0 < t) (ha : 0 < a) :
    ∫ P, buffer a P ∂(bose t) = 4 * potential t a := by
  simp_rw [buffer_apply]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => (integrable_hinge t _ ha).add (integrable_hinge t _ ha)
  calc
    _ = ∑ _i : Fin 2, (potential t a + potential t a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_add (integrable_hinge t _ ha) (integrable_hinge t _ ha),
        integral_hinge ht _ ha, integral_hinge ht _ ha, norm_neg, ((EuclideanSpace.basisFun (Fin 2) ℝ)).norm_eq_one, one_mul, div_one]
    _ = _ := by rw [Fin.sum_univ_two]; ring
theorem exists_buffer {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ a > 0, ∃ c ≥ 0, ∀ P, f P ≤ c * buffer a P := by
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ C := by simpa [hz.self_of_nhds] using hC 0
  obtain ⟨r, hr, hz⟩ := Metric.eventually_nhds_iff.mp hz
  have ha : 0 < r/4 := by positivity
  refine ⟨r/4, ha, C * (1/r + 1) * 2, by positivity, fun P => ?_⟩
  rcases lt_or_ge ‖P‖ r with h | h
  · rw [hz (by simpa using h)]
    exact mul_nonneg (by positivity) ((buffer_sum ha).nonneg P)
  calc
    f P ≤ C * (1 + ‖P‖) := hC _
    _ ≤ C * ((1/r + 1) * ‖P‖) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      field_simp
      linarith
    _ ≤ C * ((1/r + 1) * (2 * buffer (r/4) P)) := by
      gcongr
      exact buffer_bound (by linarith)
    _ = _ := by ring
theorem exists_sum {f : Plane → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ s, IsSum s ∧ f ≤ s := by
  obtain ⟨_, ha, _, hc, h⟩ := exists_buffer hz hg
  exact ⟨_, (buffer_sum ha).smul hc, h⟩
theorem norm_le (f : PL) (hz : f 0 = 0) :
    ∃ C ≥ 0, ∀ P, ‖f P‖ ≤ C * ‖P‖ := by
  obtain ⟨C, h⟩ := f.exists_lipschitz
  exact ⟨C, C.coe_nonneg, fun P => by simpa [hz] using h.dist_le_mul P 0⟩
theorem linear_growth (f : PL) (hz : f 0 = 0) :
    ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖) := by
  obtain ⟨C, hc, h⟩ := norm_le f hz
  exact ⟨C, fun P => (h P).trans (by gcongr; linarith)⟩
end BoseMeasure
theorem integrable_bose_of_le {f : Plane → ℝ} (hm : Measurable f)
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖)) (t : ℝ) :
    Integrable f (bose t) := by
  obtain ⟨_, hs, h⟩ := exists_sum (f := fun P => ‖f P‖)
    (hz.mono fun _ h => norm_eq_zero.mpr h) hg
  exact (hs.integrable t).mono' hm.aestronglyMeasurable (Eventually.of_forall h)
theorem PL.integrable_bose (h : PL) (h0 : ∀ᶠ P in 𝓝 0, h P = 0) (t : ℝ) :
    Integrable h (bose t) :=
  integrable_bose_of_le h.continuous.measurable h0 (linear_growth h h0.self_of_nhds) t
theorem integrable_hinges {s : List Pair} (hs : ∀ p ∈ s, p.b < 0) (t : ℝ) :
    Integrable (hinges s) (bose t) :=
  (IsSum.of_list hs).integrable t
end
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Sandwich ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)
namespace BoseMeasure
private structure Market where
  t : ℝ
  pos : 0 < t
  f : PL
  hz : ∀ᶠ P in 𝓝 0, f P = 0
  r : ℝ
  test (p q : PL) : IsSum p → IsSum q →
    (f + p ≤ q → r + (∫ P, p P ∂(bose t)) ≤ ∫ P, q P ∂(bose t)) ∧
    (q ≤ f + p → (∫ P, q P ∂(bose t)) ≤ r + ∫ P, p P ∂(bose t))
namespace Market
variable (M : Market)
private def Trade (a : ℝ) (h : PL) (y : ℝ) : Prop :=
  ∃ p q, IsSum p ∧ IsSum q ∧ h = a • M.f + p - q ∧
    y = a * M.r + (∫ P, p P ∂(bose M.t)) - ∫ P, q P ∂(bose M.t)
private theorem of_sum {p} (hp : IsSum p) : M.Trade 0 p (∫ P, p P ∂(bose M.t)) :=
  ⟨_, _, hp, .zero, by simp⟩
private theorem zero : M.Trade 0 0 0 := by simpa using M.of_sum IsSum.zero
private theorem target : M.Trade 1 M.f M.r := ⟨_, _, .zero, .zero, by simp⟩
namespace Trade
variable {M} {a b y z : ℝ} {h k : PL}
private theorem vanishes (t : M.Trade a h y) : ∀ᶠ P in 𝓝 0, h P = 0 := by
  obtain ⟨p, q, hp, hq, rfl, -⟩ := t
  filter_upwards [M.hz, hp.eventually_eq_zero, hq.eventually_eq_zero] with P hf hp hq
  simp [hf, hp, hq]
private theorem neg (t : M.Trade a h y) : M.Trade (-a) (-h) (-y) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  exact ⟨_, _, hq, hp, by rw [neg_smul]; abel, by ring⟩
private theorem add (t : M.Trade a h y) (u : M.Trade b k z) : M.Trade (a + b) (h + k) (y + z) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  obtain ⟨p', q', hp', hq', rfl, rfl⟩ := u
  refine ⟨_, _, hp.add hp', hq.add hq', by rw [add_smul]; abel, ?_⟩
  simp only [PL.add_apply, integral_add (hp.integrable _) (hp'.integrable _),
    integral_add (hq.integrable _) (hq'.integrable _)]
  ring
private theorem smul (t : M.Trade a h y) (hb : 0 ≤ b) : M.Trade (b * a) (b • h) (b * y) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  refine ⟨_, _, hp.smul hb, hq.smul hb, by rw [smul_sub, smul_add, smul_smul], ?_⟩
  simp only [PL.smul_apply, integral_const_mul]
  ring
private theorem nonneg_unit (t : M.Trade 1 h y) (nh : 0 ≤ h) : 0 ≤ y := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  rw [one_smul] at nh
  rw [one_mul]
  exact sub_nonneg.mpr ((M.test p q hp hq).2 (sub_nonneg.mp nh))
private theorem nonpos_unit (t : M.Trade 1 h y) (nh : h ≤ 0) : y ≤ 0 := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  rw [one_smul] at nh
  rw [one_mul]
  exact sub_nonpos.mpr ((M.test p q hp hq).1 (sub_nonpos.mp nh))
private theorem nonneg (t : M.Trade a h y) (nh : 0 ≤ h) : 0 ≤ y := by
  rcases lt_trichotomy 0 a with ha | rfl | ha
  · have s := inv_pos.mpr ha
    have u := t.smul s.le
    rw [inv_mul_cancel₀ ha.ne'] at u
    exact nonneg_of_mul_nonneg_right (u.nonneg_unit (smul_nonneg s.le nh)) s
  · obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
    rw [zero_smul, zero_add] at nh
    rw [zero_mul, zero_add]
    exact sub_nonneg.mpr (integral_mono (hq.integrable _) (hp.integrable _) (sub_nonneg.mp nh))
  · have s := inv_pos.mpr (neg_pos.mpr ha)
    have u := (t.smul s.le).neg
    rw [← mul_neg, inv_mul_cancel₀ (neg_pos.mpr ha).ne'] at u
    exact nonneg_of_mul_nonneg_right
      (neg_nonpos.mp (u.nonpos_unit (neg_nonpos.mpr (smul_nonneg s.le nh)))) s
end Trade
private theorem minorant {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] (C : PointedCone ℝ (E × ℝ))
    (all : ∀ x, ∃ y, (x, y) ∈ C)
    (pos : ∀ y, (0, y) ∈ C → 0 ≤ y)
    (neg : ∀ x, x ≤ 0 → (x, 0) ∈ C) :
    ∃ L : E →ₚ[ℝ] ℝ, ∀ x y, (x, y) ∈ C → L x ≤ y := by
  let p := (LinearMap.snd ℝ E ℝ).toPMap (LinearMap.ker (LinearMap.fst ℝ E ℝ))
  obtain ⟨g, hg, hgC⟩ := riesz_extension C p
    (by rintro ⟨⟨x, y⟩, (hx : x = 0)⟩; subst x; exact pos y)
    (by
      rintro ⟨x, y⟩
      obtain ⟨z, hz⟩ := all x
      refine ⟨⟨(0, z - y), rfl⟩, ?_⟩
      change (0 + x, z - y + y) ∈ C
      simpa)
  let f := -(g.comp (LinearMap.inl ℝ E ℝ))
  have h x y (hc : (x, y) ∈ C) : f x ≤ y := by
    have hv : g (0, y) = y := hg ⟨_, rfl⟩
    change -g (x, 0) ≤ y
    rw [← hv, neg_le_iff_add_nonneg, ← map_add]
    apply hgC
    simpa using hc
  refine ⟨PositiveLinearMap.mk₀ f ?_, h⟩
  intro x hx
  simpa using h _ _ (neg _ (neg_nonpos.mpr hx))
open CompactlySupported
private abbrev X := ↥(({0} : Set Plane)ᶜ)
local instance : LocallyCompactSpace X := isClosed_singleton.isOpen_compl.locallyCompactSpace
private theorem majorize (g : (C_c(X, ℝ))) : ∃ p : PL, IsSum p ∧ ∀ x : X, g x ≤ p x := by
  let f := Function.extend Subtype.val g 0
  have hz : f =ᶠ[𝓝 0] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro h
    obtain ⟨x, _, hx⟩ := g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val h
    exact x.prop hx
  have hc : Continuous f :=
    g.hasCompactSupport.continuous_extend_zero isClosed_singleton.isOpen_compl g.continuous
  have hs : HasCompactSupport f := g.hasCompactSupport.extend_zero continuous_subtype_val
  obtain ⟨c, hu⟩ := (hs.isCompact_range hc).bddAbove
  obtain ⟨p, hp, h⟩ := exists_sum hz ⟨|c|, fun x =>
    (hu (mem_range_self x)).trans ((le_abs_self c).trans
      (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))))⟩
  exact ⟨p, hp, fun x => (Subtype.val_injective.extend_apply g 0 x).symm.trans_le (h x)⟩
private def limits : PointedCone ℝ ((C_c(X, ℝ)) × ℝ) where
  carrier := {b | ∃ a h, M.Trade a h b.2 ∧ ∀ x : X, b.1 x ≤ h x}
  zero_mem' := ⟨_, _, M.zero, fun _ => le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨_, _, t, ht⟩ ⟨_, _, u, hu⟩
    exact ⟨_, _, t.add u, fun x => add_le_add (ht x) (hu x)⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ _ ⟨_, _, t, ht⟩
    exact ⟨_, _, t.smul hc, fun x => mul_le_mul_of_nonneg_left (ht x) hc⟩
private def Fits (μ : Measure X) : Prop :=
  ∀ ⦃a h y⦄, M.Trade a h y → ∀ g : (C_c(X, ℝ)), (∀ x : X, g x ≤ h x) → ∫ x, g x ∂μ ≤ y
private theorem represent : ∃ μ : Measure X, IsFiniteMeasureOnCompacts μ ∧ M.Fits μ := by
  obtain ⟨L, hL⟩ := minorant M.limits
    (by
      intro g
      obtain ⟨p, hp, h⟩ := majorize g
      exact ⟨_, _, _, M.of_sum hp, h⟩)
    (by
      rintro _ ⟨_, h, t, ht⟩
      apply t.nonneg
      intro P
      by_cases hp : P = 0
      · subst P
        exact t.vanishes.self_of_nhds.ge
      · exact ht ⟨P, hp⟩)
    (fun _ hg => ⟨_, _, M.zero, hg⟩)
  exact ⟨RealRMK.rieszMeasure L, inferInstance, fun _ _ _ t g hg =>
    (RealRMK.integral_rieszMeasure L g).trans_le (hL _ _ ⟨_, _, t, hg⟩)⟩
variable {M} {a y : ℝ} {h : PL} {μ : Measure X}
private theorem cutoff_compact {C b : ℝ}
    (hz : ∀ᶠ P in 𝓝 0, h P = 0)
    (hc : 0 ≤ C) (hb : 0 < b) (hg : ∀ P, ‖h P‖ ≤ C * ‖P‖) :
    HasCompactSupport (fun x : X => (h x - C * 2 * buffer b x)⁺) := by
  let f P := (h P - C * 2 * buffer b P)⁺
  have hf : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 (4 * b))
    intro P hP
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hP
    apply posPart_eq_zero.mpr
    rw [sub_nonpos, mul_assoc]
    exact (le_trans (le_abs_self _) (hg P)).trans
      (mul_le_mul_of_nonneg_left (buffer_bound hP.le) hc)
  have hz' : (0 : Plane) ∉ tsupport f := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [hz, (buffer_sum hb).eventually_eq_zero] with P h0 hb
    simp [f, h0, hb]
  have : IsCompact ((Subtype.val : X → Plane) ⁻¹' tsupport f) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hf
    rw [Subtype.range_val]
    rintro P h (rfl : P = 0)
    exact hz' h
  exact .of_support_subset_isCompact this (fun _ h => subset_tsupport f h)
private theorem cutoff_bounds (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h)
    {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b) {g : (C_c(X, ℝ))} (hg : ∀ x, g x = (h x - c * buffer b x)⁺) :
    ∫ x, g x ∂μ ∈ Icc (y - c * (4 * potential M.t b)) y := by
  constructor
  · have tb := (M.of_sum (buffer_sum hb)).smul hc
    rw [integral_buffer M.pos hb] at tb
    have bound := hμ (tb.add t.neg) (-g) (by
      intro x
      rw [CompactlySupportedContinuousMap.neg_apply, hg, PL.add_apply, PL.neg_apply,
        PL.smul_apply, ← sub_eq_add_neg, ← neg_sub (h x)]
      exact neg_le_neg (le_posPart _))
    simp only [CompactlySupportedContinuousMap.neg_apply, integral_neg] at bound
    linarith
  · apply hμ t
    intro x
    rw [hg]
    exact sup_le (sub_le_self _ (mul_nonneg hc ((buffer_sum hb).nonneg _))) (nh _)
variable [IsFiniteMeasureOnCompacts μ]
private theorem recover (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h) :
    Integrable (fun x : X => h x) μ ∧ ∫ x : X, h x ∂μ = y := by
  obtain ⟨C, hc, hg⟩ := norm_le h t.vanishes.self_of_nhds
  let b (n : ℕ) := (n : ℝ) + 1
  have hb n : 0 < b n := by unfold b; positivity
  have hb' : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  let g (n : ℕ) : (C_c(X, ℝ)) :=
    ⟨⟨_, by fun_prop⟩, cutoff_compact t.vanishes hc (hb n) hg⟩
  have e n x : g n x = (h x - C * 2 * buffer (b n) x)⁺ := rfl
  have hl : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 y) := by
    have low : Tendsto (fun n => y - C * 2 * (4 * potential M.t (b n))) atTop (𝓝 y) := by
      simpa using (((tendsto_potential M.pos).comp hb').const_mul 4 |>.const_mul (C * 2)).const_sub y
    have h n := cutoff_bounds hμ t nh (by positivity) (hb n) (e n)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds
      (fun n => (h n).1) (fun n => (h n).2)
  have enh : 0 ≤ᵐ[μ] fun x : X => h x := .of_forall fun x => nh x
  have eq : ∫⁻ x : X, ENNReal.ofReal (h x) ∂μ = ENNReal.ofReal y := by
    apply tendsto_nhds_unique (f := fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) (l := atTop)
    · apply lintegral_tendsto_of_tendsto_of_monotone (by fun_prop)
      · refine Eventually.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal ?_
        simp only [e, posPart_def]
        gcongr
        apply buffer_antitone
        dsimp [b]
        gcongr
      · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
        filter_upwards [hb'.eventually (eventually_ge_atTop ‖(x : Plane)‖)] with n hn
        simp [e, buffer_zero hn, posPart_eq_self.mpr (nh x)]
    · apply (ENNReal.tendsto_ofReal hl).congr
      intro n
      exact ofReal_integral_eq_lintegral_ofReal (g n).integrable
        (Eventually.of_forall fun _ => posPart_nonneg _)
  refine ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal enh).mpr (eq ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae enh (by fun_prop), eq,
    ENNReal.toReal_ofReal (t.nonneg nh)]
private theorem recover_map (hμ : M.Fits μ) (t : M.Trade a h y) (nh : 0 ≤ h) :
    Integrable h (μ.map Subtype.val) ∧ ∫ P, h P ∂(μ.map Subtype.val) = y := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  exact recover hμ t nh
private theorem identify (hμ : M.Fits μ) : μ.map Subtype.val = bose M.t := by
  apply unique M.pos
  · rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    rw [show Subtype.val ⁻¹' {0} = (∅ : Set X) from Set.eq_empty_iff_forall_notMem.mpr
          (fun x => (show (x : Plane) ≠ 0 from x.prop)), measure_empty]
  · intro v a ha
    have hh := IsSum.hinge (p := ⟨v, -a⟩) (neg_neg_of_pos ha)
    simp only [sub_eq_add_neg]
    exact recover_map hμ (M.of_sum hh) hh.nonneg
private theorem result (M : Market) : M.r = ∫ P, M.f P ∂(bose M.t) := by
  obtain ⟨μ, _, hμ⟩ := M.represent
  obtain ⟨p, hp, h⟩ := exists_sum (f := fun P => ‖M.f P‖)
    (M.hz.mono fun _ h => norm_eq_zero.mpr h) (linear_growth M.f M.hz.self_of_nhds)
  have nh : 0 ≤ M.f + p :=
    neg_le_iff_add_nonneg'.mp fun P => (neg_le_abs _).trans (h P)
  have eq := (recover_map hμ (M.target.add (M.of_sum hp)) nh).2
  simp only [identify hμ, PL.add_apply, integral_add (M.f.integrable_bose M.hz _) (hp.integrable _)]
    at eq
  exact add_right_cancel eq.symm
end Market
end BoseMeasure
theorem eq_integral_bose {t : ℝ} (ht : 0 < t)
    (f : PL) (hz : ∀ᶠ P in 𝓝 0, f P = 0) (r : ℝ)
    (h : ∀ s s' : List Pair, (∀ p ∈ s, p.b < 0) → (∀ p ∈ s', p.b < 0) →
      (f + hinges s ≤ hinges s' →
        r + (∫ P, hinges s P ∂(bose t)) ≤ ∫ P, hinges s' P ∂(bose t)) ∧
      (hinges s' ≤ f + hinges s →
        (∫ P, hinges s' P ∂(bose t)) ≤ r + ∫ P, hinges s P ∂(bose t))) :
    r = ∫ P, f P ∂(bose t) := by
  refine BoseMeasure.Market.result ⟨t, ht, f, hz, r, ?_⟩
  intro p q hp hq
  obtain ⟨s, hs, rfl⟩ := hp.exists_list
  obtain ⟨s', hs', rfl⟩ := hq.exists_list
  exact h s s' hs hs'
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Cvx ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL
variable {ι : Type*} {f g : PL} {a : ℝ}
lemma cvx_zero : Cvx 0 := Pair.pl_zero ▸ (0 : Pair).cvx
lemma cvx_const (a) : (const a).Cvx := by
  convert (Pair.mk 0 a).cvx
  apply PL.ext; intro _; simp
lemma Cvx.sup (hf : f.Cvx) (hg : g.Cvx) : (f ⊔ g).Cvx := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf
  obtain ⟨t, ht, rfl⟩ := hg
  exact ⟨s ∪ t, hs.mono Finset.subset_union_left, (Finset.sup'_union hs ht _).symm⟩
lemma cvx_sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (hf : ∀ i ∈ s, (f i).Cvx) : (s.sup' hs f).Cvx :=
  Finset.sup'_induction hs _ (fun _ h _ k => h.sup k) hf
lemma cvx_sup'_pl {s : Finset Pair} (hs : s.Nonempty) :
    (s.sup' hs Pair.pl).Cvx := ⟨_, _, rfl⟩
lemma Cvx.induction {motive : ∀ f : PL, f.Cvx → Prop} (hf : f.Cvx)
    (pair : ∀ p : Pair, motive p.pl p.cvx)
    (sup : ∀ f g hf hg, motive f hf → motive g hg → motive (f ⊔ g) (hf.sup hg)) :
    motive f hf := by
  obtain ⟨s, hs, rfl⟩ := hf
  have : ∃ h, motive (s.sup' hs Pair.pl) h := by
    apply Finset.sup'_induction hs _ (p := fun f => ∃ h, motive f h)
    · rintro f ⟨hf, hf'⟩ g ⟨hg, hg'⟩
      exact ⟨_, sup f g hf hg hf' hg'⟩
    · exact fun i _ => ⟨_, pair i⟩
  exact this.choose_spec
lemma Cvx.add (hf : f.Cvx) (hg : g.Cvx) : (f + g).Cvx := by
  induction hf using Cvx.induction with
  | pair p =>
    induction hg using Cvx.induction with
    | pair q => rw [← Pair.pl_add]; exact Pair.cvx _
    | sup _ _ _ _ h k => rw [add_sup]; exact h.sup k
  | sup _ _ _ _ h k => rw [sup_add]; exact h.sup k
lemma cvx_sum {s : Finset ι} {f : ι → PL} (hf : ∀ i ∈ s, (f i).Cvx) :
    (∑ i ∈ s, f i).Cvx :=
  Finset.sum_induction _ _ (fun _ _ => Cvx.add) cvx_zero hf
lemma Cvx.sub_pair (hf : f.Cvx) (p : Pair) : (f - p.pl).Cvx := by
  rw [sub_eq_add_neg, ← Pair.pl_neg]
  exact hf.add (Pair.cvx _)
lemma Cvx.sub_const (hf : f.Cvx) (a) : (f - const a).Cvx := by
  rw [sub_eq_add_neg]
  exact hf.add (cvx_const (-a))
lemma Cvx.smul (hf : f.Cvx) (ha : 0 ≤ a) : (a • f).Cvx := by
  induction hf using Cvx.induction with
  | pair p => rw [← Pair.pl_smul]; exact Pair.cvx _
  | sup _ _ _ _ h k =>
    convert h.sup k
    apply PL.ext; intro _; exact mul_max_of_nonneg _ _ ha
lemma Cvx.preScale (hf : f.Cvx) (a) : (f.preScale a).Cvx := by
  induction hf using Cvx.induction with
  | pair p =>
    convert (Pair.mk (a • p.site) p.b).cvx
    apply PL.ext; intro _
    simp [Pair.apply_def, real_inner_smul_left, real_inner_smul_right]
  | sup _ _ _ _ h k => exact h.sup k
lemma Cvx.rescale (hf : f.Cvx) (ha : 0 ≤ a) : (f.rescale a).Cvx :=
  (hf.preScale a).smul (inv_nonneg.mpr ha)
lemma Cvx.exists_pair_le (hf : f.Cvx) (P : Plane) :
    ∃ p : Pair, p.pl ≤ f ∧ p P = f P := by
  obtain ⟨s, hs, rfl⟩ := hf
  rw [sup'_apply]
  obtain ⟨p,hp,e⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
  exact ⟨p, Finset.le_sup' _ hp, e.symm⟩
lemma Cvx.le_iff (hf : f.Cvx) : f ≤ g ↔ ∀ p : Pair, p.pl ≤ f → p.pl ≤ g := by
  refine ⟨fun h _ k => k.trans h, fun h P => ?_⟩
  obtain ⟨p,hp,e⟩ := hf.exists_pair_le P
  exact e ▸ (h _ hp P : p P ≤ g P)
lemma Cvx.convexOn (hf : f.Cvx) : ConvexOn ℝ Set.univ f := by
  induction hf using Cvx.induction with
  | pair p =>
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ e
    simp only [Pair.pl_apply, Pair.apply_def, inner_add_right, real_inner_smul_right, smul_eq_mul]
    apply le_of_eq
    linear_combination -p.b * e
  | sup _ _ _ _ h k => exact h.sup k
lemma exists_cvx_add (f : PL) : ∃ g : PL, g.Cvx ∧ (f + g).Cvx := by
  have join {f g u v : PL} (hu : u.Cvx) (hv : v.Cvx) (hf : (f + u).Cvx) (hg : (g + v).Cvx) :
      ((f ⊔ g) + (u + v)).Cvx := by
    rw [sup_add, ← add_assoc f, add_comm u v, ← add_assoc g]
    exact (hf.add hv).sup (hg.add hu)
  induction f using PL.induction with
  | pair p => exact ⟨0, cvx_zero, by simpa using p.cvx⟩
  | sup _ _ h k =>
    obtain ⟨u,hu,hf⟩ := h
    obtain ⟨v,hv,hg⟩ := k
    exact ⟨u + v, hu.add hv, join hu hv hf hg⟩
  | inf f g h k =>
    obtain ⟨u,hu,hf⟩ := h
    obtain ⟨v,hv,hg⟩ := k
    refine ⟨(f ⊔ g) + (u + v), join hu hv hf hg, ?_⟩
    rw [← add_assoc, inf_add_sup, add_add_add_comm]
    exact hf.add hg
lemma exists_cvx_sub (f : PL) : ∃ g h : PL, g.Cvx ∧ h.Cvx ∧ f = g - h := by
  obtain ⟨g,hg,hf⟩ := f.exists_cvx_add
  exact ⟨_, _, hf, hg, (add_sub_cancel_right ..).symm⟩
lemma exists_inf'_cvx (f : PL) :
    ∃ (s : Finset PL) (hs : s.Nonempty), (∀ g ∈ s, Cvx g) ∧ f = s.inf' hs id := by
  classical
  obtain ⟨g,h,hg,hh,rfl⟩ := f.exists_cvx_sub
  obtain ⟨s,hs,rfl⟩ := hh
  refine ⟨s.image (fun p => g - p.pl), hs.image _, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg.sub_pair p
  · rw [Finset.inf'_image, Function.id_comp]
    apply le_antisymm
    · refine Finset.le_inf' _ _ (fun p hp => sub_le_sub_left ?_ _)
      exact Finset.le_sup' _ hp
    · rw [le_sub_comm, Finset.sup'_le_iff]
      intro p hp
      rw [le_sub_comm]
      exact Finset.inf'_le (fun p => g - p.pl) hp
lemma inf_induction {motive : PL → Prop} (f : PL)
    (base : ∀ f : PL, f.Cvx → motive f)
    (inf : ∀ f g, motive f → motive g → motive (f ⊓ g)) : motive f := by
  obtain ⟨s, hs, h, rfl⟩ := f.exists_inf'_cvx
  exact Finset.inf'_induction _ _ (fun _ h _ k => inf _ _ h k) (fun _ hi => base _ (h _ hi))
lemma homog_zero : Homog 0 := fun _ _ _ => by simp
namespace Homog
lemma apply_zero (hf : f.Homog) : f 0 = 0 := by simpa using hf 0 le_rfl 0
lemma add (hf : f.Homog) (hg : g.Homog) : (f + g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_add]
lemma neg (hf : f.Homog) : (-f).Homog := by
  intro c hc P; simp [hf c hc]
lemma sub (hf : f.Homog) (hg : g.Homog) : (f - g).Homog := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg
lemma smul (hf : f.Homog) (a : ℝ) : (a • f).Homog := by
  intro c hc P; simp only [smul_apply, hf c hc]; ring
lemma sup (hf : f.Homog) (hg : g.Homog) : (f ⊔ g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_max_of_nonneg _ _ hc]
lemma inf (hf : f.Homog) (hg : g.Homog) : (f ⊓ g).Homog := by
  intro c hc P; simp [hf c hc, hg c hc, mul_min_of_nonneg _ _ hc]
lemma rescale_eq (hf : f.Homog) (ha : 0 < a) : f.rescale a = f := by
  apply PL.ext; intro _
  simp only [rescale_apply, hf _ ha.le]
  field_simp
end Homog
lemma homog_sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (hf : ∀ i ∈ s, (f i).Homog) : (s.sup' hs f).Homog :=
  Finset.sup'_induction hs _ (fun _ h _ k => h.sup k) hf
lemma homog_inf' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (hf : ∀ i ∈ s, (f i).Homog) : (s.inf' hs f).Homog :=
  Finset.inf'_induction hs _ (fun _ h _ k => h.inf k) hf
lemma homog_sum {s : Finset ι} {f : ι → PL} (hf : ∀ i ∈ s, (f i).Homog) :
    (∑ i ∈ s, f i).Homog :=
  Finset.sum_induction _ _ (fun _ _ => Homog.add) homog_zero hf
open Filter Topology
def IsRec (f g : PL) : Prop :=
  ∀ P, Tendsto (fun t => f.rescale t P) atTop (𝓝 (g P))
lemma Homog.isRec (hf : f.Homog) : IsRec f f := by
  intro P
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hf.rescale_eq ht]
lemma isRec_pair (p : Pair) : IsRec p.pl (Pair.mk p.site 0).pl := by
  intro P
  simp only [rescale_apply, Pair.pl_apply, Pair.apply_def,
    real_inner_smul_right]
  refine (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (a := p.b) tendsto_id)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [id_eq]
  field_simp
lemma IsRec.sup {h k : PL} (hf : IsRec f g) (hh : IsRec h k) :
    IsRec (f ⊔ h) (g ⊔ k) := by
  intro P
  refine ((hf P).max (hh P)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [rescale_apply, sup_apply, max_div_div_right ht]
lemma IsRec.inf {h k : PL} (hf : IsRec f g) (hh : IsRec h k) :
    IsRec (f ⊓ h) (g ⊓ k) := by
  intro P
  refine ((hf P).min (hh P)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [rescale_apply, inf_apply, min_div_div_right ht]
lemma exists_isRec (f : PL) : ∃ g, IsRec f g := by
  induction f using PL.induction with
  | pair p => exact ⟨_, isRec_pair p⟩
  | sup _ _ h k => exact ⟨_, h.choose_spec.sup k.choose_spec⟩
  | inf _ _ h k => exact ⟨_, h.choose_spec.inf k.choose_spec⟩
def recession (f : PL) : PL := f.exists_isRec.choose
lemma isRec_recession (f : PL) : IsRec f f.recession := f.exists_isRec.choose_spec
lemma IsRec.recession_eq (h : IsRec f g) : f.recession = g :=
  PL.ext fun P => tendsto_nhds_unique (f.isRec_recession P) (h P)
lemma Homog.recession_eq (hf : f.Homog) : f.recession = f := hf.isRec.recession_eq
lemma recession_pair (p : Pair) : p.pl.recession = (Pair.mk p.site 0).pl :=
  (isRec_pair p).recession_eq
lemma recession_sup (f g : PL) : (f ⊔ g).recession = f.recession ⊔ g.recession :=
  (f.isRec_recession.sup g.isRec_recession).recession_eq
lemma recession_inf (f g : PL) : (f ⊓ g).recession = f.recession ⊓ g.recession :=
  (f.isRec_recession.inf g.isRec_recession).recession_eq
lemma recession_add (f g : PL) : (f + g).recession = f.recession + g.recession := by
  apply IsRec.recession_eq
  intro P
  simpa only [rescale_apply, add_apply, add_div] using
    (f.isRec_recession P).add (g.isRec_recession P)
def recessionLat : LatticeHom PL PL where
  toFun := recession
  map_sup' := recession_sup
  map_inf' := recession_inf
lemma recession_sup' {s : Finset ι} (hs : s.Nonempty) (f : ι → PL) :
    (s.sup' hs f).recession = s.sup' hs (fun i => (f i).recession) :=
  map_finset_sup' recessionLat hs f
lemma recession_inf' {s : Finset ι} (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).recession = s.inf' hs (fun i => (f i).recession) :=
  map_finset_inf' recessionLat hs f
lemma homog_recession (f : PL) : f.recession.Homog := by
  induction f using PL.induction with
  | pair p => rw [recession_pair]; exact Pair.homog _ rfl
  | sup _ _ h k => rw [recession_sup]; exact h.sup k
  | inf _ _ h k => rw [recession_inf]; exact h.inf k
lemma Cvx.recession (hf : f.Cvx) : f.recession.Cvx := by
  induction hf using Cvx.induction with
  | pair p => rw [recession_pair]; exact Pair.cvx _
  | sup _ _ _ _ h k => rw [recession_sup]; exact h.sup k
lemma Homog.exists_cvx_add (hf : f.Homog) :
    ∃ g : PL, g.Cvx ∧ g.Homog ∧ (f + g).Cvx := by
  obtain ⟨g,hg,hfg⟩ := f.exists_cvx_add
  refine ⟨_, hg.recession, g.homog_recession, ?_⟩
  simpa only [recession_add, hf.recession_eq] using hfg.recession
lemma Cvx.exists_lin (hf : f.Cvx) (hf' : f.Homog) :
    ∃ (s : Finset Plane) (hs : s.Nonempty), f = s.sup' hs (fun x => (Pair.mk x 0).pl) := by
  classical
  obtain ⟨s,hs,rfl⟩ := hf
  refine ⟨s.image Pair.site, hs.image _, ?_⟩
  rw [← hf'.recession_eq, recession_sup', Finset.sup'_image]
  simp only [recession_pair, Function.comp_def]
lemma Homog.exists_inf'_cvx (hf : f.Homog) :
    ∃ (s : Finset PL) (hs : s.Nonempty), (∀ g ∈ s, Cvx g ∧ Homog g) ∧ f = s.inf' hs id := by
  classical
  obtain ⟨s,hs,h,rfl⟩ := f.exists_inf'_cvx
  refine ⟨s.image recession, hs.image _, ?_, ?_⟩
  · intro _ hg
    obtain ⟨g,hg',rfl⟩ := Finset.mem_image.mp hg
    exact ⟨(h _ hg').recession, g.homog_recession⟩
  · rw [← hf.recession_eq, recession_inf', Finset.inf'_image]
    rfl
end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Affine ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
variable (M : Mask)
@[simp]
lemma shift_headProfile_apply (c : ℝ) (x : Plane) :
    (M.shift c).headProfile x = M.headProfile x + c := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp
@[simp]
lemma scale_headProfile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).headProfile x = r * M.headProfile x := by
  simp only [headProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp
lemma shift_sideFacet (c : ℝ) (y : M.Y) (j : Option (M.J y)) :
    (M.shift c).sideFacet y j = M.sideFacet y j + ⟨0, c⟩ := by
  cases j <;> rfl
lemma scale_sideFacet (r : ℝ) (hr : 0 < r) (y : M.Y) (j : Option (M.J y)) :
    (M.scale r hr).sideFacet y j = r • M.sideFacet y j := by
  cases j <;> rfl
@[simp]
lemma shift_sideProfile_apply (c : ℝ) (y : M.Y) (x : Plane) :
    (M.shift c).sideProfile y x = M.sideProfile y x + c := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp [shift_sideFacet]
@[simp]
lemma shift_clause_apply (c : ℝ) (k : Option M.Y) (x : Plane) :
    (M.shift c).clause k x = M.clause k x + c := by
  cases k with
  | none => exact M.shift_headProfile_apply c x
  | some y => exact M.shift_sideProfile_apply c y x
@[simp]
lemma shift_profile_apply (c : ℝ) (x : Plane) :
    (M.shift c).profile x = M.profile x + c := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (· + c) from fun _ _ h => add_le_add_left h _)]
  simp
lemma shift_row (c : ℝ) (y : M.Y) :
    (M.shift c).row y = M.row y + ⟨0, c⟩ := rfl
@[simp]
lemma scale_sideProfile_apply (r : ℝ) (hr : 0 < r) (y : M.Y) (x : Plane) :
    (M.scale r hr).sideProfile y x = r * M.sideProfile y x := by
  simp only [sideProfile, PL.finSup_apply]
  rw [monotone_finSup (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp [scale_sideFacet]
@[simp]
lemma scale_clause_apply (r : ℝ) (hr : 0 < r) (k : Option M.Y) (x : Plane) :
    (M.scale r hr).clause k x = r * M.clause k x := by
  cases k with
  | none => exact M.scale_headProfile_apply r hr x
  | some y => exact M.scale_sideProfile_apply r hr y x
@[simp]
lemma scale_profile_apply (r : ℝ) (hr : 0 < r) (x : Plane) :
    (M.scale r hr).profile x = r * M.profile x := by
  simp only [profile, PL.finInf_apply]
  rw [monotone_finInf (show Monotone (r * ·) from
    fun _ _ h => mul_le_mul_of_nonneg_left h hr.le)]
  simp
lemma scale_row (r : ℝ) (hr : 0 < r) (y : M.Y) :
    (M.scale r hr).row y = r • M.row y := rfl
lemma dummyProfile_apply (x : Plane) :
    M.dummyProfile x =
      M.headProfile x - M.profile x + ∑ y, (M.sideProfile y x - M.row y x) := by
  simp [dummyProfile]
@[simp]
lemma shift_dummyProfile (c : ℝ) :
    (M.shift c).dummyProfile = M.dummyProfile := by
  apply PL.ext; intro x
  simp [dummyProfile_apply]
@[simp]
lemma scale_dummyProfile (r : ℝ) (hr : 0 < r) :
    (M.scale r hr).dummyProfile = r • M.dummyProfile := by
  apply PL.ext; intro x
  simp [dummyProfile_apply, mul_add, mul_sub, Finset.mul_sum]
lemma shift_tapLoc (c : ℝ) (k : M.Tap) :
    (M.shift c).tapLoc k = M.tapLoc k + ⟨0, c⟩ := by
  cases k <;> rfl
lemma scale_tapLoc (r : ℝ) (hr : 0 < r) (k : M.Tap) :
    (M.scale r hr).tapLoc k = r • M.tapLoc k := by
  cases k <;> rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Integrable ===
section
section
open Filter MeasureTheory
open scoped Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma PL.eventually_lt {f g : PL} {x : OAI.NumberTheory.Transcendence.Tensor.Plane} (h : f x < g x) :
    ∀ᶠ p in 𝓝 x, f p < g p :=
  f.continuous.continuousAt.eventually_lt g.continuous.continuousAt h
lemma PL.integrable_excess {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Integrable (fun p => (f p - g p)⁺) (bose t) := by
  apply ((f - g) ⊔ 0).integrable_bose _ t
  filter_upwards [eventually_lt h] with p hp
  exact posPart_eq_zero.mpr (sub_nonpos.mpr hp.le)
namespace Mask
variable (M : Mask)
lemma eventually_sideProfile (y : M.Y) :
    ∀ᶠ p in 𝓝 0, M.sideProfile y p = M.row y p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ j, (M.side y j).pl p < (M.row y).pl p :=
    eventually_all.mpr fun j => PL.eventually_lt (by simpa using M.side_lt y j)
  filter_upwards [h] with p hp
  refine le_antisymm ?_ (M.row_le y p)
  rw [sideProfile, PL.finSup_apply]
  apply finSup_le
  rintro (_|j)
  · exact le_rfl
  · exact (hp j).le
lemma eventually_profile : ∀ᶠ p in 𝓝 0, M.profile p = M.headProfile p := by
  have h : ∀ᶠ p in 𝓝 0, ∀ y, M.headProfile p < M.sideProfile y p :=
    eventually_all.mpr fun y => PL.eventually_lt (by simpa using M.headProfile_lt y)
  filter_upwards [h] with p hp
  refine le_antisymm (M.profile_le_head p) ?_
  rw [profile, PL.finInf_apply]
  apply le_finInf
  rintro (_|y)
  · exact le_rfl
  · exact (hp y).le
lemma integrable_dummyProfile (t : ℝ) : Integrable M.dummyProfile (bose t) := by
  apply M.dummyProfile.integrable_bose _ t
  filter_upwards [M.eventually_profile, eventually_all.mpr M.eventually_sideProfile]
    with p hp hs
  simp [dummyProfile_apply, hp, hs]
end Mask
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Match ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Motzkin
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
private lemma between (s t : Finset ℝ) (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) :
    ∃ c, (∀ x ∈ s, x ≤ c) ∧ (∀ y ∈ t, c ≤ y) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨c, hc⟩ := t.bddBelow
    exact ⟨c, by simp, fun _ hy => hc hy⟩
  · exact ⟨s.max' hs, s.le_max', h _ (s.max'_mem _)⟩
lemma one (s : Finset E) (D : E →ₗ[ℝ] ℝ) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ a, ∀ x ∈ s, L x + D x * a ≤ r := by
  classical
  let flat := s.filter (fun x => D x = 0)
  let lo := s.filter (fun x => D x < 0)
  let hi := s.filter (fun x => 0 < D x)
  let mix (x y : E) :=
    (D y / (D y - D x)) • x + (-D x / (D y - D x)) • y
  refine ⟨flat ∪ Finset.image₂ mix lo hi, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hz, hD⟩ := Finset.mem_filter.mp hz
      exact ⟨subset_convexHull ℝ _ hz, hD⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_image₂.mp hz
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      dsimp [mix]
      constructor
      · apply convex_convexHull ℝ _ (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
        · exact div_nonneg hy'.le hd.le
        · exact div_nonneg (neg_nonneg.mpr hx'.le) hd.le
        · rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
      · simp only [map_add, map_smul, smul_eq_mul]
        ring
  · intro L r h
    let bound (x : E) := (r - L x) / D x
    have hb : ∀ u ∈ lo.image bound, ∀ v ∈ hi.image bound, u ≤ v := by
      intro _ hu _ hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      specialize h _ (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨_, hx, _, hy, rfl⟩))
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      simp only [mix, map_add, map_smul, smul_eq_mul] at h
      field_simp at h
      dsimp only [bound]
      rw [← neg_div_neg_eq (r - L x), div_le_div_iff₀ (neg_pos.mpr hx') hy']
      linarith only [h]
    obtain ⟨a, hlo, hhi⟩ := between _ _ hb
    refine ⟨a, fun x hx => ?_⟩
    rcases lt_trichotomy (D x) 0 with hD | hD | hD
    · have := hlo _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((div_le_iff_of_neg' hD).mp this)
    · simpa [hD] using h x (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hD⟩))
    · have := hhi _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((le_div_iff₀' hD).mp this)
lemma plane (s : Finset E) (D : E →ₗ[ℝ] Plane) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ P, ∀ x ∈ s, L x + ⟪D x, P⟫ ≤ r := by
  let d (i : Fin 2) := (EuclideanSpace.projₗ i).comp D
  obtain ⟨s', hs', elim₀⟩ := one s (d 0)
  obtain ⟨t, ht, elim₁⟩ := one s' (d 1)
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, h₁⟩ := ht x hx
    have h₀ : d 0 x = 0 :=
      convexHull_min (fun y hy => (hs' y hy).2)
        ((convex_singleton _).linear_preimage (d 0)) hx
    refine ⟨convexHull_min (fun y hy => (hs' y hy).1) (convex_convexHull ..) hx, ?_⟩
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  · intro L r h
    obtain ⟨b, hb⟩ := elim₁ L r h
    obtain ⟨a, ha⟩ := elim₀ (L + b • d 1) r fun x hx => by
      simpa [mul_comm] using hb x hx
    refine ⟨!₂[a, b], fun x hx => ?_⟩
    specialize ha x hx
    change L x + b * D x 1 + D x 0 * a ≤ r at ha
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    linarith only [ha]
end Motzkin
namespace Pair
lemma matching (s t : Finset Pair) :
    ∃ u : Finset (Pair × Pair),
      (∀ x ∈ u, x.1 ∈ convexHull ℝ (s : Set Pair) ∧
        x.2 ∈ convexHull ℝ (t : Set Pair) ∧ x.1.site = x.2.site) ∧
      ∀ (X : Plane) (r : ℝ), (∀ x ∈ u, x.1 X + x.2.b ≤ r) →
        ∃ P Q, P + Q = X ∧ ∀ p ∈ s, ∀ q ∈ t, p P + q Q ≤ r := by
  let D := siteLinear.comp (LinearMap.snd ℝ Pair Pair) -
    siteLinear.comp (LinearMap.fst ℝ Pair Pair)
  obtain ⟨u, hu, elim⟩ := Motzkin.plane (s ×ˢ t) D
  refine ⟨u, ?_, ?_⟩
  · have h : convexHull ℝ ((s ×ˢ t : Finset _) : Set (Pair × Pair)) ⊆
        convexHull ℝ (s : Set Pair) ×ˢ convexHull ℝ (t : Set Pair) := by
      refine convexHull_min ?_ ((convex_convexHull ..).prod (convex_convexHull ..))
      rw [Finset.coe_product]
      apply Set.prod_mono (subset_convexHull ..) (subset_convexHull ..)
    intro x hx
    obtain ⟨hx, he⟩ := hu _ hx
    exact ⟨(h hx).1, (h hx).2, (sub_eq_zero.mp he).symm⟩
  · intro X r h
    obtain ⟨Q, hQ⟩ := elim ((evalLinear X).comp (LinearMap.fst ..) +
      bLinear.comp (LinearMap.snd ..)) r h
    refine ⟨X-Q, Q, sub_add_cancel .., fun p hp q hq => ?_⟩
    specialize hQ (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    change p X + q.b + ⟪q.site - p.site, Q⟫ ≤ r at hQ
    simp only [apply_def, inner_sub_left, inner_sub_right] at hQ ⊢
    linarith only [hQ]
variable {s : Finset Pair}
lemma dominated_of_le {a : Pair} (hs : s.Nonempty) (ha : a.pl ≤ s.sup' hs Pair.pl) :
    ∃ p ∈ convexHull ℝ (s : Set Pair), p.site = a.site ∧ a.b ≤ p.b := by
  let q : Pair := ⟨a.site, -a.b⟩
  obtain ⟨u, hu, elim⟩ := matching s {q}
  have h (r) (hr : ∀ x ∈ u, x.1 0 + x.2.b ≤ r) : 0 ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim 0 r hr
    have he : Q = -P := by linear_combination (norm := abel) e
    subst Q
    have hp := ha P
    rw [PL.sup'_apply] at hp
    obtain ⟨p, hp', hp⟩ := (Finset.le_sup'_iff hs).mp hp
    specialize h p hp' q (Finset.mem_singleton_self _)
    have : q (-P) = -a P := by simp [q, apply_def]; ring
    rw [this] at h
    change a P ≤ p P at hp
    linarith only [h, hp]
  have hn : u.Nonempty := by
    by_contra hempty
    specialize h (-1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    linarith
  obtain ⟨x, hx, hmax⟩ := u.exists_max_image (fun x => x.1 0 + x.2.b) hn
  specialize h _ hmax
  obtain ⟨h₁, h₂, he⟩ := hu x hx
  have hq : x.2 = q := by simpa using h₂
  rw [hq] at h he
  exact ⟨_, h₁, he, sub_nonneg.mp (by simpa [q, sub_eq_add_neg] using h)⟩
lemma mem_of_le {A : Set Pair} (hA : Convex ℝ A)
    (down : ∀ x a b, b ≤ a → Pair.mk x a ∈ A → Pair.mk x b ∈ A)
    (hs : s.Nonempty) (h : (s : Set Pair) ⊆ A)
    {p : Pair} (hp : p.pl ≤ s.sup' hs Pair.pl) : p ∈ A := by
  obtain ⟨q, hq, e, hb⟩ := dominated_of_le hs hp
  apply down p.site q.b p.b hb
  rw [← e]
  exact convexHull_min h hA hq
lemma convex_setOf_pl_le (f : PL) : Convex ℝ {p : Pair | p.pl ≤ f} := by
  intro p hp q hq a b ha hb e P
  simp only [pl_apply, add_apply, smul_apply]
  calc
    _ ≤ a * f P + b * f P :=
      add_le_add (mul_le_mul_of_nonneg_left (hp P) ha)
        (mul_le_mul_of_nonneg_left (hq P) hb)
    _ = _ := by rw [← add_mul, e, one_mul]
lemma pl_le_of_mem_convexHull (hs : s.Nonempty) {p : Pair}
    (hp : p ∈ convexHull ℝ (s : Set Pair)) : p.pl ≤ s.sup' hs Pair.pl :=
  convexHull_min (fun _ h => Finset.le_sup' Pair.pl h) (convex_setOf_pl_le _) hp
lemma pl_le_iff (p q : Pair) :
    p.pl ≤ q.pl ↔ p.site = q.site ∧ p.b ≤ q.b := by
  constructor
  · intro h
    obtain ⟨r, hr, he, hb⟩ := dominated_of_le (a := p) (Finset.singleton_nonempty q) (by simpa)
    have : r = q := by simpa using hr
    subst r
    exact ⟨he.symm, hb⟩
  · rintro ⟨he, hb⟩ P
    simpa [apply_def, he]
end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Conv ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace PL
variable {f g h k l : PL}
lemma FiniteConv.symm (h : f.FiniteConv g) : g.FiniteConv f := by
  obtain ⟨M, h⟩ := h
  exact ⟨M, fun P => by simpa [add_comm] using h (-P)⟩
lemma FiniteConv.mono (hc : f.FiniteConv g) (hf : f ≤ h) (hg : g ≤ k) :
    h.FiniteConv k := by
  obtain ⟨M, h⟩ := hc
  exact ⟨M, fun P => (h P).trans (add_le_add (hf _) (hg _))⟩
lemma finiteConv_of_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : f.FiniteConv g :=
  ⟨0, fun _ => add_nonneg (hf _) (hg _)⟩
def IsConv (f g h : PL) : Prop :=
  (∀ P Q, h (P + Q) ≤ f P + g Q) ∧
  (∀ X, ∃ P Q, P + Q = X ∧ h X = f P + g Q)
lemma isConv_of_le (lower : ∀ P Q, h (P + Q) ≤ f P + g Q)
    (upper : ∀ X, ∃ P Q, P + Q = X ∧ f P + g Q ≤ h X) : IsConv f g h := by
  refine ⟨lower, fun X => ?_⟩
  obtain ⟨P, Q, rfl, e⟩ := upper X
  exact ⟨P, Q, rfl, (lower _ _).antisymm e⟩
lemma IsConv.finiteConv (hc : IsConv f g h) : f.FiniteConv g :=
  ⟨h 0, fun P => by simpa using hc.1 P (-P)⟩
lemma IsConv.le_iff (hc : IsConv f g h) :
    k ≤ h ↔ ∀ P Q, k (P + Q) ≤ f P + g Q := by
  refine ⟨fun e P Q => (e _).trans (hc.1 P Q), fun e X => ?_⟩
  obtain ⟨P, Q, rfl, he⟩ := hc.2 X
  rw [he]
  exact e _ _
lemma IsConv.unique (hc : IsConv f g h) (hc' : IsConv f g k) : h = k :=
  le_antisymm (hc'.le_iff.mpr hc.1) (hc.le_iff.mpr hc'.1)
lemma IsConv.symm (hc : IsConv f g h) : IsConv g f h := by
  constructor
  · intro P Q
    simpa [add_comm] using hc.1 Q P
  · intro X
    obtain ⟨P, Q, rfl, e⟩ := hc.2 X
    exact ⟨Q, P, add_comm .., e.trans (add_comm ..)⟩
lemma IsConv.inf_left (hf : IsConv f h k) (hg : IsConv g h l) :
    IsConv (f ⊓ g) h (k ⊓ l) := by
  apply isConv_of_le
  · intro P Q
    rw [inf_apply, inf_apply, min_add]
    exact min_le_min (hf.1 _ _) (hg.1 _ _)
  · intro X
    simp only [inf_apply]
    rcases le_total (k X) (l X) with h | h
    · rw [min_eq_left h]
      obtain ⟨P, Q, rfl, e⟩ := hf.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_left ..) le_rfl⟩
    · rw [min_eq_right h]
      obtain ⟨P, Q, rfl, e⟩ := hg.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_right ..) le_rfl⟩
lemma IsConv.inf_right (hf : IsConv h f k) (hg : IsConv h g l) :
    IsConv h (f ⊓ g) (k ⊓ l) :=
  (hf.symm.inf_left hg.symm).symm
lemma exists_cvx_isConv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    ∃ h, h.Cvx ∧ IsConv f g h := by
  obtain ⟨s, hs, ef⟩ := hf
  obtain ⟨t, ht, eg⟩ := hg
  obtain ⟨u, hu, elim⟩ := Pair.matching s t
  let F (x : Pair × Pair) := x.1.pl + const x.2.b
  have upper (X r) (h : ∀ x ∈ u, F x X ≤ r) :
      ∃ P Q, P + Q = X ∧ f P + g Q ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim X r h
    refine ⟨P, Q, e, ?_⟩
    rw [ef, eg, sup'_apply, sup'_apply]
    obtain ⟨p, hp, ep⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
    obtain ⟨q, hq, eq⟩ := t.exists_mem_eq_sup' ht (fun q => q.pl Q)
    rw [ep, eq]
    exact h p hp q hq
  have hn : u.Nonempty := by
    by_contra hempty
    obtain ⟨M, hM⟩ := hc
    obtain ⟨P, Q, e, h⟩ := upper 0 (M - 1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    have : Q = -P := by linear_combination (norm := abel) e
    subst Q
    linarith [hM P]
  refine ⟨u.sup' hn F, cvx_sup' hn (fun x _ => x.1.cvx.add (cvx_const _)), ?_⟩
  apply isConv_of_le
  · intro P Q
    rw [sup'_apply]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨hsx, htx, e⟩ := hu _ hx
    calc
      _ = x.1.pl P + x.2.pl Q := by
        simp only [F, add_apply, const_apply, Pair.pl_apply, Pair.apply_def, e, inner_add_right]
        ring
      _ ≤ _ := by
        rw [ef, eg]
        exact add_le_add (Pair.pl_le_of_mem_convexHull hs hsx P)
          (Pair.pl_le_of_mem_convexHull ht htx Q)
  · exact fun X => upper _ _ (fun x hx => Finset.le_sup' F hx X)
lemma exists_isConv (hc : f.FiniteConv g) : ∃ h, IsConv f g h := by
  induction f using PL.inf_induction with
  | base f hf =>
    induction g using PL.inf_induction with
    | base g hg =>
      obtain ⟨_, _, h⟩ := exists_cvx_isConv hf hg hc
      exact ⟨_, h⟩
    | inf _ _ h k =>
      obtain ⟨_, h⟩ := h (hc.mono le_rfl inf_le_left)
      obtain ⟨_, k⟩ := k (hc.mono le_rfl inf_le_right)
      exact ⟨_, h.inf_right k⟩
  | inf _ _ h k =>
    obtain ⟨_, h⟩ := h (hc.mono inf_le_left le_rfl)
    obtain ⟨_, k⟩ := k (hc.mono inf_le_right le_rfl)
    exact ⟨_, h.inf_left k⟩
lemma FiniteConv.isConv (hc : f.FiniteConv g) : IsConv f g (f.conv g) :=
  Classical.epsilon_spec (exists_isConv hc)
lemma IsConv.conv_eq (hc : IsConv f g h) : f.conv g = h :=
  hc.finiteConv.isConv.unique hc
lemma Cvx.conv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    (f.conv g).Cvx := by
  obtain ⟨_, h, h'⟩ := exists_cvx_isConv hf hg hc
  rwa [h'.conv_eq]
namespace FiniteConv
variable (hc : f.FiniteConv g)
include hc
lemma le_add (P Q) : f.conv g (P + Q) ≤ f P + g Q := hc.isConv.1 _ _
lemma attain (X) : ∃ P Q, P + Q = X ∧ f.conv g X = f P + g Q := hc.isConv.2 _
lemma le_iff : h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := hc.isConv.le_iff
lemma le_apply_iff (X : Plane) (r : ℝ) :
    r ≤ f.conv g X ↔ ∀ P Q, P + Q = X → r ≤ f P + g Q := by
  constructor
  · rintro h P Q rfl
    exact h.trans (hc.le_add P Q)
  · intro h
    obtain ⟨P, Q, e, e'⟩ := hc.attain X
    exact (h _ _ e).trans e'.ge
lemma conv_comm : f.conv g = g.conv f := hc.isConv.symm.conv_eq.symm
lemma conv_mono (hf : f ≤ h) (hg : g ≤ k) : f.conv g ≤ h.conv k :=
  (hc.mono hf hg).le_iff.mpr (fun P Q => (hc.le_add P Q).trans (add_le_add (hf _) (hg _)))
end FiniteConv
lemma le_conv_iff :
    f.FiniteConv g ∧ h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := by
  refine ⟨fun ⟨hc, h⟩ => hc.le_iff.mp h, fun H => ?_⟩
  have hc : f.FiniteConv g := ⟨h 0, fun P => by simpa using H P (-P)⟩
  exact ⟨hc, hc.le_iff.mpr H⟩
lemma conv_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f.conv g :=
  (finiteConv_of_nonneg hf hg).le_iff.mpr (fun _ _ => add_nonneg (hf _) (hg _))
lemma finiteConv_of_bound (X : Plane) (b : ℝ)
    (H : ∀ P Q, P + Q = X → b ≤ f P + g Q) : f.FiniteConv g := by
  obtain ⟨K, hK⟩ := g.exists_lipschitz
  refine ⟨b - K * ‖X‖, fun P => ?_⟩
  have h : g (X + -P) - g (-P) ≤ K * ‖X‖ := by
    apply (le_abs_self _).trans
    simpa [Real.dist_eq, dist_eq_norm] using hK.dist_le_mul (X + -P) (-P)
  linarith [H P (X + -P) (by abel)]
lemma finiteConv_inf_left :
    (f ⊓ g).FiniteConv h ↔ f.FiniteConv h ∧ g.FiniteConv h :=
  ⟨fun hc => ⟨hc.mono inf_le_left le_rfl, hc.mono inf_le_right le_rfl⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_left hg.isConv).finiteConv⟩
lemma finiteConv_inf_right :
    h.FiniteConv (f ⊓ g) ↔ h.FiniteConv f ∧ h.FiniteConv g :=
  ⟨fun hc => ⟨hc.mono le_rfl inf_le_left, hc.mono le_rfl inf_le_right⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_right hg.isConv).finiteConv⟩
lemma conv_inf_left (hf : f.FiniteConv h) (hg : g.FiniteConv h) :
    (f ⊓ g).conv h = f.conv h ⊓ g.conv h :=
  (hf.isConv.inf_left hg.isConv).conv_eq
lemma conv_inf_right (hf : h.FiniteConv f) (hg : h.FiniteConv g) :
    h.conv (f ⊓ g) = h.conv f ⊓ h.conv g :=
  (hf.isConv.inf_right hg.isConv).conv_eq
section
variable {ι : Type*} {s : Finset ι}
lemma isConv_inf' (hs : s.Nonempty) {f g : ι → PL}
    (hc : ∀ i ∈ s, IsConv (f i) h (g i)) :
    IsConv (s.inf' hs f) h (s.inf' hs g) := by
  apply isConv_of_le
  · intro P Q
    rw [inf'_apply, inf'_apply]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => f i P)
    rw [e]
    exact (Finset.inf'_le _ hi).trans ((hc _ hi).1 P Q)
  · intro X
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => g i X)
    obtain ⟨P, Q, hx, e'⟩ := (hc i hi).2 X
    refine ⟨P, Q, hx, ?_⟩
    rw [inf'_apply, inf'_apply, e, e']
    exact add_le_add (Finset.inf'_le (fun i => f i P) hi) le_rfl
lemma conv_inf'_left (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, (f i).FiniteConv h) :
    (s.inf' hs f).conv h = s.inf' hs (fun i => (f i).conv h) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv)).conv_eq
lemma conv_inf'_right (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, h.FiniteConv (f i)) :
    h.conv (s.inf' hs f) = s.inf' hs (fun i => h.conv (f i)) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.conv_eq
lemma finiteConv_inf'_left (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).FiniteConv h ↔ ∀ i ∈ s, (f i).FiniteConv h :=
  ⟨fun hc _ hi => hc.mono (Finset.inf'_le _ hi) le_rfl,
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv)).finiteConv⟩
lemma finiteConv_inf'_right (hs : s.Nonempty) (f : ι → PL) :
    h.FiniteConv (s.inf' hs f) ↔ ∀ i ∈ s, h.FiniteConv (f i) :=
  ⟨fun hc _ hi => hc.mono le_rfl (Finset.inf'_le _ hi),
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.finiteConv⟩
end
lemma FiniteConv.split_iff (hc : f.FiniteConv g) (p : Pair) :
    p.pl ≤ f.conv g ↔ ∃ a b : ℝ, a + b = p.b ∧
      (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g := by
  rw [hc.le_iff]
  constructor
  · intro H
    let F (P : Plane) := f P - ⟪p.site, P⟫
    let G (Q : Plane) := g Q - ⟪p.site, Q⟫
    have h (Q P) : p.b - G Q ≤ F P := by
      specialize H P Q
      rw [Pair.pl_apply, Pair.apply_def, inner_add_right] at H
      dsimp [F, G]
      linarith
    let a := ⨅ P, F P
    refine ⟨a, p.b - a, by ring, fun P => ?_, fun Q => ?_⟩
    · have ha : a ≤ F P := by
        apply ciInf_le
        exact ⟨_, Set.forall_mem_range.mpr (h 0)⟩
      exact add_le_of_le_sub_left ha
    · have ha : p.b - G Q ≤ a := le_ciInf (h Q)
      rw [Pair.pl_apply, Pair.mk_apply]
      dsimp [G] at ha
      linarith
  · rintro ⟨a, b, e, h, k⟩ P Q
    refine le_trans ?_ (add_le_add (h P) (k Q))
    simp only [Pair.pl_apply, Pair.apply_def, inner_add_right]
    linarith
lemma FiniteConv.split (hc : f.FiniteConv g) {p : Pair} (hp : p.pl ≤ f.conv g) :
    ∃ a b : ℝ, a + b = p.b ∧ (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g :=
  (hc.split_iff p).mp hp
lemma IsConv.smul (hc : IsConv f g h) {a : ℝ} (ha : 0 ≤ a) :
    IsConv (a • f) (a • g) (a • h) := by
  constructor
  · intro P Q
    rw [smul_apply, smul_apply, smul_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hc.1 P Q) ha
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 X
    exact ⟨P, Q, e, by simp only [smul_apply, e', mul_add]⟩
lemma IsConv.preScale (hc : IsConv f g h) {a : ℝ} (ha : a ≠ 0) :
    IsConv (f.preScale a) (g.preScale a) (h.preScale a) := by
  constructor
  · intro P Q
    rw [preScale_apply, smul_add]
    exact hc.1 _ _
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 (a • X)
    refine ⟨a⁻¹ • P, a⁻¹ • Q, ?_, ?_⟩
    · rw [← smul_add, e, inv_smul_smul₀ ha]
    · simp only [preScale_apply, smul_inv_smul₀ ha, e']
lemma IsConv.rescale (hc : IsConv f g h) {a : ℝ} (ha : 0 < a) :
    IsConv (f.rescale a) (g.rescale a) (h.rescale a) :=
  (hc.preScale ha.ne').smul (inv_nonneg.mpr ha.le)
lemma FiniteConv.rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).FiniteConv (g.rescale a) :=
  (hc.isConv.rescale ha).finiteConv
lemma FiniteConv.conv_rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).conv (g.rescale a) = (f.conv g).rescale a :=
  (hc.isConv.rescale ha).conv_eq
lemma Homog.conv (hf : f.Homog) (hg : g.Homog) (hc : f.FiniteConv g) :
    (f.conv g).Homog := by
  have H (a : ℝ) (ha : 0 < a) (P) : f.conv g (a • P) = a * f.conv g P := by
    have h := hc.conv_rescale ha
    rw [hf.rescale_eq ha, hg.rescale_eq ha] at h
    have hp := DFunLike.congr_fun h P
    rw [rescale_apply, eq_div_iff_mul_eq ha.ne'] at hp
    rw [← hp, mul_comm]
  intro a ha P
  rcases ha.eq_or_lt with rfl | ha
  · have h := H 2 (by norm_num) 0
    simp only [smul_zero] at h
    rw [zero_smul, zero_mul]
    linarith
  · exact H a ha P
end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Perturb ===
section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Pair
open Filter Topology Function
variable {ι : Type*} [Finite ι]
lemma exists_b_injective_approx (f : ι → Pair) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ι → Pair, Injective (fun i => (g i).b) ∧
      ∀ i P, f i P - ε < g i P ∧ g i P < f i P := by
  classical
  let := Fintype.ofFinite ι
  let k (i : ι) : ℝ := (Fintype.equivFin ι i).val + 1
  have hk (i) : 0 < k i := by unfold k; positivity
  have hinj : Injective k := fun i j e =>
    (Fintype.equivFin ι).injective (Fin.ext (Nat.cast_injective (add_right_cancel e)))
  let b (t : ℝ) (i : ι) := (f i).b - t * k i
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t * k i < ε := by
    rw [eventually_all]
    intro i
    exact (continuousWithinAt_id.mul continuousWithinAt_const).eventually
      (gt_mem_nhds (by simpa using hε))
  have hsep : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, b t i = b t j → i = j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : (f i).b = (f j).b
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h
      simp only [b, e] at h
      exact hinj (mul_left_cancel₀ ht.ne' (sub_right_inj.mp h))
    · have hc : Continuous (fun t => b t i - b t j) := by unfold b; fun_prop
      have h0 : b 0 i - b 0 j ≠ 0 := by simpa [b, sub_eq_zero]
      filter_upwards [hc.continuousWithinAt.eventually (eventually_ne_nhds h0)] with t h h'
      exact (h (sub_eq_zero.mpr h')).elim
  obtain ⟨t, ⟨hsmall, hsep⟩, ht⟩ :=
    ((hsmall.and hsep).and (eventually_mem_nhdsWithin)).exists
  refine ⟨fun i => ⟨(f i).site, b t i⟩, fun _ _ => hsep _ _, fun i P => ?_⟩
  have := mul_pos (show 0 < t from ht) (hk i)
  specialize hsmall i
  simp only [apply_def, b]
  constructor <;> linarith
end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.ShiftBasic ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
open MvPowerSeries
variable {σ τ ρ R : Type*} [CommRing R] [Finite σ]
lemma subst_rename (e : σ → τ) {a : τ → MvPowerSeries ρ R} (ha : HasSubst a)
    (f : MvPowerSeries σ R) : subst a (rename e f) = subst (a ∘ e) f := by
  rw [rename_eq_subst, subst_comp_subst_apply (.X_comp _) ha]
  congr 1
  funext i
  exact subst_X ha _
lemma subst_rename_of_eq (e : σ → τ) {a : τ → MvPowerSeries τ R} (ha : HasSubst a)
    (h : ∀ i, a (e i) = X (e i)) (f : MvPowerSeries σ R) :
    subst a (rename e f) = rename e f := by
  have he : a ∘ e = X ∘ e := funext h
  rw [subst_rename e ha, he, rename_eq_subst]
end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R S L X Y : Type} [CommRing R] [CommRing S] (z : Y → Signal R L X)
namespace Signal
lemma shift_apply (p : Signal R L (X ⊕ Y)) (l : L) :
    shift z p l = MvPolynomial.aeval (fun i => shiftVar z i l) (p l) := rfl
lemma shift_var (i : X ⊕ Y) : shift z (var i) = shiftVar z i := by
  funext l
  rw [shift_apply, var_apply, MvPolynomial.aeval_X]
lemma shift_rename (p : Signal R L X) :
    shift z (rename Sum.inl p) = rename Sum.inl p := by
  funext l
  rw [shift_apply, rename_apply, MvPolynomial.aeval_rename, MvPolynomial.rename_eq_aeval]
  rfl
lemma map_shiftVar (φ : R →+* S) (i : X ⊕ Y) :
    map φ (shiftVar z i) = shiftVar (fun y => map φ (z y)) i := by
  cases i <;> simp [shiftVar, map_rename]
lemma map_shift (φ : R →+* S) (p : Signal R L (X ⊕ Y)) :
    map φ (shift z p) = shift (fun y => map φ (z y)) (map φ p) := by
  funext l
  rw [map_apply, shift_apply, shift_apply, map_apply]
  simp_rw [← map_shiftVar, map_apply]
  exact MvPolynomial.map_eval₂ ..
open MvPowerSeries
lemma subst_shiftVar (l : L) (p : Signal R L (X ⊕ Y)) :
    subst (fun i => (↑(shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (p l : MvPowerSeries _ R) =
      (↑(shift z p l) : MvPowerSeries (X ⊕ Y) R) := by
  rw [subst_coe, shift_apply]
  simpa using (MvPolynomial.comp_aeval_apply (fun i => shiftVar z i l)
    (MvPolynomial.coeToMvPowerSeries.algHom R) (p l)).symm
lemma hasSubst_shiftVar [Finite X] [Finite Y] {z : Y → Signal R L X}
    (h : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0) (l : L) :
    HasSubst (fun i => (↑(shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) := by
  refine hasSubst_of_constantCoeff_zero (fun i => ?_)
  change MvPolynomial.constantCoeff (shiftVar z i l) = 0
  cases i <;> simp [shiftVar, var_apply, Signal.rename_apply, h]
end Signal
namespace BoseWeight
lemma shift_apply (w : BoseWeight R L (X ⊕ Y)) (l : L) :
    shift z w l = MvPowerSeries.subst
      (fun i => (↑(Signal.shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (w l) := rfl
variable {z} [Finite X] [Finite Y]
  (h : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
include h
lemma shift_mul (w w' : BoseWeight R L (X ⊕ Y)) :
    shift z (w * w') = shift z w * shift z w' :=
  funext fun l => MvPowerSeries.subst_mul (Signal.hasSubst_shiftVar h l) _ _
lemma shift_rename (w : BoseWeight R L X) :
    shift z (rename Sum.inl w) = rename Sum.inl w := by
  funext l
  rw [shift_apply, rename_apply, SeriesBlocks.subst_rename_of_eq _
    (Signal.hasSubst_shiftVar h l)]
  exact fun i => MvPolynomial.coe_X _
lemma shift_neg_shift (w : BoseWeight R L (X ⊕ Y)) : shift (-z) (shift z w) = w := by
  have hn : ∀ y l, MvPolynomial.constantCoeff ((-z) y l) = 0 := by simpa
  have he (i) : Signal.shift (-z) (Signal.shiftVar z i) = Signal.var i := by
    cases i <;> simp [Signal.shiftVar, Signal.shift_var, Signal.shift_rename]
  funext l
  rw [shift_apply, shift_apply, MvPowerSeries.subst_comp_subst_apply
    (Signal.hasSubst_shiftVar h l) (Signal.hasSubst_shiftVar hn l)]
  simp only [Signal.subst_shiftVar, he, Signal.var_apply, MvPolynomial.coe_X,
    MvPowerSeries.subst_self, id_eq]
end BoseWeight
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.TapPL ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor
variable {R L X : Type} [CommRing R] {T : Bose R L X}
  {x y : Signal R L X} {f g : PL} {ι : Type*}
lemma Read.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Read x (f i)) : T.Read x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h
lemma Read.zero (f : PL) : T.Read 0 f := by
  induction f using PL.induction with
  | pair a => exact .tap (.zero a)
  | sup _ _ h h' => exact h.sup h'
  | inf _ _ h _ => exact h.mono inf_le_left
lemma Read.add_same (hx : T.Read x f) (hy : T.Read y f) :
    T.Read (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)
lemma Read.sum {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Read (z i) f) : T.Read (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Read x f) (fun _ _ => Read.add_same) (.zero f) h
namespace Tapped
lemma zero (hf : f.Cvx) : T.Tapped 0 f :=
  ⟨hf, fun _ _ => .zero _⟩
lemma add (hx : T.Tapped x f) (hy : T.Tapped y f) :
    T.Tapped (x + y) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).add (hy.2 _ h)⟩
lemma smul (hx : T.Tapped x f) (r : R) : T.Tapped (r • x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).smul r⟩
lemma neg (hx : T.Tapped x f) : T.Tapped (-x) f :=
  ⟨hx.1, fun _ h => (hx.2 _ h).neg⟩
lemma sum {s : Finset ι} {z : ι → Signal R L X} (hf : f.Cvx)
    (h : ∀ i ∈ s, T.Tapped (z i) f) : T.Tapped (∑ i ∈ s, z i) f :=
  ⟨hf, fun _ ha => .sum fun _ hi => (h _ hi).2 _ ha⟩
lemma mono (hx : T.Tapped x f) (hg : g.Cvx) (h : g ≤ f) : T.Tapped x g :=
  ⟨hg, fun _ ha => hx.2 _ (ha.trans h)⟩
lemma read (hx : T.Tapped x f) : T.Read x f := by
  obtain ⟨⟨s, hs, rfl⟩, h⟩ := hx
  exact .sup' hs fun _ ha => .tap (h _ (Finset.le_sup' _ ha))
end Tapped
lemma Taps.one (s : Plane) : T.Taps 1 ⟨s, 0⟩ := by
  rw [← map_one (Signal.C (R := R) (L := L) (X := X))]
  exact .has fun _ _ _ => rfl
lemma Taps.pow {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) ⟨a.site, n * a.b⟩ := by
  induction n with
  | zero => simpa using Taps.one (T := T) a.site
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx
lemma Taps.pow_rescale {a : Pair} (hx : T.Taps x a) (n : ℕ) :
    T.Taps (x ^ n) (a.rescale (n : ℝ)⁻¹) := by
  simpa only [Pair.rescale, div_inv_eq_mul, mul_comm] using hx.pow n
lemma Tapped.pow (hx : T.Tapped x f) {n : ℕ} (hn : 0 < n) :
    T.Tapped (x ^ n) (f.rescale (n : ℝ)⁻¹) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hx.1.rescale (by positivity), fun a ha => ?_⟩
  have ha' := PL.rescale_mono _ h.le ha
  simp only [← Pair.pl_rescale _ h.ne', PL.rescale_rescale, inv_mul_cancel₀ h.ne',
    PL.rescale_one] at ha'
  simpa only [Pair.rescale_rescale, mul_inv_cancel₀ h.ne', Pair.rescale_one] using
    (hx.2 _ ha').pow_rescale n
lemma Read.frob (hx : T.Read x f) (p j : ℕ) [Fact p.Prime] [CharP R p] :
    T.Read (x ^ p ^ j) (f.rescale ((p : ℝ) ^ j)⁻¹) := by
  have hp := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow]
  have hn : 0 < ((p ^ j : ℕ) : ℝ)⁻¹ := by positivity
  induction hx with
  | tap h =>
    rw [← Pair.pl_rescale _ hn.ne']
    exact .tap (h.pow_rescale _)
  | @add x y f g _ _ hx hy =>
    have hadd : (x + y) ^ p ^ j = x ^ p ^ j + y ^ p ^ j :=
      funext fun l => add_pow_char_pow (x l) (y l) p j
    rw [hadd]
    refine (hx.add hy).mono ?_
    intro P
    simp only [PL.inf_apply, PL.rescale_apply, min_div_div_right hn.le, le_refl]
  | sup _ _ hx hy =>
    refine (hx.sup hy).mono ?_
    intro P
    simp only [PL.sup_apply, PL.rescale_apply, max_div_div_right hn.le, le_refl]
  | mono _ h hx => exact hx.mono (PL.rescale_mono _ hn.le h)
lemma Taps.tapped {a : Pair} (hx : T.Taps x a) : T.Tapped x a.pl := by
  refine ⟨a.cvx, fun b hb => ?_⟩
  obtain ⟨e, h⟩ := (b.pl_le_iff a).mp hb
  change T.Taps x ⟨b.site, b.b⟩
  rw [e]
  exact hx.lower h
lemma tapped_sup'_pl {s : Finset Pair} (hs : s.Nonempty) (h : ∀ a ∈ s, T.Taps x a) :
    T.Tapped x (s.sup' hs Pair.pl) :=
  ⟨PL.cvx_sup'_pl hs, fun _ ha =>
    Pair.mem_of_le (A := {a | T.Taps x a})
      (fun _ ha _ hb _ _ => Taps.convex ha hb)
      (fun _ _ _ hab ha => Taps.lower ha hab) hs (fun {_} => h _) ha⟩
lemma Tapped.sup (hf : T.Tapped x f) (hg : T.Tapped x g) :
    T.Tapped x (f ⊔ g) := by
  classical
  obtain ⟨s, hs, rfl⟩ := hf.1
  obtain ⟨u, hu, rfl⟩ := hg.1
  rw [← Finset.sup'_union hs hu]
  refine tapped_sup'_pl _ fun a ha => ?_
  rcases Finset.mem_union.mp ha with ha | ha
  · exact hf.2 a (Finset.le_sup' _ ha)
  · exact hg.2 a (Finset.le_sup' _ ha)
lemma Tapped.sup' {s : Finset ι} (hs : s.Nonempty) {f : ι → PL}
    (h : ∀ i ∈ s, T.Tapped x (f i)) : T.Tapped x (s.sup' hs f) :=
  Finset.sup'_induction hs _ (fun _ h₁ _ h₂ => h₁.sup h₂) h
lemma Tapped.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Tapped x (f i)) : T.Tapped x (finSup f) :=
  finSup_induction (fun _ _ => Tapped.sup) h
lemma Read.finSup [Finite ι] [Nonempty ι] {f : ι → PL}
    (h : ∀ i, T.Read x (f i)) : T.Read x (finSup f) :=
  finSup_induction (fun _ _ => Read.sup) h
lemma Tapped.mul (hx : T.Tapped x f) (hy : T.Tapped y g)
    (hc : f.FiniteConv g) : T.Tapped (x * y) (f.conv g) := by
  refine ⟨hx.1.conv hy.1 hc, fun a ha => ?_⟩
  obtain ⟨b, c, e, hb, hc⟩ := hc.split ha
  simpa only [e] using (hx.2 _ hb).mul (hy.2 _ hc)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Universal ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R L X Y Z J : Type} [CommRing R] [Finite J]
  {T : Bose R L X} {U : Bose R L Y}
lemma addRows_embeds_iff {r : Z → Pair} {e : X ⊕ Z → Y} (he : Function.Injective e) :
    (T.addRows r).Embeds U e ↔
      T.Embeds U (e ∘ Sum.inl) ∧ ∀ z, U.row (e (.inr z)) = r z :=
  ⟨fun h => ⟨(T.embeds_addRows r).trans h, fun z => h.row (.inr z)⟩,
    fun h => h.1.addRows he h.2⟩
lemma addTaps_embeds_iff {b : J → Pair} {z : J → Signal R L X} {e : X → Y} :
    (T.addTaps b z).Embeds U e ↔
      T.Embeds U e ∧ ∀ j, U.Taps (Signal.rename e (z j)) (b j) :=
  ⟨fun h => ⟨(T.embeds_addTaps b z).trans h, fun j => h.tap (.inr j)⟩,
    fun h => h.1.addTaps h.2⟩
lemma addTap_embeds_iff {b : Pair} {z : Signal R L X} {e : X → Y} :
    (T.addTap b z).Embeds U e ↔
      T.Embeds U e ∧ U.Taps (Signal.rename e z) b := by
  simp [addTap, addTaps_embeds_iff]
theorem prod_embeds_iff {L' : Type} {U : Bose R L' Y} {V : Bose R (L × L') Z}
    {e : X ⊕ Y → Z} (he : Function.Injective e) :
    (T.prod U).Embeds V e ↔
      (T.comap Prod.fst).Embeds V (e ∘ Sum.inl) ∧
      (U.comap Prod.snd).Embeds V (e ∘ Sum.inr) := by
  constructor
  · intro h
    refine ⟨⟨he.comp Sum.inl_injective,
        fun _ _ _ k => ⟨(h.label k).1.1, (h.label k).2⟩,
        fun x => h.row (.inl x), ?_⟩,
      ⟨he.comp Sum.inr_injective,
        fun _ _ _ k => ⟨(h.label k).1.2, (h.label k).2⟩,
        fun y => h.row (.inr y), ?_⟩⟩
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inl i)
    · intro i
      rw [← Signal.rename_rename]
      exact h.tap (Sum.inr i)
  · rintro ⟨h, g⟩
    refine ⟨he, fun _ _ _ k => ⟨⟨(h.label k).1, (g.label k).1⟩, (h.label k).2⟩,
      Sum.rec h.row g.row, ?_⟩
    rintro (i | j) <;> simp only [prod, Sum.elim_inl, Sum.elim_inr,
      Signal.comap_rename, Signal.rename_rename]
    · exact h.tap i
    · exact g.tap j
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Embedding ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X Z α : Type} [CommRing R] [Finite α]
namespace Mask
variable (M : Mask)
lemma rename_share (f : X → Z) (j : M.Y → X) (z : Signal R L X) (c : Option M.Y) :
    Signal.rename f (M.share j z c) = M.share (f ∘ j) (Signal.rename f z) c := by
  cases c <;> simp
lemma rename_tapSig (f : X → Z) (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    Signal.rename f (M.tapSig j z i) = M.tapSig (f ∘ j) (Signal.rename f z) i := by
  cases i
  · exact M.rename_share f j z none
  · exact Signal.rename_var f _
structure Applied (T : Bose R L X) (j : M.Y → X) (z : Signal R L X) : Prop where
  row (y : M.Y) : T.row (j y) = M.row y
  tap (i : M.Tap) : T.Taps (M.tapSig j z i) (M.tapLoc i)
namespace Applied
variable {M} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X} (h : M.Applied T j z)
include h
lemma head (i : M.I) : T.Taps (M.share j z none) (M.head i) :=
  h.tap (.inl i)
lemma side (y : M.Y) (i : M.J y) : T.Taps (Signal.var (j y)) (M.side y i) :=
  h.tap (.inr ⟨y, i⟩)
lemma sideFacet (y : M.Y) (i : Option (M.J y)) :
    T.Taps (Signal.var (j y)) (M.sideFacet y i) := by
  cases i with
  | none => rw [sideFacet_none, ← h.row]; exact .row _
  | some i => exact h.side y i
lemma rename {U : Bose R L Z} {f : X → Z} (hf : T.Embeds U f) :
    M.Applied U (f ∘ j) (Signal.rename f z) where
  row y := (hf.row _).trans (h.row y)
  tap i := by rw [← rename_tapSig]; exact hf.taps (h.tap i)
end Applied
end Mask
namespace Bose
lemma mask_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : Mask} {z : Signal R L X} {f : X ⊕ M.Y → Z}
    (hf : Function.Injective f) :
    (T.mask M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      M.Applied U (f ∘ Sum.inr) (Signal.rename (f ∘ Sum.inl) z) := by
  simp only [mask, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc]
  exact and_congr_right' ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩
lemma masks_embeds_iff
    {T : Bose R L X} {U : Bose R L Z} {M : α → Mask} {z : α → Signal R L X}
    {f : X ⊕ (Σ i, (M i).Y) → Z} (hf : Function.Injective f) :
    (T.masks M z).Embeds U f ↔
      T.Embeds U (f ∘ Sum.inl) ∧
      ∀ i, (M i).Applied U (fun y => f (.inr ⟨i, y⟩)) (Signal.rename (f ∘ Sum.inl) (z i)) := by
  simp only [masks, addTaps_embeds_iff, addRows_embeds_iff hf, Mask.rename_tapSig,
    Signal.rename_rename, and_assoc, Sigma.forall, ← forall_and]
  exact and_congr_right' (forall_congr' fun i => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.row, h.tap⟩⟩)
variable (T : Bose R L X)
lemma embeds_mask (M : Mask) (z : Signal R L X) :
    T.Embeds (T.mask M z) Sum.inl :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).1
lemma applied_mask (M : Mask) (z : Signal R L X) :
    M.Applied (T.mask M z) Sum.inr (Signal.rename Sum.inl z) :=
  ((mask_embeds_iff Function.injective_id).mp (.refl _)).2
lemma embeds_masks (M : α → Mask) (z : α → Signal R L X) :
    T.Embeds (T.masks M z) Sum.inl :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).1
lemma applied_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (M i).Applied (T.masks M z) (fun y => Sum.inr ⟨i, y⟩) (Signal.rename Sum.inl (z i)) :=
  ((masks_embeds_iff Function.injective_id).mp (.refl _)).2 i
variable {T} {U : Bose R L Z} {f : X → Z}
lemma Embeds.mask (h : T.Embeds U f) (M : Mask) (z : Signal R L X) :
    (T.mask M z).Embeds (U.mask M (Signal.rename f z)) (Sum.map f id) := by
  rw [mask_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_mask _ _), ?_⟩
  change M.Applied _ _ (Signal.rename (Sum.inl ∘ f) z)
  rw [← Signal.rename_rename]
  exact U.applied_mask _ _
lemma Embeds.masks (h : T.Embeds U f) (M : α → Mask) (z : α → Signal R L X) :
    (T.masks M z).Embeds (U.masks M (fun i => Signal.rename f (z i))) (Sum.map f id) := by
  rw [masks_embeds_iff (h.inj.sumMap Function.injective_id)]
  refine ⟨h.trans (U.embeds_masks _ _), fun i => ?_⟩
  change (M i).Applied _ _ (Signal.rename (Sum.inl ∘ f) (z i))
  rw [← Signal.rename_rename]
  exact U.applied_masks _ _ _
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Read ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X : Type} [CommRing R]
namespace Mask.Applied
variable {M : Mask} {T : Bose R L X} {j : M.Y → X} {z : Signal R L X}
  (h : M.Applied T j z)
include h
lemma tappedShare (c : Option M.Y) :
    T.Tapped (M.share j z c) (M.clause c) := by
  cases c with
  | none => exact Bose.Tapped.finSup fun i => (h.head i).tapped
  | some y => exact Bose.Tapped.finSup fun i => (h.sideFacet y i).tapped
lemma read : T.Read z M.profile := by
  rw [← M.sum_share j z]
  exact .sum fun c _ => (h.tappedShare c).read.mono (finInf_le M.clause c)
end Mask.Applied
namespace Bose
variable {α : Type} [Finite α] (T : Bose R L X)
lemma read_mask (M : Mask) (z : Signal R L X) :
    (T.mask M z).Read (Signal.rename Sum.inl z) M.profile :=
  (T.applied_mask M z).read
lemma read_masks (M : α → Mask) (z : α → Signal R L X) (i : α) :
    (T.masks M z).Read (Signal.rename Sum.inl (z i)) (M i).profile :=
  (T.applied_masks M z i).read
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
theorem coe_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial σ R) :
    ↑(MvPolynomial.map φ p) = MvPowerSeries.map φ (p : MvPowerSeries σ R) := by
  ext
  simp [MvPolynomial.coeff_map]
open Graded
variable {R S S' K L X : Type} [CommRing R] [CommRing S] [CommRing S'] [Field K]
  (T : Bose R L X)
theorem ext {T U : Bose R L X} (label : T.label = U.label) (row : T.row = U.row)
    (I : T.I = U.I) (loc : T.loc ≍ U.loc) (tap : T.tap ≍ U.tap) : T = U := by
  cases T; cases U; dsimp at *
  cases I
  cases loc; cases tap
  subst_vars
  rfl
lemma map_map (φ : R →+* S) (ψ : S →+* S') :
    (T.map φ).map ψ = T.map (ψ.comp φ) :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_map ..)
lemma map_id : T.map (RingHom.id R) = T :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <|
    funext fun _ => funext fun _ => MvPolynomial.map_id ..)
@[simp] lemma powers_zero : T.powers 0 = 1 := by simp [powers]
lemma powers_single (i : T.I) (n : ℕ) :
    T.powers (Finsupp.single i n) = T.tap i ^ n :=
  Finsupp.prod_single_index (pow_zero _)
lemma powers_add (d e : T.I →₀ ℕ) : T.powers (d + e) = T.powers d * T.powers e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)
lemma powers_map (φ : R →+* S) (d : T.I →₀ ℕ) :
    (T.map φ).powers d = Signal.map φ (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma powers_comap {L' : Type} (f : L' → L) (d : T.I →₀ ℕ) :
    (T.comap f).powers d = Signal.comap f (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma powers_addRows {Y : Type} (r : Y → Pair) (d : T.I →₀ ℕ) :
    (T.addRows r).powers d = Signal.rename Sum.inl (T.powers d) := by
  simp only [powers, map_finsuppProd, map_pow]
lemma map_addRows {Y : Type} (r : Y → Pair) (φ : R →+* S) :
    (T.addRows r).map φ = (T.map φ).addRows r :=
  ext rfl rfl rfl HEq.rfl (heq_of_eq <| funext fun _ => Signal.map_rename ..)
variable (t : ℝ)
lemma graded_coeff (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    (T.graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * (T.powers d.2 l : MvPowerSeries X R)) := rfl
lemma graded_map_coeff (φ : R →+* S) (w : BoseWeight R L X) (l : L) (d : Deg X T.I) :
    ((T.map φ).graded t (BoseWeight.map φ w)).coeff l d = φ ((T.graded t w).coeff l d) := by
  erw [graded_coeff, BoseWeight.map_apply, powers_map, Signal.map_apply, coe_map,
    ← map_mul, MvPowerSeries.coeff_map]
variable [Finite L] [Finite X]
lemma press_map (T : Bose R L X) (φ : R →+* S) (P : Pricing S K) (t : ℝ)
    (w : BoseWeight K L X) :
    (T.map φ).press P t w = T.press (P.comp φ) t w :=
  congrArg (fun U : Bose K L X => (U.graded t w).pressure P.price) (T.map_map φ P.map)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Split ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
namespace Graded
variable {X I J : Type}
def splitTaps : Deg X (I ⊕ J) ≃+ Deg X I × (J →₀ ℕ) :=
  (AddEquiv.prodCongr (.refl _) Finsupp.sumFinsuppAddEquivProdFinsupp).trans
    AddEquiv.prodAssoc.symm
@[simp] lemma splitTaps_row (d : Deg X (I ⊕ J)) : (splitTaps d).1.1 = d.1 := rfl
@[simp] lemma splitTaps_tap (d : Deg X (I ⊕ J)) (i : I) :
    (splitTaps d).1.2 i = d.2 (.inl i) := rfl
@[simp] lemma splitTaps_new (d : Deg X (I ⊕ J)) (j : J) :
    (splitTaps d).2 j = d.2 (.inr j) := rfl
lemma splitTaps_symm (d : Deg X I × (J →₀ ℕ)) :
    splitTaps.symm d = (d.1.1, d.1.2.sumElim d.2) := rfl
def splitTap : Deg X (I ⊕ Unit) ≃+ Deg X I × ℕ :=
  splitTaps.trans (AddEquiv.prodCongr (.refl _) (Finsupp.uniqueAddEquiv ()))
@[simp] lemma splitTap_row (d : Deg X (I ⊕ Unit)) : (splitTap d).1.1 = d.1 := rfl
@[simp] lemma splitTap_tap (d : Deg X (I ⊕ Unit)) (i : I) :
    (splitTap d).1.2 i = d.2 (.inl i) := rfl
@[simp] lemma splitTap_new (d : Deg X (I ⊕ Unit)) :
    (splitTap d).2 = d.2 (.inr ()) := rfl
lemma splitTap_symm (d : Deg X I × ℕ) :
    splitTap.symm d = (d.1.1, d.1.2.sumElim (Finsupp.single () d.2)) := rfl
variable {Y : Type}
def splitRows : Deg (X ⊕ Y) I ≃+ Deg X I × (Y →₀ ℕ) :=
  (AddEquiv.prodComm.trans splitTaps).trans (.prodCongr .prodComm (.refl _))
@[simp] lemma splitRows_row (d : Deg (X ⊕ Y) I) (x : X) :
    (splitRows d).1.1 x = d.1 (.inl x) := rfl
@[simp] lemma splitRows_tap (d : Deg (X ⊕ Y) I) : (splitRows d).1.2 = d.2 := rfl
@[simp] lemma splitRows_new (d : Deg (X ⊕ Y) I) (y : Y) :
    (splitRows d).2 y = d.1 (.inr y) := rfl
lemma splitRows_symm (d : Deg X I × (Y →₀ ℕ)) :
    splitRows.symm d = (d.1.1.sumElim d.2, d.1.2) := rfl
end Graded
namespace Bose
open Graded
variable {R S L X : Type} [CommRing R] [CommRing S] (T : Bose R L X)
section
variable {J : Type} [Finite J] (a : J → Pair) (z : J → Signal R L X)
lemma map_addTaps (φ : R →+* S) :
    (T.addTaps a z).map φ = (T.map φ).addTaps a (fun j => Signal.map φ (z j)) := by
  simp only [map, addTaps]
  congr 1
  funext i
  cases i <;> rfl
lemma powers_addTaps (e : T.I →₀ ℕ) (n : J →₀ ℕ) :
    (T.addTaps a z).powers (e.sumElim n) =
      T.powers e * n.prod (fun j k => z j ^ k) :=
  Finsupp.prod_sumElim ..
lemma score_addTaps (t : ℝ) (d : Deg X T.I) (n : J →₀ ℕ) :
    (T.addTaps a z).score t (splitTaps.symm (d, n)) =
      T.score t d + n.sum (fun j k => k * (a j).b) / t := by
  change
    ((d.2.sumElim n).sum (fun i k => (k : ℝ) * (Sum.elim T.loc a i).b) -
      d.1.sum (fun x k => (k : ℝ) * (T.row x).b)) / t = _
  rw [Finsupp.sum_sumElim, add_sub_right_comm, add_div]
  rfl
end
section
variable (a : Pair) (z : Signal R L X)
lemma map_addTap (φ : R →+* S) :
    (T.addTap a z).map φ = (T.map φ).addTap a (Signal.map φ z) :=
  T.map_addTaps _ _ φ
lemma powers_addTap (e : T.I →₀ ℕ) (n : ℕ) :
    (T.addTap a z).powers (e.sumElim (Finsupp.single () n)) =
      T.powers e * z ^ n := by
  unfold addTap
  rw [powers_addTaps, Finsupp.prod_single_index (by simp)]
lemma score_addTap (t : ℝ) (d : Deg X T.I) (n : ℕ) :
    (T.addTap a z).score t (splitTap.symm (d, n)) =
      T.score t d + n * a.b / t := by
  refine (T.score_addTaps (fun _ => a) (fun _ => z) t d (Finsupp.single () n)).trans ?_
  rw [Finsupp.sum_single_index (by simp)]
end
lemma score_addRows {Y : Type} (r : Y → Pair) (t : ℝ) (d : Deg X T.I) (n : Y →₀ ℕ) :
    (T.addRows r).score t (splitRows.symm (d, n)) =
      T.score t d - n.sum (fun y k => k * (r y).b) / t := by
  change
    (d.2.sum (fun i k => (k : ℝ) * (T.loc i).b) -
      (d.1.sumElim n).sum (fun x k => (k : ℝ) * (Sum.elim T.row r x).b)) / t = _
  rw [Finsupp.sum_sumElim, sub_add_eq_sub_sub, sub_div]
  rfl
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Axes ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X I : Type} [Finite X] [Finite I] (a : Graded K L X I)
    (n : ℕ) (d : Deg X I)
def wordLayout : Layout Plane (Word n d) :=
  let rows := Layout.pi fun x => Layout.atom (a.row x) (Word n (d.1 x))
  let taps := Layout.pi fun i => Layout.atom (a.tap i) (Word n (d.2 i))
  (rows.prod taps).comap <| (Word.prodEquiv n d).trans <|
    Equiv.prodCongr (Word.axesEquiv ..) (Word.axesEquiv ..)
theorem view_wordLayout :
    (a.wordLayout n d).view = (a.degreeView.pow n).comap Word.val := by
  apply View.ext; intro s u v
  constructor
  · intro h i
    exact ⟨fun x e => congrArg (fun w => Word.val w i) (h.1 x e),
      fun j e => congrArg (fun w => Word.val w i) (h.2 j e)⟩
  · intro h
    exact ⟨fun x e => Word.ext fun i => (h i).1 x e,
      fun j e => Word.ext fun i => (h i).2 j e⟩
theorem sectorView_eq :
    a.sectorView n d = (a.label.center.pow n).prod (a.wordLayout n d).view := by
  rw [view_wordLayout]
  rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Bridge ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded
variable {R K L X Y : Type} [CommRing R] [Field K]
def series (P : Pricing R K) (l : L) : Signal R L X →+* MvPowerSeries X K :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((Pi.evalRingHom _ l).comp (Signal.map P.map))
section
variable (P : Pricing R K) (l : L)
lemma series_def (z : Signal R L X) :
    series P l z = ↑(Signal.map P.map z l) := rfl
lemma series_C (z : L → R) :
    series P l (X := X) (Signal.C z) = MvPowerSeries.C (P.map (z l)) := by
  rw [series_def, Signal.map_C, Signal.C_apply, MvPolynomial.coe_C]
  rfl
lemma series_var (x : X) : series P l (Signal.var x) = MvPowerSeries.X x := by
  rw [series_def, Signal.map_var, Signal.var_apply, MvPolynomial.coe_X]
lemma series_rename [Finite X] (f : X → Y) (z : Signal R L X) :
    series P l (Signal.rename f z) = MvPowerSeries.rename f (series P l z) := by
  rw [series_def, Signal.map_rename, Signal.rename_apply,
    series_def, MvPowerSeries.rename_coe]
end
section
variable (T : Bose R L X) (P : Pricing R K) (t : ℝ) (w : BoseWeight K L X)
def entry (l : L) (d : Deg X T.I) : K :=
  MvPowerSeries.coeff d.1 (w l * series P l (T.powers d.2))
def table : Graded K L X T.I where
  label := T.label
  row x := (T.row x).site
  tap i := (T.loc i).site
  score := T.score t
  coeff := T.entry P w
lemma table_pressure [Finite L] [Finite X] :
    (T.table P t w).pressure P.price = T.press P t w := by
  have h : T.table P t w = (T.map P.map).graded t w := by
    refine Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => ?_)
    exact congrArg (fun z : Signal K L X =>
      MvPowerSeries.coeff d.1 (w l * (z l : MvPowerSeries X K))) (T.powers_map P.map d.2).symm
  rw [h]
  rfl
def seat [Finite X] : View OAI.NumberTheory.Transcendence.Tensor.Plane (Deg X T.I) :=
  (T.graded 0 1).degreeView
lemma seat_rel [Finite X] (s : OAI.NumberTheory.Transcendence.Tensor.Plane) (d e : Deg X T.I) :
    T.seat.rel s d e ↔
      (∀ x, s = (T.row x).site → d.1 x = e.1 x) ∧
      (∀ i, s = (T.loc i).site → d.2 i = e.2 i) := Iff.rfl
end
variable [Graded.Law] [Finite L] [Finite X] [Finite Y]
  (P : Pricing R K) (t : ℝ)
  (T : Bose R L X) (U : Bose R L Y)
  (w : BoseWeight K L X) (v : BoseWeight K L Y)
open Function
lemma press_le_branch {J : Type}
    (req : Deg Y U.I → J → Deg X T.I) (pick : Deg X T.I → J)
    (m : L → Deg Y U.I → J → R)
    (hl : U.label.center ≤ T.label.center)
    (hi : ∀ e j, pick (req e j) = j)
    (hreq : T.seat.comap (fun p => req p.2 (pick p.1)) ≤ T.seat.prod U.seat)
    (hm : (T.label.center.prod (T.seat.prod U.seat)).Pure (fun z =>
      m z.1 z.2.2 (pick z.2.1)))
    (hfin : ∀ l e, (support fun j => T.entry P w l (req e j) * P.map (m l e j)).Finite)
    (hc : ∀ l e, U.entry P v l e = ∑ᶠ j, T.entry P w l (req e j) * P.map (m l e j))
    (hs : ∀ l e j, T.entry P w l (req e j) * P.map (m l e j) ≠ 0 →
      U.score t e ≤ T.score t (req e j)) :
    U.press P t v ≤ T.press P t w := by
  classical
  let k (l : L) (d : Deg X T.I) (e : Deg Y U.I) :=
    (if req e (pick d) = d then 1 else 0) * m l e (pick d)
  let g l e d := T.entry P w l d * P.map (k l d e)
  let f l e j := T.entry P w l (req e j) * P.map (m l e j)
  have hg l e j : g l e (req e j) = f l e j := by simp [g, k, hi, f]
  have hp l e d (hd : g l e d ≠ 0) : req e (pick d) = d := by
    by_contra h
    simp [g, k, h] at hd
  have bij l e : Set.BijOn (req e) (support (f l e)) (support (g l e)) := by
    refine ⟨fun j h => ?_, (LeftInverse.injective (hi e)).injOn, fun d h => ?_⟩
    · simpa only [mem_support, hg] using h
    · have r := hp l e d h
      exact ⟨pick d, by rwa [mem_support, ← hg, r], r⟩
  rw [← T.table_pressure, ← U.table_pressure, ← add_zero ((T.table ..).pressure P.price),
    ← EReal.coe_zero]
  refine (Graded.Law.press P.price).kernel _ _ _ P.integral k hl ?_ ?_ ?_ ?_
  · have sep : T.seat.Separates := (T.graded 0 1).degreeView_separates
    refine View.Pure.mul ?_ hm
    refine View.pure_eq sep ?_ ?_
    · exact fun _ _ _ h => hreq h.2
    · exact fun _ _ _ h => h.2.1
  · intro l e
    change (support (g l e)).Finite
    rw [← (bij l e).image_eq]
    exact (hfin l e).image _
  · intro l e
    change U.entry P v l e = ∑ᶠ d, g l e d
    refine (hc l e).trans (show (∑ᶠ j, f l e j) = _ from ?_)
    rw [← finsum_mem_support (f l e), ← finsum_mem_support (g l e)]
    exact finsum_mem_eq_of_bijOn _ (bij l e) fun _ _ => (hg _ _ _).symm
  · intro l d e h
    obtain ⟨j, hj, rfl⟩ := (bij l e).surjOn h
    rw [add_zero]
    exact hs l e j hj
lemma press_le_pull (req : Deg Y U.I → Deg X T.I) (m : L → Deg Y U.I → R)
    (hl : U.label.center ≤ T.label.center)
    (hreq : T.seat.comap req ≤ U.seat)
    (hm : (T.label.center.prod U.seat).Pure (fun z => m z.1 z.2))
    (hc : ∀ l e, U.entry P v l e = T.entry P w l (req e) * P.map (m l e))
    (hs : ∀ l e, T.entry P w l (req e) * P.map (m l e) ≠ 0 →
      U.score t e ≤ T.score t (req e)) :
    U.press P t v ≤ T.press P t w := by
  refine press_le_branch P t T U w v (fun e _ => req e) (fun _ => ())
    (fun l e _ => m l e) hl (fun _ _ => rfl) (fun _ _ _ h => hreq h.2) ?_
    (fun _ _ => Set.toFinite _) (fun l e => ?_) (fun l e _ => hs l e)
  · exact hm.pull (W := T.label.center.prod (T.seat.prod U.seat))
      (f := fun z => (z.1, z.2.2)) (fun _ _ _ h => ⟨h.1, h.2.2⟩)
  · simpa [finsum_eq_sum_of_fintype] using hc l e
lemma press_le_copy (req : Deg Y U.I → Deg X T.I)
    (hl : U.label.center ≤ T.label.center)
    (hreq : T.seat.comap req ≤ U.seat)
    (hc : ∀ l e, U.entry P v l e = T.entry P w l (req e))
    (hs : ∀ l e, T.entry P w l (req e) ≠ 0 → U.score t e ≤ T.score t (req e)) :
    U.press P t v ≤ T.press P t w := by
  refine press_le_pull P t T U w v req (fun _ _ => 1) hl hreq (View.pure_const ..) ?_ ?_
  · simpa using hc
  · simpa using hs
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Face ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
section Series
variable {B K : Type} [CommSemiring K]
structure OnFace (h : ℝ) (x y : K) : Prop where
  nonneg : x ≠ 0 → 0 ≤ h
  eqn : y = if h = 0 then x else 0
namespace OnFace
variable {h k : ℝ} {x y u v : K}
lemma add (hx : OnFace h x y) (hu : OnFace h u v) : OnFace h (x + u) (y + v) := by
  constructor
  · intro hs
    by_cases hx' : x = 0
    · exact hu.nonneg (by simpa [hx'] using hs)
    · exact hx.nonneg hx'
  · rw [hx.eqn, hu.eqn]
    split <;> simp
lemma sum {ι : Type} {s : Finset ι} {x y : ι → K}
    (hx : ∀ i ∈ s, OnFace h (x i) (y i)) : OnFace h (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  constructor
  · intro hs
    obtain ⟨i, hi, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    exact (hx i hi).nonneg hx'
  · rw [Finset.sum_congr rfl (fun i hi => (hx i hi).eqn)]
    split <;> simp
lemma mul (hx : OnFace h x y) (hu : OnFace k u v) :
    OnFace (h + k) (x * u) (y * v) := by
  rw [hx.eqn, hu.eqn]
  by_cases hx' : x = 0
  · constructor <;> simp [hx']
  by_cases hu' : u = 0
  · constructor <;> simp [hu']
  constructor
  · exact fun _ => add_nonneg (hx.nonneg hx') (hu.nonneg hu')
  · simp only [add_eq_zero_iff_of_nonneg (hx.nonneg hx') (hu.nonneg hu')]
    by_cases hh : h = 0 <;> by_cases hk : k = 0 <;> simp [hh, hk]
lemma weight_zero (hx : OnFace h x y) (hy : y ≠ 0) : h = 0 := by
  by_contra h
  exact hy (hx.eqn.trans (if_neg h))
end OnFace
open MvPowerSeries
def IsFace (w : B → ℝ) (c : ℝ) (F G : MvPowerSeries B K) : Prop :=
  ∀ d, OnFace (Finsupp.weight w d - c) (coeff d F) (coeff d G)
namespace IsFace
variable {w : B → ℝ} {c r : ℝ} {F G H U : MvPowerSeries B K}
lemma homogeneous (h : ∀ d, coeff d F ≠ 0 → Finsupp.weight w d = c) :
    IsFace w c F F := by
  intro d
  by_cases hd : coeff d F = 0
  · constructor <;> simp [hd]
  · constructor <;> simp [h d hd]
lemma zero_lower (h : IsFace w c F G) (hr : r < c) : IsFace w r F 0 := by
  intro d
  by_cases hd : coeff d F = 0
  · constructor <;> simp [hd]
  · have hs : 0 < Finsupp.weight w d - r :=
      sub_pos.mpr (hr.trans_le (sub_nonneg.mp ((h d).nonneg hd)))
    exact ⟨fun _ => hs.le, by simp [hs.ne']⟩
lemma const (w : B → ℝ) (x : K) : IsFace w 0 (C x) (C x) := by
  classical
  apply homogeneous
  intro d hd
  rw [coeff_C] at hd
  split at hd
  · subst d
    rw [map_zero]
  · exact (hd rfl).elim
lemma one (w : B → ℝ) : IsFace (K := K) w 0 1 1 := by
  simpa using const w (1 : K)
lemma var (w : B → ℝ) (i : B) : IsFace (K := K) w (w i) (X i) (X i) := by
  classical
  apply homogeneous
  intro d hd
  rw [coeff_X] at hd
  split at hd
  · subst d
    rw [Finsupp.weight_single, one_smul]
  · exact (hd rfl).elim
lemma add (h : IsFace w c F G) (h' : IsFace w c H U) : IsFace w c (F + H) (G + U) := by
  intro d
  rw [map_add, map_add]
  exact (h d).add (h' d)
lemma sum {ι : Type} {s : Finset ι} {F G : ι → MvPowerSeries B K}
    (h : ∀ i ∈ s, IsFace w c (F i) (G i)) : IsFace w c (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  intro d
  rw [map_sum, map_sum]
  exact OnFace.sum fun i hi => h i hi d
lemma mul (h : IsFace w c F G) (h' : IsFace w r H U) : IsFace w (c + r) (F * H) (G * U) := by
  classical
  intro d
  rw [coeff_mul, coeff_mul]
  refine OnFace.sum fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, map_add, add_sub_add_comm]
  exact (h _).mul (h' _)
lemma pow (h : IsFace w c F G) (n : ℕ) : IsFace w (n • c) (F ^ n) (G ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero, pow_zero]; exact one _
  | succ _ ih => rw [succ_nsmul, pow_succ, pow_succ]; exact ih.mul h
lemma rename_zero {A : Type} [Finite A] {f : A → B} (hf : ∀ x, w (f x) = 0)
    (F : MvPowerSeries A K) : IsFace w 0 (rename f F) (rename f F) := by
  apply homogeneous
  intro d hd
  rw [coeff_rename] at hd
  obtain ⟨e, he, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Set.Finite.mem_toFinset] at he
  change e.mapDomain f = d at he
  rw [← he, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  simp [hf]
end IsFace
end Series
open Graded
variable {R K L X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K) (t : ℝ)
lemma face_lin [Fintype Y] (l : L) (a : Y → R) {w : X → ℝ} {f : Y → X}
    {c : ℝ} (hf : ∀ y, w (f y) = c) :
    IsFace w c
      (series P l (Signal.lin a (fun y => Signal.var (f y))))
      (series P l (Signal.lin a (fun y => Signal.var (f y)))) := by
  rw [Signal.lin, map_sum]
  refine IsFace.sum fun y _ => ?_
  rw [Algebra.smul_def, map_mul, series_var]
  change IsFace w c (series P l (Signal.C (fun _ => a y)) * _) (series P l (Signal.C _) * _)
  rw [series_C, ← hf y, ← zero_add (w (f y))]
  exact (IsFace.const _ _).mul (IsFace.var _ _)
lemma face_rename [Finite Y] (l : L) {w : X → ℝ} {f : Y → X}
    (hf : ∀ y, w (f y) = 0) (z : Signal R L Y) :
    IsFace w 0 (series P l (Signal.rename f z)) (series P l (Signal.rename f z)) := by
  rw [series_rename]
  exact .rename_zero hf _
section
variable (T : Bose R L X) (w : X → ℝ) (c : T.I → ℝ)
  (z : T.I → Signal R L X) {u v : BoseWeight K L X}
  (hz : ∀ l i, IsFace w (c i) (series P l (T.tap i)) (series P l (z i)))
  (hu : ∀ l, IsFace w 0 (u l) (v l))
include hz hu
lemma entry_face (l : L) (d : Deg X T.I) :
    OnFace (Finsupp.weight w d.1 - Finsupp.weight c d.2)
      (T.entry P u l d) (({ T with tap := z } : Bose R L X).entry P v l d) := by
  let U := { T with tap := z }
  have hp (e : T.I →₀ ℕ) : IsFace w (Finsupp.weight c e)
      (series P l (T.powers e)) (series P l (U.powers e)) := by
    induction e using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, powers_zero, powers_zero, map_one]
      exact .one _
    | add _ _ ie ie' =>
      rw [map_add, powers_add, powers_add, map_mul, map_mul]
      exact ie.mul ie'
    | single i n =>
      rw [Finsupp.weight_single, powers_single, powers_single, map_pow, map_pow]
      exact (hz l i).pow n
  rw [← zero_add (Finsupp.weight c d.2)]
  exact (hu l).mul (hp _) _
lemma press_face [Graded.Law] [Finite L] [Finite X] :
    ({ T with tap := z } : Bose R L X).press P t v ≤ T.press P t u := by
  let h : Deg X T.I →+ ℝ := (Finsupp.weight w).coprod (-Finsupp.weight c)
  let a := T.table P t u
  let b := ({ T with tap := z } : Bose R L X).table P t v
  have hf l d : OnFace (h d) (a.coeff l d) (b.coeff l d) :=
    entry_face P T w c z hz hu l d
  have hb : b = { a with coeff := fun l d => if h d = 0 then a.coeff l d else 0 } :=
    Graded.ext rfl rfl rfl rfl (funext fun l => funext fun d => (hf l d).eqn)
  rw [← table_pressure, ← table_pressure]
  change b.pressure P.price ≤ _
  rw [hb]
  exact (Graded.Law.press P.price).face a h fun l d => (hf l d).nonneg
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Gates ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Graded
variable {R K L X : Type} [CommRing R] [Field K]
  (T : Bose R L X) (P : Pricing R K) (t : ℝ) (w : BoseWeight K L X)
private def payload (l : L) (d : Deg X T.I) : MvPowerSeries X K :=
  w l * series P l (T.powers d.2)
private lemma entry_eq (l : L) (d : Deg X T.I) :
    T.entry P w l d = MvPowerSeries.coeff d.1 (T.payload P w l d) := rfl
section
variable (a : Pair) (z : Signal R L X)
private lemma payload_addTap (l : L) (d : Deg X (T.I ⊕ Unit)) :
    (T.addTap a z).payload P w l d =
      T.payload P w l (splitTap d).1 * series P l z ^ (splitTap d).2 := by
  obtain ⟨⟨e, n⟩, rfl⟩ := splitTap.symm.surjective d
  simp only [AddEquiv.apply_symm_apply, payload]
  rw [splitTap_symm]
  simp only [powers_addTap, map_mul, map_pow, mul_assoc]
lemma score_split (d : Deg X (T.I ⊕ Unit)) :
    (T.addTap a z).score t d = T.score t (splitTap d).1 + (splitTap d).2 * a.b / t := by
  obtain ⟨⟨e, n⟩, rfl⟩ := splitTap.symm.surjective d
  rw [score_addTap, AddEquiv.apply_symm_apply]
lemma seat_addTap [Finite X] {s : Plane} {d e : Deg X (T.I ⊕ Unit)} :
    (T.addTap a z).seat.rel s d e ↔
      T.seat.rel s (splitTap d).1 (splitTap e).1 ∧
        (s = a.site → (splitTap d).2 = (splitTap e).2) := by
  rw [seat_rel, seat_rel]
  constructor
  · exact fun h => ⟨⟨h.1, fun i => h.2 (.inl i)⟩, h.2 (.inr ())⟩
  · intro h
    refine ⟨h.1.1, ?_⟩
    rintro (i | _)
    · exact h.1.2 i
    · exact h.2
end
variable [Graded.Law] [Finite L] [Finite X]
lemma press_addTap_C (a : Pair) {z : L → R} (hz : T.label.center.Has a.site z)
    (ha : a.b = 0 ∨ z = 0) :
    (T.addTap a (Signal.C z)).press P t w ≤ T.press P t w := by
  refine press_le_pull P t _ _ w w (fun e => (splitTap e).1)
    (fun l e => z l ^ (splitTap e).2) le_rfl ?_ ?_ ?_ ?_
  · intro s _ _ h
    exact ((T.seat_addTap _ _).mp h).1
  · apply View.Has.pure (s := a.site)
    intro x y h
    exact congrArg₂ (fun (r : R) (n : ℕ) => r ^ n)
      (hz h.1) (((T.seat_addTap _ _).mp h.2).2 rfl)
  · intro l e
    rw [entry_eq, payload_addTap, series_C, ← map_pow, MvPowerSeries.coeff_mul_C,
      entry_eq, map_pow P.map]
    rfl
  · intro l e h
    rw [score_split]
    rcases ha with ha | rfl
    · simp [ha]
    · by_cases hn : (splitTap e).2 = 0
      · rw [hn]; simp
      · rw [Pi.zero_apply, zero_pow hn, map_zero, mul_zero] at h
        exact (h rfl).elim
omit [Graded.Law] [Finite L] [Finite X] in
lemma score_row_single (x : X) (n : ℕ) :
    T.score t (Finsupp.single x n, 0) = -(n * (T.row x).b / t) := by
  simp [score, neg_div]
lemma press_addTap_row (x : X) :
    (T.addTap (T.row x) (Signal.var x)).press P t w ≤ T.press P t w := by
  classical
  refine press_le_pull P t _ _ w w
    (fun e => (e.1 - Finsupp.single x (splitTap e).2, (splitTap e).1.2))
    (fun _ e => if (splitTap e).2 ≤ e.1 x then 1 else 0) le_rfl ?_ ?_ ?_ ?_
  · intro s d e h
    obtain ⟨⟨hr, ht⟩, hp⟩ := (T.seat_addTap _ _).mp h
    refine ⟨?_, ht⟩
    intro y hy
    have he : d.1 y = e.1 y := hr y hy
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, he]
    split
    · subst y
      rw [hp hy]
    · rfl
  · apply View.Has.pure (s := (T.row x).site)
    intro d e h
    exact congrArg₂ (fun n m : ℕ => if n ≤ m then 1 else (0 : R))
      (((T.seat_addTap _ _).mp h.2).2 rfl) (h.2.1 x rfl)
  · intro l e
    rw [entry_eq, payload_addTap, series_var, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_mul_monomial]
    simp only [Finsupp.single_le_iff]
    split
    · rw [map_one]
      rfl
    · rw [map_zero, mul_zero]
  · intro l e h
    split at h
    next hn =>
      have he : (e.1 - Finsupp.single x (splitTap e).2, (splitTap e).1.2) +
          ((Finsupp.single x (splitTap e).2, 0) : Deg X T.I) = (splitTap e).1 :=
        Prod.ext (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hn)) (add_zero _)
      rw [score_split, ← congrArg (T.score t) he, map_add, score_row_single,
        neg_add_cancel_right]
    · rw [map_zero, mul_zero] at h
      exact (h rfl).elim
variable (x y : Signal R L X)
lemma press_addTap_mul (s : Plane) (a b : ℝ) :
    (T.addTap ⟨s, a + b⟩ (x * y)).press P t w ≤
      ((T.addTap ⟨s, a⟩ x).addTap ⟨s, b⟩ y).press P t w := by
  refine press_le_copy P t _ _ w w
    (fun e => splitTap.symm (splitTap.symm ((splitTap e).1, (splitTap e).2), (splitTap e).2))
    le_rfl ?_ ?_ ?_
  · intro r d e h
    obtain ⟨ho, hn⟩ := (T.seat_addTap _ _).mp h
    simp only [View.rel_comap, seat_addTap, AddEquiv.apply_symm_apply]
    exact ⟨⟨ho, hn⟩, hn⟩
  · intro l e
    simp only [entry_eq, payload_addTap, map_mul, AddEquiv.apply_symm_apply, mul_pow, mul_assoc]
    rfl
  · intro l e _
    rw [score_split, score_addTap, score_addTap]
    simp only [mul_add, add_div, add_assoc, le_refl]
lemma press_addTap_add (a : Pair) :
    (T.addTap a (x + y)).press P t w ≤ ((T.addTap a x).addTap a y).press P t w := by
  have hk {n j : ℕ} {c : K} (h : c * P.map (n.choose j) ≠ 0) : j ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra! hj
    exact h (by simp [Nat.choose_eq_zero_of_lt hj])
  refine press_le_branch P t _ _ w w
    (fun e j => splitTap.symm (splitTap.symm ((splitTap e).1, j), (splitTap e).2 - j))
    (fun d => (splitTap (splitTap d).1).2)
    (fun _ e j => (splitTap e).2.choose j)
    le_rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro e j
    simp only [AddEquiv.apply_symm_apply]
  · intro s p q h
    obtain ⟨ho, hn⟩ := (T.seat_addTap _ _).mp h.2
    have hx := ((T.seat_addTap _ _).mp ((seat_addTap _ _ _).mp h.1).1).2
    simp only [View.rel_comap, seat_addTap, AddEquiv.apply_symm_apply]
    exact ⟨⟨ho, hx⟩, fun e => congrArg₂ _ (hn e) (hx e)⟩
  · apply View.Has.pure (s := a.site)
    intro p q h
    exact congrArg₂ (fun n j : ℕ => (n.choose j : R))
      (((T.seat_addTap _ _).mp h.2.2).2 rfl)
      (((T.seat_addTap _ _).mp ((seat_addTap _ _ _).mp h.2.1).1).2 rfl)
  · intro l e
    exact (Finset.finite_toSet _).subset fun _ h => hk h
  · intro l e
    rw [finsum_eq_sum_of_support_subset _ (fun _ h => hk h)]
    rw [entry_eq, payload_addTap, map_add, add_pow, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [entry_eq, payload_addTap, AddEquiv.apply_symm_apply, map_natCast, ← mul_assoc]
    rw [← map_natCast (MvPowerSeries.C (σ := X) (R := K)), MvPowerSeries.coeff_mul_C]
    rfl
  · intro l e j h
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hk h))
    rw [score_split, score_addTap, score_addTap, Nat.cast_sub hj, add_assoc, ← add_div,
      ← add_mul, add_sub_cancel]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.API ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L L' X Y I J : Type} [CommRing R] [Field K]
  {P : Pricing R K} {t : ℝ}
section model
variable [Fintype Y] [Finite I] (T : Bose R L X)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
lemma model_addTaps [Finite J] (b : J → Pair) (B : J → Y → R) :
    (model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var) =
      model r (Sum.elim a b) (Sum.elim A B) := by
  refine ext rfl rfl rfl HEq.rfl (heq_of_eq (funext ?_))
  rintro (i | j) <;> rfl
lemma prod_model :
    (T.prod (model r a A)).comap (Equiv.prodPUnit L).symm =
      (T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y))) := by
  refine ext ?_ rfl rfl HEq.rfl (heq_of_eq (funext ?_))
  · exact View.ext fun _ _ _ => and_iff_left trivial
  · rintro (i | j)
    · rfl
    · change Signal.comap (fun _ => ()) (Signal.rename Sum.inr (Signal.lin (A j) Signal.var)) =
        Signal.lin (A j) (fun y => Signal.var (.inr y))
      simp [Signal.lin]
end model
lemma comap_weight_one [Finite X] [Finite Y] (w : BoseWeight K L X) :
    BoseWeight.comap (Equiv.prodPUnit L).symm (BoseWeight.prod w (Y := Y) (L' := Unit) 1) =
      BoseWeight.rename Sum.inl w := by
  rw [BoseWeight.prod, map_one, map_one, mul_one]
  rfl
namespace LawAt
variable [Finite L] [Finite X] (h : LawAt P t)
include h
lemma press_addModel [Fintype Y] [Finite I] (T : Bose R L X)
    (r : Y → Pair) (a : I → Pair) (A : I → Y → R) (w : BoseWeight K L X) :
    ((T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y)))).press
        P t (BoseWeight.rename Sum.inl w) =
      T.press P t w + (model r a A).press P t := by
  rw [← prod_model, ← comap_weight_one, h.press_comap, h.press_prod]
lemma press_mono_id {T U : Bose R L X} (e : T.Embeds U id) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t w := by
  simpa only [BoseWeight.rename_id] using h.press_mono e w
lemma press_addTaps [Finite J] {T : Bose R L X}
    {b : J → Pair} {z : J → Signal R L X} (hz : ∀ j, T.Taps (z j) (b j)) (w : BoseWeight K L X) :
    (T.addTaps b z).press P t w = T.press P t w := by
  refine le_antisymm (h.press_mono_id ?_ w) (h.press_mono_id (T.embeds_addTaps b z) w)
  exact (Embeds.refl T).addTaps fun j => by simpa using hz j
lemma press_comap_one [Finite L'] (T : Bose R L X) (e : L' ≃ L) :
    (T.comap e).press P t = T.press P t := by
  simpa only [map_one] using h.press_comap T e 1
variable [Finite Y]
lemma press_mono_one {T : Bose R L X} {U : Bose R L Y} {f : X → Y} (e : T.Embeds U f) :
    T.press P t ≤ U.press P t := by
  simpa only [map_one] using h.press_mono e 1
lemma press_addRows_one (T : Bose R L X) (r : Y → Pair) :
    (T.addRows r).press P t = T.press P t := by
  simpa only [map_one] using h.press_addRows T r 1
lemma press_prod_one [Finite L'] (T : Bose R L X) (U : Bose R L' Y) :
    (T.prod U).press P t = T.press P t + U.press P t := by
  simpa only [BoseWeight.prod_one_one] using h.press_prod T U 1 1
end LawAt
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Mono ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded
variable {R K L X Y : Type} [CommRing R] [Field K]
private def Includes (T : Bose R L X) (z : Signal R L X) (a : Pair) : Prop :=
  ∃ i : T.I, T.tap i = z ∧ T.loc i = a
private structure Sub (T U : Bose R L X) : Prop where
  label : U.label = T.label
  row : U.row = T.row
  taps (i : T.I) : U.Includes (T.tap i) (T.loc i)
private lemma Includes.addTap {T : Bose R L X} {b : Pair} {y : Signal R L X}
    (h : T.Includes y b) (a : Pair) (z : Signal R L X) :
    (T.addTap a z).Includes y b := by
  obtain ⟨i, hi⟩ := h
  exact ⟨Sum.inl i, hi⟩
private lemma Sub.addTap {T U : Bose R L X}
    (h : T.Sub U) (a : Pair) (z : Signal R L X) : T.Sub (U.addTap a z) :=
  ⟨h.label, h.row, fun i => (h.taps i).addTap a z⟩
private lemma fiber {A B : Type} [Finite A] (f : A → B) (x y : A →₀ ℕ) (b : B)
    (h : ∀ a, f a = b → x a = y a) :
    x.mapDomain f b = y.mapDomain f b := by
  classical
  let := Fintype.ofFinite A
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : f a = b
  · rw [h _ ha]
  · simp [ha]
variable [Graded.Law] [Finite L] [Finite X] [Finite Y]
  (P : Pricing R K) (t : ℝ)
private lemma press_mono_literal (T : Bose R L X) (U : Bose R L Y)
    {f : X → Y} (hf : Function.Injective f) (hl : T.label.center ≤ U.label.center)
    (hr : ∀ x, U.row (f x) = T.row x)
    (hi : ∀ i, U.Includes (Signal.rename f (T.tap i)) (T.loc i))
    (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w) := by
  choose g ht hg using hi
  refine press_le_copy P t U T _ _ (fun d => (d.1.mapDomain f, d.2.mapDomain g)) hl ?_ ?_ ?_
  · intro s d e h
    simp only [View.rel_comap, seat_rel] at h ⊢
    constructor
    · intro y hy
      refine fiber _ _ _ _ ?_
      rintro x rfl
      exact h.1 x (by rwa [← hr])
    · intro j hj
      refine fiber _ _ _ _ ?_
      rintro i rfl
      exact h.2 i (by rwa [← hg])
  · intro l d
    have h : U.powers (d.2.mapDomain g) = Signal.rename f (T.powers d.2) := by
      unfold powers
      rw [Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add]), map_finsuppProd]
      simp only [ht, map_pow]
    simp only [entry, h, series_rename, BoseWeight.rename_apply, ← map_mul]
    simpa only [Finsupp.embDomain_eq_mapDomain] using!
      (MvPowerSeries.coeff_embDomain_rename ⟨f, hf⟩ _ d.1).symm
  · intro _ d _
    simp only [score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum_mapDomain_index_inj hf]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    simp only [hr, hg, le_refl]
private lemma press_addTap_includes {T : Bose R L X} {z : Signal R L X} {a : Pair}
    (h : T.Includes z a) (w : BoseWeight K L X) :
    (T.addTap a z).press P t w ≤ T.press P t w := by
  nth_rw 2 [← BoseWeight.rename_id w]
  refine press_mono_literal P t (T.addTap a z) T Function.injective_id le_rfl (fun _ => rfl) ?_ w
  rintro (i | _) <;> rw [Signal.rename_id]
  · exact ⟨i, rfl, rfl⟩
  · exact h
lemma press_convex (T : Bose R L X) (r₁ r₂ : X → Pair) (a₁ a₂ : T.I → Pair)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (w : BoseWeight K L X) :
    (T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).press P t w ≤
      (u : EReal) * (T.place r₁ a₁).press P t w + (v : EReal) * (T.place r₂ a₂).press P t w := by
  rw [← table_pressure, ← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).convex
    ((T.place r₁ a₁).table P t w)
    ((T.place r₂ a₂).table P t w)
    ((T.place (u • r₁ + v • r₂) (u • a₁ + v • a₂)).table P t w)
    rfl rfl rfl rfl hu hv hs
    (fun _ => rfl) (fun _ => rfl) (fun d => le_of_eq ?_)
  have comb {A : Type} (e : A →₀ ℕ) (b c : A → Pair) :
      e.sum (fun i n => (n : ℝ) * ((u • b + v • c) i).b) =
        u * e.sum (fun i n => (n : ℝ) * (b i).b) +
        v * e.sum (fun i n => (n : ℝ) * (c i).b) := by
    rw [Finsupp.mul_sum, Finsupp.mul_sum, ← Finsupp.sum_add]
    congr 1
    funext i n
    simp only [Pi.add_apply, Pi.smul_apply, Pair.add_b, Pair.smul_b, smul_eq_mul]
    ring
  simp only [table, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, place, comb]
  ring
private lemma press_addTap_combo (T : Bose R L X) (z : Signal R L X) (a b : Pair)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1)
    (w : BoseWeight K L X) {c : EReal}
    (ha : (T.addTap a z).press P t w ≤ c) (hb : (T.addTap b z).press P t w ≤ c) :
    (T.addTap (u • a + v • b) z).press P t w ≤ c := by
  have h := press_convex P t (T.addTap a z) T.row T.row
    (T.addTap a z).loc (T.addTap b z).loc hu hv hs w
  have e : u • (T.addTap a z).loc + v • (show (T.addTap a z).I → Pair from (T.addTap b z).loc) =
      (T.addTap (u • a + v • b) z).loc := by
    funext i
    rcases i with i | i
    · change u • T.loc i + v • T.loc i = T.loc i
      rw [← add_smul, hs, one_smul]
    · rfl
  rw [e, ← add_smul, hs, one_smul] at h
  have hu' : (0 : EReal) ≤ u := by exact_mod_cast hu
  have hv' : (0 : EReal) ≤ v := by exact_mod_cast hv
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left ha hu')
    (mul_le_mul_of_nonneg_left hb hv')).trans ?_)
  rw [← EReal.right_distrib_of_nonneg hu' hv', ← EReal.coe_add, hs, EReal.coe_one, one_mul]
variable {t : ℝ} (ht : 0 < t)
include ht
open OAI.NumberTheory.Transcendence.Tensor
private lemma mono_press_addTap_lower (T : Bose R L X) (z : Signal R L X)
    (s : Plane) {a b : ℝ} (h : b ≤ a) (w : BoseWeight K L X) :
    (T.addTap ⟨s, b⟩ z).press P t w ≤ (T.addTap ⟨s, a⟩ z).press P t w := by
  refine press_le_copy P t (T.addTap ⟨s, a⟩ z) (T.addTap ⟨s, b⟩ z) w w id
    le_rfl ?_ (fun _ _ => rfl) ?_
  · intro _ _ _
    simp only [View.rel_comap, id_eq, seat_addTap]
    exact id
  · intro l e _
    rw [score_split, score_split]
    simp only [id_eq]
    gcongr
private lemma Taps.free {T U : Bose R L X} {z : Signal R L X} {a : Pair}
    (hz : T.Taps z a) (h : T.Sub U) (w : BoseWeight K L X) :
    (U.addTap a z).press P t w ≤ U.press P t w := by
  induction hz generalizing U with
  | tap i => exact press_addTap_includes P t (h.taps i) w
  | row x =>
    rw [← h.row]
    exact press_addTap_row ..
  | has hx =>
    exact press_addTap_C U P t w _ (h.label.symm ▸ hx) (.inl rfl)
  | zero a =>
    simpa only [map_zero] using press_addTap_C U P t w a (z := 0)
      (fun _ _ _ => rfl) (.inr rfl)
  | add _ _ ix iy =>
    exact (press_addTap_add ..).trans ((iy (h.addTap ..)).trans (ix h))
  | mul _ _ ix iy =>
    exact (press_addTap_mul ..).trans ((iy (h.addTap ..)).trans (ix h))
  | convex _ _ hu hv hs ia ib =>
    exact press_addTap_combo P t U _ _ _ hu hv hs w (ia h) (ib h)
  | lower _ he ia =>
    exact (mono_press_addTap_lower P ht U _ _ he w).trans (ia h)
private lemma realize {J : Type} {T : Bose R L X}
    {a : J → Pair} {z : J → Signal R L X} (hz : ∀ j, T.Taps (z j) (a j))
    (w : BoseWeight K L X) (s : Finset J) :
    ∃ U : Bose R L X, T.Sub U ∧ (∀ j ∈ s, U.Includes (z j) (a j)) ∧
      U.press P t w ≤ T.press P t w := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨T, ⟨rfl, rfl, fun i => ⟨i, rfl, rfl⟩⟩, by simp, le_rfl⟩
  | cons j _ _ ih =>
    obtain ⟨U, h, hi, hp⟩ := ih
    refine ⟨U.addTap (a j) (z j), h.addTap .., ?_, ((hz j).free P ht h w).trans hp⟩
    intro i him
    rcases Finset.mem_cons.mp him with rfl | him
    · exact ⟨Sum.inr (), rfl, rfl⟩
    · exact (hi _ him).addTap ..
lemma press_mono {T : Bose R L X} {U : Bose R L Y}
    {f : X → Y} (h : T.Embeds U f) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t (BoseWeight.rename f w) := by
  let := Fintype.ofFinite T.I
  obtain ⟨V, hV, hi, hp⟩ := realize P ht h.tap (BoseWeight.rename f w) Finset.univ
  refine (press_mono_literal P t T V h.inj ?_ ?_ (fun i => hi i (Finset.mem_univ i)) w).trans hp
  · rw [hV.label]
    exact h.label
  · rw [hV.row]
    exact h.row
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Products ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor Graded
variable {R K L L' X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K) (t : ℝ)
section
variable [Graded.Law] [Finite L] [Finite L'] [Finite X]
lemma press_comap (T : Bose R L X) (e : L' ≃ L) (w : BoseWeight K L X) :
    (T.comap e).press P t (BoseWeight.comap e w) = T.press P t w := by
  rw [← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).reindex _ _ e (.refl _) ?_
    (View.ext (fun _ _ _ => Iff.rfl)) ?_ (fun _ => rfl)
  · refine View.ext fun s l m => ?_
    simp only [View.rel_center, View.rel_comap, Equiv.apply_eq_iff_eq]
    rfl
  · intro l d
    simp only [table, entry, powers_comap]
    rfl
lemma press_empty [Nonempty L] (V : View Plane L) :
    (empty R V).press P t = ↑(P.price.center V) := by
  let a : Graded K L Empty Empty := (empty R V).table P t 1
  have h : (fun l => a.coeff l 0) = 1 := by
    funext l
    simp [a, table, entry]
  have hn : a.coeff ≠ 0 := by
    intro hzero
    rw [hzero] at h
    exact zero_ne_one (congrFun h (Classical.arbitrary L))
  rw [← table_pressure, (Graded.Law.press P.price).finite a hn, h]
  rfl
lemma wire {t : ℝ} (ht : 0 < t) (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => 1)).press P t =
      (‖a.site - r.site‖ *
        Real.log (1 / (1 - Real.exp ((a.b - r.b) / t / ‖a.site - r.site‖))) : ℝ) := by
  let T : Bose R Unit Unit := model (fun _ => r) (fun _ : Unit => a) (fun _ _ => 1)
  rw [← table_pressure]
  refine (Graded.Law.press P.price).wire (I := Unit) (T.table P t 1) () () ?_
    (div_neg_of_neg_of_pos (sub_neg.mpr h) ht) ?_
  · intro l d
    have htap : T.tap () = Signal.var () := by simp [T, model, Signal.lin]
    simp only [table, entry, Pi.one_apply, one_mul]
    rw [Finsupp.unique_single d.2, powers_single, htap, map_pow, series_var,
      MvPowerSeries.coeff_X_pow]
    simp [Finsupp.ext_iff, Unique.forall_iff]
  · intro d hd
    simp [table, score, T, model, Finsupp.sum_fintype, hd]
    ring
end
lemma series_comap (f : L' → L) (z : Signal R L X) (l : L') :
    series P l (Signal.comap f z) = series P (f l) z := rfl
section
variable (T : Bose R L X) (U : Bose R L' Y)
lemma powers_prod (i : T.I →₀ ℕ) (j : U.I →₀ ℕ) :
    (T.prod U).powers (i.sumElim j) =
      Signal.comap Prod.fst (Signal.rename Sum.inl (T.powers i)) *
      Signal.comap Prod.snd (Signal.rename Sum.inr (U.powers j)) := by
  simp only [powers, prod, Finsupp.prod_sumElim, map_finsuppProd, map_pow]
  rfl
private lemma score_prod (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).score t (Graded.split.symm (d, e)) = T.score t d + U.score t e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, prod, Finsupp.sum_sumElim]
  rw [add_sub_add_comm, add_div]
  rfl
variable [Finite X] [Finite Y] (w : BoseWeight K L X) (v : BoseWeight K L' Y)
private lemma entry_prod (l : L × L') (d : Deg X T.I) (e : Deg Y U.I) :
    (T.prod U).entry P (BoseWeight.prod w v) l (Graded.split.symm (d, e)) =
      T.entry P w l.1 d * U.entry P v l.2 e := by
  have hd : Graded.split.symm (d, e) = (d.1.sumElim e.1, d.2.sumElim e.2) := rfl
  simp only [hd, entry, powers_prod, map_mul, series_comap, series_rename,
    BoseWeight.prod, Pi.mul_apply, BoseWeight.comap_apply, BoseWeight.rename_apply]
  rw [mul_mul_mul_comm, ← map_mul, ← map_mul]
  exact OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul ..
lemma table_prod :
    (T.prod U).table P t (BoseWeight.prod w v) =
      (T.table P t w).prod (U.table P t v) := by
  refine Graded.ext rfl (funext ?_) (funext ?_) ?_ (funext fun l => funext fun d => ?_)
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · apply AddMonoidHom.ext
    intro d
    obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simpa [Graded.prod, table] using score_prod (T := T) (U := U) t i j
  · obtain ⟨⟨i, j⟩, rfl⟩ := Graded.split.symm.surjective d
    simp only [table, Graded.prod, entry_prod, AddEquiv.apply_symm_apply]
lemma press_prod [Graded.Law] [Finite L] [Finite L'] :
    (T.prod U).press P t (BoseWeight.prod w v) = T.press P t w + U.press P t v := by
  rw [← table_pressure, ← table_pressure, ← table_pressure, table_prod]
  exact (Graded.Law.press P.price).prod ..
end
section
variable [Finite X] [Finite Y] (T : Bose R L X) (r : Y → Pair)
  (w : BoseWeight K L X)
open scoped Classical in
private lemma entry_addRows (l : L) (d : Deg X T.I) (n : Y →₀ ℕ) :
    (T.addRows r).entry P (BoseWeight.rename Sum.inl w) l (splitRows.symm (d, n)) =
      T.entry P w l d * P.map (if n = 0 then 1 else 0) := by
  simp only [entry, splitRows_symm, powers_addRows, series_rename,
    BoseWeight.rename_apply, ← map_mul]
  simpa [MvPowerSeries.coeff_one] using!
    OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.coeff_block_mul d.1 n (w l * series P l (T.powers d.2)) 1
lemma press_addRows [Graded.Law] [Finite L] (ht : 0 < t) :
    (T.addRows r).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  classical
  refine le_antisymm ?_ (press_mono P ht (T.embeds_addRows r) w)
  refine press_le_pull P t T (T.addRows r) w _
    (fun e => (splitRows e).1) (fun _ e => if (splitRows e).2 = 0 then 1 else 0)
    le_rfl ?_ ?_ ?_ ?_
  · intro s d e h
    exact ⟨fun x hx => h.1 (.inl x) hx, h.2⟩
  · let := Fintype.ofFinite Y
    refine (View.pure_prod (s := Finset.univ)
      (T := fun y z => if (splitRows z.2).2 y = 0 then 1 else 0) ?_).congr (fun z => ?_)
    · intro y _
      apply View.Has.pure (s := (r y).site)
      intro _ _ h
      exact congrArg (fun n : ℕ => if n = 0 then (1 : R) else 0) (h.2.1 (.inr y) rfl)
    · simp only [Finset.prod_boole, Finset.mem_univ, true_implies,
        Finsupp.ext_iff, Finsupp.zero_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [entry_addRows, AddEquiv.apply_symm_apply]
  · intro l e
    obtain ⟨⟨d, n⟩, rfl⟩ := splitRows.symm.surjective e
    rw [score_addRows, AddEquiv.apply_symm_apply]
    by_cases hn : n = 0 <;> simp [hn]
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Affine ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded
variable {R K L X Y I : Type} [CommRing R] [Field K] [Fintype Y] [Finite I]
  (P : Pricing R K) (t : ℝ)
section
variable [Graded.Law] [Finite L] [Finite X] (T : Bose R L X)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
lemma add_model_eq (w : BoseWeight K L X) :
    ((T.addRows r).addTaps a (fun i => Signal.lin (A i) (fun y => Signal.var (.inr y)))).press
        P t (BoseWeight.rename Sum.inl w) =
      T.press P t w + (model r a A).press P t := by
  rw [← prod_model, ← comap_weight_one, press_comap, press_prod]
lemma affine_lower (z : I → Signal R L X) (w : BoseWeight K L X) :
    T.press P t w + (model r a A).press P t ≤
      ((T.addRows r).addTaps a (fun i =>
        Signal.lin (A i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (z i))).press P t (BoseWeight.rename Sum.inl w) := by
  rw [← add_model_eq]
  let p (i : I) : Signal R L (X ⊕ Y) := Signal.lin (A i) (fun y => Signal.var (.inr y))
  let u : X ⊕ Y → ℝ := Sum.elim (fun _ => 0) (fun _ => -1)
  have h (x) : u (.inl x) = 0 := rfl
  refine press_face P t ((T.addRows r).addTaps a (fun i => p i + Signal.rename Sum.inl (z i)))
    u (Sum.elim (fun _ => 0) (fun _ => -1)) (((T.addRows r).addTaps a p).tap) ?_
    (fun l => IsFace.rename_zero h (w l))
  rintro l (j | i)
  · exact face_rename P l h (T.tap j)
  · change IsFace u (-1) (series P l (p i + Signal.rename Sum.inl (z i))) (series P l (p i))
    have hp : IsFace u (-1) (series P l (p i)) (series P l (p i)) :=
      face_lin P l (A i) (f := Sum.inr) (fun _ => rfl)
    rw [map_add]
    simpa using hp.add ((face_rename P l h (z i)).zero_lower (by norm_num))
end
variable (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
private lemma model_support (l : Unit) (d : Deg Y I)
    (hd : (model r a A).entry P 1 l d ≠ 0) (b : ℝ) :
    Finsupp.weight (fun _ => b) d.1 = Finsupp.weight (fun _ => b) d.2 := by
  let T := model r a A
  apply sub_eq_zero.mp
  refine (entry_face P T (fun _ => b) (fun _ => b) T.tap (u := 1) (v := 1)
    ?_ (fun _ => .one _) l d).weight_zero hd
  exact fun _ i => face_lin P _ (A i) (f := id) (fun _ => rfl)
private lemma score_translation (s : Pair) (l : Unit) (d : Deg Y I)
    (hd : (model r a A).entry P 1 l d ≠ 0) :
    (model (fun y => r y + s) (fun i => a i + s) A).score t d =
      (model r a A).score t d := by
  have h := model_support P r a A l d hd s.b
  simp only [Finsupp.weight_apply, nsmul_eq_mul] at h
  simp only [score, AddMonoidHom.coe_mk, ZeroHom.coe_mk, model, Pair.add_b, mul_add,
    Finsupp.sum_add]
  rw [h, add_sub_add_right_eq_sub]
lemma model_translate [Graded.Law] (s : Pair) :
    (model (fun y => r y + s) (fun i => a i + s) A).press P t =
      (model r a A).press P t := by
  let f (p : Pair) : Pair := ⟨p.site + s.site, p.b⟩
  let U := model (f ∘ r) (f ∘ a) A
  have hu : U.press P t = (model r a A).press P t := by
    rw [← table_pressure, ← table_pressure]
    exact (Graded.Law.press P.price).translate ((model r a A).table P t 1) s.site
  rw [← hu]
  apply le_antisymm
  · refine press_le_copy P t _ _ 1 1 id le_rfl (fun _ _ _ => id) (fun _ _ => rfl) ?_
    exact fun l d hd => (score_translation P t r a A s l d hd).le
  · refine press_le_copy P t _ _ 1 1 id le_rfl (fun _ _ _ => id) (fun _ _ => rfl) ?_
    exact fun l d hd => (score_translation P t r a A s l d hd).ge
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.ShiftCost ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Slices
variable {R K L X Y : Type} [CommRing R] [Field K]
  (P : Pricing R K)
lemma press_mono_same_rows [Graded.Law] [Finite L] [Finite X]
    {t : ℝ} (ht : 0 < t) {T U : Bose R L X} (h : T.Embeds U id) (w : BoseWeight K L X) :
    T.press P t w ≤ U.press P t w := by
  simpa only [BoseWeight.rename_id] using press_mono P ht h w
variable (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
private lemma shift_powers (e : T.I →₀ ℕ) :
    (T.shift z).powers e = Signal.shift z (T.powers e) := by
  simp only [powers, map_finsuppProd, map_pow]
private lemma shift_score (t : ℝ) (j : Y →₀ ℕ) :
    T.score t (splitRows.symm (0, j)) =
      -(j.sum fun y k => (k : ℝ) * (T.row (.inr y)).b) / t := by
  simp only [score, splitRows_symm, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.fst_zero, Prod.snd_zero, Finsupp.sum_sumElim, Finsupp.sum_zero_index, zero_add, zero_sub]
  rfl
lemma shift_cost [Graded.Law] [Finite L] [Finite X] [Finite Y]
    [TopologicalSpace K] [DiscreteTopology K] {t : ℝ} (ht : 0 < t)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    {w v : BoseWeight K L (X ⊕ Y)}
    (hs : ∀ l p, HasShift (fun y => series P l (z y))
      (w l * series P l p) (v l * series P l (Signal.shift z p))) :
    (T.shift z).press P t v ≤ T.press P t w := by
  let U := T.addTaps (fun y => T.row (.inr y)) (fun y => Signal.rename Sum.inl (z y))
  have hu : U.Embeds T id :=
    (Embeds.refl T).addTaps fun y => by rw [Signal.rename_id]; exact htap y
  refine le_trans ?_ (press_mono_same_rows P ht hu w)
  let req (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) :=
    splitTaps.symm (e + splitRows.symm (0, j), j)
  let m (e : Deg (X ⊕ Y) T.I) (j : Y →₀ ℕ) : R :=
    ((splitRows e).2 + j).choose (splitRows e).2
  let branch l e j := U.entry P w l (req e j) * P.map (m e j)
  have he (l : L) (e : Deg (X ⊕ Y) T.I) :
      HasSum (branch l e) ((T.shift z).entry P v l e) := by
    obtain ⟨⟨d, k⟩, rfl⟩ := splitRows.symm.surjective e
    rw [entry, shift_powers]
    refine ((hs l (T.powers d.2)).coeff_formula d.1 k).congr_fun fun j => ?_
    simp only [branch, entry, req, m, AddEquiv.apply_symm_apply, ← map_add, Prod.mk_add_mk,
      add_zero, splitTaps_symm]
    simp only [U, splitRows_symm, powers_addTaps, map_natCast, map_mul, map_finsuppProd,
      map_pow, series_rename, mul_assoc]
  have hf l e := (he l e).summable.hasFiniteSupport_of_discreteTopology _
  refine press_le_branch P t U (T.shift z) w v req (fun d => (splitTaps d).2) (fun _ => m)
    le_rfl (by simp [req]) ?_ ?_ hf
    (fun l e => (he l e).tsum_eq.symm.trans (tsum_eq_finsum (hf l e))) ?_
  ·
    intro s p q h
    simp only [View.rel_comap, seat_rel, req, splitTaps_symm, splitRows_symm,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add, add_zero]
    constructor
    · rintro (x | y) hx
      · exact h.2.1 (.inl x) hx
      · exact congrArg₂ Nat.add (h.2.1 (.inr y) hx) (h.1.2 (.inr y) hx)
    · rintro (i | y) hi
      · exact h.2.2 i hi
      · exact h.1.2 (.inr y) hi
  ·
    let := Fintype.ofFinite Y
    simp only [m, Finsupp.choose_fintype, Nat.cast_prod]
    refine View.pure_prod fun y _ => View.Has.pure (s := (T.row (.inr y)).site) ?_
    intro p q h
    exact congrArg₂ (fun k j : ℕ => ((k + j).choose k : R))
      (h.2.2.1 (.inr y) rfl) (h.2.1.2 (.inr y) rfl)
  ·
    intro l e j _
    change T.score t e ≤ (T.addTaps (fun y => T.row (.inr y)) (fun y => Signal.rename Sum.inl (z y))).score t (splitTaps.symm (e + splitRows.symm (0, j), j))
    rw [score_addTaps, map_add, shift_score, neg_div, neg_add_cancel_right]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Substitute ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Slices
variable {R K L X Y : Type} [CommRing R] [Field K] [Finite X]
  (P : Pricing R K) {t : ℝ}
open MvPolynomial in
private lemma slice_polynomial (z : Y → Signal K L X) (l : L) (p : MvPolynomial (X ⊕ Y) K) :
    ∃ q, embed q = (p : MvPowerSeries (X ⊕ Y) K) ∧
      embed (translate (fun y => (z y l : MvPowerSeries X K)) q) =
        ↑(aeval (fun i => Signal.shiftVar z i l) p) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    refine ⟨C (MvPowerSeries.C x), ?_⟩
    rw [translate_C, embed_C, MvPowerSeries.rename_C, aeval_C]
    exact ⟨(coe_C _).symm, (coe_C _).symm⟩
  | add _ _ ih ih' =>
    obtain ⟨q, hq, ht⟩ := ih
    obtain ⟨q', hq', ht'⟩ := ih'
    exact ⟨q + q', by simp only [map_add, coe_add, hq, ht, hq', ht', and_self]⟩
  | mul_X _ i ih =>
    obtain ⟨q, hq, ht⟩ := ih
    rw [map_mul, aeval_X, coe_mul, coe_mul, coe_X]
    rcases i with x | y
    · exact ⟨q * C (MvPowerSeries.X x), by
        simp [hq, ht, embed_C, Signal.shiftVar, Signal.var_apply]⟩
    · refine ⟨q * MvPolynomial.X y, ?_⟩
      simp [hq, ht, embed_X, embed_C, Signal.shiftVar, Signal.var_apply,
        Signal.rename_apply, MvPowerSeries.rename_coe, add_comm]
variable [Graded.Law] [Finite L] [Finite Y]
lemma shift_le_independent (ht : 0 < t)
    (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    (w : BoseWeight K L X) :
    (T.shift z).press P t (BoseWeight.rename Sum.inl w) ≤
      T.press P t (BoseWeight.rename Sum.inl w) := by
  let : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  refine shift_cost P T z ht htap fun l p => ?_
  obtain ⟨q, hq, htr⟩ := slice_polynomial
    (fun y => Signal.map P.map (z y)) l (Signal.map P.map p l)
  simp only [series_def, Signal.map_shift, Signal.shift_apply, BoseWeight.rename_apply]
  have hh := HasShift.of_poly
    (fun y => (Signal.map P.map (z y) l : MvPowerSeries X K))
    (MvPolynomial.C (w l) * q)
  rw [map_mul, map_mul, map_mul, MvPolynomial.translate_C, embed_C, hq, htr] at hh
  exact hh
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology in
lemma shift_le (ht : 0 < t)
    (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X)
    (htap : ∀ y, T.Taps (Signal.rename Sum.inl (z y)) (T.row (.inr y)))
    (hzero : ∀ y l, MvPolynomial.constantCoeff (z y l) = 0)
    (w : BoseWeight K L (X ⊕ Y)) :
    (T.shift z).press P t (BoseWeight.shift (fun y => Signal.map P.map (z y)) w) ≤
      T.press P t w := by
  let : UniformSpace K := ⊥
  have : DiscreteUniformity K := ⟨rfl⟩
  refine shift_cost P T z ht htap fun l p => ?_
  have hzero' : ∀ y l, MvPolynomial.constantCoeff (Signal.map P.map (z y) l) = 0 := by
    simp [Signal.map_apply, hzero]
  have h := Signal.hasSubst_shiftVar hzero' l
  let f := (substAlgHom (R := K) h).toRingHom
  have hf : ⇑f = subst (fun i =>
      (↑(Signal.shiftVar (fun y => Signal.map P.map (z y)) i l) : MvPowerSeries (X ⊕ Y) K)) :=
    funext (substAlgHom_apply h)
  rw [BoseWeight.shift_apply, series_def P l (Signal.shift z p), Signal.map_shift,
    ← Signal.subst_shiftVar, ← hf, ← map_mul]
  refine HasShift.of_continuous f ?_ ?_ ?_ _
  · rw [hf]; exact continuous_subst h
  · intro q
    rw [hf]
    exact SeriesBlocks.subst_rename_of_eq Sum.inl h (fun x => MvPolynomial.coe_X _) _
  · intro y
    rw [hf, subst_X h]
    simp [Signal.shiftVar, Signal.var_apply, Signal.rename_apply, series_def, rename_coe]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Increment ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L X Y I J : Type} [CommRing R] [Field K] [Fintype Y]
private lemma shift_lin (z : Y → Signal R L X) (c : Y → R) :
    Signal.shift z (Signal.lin c (fun y => Signal.var (.inr y))) =
      Signal.lin c (fun y => Signal.var (.inr y)) +
      Signal.rename Sum.inl (Signal.lin c z) := by
  simp [Signal.lin, Signal.shift_var, Signal.shiftVar, smul_add, Finset.sum_add_distrib]
lemma increment [Graded.Law] [Finite L] [Finite X] [Finite I] [Finite J]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (b : J → Pair)
    (A : I → Y → R) (B : J → Y → R)
    (z : Y → Signal R L X) (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i))
    (w : BoseWeight K L X) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press P t w + (model r a A).press P t ≤
      T.press P t w +
        ((model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var)).press P t := by
  let linear (c : Y → R) : Signal R L (X ⊕ Y) := Signal.lin c (fun y => Signal.var (.inr y))
  let old (c : Y → R) : Signal R L (X ⊕ Y) := Signal.rename Sum.inl (Signal.lin c z)
  let u : BoseWeight K L (X ⊕ Y) := BoseWeight.rename Sum.inl w
  let start := (T.addRows r).addTaps (Sum.elim a b) (fun k => linear (Sum.elim A B k))
  let shifted := start.shift z
  let reset := ((T.addRows r).addTaps b (fun j => linear (B j) + old (B j))).addTaps a
    (fun i => linear (A i))
  let final := ((T.addTaps b (fun j => Signal.lin (B j) z)).addRows r).addTaps a
    (fun i => linear (A i))
  rw [model_addTaps, ← add_model_eq, ← add_model_eq]
  change final.press P t u ≤ start.press P t u
  have h₁ : shifted.press P t u ≤ start.press P t u := by
    have e : T.Embeds start Sum.inl :=
      (T.embeds_addRows r).trans (embeds_addTaps _ _ _)
    exact shift_le_independent P ht start z (fun y => e.taps (hr y)) w
  have h₂ : reset.press P t u ≤ shifted.press P t u := by
    have e : T.Embeds shifted Sum.inl := by
      refine ⟨Sum.inl_injective, le_rfl, fun _ => rfl, fun i => ?_⟩
      rw [← Signal.shift_rename z]
      exact Taps.tap (T := shifted) (.inl i)
    have taps k :
        shifted.Taps (linear (Sum.elim A B k) + old (Sum.elim A B k)) (Sum.elim a b k) := by
      unfold linear old
      rw [← shift_lin]
      exact Taps.tap (T := shifted) (.inr k)
    refine press_mono_same_rows P ht ?_ u
    refine embeds_id le_rfl rfl ?_
    rintro ((i | j) | i)
    · exact e.tap i
    · exact taps (.inr j)
    · have hi : shifted.Taps (linear (A i) + old (A i) - old (A i)) (a i) :=
        (taps (.inl i)).sub (e.taps (ha i))
      rw [add_sub_cancel_right] at hi
      exact hi
  refine le_trans ?_ (h₂.trans h₁)
  let wt : X ⊕ Y → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have h (x) : wt (.inl x) = 0 := rfl
  refine press_face P t reset wt (Sum.elim (fun _ => 0) (fun _ => 1)) final.tap ?_
    (fun l => IsFace.rename_zero h (w l))
  intro l
  have hl c : IsFace wt 1 (series P l (linear c)) (series P l (linear c)) :=
    face_lin P l c (f := Sum.inr) (fun _ => rfl)
  rintro ((i | j) | i)
  · exact face_rename P l h (T.tap i)
  · change IsFace wt 0 (series P l (linear (B j) + old (B j))) (series P l (old (B j)))
    have hf : IsFace wt 0 (series P l (old (B j))) (series P l (old (B j))) :=
      face_rename P l h _
    rw [map_add]
    simpa only [zero_add] using ((hl (B j)).zero_lower zero_lt_one).add hf
  · exact hl (A i)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Yoneda ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt
variable {R K L X Y : Type} [CommRing R] [Field K] [Finite L] [Finite X] [Finite Y]
  {P : Pricing R K} {t : ℝ} (law : LawAt P t)
  {T : Bose R L X} {U : Bose R L Y}
include law
lemma press_yoneda {w : BoseWeight K L X} {v : BoseWeight K L Y}
    (e : X ≃ Y) (hw : BoseWeight.rename e w = v)
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : Y → Z), Function.Injective f →
      (T.Embeds V (f ∘ e) ↔ U.Embeds V f)) :
    T.press P t w = U.press P t v := by
  subst v
  apply le_antisymm
  · exact law.press_mono ((h U id Function.injective_id).mpr (.refl _)) w
  · have ht : U.Embeds T e.symm := (h T e.symm e.symm.injective).mp (by
      simpa using Embeds.refl T)
    simpa [BoseWeight.rename_rename] using law.press_mono ht (BoseWeight.rename e w)
lemma press_yoneda_id {w : BoseWeight K L X} {T' : Bose R L X}
    (h : ∀ {Z : Type} [Finite Z] (V : Bose R L Z) (f : X → Z), Function.Injective f →
      (T.Embeds V f ↔ T'.Embeds V f)) :
    T.press P t w = T'.press P t w :=
  law.press_yoneda (.refl X) (BoseWeight.rename_id w) h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.LawAt
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofModel ===
section
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
structure Setup (R K : Type) [CommRing R] [Field K] where
  P : Pricing R K
  t : ℝ
  ht : 0 < t
  law : LawAt P t
variable {R K L X Y I J : Type} [CommRing R] [Field K]
def coord (y : Y) : Y → R := by
  classical
  exact Pi.single y 1
lemma coord_ne {x y : Y} (h : x ≠ y) : coord (R := R) y x = 0 := by
  classical
  exact Pi.single_eq_of_ne h _
lemma coord_unit : coord (R := R) () = fun _ => 1 := by
  funext ⟨⟩
  simp [coord]
variable [Fintype Y] [Finite I] [Finite J]
@[simp]
lemma lin_coord (y : Y) (z : Y → Signal R L X) :
    Signal.lin (coord y) z = z y := by
  classical
  simp [Signal.lin, coord, Pi.single_apply, ite_smul]
@[simp]
lemma lin_unit (z : Unit → Signal R L X) :
    Signal.lin (fun _ => 1) z = z () := by
  simp [Signal.lin]
variable (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
lemma model_taps (i : I) : (model r a A).Taps (Signal.lin (A i) Signal.var) (a i) :=
  Taps.tap (T := model r a A) i
section
variable {r a A}
lemma model_taps_of_mem {b : Pair} {B : Y → R} (h : ∃ i, a i = b ∧ A i = B) :
    (model r a A).Taps (Signal.lin B Signal.var) b := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact model_taps r a A i
end
lemma model_row (y : Y) : (model r a A).Taps (Signal.var y) (r y) :=
  Taps.row (T := model r a A) y
lemma model_embeds_iff {V : Bose R Unit X} {f : Y → X} (hf : Function.Injective f) :
    (model r a A).Embeds V f ↔
      (∀ y, V.row (f y) = r y) ∧
      ∀ i, V.Taps (Signal.lin (A i) (fun y => Signal.var (f y))) (a i) := by
  constructor
  · intro h
    refine ⟨h.row, fun i => ?_⟩
    simpa using h.taps (model_taps r a A i)
  · rintro ⟨hr, ht⟩
    refine ⟨hf, sup_le_sup bot_le le_rfl, hr, fun i => ?_⟩
    change V.Taps (Signal.rename f (Signal.lin (A i) Signal.var)) (a i)
    simpa using ht i
namespace Setup
def cost (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : EReal :=
  (model r a A).press S.P S.t
section
variable {r a A}
lemma cost_mono {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, (model r b B).Taps (Signal.lin (A i) Signal.var) (a i)) :
    S.cost r a A ≤ S.cost r b B :=
  S.law.press_mono_one (embeds_id le_rfl rfl h)
lemma cost_mono_reindex {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, ∃ j, b j = a i ∧ B j = A i) :
    S.cost r a A ≤ S.cost r b B :=
  S.cost_mono fun i => model_taps_of_mem (h i)
end
lemma cost_eq_zero
    (h : ∀ (X : Type) (z : Y → Signal R Unit X) (T : Bose R Unit X),
      (∀ y, T.Taps (z y) (r y)) → ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    S.cost r a A = 0 := by
  let T := Bose.empty R (⊥ : View _ Unit)
  have e := S.law.press_addModel T r a A 1
  rw [S.law.press_addTaps (h _ _ (T.addRows r) (fun y =>
      Taps.row (T := T.addRows r) (.inr y))), S.law.press_addRows, S.law.press_empty] at e
  have ee := congrArg (· - (↑(S.P.price.center (⊥ : View _ Unit)) : EReal)) e.symm
  rw [EReal.add_sub_cancel_left, ← EReal.coe_sub, sub_self, EReal.coe_zero] at ee
  exact ee
lemma cost_empty [IsEmpty I] : S.cost r a A = 0 :=
  S.cost_eq_zero r a A fun _ _ _ _ => isEmptyElim
lemma cost_nonneg : 0 ≤ S.cost r a A := by
  rw [← S.cost_empty r Empty.elim Empty.elim]
  exact S.cost_mono isEmptyElim
lemma increment [Finite L] [Finite X] (b : J → Pair) (B : J → Y → R)
    (T : Bose R L X) (z : Y → Signal R L X) (w : BoseWeight K L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press S.P S.t w + S.cost r a A ≤
      T.press S.P S.t w + S.cost r (Sum.elim a b) (Sum.elim A B) := by
  unfold cost
  rw [← model_addTaps]
  exact S.law.increment T r a b A B z hr ha w
def scalar (c : Pair) (a : I → Pair) : EReal :=
  S.cost (fun _ : Unit => c) a (fun _ _ => 1)
lemma scalar_nonneg (c : Pair) (a : I → Pair) : 0 ≤ S.scalar c a :=
  S.cost_nonneg ..
lemma scalar_base (c : Pair) (a : I → Pair) (h : ∀ i, a i = c) : S.scalar c a = 0 := by
  refine S.cost_eq_zero _ _ _ fun _ _ _ hr i => ?_
  rw [lin_unit, h i]
  exact hr ()
lemma scalar_increment [Finite L] [Finite X] (c : Pair) (a : I → Pair) (b : J → Pair)
    (T : Bose R L X) (z : Signal R L X) (w : BoseWeight K L X)
    (hc : T.Taps z c) (ha : ∀ i, T.Taps z (a i)) :
    (T.addTaps b (fun _ => z)).press S.P S.t w + S.scalar c a ≤
      T.press S.P S.t w + S.scalar c (Sum.elim a b) := by
  have h := S.increment (fun _ : Unit => c) a (fun _ _ => 1) b (fun _ _ => 1) T
    (fun _ => z) w (fun _ => hc) (by simpa using ha)
  have he : (Sum.elim (fun _ _ => 1) (fun _ _ => 1) : I ⊕ J → Unit → R) =
      (fun _ _ => 1) := by funext i; cases i <;> rfl
  simpa only [scalar, he, lin_unit] using h
lemma diagonal {ι : Y → Type} [∀ y, Finite (ι y)] (d : ∀ y, ι y → Pair) :
    S.cost r (fun p : Σ y, ι y => d p.1 p.2) (fun p => coord p.1) =
      ∑ y, S.scalar (r y) (d y) := by
  classical
  induction h : Nat.card Y using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    cases isEmpty_or_nonempty Y with
    | inl _ => rw [S.cost_empty, Fintype.sum_empty]
    | inr hY =>
      obtain ⟨y⟩ := hY
      let Z := {z // z ≠ y}
      have hlt : Nat.card Z < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hy => hy rfl
      rw [Fintype.sum_eq_add_sum_subtype_ne _ y,
        ← ih _ hlt (fun z : Z => r z) (fun z => d z) rfl, add_comm]
      symm
      unfold scalar cost
      rw [← S.law.press_addModel, map_one]
      let e : Z ⊕ Unit ≃ Y :=
        (Equiv.optionEquivSumPUnit Z).symm.trans (Equiv.optionSubtypeNe y)
      apply S.law.press_yoneda e (map_one _)
      intro X _ V f hf
      rw [addTaps_embeds_iff, addRows_embeds_iff (hf.comp e.injective),
        model_embeds_iff _ _ _ ((hf.comp e.injective).comp Sum.inl_injective),
        model_embeds_iff _ _ _ hf]
      simp only [lin_coord, lin_unit, Signal.rename_var, Sigma.forall,
        e.surjective.forall, Sum.forall, Unique.forall_iff (α := Unit)]
      rw [and_assoc]
      exact and_and_and_comm
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofRegular ===
section
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
variable {R K L X Y I J : Type} [CommRing R] [Field K]
def Below (a b : Pair) : Prop := a = b ∨ a.b < b.b
lemma Below.le {a b : Pair} (h : Below a b) : a.b ≤ b.b := by
  rcases h with rfl | h
  · exact le_rfl
  · exact h.le
lemma Below.refl (a : Pair) : Below a a := .inl rfl
def Regular (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ i y, A i y ≠ 0 → Below (a i) (r y)
lemma Regular.join {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    {b : J → Pair} {B : J → Y → R} (ha : Regular r a A) (hb : Regular r b B) :
    Regular r (Sum.elim a b) (Sum.elim A B) :=
  fun
  | .inl i => ha i
  | .inr j => hb j
namespace Setup
variable [Fintype Y] [Finite I] [Finite J] (S : Setup R K)
lemma wire (c d : Pair) (hd : d.b < 0) :
    S.scalar c (fun _ : Unit => c + d) = (↑(∫ p, (d p)⁺ ∂bose S.t) : EReal) := by
  rw [integral_pair_bose S.ht hd]
  simpa only [scalar, cost, Pair.add_b, Pair.add_site, add_sub_cancel_left] using
    S.law.wire c (c + d) (by simpa using hd)
lemma cost_join (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
    (b : J → Pair) (B : J → Y → R) :
    S.cost r (Sum.elim a b) (Sum.elim A B) ≤ S.cost r a A + S.cost r b B := by
  have h := S.increment r Empty.elim Empty.elim b B (model r a A) Signal.var 1
    (model_row r a A) isEmptyElim
  rw [S.cost_empty, add_zero, model_addTaps] at h
  refine h.trans (add_le_add_right (S.cost_mono_reindex ?_) _)
  rintro (e|j)
  · exact e.elim
  · exact ⟨j, rfl, rfl⟩
lemma scalar_finite (c : Pair) (a : I → Pair) (ha : ∀ i, Below (a i) c) :
    S.scalar c a < ⊤ := by
  induction h : Nat.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl _ =>
      rw [S.scalar_base _ _ isEmptyElim]
      exact EReal.zero_lt_top
    | inr hI =>
      obtain ⟨i⟩ := hI
      have hi : S.scalar c (fun _ : Unit => a i) < ⊤ := by
        rcases ha i with he | hlt
        · rw [S.scalar_base _ _ (fun _ => he)]
          exact EReal.zero_lt_top
        · unfold scalar cost
          rw [S.law.wire c (a i) hlt]
          exact EReal.coe_lt_top _
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun h => h rfl
      have hrest := ih _ hlt (fun j : {j // j ≠ i} => a j) (fun j => ha j) rfl
      unfold scalar at hi hrest ⊢
      apply lt_of_le_of_lt _ (EReal.add_lt_top hi.ne hrest.ne)
      refine le_trans (S.cost_mono_reindex ?_) (S.cost_join _ _ _ _ _)
      intro j
      by_cases he : j = i
      · subst j
        exact ⟨.inl (), rfl, rfl⟩
      · exact ⟨.inr ⟨j, he⟩, rfl, rfl⟩
lemma cost_finite {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : S.cost r a A < ⊤ := by
  let d (y) (i : {i // A i y ≠ 0}) := a i
  have hsum : ∑ y, S.scalar (r y) (d y) < ⊤ :=
    Finset.sum_induction _ (· < ⊤) (fun _ _ hx hy => EReal.add_lt_top hx.ne hy.ne)
      EReal.zero_lt_top (fun y _ => S.scalar_finite _ _ (fun i => ha _ _ i.prop))
  rw [← S.diagonal] at hsum
  apply lt_of_le_of_lt _ hsum
  refine S.cost_mono fun i => Taps.sum fun y _ => ?_
  by_cases h : A i y = 0
  · rw [h, zero_smul]
    exact Taps.zero _
  · apply Taps.smul
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨⟨y, i, h⟩, rfl, rfl⟩
lemma exists_cost {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : ∃ c : ℝ, S.cost r a A = c :=
  ⟨_, (EReal.coe_toReal (S.cost_finite ha).ne
    (lt_of_lt_of_le EReal.bot_lt_zero (S.cost_nonneg r a A)).ne').symm⟩
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofExtrusion ===
section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
variable {R K Y I : Type} [CommRing R] [Field K]
noncomputable section
def Full (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ y, ∃ i, a i = r y ∧ A i = coord y
def extrude (a : I → Pair) (d : Pair) : I ⊕ I → Pair :=
  Sum.elim a (fun i => a i + d)
lemma Regular.extrude {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Regular r a A) {d : Pair} (hd : d.b < 0) :
    Regular r (extrude a d) (Sum.elim A A) :=
  h.join fun i y hy => .inr (by
    rw [Pair.add_b]
    exact (add_lt_of_neg_right _ hd).trans_le (h i y hy).le)
end
namespace Setup
variable [Fintype Y] [Finite I] (S : Setup R K)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
noncomputable section
private def E (d : Pair) : EReal :=
  S.cost r (extrude a d) (Sum.elim A A)
private def H (S : Setup R K) (Y : Type) [Fintype Y] (d : Pair) : ℝ :=
  Fintype.card Y * ∫ p, (d p)⁺ ∂bose S.t
private lemma H_wires {d : Pair} (hd : d.b < 0) :
    (↑(S.H Y d) : EReal) =
      S.cost r (fun p : Σ _ : Y, Unit => r p.1 + d) (fun p => coord p.1) := by
  rw [S.diagonal r (fun y (_ : Unit) => r y + d)]
  simp_rw [S.wire _ _ hd]
  simp [H, EReal.nsmul_eq_mul]
private lemma H_double {d : Pair} (hd : d.b < 0) :
    S.H Y (d + d) = S.H Y d + S.H Y d := by
  have e (x : ℝ) : (x + x)⁺ = x⁺ + x⁺ := by
    rw [← two_mul, ← two_mul]
    change max _ 0 = _ * max _ 0
    simpa only [mul_zero] using (mul_max_of_nonneg x 0 (by norm_num : (0 : ℝ) ≤ 2)).symm
  simp only [H, Pair.add_apply, e]
  have hi := integrable_pair_bose S.t hd
  rw [integral_add hi hi, mul_add]
private lemma E_zero : S.E r a A 0 = S.cost r a A := by
  apply le_antisymm
  · apply S.cost_mono_reindex
    rintro (i | i)
    · exact ⟨i, rfl, rfl⟩
    · exact ⟨i, (add_zero _).symm, rfl⟩
  · exact S.cost_mono_reindex fun i => ⟨.inl i, rfl, rfl⟩
private lemma H_le (h : Full r a A) {d : Pair} (hd : d.b < 0) :
    (↑(S.H Y d) : EReal) ≤ S.E r a A d := by
  rw [S.H_wires r hd]
  refine S.cost_mono_reindex fun p => ?_
  obtain ⟨i, hi, hi'⟩ := h p.1
  exact ⟨.inr i, congrArg (· + d) hi, hi'⟩
private lemma E_collapsed {d : Pair} (hd : d.b < 0) :
    S.E 0 0 A d ≤ (↑(S.H Y d) : EReal) := by
  rw [S.H_wires 0 hd]
  apply S.cost_mono
  rintro (i | i)
  · exact Taps.lin _ (fun y => model_row _ _ _ y)
  · refine Taps.lin _ fun y => ?_
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨⟨y, ()⟩, rfl, rfl⟩
private lemma halved {V : Type} [AddCommGroup V] [Module ℝ V] {x y z : V}
    (h : y + z = x + x) :
    (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x := by
  rw [← smul_add, h, smul_add, ← add_smul]
  norm_num
private lemma half_cost (r₁ r₂ : Y → Pair) (a₁ a₂ : I → Pair) :
    S.cost ((1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂) ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) A ≤
      (↑(1 / 2 : ℝ) : EReal) * S.cost r₁ a₁ A + (↑(1 / 2 : ℝ) : EReal) * S.cost r₂ a₂ A :=
  S.law.press_convex (model r₁ a₁ A) r₁ r₂ a₁ a₂
    (by norm_num) (by norm_num) (by norm_num) 1
private lemma E_midpoint (d : Pair)
    (r₁ r₂ : Y → Pair) (a₁ a₂ : I → Pair) (d₁ d₂ : Pair)
    (hr : r₁ + r₂ = r + r) (ha : a₁ + a₂ = a + a) (hd : d₁ + d₂ = d + d) :
    S.E r a A d + S.E r a A d ≤ S.E r₁ a₁ A d₁ + S.E r₂ a₂ A d₂ := by
  have he : extrude a₁ d₁ + extrude a₂ d₂ = extrude a d + extrude a d := by
    funext i
    cases i with
    | inl i => exact congrFun ha i
    | inr i =>
      have h : a₁ i + a₂ i = a i + a i := congrFun ha i
      simp only [extrude, Pi.add_apply, Sum.elim_inr]
      rw [add_add_add_comm, h, hd, add_add_add_comm]
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := S.half_cost (Sum.elim A A) r₁ r₂ (extrude a₁ d₁) (extrude a₂ d₂)
  rw [halved hr, halved he] at h
  have eq (p : EReal) : (↑(1 / 2 : ℝ) : EReal) * p + (↑(1 / 2 : ℝ) : EReal) * p = p := by
    rw [← EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr hh) (EReal.coe_nonneg.mpr hh),
      ← EReal.coe_add]
    norm_num
  have h' := add_le_add h h
  rw [add_add_add_comm, eq, eq] at h'
  exact h'
private lemma E_bound {d : Pair} (hd : d.b < 0) :
    S.E r a A d + S.E r a A d ≤
      S.cost (r + r) (a + a) A + (↑(S.H Y d + S.H Y d) : EReal) := by
  rw [← S.H_double hd]
  apply (S.E_midpoint r a A d (r + r) 0 (a + a) 0 0 (d + d)
    (add_zero _) (add_zero _) (zero_add _)).trans
  rw [S.E_zero]
  exact add_le_add_right (S.E_collapsed A (add_neg hd hd)) _
private lemma cost_translate (d : Pair) :
    S.cost (fun y => r y + d) (fun i => a i + d) A = S.cost r a A :=
  S.law.model_translate ..
private lemma E_double (h : Full r a A) (d : Pair) :
    S.E r a A (d + d) + S.cost r a A = S.E r a A d + S.E r a A d := by
  apply le_antisymm
  ·
    have inc := S.increment (fun y => r y + d) (fun i => a i + d) A
      (fun i => a i + d + d) A (model r (extrude a d) (Sum.elim A A)) Signal.var 1
      (fun y => by
        obtain ⟨i, hi, hi'⟩ := h y
        rw [← lin_coord y Signal.var]
        exact model_taps_of_mem ⟨.inr i, congrArg (· + d) hi, hi'⟩)
      (fun i => model_taps_of_mem ⟨.inr i, rfl, rfl⟩)
    have e : Sum.elim (fun i => a i + d) (fun i => a i + d + d) =
        fun k => extrude a d k + d := by funext k; cases k <;> rfl
    rw [model_addTaps, e, S.cost_translate, S.cost_translate] at inc
    refine le_trans (add_le_add_left (S.cost_mono_reindex ?_) _) inc
    rintro (i | i)
    · exact ⟨.inl (.inl i), rfl, rfl⟩
    · exact ⟨.inr i, add_assoc _ _ _, rfl⟩
  · rw [← S.E_zero r a A]
    exact S.E_midpoint r a A d r r a a (d + d) 0 rfl rfl (add_zero _)
private lemma bounded_doubles {α : Type} (f : α → ℝ) (b c : ℝ)
    (h : ∀ x, b ≤ f x ∧ f x ≤ c ∧ ∃ y, f y = f x + f x)
    (x : α) : f x = 0 := by
  have hu : BddAbove (Set.range f) := ⟨c, by rintro _ ⟨i, rfl⟩; exact (h i).2.1⟩
  have hl : BddBelow (Set.range f) := ⟨b, by rintro _ ⟨i, rfl⟩; exact (h i).1⟩
  have : Nonempty α := ⟨x⟩
  have hu' : ⨆ i, f i ≤ (⨆ i, f i) / 2 := by
    apply ciSup_le
    intro i
    obtain ⟨j, hj⟩ := (h i).2.2
    linarith [le_ciSup hu j]
  have hl' : (⨅ i, f i) / 2 ≤ ⨅ i, f i := by
    apply le_ciInf
    intro i
    obtain ⟨j, hj⟩ := (h i).2.2
    linarith [ciInf_le hl j]
  linarith [le_ciSup hu x, ciInf_le hl x]
lemma cost_extrude (hreg : Regular r a A) (h : Full r a A)
    {d : Pair} (hd : d.b < 0) :
    S.cost r (extrude a d) (Sum.elim A A) =
      S.cost r a A +
        (↑(Fintype.card Y * ∫ p, (d p)⁺ ∂bose S.t) : EReal) := by
  obtain ⟨b, hb⟩ := S.exists_cost hreg
  have hreg' : Regular (r + r) (a + a) A := by
    intro i y hy
    rcases hreg i y hy with he | hlt
    · left
      simp [he]
    · exact .inr (add_lt_add hlt hlt)
  obtain ⟨c, hc⟩ := S.exists_cost hreg'
  choose f hf using fun x : {x : Pair // x.b < 0} =>
    show ∃ v : ℝ, S.E r a A x = v from S.exists_cost (hreg.extrude x.prop)
  change S.E r a A d = _ + (↑(S.H Y d) : EReal)
  rw [hb, ← EReal.coe_add, hf ⟨d, hd⟩, EReal.coe_eq_coe_iff, ← sub_eq_zero]
  refine bounded_doubles (fun x => f x - (b + S.H Y x)) (-b) (c / 2 - b) ?_ ⟨d, hd⟩
  intro x
  refine ⟨?_, ?_, ?_⟩
  · have lo := S.H_le r a A h x.prop
    rw [hf x, EReal.coe_le_coe_iff] at lo
    linarith
  · have hi := S.E_bound r a A x.prop
    rw [hf x, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
    linarith
  · let y : {y : Pair // y.b < 0} := ⟨x.val + x.val, add_neg x.prop x.prop⟩
    refine ⟨y, ?_⟩
    have he := S.E_double r a A h x
    change S.E r a A y + _ = _ at he
    rw [hf y, hb, hf x, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at he
    have he' : S.H Y y = S.H Y x + S.H Y x := S.H_double x.prop
    linarith
end
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofBox ===
section
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
variable {R K L X Y I J : Type} [CommRing R] [Field K]
def box : List Pair → Set Pair
  | [] => {0}
  | d :: l => box l ∪ (· + d) '' box l
instance box_finite (l : List Pair) : Finite (box l) := by
  change Set.Finite (box l)
  induction l with
  | nil => exact Set.finite_singleton _
  | cons _ _ ih => exact ih.union (ih.image _)
lemma box_cons_left {l : List Pair} {x : Pair} (hx : x ∈ box l) (d : Pair) :
    x ∈ box (d :: l) := by rw [box]; exact .inl hx
lemma box_cons_right {l : List Pair} {x : Pair} (hx : x ∈ box l) (d : Pair) :
    x + d ∈ box (d :: l) := by rw [box]; exact .inr ⟨_, hx, rfl⟩
lemma zero_box (l : List Pair) : 0 ∈ box l := by
  induction l with
  | nil => simp [box]
  | cons _ _ ih => exact box_cons_left ih _
instance box_nonempty (l : List Pair) : Nonempty (box l) :=
  ⟨⟨0, zero_box l⟩⟩
lemma Below.add {a b c d : Pair} (h : Below a b) (h' : Below c d) :
    Below (a + c) (b + d) := by
  rcases h with rfl | h
  · rcases h' with rfl | h'
    · exact .refl _
    · exact .inr (add_lt_add_right h' _)
  · exact .inr (add_lt_add_of_lt_of_le h h'.le)
lemma box_below {l : List Pair} (hl : ∀ d ∈ l, d.b < 0)
    {x : Pair} (hx : x ∈ box l) : Below x 0 := by
  induction l generalizing x with
  | nil => exact .inl (by simpa [box] using hx)
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    rw [box] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact ih hl.2 hx
    · simpa using (ih hl.2 hy).add (show Below d 0 from .inr hl.1)
lemma box_le {l : List Pair} {x : Pair} (hx : x ∈ box l) (p : Plane) :
    x p ≤ hinges l p := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = 0 := by simpa [box] using hx
    simp
  | cons d l ih =>
    rw [hinges_cons, PL.add_apply, add_comm]
    change _ ≤ _ + (d p)⁺
    rw [box] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact (ih hx).trans (le_add_of_nonneg_right (posPart_nonneg _))
    · rw [Pair.add_apply]
      exact add_le_add (ih hy) (le_max_left ..)
lemma box_greedy (l : List Pair) (p : Plane) :
    ∃ x ∈ box l, x p = hinges l p ∧
      ∀ d ∈ l, x + (if d p ≤ 0 then d else -d) ∈ box l := by
  induction l with
  | nil => exact ⟨0, zero_box _, by simp, by simp⟩
  | cons d l ih =>
    obtain ⟨x, hx, he, ht⟩ := ih
    have eq : hinges (d :: l) p = x p + max (d p) 0 := by
      rw [hinges_cons, PL.add_apply, he, add_comm]
      rfl
    by_cases hd : d p ≤ 0
    · refine ⟨x, box_cons_left hx _, by rw [eq, max_eq_right hd, add_zero], ?_⟩
      rw [List.forall_mem_cons, if_pos hd]
      exact ⟨box_cons_right hx _, fun e h => box_cons_left (ht e h) _⟩
    · refine ⟨x + d, box_cons_right hx _, ?_, ?_⟩
      · rw [Pair.add_apply, eq, max_eq_left (le_of_not_ge hd)]
      · rw [List.forall_mem_cons, if_neg hd, add_neg_cancel_right]
        refine ⟨box_cons_left hx _, fun e h => ?_⟩
        rw [add_right_comm]
        exact box_cons_right (ht e h) _
def boxed (a : I → Pair) (l : List Pair) : I × box l → Pair :=
  fun ix => a ix.1 + ix.2
lemma Below.boxed {a b : Pair} (h : Below a b) {l : List Pair}
    (hl : ∀ d ∈ l, d.b < 0) (x : box l) : Below (a + x) b := by
  simpa using h.add (box_below hl x.prop)
lemma Regular.boxed {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Regular r a A) {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    Regular r (boxed a l) (fun ix => A ix.1) :=
  fun ix y hy => (h ix.1 y hy).boxed hl ix.2
lemma Full.boxed {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Full r a A) (l : List Pair) :
    Full r (boxed a l) (fun ix => A ix.1) := by
  intro y
  obtain ⟨i, hi, hi'⟩ := h y
  exact ⟨(i, ⟨0, zero_box l⟩), (add_zero _).trans hi, hi'⟩
namespace Setup
variable [Fintype Y] [Finite I] (S : Setup R K)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
private lemma box_step (l : List Pair) (d : Pair) :
    S.cost r (boxed a (d :: l)) (fun ix => A ix.1) =
      S.cost r (extrude (boxed a l) d)
        (Sum.elim (fun ix => A ix.1) (fun ix => A ix.1)) := by
  apply le_antisymm <;> apply S.cost_mono_reindex
  · rintro ⟨i, x, hx⟩
    have hx' := hx
    rw [box] at hx'
    rcases hx' with hn | ⟨y, hy, rfl⟩
    · exact ⟨.inl (i, ⟨x, hn⟩), rfl, rfl⟩
    · exact ⟨.inr (i, ⟨y, hy⟩), add_assoc _ _ _, rfl⟩
  · rintro (⟨i, x, hx⟩ | ⟨i, x, hx⟩)
    · exact ⟨(i, ⟨_, box_cons_left hx _⟩), rfl, rfl⟩
    · exact ⟨(i, ⟨_, box_cons_right hx _⟩), (add_assoc _ _ _).symm, rfl⟩
lemma cost_boxed (hreg : Regular r a A) (h : Full r a A)
    {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    S.cost r (boxed a l) (fun ix => A ix.1) =
      S.cost r a A + (↑(Fintype.card Y * ∫ p, hinges l p ∂bose S.t) : EReal) := by
  induction l with
  | nil =>
    simp only [hinges_nil, PL.zero_apply, integral_zero, mul_zero, EReal.coe_zero, add_zero]
    apply le_antisymm <;> apply S.cost_mono_reindex
    · rintro ⟨i, x, hx⟩
      obtain rfl : x = 0 := by simpa [box] using hx
      exact ⟨i, (add_zero _).symm, rfl⟩
    · exact fun i => ⟨(i, ⟨0, zero_box _⟩), add_zero _, rfl⟩
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    have eq : (fun p => hinges (d :: l) p) = fun p => hinges l p + (d p)⁺ :=
      funext fun p => by rw [hinges_cons, PL.add_apply, add_comm]; rfl
    rw [box_step, cost_extrude _ _ _ _ (hreg.boxed hl.2) (h.boxed l) hl.1,
      ih hl.2, eq, integral_add (integrable_hinges hl.2 S.t) (integrable_pair_bose S.t hl.1),
      mul_add, EReal.coe_add, add_assoc]
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofScalar ===
section
noncomputable section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
variable {R K L X Y I J : Type} [CommRing R] [Field K]
open Filter
open scoped Topology
variable [Finite I] [Nonempty I] [Finite J] [Nonempty J]
def env (a : I → Pair) : PL := finSup (fun i => (a i).pl)
lemma le_env (a : I → Pair) (i : I) : (a i).pl ≤ env a :=
  le_finSup (fun i => (a i).pl) i
lemma env_le {a : I → Pair} {p : Plane} {b : ℝ} (h : ∀ i, a i p ≤ b) :
    env a p ≤ b := by
  rw [env, PL.finSup_apply]
  exact finSup_le h
lemma env_const (c : Pair) : env (fun _ : I => c) = c.pl := by
  simp [env]
lemma env_join (a : I → Pair) (b : J → Pair) :
    env (Sum.elim a b) = env a ⊔ env b := by
  apply le_antisymm
  · refine finSup_le ?_
    rintro (i | j)
    · exact (le_env a i).trans le_sup_left
    · exact (le_env b j).trans le_sup_right
  · refine sup_le (finSup_le ?_) (finSup_le ?_)
    · exact fun i => le_env (Sum.elim a b) (.inl i)
    · exact fun j => le_env (Sum.elim a b) (.inr j)
lemma env_boxed (a : I → Pair) (l : List Pair) :
    env (boxed a l) = env a + hinges l := by
  apply PL.ext; intro p
  rw [PL.add_apply]
  apply le_antisymm
  · refine env_le ?_
    rintro ⟨i, x, hx⟩
    rw [boxed, Pair.add_apply]
    exact add_le_add (le_env a i p) (box_le hx p)
  · obtain ⟨x, hx, he, _⟩ := box_greedy l p
    refine le_sub_iff_add_le.mp (env_le fun i => le_sub_iff_add_le.mpr ?_)
    have h := le_env (boxed a l) (i, ⟨x, hx⟩) p
    simpa only [boxed, Pair.pl_apply, Pair.add_apply, he] using h
structure TopTap (a : I → Pair) (c : Pair) : Prop where
  mem : ∃ i, a i = c
  below : ∀ i, Below (a i) c
namespace TopTap
variable {a : I → Pair} {c : Pair}
omit [Finite I] [Nonempty I] [Finite J] [Nonempty J] in
lemma join (h : TopTap a c) {b : J → Pair} (hb : ∀ j, Below (b j) c) :
    TopTap (Sum.elim a b) c where
  mem := by
    obtain ⟨i, hi⟩ := h.mem
    exact ⟨.inl i, hi⟩
  below := Sum.rec h.below hb
lemma near (h : TopTap a c) : ∀ᶠ p in 𝓝 0, (env a - c.pl) p = 0 := by
  have hall : ∀ᶠ p in 𝓝 0, ∀ i, (a i).pl p ≤ c.pl p := by
    refine eventually_all.mpr fun i => ?_
    rcases h.below i with e | hlt
    · simp [e]
    · exact (PL.eventually_lt (f := (a i).pl) (g := c.pl)
        (by simpa using hlt)).mono fun _ hp => hp.le
  obtain ⟨i, rfl⟩ := h.mem
  exact hall.mono fun p hp => sub_eq_zero.mpr (le_antisymm (env_le hp) (le_env a i p))
lemma integrable (h : TopTap a c) (t : ℝ) :
    Integrable (fun p => env a p - c p) (bose t) :=
  PL.integrable_bose _ h.near t
end TopTap
namespace Setup
variable (S : Setup R K)
omit [Nonempty I] in
lemma scalar_boxed {a : I → Pair} {c : Pair} (h : TopTap a c)
    {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    S.scalar c (boxed a l) =
      S.scalar c a + (↑(∫ p, hinges l p ∂bose S.t) : EReal) := by
  obtain ⟨i, hi⟩ := h.mem
  have hf : Full (fun _ : Unit => c) a (fun _ _ => (1 : R)) :=
    fun _ => ⟨i, hi, coord_unit.symm⟩
  simpa [scalar] using S.cost_boxed _ _ _ (fun i _ _ => h.below i) hf hl
lemma scalar_mono (c : Pair) {a : I → Pair} {b : J → Pair} (h : env a ≤ env b) :
    S.scalar c a ≤ S.scalar c b := by
  refine S.cost_mono fun i => ?_
  let M := model (fun _ : Unit => c) b (fun _ _ => (1 : R))
  have hm : M.Tapped (Signal.lin (fun _ => 1) Signal.var) (env b) :=
    Tapped.finSup fun j => (model_taps _ _ _ j).tapped
  exact hm.2 _ ((le_env a i).trans h)
lemma scalar_eq {a : I → Pair} {c : Pair} (h : TopTap a c) :
    S.scalar c a = (↑(∫ p, env a p - c p ∂bose S.t) : EReal) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, S.scalar c a = v :=
    S.exists_cost fun i _ _ => h.below i
  rw [hv, EReal.coe_eq_coe_iff]
  refine eq_integral_bose S.ht _ h.near v fun l l' hl hl' => ?_
  let b := fun _ : Unit => c
  have hb : TopTap b c := ⟨⟨(), rfl⟩, fun _ => .refl _⟩
  have e₁ : S.scalar c (boxed a l) = (↑(v + ∫ p, hinges l p ∂bose S.t) : EReal) := by
    rw [S.scalar_boxed h hl, hv, EReal.coe_add]
  have e₂ : S.scalar c (boxed b l') = (↑(∫ p, hinges l' p ∂bose S.t) : EReal) := by
    rw [S.scalar_boxed hb hl', S.scalar_base c b (fun _ => rfl), zero_add]
  constructor <;> intro hh
  · rw [← EReal.coe_le_coe_iff, ← e₁, ← e₂]
    apply S.scalar_mono
    rw [env_boxed, env_boxed, env_const]
    rwa [sub_add_eq_add_sub, sub_le_iff_le_add'] at hh
  · rw [← EReal.coe_le_coe_iff, ← e₁, ← e₂]
    apply S.scalar_mono
    rw [env_boxed, env_boxed, env_const]
    rwa [sub_add_eq_add_sub, le_sub_iff_add_le'] at hh
lemma le_add_excess [Finite L] [Finite X]
    (T : Bose R L X) (z : Signal R L X) (w : BoseWeight K L X)
    {a : I → Pair} {c : Pair} (b : J → Pair)
    (h : TopTap a c) (hb : ∀ j, Below (b j) c)
    (ha : ∀ i, T.Taps z (a i)) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - env a p)⁺ ∂bose S.t) : EReal) := by
  have hc : T.Taps z c := by
    obtain ⟨i, rfl⟩ := h.mem
    exact ha i
  have hi := S.scalar_increment c a b T z w hc ha
  rw [S.scalar_eq h, S.scalar_eq (h.join hb)] at hi
  have he : (fun p => (env b p - env a p)⁺) =
      (fun p => (env (Sum.elim a b) p - c p) - (env a p - c p)) := by
    funext p
    rw [env_join, PL.sup_apply, sub_sub_sub_cancel_right, ← max_sub_sub_right,
      sub_self, max_comm]
    rfl
  rw [he, integral_sub ((h.join hb).integrable _) (h.integrable _), EReal.coe_sub,
    ← add_sub_assoc, EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact hi
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofInsertion ===
section
section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
variable {R K L X Y I J D : Type} [CommRing R] [Field K]
  [Fintype Y] [Finite I] [Finite J] [Nonempty J] [Finite D] [Nonempty D]
  (S : Setup R K) {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
  (hreg : Regular r a A) (hf : Full r a A)
  (B : Y → R) {b : J → Pair} (hb : Regular r b (fun _ => B))
  {g : PL} (h0 : env b 0 < g 0)
  {l : List Pair} (hl : ∀ d ∈ l, d.b < 0)
  {v : D → Pair} {c : Pair} (hv : TopTap v c)
  (he : g + hinges l ≤ env v)
  (htap : ∀ i, (model r (boxed a l) (fun ix => A ix.1)).Taps
    (Signal.lin B Signal.var) (v i))
include hreg hf hb h0 hl hv he htap
lemma cost_insertion :
    S.cost r (Sum.elim a b) (Sum.elim A (fun _ => B)) ≤
      S.cost r a A + (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  have hf' : Full r (Sum.elim a b) (Sum.elim A (fun _ => B)) := by
    intro y
    obtain ⟨i, hi, hi'⟩ := hf y
    exact ⟨.inl i, hi, hi'⟩
  rw [← (EReal.addLECancellable_coe
      (Fintype.card Y * ∫ p, hinges l p ∂bose S.t)).add_le_add_iff_right,
    add_right_comm (S.cost r a A),
    ← S.cost_boxed _ _ _ hreg hf hl, ← S.cost_boxed _ _ _ (hreg.join hb) hf' hl]
  have hb' (i) : Below (boxed b l i) c := by
    have h : env (boxed b l) 0 < env v 0 := by
      rw [env_boxed]
      exact (add_lt_add_left h0 (hinges l 0)).trans_le (he 0)
    have hi := (le_env (boxed b l) i 0).trans_lt h
    have hc := hv.near.self_of_nhds
    simp only [PL.sub_apply, Pair.pl_apply, Pair.apply_zero, sub_eq_zero] at hi hc
    exact .inr (hi.trans_eq hc)
  have hs := S.le_add_excess _ _ 1 (boxed b l) hv hb' htap
  rw [model_addTaps _ _ _ _ (fun _ => B)] at hs
  refine le_trans ?_ (hs.trans ?_)
  ·
    apply S.cost_mono_reindex
    rintro ⟨(i | j), x⟩
    · exact ⟨.inl (i, x), rfl, rfl⟩
    · exact ⟨.inr (j, x), rfl, rfl⟩
  ·
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
    refine integral_mono_of_nonneg (.of_forall (fun _ => posPart_nonneg _))
      (PL.integrable_excess h0 S.t) (.of_forall fun p => ?_)
    simp only [env_boxed, PL.add_apply]
    refine max_le_max ?_ le_rfl
    exact (sub_le_sub_left (he p) _).trans_eq (add_sub_add_right_eq_sub _ _ _)
lemma insertion [Finite L] [Finite X] (T : Bose R L X)
    (z : Y → Signal R L X) (w : BoseWeight K L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    (T.addTaps b (fun _ => Signal.lin B z)).press S.P S.t w ≤
      T.press S.P S.t w + (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  have hc : AddLECancellable (S.cost r a A) := by
    obtain ⟨_, h⟩ := S.exists_cost hreg
    rw [h]
    exact EReal.addLECancellable_coe _
  rw [← hc.add_le_add_iff_right, add_right_comm (T.press S.P S.t w), add_assoc]
  exact (S.increment r a A b (fun _ => B) T z w hr ha).trans
    (add_le_add_right (S.cost_insertion hreg hf B hb h0 hl hv he htap) _)
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofPath ===
section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
variable {R K L X Y I J : Type} [CommRing R] [Field K]
private lemma differences [Finite Y] (r : Y → Pair) :
    ∃ l : List Pair, (∀ d ∈ l, d.b < 0) ∧
      ∀ y z, (r y).b < (r z).b → r y - r z ∈ l := by
  classical
  let := Fintype.ofFinite Y
  let f (i : Y × Y) := r i.1 - r i.2
  refine ⟨((Finset.univ.image f).filter (·.b < 0)).toList, ?_, ?_⟩
  · simp only [Finset.mem_toList, Finset.mem_filter]
    exact fun _ h => h.2
  · intro y z h
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_image, Pair.sub_b]
    exact ⟨⟨(y, z), Finset.mem_univ _, rfl⟩, sub_neg.mpr h⟩
private lemma mem_box {d : Pair} {l : List Pair} (h : d ∈ l) : d ∈ box l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with e | h
    · simpa [e] using box_cons_right (zero_box l) a
    · exact box_cons_left (ih h) _
private lemma below_of_le (r : Y → Pair) (hinj : Function.Injective (fun y => (r y).b))
    {x y} (h : (r x).b ≤ (r y).b) : Below (r x) (r y) :=
  h.eq_or_lt.imp (fun e => congrArg r (hinj e)) id
private lemma common_at (r : Y → Pair) (hinj : Function.Injective (fun y => (r y).b))
    {l : List Pair} (hd : ∀ y z, (r y).b < (r z).b → r y - r z ∈ l)
    {s : Finset Y} (hs : s.Nonempty) (p : Plane) :
    ∃ y ∈ s, ∃ x ∈ box l, x p = hinges l p ∧
      ∀ z ∈ s, r y + x - r z ∈ box l := by
  obtain ⟨y, hy, hmin⟩ := s.exists_min_image (fun y => toLex (r y p, (r y).b)) hs
  obtain ⟨x, hx, he, ht⟩ := box_greedy l p
  refine ⟨y, hy, x, hx, he, fun z hz => ?_⟩
  obtain ⟨hv, htie⟩ := Prod.Lex.toLex_le_toLex'.mp (hmin z hz)
  rw [add_comm, add_sub_assoc]
  rcases lt_trichotomy (r y).b (r z).b with h | h | h
  · have h' := ht _ (hd y z h)
    rw [Pair.sub_apply, if_pos (sub_nonpos.mpr hv)] at h'
    exact h'
  · obtain rfl := hinj h
    simpa
  · have h' := ht _ (hd z y h)
    have hpos : 0 < r z p - r y p :=
      sub_pos.mpr (hv.lt_of_ne (fun e => h.not_ge (htie e)))
    rw [Pair.sub_apply, if_neg hpos.not_ge, neg_sub] at h'
    exact h'
private lemma common_taps [Finite Y] (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    {s : I → Finset Y} {g : PL}
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p)
    (d : I → Y) (hmem : ∀ i, d i ∈ s i)
    (hmin : ∀ i, ∀ y ∈ s i, (r (d i)).b ≤ (r y).b)
    (i₀ : I) (hmax : ∀ i, (r (d i)).b ≤ (r (d i₀)).b) :
    ∃ (l : List Pair) (_ : ∀ a ∈ l, a.b < 0)
      (D : Type) (_ : Finite D) (_ : Nonempty D) (v : D → Pair),
      TopTap v (r (d i₀)) ∧ g + hinges l ≤ env v ∧
      ∀ k, ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := by
  obtain ⟨l, hl, hd⟩ := differences r
  let D := {yx : Y × box l // ∃ i, ∀ y ∈ s i, r yx.1 + yx.2 - r y ∈ box l}
  let v (k : D) := r k.val.1 + k.val.2
  have hv (k) : ∃ i, ∀ y ∈ s i, v k - r y ∈ box l := k.prop
  have hc (y) (hy : y ∈ s i₀) : r (d i₀) + 0 - r y ∈ box l := by
    rw [add_zero]
    rcases below_of_le r hinj (hmin i₀ y hy) with e | h
    · rw [e, sub_self]
      exact zero_box l
    · exact mem_box (hd _ _ h)
  let k₀ : D := ⟨(d i₀, ⟨0, zero_box l⟩), i₀, hc⟩
  have : Nonempty D := ⟨k₀⟩
  refine ⟨l, hl, D, inferInstance, inferInstance, v, ⟨⟨k₀, add_zero _⟩, ?_⟩, ?_, hv⟩
  · intro k
    obtain ⟨i, hi⟩ := hv k
    simpa using (box_below hl (hi _ (hmem i))).add (below_of_le r hinj (hmax i))
  · intro p
    obtain ⟨i, hi⟩ := hg p
    obtain ⟨y, hy, x, hx, he, hall⟩ := common_at r hinj hd ⟨_, hmem i⟩ p
    apply le_trans _ (le_env v ⟨(y, ⟨x, hx⟩), i, hall⟩ p)
    change _ ≤ (r y + x) p
    rw [Pair.add_apply, he]
    exact add_le_add_left (hi y hy) _
private noncomputable def coeff (s : Finset Y) : Y → R := by
  classical
  exact fun y => if y ∈ s then 1 else 0
private lemma coeff_out {s : Finset Y} {y : Y} (hy : y ∉ s) : coeff (R := R) s y = 0 :=
  if_neg hy
section
variable [Fintype Y]
private lemma lin_coeff (s : Finset Y) (x : Y → Signal R L X) :
    Signal.lin (coeff s) x = ∑ y ∈ s, x y := by
  classical
  simp [Signal.lin, coeff, ite_smul]
private lemma lin_sub (A B : Y → R) (x : Y → Signal R L X) :
    Signal.lin (A - B) x = Signal.lin A x - Signal.lin B x := by
  simp [Signal.lin, sub_smul, Finset.sum_sub_distrib]
end
lemma Setup.path_bound [Finite L] [Finite X] [Finite Y] [Finite I] [Finite J] [Nonempty J]
    (S : Setup R K) (T : Bose R L X)
    (w : BoseWeight K L X) (b : J → Pair) {z : Signal R L X} {g : PL}
    (h0 : env b 0 < g 0)
    (x : Y → Signal R L X) (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    (hx : ∀ y, T.Taps (x y) (r y))
    (s : I → Finset Y) (hs : ∀ i, (s i).Nonempty)
    (hz : ∀ i, ∑ y ∈ s i, x y = z)
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  let := Fintype.ofFinite Y
  obtain ⟨ig, hig⟩ := hg 0
  have : Nonempty I := ⟨ig⟩
  choose d hmem hmin using fun i =>
    (s i).exists_min_image (fun y => (r y).b) (hs i)
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i => (r (d i)).b)
  let B := coeff (R := R) (s i₀)
  let A := Sum.elim coord (fun i => B - coeff (s i))
  let a := Sum.elim r (fun i => r (d i))
  have hf : Full r a A := fun y => ⟨.inl y, rfl, rfl⟩
  have hreg : Regular r a A := by
    rintro (y | i) u hu
    · obtain rfl : u = y := of_not_not fun h => hu (coord_ne h)
      exact .refl _
    · apply below_of_le r hinj
      by_cases h : u ∈ s i
      · exact hmin i u h
      · have hm : u ∈ s i₀ := by
          by_contra hn
          exact hu (show coeff (s i₀) u - coeff (s i) u = (0 : R) by
            rw [coeff_out hn, coeff_out h, sub_zero])
        exact (hmax i).trans (hmin i₀ u hm)
  have hb : Regular r b (fun _ => B) := by
    intro j y hy
    have hm : y ∈ s i₀ := of_not_not fun h => hy (coeff_out h)
    have hj : (b j).b ≤ env b 0 := by simpa using le_env b j 0
    have hc : g 0 ≤ (r (d ig)).b := by simpa using hig _ (hmem ig)
    exact .inr ((hj.trans_lt h0).trans_le ((hc.trans (hmax ig)).trans (hmin i₀ y hm)))
  have hB : Signal.lin B x = z := (lin_coeff _ _).trans (hz _)
  have ha : ∀ j, T.Taps (Signal.lin (A j) x) (a j) := by
    rintro (y | i)
    · simpa [a, A] using hx y
    · simp only [A, Sum.elim_inr, lin_sub, hB, lin_coeff, hz, sub_self]
      exact .zero _
  obtain ⟨l, hl, D, _, _, v, hv, he, hall⟩ :=
    common_taps r hinj hg d hmem hmin i₀ hmax
  rw [← hB]
  refine S.insertion hreg hf B hb h0 hl hv he ?_ T x w hx ha
  let M := model r (boxed a l) (fun ix => A ix.1)
  intro k
  obtain ⟨i, hi⟩ := hall k
  have hp : M.Taps (Signal.lin (coeff (s i)) Signal.var) (v k) := by
    rw [lin_coeff]
    refine Taps.sum fun y hy => ?_
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨(.inl y, ⟨_, hi y hy⟩), add_sub_cancel _ _, rfl⟩
  have hr : M.Taps (Signal.lin (B - coeff (s i)) Signal.var) (v k) :=
    model_taps_of_mem ⟨(.inr i, ⟨_, hi _ (hmem i)⟩), add_sub_cancel _ _, rfl⟩
  simpa only [lin_sub, sub_add_cancel, M] using hr.add hp
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofTap ===
section
open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory Filter
open scoped Topology
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
variable {R K L X J : Type} [CommRing R] [Field K]
private lemma pool {T : Bose R L X} {z : Signal R L X} {g : PL} (h : T.Read z g) :
    ∃ (Y : Type) (_ : Finite Y) (x : Y → Signal R L X) (r : Y → Pair),
      (∀ y, T.Taps (x y) (r y)) ∧
      ∀ p, ∃ s : Finset Y, s.Nonempty ∧ (∑ y ∈ s, x y) = z ∧ ∀ y ∈ s, g p ≤ r y p := by
  induction h with
  | @tap z a ha =>
    exact ⟨Unit, inferInstance, fun _ => z, fun _ => a, fun _ => ha,
      fun _ => ⟨{()}, Finset.singleton_nonempty _, Finset.sum_singleton _ _, fun _ _ => le_rfl⟩⟩
  | add _ _ ih ih' =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    obtain ⟨Y', _, x', r', hx', h'⟩ := ih'
    refine ⟨Y ⊕ Y', inferInstance, Sum.elim x x', Sum.elim r r', Sum.rec hx hx', fun p => ?_⟩
    obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h p
    obtain ⟨s', _, hz', hg'⟩ := h' p
    refine ⟨s.disjSum s', ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩,
      by simp [Finset.sum_disjSum, hz, hz'], ?_⟩
    rintro (u | u) hu
    · exact (min_le_left ..).trans (hg u (Finset.inl_mem_disjSum.mp hu))
    · exact (min_le_right ..).trans (hg' u (Finset.inr_mem_disjSum.mp hu))
  | @sup z g g' _ _ ih ih' =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    obtain ⟨Y', _, x', r', hx', h'⟩ := ih'
    refine ⟨Y ⊕ Y', inferInstance, Sum.elim x x', Sum.elim r r', Sum.rec hx hx', fun p => ?_⟩
    rcases le_total (g' p) (g p) with le | le
    · obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h p
      refine ⟨s.disjSum ∅, ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩, ?_, ?_⟩
      · rw [Finset.sum_disjSum, Finset.sum_empty, add_zero]
        exact hz
      · simpa [Sum.forall, max_eq_left le] using hg
    · obtain ⟨s, ⟨y, hy⟩, hz, hg⟩ := h' p
      refine ⟨Finset.disjSum ∅ s, ⟨.inr y, Finset.inr_mem_disjSum.mpr hy⟩, ?_, ?_⟩
      · rw [Finset.sum_disjSum, Finset.sum_empty, zero_add]
        exact hz
      · simpa [Sum.forall, max_eq_right le] using hg
  | mono _ hle ih =>
    obtain ⟨Y, _, x, r, hx, h⟩ := ih
    refine ⟨Y, inferInstance, x, r, hx, fun p => ?_⟩
    obtain ⟨s, hs, hz, hg⟩ := h p
    exact ⟨s, hs, hz, fun y hy => (hle p).trans (hg y hy)⟩
private lemma tendsto_excess (a : EReal) {f g : PL} (h : f 0 < g 0) (t : ℝ) :
    Tendsto (fun ε => a + (↑(∫ p, (f p - (g p - ε))⁺ ∂bose t) : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (a + (↑(∫ p, (f p - g p)⁺ ∂bose t) : EReal))) := by
  obtain ⟨δ, hδ, hd⟩ := exists_between (sub_pos.mpr h)
  have hi (ε : ℝ) (hε : ε ≤ δ) : Integrable (fun p => (f p - (g p - ε))⁺) (bose t) :=
    PL.integrable_excess (f := f) (g := g - PL.const ε)
      (show f 0 < g 0 - ε by linarith) t
  have ht : Tendsto (fun ε => ∫ p, (f p - (g p - ε))⁺ ∂bose t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, (f p - g p)⁺ ∂bose t)) := by
    have he0 : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have he : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ δ :=
      he0.eventually (ge_mem_nhds hδ)
    refine tendsto_integral_filter_of_dominated_convergence _
      (he.mono fun ε hε => (hi ε hε).aestronglyMeasurable) ?_ (hi δ le_rfl) ?_
    · refine he.mono fun ε hε => .of_forall fun p => ?_
      rw [Real.norm_of_nonneg (posPart_nonneg _)]
      exact max_le_max (sub_le_sub le_rfl (sub_le_sub le_rfl hε)) le_rfl
    · refine .of_forall fun p => ?_
      have hx : Tendsto (fun ε => g p - ε) (𝓝[>] (0 : ℝ)) (𝓝 (g p)) := by
        simpa using (he0.const_sub (g p))
      exact (tendsto_const_nhds.sub hx).max tendsto_const_nhds
  exact (EReal.continuousAt_add (p := (a, (↑(∫ p, (f p - g p)⁺ ∂bose t) : EReal)))
    (by simp) (by simp)).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr ht))
lemma taps [Finite L] [Finite X] [Finite J] [Nonempty J]
    (S : Setup R K) (T : Bose R L X)
    (w : BoseWeight K L X) (b : J → Pair) {z : Signal R L X} {g : PL}
    (h : T.Read z g) (h0 : env b 0 < g 0) :
    (T.addTaps b (fun _ => z)).press S.P S.t w ≤ T.press S.P S.t w +
      (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  obtain ⟨Y, _, x, r, hx, hg⟩ := pool h
  let I := {s : Finset Y // s.Nonempty ∧ (∑ y ∈ s, x y) = z}
  apply ge_of_tendsto (tendsto_excess _ h0 S.t)
  have hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < g 0 - env b 0 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr h0))
  filter_upwards [self_mem_nhdsWithin, hd] with ε (hε : 0 < ε) hsmall
  obtain ⟨r', hinj, hr⟩ := Pair.exists_b_injective_approx r hε
  refine S.path_bound T w b (g := g - PL.const ε) (show env b 0 < g 0 - ε by linarith)
    x r' hinj ?_ (fun s : I => s.val) (fun s => s.prop.1) (fun s => s.prop.2) ?_
  · exact fun y => (hx y).tapped.2 _ (fun p => (hr y p).2.le)
  · intro p
    obtain ⟨s, hs, hz, hlo⟩ := hg p
    exact ⟨⟨s, hs, hz⟩, fun y hy => (sub_le_sub (hlo y hy) le_rfl).trans (hr y p).1.le⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Proof ===
section
noncomputable section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Bose
namespace BoseInsertion.Setup
variable {R K L X : Type} [CommRing R] [Field K] [Finite L] [Finite X]
  (S : Setup R K) (M : Mask)
def side (p : Plane) : ℝ :=
  ∑ y, (M.sideProfile y p - M.row y p)
lemma topTap (y : M.Y) : TopTap (M.sideFacet y) (M.row y) :=
  ⟨⟨none, rfl⟩, fun
    | none => .refl _
    | some j => .inr (M.side_lt y j)⟩
lemma integrable_side (t : ℝ) : Integrable (side M) (bose t) :=
  integrable_finsetSum _ (fun y _ => (topTap M y).integrable t)
def facets (j : Σ y, Option (M.J y)) : Pair :=
  M.sideFacet j.1 j.2
lemma side_formula :
    (model M.row (facets M) (fun j => coord j.1)).press S.P S.t =
      (↑(∫ p, side M p ∂bose S.t) : EReal) := by
  unfold facets
  rw [← cost, S.diagonal]
  simp_rw [S.scalar_eq (topTap M _)]
  unfold side
  rw [integral_finsetSum]
  case hf => exact fun y _ => (topTap M y).integrable S.t
  exact (map_sum (⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) _ _).symm
lemma excess (a b : ℝ) : (a - b)⁺ = a - (a ⊓ b) := by
  rw [posPart_def, sub_inf, sub_self, sup_comm]
lemma upper (T : Bose R L X) (w : BoseWeight K L X)
    {z : Signal R L X} {g : PL} (hz : T.Read z g) (h0 : M.profile 0 < g 0) :
    (T.mask M z).press S.P S.t (BoseWeight.rename Sum.inl w) ≤
      T.press S.P S.t w + (M.dummy S.t : EReal) +
      (↑(∫ p, (M.profile p - g p)⁺ ∂bose S.t) : EReal) := by
  let c (i : Option M.Y) := i.elim g M.sideProfile
  let r := finInf c
  have rh : M.headProfile 0 < r 0 := by
    rw [PL.finInf_apply, lt_finInf_iff]
    rintro (_ | y)
    · rw [← M.profile_zero]; exact h0
    · exact (M.headProfile_lt y).trans_eq (M.sideProfile_zero y).symm
  have hcharge :
      (∫ p, side M p ∂bose S.t) + (∫ p, (M.headProfile p - r p)⁺ ∂bose S.t) =
        M.dummy S.t + (∫ p, (M.profile p - g p)⁺ ∂bose S.t) := by
    have e : M.headProfile ⊓ r = M.profile ⊓ g := by
      apply eq_of_forall_le_iff
      intro f
      simp only [r, Mask.profile, le_inf_iff, le_finInf_iff, Option.forall]
      rw [and_assoc, and_comm (b := f ≤ g)]
      rfl
    rw [← integral_add (integrable_side M _) (PL.integrable_excess rh _), Mask.dummy,
      ← integral_add (M.integrable_dummyProfile _) (PL.integrable_excess h0 _)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun p => ?_
    dsimp only
    rw [M.dummyProfile_apply, excess, ← PL.inf_apply, e, PL.inf_apply, excess, side]
    abel
  let W := BoseWeight.rename (Sum.inl (β := M.Y)) w
  let U := (T.addRows M.row).addTaps (facets M) (fun j => Signal.var (.inr j.1))
  let x := M.share Sum.inr (Signal.rename Sum.inl z) none
  let V := U.addTaps M.head (fun _ => x)
  have hU : U.press S.P S.t W =
      T.press S.P S.t w + (↑(∫ p, side M p ∂bose S.t) : EReal) := by
    simpa only [S.side_formula, lin_coord] using
      S.law.press_addModel T M.row (facets M) (fun j => coord j.1) w
  have e : T.Embeds U Sum.inl := (T.embeds_addRows M.row).trans (embeds_addTaps ..)
  have e' : U.Embeds V id := embeds_addTaps ..
  have hs (y : M.Y) (i : Option (M.J y)) :
      U.Taps (Signal.var (.inr y)) (M.sideFacet y i) :=
    taps_addTaps (T.addRows M.row) (facets M) (fun j => Signal.var (.inr j.1)) ⟨y, i⟩
  have hr : U.Read x r := by
    have h : U.Read (∑ y : M.Y, Signal.var (.inr y)) r :=
      .sum fun y _ => .mono (.finSup fun i => .tap (hs y i)) (finInf_le c (.some y))
    exact ((e.read hz).sub h).mono (le_inf (finInf_le c none) le_rfl)
  have hv : (T.mask M z).Embeds V id := by
    rw [mask_embeds_iff Function.injective_id]
    refine ⟨e.trans e', ⟨fun _ => rfl, ?_⟩⟩
    rintro (i | ⟨y, i⟩)
    · exact taps_addTaps U M.head (fun _ => x) i
    · have h := e'.taps (hs y (.some i))
      rw [Signal.rename_id] at h
      exact h
  rw [add_assoc, ← EReal.coe_add, ← hcharge, EReal.coe_add, ← add_assoc, ← hU]
  exact (S.law.press_mono_id hv W).trans (S.taps U W M.head hr rh)
section Complete
variable (y : M.Y)
abbrev complete : Mask :=
  { M with
    J x := M.J x ⊕ { _i : M.I // x = y }
    finiteJ _ := inferInstance
    side x := Sum.elim (M.side x) (fun j => M.head j)
    side_lt x := Sum.rec (M.side_lt x) (fun j => M.head_lt j x) }
lemma le_complete (x : M.Y) :
    M.sideProfile x ≤ (complete M y).sideProfile x := by
  refine finSup_le ?_
  rintro (_ | j)
  · exact (complete M y).row_le x
  · exact (complete M y).side_le x (.inl j)
lemma complete_ne {x : M.Y} (h : x ≠ y) :
    (complete M y).sideProfile x = M.sideProfile x := by
  refine le_antisymm (finSup_le ?_) (le_complete M y x)
  rintro (_ | j | j)
  · exact M.row_le x
  · exact M.side_le x j
  · exact (h j.prop).elim
lemma complete_y :
    (complete M y).sideProfile y = M.sideProfile y ⊔ M.headProfile := by
  apply le_antisymm
  · refine finSup_le ?_
    rintro (_ | j | j)
    · exact le_sup_of_le_left (M.row_le y)
    · exact le_sup_of_le_left (M.side_le y j)
    · exact le_sup_of_le_right (M.head_le j)
  · exact sup_le (le_complete M y y) (finSup_le fun i =>
      (complete M y).side_le y (.inr ⟨i, rfl⟩))
lemma profile_eq :
    M.profile = M.sideProfile y ⊓ (complete M y).profile := by
  apply le_antisymm
  · refine le_inf (M.profile_le_side y) (le_finInf ?_)
    rintro (_ | x)
    · exact M.profile_le_head
    · exact (M.profile_le_side x).trans (le_complete M y x)
  · refine le_finInf ?_
    rintro (_ | x)
    · exact inf_le_of_right_le (complete M y).profile_le_head
    · rw [M.clause_some]
      by_cases h : x = y
      · subst x; exact inf_le_left
      rw [← complete_ne M y h]
      exact inf_le_of_right_le ((complete M y).profile_le_side x)
def reach : PL := M.sideProfile y ⊔ (complete M y).profile
lemma reach_zero : M.headProfile 0 < reach M y 0 :=
  ((M.headProfile_lt y).trans_eq (M.sideProfile_zero y).symm).trans_le le_sup_left
lemma charge (s H f : ℝ) (h : f ≤ H) :
    max s H - s - (f - min s f) = (H - max s f)⁺ := by
  rw [posPart_def]
  rw [show (0 : ℝ) = max s f - max s f by simp, max_sub_sub_right,
    max_left_comm, max_eq_left h]
  linear_combination max_add_min s f
lemma complete_side (p : Plane) :
    side (complete M y) p - side M p =
      max (M.sideProfile y p) (M.headProfile p) - M.sideProfile y p := by
  classical
  unfold side
  rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single y]
  · rw [complete_y, PL.sup_apply]
    exact sub_sub_sub_cancel_right ..
  · intro x hx
    rw [complete_ne M y hx]
    exact sub_self _
lemma complete_dummy (t : ℝ) :
    (complete M y).dummy t =
      M.dummy t + ∫ p, (M.headProfile p - reach M y p)⁺ ∂bose t := by
  unfold Mask.dummy
  rw [← integral_add (M.integrable_dummyProfile _) (PL.integrable_excess (reach_zero M y) _)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun p => ?_
  dsimp only
  rw [Mask.dummyProfile_apply, Mask.dummyProfile_apply, profile_eq M y, PL.inf_apply,
    reach, PL.sup_apply, ← charge _ (M.headProfile p) _ ((complete M y).profile_le_head p),
    ← complete_side]
  unfold side
  rw [show (complete M y).headProfile = M.headProfile from rfl]
  abel
variable {T : Bose R Unit M.Y}
lemma read_reach (h : M.Applied T id 0) :
    T.Read (Signal.var y) (reach M y) := by
  classical
  refine .sup (h.tappedShare (some y)).read ?_
  have e := M.sum_share (L := Unit) (R := R) id 0
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (some y), M.share_some, id_eq,
    add_eq_zero_iff_eq_neg] at e
  rw [e]
  refine Read.neg (.sum fun c _ => (h.tappedShare c).read.mono ?_)
  rcases c with ⟨_ | x, hx⟩
  · exact (complete M y).profile_le_head
  · exact ((complete M y).profile_le_side x).trans
      (complete_ne M y (fun he => hx (congrArg some he))).le
lemma applied_complete (h : M.Applied T id 0) :
    (complete M y).Applied (T.addTaps M.head fun _ => Signal.var y) id 0 := by
  have h' := h.rename (T.embeds_addTaps M.head fun _ => Signal.var y)
  rw [Function.id_comp, Signal.rename_id] at h'
  refine ⟨h.row, ?_⟩
  rintro (i | ⟨x, j | ⟨i, hx⟩⟩)
  · exact h'.head i
  · exact h'.side x j
  · change (T.addTaps M.head fun _ => Signal.var y).Taps (Signal.var x) (M.head i)
    rw [hx]
    exact taps_addTaps T M.head (fun _ => Signal.var y) i
end Complete
lemma dummy_le {T : Bose R Unit M.Y} (h : M.Applied T id 0) (l : List M.Y)
    (hl : ∀ y ∉ l, M.headProfile ≤ M.sideProfile y) :
    (M.dummy S.t : EReal) ≤ T.press S.P S.t := by
  induction he : l.length generalizing M with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp he
    have ep : M.profile = M.headProfile := by
      refine le_antisymm M.profile_le_head (le_finInf ?_)
      rintro (_ | y)
      · exact le_rfl
      · exact hl y (by simp)
    have ed : (fun p => M.dummyProfile p) = side M := by
      funext p
      simp [M.dummyProfile_apply, ep, side]
    rw [Mask.dummy, ed, ← S.side_formula]
    apply S.law.press_mono_one (f := id)
    rw [model_embeds_iff _ _ _ Function.injective_id]
    simp only [lin_coord]
    exact ⟨h.row, fun j => h.sideFacet j.1 j.2⟩
  | succ n ih =>
    obtain _ | ⟨y, l⟩ := l
    · simp at he
    have hl' : ∀ x ∉ l, M.headProfile ≤ (complete M y).sideProfile x := by
      intro x hx
      by_cases e : x = y
      · rw [e, complete_y]; exact le_sup_right
      exact (hl x (by simpa [e] using hx)).trans (le_complete M y x)
    have h₁ := ih (complete M y) (applied_complete M y h) l hl' (by simpa using he)
    rw [complete_dummy, EReal.coe_add] at h₁
    have h₂ := S.taps T 1 M.head (read_reach M y h) (reach_zero M y)
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp (h₁.trans h₂)
def coeff : M.Tap → M.Y → R :=
  Sum.elim (fun _ _ => -1) (fun p => coord p.1)
omit [Finite L] [Finite X] in
lemma mask_tapSig (j : M.Y → X) (z : Signal R L X) (i : M.Tap) :
    M.tapSig j z i =
      Signal.lin (coeff M i) (fun y => Signal.var (j y)) +
        Sum.elim (fun _ => z) (fun _ => 0) i := by
  cases i
  · simp [Mask.tapSig, coeff, Signal.lin, sub_eq_neg_add]
  · simp [Mask.tapSig, coeff]
lemma lower (T : Bose R L X) (w : BoseWeight K L X) (z : Signal R L X) :
    T.press S.P S.t w + (M.dummy S.t : EReal) ≤
      (T.mask M z).press S.P S.t (BoseWeight.rename Sum.inl w) := by
  let offset : M.Tap → Signal R L X := Sum.elim (fun _ => z) (fun _ => 0)
  have e : M.tapSig Sum.inr (Signal.rename Sum.inl z) =
      fun i => Signal.lin (coeff M i) (fun y => Signal.var (.inr y)) +
        Signal.rename Sum.inl (offset i) := by
    funext i
    rw [mask_tapSig]
    cases i <;> simp [offset]
  rw [mask, e]
  refine le_trans (add_le_add le_rfl ?_)
    (S.law.affine_lower T M.row M.tapLoc (coeff M) offset w)
  refine S.dummy_le M ⟨fun _ => rfl, fun i => ?_⟩ Finset.univ.toList (by simp)
  rw [mask_tapSig, show Sum.elim (fun _ => 0) (fun _ => 0) i =
    (0 : Signal R Unit M.Y) by cases i <;> rfl, add_zero]
  exact model_taps _ _ _ i
end BoseInsertion.Setup
open BoseInsertion
def maskSetup [Bose.Law] {R K : Type} [CommRing R] [Field K] (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) : Setup R K :=
  ⟨P, t, ht, Bose.Law.at_scale P ht⟩
theorem Mask.law_of_bose [Bose.Law] : Mask.Law where
  lower T P _ ht w M z := (maskSetup P ht).lower M T w z
  upper T P _ ht w M _ _ hz hg := (maskSetup P ht).upper M T w hz hg
  tap T P _ ht w a _ _ hz ha := by
    have h := (maskSetup P ht).taps T w (fun _ : Unit => a) hz (by simpa [env_const] using ha)
    rw [env_const] at h
    exact h
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Transform ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
theorem Word.prod_finsum {D K : Type*} [AddCommMonoid D] [Field K] {N : ℕ}
    (u : Fin N → D → K) (hu : ∀ i, (Function.support (u i)).Finite)
    [∀ d : D, Fintype (Word N d)]
    (t : Finset D)
    (ht : ∀ d (w : Word N d), (∀ i, u i (w i) ≠ 0) → d ∈ t) :
    ∏ i, ∑ᶠ d, u i d = ∑ d ∈ t, ∑ w : Word N d, ∏ i, u i (w i) := by
  let s i := (hu i).toFinset
  let S := Fintype.piFinset s
  have hS (x) : x ∈ S ↔ ∀ i, u i (x i) ≠ 0 := by simp [S, s]
  have each (i) : ∑ᶠ d, u i d = ∑ d ∈ s i, u i d :=
    finsum_eq_sum_of_support_subset _ (by simp [s])
  have hm (x) (hx : x ∈ S) : ∑ i, x i ∈ t := ht _ ⟨x, rfl⟩ ((hS x).mp hx)
  simp_rw [each]
  rw [Finset.prod_univ_sum, ← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun d _ => ?_
  let fiber := S.filter fun x => ∑ i, x i = d
  rw [← Finset.sum_attach fiber]
  let e (x : fiber) : Word N d := ⟨x, (Finset.mem_filter.mp x.property).2⟩
  refine Finset.sum_of_injOn e ?_ (fun _ _ => Finset.mem_univ _) ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ h => Subtype.ext (congrArg Word.val h)
  · intro w _ hw
    by_contra h
    have hmem : w.val ∈ fiber := Finset.mem_filter.mpr
      ⟨(hS _).mpr (fun i => Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ i)), w.sum_eq⟩
    exact hw ⟨⟨_, hmem⟩, Finset.mem_attach .., rfl⟩
variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
structure Transform (v : AbsoluteValue K ℝ)
    (a : Graded K L X I) (b : Graded K L' Y J)
    (η : ℝ) (R Q : Type) [CommSemiring R] where
  φ : R →+* K
  hv : ∀ x, v (φ x) ≤ 1
  f : L → L'
  B : View Plane L'
  hf : B.comap f ≤ a.label.center
  s : Plane
  g : L' → Q
  hl : b.label.center ≤ B ⊔ View.copy s g
  U : L → Deg X I → Deg Y J → Q → R
  hp : (a.label.center.prod (a.degreeView.prod (b.degreeView.prod (View.atom s Q)))).Pure
    (fun z => U z.1 z.2.1 z.2.2.1 z.2.2.2)
  hfin : ∀ l e j, (Function.support (fun d => a.coeff l d * φ (U l d e j))).Finite
  hcoeff : ∀ l' e j, (if g l' = j then b.coeff l' e else 0) =
    ∑ᶠ l : {l // f l = l'}, ∑ᶠ d, a.coeff l d * φ (U l d e j)
  hscore : ∀ l d e j, a.coeff l d * φ (U l d e j) ≠ 0 → b.score e ≤ a.score d + η
abbrev Indices (L : Type) (N : ℕ) (d : Deg X I) := (Fin N → L) × Word N d
namespace Transform
variable {v : AbsoluteValue K ℝ}
    {a : Graded K L X I} {b : Graded K L' Y J}
    {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)
    {m n : ℕ} {d : Deg X I} {e : Deg Y J}
abbrev Extra (m n : ℕ) (e : Deg Y J) :=
  (Fin m → Word n e) × (Fin (m * n) → Set.range T.g)
abbrev Dst (m n : ℕ) (e : Deg Y J) := (Fin (m * n) → L') × T.Extra m n e
def deg (z : T.Extra m n e) (i : Fin (m * n)) : Deg Y J :=
  let j := finProdFinEquiv.symm i
  z.1 j.1 j.2
theorem sum_deg (z : T.Extra m n e) : ∑ i, T.deg z i = m • e := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [deg]
def output (m n : ℕ) (e : Deg Y J) (y : T.Dst m n e) : K :=
  ∏ i, if T.g (y.1 i) = y.2.2 i then b.coeff (y.1 i) (T.deg y.2 i) else 0
def term (z : T.Extra m n e) (i : Fin (m * n)) (l : L) (d : Deg X I) : K :=
  a.coeff l d * T.φ (T.U l d (T.deg z i) (z.2 i))
def piece (m n : ℕ) (e : Deg Y J) (d : Deg X I) (y : T.Dst m n e) : K :=
  ∑ᶠ x : Indices L (m * n) d,
    if T.f ∘ x.1 = y.1 then ∏ i, T.term y.2 i (x.1 i) (x.2 i) else 0
def Live (m n : ℕ) (e : Deg Y J) (d : Deg X I) : Prop :=
  ∃ (z : T.Extra m n e) (x : Indices L (m * n) d), ∀ i, T.term z i (x.1 i) (x.2 i) ≠ 0
theorem live (h : T.piece m n e d ≠ 0) : T.Live m n e d := by
  by_contra! hn
  apply h
  funext y
  refine finsum_eq_zero_of_forall_eq_zero (fun x => ?_)
  split
  · by_contra h
    exact hn ⟨_, x, fun i => Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ i)⟩
  · rfl
theorem score (h : T.Live m n e d) :
    m * b.score e ≤ a.score d + (m * n : ℕ) * η := by
  obtain ⟨z, x, h⟩ := h
  have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => T.hscore _ _ _ _ (h i))
  simpa [← map_sum, sum_deg, Finset.sum_add_distrib] using this
theorem bound [Finite L] [Finite L'] (e : Deg Y J) :
    ∃ D : Deg X I, ∀ m n d, T.Live m n e d → d ≤ (m * n) • D := by
  obtain ⟨D, hD⟩ := (Set.finite_iUnion fun l : L =>
    Set.finite_iUnion fun k : Set.Iic e =>
    Set.finite_iUnion fun j : Set.range T.g => T.hfin l k j).bddAbove
  refine ⟨D, ?_⟩
  rintro m n d ⟨z, x, h⟩
  have each (i) : x.2 i ≤ D := by
    have hle : T.deg z i ≤ e := by unfold deg; exact Word.le ..
    exact hD (Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨⟨T.deg z i, hle⟩,
      Set.mem_iUnion.mpr ⟨_, h i⟩⟩⟩)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
private theorem expand [Fintype L] (y : T.Dst m n e) (i : Fin (m * n)) :
    (if T.g (y.1 i) = y.2.2 i then b.coeff (y.1 i) (T.deg y.2 i) else 0) =
      ∑ l, if T.f l = y.1 i then ∑ᶠ d, T.term y.2 i l d else 0 := by
  rw [T.hcoeff, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
  symm
  exact Finset.sum_subtype _ (fun l => by simp) _
theorem output_eq_sum [Finite L] (t : Finset (Deg X I)) (ht : ∀ d, T.Live m n e d → d ∈ t) :
    T.output m n e = ∑ d ∈ t, T.piece m n e d := by
  let := Fintype.ofFinite L
  let (d : Deg X I) := Fintype.ofFinite (Word (m * n) d)
  funext y
  simp_rw [output, T.expand, Finset.sum_apply, piece, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type]
  rw [Fintype.prod_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const, funext_iff,
    Function.comp_apply]
  split
  · exact Word.prod_finsum _ (fun _ => T.hfin ..) _ (fun d w h => ht d ⟨_, ⟨l, w⟩, h⟩)
  · simp
def attach (x : Fin m → Indices L' n e) : T.Dst m n e :=
  let a i := let j := finProdFinEquiv.symm i; (x j.1).1 j.2
  (a, fun j => (x j).2, fun i => ⟨T.g (a i), ⟨_, rfl⟩⟩)
private theorem attach_label (x : Fin m → Indices L' n e) (j : Fin m × Fin n) :
    (T.attach x).1 (finProdFinEquiv j) = (x j.1).1 j.2 := by
  simp only [attach, Equiv.symm_apply_apply]
theorem attach_injective : Function.Injective (T.attach (m := m) (n := n) (e := e)) := by
  intro x y h
  funext j
  refine Prod.ext (funext fun i => ?_) (congrArg (fun z => z.2.1 j) h)
  simpa only [attach_label] using congrFun (congrArg Prod.fst h) (finProdFinEquiv (j, i))
theorem output_attach (x : Fin m → Indices L' n e) :
    T.output m n e (T.attach x) = tpow (b.sector n e) m x := by
  rw [output, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp only [attach, deg, Equiv.symm_apply_apply, ↓reduceIte]
  rfl
theorem mem_range_attach (y : T.Dst m n e) (h : T.output m n e y ≠ 0) :
    y ∈ Set.range T.attach := by
  rw [output, Finset.prod_ite_zero] at h
  have hg : ∀ i ∈ Finset.univ, T.g (y.1 i) = y.2.2 i := by
    by_contra hc
    exact h (if_neg hc)
  let x (j : Fin m) : Indices L' n e := (fun k => y.1 (finProdFinEquiv (j, k)), y.2.1 j)
  have h₁ : (T.attach x).1 = y.1 := by
    funext i
    obtain ⟨j, rfl⟩ := finProdFinEquiv.surjective i
    rw [attach_label]
  refine ⟨x, Prod.ext h₁ (Prod.ext rfl (funext fun i => Subtype.ext ?_))⟩
  change T.g ((T.attach x).1 i) = _
  rw [h₁, hg i (Finset.mem_univ i)]
def extraLayout (m n : ℕ) (e : Deg Y J) : Layout Plane (T.Extra m n e) :=
  ((b.wordLayout n e).pow m).prod (.atom T.s _)
variable [Finite L']
def dstView (m n : ℕ) (e : Deg Y J) : View Plane (T.Dst m n e) :=
  (T.B.pow (m * n)).prod (T.extraLayout m n e).view
theorem sectorView_le :
    (b.sectorView n e).pow m ≤ (T.dstView m n e).comap T.attach := by
  rw [sectorView_eq]
  intro s x y h j
  refine ⟨fun k => T.hl ?_, h.2.1 j⟩
  let i := finProdFinEquiv (j, k)
  have ex : (T.attach x).1 i = (x j).1 k := attach_label ..
  have ey : (T.attach y).1 i = (y j).1 k := attach_label ..
  beta_reduce
  rw [← ex, ← ey]
  exact ⟨h.1 i, fun hs => congrArg Subtype.val (congrFun (h.2.2 hs) i)⟩
end Transform
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
namespace FlexPrice
theorem val_le_of_ires (p : FlexPrice S v) [Finite X] [Finite Y]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    (h : L.IRes R T M U) :
    p.val M U ≤ p.val L T := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, he⟩ := Layout.ires_iff.mp h
  exact p.mono_kernel (hk.hom R.subtype) (fun i => hR _ (k i).property) he
theorem integral_bot (p : FlexPrice S v) : ∀ a ∈ (⊥ : Subring K), v a ≤ 1 := by
  intro a ha
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ha
  exact p.ultra.apply_intCast_le_one
end FlexPrice
namespace Price
open View
variable (p : Price W v)
section
variable [Finite X] [Finite Y] {V : View S X} {V' : View S Y}
theorem cost_le_of_ires {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {T : X → K} {U : Y → K} (h : V.IRes R T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.val_le_of_ires hR h
theorem cost_le_of_res (p : Price W (trivAV K)) {T : X → K} {U : Y → K}
    (h : V.Res T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires (fun _ _ => trivAV_le_one _) h
theorem cost_mono {V' : View S X} (h : V ≤ V') (T : X → K) :
    p.cost V T ≤ p.cost V' T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_mono _ T h)
theorem cost_push (T : X → K) (f : X → Y) (h : V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)
theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)
theorem cost_le_equiv (e : X ≃ Y) (h : V'.comap e ≤ V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_equiv _ e h hT)
theorem cost_equiv (e : X ≃ Y) (h : V'.comap e = V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V T = p.cost V' U := by
  rw [← h, cost_comap, push_equiv]
  exact congrArg (p.cost V') (by simp [← funext hT, Function.comp_def])
theorem cost_comap_equiv (V : View S Y) (e : X ≃ Y) (T : Y → K) :
    p.cost (V.comap e) (T ∘ e) = p.cost V T :=
  p.cost_equiv e rfl (fun _ => rfl)
theorem cost_center_comap [Zero S] (V : View S X) (f : Y → X) (T : X → K) :
    p.cost (V.comap f).center (T ∘ f) ≤ p.cost V.center T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_center_comap _ V f T)
end
section
variable [Finite X] [Finite Y]
theorem cost_view (L : Layout S X) (T : X → K) :
    p.cost L.view T = p.val L T :=
  le_antisymm
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_expand _ L T))
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_of_expansion _ L T))
theorem cost_realize (L : Layout S Y) (f : X → Y) {V : View S X}
    (h : L.view.comap f = V) (T : X → K) :
    p.cost V T = p.val L (push f T) := by
  rw [← h, cost_comap, cost_view]
theorem cost_map {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = p.val (V.layout.map q) (V.expand T) :=
  p.cost_realize _ V.encode (by rw [Layout.view_map, comap_map, comap_encode]) T
theorem cost_map_eq_bot {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = ⊥ ↔ V.expand T = 0 := by
  rw [cost_map, p.val_eq_bot]
end
theorem cost_mul [Finite X] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {m : X → R} (hm : V.Pure m) :
    p.cost V (fun x => T x * m x) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_mul T hm)
theorem cost_append [Finite X] [Finite Y] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    p.cost (V.prod L.view) (fun a => T a.1 * k a) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_append T hk)
theorem cost_kernel_image [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : V'.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    p.cost (V'.prod L.view) U ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_kernel_image hf hk h)
theorem cost_kernel [Finite X] [Fintype Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (V'.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    p.cost (V.prod L.view) U ≤ p.cost (V.prod V') T :=
  p.cost_le_of_ires hR (ires_kernel hk h)
section
variable [Finite X] {V : View S X}
theorem cost_eq_bot {T : X → K} : p.cost V T = ⊥ ↔ V.expand T = 0 :=
  p.val_eq_bot
theorem cost_eq_bot_of_separates (h : V.Separates) {T : X → K} :
    p.cost V T = ⊥ ↔ T = 0 :=
  p.cost_eq_bot.trans (h.expand_eq_zero T)
@[simp]
theorem cost_zero (V : View S X) : p.cost V 0 = ⊥ :=
  p.cost_eq_bot.mpr V.expand_zero
theorem cost_smul (V : View S X) (c : K) (T : X → K) :
    p.cost V (c • T) = logBot (v c) + p.cost V T := by
  rw [cost, expand_smul, p.val_smul]
  rfl
theorem entry_le_cost (h : V.Separates) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ p.cost V T := by
  rw [← h.expand_encode T x]
  exact p.entry_le_val ..
theorem cost_atom (s : S) (T : X → K) (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    p.cost (atom s X) T = logBot (v (T x)) := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_atom s T x hx
theorem cost_atom_one (s : S) (X : Type) [Finite X] [Nonempty X] :
    p.cost (atom s X) 1 = 0 := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_one _
theorem cost_nonneg (p : Price W (trivAV K)) (V : View S X) {T : X → K}
    (h : V.expand T ≠ 0) :
    0 ≤ p.cost V T :=
  p.val_nonneg V.layout h
end
theorem cost_tmul [Finite X] [Finite Y] (V : View S X) (V' : View S Y)
    (T : X → K) (U : Y → K) :
    p.cost (V.prod V') (tmul T U) = p.cost V T + p.cost V' U := by
  have h : (V.layout.prod V'.layout).view.comap (Prod.map V.encode V'.encode) =
      V.prod V' := by apply View.ext; intro _ _ _; simp
  rw [cost_realize _ _ _ h, push_tmul, p.val_tmul]
  rfl
theorem cost_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) (T : ∀ i, A i → K) :
    p.cost (View.pi V) (tpi T) = ∑ i, p.cost (V i) (T i) := by
  have h : (Layout.pi fun i => (V i).layout).view.comap
      (fun x i => (V i).encode (x i)) = View.pi V := by apply View.ext; intro _ _ _; simp
  rw [cost_realize _ _ _ h, push_tpi, p.val_tpi]
  rfl
theorem cost_tpow [Finite X] (V : View S X) (T : X → K) (n : ℕ) :
    p.cost (V.pow n) (tpow T n) = n • p.cost V T := by
  simp [View.pow, tpow, cost_tpi]
theorem cost_prod_one [Finite X] [Finite Y] (V : View S X) (V' : View S Y) :
    p.cost (V.prod V') 1 = p.cost V 1 + p.cost V' 1 := by
  simpa only [show tmul (1 : X → K) (1 : Y → K) = 1 from
    funext fun _ => one_mul _] using p.cost_tmul V V' 1 1
theorem cost_pi_one {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) :
    p.cost (View.pi V) 1 = ∑ i, p.cost (V i) 1 := by
  rw [← p.cost_tpi]
  congr
  ext; simp
end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Rate ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]
    {v : AbsoluteValue K ℝ} {n : ℕ} {d : Deg X I}
section
variable (a : Graded K L X I) (p : PlanePrice v)
theorem cost_eq_bot :
    a.cost p n d = ⊥ ↔ a.sector n d = 0 :=
  p.cost_eq_bot_of_separates (a.sectorView_separates ..)
theorem cost_eq (hn : 0 < n) (h : a.sector n d ≠ 0) :
    a.cost p n d = ↑(n * a.rate p n d - a.score d) := by
  unfold rate
  rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel_right]
  cases hc : a.cost p n d with
  | bot => exact (h ((a.cost_eq_bot p).mp hc)).elim
  | coe => rfl
theorem cost_lower_iff (hn : 0 < n) (x : ℝ) :
    ↑(n * x - a.score d) ≤ a.cost p n d ↔ a.sector n d ≠ 0 ∧ x ≤ a.rate p n d := by
  by_cases h : a.sector n d = 0
  · simp [(a.cost_eq_bot p).mpr h, h]
  · rw [a.cost_eq p hn h, WithBot.coe_le_coe, sub_le_sub_iff_right,
      mul_le_mul_iff_right₀ (by positivity), and_iff_right h]
theorem le_pressure (hn : 0 < n) {x : ℝ}
    (h : ↑(n * x - a.score d) ≤ a.cost p n d) : (x : EReal) ≤ a.pressure p := by
  obtain ⟨hs, hr⟩ := (a.cost_lower_iff p hn x).mp h
  exact (EReal.coe_le_coe hr).trans (a.rate_le_pressure p hn hs)
end
variable {K' L' : Type} [Field K'] [Finite L']
    {a : Graded K L X I} {b : Graded K' L' X I}
    {p : PlanePrice v} {v' : AbsoluteValue K' ℝ} {q : PlanePrice v'} {β : ℝ}
theorem pressure_add_le (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d + ↑(n * β) ≤ b.cost q n d) :
    a.pressure p + β ≤ b.pressure q := by
  apply EReal.add_le_of_forall_lt
  intro x hx y hy
  obtain ⟨n, hn, d, hne, hr⟩ := (a.lt_pressure_iff).mp hx
  refine (add_le_add hr.le hy.le).trans ?_
  rw [← EReal.coe_add]
  apply b.le_pressure q hn (d := d)
  refine le_trans ?_ (h n hn d)
  rw [a.cost_eq p hn hne, hs, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_of_eq (by ring)
theorem pressure_le_add (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d ≤ b.cost q n d + ↑(n * β)) :
    a.pressure p ≤ b.pressure q + β := by
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), sub_eq_add_neg, ← EReal.coe_neg]
  refine pressure_add_le hs fun n hn d => le_trans (add_le_add_left (h n hn d) _) ?_
  rw [add_assoc, ← WithBot.coe_add, ← mul_add, add_neg_cancel, mul_zero,
    WithBot.coe_zero, add_zero]
theorem pressure_le_of_cost_le (hs : a.score = b.score)
    (h : ∀ n, 0 < n → ∀ d, a.cost p n d ≤ b.cost q n d) :
    a.pressure p ≤ b.pressure q := by
  rw [← add_zero (a.pressure p), ← EReal.coe_zero]
  exact pressure_add_le hs (by simpa using h)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Presentation ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
def Word.congr {D D' : Type*} [AddCommMonoid D] [AddCommMonoid D']
    (g : D ≃+ D') (n : ℕ) (d : D) : Word n d ≃ Word n (g d) where
  toFun w := ⟨fun i => g (w i), by rw [← map_sum, w.sum_eq]⟩
  invFun w := ⟨fun i => g.symm (w i), by rw [← map_sum, w.sum_eq, g.symm_apply_apply]⟩
  left_inv _ := Word.ext fun _ => g.symm_apply_apply _
  right_inv _ := Word.ext fun _ => g.apply_symm_apply _
variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L] [Finite L'] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (b : Graded K L' Y J)
theorem pressure_eq_of_cost_eq
    (g : Deg X I ≃ Deg Y J)
    (hc : ∀ n d, a.cost p n d = b.cost p n (g d))
    (hs : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p := by
  simp only [pressure, ne_eq, ← a.cost_eq_bot p, ← b.cost_eq_bot p, rate, hc, hs]
  exact iSup_congr fun _ => iSup_congr fun _ => by rw [← g.iSup_comp]
theorem pressure_reindex
    (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
    (hl : a.label.center = b.label.center.comap f)
    (hg : a.degreeView = b.degreeView.comap g)
    (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
    (hscore : ∀ d, a.score d = b.score (g d)) :
    a.pressure p = b.pressure p := by
  refine pressure_eq_of_cost_eq p a b g.toEquiv (fun n d => ?_) hscore
  refine p.cost_equiv (.prodCongr (.piCongrRight fun _ => f) (Word.congr g n d)) ?_ ?_
  · rw [sectorView, sectorView, hl, hg]
    rfl
  · intro x
    simp only [sector, hcoeff]
    rfl
theorem pressure_label (B : View Plane L) (h : B.center ≤ a.label.center) :
    ({ a with label := B }).pressure p ≤ a.pressure p := by
  exact pressure_le_of_cost_le rfl fun n _ _ =>
    p.cost_mono (View.prod_mono (View.pow_mono h n) le_rfl) _
theorem pressure_face
    (w : Deg X I →+ ℝ) (hw : ∀ l d, a.coeff l d ≠ 0 → 0 ≤ w d) :
    ({ a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }).pressure p
      ≤ a.pressure p := by
  let b := { a with coeff := fun l d => if w d = 0 then a.coeff l d else 0 }
  refine pressure_le_of_cost_le (a := b) rfl (fun n _ d => ?_)
  have hs : b.sector n d = if w d = 0 then a.sector n d else 0 := by
    funext x
    simp only [sector, b, Finset.prod_ite_zero, ite_apply, Pi.zero_apply]
    by_cases h : ∏ i, a.coeff (x.1 i) (x.2 i) = 0
    · simp [h]
    have := Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
      hw _ _ (Finset.prod_ne_zero_iff.mp h i hi))
    rw [← map_sum, x.2.sum_eq] at this
    split
    · rename_i h
      rw [if_pos (this.mpr h)]
    · rename_i h
      rw [if_neg (mt this.mp h)]
  rw [cost, cost, hs]
  split
  · exact le_rfl
  · rw [p.cost_zero]
    exact bot_le
theorem cost_finite [Subsingleton (Deg X I)] (n : ℕ) (d : Deg X I) :
    a.cost p n d = n • p.cost a.label.center (fun l => a.coeff l 0) := by
  let : Unique (Word n d) :=
    ⟨⟨⟨fun _ => 0, Subsingleton.elim ..⟩⟩, fun _ => Word.ext fun _ => Subsingleton.elim ..⟩
  rw [← p.cost_tpow]
  refine p.cost_equiv (.prodUnique _ _) ?_ ?_
  · apply View.ext; intro s x y
    exact ⟨fun h => ⟨h, fun i => by rw [Subsingleton.elim x.2 y.2]; exact View.refl ..⟩,
      fun h => h.1⟩
  · intro x
    exact Finset.prod_congr rfl fun i _ => congrArg _ (Subsingleton.elim ..)
theorem pressure_finite [Subsingleton (Deg X I)] (h : a.coeff ≠ 0) :
    a.pressure p = ((p.cost a.label.center (fun l => a.coeff l 0)).unbotD 0 : ℝ) := by
  cases hc : p.cost a.label.center (fun l => a.coeff l 0) with
  | bot =>
    have hz := (p.cost_eq_bot_of_separates (View.separates_center _)).mp hc
    exfalso
    apply h
    funext l d
    rw [Subsingleton.elim d 0]
    exact congrFun hz l
  | coe x =>
    rw [WithBot.unbotD_coe]
    apply le_antisymm
    · refine pressure_le _ fun n hn d _ => ?_
      rw [Subsingleton.elim d 0, rate, cost_finite, hc, ← WithBot.coe_nsmul,
        WithBot.unbotD_coe, nsmul_eq_mul, map_zero, add_zero, mul_div_cancel_left₀]
      exact_mod_cast hn.ne'
    · apply a.le_pressure p Nat.zero_lt_one (d := 0)
      simp [cost_finite, hc]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Diagonal ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
theorem cost_diag {X Y : Type} [Finite X] [Finite Y] {V : View Plane X} {W : View Plane Y}
    (f : X → Y) (hf : W.comap f ≤ V) (hW : W.Separates)
    (T : X → K) (U : Y → K) :
    p.cost V (fun x => T x * U (f x)) ≤ p.cost V T + p.cost W U := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let R := (⊥ : Subring K)
  let D (z : X × Y) : R := if f z.1 = z.2 then 1 else 0
  have hp : (V.prod W).Pure D :=
    View.pure_eq hW (fun _ _ _ h => hf h.1) le_sup_right
  have he : (fun x => T x * U (f x)) = View.push Prod.fst (fun z => tmul T U z * D z) := by
    funext x
    rw [View.push_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp [D, tmul, apply_ite (fun x : R => (x : K))]
  rw [← p.cost_tmul, he]
  exact le_trans (p.cost_push _ _ le_sup_left) (p.cost_mul p.toFlexPrice.integral_bot _ hp)
private theorem cost_pure {X : Type} [Finite X] {L : Layout Plane X} {T : X → K}
    (hp : L.view.Pure T)
    (r : ℝ) (hv : ∀ x, T x ≠ 0 → Real.log (v (T x)) ≤ r) :
    p.cost L.view T ≤ ↑r := by
  classical
  rcases isEmpty_or_nonempty X with h | h
  · rw [Subsingleton.elim T 0, p.cost_zero]
    exact bot_le
  let := Fintype.ofFinite X
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image _ (fun x => v (T x)) Finset.univ_nonempty
  rw [p.cost_view, p.val_pure hp x (fun y => hx y (Finset.mem_univ y)), logBot]
  split
  · exact bot_le
  · rename_i h
    exact WithBot.coe_le_coe.mpr (hv x (mt v.eq_zero.mpr h))
variable {L X I Y J : Type} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
theorem pressure_diagonal
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center ≤ a.label.center)
    (hcoeff : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    {η : ℝ}
    (hscore : ∀ e, u (r e) ≠ 0 →
      b.score e + Real.log (v (u (r e))) ≤ a.score (r e) + η) :
    b.pressure p ≤ a.pressure p + η := by
  refine pressure_le _ (fun n hn e hb => ?_)
  let E := Equiv.prodCongr (Equiv.refl (Fin n → L)) (Word.congr r n e)
  let T := a.sector n (r e) ∘ E
  let U (w : Word n e) := ∏ i, u (r (w i))
  have ht : p.cost (b.sectorView n e) T ≤ a.cost p n (r e) := by
    rw [cost, ← p.cost_comap_equiv _ E]
    refine p.cost_mono ?_ _
    unfold sectorView
    rw [hr]
    exact fun _ _ _ h => ⟨fun i => hl (h.1 i), h.2⟩
  have hu' : p.cost (b.wordLayout n e).view U ≤ ↑(a.score (r e) + n * η - b.score e) := by
    apply cost_pure
    · rw [b.view_wordLayout, hr]
      exact View.pure_prod (fun i _ =>
        hu.pull (f := fun w : Word n e => r (w i)) (fun _ _ _ h => h i))
    · intro w hw
      have hne := Finset.prod_ne_zero_iff.mp hw
      have hs := Finset.sum_le_sum (fun i hi => hscore (w i) (hne i hi))
      unfold U
      rw [le_sub_iff_add_le', map_prod,
        Real.log_prod (fun i hi => v.eq_zero.not.mpr (hne i hi))]
      simpa only [Finset.sum_add_distrib, ← map_sum, w.sum_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using hs
  have hc : b.cost p n e ≤ a.cost p n (r e) + ↑(a.score (r e) + n * η - b.score e) := by
    have he : b.sector n e = fun x => T x * U x.2 := by
      funext x
      simp only [sector, hcoeff, Finset.prod_mul_distrib]
      rfl
    rw [cost, he]
    refine le_trans ?_ (add_le_add ht hu')
    exact cost_diag p Prod.snd (by rw [b.sectorView_eq]; exact le_sup_right)
      (Layout.separates_view _) T U
  rw [b.cost_eq p hn hb] at hc
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), ← EReal.coe_sub]
  apply a.le_pressure p hn (d := r e)
  refine (WithBot.add_le_add_iff_right WithBot.coe_ne_bot).mp (le_trans ?_ hc)
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  exact le_of_eq (by ring)
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Sum ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open View
variable {S K X I : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    [Finite X] [Fintype I] (p : Price W v) {V : View S X} {s : Finset S}
theorem cost_sum_le_soft (hs : s.Nonempty) (hV : V.supp ⊆ s) (T : I → X → K) :
    p.cost V (∑ i, T i) ≤ soft (W s) (fun i => p.cost V (T i)) := by
  rw [cost, expand_sum]
  exact p.val_sum_le_soft hs (by rwa [supp_layout]) _
theorem cost_sum_le (hs : s.Nonempty) (hV : V.supp ⊆ s) {T : I → X → K}
    {b : WithBot ℝ} (h : ∀ i, p.cost V (T i) ≤ b) :
    p.cost V (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) := by
  rw [cost, expand_sum]
  exact p.val_sum_le hs (by rwa [supp_layout]) h
theorem cost_exists_term [Nonempty I] (hs : s.Nonempty) (hV : V.supp ⊆ s)
    (T : I → X → K) :
    ∃ i, p.cost V (∑ j, T j) ≤ p.cost V (T i) + ↑(W s * Real.log (Fintype.card I)) := by
  simp only [cost, expand_sum]
  exact p.exists_term hs (by rwa [supp_layout]) _
theorem cost_copies (hs : s.Nonempty) (X : Type) [Finite X] [Nonempty X] :
    p.cost (copies s (id : X → X)) 1 = ↑(W s * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  let V := copies s (id : X → X)
  have e : V.expand 1 = ∑ x, fun y => if y = V.encode x then 1 else (0 : K) := by
    funext y
    simp [expand, push_apply, eq_comm]
  change p.cost V 1 = _
  rw [cost, e, p.val_label_soft hs, soft_const, zero_add, Nat.card_eq_fintype_card]
  · rw [supp_layout]
    exact supp_copies ..
  · intro a ha i j h
    exact (V.rel_layout_encode a i j).mp h ha
theorem cost_delta [DecidableEq X] (V : View S X) (x : X) :
    p.cost V (fun y => if y = x then 1 else 0) = 0 := by
  classical
  let := Fintype.ofFinite X
  have e : V.expand (fun y => if y = x then 1 else 0) =
      fun z => if z = V.encode x then 1 else (0 : K) := by
    funext z
    simp [expand, push_apply_filter, eq_comm]
  rw [cost, e, p.val_delta]
theorem cost_le_of_entry_le (hs : s.Nonempty) (hV : V.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    p.cost V T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  classical
  let := Fintype.ofFinite X
  have e : T = ∑ x, T x • fun y => if y = x then (1 : K) else 0 := by
    funext; simp
  rw [e, Nat.card_eq_fintype_card]
  refine p.cost_sum_le hs hV (fun x => ?_)
  rw [p.cost_smul, p.cost_delta, add_zero]
  exact h x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Comparison ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Topology
variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L']
namespace Transform
variable {v : AbsoluteValue K ℝ}
    {a : Graded K L X I} {b : Graded K L' Y J}
    {η : ℝ} {R Q : Type} [CommSemiring R] (T : Transform v a b η R Q)
    {m n : ℕ} {d : Deg X I} {e : Deg Y J}
    (p : PlanePrice v)
theorem cost_output (m n : ℕ) (e : Deg Y J) :
    m • b.cost p n e ≤ p.cost (T.dstView m n e) (T.output m n e) := by
  rw [cost, ← p.cost_tpow]
  refine le_trans (p.cost_mono T.sectorView_le _) ?_
  rw [p.cost_comap]
  refine le_of_eq (congrArg _ ?_)
  funext y
  by_cases h : y ∈ Set.range T.attach
  · obtain ⟨x, rfl⟩ := h
    rw [View.push_injective _ T.attach_injective, T.output_attach]
  · rw [View.push_of_notMem _ _ h]
    exact (not_ne_iff.mp (mt (T.mem_range_attach y) h)).symm
private theorem extraView_eq (m n : ℕ) (e : Deg Y J) :
    (T.extraLayout m n e).view =
      (((b.degreeView.pow n).comap Word.val).pow m).prod (View.atom T.s _) := by
  rw [← b.view_wordLayout]
  rfl
private theorem pure (m n : ℕ) (d : Deg X I) (e : Deg Y J) :
    ((a.sectorView (m * n) d).prod (T.extraLayout m n e).view).Pure
      (fun w => ∏ i, T.U (w.1.1 i) (w.1.2 i) (T.deg w.2 i) (w.2.2 i)) := by
  rw [T.extraView_eq]
  refine View.pure_prod (fun i _ =>
    T.hp.pull (f := fun w : Indices L (m * n) d × T.Extra m n e =>
      (w.1.1 i, w.1.2 i, T.deg w.2 i, w.2.2 i)) ?_)
  intro s x y h
  let j := finProdFinEquiv.symm i
  exact ⟨h.1.1 i, h.1.2 i, h.2.1 j.1 j.2, fun hs => congrArg Subtype.val (congrFun (h.2.2 hs) i)⟩
theorem cost_piece [Finite L] (m n : ℕ) (d : Deg X I) (e : Deg Y J) :
    p.cost (T.dstView m n e) (T.piece m n e d) ≤ a.cost p (m * n) d := by
  classical
  let C : Subring K :=
    { carrier := {x | v x ≤ 1}
      zero_mem' := (map_zero v).trans_le zero_le_one
      one_mem' := (map_one v).le
      neg_mem' := fun h => (v.map_neg _).trans_le h
      add_mem' := fun h k => (p.ultra ..).trans (max_le h k)
      mul_mem' := fun h k =>
        (map_mul v _ _).trans_le ((mul_le_of_le_one_left (v.nonneg _) h).trans k) }
  let := Fintype.ofFinite (Indices L (m * n) d)
  refine p.cost_kernel_image (R := C) (fun _ => id) (f := fun x => T.f ∘ x.1) ?_
    ((T.pure m n d e).hom (T.φ.codRestrict C T.hv)) ?_
  · exact fun _ _ _ h i => T.hf (h.1 i)
  · intro y z
    rw [piece, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [term, Finset.prod_mul_distrib, ← map_prod]
    rfl
private theorem sites :
    ∃ S : Finset Plane, S.Nonempty ∧ ∀ m n e, (T.dstView m n e).supp ⊆ S := by
  have hfin := T.B.finite_supp.union (b.degreeView.finite_supp.union (Set.finite_singleton T.s))
  refine ⟨hfin.toFinset, ⟨T.s, hfin.mem_toFinset.mpr (Or.inr (Or.inr rfl))⟩, fun m n e => ?_⟩
  rw [Set.Finite.coe_toFinset, dstView, T.extraView_eq]
  exact (View.supp_prod ..).trans (Set.union_subset_union (View.supp_pow ..)
    ((View.supp_prod ..).trans (Set.union_subset_union
      ((View.supp_pow ..).trans ((View.supp_comap ..).trans (View.supp_pow ..)))
      (View.supp_atom ..))))
variable [Finite L]
theorem pick :
    ∃ w : ℝ, ∀ {m n : ℕ} (_ : 0 < m) (_ : 0 < n) {e} (_ : b.sector n e ≠ 0)
      (t : Finset (Deg X I)) (_ : t.Nonempty) (_ : ∀ d, T.Live m n e d → d ∈ t),
    ∃ d ∈ t, a.sector (m * n) d ≠ 0 ∧
      b.rate p n e - η - w * (Real.log t.card / (m * n : ℕ)) ≤ a.rate p (m * n) d := by
  obtain ⟨S, hS, hs⟩ := T.sites
  refine ⟨Flat.width S, ?_⟩
  intro m n hm hn e hb t hne ht
  have : Nonempty (t : Type) := ⟨⟨_, hne.choose_spec⟩⟩
  obtain ⟨⟨d, hd⟩, h⟩ := p.cost_exists_term hS (hs m n e) (fun d : t => T.piece m n e d)
  rw [Finset.sum_coe_sort, ← T.output_eq_sum t ht, Fintype.card_coe] at h
  have hcost := (T.cost_output p m n e).trans h
  rw [b.cost_eq p hn hb, ← WithBot.coe_nsmul, nsmul_eq_mul] at hcost
  have hp : T.piece m n e d ≠ 0 := by
    intro hz
    rw [hz, p.cost_zero, WithBot.bot_add, le_bot_iff] at hcost
    exact WithBot.coe_ne_bot hcost
  refine ⟨d, hd, (a.cost_lower_iff p (mul_pos hm hn) _).mp ?_⟩
  apply (WithBot.add_le_add_iff_right
    (WithBot.coe_ne_bot (a := Flat.width S * Real.log t.card))).mp
  refine le_trans ?_ (hcost.trans (add_le_add_left (T.cost_piece p m n d e) _))
  rw [← WithBot.coe_add, WithBot.coe_le_coe, mul_sub, ← mul_div_assoc,
    mul_div_cancel₀ _ (by positivity)]
  have hscore := T.score (T.live hp)
  rw [Nat.cast_mul] at hscore ⊢
  linarith only [hscore]
include T in
theorem pressure : b.pressure p ≤ a.pressure p + η := by
  classical
  refine pressure_le _ (fun n hn e hb => ?_)
  rw [← EReal.sub_le_iff_le_add (by simp) (by simp), ← EReal.coe_sub]
  obtain ⟨w, hpick⟩ := T.pick p
  obtain ⟨D, hD⟩ := T.bound e
  let t (m : ℕ) := Finset.Iic ((m * n) • D)
  have lim : Tendsto (fun m => (b.rate p n e - η) - w * (Real.log (t m).card / (m * n : ℕ)))
      atTop (𝓝 (b.rate p n e - η)) := by
    have hm : Tendsto (fun m => m * n) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ hn) tendsto_id
    simpa only [Function.comp_apply, t, mul_zero, sub_zero] using
      (((count D).comp hm).const_mul w).const_sub (b.rate p n e - η)
  refine le_of_tendsto (EReal.tendsto_coe.mpr lim) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨d, _, ha, hle⟩ := hpick hm hn hb (t m) ⟨_, Finset.mem_Iic.mpr le_rfl⟩
    (fun d h => Finset.mem_Iic.mpr (hD m n d h))
  exact (EReal.coe_le_coe hle).trans (a.rate_le_pressure p (mul_pos hm hn) ha)
end Transform
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Kernel ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K L X I Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)
section
variable (a : Graded K L X I) (b : Graded K L Y J)
    {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
    (U : L → Deg X I → Deg Y J → R)
    (hl : b.label.center ≤ a.label.center)
    (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
      (fun z => U z.1 z.2.1 z.2.2))
    (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
    (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
    {η : ℝ}
    (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η)
open scoped Classical in
private noncomputable def simple : Transform v a b η R Unit where
  φ := φ
  hv := hv
  f := id
  B := a.label.center
  hf := le_rfl
  s := 0
  g := fun _ => ()
  hl := hl.trans le_sup_left
  U := fun l d e _ => U l d e
  hp := by
    exact hp.pull (f := fun z : L × Deg X I × Deg Y J × Unit => (z.1, z.2.1, z.2.2.1))
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  hfin := fun l e _ => hfin l e
  hcoeff l e j := by
    rw [if_pos (Subsingleton.elim ..), hcoeff, finsum_eq_single _ (⟨l, rfl⟩ : {l' // id l' = l})]
    exact fun x h => (h (Subtype.ext x.property)).elim
  hscore := fun l d e _ => hscore l d e
include hv hl hp hfin hcoeff hscore in
theorem pressure_kernel [Finite L] : b.pressure p ≤ a.pressure p + η :=
  (simple a b φ hv U hl hp hfin hcoeff hscore).pressure p
end
theorem repeat_rate [Finite L] (a : Graded K L X I)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {e} (h : a.sector n e ≠ 0) :
    a.sector (m * n) (m • e) ≠ 0 ∧ a.rate p n e ≤ a.rate p (m * n) (m • e) := by
  classical
  let φ := Nat.castRingHom K
  let U (_ : L) (d d' : Deg X I) : ℕ := if d = d' then 1 else 0
  have off (l d d') (hne : d ≠ d') : a.coeff l d * φ (U l d d') = 0 := by simp [U, hne]
  have supp (l d d') (h : a.coeff l d * φ (U l d d') ≠ 0) : d = d' :=
    by_contra fun hne => h (off _ _ _ hne)
  let T : Transform v a a 0 ℕ Unit :=
    simple a a φ (fun _ => p.ultra.apply_natCast_le_one) U le_rfl
      (View.pure_eq a.degreeView_separates (fun _ _ _ h => h.2.1) (fun _ _ _ h => h.2.2))
      (fun l d' => (Set.finite_singleton d').subset fun d h => supp _ _ _ h)
      (fun l d' => by rw [finsum_eq_single _ d' (fun d => off l d d')]; simp [U])
      (fun l d d' h => by rw [supp _ _ _ h, add_zero])
  have ht : ∀ d, T.Live m n e d → d ∈ ({m • e} : Finset (Deg X I)) := by
    rintro d ⟨z, x, h⟩
    exact Finset.mem_singleton.mpr (x.2.sum_eq.symm.trans <|
      (Finset.sum_congr rfl (fun i _ => supp _ _ _ (h i))).trans (T.sum_deg z))
  obtain ⟨_, hp⟩ := T.pick p
  simpa using hp hm hn h _ (Finset.singleton_nonempty _) ht
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Product ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X I L' Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    [Finite L] [Finite L'] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (b : Graded K L' Y J)
omit [Finite L] [Finite L'] in
private theorem split_view :
    (a.prod b).degreeView = (a.degreeView.prod b.degreeView).comap split := by
  apply View.ext; intro s u v
  rw [degreeView_rel, Sum.forall, Sum.forall, and_and_and_comm]
  rfl
theorem cost_prod (n : ℕ) (d : Deg (X ⊕ Y) (I ⊕ J)) :
    (a.prod b).cost p n d = a.cost p n (split d).1 + b.cost p n (split d).2 := by
  unfold cost
  rw [← p.cost_tmul]
  refine p.cost_equiv ((Equiv.prodCongr (.arrowProdEquivProdArrow ..)
    ((Word.congr split n d).trans (Word.prodEquiv ..))).trans (.prodProdProdComm ..)) ?_ ?_
  · unfold sectorView
    rw [split_view, show (a.prod b).label = a.label.prod b.label from rfl, View.center_prod]
    apply View.ext; intro s u v
    simp only [View.rel_comap, View.rel_pow, View.rel_prod, forall_and]
    rw [and_and_and_comm]
    rfl
  · intro x
    simp only [tmul, sector, ← Finset.prod_mul_distrib]
    rfl
private theorem sector_prod (n : ℕ) (hn : 0 < n) (d : Deg (X ⊕ Y) (I ⊕ J)) :
    ((a.prod b).sector n d ≠ 0 ↔
     a.sector n (split d).1 ≠ 0 ∧ b.sector n (split d).2 ≠ 0) ∧
    ((a.prod b).sector n d ≠ 0 →
      (a.prod b).rate p n d = a.rate p n (split d).1 + b.rate p n (split d).2) := by
  have h := cost_prod p a b n d
  have iff : (a.prod b).sector n d ≠ 0 ↔
      a.sector n (split d).1 ≠ 0 ∧ b.sector n (split d).2 ≠ 0 := by
    simp only [ne_eq, ← cost_eq_bot _ p, h, WithBot.add_eq_bot, not_or]
  refine ⟨iff, fun hs => ?_⟩
  obtain ⟨ha, hb⟩ := iff.mp hs
  rw [cost_eq _ p hn hs, cost_eq _ p hn ha, cost_eq _ p hn hb,
    ← WithBot.coe_add, WithBot.coe_eq_coe, show (a.prod b).score d =
    a.score (split d).1 + b.score (split d).2 from rfl] at h
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  linear_combination h
theorem pressure_prod : (a.prod b).pressure p = a.pressure p + b.pressure p := by
  apply le_antisymm
  · refine pressure_le _ (fun n hn d hs => ?_)
    have h := sector_prod p a b n hn d
    obtain ⟨ha, hb⟩ := h.1.mp hs
    rw [h.2 hs, EReal.coe_add]
    exact add_le_add (a.rate_le_pressure p hn ha) (b.rate_le_pressure p hn hb)
  · apply EReal.add_le_of_forall_lt
    intro x hx y hy
    obtain ⟨n, hn, d, ha, hax⟩ := a.lt_pressure_iff.mp hx
    obtain ⟨m, hm, e, hb, hby⟩ := b.lt_pressure_iff.mp hy
    obtain ⟨ha', hle⟩ := a.repeat_rate p hm hn ha
    have hrb := b.repeat_rate p hn hm hb
    rw [Nat.mul_comm] at hrb
    obtain ⟨f, hf⟩ := split.surjective (m • d, n • e)
    have h := sector_prod p a b _ (mul_pos hm hn) f
    rw [hf] at h
    have hs := h.1.mpr ⟨ha', hrb.1⟩
    refine le_trans ?_ ((a.prod b).rate_le_pressure p (mul_pos hm hn) hs)
    rw [h.2 hs, EReal.coe_add]
    exact add_le_add (hax.le.trans (EReal.coe_le_coe hle)) (hby.le.trans (EReal.coe_le_coe hrb.2))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Wire ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K L X I : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (x : X) (i : I)
private noncomputable def diag : ℕ →+ Deg X I :=
  (Finsupp.singleAddHom x).prod (Finsupp.singleAddHom i)
private theorem diag_fst (k : ℕ) : (diag x i k).1 x = k := Finsupp.single_eq_same
private theorem diag_snd (k : ℕ) : (diag x i k).2 i = k := Finsupp.single_eq_same
variable [Subsingleton X] [Subsingleton I] [Subsingleton L] [Nonempty L]
    (hcoeff : ∀ l d, a.coeff l d = if d.1 x = d.2 i then 1 else 0)
include hcoeff
omit [Subsingleton L] [Nonempty L] in
private theorem on_diag {n : ℕ} {d : Deg X I} {z}
    (h : a.sector n d z ≠ 0) :
    (∀ j, diag x i ((z.2 j).1 x) = z.2 j) ∧
    diag x i (∑ j, (z.2 j).1 x) = d := by
  have hd (j) : diag x i ((z.2 j).1 x) = z.2 j := by
    have ne := Finset.prod_ne_zero_iff.mp h _ (Finset.mem_univ j)
    rw [hcoeff] at ne
    refine Prod.ext (Finsupp.ext (fun y => ?_)) (Finsupp.ext (fun l => ?_))
    · rw [Subsingleton.elim y x, diag_fst]
    · rw [Subsingleton.elim l i, diag_snd]
      exact by_contra fun h => ne (if_neg h)
  exact ⟨hd, by simp [map_sum, hd]⟩
private theorem cost_wire {n : ℕ} (hn : 0 < n) (k : ℕ) :
    a.cost p n (diag x i k) = ↑(‖a.tap i - a.row x‖ * Real.log (Nat.card (Word n k))) := by
  classical
  let F (u : Word n k) : (Fin n → L) × Word n (diag x i k) :=
    (fun _ => Classical.ofNonempty, ⟨fun j => diag x i (u j), by rw [← map_sum, u.sum_eq]⟩)
  have fx (u) (j) : ((F u).2 j).1 x = u j := diag_fst x i _
  have fi (u) (j) : ((F u).2 j).2 i = u j := diag_snd x i _
  have inj : Function.Injective F :=
    fun u w h => Word.ext (fun j => by rw [← fx u, ← fx w, h])
  have he : a.sector n (diag x i k) = View.push F 1 := by
    funext z
    by_cases hr : z ∈ Set.range F
    · obtain ⟨u, rfl⟩ := hr
      rw [View.push_injective _ inj]
      simp [sector, hcoeff, fx, fi]
    · rw [View.push_of_notMem _ _ hr]
      by_contra hz
      obtain ⟨hd, ht⟩ := on_diag a x i hcoeff hz
      have hk : ∑ j, (z.2 j).1 x = k := by rw [← diag_fst x i (∑ j, (z.2 j).1 x), ht, diag_fst]
      exact hr ⟨⟨_, hk⟩, Prod.ext (Subsingleton.elim ..) (Word.ext hd)⟩
  have hv : (a.sectorView n (diag x i k)).comap F = View.copies {a.tap i, a.row x} id := by
    apply View.ext; intro s u w
    rw [View.rel_copies, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h hmem
      apply Word.ext
      intro j
      rcases hmem with ht | hr
      · exact (fi _ _).symm.trans (((h.2 j).2 i ht).trans (fi _ _))
      · exact (fx _ _).symm.trans (((h.2 j).1 x hr).trans (fx _ _))
    · intro h
      change (_ → u = w) at h
      refine ⟨fun _ => View.refl .., fun _ => ⟨fun y he => ?_, fun l he => ?_⟩⟩
      · rw [Subsingleton.elim y x] at he
        rw [h (.inr he)]
      · rw [Subsingleton.elim l i] at he
        rw [h (.inl he)]
  have : Nonempty (Word n k) := (Nat.card_pos_iff.mp (Word.card_pos hn k)).1
  rw [cost, he, ← p.cost_comap, hv, p.cost_copies (by simp), Flat.Cap.width_pair, dist_eq_norm]
theorem pressure_wire {b : ℝ} (hb : b < 0)
    (hscore : ∀ d : Deg X I, d.1 x = d.2 i → a.score d = b * d.1 x) :
    a.pressure p =
      (‖a.tap i - a.row x‖ * Real.log (1 / (1 - Real.exp (b / ‖a.tap i - a.row x‖))) : ℝ) := by
  let r := ‖a.tap i - a.row x‖
  have hr : 0 ≤ r := norm_nonneg _
  have rate_eq {n : ℕ} (hn : 0 < n) (k : ℕ) :
      a.rate p n (diag x i k) = (r * Real.log (Nat.card (Word n k)) + b * k) / n := by
    rw [rate, cost_wire p a x i hcoeff hn, WithBot.unbotD_coe,
      hscore _ (by rw [diag_fst, diag_snd]), diag_fst]
  apply le_antisymm
  · refine pressure_le _ (fun n hn d hs => ?_)
    obtain ⟨z, hz⟩ := Function.ne_iff.mp hs
    rw [← (on_diag a x i hcoeff hz).2, rate_eq hn]
    exact EReal.coe_le_coe ((Word.wire_le_iff hr hb).mp le_rfl n hn _)
  · by_contra! h
    obtain ⟨z, hz, hz'⟩ := EReal.exists_between_coe_real h
    refine hz'.not_ge (EReal.coe_le_coe ((Word.wire_le_iff hr hb).mpr (fun n hn k => ?_)))
    rw [← rate_eq hn, ← EReal.coe_le_coe_iff]
    refine (a.rate_le_pressure p hn ?_).trans hz.le
    rw [ne_eq, ← a.cost_eq_bot p, cost_wire p a x i hcoeff hn]
    exact WithBot.coe_ne_bot
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Move ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor View
variable {S K X Y : Type} [Field K] [Finite X]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
namespace Price
theorem cost_move_copy [DecidableEq S] [Finite Y] (p : Price W v)
    (V : View S X) (T : X → K) (f : X → Y) (s t : S) :
    p.cost (V ⊔ copy t f) T ≤
      p.cost (V ⊔ copy s f) T + ↑(W {s,t} * Real.log (Nat.card Y)) := by
  let g (x : X) := (V.encode x, f x)
  have hv (i : S) :
      (V.layout.prod (Layout.atom i Y)).view.comap g = V ⊔ copy i f := by
    apply View.ext; intro _ _ _; simp [g]
  rw [p.cost_realize _ _ (hv _), p.cost_realize _ _ (hv _)]
  by_cases h : push g T = 0
  · simp [h]
  rw [p.val_eq_real _ h, p.val_eq_real _ h, ← WithBot.coe_add, WithBot.coe_le_coe,
    ← sub_le_iff_le_add']
  exact (abs_sub_le_iff.mp (p.move_leg ..)).2
theorem cost_add_copy [DecidableEq S] [Finite Y] (p : Price W v)
    (V : View S X) (T : X → K) (f : X → Y) (s t : S) (hf : V.Has s f) :
    p.cost (V ⊔ copy t f) T ≤
      p.cost V T + ↑(W {s,t} * Real.log (Nat.card Y)) := by
  simpa only [sup_eq_left.mpr hf.copy_le] using p.cost_move_copy V T f s t
theorem continuous_cost_map_real (p : PlanePrice v) (V : View S X) (T : X → K) :
    Continuous fun f => (p.cost (V.map f) T).unbotD 0 := by
  simp only [cost_map]
  exact p.continuous_real_map ..
theorem continuous_cost_map (p : PlanePrice v) (V : View S X) (T : X → K) :
    Continuous fun f => p.cost (V.map f) T := by
  simp only [cost_map]
  by_cases h : V.expand T = 0
  · simp [h, continuous_const]
  simp only [p.val_eq_real _ h]
  exact WithBot.continuous_coe.comp (p.continuous_real_map ..)
end Price
theorem ColdPrice.cost_hom (p : ColdPrice K) (V : View Plane X) (T : X → K)
    {a : ℝ} (ha : 0 < a) :
    p.cost (V.map (a • ·)) T = scaleBot a (p.cost V T) := by
  rw [Price.cost_map, p.hom _ _ ha]
  rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Convex ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
variable {S K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}
namespace Price
theorem convexOn_cost (p : PlanePrice v) (V : View S X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun f => (p.cost (V.map f) T).unbotD 0) := by
  simp only [cost_map]
  exact p.convexOn_real ..
theorem cost_translation (p : PlanePrice v) (V : View Plane X) (T : X → K) (z : Plane) :
    p.cost (V.map (· + z)) T = p.cost V T := by
  rw [cost_map, p.val_translation]
  rfl
theorem cost_convex (p : PlanePrice v) (V : View S X) (T : X → K)
    (f g : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    p.cost (V.map (a • f + b • g)) T ≤
      scaleBot a (p.cost (V.map f) T) + scaleBot b (p.cost (V.map g) T) := by
  simp only [cost_map]
  by_cases h : V.expand T = 0
  · simp [h]
  simp only [p.val_eq_real _ h, scaleBot_coe, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact (p.convexOn_real ..).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
end Price
theorem ColdPrice.cost_map_add_le (p : ColdPrice K) (V : View S X) (T : X → K)
    (f g : S → Plane) :
    p.cost (V.map (f + g)) T ≤ p.cost (V.map f) T + p.cost (V.map g) T := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  rw [← scaleBot_le_scaleBot h, ← p.cost_hom _ T h, scaleBot_add, View.map_map]
  simpa only [← smul_add] using! p.cost_convex V T f g h.le h.le (by norm_num)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Placement ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
open OAI.NumberTheory.Transcendence.Tensor
variable {K S L X I : Type} [Finite X] [Finite I]
private def placed (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I) :
    View S ((Fin n → L) × Word n d) :=
  let loc (J : Type) [Finite J] (a : J → S) : View S (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (a j) ℕ)).comap (fun f => f)
  (V.pow n).prod ((((loc X r).prod (loc I t)).pow n).comap Word.val)
private theorem placed_map (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I)
    (a : Graded K L X I) (f : S → Plane) (hV : V.map f = a.label.center)
    (hr : ∀ x, f (r x) = a.row x) (ht : ∀ i, f (t i) = a.tap i) :
    (placed V r t n d).map f = a.sectorView n d := by
  simp only [placed, sectorView, degreeView, View.map_prod, View.map_pow, ← View.comap_map,
    View.map_pi, View.map_atom, hr, ht, hV]
variable [Finite L] [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
theorem pressure_translate [Subsingleton L] (a : Graded K L X I) (c : Plane) :
    ({ a with row := fun x => a.row x + c, tap := fun i => a.tap i + c }).pressure p =
      a.pressure p := by
  refine pressure_eq_of_cost_eq p _ _ (.refl _) (fun n d => ?_) (fun _ => rfl)
  rw [cost, ← placed_map a.label.center a.row a.tap _ _ _ (· + c), p.cost_translation]
  · rfl
  · apply View.ext; intro s x y
    rw [Subsingleton.elim x y]
    exact iff_of_true (View.refl ..) (View.refl ..)
  · exact fun _ => rfl
  · exact fun _ => rfl
theorem pressure_convex (a b c : Graded K L X I)
    (hc₁ : c.coeff = a.coeff)
    (hc₂ : c.coeff = b.coeff)
    (hl₁ : c.label = a.label)
    (hl₂ : c.label = b.label)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (hr : ∀ x, c.row x = s • a.row x + t • b.row x)
    (ha : ∀ i, c.tap i = s • a.tap i + t • b.tap i)
    (hscore : ∀ d, c.score d ≤ s * a.score d + t * b.score d) :
    c.pressure p ≤ s * a.pressure p + t * b.pressure p := by
  refine pressure_le _ (fun n hn d h => ?_)
  have he₁ : c.sector n d = a.sector n d := by funext _; simp only [sector, hc₁]
  have he₂ : c.sector n d = b.sector n d := by funext _; simp only [sector, hc₂]
  let V := placed (c.label.center.map (fun z => (z, z))) (fun x => (a.row x, b.row x))
    (fun i => (a.tap i, b.tap i)) n d
  have hV₁ : V.map Prod.fst = a.sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map, hl₁]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have hV₂ : V.map Prod.snd = b.sectorView n d :=
    placed_map _ _ _ _ _ _ _ (by rw [View.map_map, hl₂]; exact View.map_id _)
      (fun _ => rfl) (fun _ => rfl)
  have hV : V.map (s • Prod.fst + t • Prod.snd) = c.sectorView n d := by
    refine placed_map _ _ _ _ _ _ _ ?_ (fun x => (hr x).symm) (fun i => (ha i).symm)
    rw [View.map_map]
    simp only [Function.comp_def, Pi.add_apply, Pi.smul_apply, ← add_smul, hst, one_smul]
    exact View.map_id _
  have hrate : c.rate p n d ≤ s * a.rate p n d + t * b.rate p n d := by
    rw [rate, rate, rate, cost, cost, cost, ← he₁, ← he₂, ← hV₁, ← hV₂, ← hV,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_add, mul_add,
      add_add_add_comm (s * _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add ((p.convexOn_cost V _).2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst)
      (hscore d)
  refine (EReal.coe_le_coe hrate).trans ?_
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (a.rate_le_pressure p hn (he₁ ▸ h)) (by exact_mod_cast hs))
    (mul_le_mul_of_nonneg_left (b.rate_le_pressure p hn (he₂ ▸ h)) (by exact_mod_cast ht))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
private theorem laws {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) :
    Laws p where
  prod := pressure_prod p
  finite := fun a h => pressure_finite p a h
  reindex := pressure_reindex p
  label := pressure_label p
  face := pressure_face p
  diagonal := pressure_diagonal p
  kernel := by
    intro L X I Y J _ _ _ _ _ a b R _ φ hv U hl hp hfin hcoeff η hscore
    exact pressure_kernel p a b φ hv U hl hp hfin hcoeff hscore
  kernel_copy := by
    intro L X I L' Y J _ _ _ _ _ _ a b R _ φ hv f B hf Q s g hl U hp hfin hcoeff η hscore
    exact Transform.pressure ⟨φ, hv, f, B, hf, s, g, hl, U, hp, hfin, hcoeff, hscore⟩ p
  convex := pressure_convex p
  translate := pressure_translate p
  wire := fun a x i h => pressure_wire p a x i h
theorem law : Law := ⟨laws⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
local instance _inst_graded_law : Graded.Law := Graded.law
private theorem laws {R K : Type} [CommRing R] [Field K]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t) : LawAt P t where
  press_empty := press_empty P t
  press_comap := press_comap P t
  press_prod T U w u := press_prod P t T U w u
  press_addRows T r w := press_addRows P t T r w ht
  press_mono := press_mono P ht
  press_convex := press_convex P t
  shift_le := shift_le P ht
  model_translate r a A s := model_translate P t r a A s
  affine_lower := affine_lower P t
  increment := increment P ht
  wire := wire P ht
theorem law : Law where
  at_scale := laws
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
theorem law : Law := @law_of_bose Bose.law
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end


theorem OMAFold.N9e4dba0423e1.sol_H1 : OMAFold.N9e4dba0423e1.H1 :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.law
end


-- === FOLDED CHILD H2 ===
section

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Exp ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open PowerSeries
open scoped MvPowerSeries.WithPiTopology
private lemma nonarch_of_linear (A : Type*) [Ring A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsLinearTopology A A] : NonarchimedeanRing A where
  is_nonarchimedean U hU := by
    obtain ⟨N, hN, h⟩ := (IsLinearTopology.hasBasis_open_submodule A).mem_iff.mp hU
    exact ⟨⟨N.toAddSubgroup, hN⟩, h⟩
private lemma sum_mul {A : Type*} [CommRing A] [UniformSpace A]
    [IsTopologicalRing A] [IsUniformAddGroup A] [IsLinearTopology A A] [T2Space A]
    {f g : PowerSeries A} {s t u : A}
    (sf : HasSum (fun n => coeff n f) s) (sg : HasSum (fun n => coeff n g) t)
    (su : HasSum (fun n => coeff n (f * g)) u) : u = s * t := by
  have := nonarch_of_linear A
  have h := sf.summable.mul_of_nonarchimedean sg.summable
  rw [← su.tsum_eq, ← sf.tsum_eq, ← sg.tsum_eq,
    sf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal sg.summable h]
  simp only [coeff_mul]
variable {R : Type*} [CommRing R] [Algebra ℚ R] {σ : Type*}
private lemma exp_sum [UniformSpace R] [DiscreteUniformity R]
    {f : MvPowerSeries σ R} (hf : HasSubst f) :
    HasSum (fun n => coeff n (rescale f (exp (MvPowerSeries σ R))))
      (subst f (exp R)) := by
  rw [← coe_substAlgHom hf, substAlgHom_eq_aeval]
  convert! hasSum_aeval hf.hasEval (exp R) using 1
  ext n : 1
  rw [coeff_rescale, ← map_exp (algebraMap R (MvPowerSeries σ R)), coeff_map,
    Algebra.smul_def, mul_comm]
theorem subst_exp_add {f g : MvPowerSeries σ R} (hf : HasSubst f) (hg : HasSubst g) :
    subst (f + g) (exp R) = subst f (exp R) * subst g (exp R) := by
  let : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  apply sum_mul (f := rescale f (exp (MvPowerSeries σ R)))
    (g := rescale g (exp (MvPowerSeries σ R))) (exp_sum hf) (exp_sum hg)
  rw [exp_mul_exp_eq_exp_add]
  exact exp_sum (hf.add hg)
omit [Algebra ℚ R] in
theorem subst_rescale (r : R) {f : MvPowerSeries σ R} (hf : HasSubst f)
    (g : PowerSeries R) :
    subst f (rescale r g) = subst (r • f) g := by
  rw [rescale_eq_subst, subst_comp_subst_apply (.smul_X' r) hf, subst_smul hf, subst_X hf]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Integral ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open MvPowerSeries
variable {K σ : Type*} [Field K]
def IntegralSeries (v : AbsoluteValue K ℝ) (x : MvPowerSeries σ K) : Prop :=
  ∀ d, v (coeff d x) ≤ 1
namespace IntegralSeries
variable {v : AbsoluteValue K ℝ} {x y : MvPowerSeries σ K}
lemma one : IntegralSeries v (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split <;> simp
private lemma sum_le_one (hv : IsNonarchimedean v) {ι : Type*} {f : ι → K} (s : Finset ι)
    (h : ∀ i, v (f i) ≤ 1) : v (∑ i ∈ s, f i) ≤ 1 :=
  Finset.sum_induction f (fun x => v x ≤ 1)
    (fun a b ha hb => (hv a b).trans (max_le ha hb)) (by simp) (fun i _ => h i)
lemma mul (hv : IsNonarchimedean v) (hx : IntegralSeries v x) (hy : IntegralSeries v y) :
    IntegralSeries v (x * y) := by
  classical
  intro d
  rw [coeff_mul]
  refine sum_le_one hv _ fun _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hx _)).trans (hy _)
lemma pow (hv : IsNonarchimedean v) (hx : IntegralSeries v x) (n : ℕ) :
    IntegralSeries v (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hv hx
lemma smul (hx : IntegralSeries v x) {a : K} (ha : v a ≤ 1) :
    IntegralSeries v (a • x) := by
  intro d
  rw [map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) ha).trans (hx _)
lemma rename [Finite σ] {τ : Type*} (hv : IsNonarchimedean v) (hx : IntegralSeries v x)
    (e : σ → τ) : IntegralSeries v (rename e x) := by
  intro d
  rw [coeff_rename]
  exact sum_le_one hv _ fun _ => hx _
lemma univariate {f : PowerSeries K} :
    IntegralSeries v f ↔ ∀ n, v (PowerSeries.coeff n f) ≤ 1 := by
  refine ⟨fun h n => h _, fun h d => ?_⟩
  rw [show d = Finsupp.single () (d ()) by ext; simp]
  exact h _
lemma subst (hv : IsNonarchimedean v) (hx : IntegralSeries v x)
    (hx' : PowerSeries.HasSubst x) {f : PowerSeries K} (hf : IntegralSeries v f) :
    IntegralSeries v (PowerSeries.subst x f) := by
  intro d
  rw [PowerSeries.coeff_subst hx', finsum_eq_sum _ (PowerSeries.coeff_subst_finite hx' f d)]
  refine sum_le_one hv _ fun i => ?_
  rw [smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (univariate.mp hf i)).trans (hx.pow hv i d)
end IntegralSeries
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Valuation ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {p : ℕ}
section
variable {K : Type*} [Field K]
lemma av_natCast_of_not_dvd (hp : p.Prime) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hv' : v p < 1) {n : ℕ} (hn : ¬p ∣ n) : v n = 1 := by
  refine le_antisymm (hv.apply_natCast_le_one) ?_
  by_contra! hvn
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).isCoprime
  have h : (a : K) * p + (b : K) * n = 1 := by
    simpa using congrArg (fun z : ℤ => (z : K)) hab
  apply lt_irrefl (1 : ℝ)
  calc
    1 = v ((a : K) * p + (b : K) * n) := by rw [h, map_one]
    _ ≤ max (v ((a : K) * p)) (v ((b : K) * n)) := hv _ _
    _ < 1 := by
      simp only [map_mul, max_lt_iff]
      have hbnd (z : ℤ) : v z ≤ 1 :=
        hv.apply_intCast_le_one
      exact ⟨(mul_le_of_le_one_left (v.nonneg _) (hbnd a)).trans_lt hv',
        (mul_le_of_le_one_left (v.nonneg _) (hbnd b)).trans_lt hvn⟩
variable [hp : Fact p.Prime]
lemma av_natCast {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    {n : ℕ} (hn : n ≠ 0) : v n = v p ^ padicValNat p n := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.cast_mul, map_mul, av_natCast_of_not_dvd hp.out hv hv'
    (Nat.not_dvd_ordCompl hp.out hn), mul_one, Nat.cast_pow, map_pow,
    Nat.factorization_def _ hp.out]
end
variable [hp : Fact p.Prime]
def defect (p j : ℕ) : ℝ := (j : ℝ) / ((p : ℝ) - 1) - padicValNat p j.factorial
lemma defect_nonneg (j : ℕ) : 0 ≤ defect p j := by
  by_cases hj : j = 0
  · simp [hj, defect]
  unfold defect
  rw [sub_nonneg, le_div_iff₀' (sub_pos.mpr (by exact_mod_cast hp.out.one_lt) :
    0 < (p : ℝ) - 1)]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le]
  exact_mod_cast (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hj).le
lemma defect_div (j : ℕ) :
    defect p j = defect p (j / p) + ((j % p : ℕ) : ℝ) / ((p : ℝ) - 1) := by
  unfold defect
  rw [← padicValNat_mul_div_factorial (p := p) j, padicValNat_factorial_mul,
    Nat.cast_add]
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hj : (j : ℝ) = p * ((j / p : ℕ) : ℝ) + ((j % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j p).symm
  field_simp [(sub_pos.mpr h).ne']
  linarith
lemma defect_le (ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    defect p j ≤ ε * j + 2 / ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases le_or_gt (j : ℝ) (2 / ε) with hj | hj
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hε.le (Nat.cast_nonneg _)))
      exact ((sub_le_self _ (Nat.cast_nonneg _)).trans
        (div_le_self (Nat.cast_nonneg _) (by linarith))).trans hj
    have hj0 : 0 < j := by exact_mod_cast lt_trans (by positivity : 0 < 2 / ε) hj
    have hm : ((j % p : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast Nat.mod_lt j hp.out.pos
    have hdiv : 2 * ((j / p : ℕ) : ℝ) ≤ j := by
      refine (mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg _)).trans ?_
      exact_mod_cast Nat.mul_div_le j p
    rw [defect_div]
    calc
      _ ≤ (ε * ((j / p : ℕ) : ℝ) + 2 / ε) + 1 :=
        add_le_add (ih _ (Nat.div_lt_self hj0 hp.out.one_lt))
          ((div_le_one (by linarith)).mpr (by linarith))
      _ ≤ _ := by
        have hk := mul_le_mul_of_nonneg_left hdiv hε.le
        linarith only [hk, (div_lt_iff₀ hε).mp hj]
variable {R K : Type} [CommRing R] [Field K] (D : LocalData R K p)
lemma log_pi (v : AbsoluteValue K ℝ) :
    Real.log (v D.pi) = Real.log (v p) / ((p : ℝ) - 1) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  apply (eq_div_iff (sub_pos.mpr h).ne').mpr
  rw [mul_comm]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.out.one_lt.le,
    ← Real.log_pow, ← map_pow, D.pi_spec, v.map_neg]
lemma log_s (v : AbsoluteValue K ℝ) :
    Real.log (v D.s) = -Real.log (v p) * (((p : ℝ) - 1) / (p : ℝ) ^ 2) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h := congrArg (fun x => Real.log (v x)) D.s_spec
  simp only [map_pow, Real.log_pow, map_inv₀, Real.log_inv, Nat.cast_sub hp.out.one_lt.le,
    Nat.cast_one, Nat.cast_pow] at h
  field_simp
  linarith only [h]
lemma log_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    Real.log (v (D.coeff j)) = defect p j * Real.log (v p) := by
  rw [coeff, map_div₀, Real.log_div (v.pos (pow_ne_zero _ D.pi_ne_zero)).ne'
    (v.pos (Nat.cast_ne_zero.mpr j.factorial_ne_zero)).ne', map_pow,
    av_natCast hv hv' j.factorial_ne_zero, Real.log_pow, Real.log_pow, log_pi, defect]
  ring
lemma av_coeff [CharZero K] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    (j : ℕ) :
    v (D.coeff j) ≤ 1 := by
  rw [← Real.log_nonpos_iff (v.nonneg _), D.log_coeff hv hv']
  exact mul_nonpos_of_nonneg_of_nonpos (defect_nonneg _) (Real.log_nonpos (v.nonneg _) hv'.le)
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.ArtinHasse ===
section
noncomputable section
open PowerSeries
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse
variable {p : ℕ} [hp : Fact p.Prime]
section Criterion
private lemma coeff_mul_leading {K : Type*} [CommRing K] (n : ℕ) (f g : PowerSeries K)
    (hz : ∀ i < n, coeff i f = 0) :
    coeff n (f * g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp
  · rintro ⟨i, j⟩ hij hn
    have hij : i + j = n := by simpa using hij
    rw [hz, zero_mul]
    simp only [Ne, Prod.mk.injEq] at hn
    omega
private lemma expand_zmod (f : PowerSeries (ZMod p)) :
    expand p hp.out.ne_zero f = f ^ p := by
  have h : map (frobenius (ZMod p) p) (expand p hp.out.ne_zero f) = f ^ p :=
    MvPowerSeries.map_frobenius_expand p hp.out.ne_zero
  rw [Subsingleton.elim (frobenius (ZMod p) p) (RingHom.id _), map_id] at h
  exact h
private lemma coeff_error {K : Type*} [CommRing K] {f g t : PowerSeries K}
    (h0 : constantCoeff f = 1)
    (heq : expand p hp.out.ne_zero f * g = f ^ p)
    {n : ℕ} (hn : 0 < n)
    (hl : ∀ i < n, coeff i (f - t) = 0) :
    coeff n (expand p hp.out.ne_zero t * g - t ^ p) = coeff n (f - t) * p := by
  have hz (i : ℕ) (hi : i ≤ n) : coeff i (expand p hp.out.ne_zero (f - t)) = 0 := by
    rw [coeff_expand]
    exact ite_eq_right_iff.mpr fun _ =>
      hl _ ((Nat.div_le_div_right hi).trans_lt (Nat.div_lt_self hn hp.out.one_lt))
  have h : coeff n (expand p hp.out.ne_zero (f - t) * g) = 0 := by
    rw [coeff_mul_leading _ _ _ (fun i hi => hz i hi.le), hz n le_rfl, zero_mul]
  rw [map_sub, sub_mul, heq, map_sub, sub_eq_zero] at h
  have ht : constantCoeff t = 1 := by
    symm
    simpa [sub_eq_zero, h0] using hl 0 hn
  rw [map_sub, ← h, ← map_sub, ← (Commute.all f t).mul_geom_sum₂,
    coeff_mul_leading _ _ _ hl]
  simp [h0, ht]
private theorem dwork {K A : Type*} [Field K] [CharZero K] [CommRing A]
    (φ : A →+* K) (r : A →+* ZMod p)
    (hr : ∀ a, r a = 0 → (p : A) ∣ a)
    {f : PowerSeries K} {g : PowerSeries A}
    (hg : map r g = 1)
    (h0 : constantCoeff f = 1)
    (heq : expand p hp.out.ne_zero f * map φ g = f ^ p)
    (n : ℕ) :
    ∃ a, φ a = coeff n f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨1, by simp [h0]⟩
    let t : PowerSeries A := mk fun i => if hi : i < n then (ih i hi).choose else 0
    have ht (i) (hi : i < n) : coeff i (f - map φ t) = 0 := by
      simp only [map_sub, coeff_map, t, coeff_mk, dif_pos hi, (ih i hi).choose_spec, sub_self]
    let E := expand p hp.out.ne_zero t * g - t ^ p
    have hE : map r E = 0 := by
      rw [show E = _ - _ from rfl, map_sub, map_mul, hg, map_pow, map_expand, expand_zmod,
        mul_one, sub_self]
    obtain ⟨a, ha⟩ := hr (coeff n E) (by rw [← coeff_map, hE, map_zero])
    refine ⟨a, mul_left_cancel₀ (Nat.cast_ne_zero (R := K) |>.mpr hp.out.ne_zero) ?_⟩
    calc
      _ = coeff n (map φ E) := by rw [coeff_map, ha, map_mul, map_natCast]
      _ = _ := by
        unfold E
        rw [map_sub, map_mul, map_pow, map_expand, coeff_error h0 heq hn ht, mul_comm]
        simp [t]
end Criterion
variable {K : Type*} [Field K]
variable (K) in
open scoped Classical in
def logSeries (q : ℕ) : PowerSeries K :=
  mk fun n => if ∃ j : ℕ, n = q ^ j then (n : K)⁻¹ else 0
open scoped Classical in
lemma coeff_logSeries (q n : ℕ) :
    coeff n (logSeries K q) = if ∃ j : ℕ, n = q ^ j then (n : K)⁻¹ else 0 :=
  coeff_mk _ _
lemma constantCoeff_logSeries (q : ℕ) : constantCoeff (logSeries K q) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_logSeries]
  simp
lemma hasSubst_logSeries (q : ℕ) : HasSubst (logSeries K q) :=
  .of_constantCoeff_zero' (constantCoeff_logSeries q)
variable [CharZero K]
variable (K) in
def series (q : ℕ) : PowerSeries K :=
  subst (logSeries K q) (exp K)
private lemma logSeries_eq :
    expand p hp.out.ne_zero (logSeries K p) + (p : K) • X = (p : K) • logSeries K p := by
  classical
  ext n
  rw [map_add, map_smul, map_smul, coeff_X]
  by_cases h : p ∣ n
  · have hn : n ≠ 1 := fun e => hp.out.not_dvd_one (e ▸ h)
    obtain ⟨m, rfl⟩ := h
    have he : (∃ j : ℕ, p * m = p ^ j) ↔ (∃ j : ℕ, m = p ^ j) := by
      constructor
      · rintro ⟨_ | j, hj⟩
        · rw [pow_zero] at hj; contradiction
        · rw [pow_succ'] at hj
          exact ⟨j, mul_left_cancel₀ hp.out.ne_zero hj⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j + 1, (pow_succ' ..).symm⟩
    rw [coeff_expand_mul, if_neg hn, smul_zero, add_zero, coeff_logSeries, coeff_logSeries]
    simp only [he]
    split
    · rw [Nat.cast_mul, mul_inv, smul_eq_mul,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
    · rw [smul_zero]
  · rw [coeff_expand_of_not_dvd _ _ _ h, zero_add, coeff_logSeries]
    by_cases hn : n = 1
    · subst n
      rw [if_pos rfl, if_pos ⟨0, (pow_zero _).symm⟩, Nat.cast_one, inv_one]
    · rw [if_neg hn, if_neg]
      rintro ⟨_ | j, rfl⟩
      · exact hn (pow_zero _)
      · exact h (dvd_pow_self _ (Nat.succ_ne_zero _))
private lemma series_eq :
    expand p hp.out.ne_zero (series K p) * rescale (p : K) (exp K) = (series K p) ^ p := by
  rw [series, ← subst_pow (hasSubst_logSeries _), exp_pow_eq_rescale_exp,
    subst_rescale _ (hasSubst_logSeries _), ← logSeries_eq,
    subst_exp_add (.of_constantCoeff_zero' (by rw [constantCoeff_expand,
      constantCoeff_logSeries])) (.smul_X' _), rescale_eq_subst, expand_apply,
      subst_comp_subst_apply (hasSubst_logSeries _) (.X_pow hp.out.ne_zero), expand_apply]
private lemma constantCoeff_series (q : ℕ) : constantCoeff (series K q) = 1 := by
  rw [series, constantCoeff_eq, constantCoeff_subst (hasSubst_logSeries _),
    finsum_eq_single _ 0]
  · simp
  · intro i hi
    rw [map_pow, ← constantCoeff_eq, constantCoeff_logSeries, zero_pow hi, smul_zero]
private lemma coeff_rescale_aux {A : Type*} [CommRing A] (φ : A →+* K) (r : A →+* ZMod p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : A))
    (n : ℕ) :
    ∃ a, φ a = coeff n (rescale (p : K) (exp K)) ∧ r a = coeff n 1 := by
  rw [coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, mul_one_div]
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨1, by simp⟩
  let k := n.factorial.factorization p
  let m := ordCompl[p] n.factorial
  have hk : k < n := (Nat.factorization_def _ hp.out).trans_lt
    (padicValNat_factorial_lt_of_ne_zero p hn.ne')
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp
    (hu m (Nat.not_dvd_ordCompl hp.out n.factorial_ne_zero))
  refine ⟨b * p ^ (n - k), ?_, ?_⟩
  · have h : n.factorial = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    rw [eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero), mul_comm,
      ← map_natCast φ, ← map_mul]
    rw [h, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc (m : A), hb, one_mul,
      ← pow_add, Nat.add_sub_of_le hk.le, map_pow, map_natCast]
  · rw [map_mul, map_pow, map_natCast, ZMod.natCast_self,
      zero_pow (Nat.sub_pos_of_lt hk).ne', mul_zero, coeff_one, if_neg hn.ne']
private lemma coeff_lift {A : Type*} [CommRing A] (φ : A →+* K) (r : A →+* ZMod p)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n : A)) (hr : ∀ a, r a = 0 → (p : A) ∣ a)
    (n : ℕ) :
    ∃ a, φ a = coeff n (series K p) := by
  choose g h₁ h₂ using coeff_rescale_aux φ r hu
  have hg : map φ (mk g) = rescale (p : K) (exp K) := by
    ext i; rw [coeff_map, coeff_mk, h₁]
  refine dwork (g := mk g) φ r hr ?_ (constantCoeff_series _) ?_ n
  · ext i; rw [coeff_map, coeff_mk, h₂]
  · rw [hg, series_eq]
theorem integral {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (hv' : v p < 1) (n : ℕ) :
    v (coeff n (series K p)) ≤ 1 := by
  let M : Submonoid ℤ :=
    { carrier := {z | v z = 1 ∧ IsUnit (z : ZMod p)}
      one_mem' := by simp
      mul_mem' := by
        rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩
        exact ⟨by rw [Int.cast_mul, map_mul, hx, hy, mul_one],
          by rw [Int.cast_mul]; exact hx'.mul hy'⟩ }
  let A := Localization M
  let φ : A →+* K :=
    IsLocalization.lift (M := M) (g := Int.castRingHom K) fun z => isUnit_iff_ne_zero.mpr <| by
      have h : v z.val = 1 := z.property.1
      exact fun he => zero_ne_one <| by rwa [show (z.val : K) = 0 from he, map_zero] at h
  let r : A →+* ZMod p :=
    IsLocalization.lift (M := M) (g := Int.castRingHom (ZMod p)) fun z => z.property.2
  have hu (m : ℕ) (hm : ¬p ∣ m) : IsUnit (m : A) := by
    have hm' : (m : ℤ) ∈ M := by
      constructor
      · rw [Int.cast_natCast]
        exact LocalData.av_natCast_of_not_dvd hp.out hv hv' hm
      · rw [Int.cast_natCast, isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
        exact hm
    simpa using IsLocalization.map_units A (⟨_, hm'⟩ : M)
  have hr (a) (ha : r a = 0) : (p : A) ∣ a := by
    obtain ⟨⟨b, d⟩, h⟩ := IsLocalization.surj M a
    have hb : (p : ℤ) ∣ b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← map_intCast r]
      simp only [eq_intCast] at h
      rw [← h, map_mul, ha, zero_mul]
    rw [← (IsLocalization.map_units A d).dvd_mul_right, h]
    simpa using map_dvd (algebraMap ℤ A) hb
  obtain ⟨a, ha⟩ := coeff_lift φ r hu hr n
  obtain ⟨⟨b, d⟩, h⟩ := IsLocalization.surj M a
  have hvd : v (d.val : K) = 1 := d.property.1
  have he := congrArg (fun z => v (φ z)) h
  simp only [eq_intCast, map_mul, ha, map_intCast, hvd, mul_one] at he
  rw [he]
  exact hv.apply_intCast_le_one
end OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinHasse
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Dwork ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open PowerSeries
variable {R K : Type} [CommRing R] [Field K] [CharZero K] {p : ℕ} [hp : Fact p.Prime]
  (D : LocalData R K p) {v : AbsoluteValue K ℝ}
lemma integral_exp_zero (hv : IsNonarchimedean v) (hv' : v p < 1) :
    IntegralSeries v (D.exp 0) := by
  refine IntegralSeries.univariate.mpr fun j => ?_
  rw [D.coeff_exp, pow_zero, one_pow, mul_one]
  exact D.av_coeff hv hv' j
lemma av_p_mul_s_pow (hv' : v p < 1) {n : ℕ} (hn : n ≤ p) : v (p * D.s ^ n) ≤ 1 := by
  rw [← Real.log_nonpos_iff (v.nonneg _), map_mul,
    Real.log_mul (v.pos (Nat.cast_ne_zero.mpr hp.out.ne_zero)).ne'
      (v.pos (pow_ne_zero _ D.s_ne_zero)).ne',
    map_pow, Real.log_pow, D.log_s, neg_mul, mul_neg, ← sub_eq_add_neg,
    mul_left_comm (n : ℝ), ← mul_one_sub]
  refine mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (v.nonneg _) hv'.le) ?_
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [sub_nonneg, ← mul_div_assoc, div_le_one (sq_pos_of_pos hp0), sq]
  exact mul_le_mul (by exact_mod_cast hn) (by linarith)
    (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le)) hp0.le
private lemma slope (w : AbsoluteValue K ℝ) :
    (p : ℝ) ^ 2 * Real.log (w (D.pi * D.s)) =
      Real.log (w D.pi) + 2 * Real.log (w p) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [map_mul, Real.log_mul (w.pos D.pi_ne_zero).ne' (w.pos D.s_ne_zero).ne',
    D.log_pi, D.log_s]
  have hp0 := lt_trans zero_lt_one hp1
  field_simp [(sub_pos.mpr hp1).ne']
  ring
omit [CharZero K] in
private lemma log_pi_nonpos (hv' : v p < 1) : Real.log (v D.pi) ≤ 0 := by
  rw [D.log_pi]
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (v.nonneg _) hv'.le)
    (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le))
private lemma av_alpha (hv' : v p < 1) : v (D.pi * D.s) ≤ 1 := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [← Real.log_nonpos_iff (v.nonneg _),
    ← mul_le_mul_iff_right₀ (sq_pos_of_pos hp0), slope]
  linarith only [log_pi_nonpos D hv', Real.log_nonpos (v.nonneg _) hv'.le]
private lemma slope_large (hv' : v p < 1) (j : ℕ) (hj : 2 ≤ j) :
    (p : ℝ) ^ j * Real.log (v (D.pi * D.s)) ≤
      Real.log (v D.pi) + j * Real.log (v p) := by
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  induction j, hj using Nat.le_induction with
  | base => rw [slope, Nat.cast_ofNat]
  | succ j hj ih =>
    rw [pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)).trans ?_
    rw [mul_add, ← mul_assoc (p : ℝ) j]
    refine add_le_add ?_ (mul_le_mul_of_nonpos_right ?_ (Real.log_nonpos (v.nonneg _) hv'.le))
    · exact (mul_le_mul_of_nonpos_right (by linarith : 1 ≤ (p : ℝ))
        (log_pi_nonpos D hv')).trans_eq (one_mul _)
    · have hj' : 2 ≤ (j : ℝ) := by exact_mod_cast hj
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg j)]
private lemma av_term (hv' : v p < 1) (j : ℕ) (hj : 2 ≤ j) :
    v (D.pi⁻¹ * ((D.pi * D.s) ^ (p ^ j) * ((p : K) ^ j)⁻¹)) ≤ 1 := by
  have h1 := pow_ne_zero j (Nat.cast_ne_zero (R := K) |>.mpr hp.out.ne_zero)
  have h2 := pow_ne_zero (p ^ j) (mul_ne_zero D.pi_ne_zero D.s_ne_zero)
  rw [← Real.log_nonpos_iff (v.nonneg _), map_mul,
    Real.log_mul (v.pos (inv_ne_zero D.pi_ne_zero)).ne'
      (v.pos (mul_ne_zero h2 (inv_ne_zero h1))).ne',
    map_mul, Real.log_mul (v.pos h2).ne' (v.pos (inv_ne_zero h1)).ne',
    map_inv₀, map_inv₀, map_pow, map_pow, Real.log_inv, Real.log_inv,
    Real.log_pow, Real.log_pow, Nat.cast_pow]
  linarith only [slope_large D hv' j hj]
private def principal : PowerSeries K :=
  (D.pi * D.s) • X - (D.pi * D.s ^ p) • X ^ p
private def tail : PowerSeries K :=
  D.pi⁻¹ • (principal D - rescale (D.pi * D.s) (ArtinHasse.logSeries K p))
private lemma coeff_p :
    (D.pi * D.s) ^ p * (p : K)⁻¹ = -(D.pi * D.s ^ p) := by
  have h : D.pi ^ p = -p * D.pi := by
    rw [← D.pi_spec, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  rw [mul_pow, h, ← div_eq_mul_inv, div_eq_iff (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  ring
private lemma tail_integral (hv' : v p < 1) : IntegralSeries v (tail D) := by
  refine IntegralSeries.univariate.mpr fun n => ?_
  simp only [tail, principal, map_smul, map_sub, coeff_X, coeff_X_pow, smul_eq_mul,
    coeff_rescale, ArtinHasse.coeff_logSeries]
  by_cases hn : n = 1
  · subst n
    rw [if_pos rfl, if_neg hp.out.one_lt.ne, if_pos ⟨0, (pow_zero _).symm⟩]
    simp
  by_cases hp' : n = p
  · rw [if_neg hn, if_pos hp', if_pos ⟨1, hp'.trans (pow_one _).symm⟩,
      hp', coeff_p]
    simp
  rw [if_neg hn, if_neg hp', mul_zero, mul_zero, sub_zero, zero_sub, mul_neg, v.map_neg]
  split
  · next h =>
      obtain ⟨j, rfl⟩ := h
      rw [Nat.cast_pow]
      apply av_term D hv'
      match j with
      | 0 => exact (hn (pow_zero _)).elim
      | 1 => exact (hp' (pow_one _)).elim
      | _+2 => omega
  · simp
omit [CharZero K] [Fact p.Prime] in
private lemma coeff_zero_log :
    constantCoeff (rescale (D.pi * D.s) (ArtinHasse.logSeries K p)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
    ArtinHasse.constantCoeff_logSeries, mul_zero]
omit [CharZero K] in
private lemma hasSubst_tail : HasSubst (tail D) := by
  apply HasSubst.of_constantCoeff_zero'
  simp [tail, principal, PowerSeries.smul_eq_C_mul, coeff_zero_log, hp.out.ne_zero]
lemma dwork_integral (hv : IsNonarchimedean v) (hv' : v p < 1) :
    IntegralSeries v (subst ((D.pi * D.s) • (X : PowerSeries K)
      - (D.pi * D.s ^ p) • X ^ p) (PowerSeries.exp K)) := by
  have h : principal D = rescale (D.pi * D.s) (ArtinHasse.logSeries K p) + D.pi • tail D := by
    rw [tail, smul_smul, mul_inv_cancel₀ D.pi_ne_zero, one_smul, add_sub_cancel]
  change IntegralSeries v (subst (principal D) _)
  rw [h, subst_exp_add (.of_constantCoeff_zero' (coeff_zero_log D))
    ((hasSubst_tail D).smul' D.pi)]
  apply IntegralSeries.mul hv
  · have he : subst (rescale (D.pi * D.s) (ArtinHasse.logSeries K p)) (PowerSeries.exp K) =
        rescale (D.pi * D.s) (ArtinHasse.series K p) := by
      rw [rescale_eq_subst, rescale_eq_subst, ArtinHasse.series,
        subst_comp_subst_apply (ArtinHasse.hasSubst_logSeries _) (.smul_X' _)]
    rw [he]
    refine IntegralSeries.univariate.mpr fun n => ?_
    rw [coeff_rescale, map_mul, map_pow]
    exact (mul_le_of_le_one_left (v.nonneg _) (pow_le_one₀ (v.nonneg _) (av_alpha D hv'))).trans
      (ArtinHasse.integral hv hv' _)
  · rw [← subst_rescale _ (hasSubst_tail D)]
    have e := D.integral_exp_zero hv hv'
    rw [exp, pow_zero, mul_one] at e
    exact (tail_integral D hv').subst hv (hasSubst_tail D) e
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Coeff ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
open MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
variable {I σ K : Type*}
section
variable [CommRing K] [Fintype I]
private lemma coeff_sum_X_pow (r : I →₀ ℕ) (n : ℕ) :
    coeff r ((∑ i : I, X i : MvPowerSeries I K) ^ n) =
      if r.degree = n then (r.multinomial : K) else 0 := by
  have h := MvPolynomial.coeff_sum_X_pow_of_fintype (R := K) r n
  rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum] at h
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
    apply_ite Nat.cast, Nat.cast_zero] at h
  exact h
private lemma coeff_share_pow (r : I →₀ ℕ) (d : ℕ) (z : K) :
    coeff r ((C z - ∑ i : I, X i) ^ d) =
      if r.degree ≤ d then
        (-1) ^ r.degree * r.multinomial * z ^ (d - r.degree) * d.choose r.degree
      else 0 := by
  rw [sub_eq_neg_add, add_pow, map_sum]
  have h (i : ℕ) :
      coeff r ((-(∑ i : I, (X i : MvPowerSeries I K))) ^ i *
        C z ^ (d - i) * (d.choose i : MvPowerSeries I K)) =
      if i = r.degree then
        (-1) ^ i * r.multinomial * z ^ (d - i) * d.choose i else 0 := by
    rw [neg_pow, show (-1 : MvPowerSeries I K) = C (-1) by simp, ← map_pow C, ← map_pow C,
      ← map_natCast C,
      coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_sum_X_pow]
    by_cases hi : i = r.degree <;> simp [hi, Eq.comm]
  simp_rw [h]
  simp
end
section
variable [Finite σ] [CommRing K]
lemma coeff_subst_mul_fresh (f : PowerSeries K) (x : MvPowerSeries σ K) (n : ℕ) :
    coeff (Finsupp.single () n) (sumEquivRight
      (PowerSeries.subst (rename Sum.inl x * X (Sum.inr ())) f)) =
      C ((PowerSeries.coeff n) f) * x ^ n := by
  classical
  have ha : PowerSeries.HasSubst (rename Sum.inl x * X (Sum.inr ())) := by
    simp [PowerSeries.HasSubst]
  ext s
  rw [coeff_sumEquivRight, PowerSeries.coeff_subst ha, finsum_eq_single _ n]
  · rw [← coeff_sumEquivRight, map_pow, map_mul, sumEquivRight_X_inr, sumEquivRight_rename_inl,
      mul_pow, ← map_pow C, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, coeff_C_mul,
      smul_eq_mul]
  · intro j hj
    rw [← coeff_sumEquivRight, map_pow, map_mul, sumEquivRight_X_inr, sumEquivRight_rename_inl,
      mul_pow, ← map_pow C, coeff_C_mul, coeff_X_pow]
    simp [hj.symm]
private lemma coeff_mul_fresh_pow (f : MvPowerSeries Unit K) (m n : ℕ) :
    coeff (Finsupp.single () n) (f * X () ^ m) =
      if m ≤ n then coeff (Finsupp.single () (n - m)) f else 0 := by
  rw [X_pow_eq, coeff_mul_monomial]
  simp
end
variable [Fintype I] [Field K] [CharZero K]
private lemma exchange_scalar (q : K) (r : I →₀ ℕ) (d : ℕ) (hr : r.degree ≤ d) :
    q ^ d / d.factorial * ((-1) ^ r.degree * r.multinomial * d.choose r.degree) =
      (∏ i, (-q) ^ r i / (r i).factorial) *
        (q ^ (d - r.degree) / (d - r.degree).factorial) := by
  have hrfl : (d.choose r.degree : K) * (r.degree.factorial : K) *
      ((d - r.degree).factorial : K) = (d.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  have ht : (∏ i, ((r i).factorial : K)) * (r.multinomial : K) =
      (r.degree.factorial : K) := by
    rw [Finsupp.degree_eq_sum, Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    exact_mod_cast Nat.multinomial_spec Finset.univ (⇑r)
  have hq : q ^ d = q ^ r.degree * q ^ (d - r.degree) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  have h (n : ℕ) : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hg : (∏ i, ((r i).factorial : K)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => h _
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, neg_pow, hq]
  field_simp [h]
  rw [← hrfl, ← ht]
  ring
theorem exchange_coeff [Finite σ]
    (x g : MvPowerSeries σ K) (q : K) (r : I →₀ ℕ) (d : ℕ) (s : σ →₀ ℕ) :
    (q ^ d / d.factorial) *
      coeff (sumIndex (s, r))
        (rename Sum.inl g * (rename Sum.inl x - ∑ i, X (Sum.inr i)) ^ d) =
    (∏ i, (-q) ^ r i / (r i).factorial) *
      coeff (sumIndex (s, Finsupp.single () d))
        (rename Sum.inl g *
          (PowerSeries.subst (rename Sum.inl x * X (Sum.inr ()))
            (PowerSeries.rescale q (PowerSeries.exp K)) *
          ∏ i, X (Sum.inr ()) ^ r i)) := by
  rw [← coeff_sumEquivRight, ← coeff_sumEquivRight]
  simp only [map_mul, map_sub, map_sum, map_prod, map_pow, sumEquivRight_rename_inl,
    sumEquivRight_X_inr]
  rw [coeff_C_mul, coeff_share_pow, coeff_C_mul, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_eq_sum, coeff_mul_fresh_pow, coeff_subst_mul_fresh,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  split
  · next hr =>
      rw [map_div₀, map_one, map_natCast, ← mul_div_assoc, mul_one]
      rw [← coeff_C_mul, ← coeff_C_mul]
      congr 1
      rw [mul_left_comm _ g, mul_left_comm (C (∏ _i, _)) g]
      congr 1
      rw [← mul_assoc (C (∏ _i, _)), ← map_mul, ← exchange_scalar _ _ _ hr]
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one]
      ring
  · simp
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Basic ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped Pointwise RealInnerProductSpace
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma ae_norm_angular : ∀ᵐ x ∂angular, ‖x‖ = 1 := by
  rw [angular_def]
  apply Measure.ae_smul_measure
  rw [ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  exact .of_forall fun x => mem_sphere_zero_iff_norm.mp x.property
lemma _root_.Continuous.integrable_angular {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} (hf : Continuous f) : Integrable f angular := by
  have h : ∀ᵐ x ∂angular, x ∈ Metric.sphere (0 : Plane) 1 :=
    ae_norm_angular.mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
  rw [← Measure.restrict_eq_self_of_ae_mem h]
  exact hf.continuousOn.integrableOn_compact (isCompact_sphere _ _)
lemma angular_univ : angular Set.univ = ENNReal.ofReal Real.pi := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe .univ,
    Set.preimage_univ, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_two]
  simp [Plane, smul_eq_mul, ← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma angular_real_univ : angular.real Set.univ = Real.pi := by
  rw [Measure.real, angular_univ, ENNReal.toReal_ofReal Real.pi_pos.le]
lemma angular_pos {s : Set Plane} (hs : IsOpen s) {x : Plane} (hx : x ∈ s)
    (hx' : ‖x‖ = 1) : 0 < angular s := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs.measurableSet,
    smul_eq_mul]
  exact ENNReal.mul_pos (by simp) ((hs.preimage continuous_subtype_val).measure_pos _
    ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx'⟩, hx⟩).ne'
lemma angular_apply {s : Set Plane} (hs : MeasurableSet s) :
    angular s = volume (Set.Ioo (0 : ℝ) 1 • (s ∩ Metric.sphere 0 1)) := by
  rw [angular_def, Measure.smul_apply, Measure.map_apply measurable_subtype_coe hs,
    Measure.toSphere_apply' volume (measurable_subtype_coe hs), smul_eq_mul,
    Set.image_preimage_eq_inter_range, Subtype.range_val, ← mul_assoc]
  simp [Plane]
  rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma measurePreserving_angular (g : Plane ≃ₗᵢ[ℝ] Plane) : MeasurePreserving g angular angular := by
  have hg := g.measurePreserving.measurable
  refine ⟨hg, ?_⟩
  ext s hs
  rw [Measure.map_apply hg hs, angular_apply (hg hs), angular_apply hs,
    ← g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding
      (Set.Ioo (0 : ℝ) 1 • (s ∩ _))]
  congr 1
  ext x
  rw [Set.mem_smul, Set.mem_preimage, Set.mem_smul]
  constructor
  · rintro ⟨r, hr, y, ⟨hy, hy'⟩, rfl⟩
    exact ⟨r, hr, g y, ⟨hy, by simpa using hy'⟩, (map_smul _ _ _).symm⟩
  · rintro ⟨r, hr, y, h, e⟩
    obtain ⟨y, rfl⟩ := g.surjective y
    exact ⟨_, hr, _, by simpa using h, g.injective (by rwa [map_smul])⟩
private lemma angular_real_strip_fst {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |x 0| ≤ a} ≤ 4 * a := by
  rw [Measure.real, angular_apply (measurableSet_le (by fun_prop) measurable_const)]
  let b : Fin 2 → ℝ := ![a, 1]
  have mbox : MeasurableSet (Set.univ.pi fun i => Set.Icc (-b i) (b i)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [show 4 * a = (a - -a) * (1 - -1) by ring]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) (by norm_num)) ?_
  rw [ENNReal.ofReal_mul (by linarith)]
  calc
    _ ≤ volume (WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Icc (-b i) (b i) : Set Plane) := by
      apply measure_mono
      intro x hx
      obtain ⟨r, ⟨hr, hr'⟩, y, ⟨hy, hy'⟩, rfl⟩ := Set.mem_smul.mp hx
      intro i _
      change -(b i) ≤ (r • y) i ∧ _
      rw [← abs_le, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
      refine (mul_le_of_le_one_left (abs_nonneg _) hr'.le).trans ?_
      fin_cases i
      · exact hy
      · exact (y.norm_apply_le _).trans_eq (mem_sphere_zero_iff_norm.mp hy')
    _ = _ := by
      rw [(PiLp.volume_preserving_ofLp _).measure_preimage mbox.nullMeasurableSet, volume_pi_pi,
        Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc]
      rfl
lemma angular_real_strip_le {v : Plane} (hv : 1 ≤ ‖v‖) {a : ℝ} (ha : 0 ≤ a) :
    angular.real {x | |⟪v, x⟫| ≤ a} ≤ 4 * a := by
  let w : Plane := EuclideanSpace.single 0 ‖v‖
  let g := (ℝ ∙ (w - v))ᗮ.reflection
  have hg : g w = v := Submodule.reflection_sub (by simp [w])
  rw [← (measurePreserving_angular g).measureReal_preimage
    (measurableSet_le (by fun_prop) measurable_const).nullMeasurableSet]
  refine le_trans (measureReal_mono ?_) (angular_real_strip_fst ha)
  intro x hx
  change |⟪v, g x⟫| ≤ a at hx
  refine (le_mul_of_one_le_left (abs_nonneg _) hv).trans ?_
  rw [← hg, LinearIsometryEquiv.inner_map_map] at hx
  simpa [w, EuclideanSpace.inner_single_left, abs_mul] using hx
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Polar ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
lemma lintegral_polar {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ∫⁻ θ, ∫⁻ r in Set.Ioi (0 : ℝ),
      2 * ENNReal.ofReal r * f (r • θ) ∂volume ∂angular := by
  let e := homeomorphUnitSphereProd Plane
  let F := fun z => f (e.symm z).val
  have he := (volume : Measure Plane).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ Plane - 1 = 1 by simp [Plane]] at he
  have hF : Measurable F := by unfold F; fun_prop
  have H := he.lintegral_comp hF
  simp only [F, e, Homeomorph.symm_apply_apply] at H
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    at H
  rw [H, lintegral_prod _ hF.aemeasurable, angular_def, lintegral_smul_measure,
    lintegral_map (by fun_prop) measurable_subtype_coe, smul_eq_mul,
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun θ => ?_
  change ∫⁻ r : Set.Ioi (0 : ℝ), f (r.val • θ.val) ∂Measure.volumeIoiPow 1 = _
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply, pow_one]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal r * f (r • θ.val)),
    ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun r => ?_
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
lemma polar_density {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hrel : ∀ r : ℝ, 0 < r → 2 * r * g r = h r) :
    (volume : Measure Plane).withDensity (fun x => ENNReal.ofReal (g ‖x‖)) =
      (angular.prod ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (h r)))).map (fun x => x.2 • x.1) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    lintegral_polar (by fun_prop), lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_norm_angular] with θ hθ
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hθ, mul_one]
  rw [← hrel _ hr, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_ofNat, ← mul_assoc]
lemma radial_eq_density :
    radial = volume.withDensity (fun x => ENNReal.ofReal (2 * ‖x‖ ^ 3)⁻¹) := by
  rw [radial_def]
  refine (polar_density (g := fun r => (2 * r ^ 3)⁻¹) (by fun_prop) (by fun_prop) ?_).symm
  intro r hr
  field_simp
instance : SigmaFinite radial := by
  rw [radial_eq_density]
  infer_instance
lemma radial_ac : radial ≪ volume := by
  rw [radial_eq_density]
  exact withDensity_absolutelyContinuous _ _
open scoped RealInnerProductSpace in
lemma ae_inner_ne_radial (v : Plane) {b : ℝ} (hb : b ≠ 0) :
    ∀ᵐ x ∂radial, ⟪v, x⟫ ≠ b := by
  rw [ae_iff]
  simp only [not_not, ne_eq]
  apply radial_ac
  let s : AffineSubspace ℝ Plane := ⟨{x | ⟪v, x⟫ = b}, by
    intro c x y z hx hy hz
    rw [Set.mem_ofPred] at hx hy hz ⊢
    rw [vsub_eq_sub, vadd_eq_add, inner_add_right, real_inner_smul_right, inner_sub_right,
      hx, hy, hz, sub_self, mul_zero, zero_add]⟩
  refine Measure.addHaar_affineSubspace _ s fun h => ?_
  have : (0 : Plane) ∈ s := by simp [h]
  exact hb ((show ⟪v, (0 : Plane)⟫ = b from this).symm.trans (inner_zero_right _))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Radial ===
section
section
open MeasureTheory OAI.NumberTheory.Transcendence.Tensor
open scoped ENNReal
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
instance : SigmaFinite rayMeasure := by unfold rayMeasure; infer_instance
lemma ae_pos_ray : ∀ᵐ r ∂rayMeasure, 0 < r :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
lemma setIntegral_ray {s : Set ℝ} (hs : MeasurableSet s) (hpos : s ⊆ Set.Ioi 0)
    (f : ℝ → ℝ) :
    ∫ r in s, f r ∂rayMeasure = ∫ r in s, (r ^ 2)⁻¹ * f r := by
  rw [rayMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs, Measure.restrict_restrict hs,
    Set.inter_eq_self_of_subset_left hpos]
  simp [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _))]
lemma rayMeasure_Ioi {a : ℝ} (ha : 0 < a) :
    rayMeasure (Set.Ioi a) = ENNReal.ofReal a⁻¹ := by
  have h : rayMeasure.real (Set.Ioi a) = a⁻¹ := by
    have key := setIntegral_ray measurableSet_Ioi (Set.Ioi_subset_Ioi ha.le) (fun _ => 1)
    simp only [mul_one, setIntegral_const, smul_eq_mul] at key
    rw [key]
    convert! integral_Ioi_rpow_of_lt (a := -2) (by norm_num) ha using 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [Real.rpow_neg (ha.trans hx).le, Real.rpow_ofNat]
    · norm_num
      rw [Real.rpow_neg ha.le, Real.rpow_one]
  have fin : rayMeasure (Set.Ioi a) ≠ ∞ := by
    intro he
    rw [Measure.real, he, ENNReal.toReal_top] at h
    exact (inv_pos.mpr ha).ne h
  rw [← h, Measure.real, ENNReal.ofReal_toReal fin]
lemma radial_tail {ρ : Plane → ℝ} (hc : Continuous ρ)
    (hom : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x) {a : ℝ} (ha : 0 < a) :
    radial {x | a < ρ x} = ENNReal.ofReal ((∫ x, max (ρ x) 0 ∂angular) / a) := by
  have ms := measurableSet_lt (measurable_const (a := a)) hc.measurable
  rw [radial_def, Measure.map_apply (by fun_prop) ms, Measure.prod_apply (ms.preimage (by fun_prop)),
    ← integral_div,
    ofReal_integral_eq_lintegral_ofReal (Continuous.integrable_angular (by fun_prop))
      (.of_forall fun _ => div_nonneg (le_max_right _ _) ha.le)]
  refine lintegral_congr fun x => ?_
  change rayMeasure {r | a < ρ (r • x)} = ENNReal.ofReal (max (ρ x) 0 / a)
  rcases le_or_gt (ρ x) 0 with h | h
  · rw [max_eq_right h, zero_div, ENNReal.ofReal_zero, ← measure_empty (μ := rayMeasure)]
    refine measure_congr ?_
    filter_upwards [ae_pos_ray] with r hr
    have : ¬ a < ρ (r • x) := by
      rw [hom r hr]
      exact not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hr.le h).trans ha.le)
    exact eq_false this
  · rw [max_eq_left h.le, ← inv_div, ← rayMeasure_Ioi (div_pos ha h)]
    refine measure_congr ?_
    filter_upwards [ae_pos_ray] with r hr
    change (a < ρ (r • x)) = (a / ρ x < r)
    rw [hom r hr, div_lt_iff₀ h]
open scoped Topology in
lemma radial_lt_top {s : Set Plane} (hs : sᶜ ∈ 𝓝 (0 : Plane)) : radial s < ∞ := by
  obtain ⟨a, ha, h⟩ := Metric.mem_nhds_iff.mp hs
  have sub : s ⊆ {x | a / 2 < ‖x‖} := by
    intro x hx
    by_contra! hn
    have : ‖x‖ < a := (le_of_not_gt hn).trans_lt (half_lt_self ha)
    exact h (Metric.mem_ball.mpr (by rwa [dist_zero_right])) hx
  refine (measure_mono sub).trans_lt ?_
  rw [radial_tail continuous_norm (by
    intro r hr x; rw [norm_smul, Real.norm_of_nonneg hr.le]) (half_pos ha)]
  exact ENNReal.ofReal_lt_top
lemma integrable_radial_iff {f : Plane → ℝ} (hf : Measurable f) :
    Integrable f radial ↔
      (∀ᵐ θ ∂angular, Integrable (fun r => f (r • θ)) rayMeasure) ∧
      Integrable (fun θ => ∫ r, ‖f (r • θ)‖ ∂rayMeasure) angular := by
  rw [radial_def, integrable_map_measure hf.aestronglyMeasurable (by fun_prop),
    integrable_prod_iff (by exact (hf.comp (by fun_prop)).aestronglyMeasurable)]
  rfl
lemma integral_radial_aux {f : Plane → ℝ} (hf : Integrable f radial) :
    Integrable (fun θ => ∫ r, f (r • θ) ∂rayMeasure) angular ∧
      (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular := by
  rw [radial_def] at hf ⊢
  have h := (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mp hf
  exact ⟨h.integral_prod_left,
    (integral_map (by fun_prop) hf.aestronglyMeasurable).trans (integral_prod _ h)⟩
lemma integral_radial {f : Plane → ℝ} (hf : Integrable f radial) :
    (∫ x, f x ∂radial) = ∫ θ, ∫ r, f (r • θ) ∂rayMeasure ∂angular :=
  (integral_radial_aux hf).2
lemma setIntegral_Icc_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ r in Set.Icc a b, r ∂rayMeasure = Real.log b - Real.log a := by
  rw [setIntegral_ray measurableSet_Icc (fun r hr => ha.trans_le hr.1)]
  simp_rw [show ∀ r : ℝ, (r ^ 2)⁻¹ * r = r⁻¹ from fun r => by
    by_cases h : r = 0
    · simp [h]
    · field_simp]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab), Real.log_div (ha.trans_le hab).ne' ha.ne']
lemma integrableOn_Icc_ray {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r => r) (Set.Icc a b) rayMeasure := by
  refine IntegrableOn.of_bound ?_ (by fun_prop) b ?_
  · have : Set.Icc a b ⊆ Set.Ioi (a / 2) := fun _ h => (half_lt_self ha).trans_le h.1
    refine (measure_mono this).trans_lt ?_
    rw [rayMeasure_Ioi (half_pos ha)]
    exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    simpa [Real.norm_of_nonneg (ha.le.trans hr.1)] using hr.2
private lemma shell_ray {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0)
    (x : Plane) :
    let g := (ρ ⁻¹' Set.Icc a b).indicator f
    Integrable (fun r => g (r • x)) rayMeasure ∧
      (∫ r, g (r • x) ∂rayMeasure) = (Real.log b - Real.log a) * f x := by
  classical
  intro g
  obtain h | h := le_or_gt (ρ x) 0
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure] 0 := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hf r hr, hf0 x h]
    refine ⟨(integrable_zero _ _ _).congr he.symm, ?_⟩
    rw [integral_congr_ae he, hf0 x h]
    simp
  · have he : (fun r => g (r • x)) =ᵐ[rayMeasure]
        (Set.Icc (a / ρ x) (b / ρ x)).indicator (fun r => r * f x) := by
      filter_upwards [ae_pos_ray] with r hr
      simp [g, Set.indicator_apply, hρ r hr, hf r hr, div_le_iff₀ h, le_div_iff₀ h]
    constructor
    · refine Integrable.congr ((integrable_indicator_iff measurableSet_Icc).mpr ?_) he.symm
      exact (integrableOn_Icc_ray (div_pos ha h)).mul_const _
    · rw [integral_congr_ae he, integral_indicator measurableSet_Icc,
        integral_mul_const, setIntegral_Icc_ray (div_pos ha h)
          (div_le_div_of_nonneg_right hab h.le),
        Real.log_div (ha.trans_le hab).ne' h.ne', Real.log_div ha.ne' h.ne',
        sub_sub_sub_cancel_right]
lemma shell_integral_of_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ρ f : Plane → ℝ} (mρ : Measurable ρ) (mf : Measurable f) (if' : Integrable f angular)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular := by
  let h := shell_ray ha hab hρ hf hf0
  have ms := mρ (measurableSet_Icc (a := a) (b := b))
  have hi : Integrable ((ρ ⁻¹' Set.Icc a b).indicator f) radial := by
    rw [integrable_radial_iff (mf.indicator ms)]
    refine ⟨.of_forall fun x => (h x).1, ?_⟩
    refine (if'.norm.const_mul (Real.log b - Real.log a)).congr (.of_forall fun x => ?_)
    simpa only [norm_indicator_eq_indicator_norm] using (shell_ray ha hab (f := fun x => ‖f x‖) hρ
      (fun r hr x => by rw [hf r hr, norm_mul, Real.norm_of_nonneg hr.le])
      (fun x hx => by rw [hf0 x hx, norm_zero]) x).2.symm
  refine ⟨(integrable_indicator_iff ms).mp hi, ?_⟩
  rw [← integral_indicator ms, integral_radial hi, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => (h x).2)
lemma shell_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ρ f : Plane → ℝ}
    (cρ : Continuous ρ) (cf : Continuous f)
    (hρ : ∀ r : ℝ, 0 < r → ∀ x, ρ (r • x) = r * ρ x)
    (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r * f x)
    (hf0 : ∀ x, ρ x ≤ 0 → f x = 0) :
    IntegrableOn f (ρ ⁻¹' Set.Icc a b) radial ∧
      (∫ x in ρ ⁻¹' Set.Icc a b, f x ∂radial) =
        (Real.log b - Real.log a) * ∫ x, f x ∂angular :=
  shell_integral_of_integrable ha hab cρ.measurable cf.measurable cf.integrable_angular hρ hf hf0
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Radial ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Real Set Filter MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open BoseMeasure
private theorem vertical {r : ℝ} (hr : 0 < r) :
    ∫⁻ x : ℝ, ENNReal.ofReal (1 / (π * (r ^ 2 + x ^ 2) ^ 2)) =
      ENNReal.ofReal (1 / (2 * r ^ 3)) := by
  have hd x := ((hasDerivAt_id' x).div_const r).arctan
  have hm := monotone_of_hasDerivAt_nonneg hd (fun x => by dsimp; positivity)
  have hs : Function.Surjective (fun x => x/r) := fun y => ⟨y*r, mul_div_cancel_right₀ _ hr.ne'⟩
  calc
    _ = ∫⁻ θ in (fun x => arctan (x/r)) '' univ, ENNReal.ofReal (cos θ ^ 2 / (π * r ^ 3)) := by
      rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
        (fun x _ => (hd x).hasDerivWithinAt) (hm.monotoneOn _), Measure.restrict_univ]
      refine lintegral_congr (fun x => ?_)
      rw [cos_sq_arctan, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    _ = _ := by
      rw [image_univ, show range (fun x => arctan (x/r)) = _ from hs.range_comp arctan, range_arctan,
        restrict_Ioo_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal ((show Continuous _ from ?_).integrableOn_Ioc)
          (Eventually.of_forall fun _ => by dsimp; positivity), integral_div,
        ← intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_cos_sq]
      · congr 1
        rw [cos_neg, cos_pi_div_two]
        field_simp
        ring
      · fun_prop
theorem bose_le_radial (t : ℝ) : bose t ≤ radial := by
  rcases le_or_gt t 0 with ht | ht
  · rw [bose_of_nonpos ht]
    exact bot_le
  rw [bose_def ht, radial_eq_density]
  apply withDensity_mono
  have : ∀ᵐ p : Plane ∂volume, p ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with p hp
  rw [← one_div, ← vertical (norm_pos_iff.mpr hp)]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((kernel_le ht (by positivity)).trans ?_)
  rw [show 4 = 2*2 from rfl, pow_mul, sq_sqrt (by positivity)]
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.SimpleMask ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
open OAI.NumberTheory.Transcendence.Tensor
structure SimpleMask where
  Y : Type
  [fintype : Fintype Y]
  head : Pair
  row : Y → Pair
  head_lt : ∀ y, head.b < (row y).b
noncomputable instance _inst_sm_fin (m : SimpleMask) : Fintype m.Y := m.fintype
namespace SimpleMask
variable (F : SimpleMask)
abbrev mask : Mask where
  Y := F.Y
  I := Unit
  J := fun _ => Empty
  row := F.row
  head := fun _ => F.head
  side := fun _ => Empty.elim
  head_lt := fun _ => F.head_lt
  side_lt := fun _ j => Empty.elim j
abbrev profile := F.mask.profile
lemma headProfile : F.mask.headProfile = F.head.pl :=
  finSup_const (ι := F.mask.I) F.head.pl
lemma sideProfile (y : F.Y) : F.mask.sideProfile y = (F.row y).pl :=
  le_antisymm
    (finSup_le (by
      rintro (_ | j)
      · exact le_rfl
      · exact Empty.elim j))
    (F.mask.row_le _)
lemma profile_zero : F.profile 0 = F.head.b := by
  rw [profile, Mask.profile_zero, headProfile, Pair.pl_apply, Pair.apply_zero]
lemma le_profile (P : Plane) (r : ℝ) :
    r ≤ F.profile P ↔ r ≤ F.head P ∧ ∀ y, r ≤ F.row y P := by
  rw [profile, Mask.profile, PL.finInf_apply, le_finInf_iff, Option.forall]
  change (r ≤ F.mask.headProfile P ∧ ∀ y, r ≤ F.mask.sideProfile y P) ↔ _
  simp [headProfile, sideProfile]
private lemma facets (f : PL) (hf : f.Cvx) :
    ∃ s : Finset Pair, (∀ a : s, ∀ P, a.val P ≤ f P) ∧ (∀ P, ∃ a : s, a.val P = f P) := by
  obtain ⟨s, hs, rfl⟩ := hf
  refine ⟨s, fun a => Finset.le_sup' Pair.pl a.prop, fun P => ?_⟩
  obtain ⟨a, ha, e⟩ := s.exists_mem_eq_sup' hs (fun a => a P)
  exact ⟨⟨a, ha⟩, by rw [PL.sup'_apply]; exact e.symm⟩
lemma cover (f : PL) (hf : f 0 < 0) :
    ∃ (ι : Type) (_ : Finite ι) (F : ι → SimpleMask),
      (∀ i, (F i).profile ≤ f) ∧
        ∀ P, 0 < f P → ∃ i, f P ≤ (F i).profile P := by
  obtain ⟨g, h, hg, hh, rfl⟩ := f.exists_cvx_sub
  simp only [PL.sub_apply] at *
  obtain ⟨s, hs, es⟩ := facets g hg
  obtain ⟨t, ht, et⟩ := facets h hh
  obtain ⟨b₀, hb₀⟩ := et 0
  let F (a : s) : SimpleMask := {
    Y := t
    row b := a.val - b.val
    head := (2 : ℝ) • (a.val - b₀.val)
    head_lt b := by
      rw [← Pair.apply_zero, ← Pair.apply_zero (a.val - _), Pair.smul_apply,
        Pair.sub_apply, Pair.sub_apply, hb₀]
      linarith only [hf, hs a 0, ht b 0]
  }
  refine ⟨s, inferInstance, F, fun a P => ?_, fun P hp => ?_⟩
  · obtain ⟨b, eb⟩ := et P
    apply le_trans (((F a).le_profile P _).mp le_rfl |>.2 b)
    change (a.val - b.val) P ≤ g P - h P
    rw [Pair.sub_apply, eb]
    exact sub_le_sub_right (hs a P) _
  · obtain ⟨a, ea⟩ := es P
    refine ⟨a, ((F a).le_profile P _).mpr ?_⟩
    dsimp only [F]
    simp only [Pair.smul_apply, Pair.sub_apply, ea]
    exact ⟨by linarith only [hp, ht b₀ P], fun b => sub_le_sub_left (ht b P) _⟩
end SimpleMask
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Approx ===
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
variable {ι : Type} [Finite ι] [Nonempty ι] {ε : ℝ}
private theorem exists_approx_cvx (f : ι → PL) (hf : ∀ i, (f i).Cvx) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  choose p hp hzero using fun i => (hf i).exists_pair_le 0
  simp only [Pair.apply_zero] at hzero
  choose s hs heq using fun i => (hf i).sub_const ε
  have bound i (j : s i) : j.val.pl ≤ f i - PL.const ε := by
    rw [heq]
    exact Finset.le_sup' _ j.prop
  obtain ⟨a, ha⟩ := exists_eq_finInf (fun i => f i 0)
  let := Fintype.ofFinite ι
  let M : Mask :=
    { Y := ι
      I := s a
      J := fun y => s y
      nonemptyI := (hs a).to_subtype
      row := fun y => p y - ⟨0, ε / 2⟩
      head := fun j => j
      side := fun _ j => j
      head_lt := by
        intro j y
        have hj := bound a j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith [finInf_le (fun i => f i 0) y]
      side_lt := by
        intro y j
        have hj := bound y j 0
        simp only [Pair.pl_apply, Pair.apply_zero, PL.sub_apply, PL.const_apply] at hj
        simp only [Pair.sub_b, hzero]
        linarith }
  refine ⟨M, fun c => c.elim a id, ?_, ?_⟩
  · intro c
    suffices f (c.elim a id) - PL.const ε ≤ M.clause c by exact this
    cases c with
    | none =>
      change f a - PL.const ε ≤ M.headProfile
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.head_le ⟨j, hj⟩
    | some y =>
      change f y - PL.const ε ≤ M.sideProfile y
      rw [heq]
      exact Finset.sup'_le _ _ fun j hj => M.side_le y ⟨j, hj⟩
  · intro i x
    refine (M.profile_le_side i x).trans_lt ?_
    rw [sideProfile, PL.finSup_apply, finSup_lt_iff]
    rintro (_ | j)
    · change (p i - ⟨0, ε / 2⟩) x < f i x
      simpa using (sub_lt_self (p i x) (half_pos hε)).trans_le (hp i x)
    · exact (bound i j x).trans_lt (sub_lt_self _ hε)
theorem exists_approx (f : ι → PL) (hε : 0 < ε) :
    ∃ (M : Mask) (π : Option M.Y → ι),
      (∀ c x, f (π c) x - ε ≤ M.clause c x) ∧
      ∀ i x, M.profile x < f i x := by
  choose s hs hc heq using fun i => (f i).exists_inf'_cvx
  have : Nonempty (Σ i, s i) := by
    let i := Classical.arbitrary ι
    exact ⟨⟨i, (hs i).to_subtype.some⟩⟩
  let g : (Σ i, s i) → PL := fun j => j.2
  obtain ⟨M, π, hlo, hhi⟩ := exists_approx_cvx g (fun j => hc j.1 _ j.2.prop) hε
  refine ⟨M, fun c => (π c).1, ?_, ?_⟩
  · have h (j : Σ i, s i) : f j.1 ≤ g j := by
      rw [heq]
      exact Finset.inf'_le id j.2.prop
    exact fun c x => le_trans (sub_le_sub_right (h (π c) x) ε) (hlo c x)
  · intro i x
    rw [heq, PL.inf'_apply, Finset.lt_inf'_iff]
    exact fun k hk => hhi ⟨i, k, hk⟩ x
theorem exists_profile (f : PL) (hε : 0 < ε) :
    ∃ M : Mask, (∀ x, f x - ε ≤ M.profile x) ∧ (∀ x, M.profile x < f x) := by
  obtain ⟨M, _, hlo, hhi⟩ := exists_approx (fun _ : Unit => f) hε
  refine ⟨M, ?_, hhi ()⟩
  intro x
  rw [profile, PL.finInf_apply]
  exact le_finInf fun c => hlo c x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Basic ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R S L L' X Y : Type} [CommRing R] [CommRing S]
  {T : Bose R L X} {U : Bose R L Y} {V : Bose S L' Y}
  {x y : Signal R L X} {p n : ℕ} {f g : PL}
lemma Tag.lower (hx : T.Tag p n x f) {m : ℕ} (h : m ≤ n) : T.Tag p m x f := by
  induction hx generalizing m with
  | bottom => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h; exact .bottom
  | read hx => exact .read hx
  | dvd hx => exact .dvd hx
  | frob hz he hfg =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact .bottom
    · obtain rfl : m = 1 := le_antisymm h hm
      exact .frob hz he hfg
  | add _ _ ix iy => exact .add (ix h) (iy h)
  | sup _ _ ix iy => exact .sup (ix h) (iy h)
  | mono _ he ix => exact .mono (ix h) he
  | smul _ _ ix => exact .smul (ix h) _
  | mul _ hy ix => exact .mul (ix h) hy
  | @mul_add a b _ _ _ _ _ _ xt yt hc hx0 hu huc ix iy =>
    rw [← Nat.add_sub_of_le (min_le_left m a)]
    exact .mul_add (ix (min_le_right _ _)) (iy (by omega)) xt yt hc hx0 hu huc
lemma Tag.transport (hx : T.Tag p n x f) (F : Signal R L X →+* Signal S L' Y) (φ : R → S)
    (ht : ∀ {x a}, T.Taps x a → V.Taps (F x) a)
    (hs : ∀ r x, F (r • x) = φ r • F x)
    (hc : ∀ {x}, (∀ l, MvPolynomial.constantCoeff (x l) = 0) →
      ∀ l, MvPolynomial.constantCoeff (F x l) = 0) :
    V.Tag p n (F x) f := by
  induction hx with
  | bottom => exact .bottom
  | read hx => exact .read (hx.transport F.toAddMonoidHom ht)
  | dvd hx => exact .dvd (by simpa using map_dvd F hx)
  | frob hz he hfg =>
    exact .frob (hz.transport F.toAddMonoidHom ht) (by simpa using map_dvd F he) hfg
  | add _ _ ix iy => rw [map_add]; exact .add ix iy
  | sup _ _ ix iy => exact .sup ix iy
  | mono _ he ix => exact .mono ix he
  | smul _ _ ix => rw [hs]; exact .smul ix _
  | mul _ hy ix => rw [map_mul]; exact .mul ix (ht hy)
  | mul_add _ _ xt yt hpos hx0 hu huc ix iy =>
    rw [map_mul]
    exact .mul_add ix iy (ht xt) (ht yt) hpos (hc hx0) (ht hu) huc
lemma Embeds.tag {e : X → Y} (h : T.Embeds U e) (hx : T.Tag p n x f) :
    U.Tag p n (Signal.rename e x) f := by
  refine hx.transport (Signal.rename e).toRingHom id h.taps (map_smul (Signal.rename e)) ?_
  intro x h l
  simp [Signal.rename_apply, h]
lemma Tag.map (hx : T.Tag p n x f) (φ : R →+* S) :
    (T.map φ).Tag p n (Signal.map φ x) f := by
  refine hx.transport (Signal.map φ) φ (fun h => h.map φ) (fun r x => ?_) (fun h l => ?_)
  · funext l
    simp [Signal.map_apply, Algebra.smul_def]
  · simp [Signal.map_apply, h]
lemma Tag.comap (hx : T.Tag p n x f) (c : L' → L) :
    (T.comap c).Tag p n (Signal.comap c x) f :=
  hx.transport (Signal.comap c).toRingHom id (fun h => h.comap c)
    (fun _ _ => rfl) (fun h l => h (c l))
lemma Tag.zero : T.Tag p n 0 f := .dvd (dvd_zero _)
lemma Tag.add_same (hx : T.Tag p n x f) (hy : T.Tag p n y f) : T.Tag p n (x + y) f :=
  (hx.add hy).mono (le_inf le_rfl le_rfl)
lemma Tag.neg (hx : T.Tag p n x f) : T.Tag p n (-x) f := by
  simpa using hx.smul (-1 : R)
lemma Tag.sub (hx : T.Tag p n x f) (hy : T.Tag p n y g) : T.Tag p n (x - y) (f ⊓ g) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma Tag.sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, T.Tag p n (z i) f) :
    T.Tag p n (∑ i ∈ s, z i) f :=
  Finset.sum_induction _ (fun x => T.Tag p n x f) (fun _ _ => Tag.add_same) .zero h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Charge ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {R K : Type} [CommRing R] [Field K] {p : ℕ} [hp : Fact p.Prime]
namespace Admissible
variable {D : LocalData R K p} {P H : Pricing R K} {t : ℝ}
omit [Fact p.Prime] in
lemma integral (h : D.Admissible t P H) (r : R) : P.v (D.φ r) ≤ 1 := by
  rw [← h.hot_map]
  exact P.integral r
lemma hot_s (h : D.Admissible t P H) : Real.log (P.v D.s) = D.beta / t := by
  rw [D.log_s, h.hot, beta]
  ring
lemma lt_one (h : D.Admissible t P H) : P.v p < 1 := by
  by_contra! he
  refine not_lt.mpr (Real.log_nonneg he) ?_
  rw [h.hot]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos D.pos (Real.log_pos (by exact_mod_cast hp.out.one_lt)))) h.pos
lemma coeff_le_one [CharZero K] (h : D.Admissible t P H) (j : ℕ) : P.v (D.coeff j) ≤ 1 :=
  D.av_coeff P.price.ultra h.lt_one j
omit [Fact p.Prime] in
lemma cold (h : D.Admissible t P H) (x : K) : Real.log (H.v x) = 0 := by
  classical
  rw [h.trivial]
  change Real.log (if x = 0 then 0 else 1) = 0
  split <;> simp
end Admissible
theorem log_coeff_bound [CharZero K] (D : LocalData R K p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {P H}, D.Admissible t P H → ∀ j,
      -Real.log (P.v (D.coeff j)) ≤ (ε * j + C) / t := by
  have hpos : 0 < D.c * Real.log p :=
    mul_pos D.pos (Real.log_pos (by exact_mod_cast hp.out.one_lt))
  let ε' := ε / (D.c * Real.log p)
  have hε' : 0 < ε' := div_pos hε hpos
  refine ⟨(2 / ε') * (D.c * Real.log p), mul_pos (by positivity) hpos, ?_⟩
  intro t P H h j
  rw [D.log_coeff P.price.ultra h.lt_one, h.hot, ← mul_div_assoc, mul_neg, neg_div, neg_neg]
  refine div_le_div_of_nonneg_right ?_ h.pos.le
  refine (mul_le_mul_of_nonneg_right (defect_le ε' hε' _) hpos.le).trans_eq ?_
  rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hpos.ne']
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Phase ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R L X Y : Type} [CommRing R] {x y : Signal R L X}
namespace Signal
def Vanishes (x : Signal R L X) : Prop :=
  ∀ l, MvPolynomial.constantCoeff (x l) = 0
namespace Vanishes
lemma zero : Vanishes (0 : Signal R L X) := fun _ => map_zero _
lemma var (i : X) : Vanishes (var i : Signal R L X) := fun _ => MvPolynomial.constantCoeff_X _ _
lemma rename (hx : x.Vanishes) (e : X → Y) : (rename e x).Vanishes :=
  fun _ => by simp [rename_apply, hx _]
lemma add (hx : x.Vanishes) (hy : y.Vanishes) : (x + y).Vanishes :=
  fun _ => by simp [hx _, hy _]
lemma sub (hx : x.Vanishes) (hy : y.Vanishes) : (x - y).Vanishes :=
  fun _ => by simp [hx _, hy _]
lemma neg (hx : x.Vanishes) : (-x).Vanishes :=
  fun _ => by simp [hx _]
lemma mul_left (hy : y.Vanishes) (x : Signal R L X) : (x * y).Vanishes :=
  fun _ => by simp [hy _]
lemma mul_right (hx : x.Vanishes) (y : Signal R L X) : (x * y).Vanishes :=
  fun _ => by simp [hx _]
lemma smul (hx : x.Vanishes) (r : R) : (r • x).Vanishes := by
  rw [Algebra.smul_def]
  exact hx.mul_left _
lemma pow (hx : x.Vanishes) {n : ℕ} (hn : n ≠ 0) : (x ^ n).Vanishes :=
  fun _ => by simp [hx _, hn]
lemma sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, (z i).Vanishes) : (∑ i ∈ s, z i).Vanishes :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h
end Vanishes
end Signal
namespace LocalData
open PowerSeries
variable {K : Type} [Field K] {p : ℕ} (D : LocalData R K p)
def image (l : L) : Signal R L X →+* MvPowerSeries X K :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp ((Pi.evalRingHom _ l).comp (Signal.map D.φ))
lemma image_apply (l : L) (x : Signal R L X) :
    D.image l x = ↑(Signal.map D.φ x l) := rfl
lemma image_rename [Finite X] (l : L) (e : X → Y) (x : Signal R L X) :
    D.image l (Signal.rename e x) = MvPowerSeries.rename e (D.image l x) := by
  rw [image_apply, image_apply, MvPowerSeries.rename_coe, Signal.map_rename, Signal.rename_apply]
lemma image_var (l : L) (i : X) : D.image l (Signal.var i) = MvPowerSeries.X i := by
  rw [image_apply, Signal.map_var, Signal.var_apply, MvPolynomial.coe_X]
lemma hasSubst_image (hx : x.Vanishes) (l : L) : HasSubst (D.image l x) := by
  apply HasSubst.of_constantCoeff_zero
  rw [image_apply]
  change MvPolynomial.constantCoeff (Signal.map D.φ x l) = 0
  simp [Signal.map_apply, hx l]
variable [CharZero K] (n : ℕ)
lemma phase_apply (x : Signal R L X) (l : L) :
    D.phase n x l = subst (D.image l x) (D.exp n) := rfl
lemma phase_eq_exp (hx : x.Vanishes) (l : L) :
    D.phase n x l =
      subst ((D.pi * D.s ^ n) • D.image l x) (PowerSeries.exp K) :=
  subst_rescale _ (D.hasSubst_image hx l) _
lemma phase_add (hx : x.Vanishes) (hy : y.Vanishes) :
    D.phase n (x + y) = D.phase n x * D.phase n y := by
  funext l
  rw [Pi.mul_apply, D.phase_eq_exp n (hx.add hy), D.phase_eq_exp n hx, D.phase_eq_exp n hy,
    map_add, smul_add]
  exact subst_exp_add ((D.hasSubst_image hx _).smul' _) ((D.hasSubst_image hy _).smul' _)
@[simp]
lemma phase_zero : D.phase n (0 : Signal R L X) = 1 := by
  funext l
  rw [Pi.one_apply, D.phase_eq_exp n .zero, map_zero, smul_zero,
    subst_zero_eq_C_constantCoeff, constantCoeff_exp, map_one, map_one]
lemma phase_mul_neg (hx : x.Vanishes) : D.phase n x * D.phase n (-x) = 1 := by
  rw [← D.phase_add n hx hx.neg, add_neg_cancel, phase_zero]
lemma phase_sum {ι : Type*} {s : Finset ι} {z : ι → Signal R L X}
    (h : ∀ i ∈ s, (z i).Vanishes) :
    D.phase n (∑ i ∈ s, z i) = ∏ i ∈ s, D.phase n (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    rw [D.phase_add n h.1 (.sum h.2), ih h.2]
lemma subst_phase (hx : x.Vanishes) (l : L) {z : X → MvPowerSeries Y K}
    (hz : MvPowerSeries.HasSubst z) :
    MvPowerSeries.subst z (D.phase n x l) =
      subst (MvPowerSeries.subst z (D.image l x)) (D.exp n) :=
  MvPowerSeries.subst_comp_subst_apply (D.hasSubst_image hx l).const hz _
lemma rename_phase [Finite X] (hx : x.Vanishes) (e : X → Y) :
    BoseWeight.rename e (D.phase n x) = D.phase n (Signal.rename e x) := by
  funext l
  rw [BoseWeight.rename_apply, MvPowerSeries.rename_eq_subst,
    D.subst_phase n hx _ (.X_comp _), ← MvPowerSeries.rename_eq_subst,
    ← image_rename, phase_apply]
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Cover ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Pressure.Exchange
variable {R K L X : Type} [CommRing R] [Field K]
structure Bose.Eligible (T : Bose R L X) (p : ℕ) (z : Signal R L X)
    (F : SimpleMask) (n : ℕ) : Prop where
  read : T.Read z 0
  neg : F.head.b < 0
  small : n ≤ p
  gap : ∃ (l : PL) (δ : ℝ), T.Tag p n z l ∧ 0 < δ ∧ ∀ P, F.profile P + δ ≤ l P
namespace LocalData
variable {p : ℕ}
abbrev lower (D : LocalData R K p) (F : SimpleMask) (n : ℕ) : Mask :=
  F.mask.shift (-(n * D.beta))
lemma lower_profile (D : LocalData R K p) (F : SimpleMask) (n : ℕ) (P) :
    (D.lower F n).profile P = F.profile P - n * D.beta :=
  (F.mask.shift_profile_apply _ _).trans (sub_eq_add_neg ..).symm
variable {D : LocalData R K p} {T : Bose R L X} {z : Signal R L X}
lemma TagCover.exists_eligible {f g : PL} (hf : D.TagCover T z f g)
    (hz : T.Read z 0) (hf0 : f 0 < 0) :
    ∃ (ι : Type) (_ : Finite ι) (F : ι → SimpleMask) (n : ι → ℕ),
      (∀ i, T.Eligible p z (F i) (n i)) ∧
      (∀ i, (D.lower (F i) (n i)).profile ≤ 0 ⊔ g) ∧
      ∀ P, max 0 (g P) < f P → ∃ i, f P ≤ (F i).profile P := by
  obtain ⟨α, _, n, l, δ, hcert, hcover⟩ := hf
  let q a := f ⊓ (l a - .const (δ a)) ⊓ ((0 ⊔ g) + .const (n a * D.beta))
  have hq (a) (P) : q a P = min (min (f P) (l a P - δ a)) (max 0 (g P) + n a * D.beta) := rfl
  have hq0 (a) : q a 0 < 0 := by simp [hq, hf0]
  choose β hβ F hle hhit using fun a => SimpleMask.cover (q a) (hq0 a)
  refine ⟨Σ a, β a, inferInstance, fun i => F i.1 i.2, fun i => n i.1, ?_, ?_, ?_⟩
  · rintro ⟨a, j⟩
    obtain ⟨hs, hl, hδ⟩ := hcert a
    refine ⟨hz, ?_, hs, _, _, hl, hδ, fun P => ?_⟩
    · rw [← SimpleMask.profile_zero]
      exact (hle a j 0).trans_lt (hq0 a)
    · rw [← le_sub_iff_add_le]
      exact (hle a j P).trans (le_trans (min_le_left ..) (min_le_right ..))
  · rintro ⟨a, j⟩ P
    rw [lower_profile, sub_le_iff_le_add]
    exact (hle a j P).trans (min_le_right ..)
  · intro P hp
    obtain ⟨a, hg, hl⟩ := hcover P hp
    have h : f P ≤ q a P := le_min (le_min le_rfl (le_sub_iff_add_le.mpr hl)) hg
    obtain ⟨j, hj⟩ := hhit a P ((max_lt_iff.mp hp).1.trans_le h)
    exact ⟨⟨a, j⟩, h.trans hj⟩
end LocalData
lemma Bose.Eligible.lower_neg {p : ℕ} [Fact p.Prime] {T : Bose R L X}
    {z : Signal R L X} {F : SimpleMask} {n} (he : T.Eligible p z F n)
    (D : LocalData R K p) :
    (D.lower F n).profile 0 < 0 := by
  rw [LocalData.lower_profile, F.profile_zero]
  exact sub_neg.mpr (he.neg.trans_le (mul_nonneg (Nat.cast_nonneg _) D.beta_pos.le))
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Diagonal ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {L K X I Y J : Type} [Field K] [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
    {v : AbsoluteValue K ℝ} {p : PlanePrice v}
lemma Laws.diagonal_eq (h : Laws p)
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hn : ∀ d, u d ≠ 0)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center = a.label.center)
    (hc : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    (hs : ∀ e, b.score e + Real.log (v (u (r e))) = a.score (r e)) :
    b.pressure p = a.pressure p := by
  apply le_antisymm
  · simpa using h.diagonal a b r u hu hr hl.le hc (η := 0) (by simp [hs])
  rw [← add_zero (b.pressure p), ← EReal.coe_zero]
  refine h.diagonal b a r.symm (fun e => (u (r e))⁻¹) ?_ ?_ hl.ge ?_ ?_
  · rw [hr]; exact (hu.comap r).hom invMonoidHom
  · apply View.ext; intro _ _ _; simp only [hr, View.rel_comap, AddEquiv.apply_symm_apply]
  · intro l d; simp [hc, hn]
  · intro d _; simpa using (hs (r.symm d)).ge
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Transpose ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
open Graded
variable {X I Y J : Type}
def swap : Deg (X ⊕ Y) (I ⊕ J) ≃+ Deg (X ⊕ J) (I ⊕ Y) :=
  split.trans ((AddEquiv.prodCongr (.refl _) (.prodComm ..)).trans split.symm)
@[simp] lemma swap_block (d : Deg X I) (r : Y →₀ ℕ) (s : J →₀ ℕ) :
    swap (split.symm (d, r, s)) = split.symm (d, s, r) := by
  simp only [swap, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl
@[simp] lemma swap_x (e : Deg (X ⊕ Y) (I ⊕ J)) (x : X) :
    (swap e).1 (.inl x) = e.1 (.inl x) := rfl
@[simp] lemma swap_i (e : Deg (X ⊕ Y) (I ⊕ J)) (i : I) :
    (swap e).2 (.inl i) = e.2 (.inl i) := rfl
@[simp] lemma swap_y (e : Deg (X ⊕ Y) (I ⊕ J)) (y : Y) :
    (swap e).2 (.inr y) = e.1 (.inr y) := rfl
@[simp] lemma swap_j (e : Deg (X ⊕ Y) (I ⊕ J)) (j : J) :
    (swap e).1 (.inr j) = e.2 (.inr j) := rfl
lemma degreeView_swap [Finite X] [Finite I] [Finite Y] [Finite J] {K L : Type}
    {a : Graded K L (X ⊕ Y) (I ⊕ J)} {b : Graded K L (X ⊕ J) (I ⊕ Y)}
    (hx : ∀ x, a.row (.inl x) = b.row (.inl x))
    (hi : ∀ i, a.tap (.inl i) = b.tap (.inl i))
    (hy : ∀ y, a.row (.inr y) = b.tap (.inr y))
    (hj : ∀ j, a.tap (.inr j) = b.row (.inr j)) :
    a.degreeView = b.degreeView.comap swap := by
  apply View.ext; intro p d e
  simp only [View.rel_comap, degreeView_rel, Sum.forall, hx, hi, hy, hj,
    swap_x, swap_i, swap_y, swap_j]
  tauto
lemma forall_maskDegree {p : Deg (X ⊕ Y) (I ⊕ Unit) → Prop}
    (h : ∀ d j k, p (split.symm (d, j, Finsupp.single () k))) : ∀ e, p e := by
  intro e
  obtain ⟨⟨d, j, k⟩, rfl⟩ := split.symm.surjective e
  obtain ⟨k, rfl⟩ := (Finsupp.uniqueAddEquiv ()).symm.surjective k
  exact h d j k
end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Sides ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Graded Pressure.Exchange
variable {R K L X I Y : Type} [CommRing R] [Field K]
namespace Bose
abbrev maskSide [Fintype Y] (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (z : Signal R L X) : Bose R L (X ⊕ Y) :=
  (T.addRows r).addTap a (Signal.rename Sum.inl z - ∑ y, Signal.var (.inr y))
abbrev phaseSide [Finite Y] (T : Bose R L X) (b : Pair) (s : Y → Pair) :
    Bose R L (X ⊕ Unit) :=
  (T.addRows (fun _ => b)).addTaps s (fun _ => Signal.var (.inr ()))
private lemma press_of_map_eq [Finite L] [Finite X] {P : Pricing R K} {φ : R →+* K}
    (T : Bose R L X) (h : P.map = φ) (t : ℝ) (w : BoseWeight K L X) :
    T.press P t w = ((T.map φ).graded t w).pressure P.price := by
  subst φ
  rfl
end Bose
namespace LocalData
variable {p : ℕ} (D : LocalData R K p)
def phaseWeight [Finite X] [CharZero K] (n : ℕ)
    (z : Signal R L X) (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Unit) :=
  BoseWeight.rename Sum.inl w *
    D.phase n (Signal.rename Sum.inl z * Signal.var (.inr ()))
section
variable (n : ℕ)
def markedCoeff (k : ℕ) : K :=
  D.coeff k * (D.s ^ n) ^ k
def rowFactor (j : ℕ) : K :=
  (-1) ^ j * D.markedCoeff n j
private lemma markedCoeff_eq (k : ℕ) :
    D.markedCoeff n k = (D.pi * D.s ^ n) ^ k / k.factorial := by
  rw [markedCoeff, coeff, div_mul_eq_mul_div, mul_pow]
private lemma rowFactor_eq (j : ℕ) :
    D.rowFactor n j = (-(D.pi * D.s ^ n)) ^ j / j.factorial := by
  rw [rowFactor, markedCoeff_eq, ← mul_div_assoc, ← neg_pow]
variable [Fintype Y]
def multiplier (d : Deg (X ⊕ Unit) (I ⊕ Y)) : K :=
  (∏ y, D.rowFactor n (d.2 (.inr y))) * (D.markedCoeff n (d.1 (.inr ())))⁻¹
lemma multiplier_block (d : Deg X I) (k : ℕ) (j : Y →₀ ℕ) :
    D.multiplier n (split.symm (d, Finsupp.single () k, j)) =
      (∏ y, D.rowFactor n (j y)) * (D.markedCoeff n k)⁻¹ := by
  change _ * (D.markedCoeff n (Finsupp.single () k ()))⁻¹ = _
  rw [Finsupp.single_eq_same]
  rfl
lemma pure_multiplier [Finite X] [Finite I] (a : Graded K L (X ⊕ Unit) (I ⊕ Y)) :
    a.degreeView.Pure (D.multiplier n) := by
  unfold multiplier
  refine View.Pure.mul (View.pure_prod fun y _ => ?_) ?_
  · exact View.Has.pure (s := a.tap (.inr y)) fun d e h =>
      congrArg _ (h.2 (.inr y) rfl)
  · exact View.Has.pure (s := a.row (.inr ())) fun d e h =>
      congrArg (fun k => (D.markedCoeff n k)⁻¹) (h.1 (.inr ()) rfl)
variable [Fact p.Prime] [CharZero K]
lemma markedCoeff_ne_zero (k : ℕ) : D.markedCoeff n k ≠ 0 :=
  mul_ne_zero (D.coeff_ne_zero _) (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))
lemma rowFactor_ne_zero (j : ℕ) : D.rowFactor n j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (D.markedCoeff_ne_zero n _)
lemma multiplier_ne_zero (d : Deg (X ⊕ Unit) (I ⊕ Y)) :
    D.multiplier n d ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => D.rowFactor_ne_zero n _)
    (inv_ne_zero (D.markedCoeff_ne_zero n _))
end
private lemma graded_coeff_map (T : Bose R L X) (t : ℝ) (w : BoseWeight K L X)
    (l : L) (d : Deg X T.I) :
    ((T.map D.φ).graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * D.image l (T.powers d.2)) := by
  erw [Bose.graded_coeff, Bose.powers_map, image_apply]
variable [Finite X] [Fintype Y] (T : Bose R L X) (t : ℝ) (n : ℕ)
    (a : Pair) (r : Y → Pair) (b : Pair) (s : Y → Pair)
    (z : Signal R L X) (w : BoseWeight K L X)
def maskArray : Graded K L (X ⊕ Y) (T.I ⊕ Unit) :=
  ((T.maskSide a r z).map D.φ).graded t (BoseWeight.rename Sum.inl w)
def phaseArray [CharZero K] : Graded K L (X ⊕ Unit) (T.I ⊕ Y) :=
  ((T.phaseSide b s).map D.φ).graded t (D.phaseWeight n z w)
lemma press_maskSide [Finite L] {P : Pricing R K} (h : P.map = D.φ) :
    (T.maskSide a r z).press P t (BoseWeight.rename Sum.inl w) =
      (D.maskArray T t a r z w).pressure P.price :=
  Bose.press_of_map_eq (T.maskSide a r z) h t _
lemma press_phaseSide [CharZero K] [Finite L] {P : Pricing R K} (h : P.map = D.φ) :
    (T.phaseSide b s).press P t (D.phaseWeight n z w) =
      (D.phaseArray T t n b s z w).pressure P.price :=
  Bose.press_of_map_eq (T.phaseSide b s) h t _
open Bose MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
private def common (l : L) (d : Deg X T.I) : MvPowerSeries X K :=
  w l * D.image l (T.powers d.2)
private lemma maskArray_coeff (l : L) (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).coeff l (split.symm (d, j, Finsupp.single () k)) =
      MvPowerSeries.coeff (sumIndex (d.1, j))
        (rename Sum.inl (common D T w l d) *
          (rename Sum.inl (D.image l z) - ∑ y, MvPowerSeries.X (.inr y)) ^ k) := by
  rw [maskArray, graded_coeff_map]
  change MvPowerSeries.coeff (sumIndex (d.1, j)) (_ * D.image l
    ((T.maskSide a r z).powers (d.2.sumElim (Finsupp.single () k)))) = _
  unfold maskSide
  rw [powers_addTap, powers_addRows]
  simp only [map_mul, map_pow, map_sub, map_sum, image_rename, image_var,
    BoseWeight.rename_apply, mul_assoc, common]
private lemma maskArray_score (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).score (split.symm (d, j, Finsupp.single () k)) =
      T.score t d - (∑ y, j y * (r y).b) / t + k * a.b / t := by
  change (T.maskSide a r z).score t (splitTap.symm (splitRows.symm (d, j), k)) = _
  unfold maskSide
  rw [score_addTap, score_addRows, Finsupp.sum_fintype _ _ (by simp)]
variable [CharZero K]
private lemma phaseArray_coeff (l : L) (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.phaseArray T t n b s z w).coeff l (split.symm (d, Finsupp.single () k, j)) =
      MvPowerSeries.coeff (sumIndex (d.1, Finsupp.single () k))
        (rename Sum.inl (common D T w l d) *
          (PowerSeries.subst
            (rename Sum.inl (D.image l z) * MvPowerSeries.X (.inr ())) (D.exp n) *
            ∏ y, MvPowerSeries.X (.inr ()) ^ j y)) := by
  rw [phaseArray, graded_coeff_map, phaseWeight, Pi.mul_apply, BoseWeight.rename_apply]
  rw [phase_apply]
  change MvPowerSeries.coeff (sumIndex (d.1, Finsupp.single () k))
    (_ * D.image l ((T.phaseSide b s).powers (d.2.sumElim j))) = _
  unfold phaseSide
  rw [powers_addTaps, powers_addRows, Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_mul, map_prod, map_pow, image_rename, image_var, common]
  rw [mul_mul_mul_comm]
private lemma phaseArray_score (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.phaseArray T t n b s z w).score (split.symm (d, Finsupp.single () k, j)) =
      T.score t d - k * b.b / t + (∑ y, j y * (s y).b) / t := by
  change (T.phaseSide b s).score t
    (splitTaps.symm (splitRows.symm (d, Finsupp.single () k), j)) = _
  unfold phaseSide
  rw [score_addTaps, score_addRows, Finsupp.sum_single_index (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
lemma array_score_diff (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).score (split.symm (d, j, Finsupp.single () k)) -
      (D.phaseArray T t n b s z w).score (split.symm (d, Finsupp.single () k, j)) =
    k * (a.b + b.b) / t - ∑ y, j y * ((r y).b + (s y).b) / t := by
  rw [maskArray_score, phaseArray_score, ← Finset.sum_div]
  simp only [mul_add, Finset.sum_add_distrib, add_div]
  abel
lemma array_exchange [Fact p.Prime] (l : L) :
    ∀ e, (D.maskArray T t a r z w).coeff l e =
      (D.phaseArray T t n b s z w).coeff l (swap e) * D.multiplier n (swap e) := by
  refine forall_maskDegree fun d j k => ?_
  rw [swap_block, multiplier_block, maskArray_coeff, phaseArray_coeff, ← mul_assoc,
    ← div_eq_mul_inv, eq_div_iff (D.markedCoeff_ne_zero n k), mul_comm _ (D.markedCoeff n k),
    mul_comm _ (∏ y, D.rowFactor n (j y)), markedCoeff_eq]
  simp only [rowFactor_eq]
  exact exchange_coeff ..
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Cancel ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ} [Finite L] [Finite X]
    {D : LocalData R K p} {T : Bose R L X} [Mask.Law]
lemma mask_cancel {M : Mask} {η : Signal R L X} {h : PL}
    (ht : T.Read η h) (hM : ∀ P, M.profile P < h P) {w : BoseWeight K L X}
    (hb : D.Balanced (T.mask M η) (BoseWeight.rename Sum.inl w)) :
    D.Balanced T w := by
  refine Rel.mono (Rel.sub hb M.dummy) (fun t P _ ha => ?_) (fun t _ H ha => ?_)
  · rw [EReal.le_sub_iff_add_le (by simp) (by simp)]
    exact Mask.Law.lower _ _ ha.pos _ _ _
  · rw [EReal.sub_le_iff_le_add (by simp) (by simp)]
    refine (Mask.Law.upper _ _ ha.pos _ _ ht (hM 0)).trans ?_
    have he (P) : (M.profile P - h P)⁺ = 0 := posPart_eq_zero.mpr (sub_nonpos.mpr (hM P).le)
    simp [he]
lemma mask_zero_cancel (M : Mask) {w : BoseWeight K L X}
    (hb : D.Balanced (T.mask M 0) (BoseWeight.rename Sum.inl w)) :
    D.Balanced T w :=
  mask_cancel (.zero (M.profile + .const 1)) (by simp) hb
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.TapLower ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory Filter Topology
private lemma small_integral {f g : PL} (hfg : f 0 < g 0) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ (k : PL) (_ : g ≤ k) (_ : f - .const h ≤ k) (t : ℝ),
      (∫ x, (f x - k x)⁺ ∂bose t) ≤ ε := by
  let S := {x | g x ≤ f x}
  have hs : Sᶜ ∈ 𝓝 (0 : Plane) :=
    (f.continuous.continuousAt.eventually_lt g.continuous.continuousAt hfg).mono
      fun _ hx => not_le.mpr hx
  have hfin := radial_lt_top hs
  obtain ⟨h, hh, hm⟩ := exists_pos_mul_lt he (radial.real S)
  refine ⟨h, hh, fun k hgk hfk t => ?_⟩
  have hl := bose_le_radial t S
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
  · calc
      _ ≤ h * (bose t).real S := by
        apply (le_abs_self _).trans
        rw [← Real.norm_eq_abs]
        refine norm_setIntegral_le_of_norm_le_const (hl.trans_lt hfin) fun x _ => ?_
        rw [Real.norm_of_nonneg (posPart_nonneg _)]
        exact max_le (sub_le_comm.mp (hfk x)) hh.le
      _ ≤ h * radial.real S := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne hl) hh.le
      _ ≤ ε := by simpa [mul_comm] using hm.le
  · intro x hx
    exact posPart_eq_zero.mpr (sub_nonpos.mpr ((not_le.mp hx).le.trans (hgk x)))
lemma press_addTap_lower [Mask.Law] {R K L X : Type} [CommRing R] [Field K]
    [Finite L] [Finite X] {T : Bose R L X}
    {a : Pair} {z : Signal R L X} {g : PL}
    (hr : T.Read z g) (ha : a.b < g 0) {ε : ℝ} (he : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ (P : Pricing R K) (t : ℝ) (_ : 0 < t) (w : BoseWeight K L X),
      (T.addTap a z).press P t w ≤
        (T.addTap ⟨a.site, a.b - h⟩ z).press P t w + ε := by
  obtain ⟨h, hh, hlo⟩ := small_integral (f := a.pl) (g := g) (by simpa using ha) he
  refine ⟨h, hh, fun P t ht w => ?_⟩
  let b : Pair := ⟨a.site, a.b - h⟩
  let U := T.addTap b z
  have emb : T.Embeds U id := embeds_addTaps ..
  have hu : U.Read z (g ⊔ b.pl) :=
    (show U.Read z g by simpa using emb.read hr).sup (.tap (taps_addTaps _ _ _ ()))
  calc
    _ ≤ (U.addTap a z).press P t w := by
      have emb' : (T.addTap a z).Embeds (U.addTap a z) id := by
        unfold addTap
        refine (emb.trans (embeds_addTaps ..)).addTaps ?_
        intro i
        simp only [Function.comp_id, Signal.rename_id]
        exact taps_addTaps _ _ _ ()
      simpa using (Law.at_scale P ht).press_mono emb' w
    _ ≤ _ := by
      apply (Mask.Law.tap U P ht w a hu (ha.trans_le (le_max_left ..))).trans
      refine add_le_add_right (EReal.coe_le_coe_iff.mpr
        (hlo (g ⊔ b.pl) le_sup_left ?_ t)) _
      apply le_sup_of_le_right
      intro x
      simp [b, Pair.apply_def, add_sub_assoc]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Pressure ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Graded Pressure.Exchange
namespace Pair
def dual (a : Pair) : Pair := ⟨a.site, -a.b⟩
variable (a : Pair)
@[simp] lemma dual_site : a.dual.site = a.site := rfl
@[simp] lemma dual_b : a.dual.b = -a.b := rfl
@[simp] lemma dual_dual : a.dual.dual = a := Pair.ext rfl (neg_neg _)
lemma dual_neg (x) : a.dual (-x) = -a x := by
  simp [apply_def, add_comm]
end Pair
namespace LocalData
variable {R K L X I Y : Type} [CommRing R] [Field K] {p : ℕ}
def loweredDual (D : LocalData R K p) (n : ℕ) (a : Pair) : Pair :=
  (a + Pair.mk 0 (-(n * D.beta))).dual
lemma loweredDual_site (D : LocalData R K p) (n : ℕ) (a : Pair) :
    (D.loweredDual n a).site = a.site := by simp [loweredDual]
@[simp] lemma loweredDual_zero (D : LocalData R K p) (a : Pair) :
    D.loweredDual 0 a = a.dual := by
  simp [loweredDual, show Pair.mk 0 0 = 0 from rfl]
lemma loweredDual_neg (D : LocalData R K p) (n : ℕ) (a : Pair) (x) :
    D.loweredDual n a (-x) = n * D.beta - a x := by
  simp [loweredDual, Pair.dual_neg, sub_eq_add_neg]
private lemma share_read {T : Bose R L X} {z : Signal R L X} {g : PL}
    {r : Y → Pair} {c : ℝ} (hz : T.Read z g) (hg : c < g 0)
    (hr : ∀ y, c < (r y).b) (s : Finset Y) :
    ∃ f, c < f 0 ∧
      (T.addRows r).Read (Signal.rename Sum.inl z - ∑ y ∈ s, Signal.var (.inr y)) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, by simpa using (T.embeds_addRows r).read hz⟩
  | @insert y s hy ih =>
    obtain ⟨f, hf, hz'⟩ := ih
    refine ⟨f ⊓ (r y).pl, by simpa using And.intro hf (hr y), ?_⟩
    rw [Finset.sum_insert hy, add_comm, ← sub_sub]
    exact hz'.sub (.tap (.row _))
variable [CharZero K] [Fact p.Prime]
    {D : LocalData R K p} {P H : Pricing R K} {t : ℝ}
lemma exchange_cold [Graded.Law] [Finite X] [Fintype Y] [Finite L]
    (ha : D.Admissible t P H)
    (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (n : ℕ) (z : Signal R L X) (w : BoseWeight K L X) :
    (T.maskSide a r z).press H t (BoseWeight.rename Sum.inl w) =
      (T.phaseSide a.dual (fun y => (r y).dual)).press H t (D.phaseWeight n z w) := by
  rw [press_maskSide _ _ _ _ _ _ _ ha.cold_map, press_phaseSide _ _ _ _ _ _ _ _ ha.cold_map]
  refine (Law.press H.price).diagonal_eq _ _ swap (D.multiplier n) (D.multiplier_ne_zero n)
    (D.pure_multiplier n _) ?_ rfl (D.array_exchange _ _ _ _ _ _ _ _ _) ?_
  · exact degreeView_swap (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · refine forall_maskDegree fun d j k => ?_
    rw [ha.cold, add_zero, swap_block, ← sub_eq_zero, array_score_diff]
    simp
variable [Fintype Y]
private lemma log_multiplier (v : AbsoluteValue K ℝ) (n : ℕ) (d : Deg X I)
    (k : ℕ) (j : Y →₀ ℕ) :
    Real.log (v (D.multiplier n (split.symm (d, Finsupp.single () k, j)))) =
      (∑ y, (Real.log (v (D.coeff (j y))) + j y * (n * Real.log (v D.s)))) -
      (Real.log (v (D.coeff k)) + k * (n * Real.log (v D.s))) := by
  have hm (i : ℕ) : Real.log (v (D.markedCoeff n i)) =
      Real.log (v (D.coeff i)) + i * (n * Real.log (v D.s)) := by
    rw [markedCoeff, map_mul, Real.log_mul (v.ne_zero (D.coeff_ne_zero i))
      (v.ne_zero (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))),
      map_pow, map_pow, Real.log_pow, Real.log_pow]
  have hr (i : ℕ) : v (D.rowFactor n i) = v (D.markedCoeff n i) := by
    rw [rowFactor, map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul]
  rw [multiplier_block, map_mul, map_prod, map_inv₀]
  simp_rw [hr]
  have hz (i) := v.ne_zero (D.markedCoeff_ne_zero n i)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun _ _ => hz _) (inv_ne_zero (hz k)),
    Real.log_inv, Real.log_prod (fun _ _ => hz _)]
  simp only [hm, sub_eq_add_neg]
variable [Finite X] [Finite L]
private lemma exchange_perturbed [Graded.Law] (ha : D.Admissible t P H)
    {h C : ℝ} (hc : ∀ k, -Real.log (P.v (D.coeff k)) ≤ (h * k + C) / t)
    (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (n : ℕ) (z : Signal R L X) (w : BoseWeight K L X) :
    (T.maskSide ⟨a.site, a.b - h⟩ r z).press P t (BoseWeight.rename Sum.inl w) ≤
      (T.phaseSide (D.loweredDual n a) (fun y => D.loweredDual n (r y))).press P t
        (D.phaseWeight n z w) + (↑(C / t) : EReal) := by
  rw [press_maskSide _ _ _ _ _ _ _ ha.hot_map, press_phaseSide _ _ _ _ _ _ _ _ ha.hot_map]
  refine (Law.press P.price).diagonal _ _ swap (D.multiplier n) (D.pure_multiplier n _)
    ?_ ?_ (D.array_exchange _ _ _ _ _ _ _ _ _) ?_
  · exact degreeView_swap (fun _ => rfl) (fun _ => rfl)
      (fun y => (D.loweredDual_site n (r y)).symm) (fun _ => (D.loweredDual_site n a).symm)
  · exact le_refl _
  refine forall_maskDegree fun d j k _ => ?_
  rw [swap_block, log_multiplier, ha.hot_s, ← sub_le_iff_le_add', add_sub_right_comm,
    array_score_diff]
  have hr : (∑ y, (Real.log (P.v (D.coeff (j y))) + j y * (n * (D.beta / t)))) ≤
      ∑ y, j y * ((r y).b + (D.loweredDual n (r y)).b) / t := by
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [loweredDual, Pair.dual_b, Pair.add_b]
    linear_combination Real.log_nonpos (P.v.nonneg _) (ha.coeff_le_one (j y))
  simp only [loweredDual, Pair.dual_b, Pair.add_b] at hr ⊢
  linear_combination hr + hc k
open Filter
omit [CharZero K] [Fact p.Prime] in
lemma Rel.trans_left {f g f' : Pricing R K → ℝ → EReal} (h : D.Rel f g)
    (h' : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ P H,
      D.Admissible t P H → f' P t ≤ f P t + ε) :
    D.Rel f' g := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with t hm hn P H ha
  refine (hn P H ha).trans ((add_le_add_left (hm P H ha) _).trans ?_)
  rw [add_assoc, ← EReal.coe_add, add_halves]
lemma exchange_hot [Mask.Law] (D : LocalData R K p)
    {T : Bose R L X} {z : Signal R L X} {g : PL}
    (a : Pair) (r : Y → Pair) (n : ℕ)
    (hz : T.Read z g) (hg : a.b < g 0) (hr : ∀ y, a.b < (r y).b)
    (w : BoseWeight K L X) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ P H, D.Admissible t P H →
      (T.maskSide a r z).press P t (BoseWeight.rename Sum.inl w) ≤
        (T.phaseSide (D.loweredDual n a) (fun y => D.loweredDual n (r y))).press P t
          (D.phaseWeight n z w) + ε := by
  intro ε hε
  obtain ⟨f, hf, hz'⟩ := share_read hz hg hr Finset.univ
  obtain ⟨h, hh, hlo⟩ :=
    Bose.press_addTap_lower (K := K) (a := a) hz' hf (half_pos hε)
  obtain ⟨C, _, hc⟩ := D.log_coeff_bound hh
  have he : ∀ᶠ t in atTop, C / t ≤ ε / 2 :=
    tendsto_const_nhds.div_atTop tendsto_id |>.eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [he] with t ht P H ha
  refine (hlo P t ha.pos _).trans ?_
  apply le_trans (add_le_add_left (exchange_perturbed ha (hc ha) T a r n z w) _)
  rw [add_assoc, ← EReal.coe_add]
  exact add_le_add_right (EReal.coe_le_coe_iff.mpr (by linarith only [ht])) _
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Paired ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open Bose
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
private def base (T : Bose R L X) (A J : Pair) : Bose R L (X ⊕ Unit) :=
  (T.addRows (fun _ => A)).addTap J (Signal.var (.inr ()))
private def negU : Signal R L (X ⊕ Unit) := -Signal.var (.inr ())
private lemma read_negU (T : Bose R L X) (A J : Pair) :
    (base T A J).Read negU A.pl :=
  Read.neg (Read.tap (.row _))
private abbrev noRows : Empty → Pair := Empty.elim
private abbrev dummy {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) : Mask where
  Y := Unit
  I := Unit
  J := fun _ => Unit
  row := fun _ => A
  head := fun _ => B.dual
  side := fun _ _ => J
  head_lt := fun _ _ => hB
  side_lt := fun _ _ => hJ
section
variable [Finite L] [Finite X] (T : Bose R L X) (P : Pricing R K)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
include ht
private lemma mask_eq [Bose.Law] {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) :
    ((base T A J).maskSide B.dual noRows negU).press P t
      (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
    (T.mask (dummy hJ hB) 0).press P t (BoseWeight.rename Sum.inl w) := by
  let e := Equiv.sumEmpty (X ⊕ Unit) Empty
  refine (Law.at_scale P ht).press_yoneda e ?_ ?_
  · rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id _
  · intro Z _ V f hf
    rw [maskSide, addTap_embeds_iff, addRows_embeds_iff (hf.comp e.injective)]
    change ((base T A J).Embeds V f ∧ _) ∧ _ ↔ _
    rw [base, addTap_embeds_iff, mask, addTaps_embeds_iff]
    simp only [dummy, Mask.Tap, Mask.tapSig, Mask.tapLoc, Mask.share, Option.elim_none,
      Sum.forall, Sigma.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, map_zero,
      Finset.univ_unique, Finset.sum_singleton, zero_sub, IsEmpty.forall_iff,
      Finset.univ_eq_empty, Finset.sum_empty, sub_zero, negU, map_neg, Signal.rename_var,
      and_true, and_assoc]
    exact and_congr_right' and_comm
variable [CharZero K] (D : LocalData R K p)
private lemma phase_eq [Bose.Law] (A J B : Pair) (s : Empty → Pair) :
    ((base T A J).phaseSide B s).press P t
      (D.phaseWeight 0 negU (BoseWeight.rename Sum.inl w)) =
    (T.paired A J B).press P t (D.pairedWeight w) := by
  let e : ((X ⊕ Unit) ⊕ Unit) ≃ (X ⊕ Bool) :=
    (Equiv.sumAssoc ..).trans (.sumCongr (.refl _) Equiv.boolEquivPUnitSumPUnit.symm)
  refine (Law.at_scale P ht).press_yoneda e ?_ ?_
  · rw [phaseWeight, pairedWeight, map_mul, BoseWeight.rename_rename, BoseWeight.rename_rename,
      D.rename_phase 0 ((Signal.Vanishes.var _).mul_left _)]
    simp only [negU, map_mul, map_neg, Signal.rename_var]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [phaseSide, base, addTaps_embeds_iff, addRows_embeds_iff h, addTap_embeds_iff,
      addRows_embeds_iff (h.comp Sum.inl_injective), paired, addTap_embeds_iff,
      addRows_embeds_iff hf]
    simp only [Signal.rename_var, IsEmpty.forall_iff, and_true, Unique.forall_iff,
      Bool.forall_bool, and_assoc]
    exact and_congr_right' (and_congr_right' and_comm)
omit ht in
private lemma balanced_dummy [Mask.Law] [Fact p.Prime]
    {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b)
    (hb : D.Balanced (T.paired A J B) (D.pairedWeight w)) :
    D.Balanced (T.mask (dummy hJ hB) 0) (BoseWeight.rename Sum.inl w) := by
  have hc (t P H) (ha : D.Admissible t P H) :
      (T.paired A J B).press H t (D.pairedWeight w) ≤
      (T.mask (dummy hJ hB) 0).press H t (BoseWeight.rename Sum.inl w) := by
    rw [← mask_eq _ _ ha.pos, exchange_cold ha _ _ _ 0, Pair.dual_dual,
      phase_eq _ _ ha.pos]
  refine Rel.trans_left (Rel.mono hb (fun _ _ _ _ => le_rfl) hc) ?_
  intro ε hε
  have hx := D.exchange_hot B.dual noRows 0 (read_negU T A J) (by simpa using hB)
    (fun y => y.elim) (BoseWeight.rename Sum.inl w) ε hε
  filter_upwards [hx] with t h P H ha
  specialize h P H ha
  rw [mask_eq _ _ ha.pos _ hJ hB, loweredDual_zero, Pair.dual_dual, phase_eq _ _ ha.pos] at h
  exact h
end
theorem pairedLaw [Mask.Law] : PairedLaw where
  cancel hJ hB hb := mask_zero_cancel _ (balanced_dummy _ _ _ hJ hB hb)
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Reindex ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
private def sigmaOption {α : Type} (γ : Option α → Type) :
    (Σ i, γ i) ≃ γ none ⊕ (Σ i, γ (some i)) where
  toFun
    | ⟨none, x⟩ => Sum.inl x
    | ⟨some i, x⟩ => Sum.inr ⟨i, x⟩
  invFun := Sum.elim (Sigma.mk none) (fun p => ⟨some p.1, p.2⟩)
  left_inv := by rintro ⟨(_|_), _⟩ <;> rfl
  right_inv := by rintro (_|_) <;> rfl
def swapRight (X Y Z : Type) : (X ⊕ Y) ⊕ Z ≃ (X ⊕ Z) ⊕ Y :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (.refl X) (.sumComm Y Z)).trans
    (.symm (.sumAssoc _ _ _)))
private lemma sub_sum (a : EReal) (b c : ℝ) : a - (↑(b + c) : EReal) = a - c - b := by
  rw [sub_eq_add_neg, ← EReal.coe_neg, neg_add_rev, EReal.coe_add, ← add_assoc]
  rfl
section
variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
include ht
lemma press_masks_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) = T.press P t w := by
  let e := Equiv.sumEmpty X (Σ i, (M i).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename]
    exact BoseWeight.rename_id w
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective)]
    exact ⟨And.left, fun h => ⟨h, isEmptyElim⟩⟩
lemma normPress_empty [IsEmpty α] (M : α → Mask) (x : α → Signal R L X) :
    T.normPress P t M x w = T.press P t w := by
  rw [normPress, finsum_of_isEmpty, EReal.coe_zero, sub_zero, press_masks_empty _ _ ht]
lemma normPress_equiv (e : α ≃ β)
    {M : α → Mask} {x : α → Signal R L X} {N : β → Mask} {y : β → Signal R L X}
    (hM : ∀ i, M i = N (e i)) (hx : ∀ i, x i = y (e i)) :
    T.normPress P t M x w = T.normPress P t N y w := by
  obtain rfl : M = (fun i => N (e i)) := funext hM
  obtain rfl : x = y ∘ e := funext hx
  unfold normPress
  congr 1
  · let d := Equiv.sumCongr (.refl X) (Equiv.sigmaCongrLeft (β := fun i => (N i).Y) e)
    apply (Law.at_scale P ht).press_yoneda d
    · rw [BoseWeight.rename_rename]; rfl
    · intro Z _ V f hf
      rw [masks_embeds_iff (hf.comp d.injective), masks_embeds_iff hf]
      rw [e.surjective.forall]
      rfl
  · exact congrArg _ (finsum_comp_equiv e (f := fun i => (N i).dummy t))
lemma normPress_option (M : Option α → Mask) (x : Option α → Signal R L X) :
    T.normPress P t M x w =
      (T.mask (M none) (x none)).normPress P t
        (fun i => M (some i)) (fun i => Signal.rename Sum.inl (x (some i)))
        (BoseWeight.rename Sum.inl w) -
      (↑((M none).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  rw [normPress_eq, Fintype.sum_option, sub_sum, normPress_eq]
  congr 2
  let e := (Equiv.sumCongr (.refl X) (sigmaOption (fun i => (M i).Y))).trans
    (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Option.forall, Signal.rename_rename, and_assoc]
    rfl
lemma normPress_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    T.normPress P t M x w =
      (T.mask (M i) (x i)).normPress P t
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (BoseWeight.rename Sum.inl w) -
      (↑((M i).dummy t) : EReal) := by
  classical
  let e := Equiv.optionSubtypeNe i
  rw [← T.normPress_equiv P ht w e (M := M ∘ e) (x := x ∘ e) (fun _ => rfl) (fun _ => rfl)]
  exact T.normPress_option P ht w (M ∘ e) (x ∘ e)
lemma press_masks_masks_comm
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    ((T.masks M x).masks N (fun j => Signal.rename Sum.inl (y j))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.masks N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) (Σ j, (N j).Y)
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [masks_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm
lemma press_masks_mask_comm
    (M : α → Mask) (x : α → Signal R L X) (N : Mask) (y : Signal R L X) :
    ((T.masks M x).mask N (Signal.rename Sum.inl y)).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) =
      ((T.mask N y).masks M (fun i => Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  let e := swapRight X (Σ i, (M i).Y) N.Y
  apply (Law.at_scale P ht).press_yoneda e
  · simp only [BoseWeight.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    rw [mask_embeds_iff h, masks_embeds_iff (h.comp Sum.inl_injective),
      masks_embeds_iff hf, mask_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, and_assoc]
    exact and_congr_right' and_comm
lemma press_masks_split (M : α → Mask) (x : α → Signal R L X) (i : α) :
    (T.masks M x).press P t (BoseWeight.rename Sum.inl w) =
      ((T.masks (fun j : {j // j ≠ i} => M j) (fun j => x j)).mask (M i)
        (Signal.rename Sum.inl (x i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  classical
  let := Fintype.ofFinite α
  rw [press_masks_mask_comm _ _ ht]
  have h := T.normPress_split P ht w M x i
  rw [normPress_eq, normPress_eq, ← sub_sum,
    ← Fintype.sum_eq_add_sum_subtype_ne (fun j => (M j).dummy t) i] at h
  simpa only [EReal.sub_add_cancel] using
    congrArg (· + (↑(∑ j, (M j).dummy t) : EReal)) h
lemma normPress_sum
    (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X) :
    T.normPress P t (Sum.elim M N) (Sum.elim x y) w =
      (T.masks M x).normPress P t N (fun j => Signal.rename Sum.inl (y j))
        (BoseWeight.rename Sum.inl w) -
      (↑(∑ᶠ i, (M i).dummy t) : EReal) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [normPress_eq, Fintype.sum_sum_type, sub_sum, normPress_eq, finsum_eq_sum_of_fintype]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 2
  let e : X ⊕ (Σ k, (Sum.elim M N k).Y) ≃ (X ⊕ (Σ i, (M i).Y)) ⊕ (Σ j, (N j).Y) :=
    (Equiv.sumCongr (.refl X) (Equiv.sumSigmaDistrib (fun k => (Sum.elim M N k).Y))).trans
      (.symm (.sumAssoc _ _ _))
  apply (Law.at_scale P ht).press_yoneda e
  · rw [BoseWeight.rename_rename, BoseWeight.rename_rename]; rfl
  · intro Z _ V f hf
    rw [masks_embeds_iff (hf.comp e.injective), masks_embeds_iff hf,
      masks_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Sum.forall, Signal.rename_rename, and_assoc]
    rfl
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Compare ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L X α β : Type} [CommRing R] [Field K]
  [Finite L] [Finite X] [Finite α] [Finite β]
  [Mask.Law] (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)
include ht
lemma press_le_normPress : T.press P t w ≤ T.normPress P t M x w := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ => exact le_of_eq (T.normPress_empty P ht w M x).symm
    | inr hα =>
      obtain ⟨i⟩ := hα
      rw [T.normPress_split P ht w M x i, EReal.le_sub_iff_add_le (by simp) (by simp)]
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      exact (Mask.Law.lower T P ht w _ _).trans (ih _ hlt _ _ _ _ rfl)
lemma normPress_add_le :
    T.normPress P t M x w + (↑(∑ᶠ j, (N j).dummy t) : EReal) ≤
      (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) := by
  rw [normPress, normPress, ← press_masks_masks_comm _ _ ht,
    sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg]
  refine EReal.sub_le_sub ?_ le_rfl
  exact EReal.add_le_of_le_sub ((T.masks M x).press_le_normPress P ht _ N _)
lemma normPress_compare {C : EReal}
    (h : (T.masks N y).normPress P t M (fun i => Signal.rename Sum.inl (x i))
        (BoseWeight.rename Sum.inl w) ≤
      (T.masks N y).press P t (BoseWeight.rename Sum.inl w) + C) :
    T.normPress P t M x w ≤ T.normPress P t N y w + C := by
  conv_rhs => lhs; rw [normPress]
  rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
    EReal.le_sub_iff_add_le (by simp) (by simp)]
  exact (T.normPress_add_le P ht w M x N y).trans h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Envelope ===
section
open OAI.NumberTheory.Transcendence.Tensor MeasureTheory
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
variable {R K L X α β γ : Type} [CommRing R] [Field K] [Fintype γ]
private lemma charge {μ : Measure Plane} {b : γ → Plane → ℝ} {d : Plane → ℝ}
    (can : γ → Prop) (hb : ∀ j, Integrable (b j) μ) (hpos : ∀ j p, 0 ≤ b j p)
    (hd : Integrable d μ) (h : d = 0 ∨ ∃ j, can j ∧ d ≤ b j) :
    ∃ b' : γ → Plane → ℝ, (∀ j, Integrable (b' j) μ) ∧ (∀ j p, 0 ≤ b' j p) ∧
      (∀ j, b' j = b j ∨ can j ∧ b' j = b j - d) ∧
      (∫ p, d p ∂μ) + ∑ j, ∫ p, b' j p ∂μ = ∑ j, ∫ p, b j p ∂μ := by
  classical
  rcases h with rfl | ⟨j, hj, hj'⟩
  · exact ⟨b, hb, hpos, fun _ => .inl rfl, by simp⟩
  refine ⟨fun k => if k = j then b k - d else b k, ?_, ?_, ?_, ?_⟩ <;> beta_reduce
  · intro k
    split
    · exact (hb k).sub hd
    · exact hb k
  · intro k
    split
    · subst k
      exact fun p => sub_nonneg.mpr (hj' p)
    · exact hpos k
  · intro k
    split
    · subst k
      exact .inr ⟨hj, rfl⟩
    · exact .inl rfl
  · conv_lhs => rhs; rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    rw [if_pos rfl, integral_sub' (hb j) hd, ← add_assoc, add_sub_cancel]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [if_neg k.prop])
private def Covered (T : Bose R L X) (M : Mask) (x : Signal R L X)
    (b : γ → Plane → ℝ) (z : γ → Signal R L X) : Prop :=
  ∃ g, T.Read x g ∧ M.profile 0 < g 0 ∧
    (M.profile ≤ g ∨ ∃ j, x = z j ∧ ∀ p, M.profile p ≤ g p + b j p)
private lemma peel [Finite α] {t : ℝ} {b : γ → Plane → ℝ} {z : γ → Signal R L X}
    {T : Bose R L X} {M : α → Mask} {x : α → Signal R L X}
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ k, T.Covered (M k) (x k) b z) (i : α) :
    ∃ (G : PL) (b' : γ → Plane → ℝ), T.Read (x i) G ∧ (M i).profile 0 < G 0 ∧
      ((∫ p, ((M i).profile p - G p)⁺ ∂bose t) + ∑ j, ∫ p, b' j p ∂bose t =
        ∑ j, ∫ p, b j p ∂bose t) ∧
      (∀ j, Integrable (b' j) (bose t)) ∧ (∀ j p, 0 ≤ b' j p) ∧
      ∀ k, (T.mask (M i) (x i)).Covered (M k) (Signal.rename Sum.inl (x k)) b'
        (fun j => Signal.rename Sum.inl (z j)) := by
  unfold Covered at *
  choose g hg hlt hcover using hr
  have : Nonempty {k // x k = x i} := ⟨⟨i, rfl⟩⟩
  let G := finSup (fun k : {k // x k = x i} => g k)
  have hG : T.Read (x i) G := .finSup fun k => by
    have hh := hg k
    rw [k.prop] at hh
    exact hh
  have hle (k) (hk : x k = x i) : g k ≤ G :=
    le_finSup (fun k : {k // x k = x i} => g k) ⟨k, hk⟩
  have hzero := (hlt i).trans_le (hle i rfl 0)
  let d := fun p => ((M i).profile p - G p)⁺
  have hc : d = 0 ∨ ∃ j, x i = z j ∧ d ≤ b j := by
    rcases hcover i with h | ⟨j, hx, h⟩
    · left
      exact funext fun p => posPart_eq_zero.mpr (sub_nonpos.mpr ((h p).trans (hle i rfl p)))
    · right
      refine ⟨j, hx, fun p => max_le (sub_le_iff_le_add'.mpr ?_) (hpos j p)⟩
      exact (h p).trans (add_le_add_left (hle i rfl p) _)
  obtain ⟨b', hb', hpos', hupd, hsum⟩ := charge (fun j => x i = z j) hb hpos
    (PL.integrable_excess hzero t) hc
  refine ⟨G, b', hG, hzero, hsum, hb', hpos', fun k => ?_⟩
  have e := T.embeds_mask (M i) (x i)
  rcases hcover k with h | ⟨j, hx, h⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inl h⟩
  rcases hupd j with hb | ⟨hj, hb⟩
  · exact ⟨g k, e.read (hg k), hlt k, .inr ⟨j, congrArg _ hx, hb.symm ▸ h⟩⟩
  have hk : x k = x i := hx.trans hj.symm
  refine ⟨G ⊔ (M i).profile, ?_, ?_, .inr ⟨j, congrArg _ hx, ?_⟩⟩
  · rw [hk]
    exact .sup (e.read hG) (T.read_mask _ _)
  · exact (hlt k).trans_le ((hle k hk 0).trans (le_max_left _ _))
  · intro p
    have hd : G p + d p = max (G p) ((M i).profile p) := by
      change _ + max _ 0 = _
      rw [add_max, add_zero, add_sub_cancel, max_comm]
    rw [PL.sup_apply, hb, Pi.sub_apply, ← hd, add_assoc, add_sub_cancel]
    exact (h p).trans (add_le_add_left (hle k hk p) _)
section
variable [Finite L] [Finite X] [Finite β] [Mask.Law]
  (T : Bose R L X) (P : Pricing R K) {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
  (M : α → Mask) (x : α → Signal R L X) (N : β → Mask) (y : β → Signal R L X)
include ht
lemma normPress_le_base_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤ T.press P t w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  induction h : Nat.card α using Nat.strong_induction_on generalizing X α b with
  | h n ih =>
    cases isEmpty_or_nonempty α with
    | inl _ =>
      rw [normPress_empty _ _ ht]
      exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (Finset.sum_nonneg
        fun j _ => integral_nonneg (hpos j)))
    | inr hα =>
      obtain ⟨i⟩ := hα
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun hi => hi rfl
      obtain ⟨G, b', hG, hzero, hsum, hb', hpos', hcov⟩ :=
        peel (T := T) (M := M) (x := x) (z := z) hb hpos hr i
      rw [T.normPress_split P ht w M x i]
      apply EReal.sub_le_of_le_add
      refine (ih _ hlt (T.mask (M i) (x i)) (BoseWeight.rename Sum.inl w)
        (fun j : {j // j ≠ i} => M j) (fun j => Signal.rename Sum.inl (x j))
        (fun j => Signal.rename Sum.inl (z j)) hb' hpos' (fun j => hcov j) rfl).trans ?_
      rw [← hsum, EReal.coe_add, add_right_comm _ (_ + _), ← add_assoc]
      exact add_le_add_left (Mask.Law.upper T P ht w _ hG hzero) _
lemma normPress_le_budget [Finite α] {b : γ → Plane → ℝ} (z : γ → Signal R L X)
    (hb : ∀ j, Integrable (b j) (bose t)) (hpos : ∀ j p, 0 ≤ b j p)
    (hr : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧
      ((M i).profile ≤ g ∨ ∃ j, x i = z j ∧ ∀ p, (M i).profile p ≤ g p + b j p)) :
    T.normPress P t M x w ≤
      T.normPress P t N y w + (↑(∑ j, ∫ p, b j p ∂bose t) : EReal) := by
  apply T.normPress_compare P ht
  apply normPress_le_base_budget _ _ ht _ _ _ (fun j => Signal.rename Sum.inl (z j)) hb hpos
  intro i
  obtain ⟨g, hg, h0, h⟩ := hr i
  refine ⟨g, hg, h0, h.imp_right ?_⟩
  rintro ⟨j, hj, hj'⟩
  exact ⟨j, congrArg _ hj, hj'⟩
lemma normPress_le_base_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, T.Read (x i) (g i)) (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.press P t w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) := by
  refine T.normPress_le_base_budget P ht w M x x (fun i => PL.integrable_excess (hg i) t)
    (fun _ _ => posPart_nonneg _) ?_
  exact fun i => ⟨g i, hr i, hg i, .inr ⟨i, rfl, fun _ => sub_le_iff_le_add'.mp (le_max_left ..)⟩⟩
lemma normPress_le_sum [Fintype α] {g : α → PL}
    (hr : ∀ i, (T.masks N y).Read (Signal.rename Sum.inl (x i)) (g i))
    (hg : ∀ i, (M i).profile 0 < g i 0) :
    T.normPress P t M x w ≤ T.normPress P t N y w +
      (↑(∑ i, ∫ p, ((M i).profile p - g i p)⁺ ∂bose t) : EReal) :=
  T.normPress_compare P ht w M x N y (normPress_le_base_sum _ _ ht _ _ _ hr hg)
lemma normPress_le_base_of_read [Finite α]
    (hr : ∀ i, ∃ g, T.Read (x i) g ∧ (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    T.normPress P t M x w ≤ T.press P t w := by
  have h := T.normPress_le_base_budget P ht w M x (b := Empty.elim)
    Empty.elim isEmptyElim isEmptyElim
  rw [Fintype.sum_empty, EReal.coe_zero, add_zero] at h
  apply h
  intro i
  obtain ⟨g, hg, h0, hi⟩ := hr i
  exact ⟨g, hg, h0, .inl hi⟩
lemma normPress_le_of_read [Finite α]
    (hr : ∀ i, ∃ g, (T.masks N y).Read (Signal.rename Sum.inl (x i)) g ∧
      (M i).profile 0 < g 0 ∧ (M i).profile ≤ g) :
    T.normPress P t M x w ≤ T.normPress P t N y w := by
  rw [← add_zero (T.normPress P t N y w)]
  apply T.normPress_compare P ht
  rw [add_zero]
  exact normPress_le_base_of_read _ _ ht _ _ _ hr
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Contraction ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K L X I Y J B : Type} [Field K] {v : AbsoluteValue K ℝ} {p : PlanePrice v}
  [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
  [TopologicalSpace K] [DiscreteTopology K]
theorem Laws.contract [AddCommMonoid B] (law : Laws p)
    (a : Graded K L X I) (b : Graded K L Y J) (r : Deg X I ≃+ Deg Y J × B)
    (u : Deg X I → K) (hu : a.degreeView.Pure u)
    (hl : b.label.center ≤ a.label.center)
    (hr : b.degreeView.comap (fun d => (r d).1) ≤ a.degreeView)
    (hsum : ∀ l e, HasSum (fun i => a.coeff l (r.symm (e, i)) * u (r.symm (e, i)))
      (b.coeff l e))
    (hscore : ∀ e i, u (r.symm (e, i)) ≠ 0 →
      b.score e + Real.log (v (u (r.symm (e, i)))) ≤ a.score (r.symm (e, i))) :
    b.pressure p ≤ a.pressure p := by
  classical
  let a' := { a with
    score := (b.score.comp (AddMonoidHom.fst ..)).comp r.toAddMonoidHom
    coeff := fun l d => a.coeff l d * u d }
  have h₁ : a'.pressure p ≤ a.pressure p := by
    rw [← add_zero (a.pressure p), ← EReal.coe_zero]
    refine law.diagonal a a' (.refl _) u hu ?_ le_rfl (fun _ _ => rfl) ?_
    · rfl
    · rintro d
      change u d ≠ 0 → b.score (r d).1 + Real.log (v (u d)) ≤ a.score d + 0
      simpa using hscore (r d).1 (r d).2
  apply le_trans _ h₁
  let U : L → Deg X I → Deg Y J → ℕ := fun _ d e => if (r d).1 = e then 1 else 0
  let φ := Nat.castRingHom K
  have hs (l) (e) : HasSum (fun d => a'.coeff l d * φ (U l d e)) (b.coeff l e) := by
    let f (i) := r.symm (e, i)
    have hi : Function.Injective f := fun _ _ h => (Prod.mk.inj (r.symm.injective h)).2
    refine (hi.hasSum_iff ?_).mp ?_
    · intro d hd
      have hne : (r d).1 ≠ e := fun h =>
        hd ⟨(r d).2, by simp [f, ← h]⟩
      simp [U, hne]
    · simpa [Function.comp_def, f, U, a'] using hsum l e
  have hf (l) (e) := (hs l e).summable.hasFiniteSupport_of_discreteTopology
  rw [← add_zero (a'.pressure p), ← EReal.coe_zero]
  refine law.kernel a' b φ (fun _ => p.ultra.apply_natCast_le_one)
    U hl ?_ hf ?_ ?_
  · exact View.pure_eq b.degreeView_separates (fun _ _ _ h => hr h.2.1) (fun _ _ _ h => h.2.2)
  · intro l e
    rw [← (hs l e).tsum_eq, tsum_eq_finsum (hf l e)]
  · intro l d e h
    by_cases h' : (r d).1 = e
    · change b.score e ≤ b.score (r d).1 + 0
      rw [h', add_zero]
    · simp [U, h'] at h
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Law ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
section
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
def Integral (D : LocalData R K p) (w : BoseWeight K L X) : Prop :=
  ∀ ⦃t P H⦄, D.Admissible t P H → ∀ l, IntegralSeries P.v (w l)
def Good [Finite X] [Finite L] (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : Bose R L Y⦄ ⦃e : X → Y⦄, T.Embeds U e →
    ∀ ⦃v : BoseWeight K L Y⦄, D.Integral v →
      D.Balanced U (BoseWeight.rename e w * v)
end
class PhaseLaw : Prop where
  phase {R K L X : Type} [CommRing R] [Field K] [CharZero K] [Finite L] [Finite X]
    {p : ℕ} [Fact p.Prime] {D : LocalData R K p} {T : Bose R L X}
    {w : BoseWeight K L X} (hw : D.Good T w)
    {n : ℕ} {x y : Signal R L X} {f g : PL} (hx : T.Tag p n x f) (hn : n ≤ p)
    (hy : T.Tapped y g) (hy0 : ∀ l, MvPolynomial.constantCoeff (y l) = 0)
    (gap : ∃ δ : ℝ, 0 < δ ∧ ∀ P, n * D.beta + δ ≤ f P + g (-P)) :
    D.Good T (w * D.phase n (x * y))
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.PhaseIntegral ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open PowerSeries
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}
lemma Admissible.image {D : LocalData R K p} {t P H}
    (ha : D.Admissible t P H) (l : L) (x : Signal R L X) :
    IntegralSeries P.v (D.image l x) := by
  intro d
  rw [image_apply, Signal.map_apply]
  simp only [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  exact ha.integral _
variable [CharZero K] [hp : Fact p.Prime] (D : LocalData R K p) {x : Signal R L X}
lemma integral_phase_unscaled (hx : x.Vanishes) : D.Integral (D.phase 0 x) := by
  intro t P H ha l
  exact (ha.image l x).subst P.price.ultra (D.hasSubst_image hx l)
    (D.integral_exp_zero P.price.ultra ha.lt_one)
lemma integral_phase_divisible {n : ℕ} (hn : n ≤ p) (hx : x.Vanishes)
    (hd : (p : Signal R L X) ∣ x) : D.Integral (D.phase n x) := by
  intro t P H ha l
  have hi := D.integral_exp_zero P.price.ultra ha.lt_one
  rw [exp, pow_zero, mul_one] at hi
  have hs := (D.hasSubst_image hx l).smul' (D.s ^ n)
  rw [D.phase_eq_exp n hx, mul_smul, ← subst_rescale _ hs]
  refine IntegralSeries.subst P.price.ultra ?_ hs hi
  obtain ⟨y, rfl⟩ := hd
  rw [map_mul, map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_comm]
  exact (ha.image l y).smul (D.av_p_mul_s_pow ha.lt_one hn)
lemma integral_phase_frob (hx : x.Vanishes) :
    D.Integral (D.phase 1 x * D.phase p (-(x ^ p))) := by
  intro t P H ha l
  rw [Pi.mul_apply, D.phase_eq_exp 1 hx, D.phase_eq_exp p (hx.pow hp.out.ne_zero).neg,
    ← subst_exp_add ((D.hasSubst_image hx l).smul' _)
      ((D.hasSubst_image (hx.pow hp.out.ne_zero).neg l).smul' _),
    pow_one, map_neg, map_pow, smul_neg, ← sub_eq_add_neg]
  have h := D.hasSubst_image hx l
  have ha' := (ha.image l x).subst P.price.ultra h (D.dwork_integral P.price.ultra ha.lt_one)
  rw [subst_comp_subst_apply (.of_constantCoeff_zero' _) h, subst_sub h,
    subst_smul h, subst_smul h, subst_pow h, subst_X h] at ha'
  · exact ha'
  · simp [PowerSeries.smul_eq_C_mul, hp.out.ne_zero]
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Rescale ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R K L X : Type} [CommRing R] [Field K]
namespace BoseWeight
def rescale (c : X → R) : BoseWeight R L X →+* BoseWeight R L X :=
  RingHom.pi fun l => (MvPowerSeries.rescale c).comp (Pi.evalRingHom _ l)
lemma rescale_apply (c : X → R) (w : BoseWeight R L X) (l : L) :
    rescale c w l = MvPowerSeries.rescale c (w l) := rfl
end BoseWeight
def Pricing.adjust (P : Pricing R K) (t : ℝ) (a : K) (J : Pair) : Pair :=
  ⟨J.site, J.b + Real.log (P.v a) * t⟩
@[simp]
lemma Pricing.adjust_one (P : Pricing R K) (t : ℝ) (J : Pair) :
    P.adjust t 1 J = J := by simp [adjust]
namespace Bose
open Graded
private def factor (c : X → K) (r : X →₀ ℕ) : K :=
  r.prod fun i n => c i ^ n
private lemma factor_ne_zero {c : X → K} (h : ∀ i, c i ≠ 0) (r) : factor c r ≠ 0 :=
  Finsupp.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)
variable (P : Pricing R K)
private lemma sum_adjust (t : ℝ) {c : X → K} (h : ∀ i, c i ≠ 0) (J : X → Pair)
    (r : X →₀ ℕ) :
    r.sum (fun i n => n * (P.adjust t (c i) (J i)).b) =
      r.sum (fun i n => n * (J i).b) + Real.log (P.v (factor c r)) * t := by
  rw [factor, map_finsuppProd, Finsupp.log_prod]
  · simp only [Pricing.adjust, mul_add, ← mul_assoc, map_pow, Real.log_pow, Finsupp.sum,
      Finset.sum_add_distrib, Finset.sum_mul]
  · simp [h]
variable (T : Bose R L X) (w : BoseWeight K L X) {c : X → K} {u : T.I → K}
private lemma entry_rescale (hu : ∀ i, u i ≠ 0)
    (h : ∀ l i, MvPowerSeries.rescale c (series P l (T.tap i)) =
      u i • series P l (T.tap i)) (l : L) (d : Deg X T.I) :
    T.entry P (BoseWeight.rescale c w) l d =
      T.entry P w l d * (factor c d.1 * (factor u d.2)⁻¹) := by
  have he : MvPowerSeries.rescale c (series P l (T.powers d.2)) =
      factor u d.2 • series P l (T.powers d.2) := by
    simp only [powers, factor, map_prod, map_pow, h, smul_pow, Finsupp.prod,
      Finset.prod_smul]
  rw [← mul_assoc, mul_comm (T.entry ..) (factor ..), ← div_eq_mul_inv,
    eq_div_iff (factor_ne_zero hu _), entry, entry, factor.eq_def c,
    ← MvPowerSeries.coeff_rescale, map_mul (MvPowerSeries.rescale _), he, mul_smul_comm,
    map_smul, smul_eq_mul, BoseWeight.rescale_apply, mul_comm]
theorem press_rescale [Graded.Law] [Finite L] [Finite X] {t : ℝ} (ht : t ≠ 0)
    (hc : ∀ i, c i ≠ 0) (hu : ∀ i, u i ≠ 0)
    (h : ∀ l i, MvPowerSeries.rescale c (series P l (T.tap i)) =
      u i • series P l (T.tap i)) :
    (T.place (fun i => P.adjust t (c i) (T.row i)) (fun i => P.adjust t (u i) (T.loc i))).press
        P t (BoseWeight.rescale c w) =
      T.press P t w := by
  rw [← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).diagonal_eq _ _ (.refl _)
    (fun d => factor c d.1 * (factor u d.2)⁻¹)
    (fun d => mul_ne_zero (factor_ne_zero hc _) (inv_ne_zero (factor_ne_zero hu _)))
    ?_ (View.ext fun _ _ _ => Iff.rfl) rfl (entry_rescale P T w hu h) ?_
  · let := Fintype.ofFinite X
    let := Fintype.ofFinite T.I
    simp only [factor, Finsupp.prod_pow]
    refine View.Pure.mul ?_ (View.Pure.hom ?_ invMonoidHom)
    · refine View.pure_prod fun i _ => View.Has.pure (s := (T.row i).site) fun _ _ e => ?_
      exact congrArg _ (e.1 i rfl)
    · refine View.pure_prod fun i _ => View.Has.pure (s := (T.loc i).site) fun _ _ e => ?_
      exact congrArg _ (e.2 i rfl)
  · intro d
    simp only [table, place, score, AddEquiv.refl_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [sum_adjust P t hc, sum_adjust P t hu, ← div_eq_mul_inv, map_div₀,
      Real.log_div ((map_ne_zero _).mpr (factor_ne_zero hc _))
        ((map_ne_zero _).mpr (factor_ne_zero hu _))]
    field_simp
    ring
end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Paired ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation
variable {R K L X : Type} [CommRing R] [Field K]
  {T : Bose R L X} {A J B : Pair}
  (P : Pricing R K) {t : ℝ} {w : BoseWeight K L (X ⊕ Bool)}
section Translate
variable {z : Bool → Signal R L X}
private lemma embeds_shifted :
    T.Embeds ((T.paired A J B).shift z) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := by
    rw [← Signal.shift_rename z]
    exact Bose.Taps.tap (T := (T.paired A J B).shift z) (Sum.inl i)
lemma embeds (T : Bose R L X) (A J B : Pair) :
    T.Embeds (T.paired A J B) Sum.inl :=
  (T.embeds_addRows _).trans (Bose.embeds_addTaps ..)
private lemma restore (hJ : T.Taps (z false) J) :
    (T.paired A J B).Embeds ((T.paired A J B).shift z) id := by
  refine Bose.embeds_id le_rfl rfl ?_
  rintro (i | _)
  · exact (embeds_shifted (T := T)).tap i
  · let V := (T.paired A J B).shift z
    have shifted : V.Taps (Signal.shift z (Signal.var (.inr false))) J :=
      Bose.Taps.tap (T := V) (Sum.inr ())
    change V.Taps (Signal.var (.inr false)) J
    simpa [Signal.shift_var, Signal.shiftVar] using shifted.sub (embeds_shifted.taps hJ)
variable [Bose.Law] [Finite X] [Finite L]
private lemma shift_le (ht : 0 < t)
    (hA : T.Taps (z false) A) (hJ : T.Taps (z false) J) (hB : T.Taps (z true) B)
    (h0 : ∀ i l, MvPolynomial.constantCoeff (z i l) = 0) :
    (T.paired A J B).press P t (BoseWeight.shift (fun i => Signal.map P.map (z i)) w) ≤
      (T.paired A J B).press P t w := by
  have law := Bose.Law.at_scale P ht
  refine (law.press_mono_id (restore hJ) _).trans (law.shift_le _ z ?_ h0 w)
  intro i
  apply (embeds ..).taps
  cases i
  · exact hA
  · exact hB
lemma press_shift (ht : 0 < t)
    (hA : T.Taps (z false) A) (hJ : T.Taps (z false) J) (hB : T.Taps (z true) B)
    (h0 : ∀ i l, MvPolynomial.constantCoeff (z i l) = 0) :
    (T.paired A J B).press P t (BoseWeight.shift (fun i => Signal.map P.map (z i)) w) =
      (T.paired A J B).press P t w := by
  refine le_antisymm (shift_le P ht hA hJ hB h0)
    (le_trans ?_ (shift_le P (z := -z) ht hA.neg hJ.neg hB.neg (by simp [h0])))
  have e : (fun i => Signal.map P.map ((-z) i)) = -(fun i => Signal.map P.map (z i)) :=
    funext fun _ => map_neg ..
  rw [e, BoseWeight.shift_neg_shift]
  simp [Signal.map_apply, h0]
end Translate
section Scale
def factors (a b : K) : X ⊕ Bool → K :=
  Sum.elim (fun _ => 1) (fun i => cond i b a)
lemma rescale_X (c : X → K) (i : X) :
    MvPowerSeries.rescale c (MvPowerSeries.X i) = c i • MvPowerSeries.X i := by
  rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_X (.smul_X _)]
  rfl
variable [Finite X]
lemma rescale_factors_rename (a b : K) (f : MvPowerSeries X K) :
    MvPowerSeries.rescale (factors a b) (MvPowerSeries.rename Sum.inl f) =
      MvPowerSeries.rename Sum.inl f := by
  rw [MvPowerSeries.rescale_eq_subst, SeriesBlocks.subst_rename_of_eq _ (.smul_X _)]
  exact fun _ => one_smul K _
lemma rescale_rename (a b : K) (w : BoseWeight K L X) :
    BoseWeight.rescale (factors a b) (BoseWeight.rename Sum.inl w) = BoseWeight.rename Sum.inl w :=
  funext fun _ => rescale_factors_rename ..
lemma press_rescale [Graded.Law] [Finite L] (ht : t ≠ 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (T.paired (P.adjust t a A) (P.adjust t a J) (P.adjust t b B)).press P t
        (BoseWeight.rescale (factors a b) w) =
      (T.paired A J B).press P t w := by
  let u : (T.paired A J B).I → K := Sum.elim (fun _ => 1) (fun _ => a)
  refine Eq.trans ?_ ((T.paired A J B).press_rescale P w ht (c := factors a b) (u := u) ?_ ?_ ?_)
  · refine congrArg (fun V => Bose.press V P t (BoseWeight.rescale (factors a b) w))
      (Bose.ext rfl (funext ?_) rfl (heq_of_eq (funext ?_)) HEq.rfl)
    · rintro (i | i)
      · exact (P.adjust_one _ _).symm
      · cases i <;> rfl
    · rintro (i | _)
      · exact (P.adjust_one _ _).symm
      · rfl
  · simp [factors, ha, hb]
  · rintro (i | _)
    · exact one_ne_zero
    · exact ha
  · rintro l (i | _)
    · change MvPowerSeries.rescale _ (Bose.series P l (Signal.rename Sum.inl (T.tap i))) =
        (1 : K) • Bose.series P l (Signal.rename Sum.inl (T.tap i))
      rw [Bose.series_rename, rescale_factors_rename, one_smul]
    · change MvPowerSeries.rescale (factors a b) (Bose.series P l (Signal.var (.inr false))) =
        a • Bose.series P l (Signal.var (.inr false))
      rw [Bose.series_var, rescale_X]
      rfl
end Scale
end OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Separate ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {R K L X : Type} [CommRing R] [Field K] [CharZero K]
  {p : ℕ} (D : LocalData R K p)
omit [CharZero K] in
private lemma Signal.Vanishes.map {x : Signal R L X} (h : x.Vanishes) (φ : R →+* K) :
    (Signal.map φ x).Vanishes :=
  fun _ => by simp [Signal.map_apply, h _]
namespace LocalData
private lemma rescale_phase (c : X → K) (n m : ℕ) {x : Signal R L X} (hx : x.Vanishes)
    (h : ∀ l, MvPowerSeries.rescale c (D.image l x) = D.s ^ m • D.image l x) :
    BoseWeight.rescale c (D.phase n x) = D.phase (n + m) x := by
  funext l
  rw [BoseWeight.rescale_apply, MvPowerSeries.rescale_eq_subst,
    D.subst_phase n hx _ (.smul_X _), ← MvPowerSeries.rescale_eq_subst, h l, exp,
    subst_rescale _ ((D.hasSubst_image hx l).smul' _), smul_smul, mul_assoc,
    D.phase_eq_exp _ hx, pow_add]
private lemma shift_phase {Y : Type} [Finite X] [Finite Y] {z : Y → Signal R L X}
    (hz : ∀ i, (z i).Vanishes) (n : ℕ) {x : Signal R L (X ⊕ Y)} (hx : x.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (z i)) (D.phase n x) =
      D.phase n (Signal.shift z x) := by
  funext l
  rw [BoseWeight.shift_apply,
    D.subst_phase n hx _ (Signal.hasSubst_shiftVar (fun i => (hz i).map _) _),
    image_apply, Signal.subst_shiftVar, ← Signal.map_shift, phase_apply, image_apply]
open PairedTranslation
variable [Finite X] (w : BoseWeight K L X) (a b : ℕ)
def separated (x y : Signal R L X) : BoseWeight K L (X ⊕ Bool) :=
  D.pairedWeight w * D.phase a ((Signal.rename Sum.inl) x * (Signal.var (Sum.inr true))) * D.phase b ((Signal.rename Sum.inl) y * (Signal.var (Sum.inr false)))
variable {x y : Signal R L X}
private def offset (x y : Signal R L X) (i : Bool) : Signal R L X :=
  cond i (-y) (-x)
omit [Finite X] in
private lemma offset_vanishes (hx : x.Vanishes) (hy : y.Vanishes) (i) :
    (offset x y i).Vanishes := by
  cases i
  · exact hx.neg
  · exact hy.neg
private lemma conjugate (hx : x.Vanishes) (hy : y.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (offset x y i))
        (BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b))
          (D.pairedWeight (w * D.phase (a + b) (x * y)))) =
      BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b)) (D.separated w a b x y) := by
  have hu : (Signal.var (Sum.inr false) : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have hv : (Signal.var (Sum.inr true) : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have huv := hv.mul_left (-(Signal.var (Sum.inr false)))
  have hxv := hv.mul_left ((Signal.rename Sum.inl) x)
  have hyu := hu.mul_left ((Signal.rename Sum.inl) y)
  unfold separated pairedWeight
  simp only [map_mul (BoseWeight.rescale _), rescale_rename]
  rw [D.rescale_phase _ 0 (a + b) huv, zero_add, D.rescale_phase _ a b hxv,
    D.rescale_phase _ b a hyu, add_comm b a]
  ·
    have hz := offset_vanishes hx hy
    have hz' := fun i => (hz i).map D.φ
    rw [BoseWeight.shift_mul hz', BoseWeight.shift_rename hz', map_mul,
      D.rename_phase _ (hx.mul_right y), map_mul, D.shift_phase hz _ huv]
    simp only [map_mul, map_neg, Signal.shift_var, Signal.shiftVar, Sum.elim_inr, offset,
      Bool.cond_false, Bool.cond_true, mul_assoc]
    rw [← D.phase_add _ hxv hyu, ← D.phase_add _ huv (hxv.add hyu),
      ← D.phase_add _ ((hx.rename _).mul_right _) ((hv.add (hy.rename _).neg).mul_left _)]
    congr 2
    ring
  rotate_right
  · intro l
    rw [map_mul, map_neg, image_var, image_var, map_mul, map_neg, rescale_X, rescale_X,
      ← smul_neg, smul_mul_smul_comm, pow_add]
    rfl
  all_goals
    intro l
    rw [map_mul, image_rename, image_var, map_mul, rescale_factors_rename, rescale_X,
      mul_smul_comm]
    rfl
section
variable [Fact p.Prime] [Finite L] [Bose.Law] {D w a b} {T : Bose R L X} {A J B : Pair}
  (hx : x.Vanishes) (hy : y.Vanishes)
  (hA : T.Taps x ⟨A.site, A.b + a * D.beta⟩)
  (hJ : T.Taps x ⟨J.site, J.b + a * D.beta⟩)
  (hB : T.Taps y ⟨B.site, B.b + b * D.beta⟩)
include hx hy hA hJ hB
private lemma press_separated {P : Pricing R K} {t : ℝ} (ht : 0 < t) (hm : P.map = D.φ)
    (hs : Real.log (P.v D.s) * t ≤ D.beta) :
    (T.paired A J B).press P t (D.pairedWeight (w * D.phase (a + b) (x * y))) =
      (T.paired A J B).press P t (D.separated w a b x y) := by
  have ha := pow_ne_zero a D.s_ne_zero
  have hb := pow_ne_zero b D.s_ne_zero
  have h {z : Signal R L X} {n : ℕ} {C : Pair} (hz : T.Taps z ⟨C.site, C.b + n * D.beta⟩) :
      T.Taps (-z) (P.adjust t (D.s ^ n) C) := by
    unfold Pricing.adjust
    rw [map_pow, Real.log_pow, mul_assoc]
    exact hz.neg.lower (add_le_add_right (mul_le_mul_of_nonneg_left hs n.cast_nonneg) _)
  conv_lhs =>
    rw [← press_rescale P ht.ne' ha hb,
      ← press_shift P (z := offset x y) ht (h hA) (h hJ) (h hB) (offset_vanishes hx hy)]
  rw [hm, D.conjugate w a b hx hy, press_rescale P ht.ne' ha hb]
lemma balanced_of_separated (h : D.Balanced (T.paired A J B) (D.separated w a b x y)) :
    D.Balanced (T.paired A J B) (D.pairedWeight (w * D.phase (a + b) (x * y))) := by
  refine Rel.mono h (fun _ _ _ ha => ?_) (fun _ _ _ ha => ?_)
  · refine (press_separated hx hy hA hJ hB ha.pos ha.hot_map ?_).le
    rw [ha.hot_s, div_mul_cancel₀ _ ha.pos.ne']
  · refine (press_separated hx hy hA hJ hB ha.pos ha.cold_map ?_).ge
    rw [ha.cold, zero_mul]
    exact D.beta_pos.le
end
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Good ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {R K L X Y : Type} [CommRing R] [Field K] {p : ℕ}
  {D : LocalData R K p} {T : Bose R L X} {U : Bose R L Y} {w v : BoseWeight K L X}
lemma Integral.one : D.Integral (1 : BoseWeight K L X) :=
  fun {_ _ _} _ _ => IntegralSeries.one
lemma Integral.mul (hw : D.Integral w) (hv : D.Integral v) : D.Integral (w * v) :=
  fun {_ P _} ha l => (hw ha l).mul P.price.ultra (hv ha l)
variable [Finite X]
lemma Integral.rename (hw : D.Integral w) (e : X → Y) : D.Integral (BoseWeight.rename e w) :=
  fun {_ P _} ha l => (hw ha l).rename P.price.ultra e
variable [Finite L]
lemma Admissible.pressure_le {t P H} (ha : D.Admissible t P H)
    {I : Type} [Finite I] (a : Graded K L X I)
    (hi : ∀ l d, P.v (a.coeff l d) ≤ 1) :
    a.pressure P.price ≤ a.pressure H.price := by
  refine Graded.pressure_le_of_cost_le rfl fun n _ d => ha.bound _ fun i => ?_
  by_cases h : i ∈ Set.range (a.sectorView n d).encode
  · obtain ⟨j, rfl⟩ := h
    rw [(a.sectorView_separates n d).expand_encode, Graded.sector, map_prod]
    exact Finset.prod_le_one (fun _ _ => P.v.nonneg _) (fun _ _ => hi _ _)
  · rw [View.expand_of_notMem _ _ h, map_zero]
    exact zero_le_one
lemma Admissible.press_le {t P H} (ha : D.Admissible t P H) (T : Bose R L X)
    (hi : ∀ l, IntegralSeries P.v (w l)) :
    T.press P t w ≤ T.press H t w := by
  have he : T.press H t w = ((T.map P.map).graded t w).pressure H.price :=
    congrArg (fun φ => ((T.map φ).graded t w).pressure H.price)
      (ha.cold_map.trans ha.hot_map.symm)
  rw [he]
  refine ha.pressure_le _ fun l d => ?_
  erw [Bose.graded_coeff, Bose.powers_map, Signal.map_apply, Bose.coe_map]
  refine (hi l).mul P.price.ultra ?_ d.1
  intro i
  rw [MvPowerSeries.coeff_map]
  exact P.integral _
lemma Integral.balanced (hw : D.Integral w) (T : Bose R L X) : D.Balanced T w :=
  Rel.of_le fun _ _ _ ha => ha.press_le T (hw ha)
lemma Integral.good (hw : D.Integral w) (T : Bose R L X) : D.Good T w := by
  intro Y _ U e _ v hv
  exact ((hw.rename e).mul hv).balanced U
namespace Good
lemma one : D.Good T 1 := Integral.one.good _
lemma balanced (h : D.Good T w) : D.Balanced T w := by
  simpa using h (.refl T) Integral.one
lemma rename [Finite Y] {e : X → Y} (h : D.Good T w) (he : T.Embeds U e) :
    D.Good U (BoseWeight.rename e w) := by
  intro Z _ V e' he' v hv
  rw [BoseWeight.rename_rename]
  exact h (he.trans he') hv
lemma mul (h : D.Good T w) (hi : D.Integral v) : D.Good T (w * v) := by
  intro Y _ U e he u hu
  rw [map_mul, mul_assoc]
  exact h he ((hi.rename e).mul hu)
lemma mul_prod {ι : Type*} {s : Finset ι} {z : ι → BoseWeight K L X} (h : D.Good T w)
    (hi : ∀ i ∈ s, ∀ v, D.Good T v → D.Good T (v * z i)) :
    D.Good T (w * ∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simpa
  | @insert _ _ ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc]
    rw [Finset.forall_mem_insert] at hi
    exact ih (hi.1 w h) hi.2
end Good
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.TagPressure ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Bose Pressure.Exchange
variable {R K L X Y ι : Type} [CommRing R] [Field K] {p : ℕ}
private lemma Bose.Embeds.eligible
    {T : Bose R L X} {U : Bose R L Y} {f : X → Y}
    (h : T.Embeds U f) {z : Signal R L X} {F : SimpleMask}
    {n : ℕ} (he : T.Eligible p z F n) :
    U.Eligible p (Signal.rename f z) F n := by
  obtain ⟨l, δ, ht, hδ, hg⟩ := he.gap
  exact ⟨h.read he.read, he.neg, he.small, l, δ, h.tag ht, hδ, hg⟩
namespace LocalData
section
variable (D : LocalData R K p) (T : Bose R L X) (F : SimpleMask) (n : ℕ)
private def swapped : Bose R L (X ⊕ Unit) :=
  T.phaseSide (D.loweredDual n F.head) (fun y => D.loweredDual n (F.row y))
private lemma embeds_swapped : T.Embeds (D.swapped T F n) Sum.inl :=
  (T.embeds_addRows _).trans (embeds_addTaps ..)
private lemma tapped_swapped :
    ∃ g, (D.swapped T F n).Tapped (Signal.var (.inr ())) g ∧
      ∀ x, n * D.beta - g (-x) ≤ F.profile x := by
  let a (y : Option F.Y) := D.loweredDual n (y.elim F.head F.row)
  refine ⟨finSup (fun y => (a y).pl), Tapped.finSup ?_, fun x => ?_⟩
  · intro y
    apply Taps.tapped
    cases y with
    | none => exact Taps.row (T := D.swapped T F n) (.inr ())
    | some y => exact taps_addTaps _ _ _ y
  · have h (y : Option F.Y) :
        n * D.beta - y.elim F.head F.row x ≤ finSup (fun y => (a y).pl) (-x) :=
      (D.loweredDual_neg n (y.elim F.head F.row) x).symm.le.trans
        (le_finSup (fun y => (a y).pl) y (-x))
    rw [F.le_profile]
    exact ⟨sub_le_comm.mp (h none), fun y => sub_le_comm.mp (h (some y))⟩
private lemma good_swapped [PhaseLaw] [Fact p.Prime] [CharZero K] [Finite X] [Finite L]
    {z : Signal R L X} (he : T.Eligible p z F n)
    {w : BoseWeight K L X} (hw : D.Good T w) :
    D.Good (D.swapped T F n) (D.phaseWeight n z w) := by
  obtain ⟨l, δ, ht, hδ, hgap⟩ := he.gap
  obtain ⟨g, hu, hg⟩ := D.tapped_swapped T F n
  have emb := D.embeds_swapped T F n
  refine PhaseLaw.phase (hw.rename emb) (emb.tag ht) he.small hu
    (Signal.Vanishes.var _) ⟨δ, hδ, fun x => ?_⟩
  linear_combination hg x + hgap x
end
variable [Finite X] [Finite L] [Finite ι]
section reorder
variable (T : Bose R L X) (w : BoseWeight K L X) (M : ι → Mask) (z : ι → Signal R L X)
    (P : Pricing R K) (t : ℝ)
private def familyPress : EReal :=
  (T.masks M z).press P t (BoseWeight.rename Sum.inl w)
variable [Bose.Law] {t} (ht : 0 < t)
include ht
private lemma peel (i : ι) (a : Pair) (ha : ∀ j, (M i).head j = a)
    (he : ∀ y, IsEmpty ((M i).J y)) :
    familyPress T w M z P t =
      ((T.masks (fun k : {k // k ≠ i} => M k) (fun k => z k)).maskSide a
        (M i).row (Signal.rename Sum.inl (z i))).press P t
        (BoseWeight.rename Sum.inl (BoseWeight.rename Sum.inl w)) := by
  rw [familyPress, T.press_masks_split P ht w M z i]
  apply (Law.at_scale P ht).press_yoneda_id
  intro Y _ V f _
  rw [mask, maskSide, addTaps_embeds_iff, addTap_embeds_iff]
  simp [Mask.Tap, Sum.forall, Mask.tapSig, Mask.tapLoc, ha]
  exact fun _ _ b => (he b.1).elim b.2
private lemma press_swap_comm [CharZero K] (D : LocalData R K p)
    (F : SimpleMask) (n : ℕ) (x : Signal R L X) :
    (D.swapped (T.masks M z) F n).press P t
      (D.phaseWeight n (Signal.rename Sum.inl x) (BoseWeight.rename Sum.inl w)) =
    familyPress (D.swapped T F n) (D.phaseWeight n x w) M
      (fun i => Signal.rename Sum.inl (z i)) P t := by
  let e := swapRight X (Σ i, (M i).Y) Unit
  unfold familyPress
  refine (Law.at_scale P ht).press_yoneda e ?_ ?_
  · simp only [phaseWeight, map_mul, BoseWeight.rename_rename,
      D.rename_phase n ((Signal.Vanishes.var _).mul_left _),
      Signal.rename_var, Signal.rename_rename]
    rfl
  · intro Z _ V f hf
    have h := hf.comp e.injective
    unfold swapped phaseSide
    rw [addTaps_embeds_iff, addRows_embeds_iff h,
      masks_embeds_iff (h.comp Sum.inl_injective), masks_embeds_iff hf,
      addTaps_embeds_iff, addRows_embeds_iff (hf.comp Sum.inl_injective)]
    simp only [Signal.rename_rename, Signal.rename_var, and_assoc]
    exact and_congr_right' (and_comm.trans and_assoc)
end reorder
variable [Fact p.Prime] [CharZero K] [Mask.Law]
section step
variable (D : LocalData R K p)
    (T : Bose R L X) (w : BoseWeight K L X)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ) (i : ι)
private lemma step_hot (he : T.Eligible p (z i) (F i) (n i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in Filter.atTop, ∀ P H, D.Admissible t P H →
      familyPress T w (fun k => (F k).mask) z P t ≤
      familyPress (D.swapped T (F i) (n i)) (D.phaseWeight (n i) (z i) w)
        (fun k : {k // k ≠ i} => (F k).mask)
        (fun k => Signal.rename Sum.inl (z k)) P t + ε := by
  intro ε hε
  have emb := T.embeds_masks (fun k : {k // k ≠ i} => (F k).mask) (fun k => z k)
  have hx := D.exchange_hot (F i).head _ (n i) (emb.read he.read) he.neg (F i).head_lt
    (BoseWeight.rename Sum.inl w) ε hε
  filter_upwards [hx] with t ht P H ha
  rw [peel _ _ _ _ _ ha.pos i (F i).head (fun _ => rfl) (fun _ => inferInstanceAs (IsEmpty Empty)),
    ← press_swap_comm _ _ _ _ _ ha.pos]
  exact ht P H ha
private lemma step_cold {t : ℝ} {P H : Pricing R K} (ha : D.Admissible t P H) :
    familyPress T w (fun k => D.lower (F k) (n k)) z H t =
      familyPress (D.swapped T (F i) (n i)) (D.phaseWeight (n i) (z i) w)
        (fun k : {k // k ≠ i} => D.lower (F k) (n k))
        (fun k => Signal.rename Sum.inl (z k)) H t := by
  let a := (D.lower (F i) (n i)).head ()
  rw [peel _ _ _ _ _ ha.pos i a (fun _ => rfl) (fun _ => inferInstanceAs (IsEmpty Empty)),
    ← press_swap_comm _ _ _ _ _ ha.pos]
  exact exchange_cold ha _ a _ (n i) _ _
end step
variable [PhaseLaw] {D : LocalData R K p} {T : Bose R L X} {w : BoseWeight K L X}
private lemma raw (hw : D.Good T w)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ)
    (he : ∀ i, T.Eligible p (z i) (F i) (n i)) :
    D.Rel (familyPress T w (fun i => (F i).mask) z)
      (familyPress T w (fun i => D.lower (F i) (n i)) z) := by
  induction hc : Nat.card ι using Nat.strong_induction_on generalizing ι X with
  | h c ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      exact Rel.mono hw.balanced
        (fun _ _ _ ha => (T.press_masks_empty _ ha.pos w _ _).le)
        (fun _ _ _ ha => (T.press_masks_empty _ ha.pos w _ _).ge)
    | inr h =>
      obtain ⟨i⟩ := h
      have hw' := D.good_swapped T (F i) (n i) (he i) hw
      have emb := D.embeds_swapped T (F i) (n i)
      have hlt : Nat.card {k // k ≠ i} < c := by
        rw [← hc]
        exact Finite.card_subtype_lt fun h => h rfl
      have hnext := ih _ hlt hw' (fun k : {k // k ≠ i} => Signal.rename Sum.inl (z k))
        (fun k => F k) (fun k => n k) (fun k => emb.eligible (he k)) rfl
      exact (hnext.trans_left (D.step_hot T w z F n i (he i))).mono
        (fun _ _ _ _ => le_rfl)
        (fun _ _ _ ha => (D.step_cold T w z F n i ha).ge)
theorem tagPressure (hw : D.Good T w)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ)
    (he : ∀ i, T.Eligible p (z i) (F i) (n i)) :
    D.Rel (fun P t => T.normPress P t (fun i => (F i).mask) z w)
      (fun H t => T.normPress H t (fun i => D.lower (F i) (n i)) z w) := by
  have hd (i : ι) (t : ℝ) : (D.lower (F i) (n i)).dummy t = (F i).mask.dummy t := by
    simp [lower, Mask.dummy]
  simp only [normPress, hd]
  exact (raw hw z F n he).sub (fun t => ∑ᶠ i, (F i).mask.dummy t)
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Envelope ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open Bose Pressure.Exchange
section
variable {R K L X Y ι : Type} [CommRing R] [Field K] {p : ℕ}
    {D : LocalData R K p} {T : Bose R L X}
private lemma TagCover.rename {U : Bose R L Y} {e : X → Y}
    {z : Signal R L X} {f g : PL} (h : D.TagCover T z f g)
    (he : T.Embeds U e) :
    D.TagCover U (Signal.rename e z) f g := by
  obtain ⟨α, hf, n, l, δ, ht, hc⟩ := h
  exact ⟨α, hf, n, l, δ, fun a => ⟨(ht a).1, he.tag (ht a).2.1, (ht a).2.2⟩, hc⟩
variable [Fact p.Prime] [CharZero K] [Finite X] [Finite L] [Finite ι]
    [Mask.Law] [PhaseLaw]
private lemma relative_to_base
    (plus : ι → Mask) (z : ι → Signal R L X) (g : ι → PL)
    (hr : ∀ i, T.Read (z i) (0 ⊔ g i))
    (h0 : ∀ i, (plus i).profile 0 < 0)
    (hc : ∀ i, D.TagCover T (z i) (plus i).profile (g i)) :
    D.Rel (fun P t => T.normPress P t plus z) (fun H t => T.press H t) := by
  choose α hα F n he hl hu using fun i =>
    (hc i).exists_eligible ((hr i).mono le_sup_left) (h0 i)
  let M (j : Σ i, α i) := (F j.1 j.2).mask
  let y (j : Σ i, α i) := z j.1
  have hex := tagPressure (D := D) (T := T) Good.one y
    (fun j => F j.1 j.2) (fun j => n j.1 j.2) (fun j => he _ _)
  refine hex.mono (fun t P H ha => ?_) (fun t P H ha => ?_)
  ·
    refine T.normPress_le_of_read P ha.pos _ plus z M y (fun i => ?_)
    let f (o : Option (α i)) :=
      o.elim (0 ⊔ g i) (fun j => (F i j).profile)
    refine ⟨finSup f, Read.finSup ?_, ?_, fun x => ?_⟩
    · rintro (_ | j)
      · exact (T.embeds_masks M y).read (hr i)
      · exact T.read_masks M y ⟨i, j⟩
    · exact (h0 i).trans_le ((le_max_left _ _).trans (le_finSup f none 0))
    · rcases le_or_gt ((plus i).profile x) (max 0 (g i x)) with h | h
      · exact h.trans (le_finSup f none x)
      · obtain ⟨j, hj⟩ := hu i x h
        exact hj.trans (le_finSup f (some j) x)
  ·
    apply T.normPress_le_base_of_read H ha.pos
    rintro ⟨i, j⟩
    exact ⟨_, hr i, ((he i j).lower_neg D).trans_le (le_max_left ..), hl i j⟩
end
theorem envelopeLaw [Mask.Law] [PhaseLaw] : EnvelopeLaw where
  compare D T plus minus z hz h0 hc := by
    have emb := T.embeds_masks minus z
    have hr (i) : (T.masks minus z).Read (Signal.rename Sum.inl (z i))
        (0 ⊔ (minus i).profile) :=
      .sup (emb.read (by simpa using Read.tap (hz i))) (T.read_masks minus z i)
    have h := relative_to_base plus _ _ hr h0 (fun i => (hc i).rename emb)
    refine (h.sub (fun t => ∑ᶠ i, (minus i).dummy t)).mono ?_ ?_
    · intro t P H ha
      rw [EReal.le_sub_iff_add_le (by simp) (by simp)]
      simpa only [map_one] using T.normPress_add_le P ha.pos 1 plus z minus z
    · intro t P H ha
      rw [normPress, map_one]
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Valid ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {R K L X Y : Type} [CommRing R] [Field K] {p : ℕ}
  {T : Bose R L X} {U : Bose R L Y} {e : X → Y}
  {D : LocalData R K p} {x y z η : Signal R L X} {f g : PL} {n : ℕ}
def Test (D : LocalData R K p) (T : Bose R L X) (n : ℕ) (f : PL)
    (η : Signal R L X) : Prop :=
  η.Vanishes ∧ ∃ g, T.Tapped η g ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ P, n * D.beta + δ ≤ f P + g (-P)
namespace Test
lemma mono (h : D.Test T n f η) (hle : f ≤ g) : D.Test T n g η := by
  obtain ⟨h0, _, ht, _, hδ, h⟩ := h
  exact ⟨h0, _, ht, _, hδ, fun P => (h P).trans (add_le_add_left (hle P) _)⟩
lemma rename (h : D.Test T n f η) (he : T.Embeds U e) :
    D.Test U n f (Signal.rename e η) := by
  obtain ⟨h0, _, ht, h⟩ := h
  exact ⟨h0.rename _, _, he.tapped ht, h⟩
lemma smul (h : D.Test T n f η) (r : R) : D.Test T n f (r • η) := by
  obtain ⟨h0, _, ht, h⟩ := h
  exact ⟨h0.smul _, _, ht.smul _, h⟩
lemma of_pair {a : Pair} (h : D.Test T n a.pl η) :
    ∃ b, n * D.beta < a.b + b ∧ T.Taps η ⟨a.site, b⟩ := by
  obtain ⟨_, _, ht, δ, hδ, h⟩ := h
  refine ⟨n * D.beta + δ - a.b, by linarith, ht.2 _ fun P => ?_⟩
  specialize h (-P)
  rw [Pair.pl_apply, Pair.apply_def, inner_neg_right, neg_neg] at h
  rw [Pair.pl_apply, Pair.mk_apply]
  linarith
lemma of_const {c : ℝ} (h : D.Test T n (.const c) η) :
    ∃ d, n * D.beta < c + d ∧ T.Taps η ⟨0, d⟩ := by
  have h' : D.Test T n (Pair.mk 0 c).pl η := h.mono fun _ => by simp
  exact h'.of_pair
lemma mk_const {c d : ℝ} (h0 : η.Vanishes) (ht : T.Taps η ⟨0, d⟩)
    (h : n * D.beta < c + d) : D.Test T n (.const c) η :=
  ⟨h0, _, ht.tapped, _, sub_pos.mpr h, by simp⟩
lemma frob [hp : Fact p.Prime] (h : D.Test T 1 f η)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : D.Test T p g (η ^ p) := by
  obtain ⟨h0, _, ht, δ, hδ, h⟩ := h
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  refine ⟨h0.pow hp.out.ne_zero, _, ht.pow hp.out.pos, _, mul_pos hp' hδ, fun P => ?_⟩
  specialize hfg ((p : ℝ)⁻¹ • P)
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hp'.ne'] at hfg
  specialize h ((p : ℝ)⁻¹ • P)
  rw [Nat.cast_one, one_mul] at h
  rw [PL.rescale_apply, smul_neg, div_inv_eq_mul]
  linarith only [hfg, mul_le_mul_of_nonneg_left h hp'.le]
end Test
variable [CharZero K] [Finite L]
def Valid (D : LocalData R K p) (T : Bose R L X) (n : ℕ)
    (x : Signal R L X) (f : PL) : Prop :=
  ∀ ⦃Y : Type⦄ [Finite Y] ⦃U : Bose R L Y⦄ ⦃e : X → Y⦄, T.Embeds U e →
    ∀ ⦃η⦄, D.Test U n f η →
      ∀ ⦃w⦄, D.Good U w →
        D.Balanced U (w * D.phase n (Signal.rename e x * η))
namespace Valid
lemma rename (hx : D.Valid T n x f) (he : T.Embeds U e) :
    D.Valid U n (Signal.rename e x) f := by
  intro _ _ _ _ he' _ h _ hw
  rw [Signal.rename_rename]
  exact hx (he.trans he') h hw
lemma good [Finite X] (hx : D.Valid T n x f) (hη : D.Test T n f η)
    {w : BoseWeight K L X} (hw : D.Good T w) :
    D.Good T (w * D.phase n (x * η)) := by
  intro _ _ _ _ he _ hi
  rw [map_mul, D.rename_phase n (hη.1.mul_left x), map_mul, mul_right_comm]
  exact hx he (hη.rename he) ((hw.rename he).mul hi)
lemma mono (hx : D.Valid T n x f) (hle : g ≤ f) : D.Valid T n x g := by
  intro _ _ _ _ he _ hη _ hw
  exact hx he (hη.mono hle) hw
lemma smul (hx : D.Valid T n x f) (r : R) : D.Valid T n (r • x) f := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_smul, smul_mul_assoc, ← mul_smul_comm]
  exact hx he (hη.smul r) hw
lemma add (hx : D.Valid T n x f) (hy : D.Valid T n y g) :
    D.Valid T n (x + y) (f ⊓ g) := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_add, add_mul, D.phase_add n (hη.1.mul_left _) (hη.1.mul_left _), ← mul_assoc]
  exact hy he (hη.mono inf_le_right) ((hx.rename he).good (hη.mono inf_le_left) hw)
lemma mul {c : ℝ} (hx : D.Valid T n x (.const c)) (hy : T.Taps y 0) :
    D.Valid T n (x * y) (.const c) := by
  intro _ _ _ _ he _ hη _ hw
  obtain ⟨d, hd, ht⟩ := hη.of_const
  rw [map_mul, mul_assoc]
  refine hx he (.mk_const (hη.1.mul_left _) ?_ hd) hw
  simpa using Bose.Taps.mul (a := 0) (he.taps hy) ht
variable [Fact p.Prime]
lemma bottom : D.Valid T 0 x f := by
  intro _ _ _ _ _ _ hη _ hw
  exact (hw.mul (D.integral_phase_unscaled (hη.1.mul_left _))).balanced
lemma dvd (hx : (p : Signal R L X) ∣ x) (hn : n ≤ p) : D.Valid T n x f := by
  intro _ _ _ e _ η hη _ hw
  refine (hw.mul (D.integral_phase_divisible hn (hη.1.mul_left _) ?_)).balanced
  apply dvd_mul_of_dvd_left _ η
  simpa using map_dvd (Signal.rename e) hx
lemma frob (hz : D.Valid T p z g) (hd : (p : Signal R L X) ∣ x ^ p - z)
    (hfg : ∀ P, p * f P ≤ g (p • P)) : D.Valid T 1 x f := by
  have hx : D.Valid T p (x ^ p) g := by
    rw [← sub_add_cancel (x ^ p) z]
    exact ((dvd hd le_rfl).add hz).mono (le_inf le_rfl le_rfl)
  intro _ _ _ e he _ hη w hw
  have h0 := hη.1.mul_left (Signal.rename e x)
  have h := hx he (hη.frob hfg) (hw.mul (D.integral_phase_frob h0))
  rw [map_pow, ← mul_pow, ← mul_assoc w, mul_right_comm, mul_assoc,
    D.phase_mul_neg p (h0.pow (Fact.out : p.Prime).ne_zero), mul_one] at h
  exact h
end Valid
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Maximum ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
open OAI.NumberTheory.Transcendence.Tensor
private lemma splitting_mask {f g h : PL} {b : ℝ}
    (hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ P, b + δ ≤ (f ⊔ g) P + h (-P)) :
    ∃ M : Mask, (∀ P, M.profile P < h P) ∧
      ∀ c, ∃ k : PL, (k = f ∨ k = g) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ P, b + δ ≤ k P + M.clause c (-P) := by
  obtain ⟨δ, hδ, hgap⟩ := hgap
  let K : Bool → PL := fun i => cond i g f
  obtain ⟨M, π, hlo, hhi⟩ := Mask.exists_approx
    (fun i => PL.const (b + δ) + (K i).rescale (-1)) (half_pos hδ)
  refine ⟨M, fun P => ?_, fun c => ?_⟩
  · specialize hgap (-P)
    rw [neg_neg, PL.sup_apply] at hgap
    have h₁ := hhi false P
    have h₂ := hhi true P
    simp [K] at h₁ h₂
    rcases max_choice (f (-P)) (g (-P)) with h | h <;> rw [h] at hgap <;> linarith
  · refine ⟨K (π c), by cases π c <;> simp [K], _, half_pos hδ, fun P => ?_⟩
    specialize hlo c (-P)
    simp at hlo
    linarith
variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ} [Finite L]
  {D : LocalData R K p} {T : Bose R L X}
variable [CharZero K] {n : ℕ} {x : Signal R L X} {f g : PL}
lemma Valid.sup [Mask.Law] (hf : D.Valid T n x f) (hg : D.Valid T n x g) :
    D.Valid T n x (f ⊔ g) := by
  intro Y _ U e he η hη w hw
  obtain ⟨h0, _, ht, hgap⟩ := hη
  obtain ⟨M, hM, hs⟩ := splitting_mask hgap
  refine mask_cancel ht.read hM ?_
  let y := M.share Sum.inr (Signal.rename Sum.inl η)
  have hy0 (c) : (y c).Vanishes := by
    cases c with
    | none => exact (h0.rename _).sub (.sum (fun _ _ => .var _))
    | some a => exact .var _
  have hsplit : Signal.rename Sum.inl η = ∑ c, y c := (M.sum_share _ _).symm
  have hU := U.embeds_mask M η
  rw [map_mul, D.rename_phase n (h0.mul_left _), map_mul, Signal.rename_rename, hsplit,
    Finset.mul_sum, D.phase_sum n (fun c _ => (hy0 c).mul_left _)]
  refine Good.balanced ((hw.rename hU).mul_prod fun c _ _ hv => ?_)
  obtain ⟨k, hk, hc⟩ := hs c
  have hk' : D.Valid T n x k := hk.elim (fun e => e.symm ▸ hf) (fun e => e.symm ▸ hg)
  exact (hk'.rename (he.trans hU)).good
    ⟨hy0 c, _, (U.applied_mask M η).tappedShare c, hc⟩ hv
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Tap ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Graded
variable {R K L X : Type} [Field K]
namespace Bose
open scoped MvPowerSeries.WithPiTopology
private lemma sum_tap [UniformSpace K] [DiscreteUniformity K]
    (T : Bose K L X) (a : Pair) (z : Signal K L X) (f : PowerSeries K)
    (t : ℝ) (w w' : BoseWeight K L X)
    (l : L) (hz : PowerSeries.HasSubst (z l : MvPowerSeries X K))
    (hw : w' l = w l * PowerSeries.subst ↑(z l) f)
    (e : Deg X T.I) :
    HasSum (fun j => ((T.addTap a z).graded t w).coeff l (splitTap.symm (e, j)) *
      PowerSeries.coeff j f)
      ((T.graded t w').coeff l e) := by
  rw [graded_coeff, hw, mul_right_comm,
    ← PowerSeries.coe_substAlgHom hz, PowerSeries.substAlgHom_eq_aeval]
  convert! ((PowerSeries.hasSum_aeval hz.hasEval f).mul_left _).map
    (MvPowerSeries.coeff e.1) (MvPowerSeries.WithPiTopology.continuous_coeff K _) using 1
  funext j
  rw [graded_coeff, splitTap_symm, powers_addTap, Pi.mul_apply, Pi.pow_apply,
    MvPolynomial.coe_mul, MvPolynomial.coe_pow, ← mul_assoc, mul_comm]
  dsimp [Function.comp_apply]
  rw [mul_smul_comm, map_smul, smul_eq_mul]
variable [Finite L] [Finite X]
private lemma tap_contraction [Graded.Law] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (T : Bose K L X) (a : Pair) (z : Signal K L X) (f : PowerSeries K)
    (t : ℝ) (w w' : BoseWeight K L X)
    (hz : ∀ l, PowerSeries.HasSubst (z l : MvPowerSeries X K))
    (hw : ∀ l, w' l = w l * PowerSeries.subst ↑(z l) f)
    (hc : ∀ j, Real.log (v (PowerSeries.coeff j f)) ≤ j * a.b / t) :
    (T.graded t w').pressure p ≤ ((T.addTap a z).graded t w).pressure p := by
  let : UniformSpace K := ⊥
  have : DiscreteUniformity K := ⟨rfl⟩
  refine (Graded.Law.press p).contract _ _ splitTap (fun d =>
    PowerSeries.coeff (splitTap d).2 f) ?_ le_rfl ?_ ?_ ?_
  · refine View.Has.pure (s := a.site) (fun _ _ h => ?_)
    exact congrArg (fun j => PowerSeries.coeff j f) (h.2 (.inr ()) rfl)
  · exact fun _ _ _ h => ⟨h.1, fun i => h.2 (.inl i)⟩
  · intro l e
    simp only [AddEquiv.apply_symm_apply]
    exact sum_tap T a z f t w w' l (hz l) (hw l) e
  · intro e j _
    rw [AddEquiv.apply_symm_apply]
    change T.score t e + Real.log (v (PowerSeries.coeff j f)) ≤
      (T.addTap a z).score t (splitTap.symm (e, j))
    rw [score_addTap]
    gcongr
    exact hc _
end Bose
namespace LocalData
variable [CommRing R] [CharZero K] [Finite L] [Bose.Law] {p : ℕ}
  {D : LocalData R K p} {T : Bose R L X}
private lemma insert_le [Finite X] (P : Pricing R K) (hP : P.map = D.φ)
    {t : ℝ} (ht : 0 < t) (n : ℕ) (w : BoseWeight K L X)
    {z : Signal R L X} {a : Pair} (hz : T.Taps z a) (h0 : z.Vanishes)
    (hc : ∀ j, Real.log (P.v (PowerSeries.coeff j (D.exp n))) ≤ j * a.b / t) :
    T.press P t (w * D.phase n z) ≤ T.press P t w := by
  have he : (T.addTap a z).press P t w = T.press P t w :=
    (Bose.Law.at_scale P ht).press_addTaps (fun _ => hz) w
  let r (U : Bose K L X) := (U.graded t w).pressure P.price
  change r ((T.addTap a z).map P.map) = _ at he
  rw [Bose.map_addTap] at he
  rw [← he]
  refine Bose.tap_contraction _ _ _ _ (D.exp n) _ _ _ ?_ ?_ hc
  · rw [hP]
    exact D.hasSubst_image h0
  · intro l
    rw [hP]
    rfl
variable [hp : Fact p.Prime]
private lemma insertion [Finite X] {w : BoseWeight K L X}
    (hw : D.Balanced T w)
    {z : Signal R L X} {a : Pair} (hz : T.Taps z a) (h0 : z.Vanishes)
    {n : ℕ} (ha : n * D.beta ≤ a.b) :
    D.Balanced T (w * D.phase n z) := by
  refine Rel.mono hw (fun t P H h => ?_) (fun t P H h => ?_)
  · refine insert_le _ h.hot_map h.pos _ _ hz h0 (fun j => ?_)
    rw [D.coeff_exp, map_mul, Real.log_mul (P.v.pos (D.coeff_ne_zero j)).ne'
      (P.v.pos (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))).ne',
      map_pow, map_pow, Real.log_pow, Real.log_pow, h.hot_s,
      ← mul_div_assoc, ← mul_div_assoc]
    refine (add_le_of_nonpos_left (Real.log_nonpos (P.v.nonneg _) (h.coeff_le_one j))).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) h.pos.le
  · have hb : 0 ≤ a.b := (mul_nonneg (Nat.cast_nonneg _) D.beta_pos.le).trans ha
    have hc (j : ℕ) (x : K) : Real.log (H.v x) ≤ j * a.b / t := by
      rw [h.cold]; exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hb) h.pos.le
    have h' := insert_le _ h.cold_map h.pos n (w * D.phase n z) hz.neg h0.neg
      (fun j => hc j _)
    rwa [mul_assoc, D.phase_mul_neg _ h0, mul_one] at h'
theorem Valid.tap {x : Signal R L X} {a : Pair} (hx : T.Taps x a) {n : ℕ} :
    D.Valid T n x a.pl := by
  intro _ _ _ _ he _ hη _ hw
  obtain ⟨b, hb, ht⟩ := hη.of_pair
  exact insertion hw.balanced (Bose.Taps.mul (a := a.b) (he.taps hx) ht) (hη.1.mul_left _) hb.le
end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Proof ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
variable {R K L X : Type} [CommRing R] [Field K] [CharZero K] [Finite L]
  {p : ℕ} [Fact p.Prime] {D : LocalData R K p} {T : Bose R L X}
  {x y : Signal R L X} {n : ℕ} {f : PL}
namespace Valid
section Paired
variable [Bose.Law] [PairedLaw] {c : ℝ} {C : Pair} {a b : ℕ}
  (hx : D.Valid T a x (.const c)) (hy : D.Valid T b y (.const c))
  (xt : T.Taps x 0) (yt : T.Taps y 0) (hc : 0 < c) (hx0 : x.Vanishes)
  (hC : T.Taps x C) (hCc : c ≤ C.b)
include hx hy xt yt hc hx0 hC hCc
private lemma paired [Finite X] {η : Signal R L X}
    (hη : D.Test T (a + b) (.const c) η) {w} (hw : D.Good T w) :
    D.Balanced T (w * D.phase (a + b) (x * (y * η))) := by
  obtain ⟨d, hd, ht⟩ := hη.of_const
  rw [Nat.cast_add, add_mul] at hd
  let A : Pair := ⟨C.site, C.b - a * D.beta⟩
  let J : Pair := ⟨0, 0 - a * D.beta⟩
  let B : Pair := ⟨0, d - b * D.beta⟩
  have hJ : J.b < A.b := sub_lt_sub_right (lt_of_lt_of_le hc hCc) _
  have hB : -B.b < A.b := by dsimp [A, B]; linarith
  change T.Taps x ⟨0, 0⟩ at xt
  change T.Taps y ⟨0, 0⟩ at yt
  refine PairedLaw.cancel hJ hB (balanced_of_separated hx0 (hη.1.mul_left y) ?_ ?_ ?_ ?_)
  · simpa only [A, sub_add_cancel] using hC
  · simpa only [J, sub_add_cancel] using xt
  · simpa only [B, sub_add_cancel, zero_add] using yt.mul ht
  have he := PairedTranslation.embeds T A J B
  have hv : D.Test (T.paired A J B) a (.const c) (Signal.var (Sum.inr true)) :=
    Test.mk_const (.var _) (Bose.Taps.row (T := T.paired A J B) _) (by linarith)
  have hu : (T.paired A J B).Taps (Signal.var (Sum.inr false)) J :=
    Bose.Taps.tap (T := T.paired A J B) (Sum.inr ())
  have hηu : D.Test (T.paired A J B) b (.const c) ((Signal.rename Sum.inl) η * (Signal.var (Sum.inr false))) :=
    Test.mk_const (.mul_left (.var _) _) ((he.taps ht).mul hu) (by linarith)
  unfold separated
  rw [map_mul, mul_assoc ((Signal.rename Sum.inl) y)]
  refine hy he hηu ((hx.rename he).good hv ?_)
  exact (hw.rename he).mul (D.integral_phase_unscaled (.mul_left (.var _) _))
private lemma mul_add : D.Valid T (a + b) (x * y) (.const c) := by
  intro _ _ _ _ he _ hη _ hw
  rw [map_mul, mul_assoc]
  exact paired (hx.rename he) (hy.rename he) (he.taps xt) (he.taps yt)
    hc (hx0.rename _) (he.taps hC) hCc hη hw
end Paired
variable [Mask.Law]
private lemma read (hx : T.Read x f) : D.Valid T n x f := by
  induction hx with
  | tap h => exact tap h
  | add _ _ ix iy => exact add ix iy
  | sup _ _ if₁ if₂ => exact sup if₁ if₂
  | mono _ h i => exact mono i h
private lemma of_tag [PairedLaw] (hx : T.Tag p n x f) (hn : n ≤ p) : D.Valid T n x f := by
  induction hx with
  | bottom => exact bottom
  | read h => exact read h
  | dvd h => exact dvd h hn
  | frob hz hd h => exact frob (read hz) hd h
  | add _ _ ix iy => exact add (ix hn) (iy hn)
  | sup _ _ if₁ if₂ => exact sup (if₁ hn) (if₂ hn)
  | mono _ h i => exact mono (i hn) h
  | smul _ r i => exact smul (i hn) r
  | mul _ hy ix => exact mul (ix hn) hy
  | mul_add _ _ xt yt hc hx0 hC hCc ix iy =>
    exact mul_add (ix (by omega)) (iy (by omega)) xt yt hc hx0 hC hCc
end Valid
theorem phaseLaw_of_paired [Mask.Law] [PairedLaw] : PhaseLaw where
  phase hw _ _ _ _ _ hx hn hy hy0 gap := (Valid.of_tag hx hn).good ⟨hy0, _, hy, gap⟩ hw
end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end


section
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
theorem OMAFold.N9e4dba0423e1.sol_H2 : OMAFold.N9e4dba0423e1.H2 := by
  intro hMask
  haveI := hMask
  have hPh : PhaseLaw := @phaseLaw_of_paired hMask (@pairedLaw hMask)
  exact @envelopeLaw hMask hPh
end
end


-- === FOLDED CHILD H3 ===
section

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ExtendedRiemannHypothesis, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Hull ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
def offers (f : A → ℝ) (x : A) : Set ℝ :=
  {r | ∃ (I : Type) (_ : Fintype I) (y : I → A), ∑ i, y i = x ∧
    r = ∑ i, f (y i)}
def hull (f : A → ℝ) (x : A) := sInf (offers f x)
lemma single_mem_offers (f : A → ℝ) (x : A) : f x ∈ offers f x :=
  ⟨Unit, inferInstance, fun _ => x, by rw [Fintype.sum_unique], by rw [Fintype.sum_unique]⟩
lemma offers_nonempty (f : A → ℝ) (x : A) : (offers f x).Nonempty :=
  ⟨_, single_mem_offers ..⟩
variable {f : A → ℝ} {g : B → ℝ} (hf : ∀ x, 0 ≤ f x)
include hf
lemma offers_lower (x : A) : 0 ∈ lowerBounds (offers f x) := by
  rintro _ ⟨I, _, y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => hf _
lemma hull_glb (x : A) : IsGLB (offers f x) (hull f x) :=
  isGLB_csInf (offers_nonempty ..) ⟨_, offers_lower hf _⟩
lemma hull_nonneg (x : A) : 0 ≤ hull f x := (hull_glb hf _).2 (offers_lower hf _)
lemma hull_le (x : A) : hull f x ≤ f x := (hull_glb hf _).1 (single_mem_offers ..)
lemma hull_zero : hull f 0 = 0 := by
  refine le_antisymm ((hull_glb hf _).1 ?_) (hull_nonneg hf _)
  exact ⟨Empty, inferInstance, 0, by simp, by simp⟩
lemma hull_add_le (x y : A) :
    hull f (x + y) ≤ hull f x + hull f y := by
  apply ((hull_glb hf _).add (hull_glb hf _)).2
  rintro _ ⟨_, ⟨I, _, z, rfl, rfl⟩, _, ⟨J, _, u, rfl, rfl⟩, rfl⟩
  exact (hull_glb hf _).1 ⟨I ⊕ J, inferInstance, Sum.elim z u, by simp, by simp⟩
lemma hull_sum_le {I : Type*} (s : Finset I) (x : I → A) :
    hull f (∑ i ∈ s, x i) ≤ ∑ i ∈ s, hull f (x i) :=
  Finset.apply_prod_le_sum_apply (α := Multiplicative A) (f := fun i => .ofAdd (x i)) s
    (fun x => hull f x.toAdd) (hull_zero hf).le (fun _ _ => hull_add_le hf ..)
lemma hull_map_le_mul (hg : ∀ y, 0 ≤ g y) (e : A →+ B) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x, g (e x) ≤ r * f x) (x : A) :
    hull g (e x) ≤ r * hull f x := by
  apply ((hull_glb hf _).mul_left hr).2
  rintro _ ⟨_, ⟨I, _, y, rfl, rfl⟩, rfl⟩
  dsimp only
  rw [map_sum, Finset.mul_sum]
  exact (hull_sum_le hg ..).trans <| Finset.sum_le_sum fun _ _ =>
    (hull_le hg _).trans (h _)
lemma hull_map_le (hg : ∀ y, 0 ≤ g y) (e : A →+ B)
    (h : ∀ x, g (e x) ≤ f x) (x : A) :
    hull g (e x) ≤ hull f x := by
  rw [← one_mul (hull f x)]
  exact hull_map_le_mul hf hg e zero_le_one (by simpa) x
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Infinity ===
section
noncomputable section
open NumberField
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
namespace Place.Infinity
open NumberField.InfinitePlace
variable (v : InfinitePlace K)
def equivMathlib :
    (Place.inf v).Completion ≃ₐ[K] v.Completion where
  __ := (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm
  commutes' _ := rfl
lemma isometry_equivMathlib : Isometry (equivMathlib v) :=
  Isometry.of_dist_eq fun _ _ => rfl
def embedding : (Place.inf v).Completion →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp (equivMathlib v).toRingEquiv.toRingHom
lemma isometry_embedding : Isometry (embedding v) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).comp (isometry_equivMathlib v)
@[simp] lemma embedding_algebraMap (x : K) :
    embedding v (algebraMap K (Place.inf v).Completion x) = v.embedding x :=
  InfinitePlace.Completion.extensionEmbedding_coe v (WithAbs.toAbs v.val x)
@[simp] lemma norm_embedding (x) : ‖embedding v x‖ = ‖x‖ :=
  (isometry_embedding v).norm_map_of_map_zero (map_zero _) x
variable {v}
def ringEquivReal (hv : v.IsReal) : (Place.inf v).Completion ≃+* ℝ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal hv)
@[simp] lemma coe_ringEquivReal (hv : v.IsReal) (x) :
    (ringEquivReal hv x : ℂ) = embedding v x :=
  InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hv _
lemma isometry_ringEquivReal (hv : v.IsReal) : Isometry (ringEquivReal hv) :=
  (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).comp
    (isometry_equivMathlib v)
def ringEquivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃+* ℂ :=
  (equivMathlib v).toRingEquiv.trans
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)
lemma ringEquivComplex_apply (hv : v.IsComplex) (x) :
    ringEquivComplex hv x = embedding v x := rfl
variable (v)
lemma exists_ofReal :
    ∃ f : ℝ →+* (Place.inf v).Completion, ∀ r, embedding v (f r) = r := by
  rcases v.isReal_or_isComplex with h | h
  · refine ⟨(ringEquivReal h).symm.toRingHom, fun r => ?_⟩
    rw [← coe_ringEquivReal h]
    exact congrArg (fun x : ℝ => (x:ℂ)) ((ringEquivReal h).apply_symm_apply r)
  · exact ⟨(ringEquivComplex h).symm.toRingHom.comp Complex.ofRealHom,
      fun r => (ringEquivComplex h).apply_symm_apply (r:ℂ)⟩
instance : NormedAlgebra ℝ (Place.inf v).Completion where
  toAlgebra := (exists_ofReal v).choose.toAlgebra
  norm_smul_le r x := by
    change ‖(exists_ofReal v).choose r * x‖ ≤ _
    rw [norm_mul, ←norm_embedding, (exists_ofReal v).choose_spec, Complex.norm_real]
@[simp] lemma embedding_algebraMap_real (r : ℝ) :
    embedding v (algebraMap ℝ _ r) = r :=
  (exists_ofReal v).choose_spec r
variable {v}
def equivReal (hv : v.IsReal) : (Place.inf v).Completion ≃ₐ[ℝ] ℝ where
  __ := ringEquivReal hv
  commutes' x := Complex.ofReal_injective
    ((coe_ringEquivReal hv _).trans (embedding_algebraMap_real v x))
@[simp] lemma coe_equivReal (hv : v.IsReal) (x) :
    (equivReal hv x : ℂ) = embedding v x :=
  coe_ringEquivReal hv x
lemma isometry_equivReal (hv : v.IsReal) : Isometry (equivReal hv) :=
  isometry_ringEquivReal hv
@[simp] lemma norm_equivReal (hv : v.IsReal) (x) : ‖equivReal hv x‖ = ‖x‖ :=
  (isometry_equivReal hv).norm_map_of_map_zero (map_zero _) x
@[simp] lemma equivReal_algebraMap (hv : v.IsReal) (x : K) :
    equivReal hv (algebraMap K _ x) = InfinitePlace.embedding_of_isReal hv x :=
  Complex.ofReal_injective (by simp)
def equivComplex (hv : v.IsComplex) : (Place.inf v).Completion ≃ₐ[ℝ] ℂ where
  __ := ringEquivComplex hv
  commutes' := embedding_algebraMap_real v
lemma equivComplex_apply (hv : v.IsComplex) (x) :
    equivComplex hv x = embedding v x := rfl
lemma isometry_equivComplex (hv : v.IsComplex) : Isometry (equivComplex hv) :=
  isometry_embedding v
@[simp] lemma norm_equivComplex (hv : v.IsComplex) (x) :
    ‖equivComplex hv x‖ = ‖x‖ :=
  norm_embedding _ _
@[simp] lemma equivComplex_algebraMap (hv : v.IsComplex) (x : K) :
    equivComplex hv (algebraMap K _ x) = v.embedding x :=
  embedding_algebraMap _ _
variable (v)
lemma finrank : Module.finrank ℝ (Place.inf v).Completion = v.mult := by
  rw [InfinitePlace.mult]
  split
  · rename_i h; rw [(equivReal h).toLinearEquiv.finrank_eq, Module.finrank_self]
  · rename_i h
    rw [not_isReal_iff_isComplex] at h
    rw [(equivComplex h).toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
instance : FiniteDimensional ℝ (Place.inf v).Completion :=
  FiniteDimensional.of_finrank_pos (by rw [finrank]; exact InfinitePlace.mult_pos)
lemma proper : ProperSpace (Place.inf v).Completion := inferInstance
end Place.Infinity
structure RootI (K : Type*) [Field K] where
  val : K
  sq : val ^ 2 = -1
namespace RootI
open NumberField.InfinitePlace
variable (i : RootI K) (v : InfinitePlace K)
include i
section
omit i
variable {A B : Type*} [Field A] [Field B]
def map (f : A →+* B) (j : RootI A) : RootI B where
  val := f j.val
  sq := by rw [← map_pow, j.sq, map_neg, map_one]
@[simp] lemma val_map (f : A →+* B) (j : RootI A) :
    (j.map f).val = f j.val := rfl
end
omit [NumberField K] in
lemma isComplex : v.IsComplex := by
  rw [← not_isReal_iff_isComplex]
  intro h
  have hsq := (i.map (embedding_of_isReal h)).sq
  linarith [sq_nonneg (i.map (embedding_of_isReal h)).val]
omit [NumberField K] in
lemma mult_eq : v.mult = 2 := mult_isComplex ⟨v, i.isComplex v⟩
lemma exists_equiv : ∃ e : (Place.inf v).Completion ≃ₐ[ℝ] ℂ, Isometry e ∧
    e (algebraMap K _ i.val) = Complex.I := by
  let e := Place.Infinity.equivComplex (i.isComplex v)
  let z := algebraMap K (Place.inf v).Completion i.val
  have he : Isometry e := Place.Infinity.isometry_equivComplex _
  have h : e z ^ 2 = Complex.I ^ 2 := by rw [← map_pow]; simp [z, ← map_pow, i.sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨e, he, h⟩
  · refine ⟨e.trans Complex.conjAe, Complex.conjLIE.isometry.comp he, ?_⟩
    change (starRingEnd ℂ) (e z) = _
    simp [h]
def algEquiv : (Place.inf v).Completion ≃ₐ[ℝ] ℂ :=
  (i.exists_equiv v).choose
def equiv : (Place.inf v).Completion ≃+* ℂ :=
  (i.algEquiv v).toRingEquiv
def embedding : K →+* ℂ :=
  (i.equiv v).toRingHom.comp (algebraMap K _)
lemma isometry_equiv : Isometry (i.equiv v) :=
  (i.exists_equiv v).choose_spec.1
@[simp] lemma embedding_val : i.embedding v i.val = Complex.I :=
  (i.exists_equiv v).choose_spec.2
@[simp] lemma equiv_algebraMap (x : K) :
    i.equiv v (algebraMap K _ x) = i.embedding v x := rfl
@[simp] lemma equiv_algebraMap_real (x : ℝ) :
    i.equiv v (algebraMap ℝ _ x) = x :=
  (i.algEquiv v).commutes x
lemma algEquiv_apply (x) :
    i.algEquiv v x = i.equiv v x := rfl
@[simp] lemma norm_equiv (x) : ‖i.equiv v x‖ = ‖x‖ :=
  (i.isometry_equiv v).norm_map_of_map_zero (map_zero _) x
@[simp] lemma norm_equiv_symm (x) : ‖(i.equiv v).symm x‖ = ‖x‖ := by
  rw [← i.norm_equiv v, RingEquiv.apply_symm_apply]
@[simp] lemma norm_embedding (x) : ‖i.embedding v x‖ = v x := by
  rw [← equiv_algebraMap, norm_equiv, Place.norm_algebraMap]
  rfl
@[simp] lemma mk_embedding : InfinitePlace.mk (i.embedding v) = v :=
  InfinitePlace.ext _ _ (i.norm_embedding v)
lemma embedding_injective : Function.Injective i.embedding :=
  Function.LeftInverse.injective (i.mk_embedding)
lemma embedding_eq_iff (σ : K →+* ℂ) :
    i.embedding v = σ ↔ InfinitePlace.mk σ = v ∧ σ i.val = Complex.I := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact ⟨i.mk_embedding _, i.embedding_val _⟩
  · rintro ⟨h, hs⟩
    rcases InfinitePlace.mk_eq_iff.mp ((i.mk_embedding v).trans h.symm) with e | e
    · exact e
    · rw [←e, ComplexEmbedding.conjugate_coe_eq, i.embedding_val, Complex.conj_I] at hs
      exfalso
      exact (neg_ne_self.mpr Complex.I_ne_zero) hs
lemma embedding_mk (σ : K →+* ℂ) (hσ : σ i.val = Complex.I) :
    i.embedding (.mk σ) = σ :=
  (i.embedding_eq_iff _ _).mpr ⟨rfl, hσ⟩
lemma embedding_comap (f : K →+* L) (w : InfinitePlace L) :
    i.embedding (w.comap f) = ((i.map f).embedding w).comp f := by
  rw [embedding_eq_iff, ← InfinitePlace.comap_mk, mk_embedding]
  exact ⟨rfl, (i.map f).embedding_val w⟩
lemma embedding_map_apply (f : K →+* L) (w : InfinitePlace L) (x : K) :
    (i.map f).embedding w (f x) = i.embedding (w.comap f) x :=
  RingHom.congr_fun (i.embedding_comap f w).symm x
lemma place_abv (w : Place K) : w.abv i.val = 1 := by
  apply (sq_eq_sq₀ (w.abv.nonneg _) zero_le_one).mp
  rw [← map_pow, i.sq]
  simp
lemma infinitePlace_apply : v i.val = 1 := i.place_abv (.inf v)
end RootI
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Approx ===
section
noncomputable section
open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors
namespace OAI.NumberTheory.Transcendence.Arith
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
namespace Place
instance (v : Place K) : ProperSpace v.Completion := by
  cases v with
  | inf w => exact Infinity.proper w
  | fin w =>
    have : Fact w.resPrime.val.Prime := ⟨w.resPrime.property⟩
    exact PPlace.proper (⟨w,rfl⟩ : PPlace K w.resPrime.val)
private lemma denseRange_finite [Finite ι] {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  have h := AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial)
    (fun _ _ hij he => hij (hv ((isEquiv_iff_eq _ _).mp he)))
  let f (i) := (algebraMap K (v i).Completion).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc i : Continuous (f i) :=
    ((v i).isometry_comp_withAbs _ (v i).norm_algebraMap).continuous
  have hd i : DenseRange (f i) := by
    apply (v i).denseRange_algebraMap.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x, rfl⟩
  exact (DenseRange.piMap hd).comp h (.piMap hc)
lemma denseRange_algebraMap_pi {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  obtain ⟨I,u,h,hle⟩ := isOpen_pi_iff.mp hs y hy
  have ho : IsOpen (Set.univ.pi fun i : I => u i) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (h i i.property).1)
  obtain ⟨x,hx⟩ := (denseRange_finite (v := fun i : I => v i)
    (hv.comp Subtype.val_injective)).exists_mem_open ho
    ⟨fun i => y i, fun i _ => (h i i.property).2⟩
  exact ⟨_, hle (fun i hi => hx (i := ⟨i,hi⟩) trivial), x, rfl⟩
lemma denseRange_diagonal (K : Type*) [Field K] [NumberField K] :
    DenseRange (algebraMap K ((v : Place K) → v.Completion)) :=
  denseRange_algebraMap_pi injective_id
lemma weak_approx {v : ι → Place K} (hv : Injective v) {s : Set ι} (hs : s.Finite)
    (a : (i : ι) → (v i).Completion) {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i) :
    ∃ x : K, ∀ i ∈ s, ‖algebraMap K _ x - a i‖ < ε i := by
  have ho : IsOpen (s.pi fun i => Metric.ball (a i) (ε i)) :=
    isOpen_set_pi hs (fun _ _ => Metric.isOpen_ball)
  obtain ⟨x,hx⟩ := (denseRange_algebraMap_pi hv).exists_mem_open ho
    ⟨a, fun i hi => Metric.mem_ball_self (hε i hi)⟩
  refine ⟨x, fun i hi => ?_⟩
  rw [← dist_eq_norm]
  exact hx i hi
end Place
namespace FinPlace
lemma exists_small_step (v : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)
lemma crt {s : Set (FinPlace K)} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b, fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)
lemma integral_cutoff {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ b : 𝓞 K, (∀ v ∈ s, v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s, v.abv (b:K) ≤ R v := by
  let e v := if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩ := crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε := e)
    (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
  refine ⟨b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [e, hv] using hb v (Or.inl hv)
  · by_cases h : 1 ≤ R v
    · exact (v.abv_le_one b).trans h
    simpa [e, hv] using (hb v (Or.inr h)).le
lemma strong_approx (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ x : K, ∀ v, ‖algebraMap K _ x - a v‖ ≤ R v := by
  let s := {v | ¬(‖a v‖ ≤ 1 ∧ 1 ≤ R v)}
  have hs : s.Finite := eventually_cofinite.mp (ha.and hR')
  obtain ⟨x,hx⟩ := Place.weak_approx (v := fun v => v.place)
    (fun _ _ => Place.fin.inj) hs a (ε := R) (fun v _ => hR v)
  let d v := R v / max 1 (v.abv x)
  have hd (v) : 0 < d v := div_pos (hR v) (zero_lt_one.trans_le (le_max_left _ _))
  have hd' : ∀ᶠ v in cofinite, 1 ≤ d v := by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one x), hR'] with v hv hv'
    simpa [d, max_eq_left (show v.abv x ≤ 1 from hv)]
  obtain ⟨b,hb,hb'⟩ := integral_cutoff hs (ε := d) (fun v _ => hd v) hd hd'
  refine ⟨b * x, fun v => ?_⟩
  have h {y} (hy : v.abv y ≤ d v) :
      ‖algebraMap K v.place.Completion (y*x)‖ ≤ R v := by
    rw [Place.norm_algebraMap, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (v.abv.nonneg _)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hy)
  by_cases hv : v ∈ s
  · rw [show (b:K)*x = ((b:K)-1)*x+x by ring, map_add, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb v hv).le) (hx v hv).le)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb' v hv)) ?_)
    simp only [s, Set.mem_ofPred_eq, not_not] at hv
    rw [norm_neg]
    exact hv.1.trans hv.2
lemma approx_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : K, (∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v) ∧
      ∀ v ∉ s, v.abv x ≤ 1 := by
  let R v := if v ∈ s then ε v / 2 else 1
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · simpa [R,hv] using hε v hv
    · simp [R,hv]
  obtain ⟨x,hx⟩ := strong_approx (fun v => if v ∈ s then a v else 0)
    (by filter_upwards [hs'] with v hv; simp [hv])
    hR (by filter_upwards [hs'] with v hv; simp [R,hv])
  refine ⟨x, fun v hv => ?_, fun v hv => ?_⟩
  · exact lt_of_le_of_lt (by simpa [R,hv] using hx v) (half_lt_self (hε v hv))
  · simpa [R,hv] using hx v
lemma approx_integer_set {s : Set (FinPlace K)} (hs : s.Finite)
    (a : (v : FinPlace K) → v.place.Completion) (ha : ∀ v ∈ s, ‖a v‖ ≤ 1)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x : 𝓞 K, ∀ v ∈ s, ‖algebraMap K _ (x:K) - a v‖ < ε v := by
  obtain ⟨x,hx,hx'⟩ := approx_set hs a (ε := fun v => min 1 (ε v))
    (fun v hv => lt_min zero_lt_one (hε v hv))
  have hi : IsIntegral ℤ x := by
    rw [isIntegral_iff]
    intro v
    by_cases hv : v ∈ s
    · have h := IsUltrametricDist.norm_add_le_max
        (algebraMap K v.place.Completion x - a v) (a v)
      rw [sub_add_cancel, Place.norm_algebraMap] at h
      exact h.trans (max_le ((hx v hv).le.trans (min_le_left _ _)) (ha v hv))
    · exact hx' v hv
  exact ⟨⟨x,hi⟩, fun v hv => (hx v hv).trans_le (min_le_right _ _)⟩
variable (v : FinPlace K)
lemma approx_integer (a : v.place.Completion) (ha : ‖a‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : 𝓞 K, ‖algebraMap K _ (x:K) - a‖ < ε := by
  obtain ⟨x,hx⟩ := approx_integer_set (Set.finite_singleton v) (Pi.single v a)
    (by simpa) (ε := fun _ => ε) (fun _ _ => hε)
  exact ⟨x, by simpa using hx v rfl⟩
lemma exists_abv_eq_norm (a : v.place.Completion) : ∃ x, v.abv x = ‖a‖ := by
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨x,hx⟩ := v.place.denseRange_algebraMap.exists_dist_lt a (norm_pos_iff.mpr ha)
  rw [dist_comm, dist_eq_norm] at hx
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hx.ne
  rw [sub_add_cancel, Place.norm_algebraMap, max_eq_right hx.le] at e
  exact ⟨x,e⟩
lemma norm_eq_step {a : v.place.Completion} (ha : a ≠ 0) :
    ∃ n : ℤ, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  have hx0 : x ≠ 0 := v.abv.pos_iff.mp (by rw [hx]; exact norm_pos_iff.mpr ha)
  exact ⟨_, hx.symm.trans (v.abv_eq_step hx0)⟩
lemma norm_lt_step_iff (a : v.place.Completion) : ‖a‖ < v.step ↔ ‖a‖ ≤ 1 := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_norm a
  rw [← hx, abv_lt_step_iff]
lemma exists_norm_eq_step_zpow (n : ℤ) : ∃ a : v.place.Completion, ‖a‖ = v.step ^ n := by
  obtain ⟨x,hx⟩ := v.exists_abv_eq_step_zpow n
  exact ⟨algebraMap K _ x, by simpa⟩
end FinPlace
open FractionalIdeal
abbrev FracIdeal (K : Type*) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K
variable {I J : FracIdeal K}
namespace FinPlace
variable (v : FinPlace K)
def radius : FracIdeal K →*₀ ℝ where
  toFun I := if I = 0 then 0 else v.step ^ (- count K v I)
  map_zero' := if_pos rfl
  map_one' := by rw [if_neg one_ne_zero, count_one, neg_zero, zpow_zero]
  map_mul' I J := by
    rcases eq_or_ne I 0 with rfl | hI
    · simp
    rcases eq_or_ne J 0 with rfl | hJ
    · simp
    rw [if_neg (mul_ne_zero hI hJ), if_neg hI, if_neg hJ, count_mul K v hI hJ,
      neg_add, zpow_add₀ v.step_pos.ne']
lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  if_neg hI
lemma radius_pos (hI : I ≠ 0) : 0 < v.radius I := by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _
lemma radius_nonneg (I : FracIdeal K) : 0 ≤ v.radius I := by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le
lemma radius_mono : Monotone v.radius := by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ : J ≠ 0 := by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI, radius_eq v hJ, zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]
  exact count_mono K v hI h
lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]
@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]
lemma eventually_radius (hI : I ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, v.radius I = 1 := by
  filter_upwards [finite_factors I] with v hv
  rw [radius_eq _ hI, hv, neg_zero, zpow_zero]
lemma abv_le_radius {x : K} (hx : x ∈ I) : v.abv x ≤ v.radius I := by
  rw [← radius_span]
  exact v.radius_mono (spanSingleton_le_iff_mem.mpr hx)
lemma le_iff_radius_le : I ≤ J ↔ ∀ v : FinPlace K, v.radius I ≤ v.radius J := by
  refine ⟨fun h v => v.radius_mono h, fun h => ?_⟩
  rcases eq_or_ne I 0 with rfl | hI
  · exact J.zero_le
  have hJ : J ≠ 0 := by
    rintro rfl
    let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
    exact (w.radius_pos hI).not_ge (by simpa using h w)
  suffices hle : I * J⁻¹ ≤ 1 by
    simpa [mul_assoc, inv_mul_cancel₀ hJ] using mul_le_mul_of_nonneg_right hle J.zero_le
  intro x hx
  have hi : IsIntegral ℤ x := (isIntegral_iff x).mpr (fun v => (v.abv_le_radius hx).trans (by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one (v.radius_pos hJ)]
    exact h v))
  exact (mem_one_iff _).mpr ⟨⟨x,hi⟩,rfl⟩
lemma mem_iff_le_radius {x : K} : x ∈ I ↔ ∀ v : FinPlace K, v.abv x ≤ v.radius I := by
  rw [← spanSingleton_le_iff_mem, le_iff_radius_le]
  simp
lemma approx_fracIdeal (hI : I ≠ 0) (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ v, ‖a v‖ ≤ v.radius I) {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ x ∈ I, ∀ v ∈ s, ‖algebraMap K _ x - a v‖ < ε v := by
  let R v := if v ∈ s then min (ε v / 2) (v.radius I) else v.radius I
  have ha' : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1 :=
    (eventually_radius hI).mono fun v hv => (ha v).trans hv.le
  have hR v : 0 < R v := by
    by_cases hv : v ∈ s
    · exact (lt_min (half_pos (hε v hv)) (v.radius_pos hI)).trans_le (if_pos hv).symm.le
    · exact (v.radius_pos hI).trans_le (if_neg hv).symm.le
  have hs' : ∀ᶠ v in cofinite, v ∉ s := by simpa [eventually_cofinite]
  obtain ⟨x,hx⟩ := strong_approx a ha' hR (by
    filter_upwards [hs', eventually_radius hI] with v hv e; simp [R,hv,e])
  refine ⟨x, mem_iff_le_radius.mpr fun v => ?_, fun v hv => ?_⟩
  · have h := IsUltrametricDist.norm_add_le_max (algebraMap K _ x - a v) (a v)
    rw [sub_add_cancel, Place.norm_algebraMap] at h
    exact h.trans (max_le ((hx v).trans (by unfold R; split <;> simp)) (ha v))
  · have h := hx v
    simp [R,hv] at h
    exact h.1.trans_lt (half_lt_self (hε v hv))
lemma exists_abv_eq_radius (I : FracIdeal K) : ∃ x ∈ I, v.abv x = v.radius I := by
  rcases eq_or_ne I 0 with rfl | hI
  · exact ⟨0, by simp, by simp⟩
  choose a ha using (fun w : FinPlace K =>
    show ∃ y : w.place.Completion, ‖y‖ = w.radius I by
      rw [radius_eq _ hI]
      exact w.exists_norm_eq_step_zpow _)
  obtain ⟨x,hx,h⟩ := approx_fracIdeal hI a (fun w => (ha w).le) (Set.finite_singleton v)
    (ε := fun w => w.radius I) (fun w _ => w.radius_pos hI)
  have hlt : ‖algebraMap K _ x - a v‖ < ‖a v‖ := (h v rfl).trans_le (ha v).ge
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, ha, Place.norm_algebraMap] at e
  exact ⟨x,hx,e⟩
lemma absNorm_eq_finprod (hI : I ≠ 0) :
    (absNorm I : ℝ) = ∏ᶠ w : FinPlace K, (w.radius I)⁻¹ ^ w.deg := by
  let f (w : FinPlace K) := (w.asIdeal : FracIdeal K) ^ count K w I
  have hf : HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h : ∏ᶠ w, f w = I := finprod_heightOneSpectrum_factorization' K hI
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h, map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal : FracIdeal K) ^ count K w I) : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← w.step_pow_deg,
    radius_eq w hI, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm _ (count ..),
    zpow_mul, zpow_natCast]
lemma log_absNorm (hI : I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w : FinPlace K, -(w.deg * Real.log (w.radius I)) := by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow, Real.log_inv, mul_neg])
def floorLog (r : ℝ) : ℤ := ⌊r / Real.log v.step⌋
@[simp] lemma floorLog_zero : v.floorLog 0 = 0 := by simp [floorLog]
lemma le_floorLog_iff (r : ℝ) (n : ℤ) :
    n ≤ v.floorLog r ↔ v.step ^ n ≤ Real.exp r := by
  rw [floorLog, Int.le_floor, le_div_iff₀ (Real.log_pos v.one_lt_step),
    ← Real.log_le_iff_le_exp (zpow_pos v.step_pos _), Real.log_zpow]
lemma step_floorLog_le (r : ℝ) : v.step ^ (v.floorLog r) ≤ Real.exp r :=
  (v.le_floorLog_iff ..).mp le_rfl
lemma exp_lt_step_floorLog_mul (r : ℝ) :
    Real.exp r < v.step ^ (v.floorLog r) * v.step := by
  rw [← zpow_add_one₀ v.step_pos.ne', ← not_le, ← le_floorLog_iff]
  exact not_le_of_gt (lt_add_one _)
lemma le_step_floorLog_iff (r : ℝ) (x : K) :
    v.abv x ≤ v.step ^ (v.floorLog r) ↔ v.abv x ≤ Real.exp r := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg, (zpow_pos v.step_pos (v.floorLog r)).le]
  rw [v.abv_eq_step hx, zpow_le_zpow_iff_right₀ v.one_lt_step, le_floorLog_iff]
lemma step_floorLog_eq {r : ℝ} (h : ∃ x, v.abv x = Real.exp r) :
    v.step ^ (v.floorLog r) = Real.exp r := by
  obtain ⟨x,hx⟩ := h
  exact (v.step_floorLog_le r).antisymm (hx.ge.trans ((v.le_step_floorLog_iff r x).mpr hx.le))
def idealOfBox (R : FinPlace K → ℝ) : FracIdeal K :=
  ∏ᶠ w : FinPlace K, (w.asIdeal : FracIdeal K) ^ (- w.floorLog (R w))
lemma idealOfBox_ne_zero (R : FinPlace K → ℝ) : idealOfBox R ≠ 0 :=
  finprod_ne_zero (fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot))
variable {R : FinPlace K → ℝ}
lemma count_idealOfBox (hR : HasFiniteSupport R) :
    count K v (idealOfBox R) = - v.floorLog (R v) := by
  refine count_finprod K v (fun w : FinPlace K => - w.floorLog (R w)) ?_
  have h : ∀ᶠ w in cofinite, R w = 0 := eventually_cofinite.mpr hR
  filter_upwards [h] with w hw using (by rw [hw, floorLog_zero, neg_zero])
lemma radius_idealOfBox (hR : HasFiniteSupport R) :
    v.radius (idealOfBox R) = v.step ^ v.floorLog (R v) := by
  rw [radius_eq v (idealOfBox_ne_zero R), count_idealOfBox v hR, neg_neg]
lemma mem_idealOfBox (hR : HasFiniteSupport R) (x : K) :
    x ∈ idealOfBox R ↔ ∀ v : FinPlace K, v.abv x ≤ Real.exp (R v) := by
  simp_rw [mem_iff_le_radius, radius_idealOfBox _ hR, le_step_floorLog_iff]
lemma exists_fracIdeal (hR : HasFiniteSupport R)
    (hex : ∀ w : FinPlace K, ∃ x, w.abv x = Real.exp (R w)) :
    ∃ I : (FracIdeal K)ˣ,
      (∀ x ∈ I.val, ∀ w : FinPlace K, w.abv x ≤ Real.exp (R w)) ∧
      Real.log (absNorm I.val) = ∑ᶠ w : FinPlace K, -(w.deg * R w) := by
  refine ⟨Units.mk0 (idealOfBox R) (idealOfBox_ne_zero R), fun x => (mem_idealOfBox hR x).mp, ?_⟩
  change Real.log (absNorm (idealOfBox R)) = _
  rw [log_absNorm (idealOfBox_ne_zero R)]
  refine finsum_congr fun w => ?_
  rw [radius_idealOfBox w hR, w.step_floorLog_eq (hex w), Real.log_exp]
end FinPlace
variable {L M : Type*} [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
variable {u : Place M} {v : Place K} {w : Place L}
lemma comap_comp_eq {i : K →+* L} {j : L →+* M}
    (h : w.comap i = v) (h' : u.comap j = w) : u.comap (j.comp i) = v := by
  rw [comap_comp, h', h]
lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w := by
  subst v
  exact ext (by simp)
lemma continuous_ringHom_ext {E : Type*} [Semiring E] [TopologicalSpace E] [T2Space E]
    {f g : v.Completion →+* E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : K, f (algebraMap K _ x) = g (algebraMap K _ x)) : f = g :=
  DFunLike.coe_injective (v.denseRange_algebraMap.equalizer hf hg (funext h))
def map (i : K →+* L) (h : w.comap i = v) : v.Completion →+* w.Completion :=
  v.extend ((algebraMap L _).comp i) (by subst v; simp)
@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  v.extend_apply _ _ _
lemma map_isometry (i : K →+* L) (h : w.comap i = v) : Isometry (map i h) :=
  v.extend_isometry _ _
@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) :
    ‖map i h x‖ = ‖x‖ :=
  v.norm_extend ..
lemma continuous_map (i : K →+* L) (h : w.comap i = v) : Continuous (map i h) :=
  (map_isometry i h).continuous
@[simp] lemma map_id (v : Place K) :
    map (RingHom.id K) v.comap_id = RingHom.id _ :=
  continuous_ringHom_ext (continuous_map _ _) continuous_id (by simp)
lemma map_comp (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) :
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  continuous_ringHom_ext (continuous_map _ _)
    ((continuous_map j h').comp (continuous_map i h)) (by simp)
lemma map_comp_apply (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) (x) :
    map (j.comp i) (comap_comp_eq h h') x = map j h' (map i h x) :=
  RingHom.congr_fun (map_comp i j h h') _
lemma map_symm_apply_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    map e.symm.toRingHom (comap_symm_eq e h) (map e.toRingHom h x) = x := by
  refine v.denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((continuous_map _ _).comp (continuous_map _ _)) continuous_id
  · simp
def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.Completion ≃+* w.Completion where
  __ := map e.toRingHom h
  invFun := map e.symm.toRingHom (comap_symm_eq e h)
  left_inv := map_symm_apply_apply e h
  right_inv := map_symm_apply_apply e.symm (comap_symm_eq e h)
lemma mapEquiv_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x := rfl
@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl
abbrev mapAlgebra (i : K →+* L) (h : w.comap i = v) :
    NormedAlgebra v.Completion w.Completion where
  toAlgebra := (map i h).toAlgebra
  norm_smul_le x y := by
    change ‖map i h x * y‖ ≤ _
    rw [norm_mul, norm_map]
lemma mapAlgebra_finite (i : K →+* L) (h : w.comap i = v) :
    letI := mapAlgebra i h
    FiniteDimensional v.Completion w.Completion := by
  let := mapAlgebra i h
  exact FiniteDimensional.of_locallyCompactSpace _
lemma map_commutes_of_dense {F : Type*} [NormedField F] [CharZero F]
    [NormedAlgebra F v.Completion] [NormedAlgebra F w.Completion]
    (hd : DenseRange ((↑) : ℚ → F))
    (i : K →+* L) (h : w.comap i = v) (y : F) :
    map i h (algebraMap F _ y) = algebraMap F _ y := by
  refine hd.induction_on y (isClosed_eq
    ((continuous_map _ _).comp (continuous_algebraMap ..)) (continuous_algebraMap ..)) ?_
  intro q
  rw [map_ratCast, map_ratCast, map_ratCast]
lemma map_commutes_real (i : K →+* L) {z : InfinitePlace K} {z' : InfinitePlace L}
    (h : (inf z').comap i = inf z) (y : ℝ) :
    map i h (algebraMap ℝ _ y) = algebraMap ℝ _ y :=
  map_commutes_of_dense Rat.denseRange_cast _ _ _
lemma deg_eq_mul_finrank (i : K →+* L) (h : w.comap i = v) :
    letI := mapAlgebra i h
    w.deg = v.deg * Module.finrank v.Completion w.Completion := by
  subst v
  cases w with
  | inf z =>
    let v := inf (z.comap i)
    let := mapAlgebra (v := v) (w := inf z) i rfl
    have : IsScalarTower ℝ v.Completion (inf z).Completion :=
      IsScalarTower.of_algebraMap_eq (fun y =>
        (map_commutes_real (z' := z) (z := z.comap i) i rfl y).symm)
    change z.mult = (z.comap i).mult * Module.finrank v.Completion (inf z).Completion
    simpa only [v, Infinity.finrank] using
      (Module.finrank_mul_finrank ℝ v.Completion (inf z).Completion).symm
  | fin z =>
    let p := z.resPrime.val
    have : Fact p.Prime := ⟨z.resPrime.property⟩
    let y : PPlace L p := ⟨z,rfl⟩
    let x := y.comap i
    let := mapAlgebra (v := x.place) (w := y.place) i rfl
    have : IsScalarTower ℚ_[p] x.place.Completion y.place.Completion :=
      IsScalarTower.of_algebraMap_eq (fun a =>
        (map_commutes_of_dense (v := x.place) (w := y.place)
          (Padic.denseRange_ratCast p) i rfl a).symm)
    change y.val.deg = x.val.deg * Module.finrank x.place.Completion y.place.Completion
    simpa only [PPlace.finrank] using
      (Module.finrank_mul_finrank ℚ_[p] x.place.Completion y.place.Completion).symm
section
variable (K) [Algebra K L]
abbrev subAlgebra (w : Place L) : Algebra K w.Completion :=
  Algebra.compHom _ (algebraMap K L)
omit [NumberField K] in
lemma subAlgebra_tower (w : Place L) :
    letI := w.subAlgebra K
    IsScalarTower K L w.Completion := by
  let := w.subAlgebra K
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)
end
lemma mapAlgebra_tower [Algebra K L] [Algebra K w.Completion]
    [IsScalarTower K L w.Completion] (h : w.comap (algebraMap K L) = v) :
    letI := mapAlgebra _ h
    IsScalarTower K v.Completion w.Completion := by
  let := mapAlgebra _ h
  exact IsScalarTower.of_algebraMap_eq (fun x =>
    (IsScalarTower.algebraMap_apply K L w.Completion x).trans (map_algebraMap _ h x).symm)
end Place
namespace PPlace
variable {p : ℕ}
variable {u : PPlace M p} {v : PPlace K p} {w : PPlace L p}
lemma place_injective : Injective (place (K := K) (p := p)) :=
  fun _ _ h => Subtype.ext (Place.fin.inj h)
lemma place_comap (i : K →+* L) (w : PPlace L p) :
    (w.comap i).place = w.place.comap i := rfl
lemma comap_eq_iff (i : K →+* L) :
    w.comap i = v ↔ w.place.comap i = v.place :=
  place_injective.eq_iff.symm
@[simp] lemma comap_id (v : PPlace K p) : v.comap (RingHom.id K) = v :=
  (comap_eq_iff _).mpr v.place.comap_id
lemma comap_comp (j : L →+* M) (i : K →+* L) (u : PPlace M p) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  place_injective (u.place.comap_comp j i)
lemma comap_comp_eq {i : K →+* L} {j : L →+* M}
    (h : w.comap i = v) (h' : u.comap j = w) : u.comap (j.comp i) = v := by
  rw [comap_comp, h', h]
lemma comap_symm_eq (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.comap e.symm.toRingHom = w :=
  (comap_eq_iff _).mpr (Place.comap_symm_eq e ((comap_eq_iff _).mp h))
variable [Fact p.Prime]
def map (i : K →+* L) (h : w.comap i = v) :
    v.place.Completion →ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.map i ((comap_eq_iff i).mp h)
  commutes' := Place.map_commutes_of_dense (Padic.denseRange_ratCast p) _ _
lemma map_apply (i : K →+* L) (h : w.comap i = v) (x) :
    map i h x = Place.map i ((comap_eq_iff i).mp h) x := rfl
@[simp] lemma map_algebraMap (i : K →+* L) (h : w.comap i = v) (x : K) :
    map i h (algebraMap K _ x) = algebraMap L _ (i x) :=
  Place.map_algebraMap i ((comap_eq_iff i).mp h) x
@[simp] lemma norm_map (i : K →+* L) (h : w.comap i = v) (x) : ‖map i h x‖ = ‖x‖ :=
  Place.norm_map i ((comap_eq_iff i).mp h) x
@[simp] lemma map_id (v : PPlace K p) :
    map (RingHom.id K) v.comap_id = AlgHom.id _ _ :=
  v.algHom_ext (by simp)
lemma map_comp (i : K →+* L) (j : L →+* M) (h : w.comap i = v) (h' : u.comap j = w) :
    map (j.comp i) (comap_comp_eq h h') = (map j h').comp (map i h) :=
  v.algHom_ext (by simp)
def mapEquiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    v.place.Completion ≃ₐ[ℚ_[p]] w.place.Completion where
  __ := Place.mapEquiv e ((comap_eq_iff _).mp h)
  commutes' := (map e.toRingHom h).commutes
lemma mapEquiv_apply (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x) :
    mapEquiv e h x = map e.toRingHom h x := rfl
@[simp] lemma mapEquiv_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    (mapEquiv e h).symm = mapEquiv e.symm (comap_symm_eq e h) := rfl
end PPlace
namespace RootI
open Place
variable (i : RootI K) (j : K →+* L) (w : InfinitePlace L)
lemma equiv_map (x : (inf (w.comap j)).Completion) :
    (i.map j).equiv w (Place.map j (w := inf w) (v := inf (w.comap j)) rfl x) =
      i.equiv (w.comap j) x := by
  refine (inf (w.comap j)).denseRange_algebraMap.induction_on x ?_ ?_
  · exact isClosed_eq ((isometry_equiv _ _).continuous.comp (continuous_map _ _))
      (isometry_equiv _ _).continuous
  · intro a
    erw [Place.map_algebraMap j (v := inf (w.comap j)) (w := inf w) rfl a]
    exact i.embedding_map_apply j w a
lemma map_equiv_symm (z : ℂ) :
    Place.map j (w := inf w) (v := inf (w.comap j)) rfl ((i.equiv (w.comap j)).symm z) =
      ((i.map j).equiv w).symm z :=
  ((i.map j).equiv w).injective (by rw [equiv_map]; simp)
end RootI
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Relative ===
section
noncomputable section
open NumberField Function Filter
namespace OAI.NumberTheory.Transcendence.Arith
variable {F K L M : Type*} [Field F] [NumberField F]
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
instance [Algebra K L] : MulAction Gal(L/K) (Place L) where
  smul g := comap (g.symm : L →+* L)
  one_smul := comap_id
  mul_smul g k w := comap_comp w (k.symm : L →+* L) (g.symm : L →+* L)
omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : Place L) :
    g • w = w.comap (g.symm : L →+* L) := rfl
end Place
namespace FinPlace
instance [Algebra K L] : MulAction Gal(L/K) (FinPlace L) where
  smul g := comap (g.symm : L →+* L)
  one_smul v := Place.fin.inj (one_smul Gal(L/K) (Place.fin v))
  mul_smul g k v := Place.fin.inj (mul_smul g k (Place.fin v))
omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : FinPlace L) :
    g • w = w.comap (g.symm : L →+* L) := rfl
def relE (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.ramificationIdx (𝓞 K)
def relF (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.inertiaDeg (𝓞 K)
end FinPlace
namespace Place
def relDeg (i : K →+* L) (w : Place L) : ℕ := w.deg / (w.comap i).deg
def algebraUnits (v : Place K) : Kˣ →* v.Completionˣ :=
  Units.map (algebraMap _ _).toMonoidHom
@[simp] lemma coe_algebraUnits (v : Place K) (x : Kˣ) :
    (v.algebraUnits x : v.Completion) = algebraMap K v.Completion x := rfl
variable {i : K →+* L} {v : Place K} {w : Place L}
def mapUnits (h : w.comap i = v) : v.Completionˣ →* w.Completionˣ :=
  Units.map (map i h).toMonoidHom
def normMap (h : w.comap i = v) : w.Completionˣ →* v.Completionˣ :=
  letI := mapAlgebra i h
  Units.map (Algebra.norm v.Completion)
end Place
namespace FinPlace
open Place
variable (v : FinPlace K)
def ord (x : (fin v).Completionˣ) : ℤ := - (v.norm_eq_step x.ne_zero).choose
lemma norm_eq (x : (fin v).Completionˣ) : ‖(x : (fin v).Completion)‖ = v.step ^ (-v.ord x) :=
  neg_neg (v.norm_eq_step x.ne_zero).choose ▸ (v.norm_eq_step x.ne_zero).choose_spec
lemma ord_eq_iff (x : (fin v).Completionˣ) (n : ℤ) :
    v.ord x = n ↔ ‖(x : (fin v).Completion)‖ = v.step ^ (-n) := by
  rw [norm_eq, (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff, neg_inj]
@[simp] lemma ord_one : v.ord 1 = 0 := by simp [ord_eq_iff]
@[simp] lemma ord_mul (x y : (fin v).Completionˣ) : v.ord (x * y) = v.ord x + v.ord y := by
  rw [ord_eq_iff, Units.val_mul, norm_mul, norm_eq, norm_eq,
    ← zpow_add₀ v.step_pos.ne', neg_add]
def ordHom : (fin v).Completionˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (v.ord x)
  map_one' := v.ord_one
  map_mul' := v.ord_mul
lemma ord_surjective : Surjective v.ord := by
  intro n
  obtain ⟨a, ha⟩ := v.exists_norm_eq_step_zpow (-n)
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zpow_pos v.step_pos _)
  exact ⟨Units.mk0 a ha0, (v.ord_eq_iff ..).mpr ha⟩
def uniformizer : (fin v).Completionˣ := (v.ord_surjective 1).choose
@[simp] lemma ord_uniformizer : v.ord v.uniformizer = 1 := (v.ord_surjective 1).choose_spec
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas ===
section
noncomputable section
open NumberField Function Filter Topology
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]
namespace Place
variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}
abbrev Above (i : K →+* L) (v : Place K) := {w // comap i w = v}
instance (i : K →+* L) (v : Place K) : Fintype (Above i v) :=
  (finite_comap i v).fintype
instance (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩
lemma finrank_eq (h : w.comap i = v) :
    letI := mapAlgebra i h
    Module.finrank v.Completion w.Completion = w.relDeg i := by
  rw [relDeg, deg_eq_mul_finrank i h, h, Nat.mul_div_cancel_left _ v.deg_pos]
lemma deg_eq (h : w.comap i = v) : w.deg = v.deg * w.relDeg i := by
  rw [deg_eq_mul_finrank i h, finrank_eq h]
lemma relDeg_pos (i : K →+* L) (w : Place L) : 0 < w.relDeg i :=
  Nat.pos_of_mul_pos_left ((deg_eq (i := i) rfl (w := w)) ▸ w.deg_pos)
@[simp] lemma relDeg_id (v : Place K) : v.relDeg (RingHom.id K) = 1 := by
  rw [relDeg, comap_id, Nat.div_self v.deg_pos]
lemma relDeg_comp (i : K →+* L) (j : L →+* M) (u : Place M) :
    u.relDeg (j.comp i) = (u.comap j).relDeg i * u.relDeg j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).deg_pos
  rw [← deg_eq (i := j.comp i) rfl, u.comap_comp, ← mul_assoc, ← deg_eq (i := i) rfl,
    ← deg_eq (i := j) rfl]
lemma relDeg_equiv (e : K ≃+* L) (w : Place L) : w.relDeg e.toRingHom = 1 := by
  have := relDeg_comp e.symm.toRingHom e.toRingHom w
  rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
    RingHom.ext e.apply_symm_apply, relDeg_id] at this
  exact Nat.eq_one_of_mul_eq_one_left this.symm
lemma sum_weight_above (i : K →+* L) (v : Place K) :
    ∑ w : Above i v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp only [finsum_eq_if]
  exact sum_weight_comap i v
lemma mul_relDeg_weight [Algebra K L] (h : w.comap (algebraMap K L) = v) :
    w.relDeg (algebraMap K L) * v.weight = Module.finrank K L * w.weight := by
  have h1 : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have h2 : (Module.finrank K L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [weight, weight, deg_eq h, ← Module.finrank_mul_finrank ℚ K L]
  push_cast
  field_simp
lemma sum_relDeg (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : Place K) :
    ∑ w : Above (algebraMap K L) v, w.val.relDeg (algebraMap K L) = Module.finrank K L := by
  apply_fun (Nat.cast : ℕ → ℝ)
  · apply mul_right_cancel₀ v.weight_pos.ne'
    rw [Nat.cast_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun w _ => mul_relDeg_weight w.property).trans ?_
    rw [← Finset.mul_sum, sum_weight_above]
  · exact Nat.cast_injective
lemma denseRange_algebraUnits (v : Place K) : DenseRange v.algebraUnits := by
  intro x
  rw [mem_closure_iff]
  intro s hs hx
  obtain ⟨y, z, hz, he⟩ := v.denseRange_algebraMap.exists_mem_open
    (Units.isOpenMap_val _ hs) (Set.Nonempty.image _ ⟨x, hx⟩)
  have hy : y ≠ 0 := by
    rintro rfl
    exact z.ne_zero (he.trans (map_zero _))
  exact ⟨z, hz, Units.mk0 y hy, Units.ext he.symm⟩
lemma continuous_mapUnits (h : w.comap i = v) : Continuous (mapUnits h) :=
  Units.continuous_map (continuous_map i h)
@[simp] lemma coe_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    (mapUnits h x : w.Completion) = map i h x := rfl
lemma norm_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    ‖(mapUnits h x : w.Completion)‖ = ‖(x : v.Completion)‖ := norm_map i h x
lemma mapUnits_injective (h : w.comap i = v) : Injective (mapUnits h) :=
  fun _ _ he => Units.ext ((map i h).injective (congrArg Units.val he))
@[simp] lemma mapUnits_algebraUnits (h : w.comap i = v) (x : Kˣ) :
    mapUnits h (v.algebraUnits x) = w.algebraUnits (Units.map i.toMonoidHom x) :=
  Units.ext (map_algebraMap i h x)
lemma mapUnits_comp (h : w.comap i = v) (h' : u.comap j = w) (x : v.Completionˣ) :
    mapUnits (comap_comp_eq h h') x = mapUnits h' (mapUnits h x) :=
  Units.ext (map_comp_apply i j h h' x)
lemma mapUnits_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    mapUnits h = mapUnits h' := by subst k; rfl
@[simp] lemma mapUnits_id (v : Place K) (x : v.Completionˣ) :
    mapUnits v.comap_id x = x := Units.ext (DFunLike.congr_fun (map_id v) x.val)
lemma mapUnits_symm (e : K ≃+* L) (h : w.comap e.toRingHom = v) (x : v.Completionˣ) :
    mapUnits (comap_symm_eq e h) (mapUnits h x) = x :=
  Units.ext (map_symm_apply_apply e h x)
lemma coe_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    letI := mapAlgebra i h
    (normMap h x : v.Completion) = Algebra.norm v.Completion (x : w.Completion) := rfl
lemma normMap_mapUnits (h : w.comap i = v) (x : v.Completionˣ) :
    normMap h (mapUnits h x) = x ^ w.relDeg i := by
  let := mapAlgebra i h
  apply Units.ext
  rw [← finrank_eq h]
  exact Algebra.norm_algebraMap x.val
lemma mapAlgebra_comp_tower (h : w.comap i = v) (h' : u.comap j = w) :
    letI := mapAlgebra i h
    letI := mapAlgebra j h'
    letI := mapAlgebra (j.comp i) (comap_comp_eq h h')
    IsScalarTower v.Completion w.Completion u.Completion := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  exact IsScalarTower.of_algebraMap_eq (map_comp_apply i j h h')
lemma normMap_congr {k : K →+* L} (hik : i = k) (h : w.comap i = v) (h' : w.comap k = v) :
    normMap h = normMap h' := by subst k; rfl
lemma normMap_comp (h : w.comap i = v) (h' : u.comap j = w) (x : u.Completionˣ) :
    normMap (comap_comp_eq h h') x = normMap h (normMap h' x) := by
  let := mapAlgebra i h
  let := mapAlgebra j h'
  let := mapAlgebra (j.comp i) (comap_comp_eq h h')
  have := mapAlgebra_comp_tower h h'
  exact Units.ext Algebra.norm_norm.symm
@[simp] lemma normMap_id (v : Place K) (x : v.Completionˣ) :
    normMap v.comap_id x = x := by simpa using normMap_mapUnits v.comap_id x
lemma normMap_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    normMap h = mapUnits (comap_symm_eq e h) := by
  refine MonoidHom.ext fun x => ?_
  rw [← mapUnits_symm e.symm (comap_symm_eq e h) x]
  change normMap h (mapUnits h _) = mapUnits _ (mapUnits h _)
  rw [normMap_mapUnits, mapUnits_symm e, relDeg_equiv, pow_one]
lemma mapUnits_equiv (e : K ≃+* L) (h : w.comap e.toRingHom = v) :
    mapUnits h = normMap (comap_symm_eq e h) := (normMap_equiv e.symm _).symm
lemma normMap_mapEquiv {F : Type*} [Field F] [NumberField F]
    {k : M →+* F} {z : Place F} (e : K ≃+* M) (e' : L ≃+* F)
    (hi : w.comap i = v) (hk : z.comap k = u)
    (he : u.comap e.toRingHom = v) (he' : z.comap e'.toRingHom = w)
    (h : ∀ x, k (e x) = e' (i x)) (x : w.Completionˣ) :
    normMap hk (mapUnits he' x) = mapUnits he (normMap hi x) := by
  rw [mapUnits_equiv e', mapUnits_equiv e, ← normMap_comp, ← normMap_comp]
  refine DFunLike.congr_fun (normMap_congr (RingHom.ext fun y => ?_) _ _) x
  change e'.symm (k y) = i (e.symm y)
  apply e'.injective
  rw [← h, e'.apply_symm_apply, e.apply_symm_apply]
end Place
section norm
variable (F : Type*) [NontriviallyNormedField F] [CompleteSpace F]
    {E : Type*} [NormedField E] [NormedAlgebra F E] [FiniteDimensional F E]
omit [FiniteDimensional F E] in
lemma continuous_algebraNorm : Continuous (Algebra.norm F : E →* F) :=
  ContinuousLinearMap.continuous_det.comp (ContinuousLinearMap.mul F E).continuous
lemma norm_algebraNorm (x : E) : ‖Algebra.norm F x‖ = ‖x‖ ^ Module.finrank F E := by
  have lower (y : E) (h : Algebra.norm F y = 1) : 1 ≤ ‖y‖ := by
    by_contra! hy
    have t := ((continuous_algebraNorm F).tendsto _).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hy)
    simp only [Function.comp_def, map_pow, h, one_pow, Algebra.norm_zero] at t
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)
  obtain rfl | hx := eq_or_ne x 0
  · rw [Algebra.norm_zero, norm_zero, norm_zero, zero_pow Module.finrank_pos.ne']
  let y := x ^ Module.finrank F E / algebraMap F E (Algebra.norm F x)
  have h0 : Algebra.norm F x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  have hy : Algebra.norm F y = 1 := by
    dsimp only [y]
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv,
      Algebra.norm_algebraMap, map_pow, mul_inv_cancel₀ (pow_ne_zero _ h0)]
  have hy' := lower y⁻¹ (by rw [Algebra.norm_inv, hy, inv_one])
  rw [norm_inv, one_le_inv₀ (zero_lt_one.trans_le (lower y hy))] at hy'
  have hh := le_antisymm (lower y hy) hy'
  dsimp only [y] at hh
  rw [norm_div, norm_pow, norm_algebraMap', eq_div_iff (norm_ne_zero_iff.mpr h0), one_mul] at hh
  exact hh
end norm
namespace Place
variable {i : K →+* L} {v : Place K} {w : Place L}
lemma continuous_normMap (h : w.comap i = v) : Continuous (normMap h) := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  exact Units.continuous_map (continuous_algebraNorm _)
lemma norm_normMap (h : w.comap i = v) (x : w.Completionˣ) :
    ‖(normMap h x : v.Completion)‖ = ‖(x : w.Completion)‖ ^ w.relDeg i := by
  let := mapAlgebra i h
  have := mapAlgebra_finite i h
  rw [← finrank_eq h]
  exact norm_algebraNorm _ x.val
end Place
namespace FinPlace
open Place
variable (v : FinPlace K)
lemma ord_inv (x : (fin v).Completionˣ) : v.ord x⁻¹ = -v.ord x :=
  map_inv v.ordHom x
lemma ord_pow (x : (fin v).Completionˣ) (n : ℕ) : v.ord (x ^ n) = n * v.ord x :=
  map_pow v.ordHom x n
lemma ord_zpow (x : (fin v).Completionˣ) (n : ℤ) : v.ord (x ^ n) = n * v.ord x :=
  map_zpow v.ordHom x n
lemma ord_div (x y : (fin v).Completionˣ) : v.ord (x / y) = v.ord x - v.ord y :=
  map_div v.ordHom x y
lemma ord_eq_zero_iff (x : (fin v).Completionˣ) :
    v.ord x = 0 ↔ ‖(x : (fin v).Completion)‖ = 1 := by simp [ord_eq_iff]
lemma ord_nonneg_iff (x : (fin v).Completionˣ) :
    0 ≤ v.ord x ↔ ‖(x : (fin v).Completion)‖ ≤ 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).le_iff_le,
    neg_nonpos]
lemma ord_pos_iff (x : (fin v).Completionˣ) :
    0 < v.ord x ↔ ‖(x : (fin v).Completion)‖ < 1 := by
  rw [norm_eq, ← zpow_zero v.step, (zpow_right_strictMono₀ v.one_lt_step).lt_iff_lt,
    neg_neg_iff_pos]
lemma continuous_ord : Continuous v.ord := by
  rw [continuous_def]
  intro s _
  rw [show v.ord ⁻¹' s = ⋃ n ∈ s, v.ord ⁻¹' {n} by ext; simp]
  apply isOpen_biUnion
  intro n _
  rw [show v.ord ⁻¹' {n} = Units.val ⁻¹' Metric.sphere 0 (v.step ^ (-n)) by
    ext x; simp [ord_eq_iff]]
  exact (IsUltrametricDist.isOpen_sphere _ (zpow_ne_zero _ v.step_pos.ne')).preimage
    Units.continuous_val
lemma continuous_ordHom : Continuous v.ordHom := v.continuous_ord
open scoped nonZeroDivisors in
lemma ord_algebraUnits (x : Kˣ) :
    v.ord ((fin v).algebraUnits x) =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ x.val) := by
  rw [ord_eq_iff, coe_algebraUnits, Place.norm_algebraMap, abv_fin, ← radius_span]
  exact radius_eq _ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
lemma norm_pow_deg (x : (fin v).Completionˣ) :
    ‖(x : (fin v).Completion)‖ ^ v.deg = (v.asIdeal.absNorm : ℝ) ^ (-v.ord x) := by
  rw [norm_eq, ← step_pow_deg]
  rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast]
@[simp] lemma comap_id : v.comap (RingHom.id K) = v :=
  Place.fin.inj (Place.comap_id (fin v))
variable {v} {w : FinPlace L} {i : K →+* L}
lemma comap_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.comap (j.comp i) = (u.comap j).comap i :=
  Place.fin.inj ((fin u).comap_comp j i)
omit [NumberField K] [NumberField L] in
lemma over_ (h : w.comap i = v) : (fin w).comap i = fin v := congrArg fin h
omit [NumberField K] [NumberField L] in
lemma liesOver_iff [Algebra K L] :
    w.asIdeal.LiesOver v.asIdeal ↔ w.comap (algebraMap K L) = v :=
  ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext h.1.symm,
   fun h => ⟨congrArg _ h.symm⟩⟩
omit [NumberField L] in
lemma e_eq (h : w.comap i = v) : w.e = v.e * w.relE i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.ramificationIdx_tower v.asIdeal w.asIdeal
lemma relE_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relE i :=
  Nat.pos_of_mul_pos_left ((e_eq (i := i) (w := w) rfl) ▸ w.e_pos)
omit [NumberField K] [NumberField L] in
lemma f_eq (h : w.comap i = v) : w.f = v.f * w.relF i := by
  let := i.toAlgebra
  have := liesOver_iff.mpr h
  exact Ideal.inertiaDeg_tower v.asIdeal w.asIdeal
omit [NumberField K] in
lemma relF_pos (i : K →+* L) (w : FinPlace L) : 0 < w.relF i :=
  Nat.pos_of_mul_pos_left ((f_eq (i := i) (w := w) rfl) ▸ w.f_pos)
lemma relDeg_fin (i : K →+* L) (w : FinPlace L) :
    (fin w).relDeg i = w.relE i * w.relF i := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap i).deg_pos
  rw [show (w.comap i).deg = (fin (w.comap i)).deg from rfl,
    ← Place.deg_eq (over_ (i := i) rfl), deg_fin, deg_fin, deg, deg,
    e_eq (i := i) rfl, f_eq (i := i) rfl]
  exact mul_mul_mul_comm ..
lemma step_pow_relE (h : w.comap i = v) : w.step ^ w.relE i = v.step := by
  apply pow_left_inj₀ (pow_nonneg w.step_pos.le _) v.step_pos.le v.e_pos.ne' |>.mp
  rw [← pow_mul', ← e_eq h, step_pow_e, step_pow_e, ← h, resPrime_comap]
lemma absNorm_relF (h : w.comap i = v) :
    w.asIdeal.absNorm = v.asIdeal.absNorm ^ w.relF i := by
  rw [absNorm_eq, absNorm_eq, ← pow_mul, ← f_eq h, ← h, resPrime_comap]
lemma ord_mapUnits (h : (fin w).comap i = fin v) (x : (fin v).Completionˣ) :
    w.ord (mapUnits h x) = w.relE i * v.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_mapUnits, norm_eq, ← mul_neg, zpow_mul, zpow_natCast,
    step_pow_relE he]
lemma ord_normMap (h : (fin w).comap i = fin v) (x : (fin w).Completionˣ) :
    v.ord (normMap h x) = w.relF i * w.ord x := by
  have he : w.comap i = v := Place.fin.inj h
  rw [ord_eq_iff, norm_normMap, norm_eq, relDeg_fin, ← zpow_natCast, ← zpow_mul',
    Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, step_pow_relE he, mul_neg]
lemma relE_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relE (j.comp i) = (u.comap j).relE i * u.relE j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).e_pos
  rw [← e_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← e_eq (i := i) rfl, ← e_eq (i := j) rfl]
lemma relE_equiv (e : K ≃+* L) (w : FinPlace L) : w.relE e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_right this
@[simp] lemma relE_id (v : FinPlace K) : v.relE (RingHom.id K) = 1 :=
  relE_equiv (.refl _) v
lemma relF_comp (i : K →+* L) (j : L →+* M) (u : FinPlace M) :
    u.relF (j.comp i) = (u.comap j).relF i * u.relF j := by
  apply Nat.eq_of_mul_eq_mul_left (u.comap (j.comp i)).f_pos
  rw [← f_eq (i := j.comp i) rfl, comap_comp, ← mul_assoc, ← f_eq (i := i) rfl, ← f_eq (i := j) rfl]
lemma relF_equiv (e : K ≃+* L) (w : FinPlace L) : w.relF e.toRingHom = 1 := by
  have := relDeg_equiv e (fin w)
  rw [relDeg_fin] at this
  exact Nat.eq_one_of_mul_eq_one_left this
@[simp] lemma relF_id (v : FinPlace K) : v.relF (RingHom.id K) = 1 :=
  relF_equiv (.refl _) v
lemma eventually_relE (i : K →+* L) : ∀ᶠ w : FinPlace L in cofinite, w.relE i = 1 := by
  let := i.toAlgebra
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ from differentIdeal_ne_bot)
  have hx' : (x : L) ≠ 0 := by exact_mod_cast hx0
  filter_upwards [eventually_iff_fin.mp (eventually_one hx')] with w hw
  have hunr : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    not_dvd_differentIdeal_iff.mp fun hd =>
      (w.abv_eq_one_iff x).mp hw ((Ideal.dvd_iff_le.mp hd) hx)
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
end FinPlace
namespace Place
lemma tendsto_comap (i : K →+* L) : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)
omit [NumberField K] [NumberField L] in
lemma eventually_above (i : K →+* L) {P : Place L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : Place K in cofinite, ∀ w : Above i v, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro v hv
  change ¬ ∀ w : Above i v, P w.val at hv
  obtain ⟨w, hw⟩ := not_forall.mp hv
  exact ⟨w.val, hw, w.property⟩
def aboveComp (i : K →+* L) (j : L →+* M) (v : Place K) :
    Above (j.comp i) v ≃ Σ w : Above i v, Above j w.val where
  toFun u := ⟨⟨u.val.comap j, (comap_comp ..).symm.trans u.property⟩, u.val, rfl⟩
  invFun z := ⟨z.2.val, comap_comp_eq z.1.property z.2.property⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨w, _⟩, u, (h : u.comap j = w)⟩; subst w; rfl
instance (e : K ≃+* L) (v : Place K) : Subsingleton (Above e.toRingHom v) where
  allEq w z := Subtype.ext
    ((comap_symm_eq e w.property).symm.trans (comap_symm_eq e z.property))
instance (v : Place K) : Subsingleton (Above (RingHom.id K) v) :=
  inferInstanceAs (Subsingleton (Above (RingEquiv.refl K).toRingHom v))
variable [Algebra K L] (g : Gal(L/K)) (w : Place L)
omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  show (g⁻¹ • g • w) = w from inv_smul_smul ..
omit [NumberField K] in
lemma smul_eq_iff (z : Place L) :
    g • w = z ↔ z.comap (g : L →+* L) = w :=
  (eq_comm.trans (inv_smul_eq_iff ..).symm)
omit [NumberField K] in
@[simp] lemma base_smul : (g • w).base = w.base := base_comap ..
omit [NumberField K] in
@[simp] lemma deg_smul : (g • w).deg = w.deg := by
  rw [deg_eq (comap_smul_self g w)]
  exact (congrArg (w.deg * ·) (relDeg_equiv g.toRingEquiv _)).trans (mul_one _)
omit [NumberField K] in
@[simp] lemma weight_smul : (g • w).weight = w.weight := by simp [weight]
omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := abv_comap ..
omit [NumberField K] in
@[simp] lemma abv_smul_apply (x : L) : (g • w).abv (g x) = w.abv x := by
  simp [abv_smul]
@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  ext fun x => by simp [abv_smul]
@[simp] lemma relDeg_smul :
    (g • w).relDeg (algebraMap K L) = w.relDeg (algebraMap K L) := by simp [relDeg]
instance (v : Place K) : MulAction Gal(L/K) (Above (algebraMap K L) v) where
  smul s z := ⟨s • z.val, (comap_smul _ _).trans z.property⟩
  one_smul _ := Subtype.ext (one_smul Gal(L/K) _)
  mul_smul s t _ := Subtype.ext (mul_smul s t _)
@[simp] lemma Above.val_smul {v : Place K} (z : Above (algebraMap K L) v) :
    (g • z).val = g • z.val := rfl
omit [NumberField K] in
lemma smul_fin (z : FinPlace L) : g • fin z = fin (g • z) := rfl
omit [NumberField K] in
lemma smul_inf (z : InfinitePlace L) : g • inf z = inf (g • z) := rfl
lemma normMap_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : y.Completionˣ) :
    normMap hz (mapUnits h x) = normMap hy x :=
  (normMap_mapEquiv (.refl K) g.toRingEquiv hy hz (comap_id v) h
    (fun a => (g.commutes a).symm) x).trans (mapUnits_id ..)
lemma mapUnits_gal {v : Place K} {y z : Place L}
    (hy : y.comap (algebraMap K L) = v) (hz : z.comap (algebraMap K L) = v)
    (h : z.comap (g : L →+* L) = y) (x : v.Completionˣ) :
    mapUnits h (mapUnits hy x) = mapUnits hz x := by
  rw [← mapUnits_comp, mapUnits_congr (RingHom.ext g.commutes) _ hz]
end Place
namespace FinPlace
abbrev Above (i : K →+* L) (v : FinPlace K) := {w // comap i w = v}
open Place
variable (i : K →+* L) (v : FinPlace K)
def aboveEquiv : Above i v ≃ Place.Above i (fin v) :=
  Equiv.ofBijective (fun w => ⟨fin w.val, over_ w.property⟩)
    ⟨fun _ _ h => Subtype.ext (Place.fin.inj (congrArg Subtype.val h)), by
      rintro ⟨_ | z, h⟩
      · cases h
      · exact ⟨⟨z, Place.fin.inj h⟩, rfl⟩⟩
instance : Fintype (Above i v) := Fintype.ofEquiv _ (aboveEquiv i v).symm
instance : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩
lemma finite_comap : {w | comap i w = v}.Finite :=
  Set.finite_coe_iff.mp (inferInstanceAs (Finite (Above i v)))
lemma comap_surjective : Surjective (comap i) := fun _ =>
  ⟨_, (Classical.arbitrary (Above i _)).property⟩
lemma tendsto_comap : Tendsto (comap i) cofinite cofinite :=
  fun _ h => Set.Finite.preimage' h (fun _ _ => finite_comap ..)
omit [NumberField K] [NumberField L] in
lemma eventually_above {P : FinPlace L → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ a : FinPlace K in cofinite, ∀ w : Above i a, P w.val := by
  refine (Set.Finite.image (comap i) (show {w | ¬ P w}.Finite from h)).subset ?_
  intro a ha
  obtain ⟨w, hw⟩ := not_forall.mp ha
  exact ⟨w.val, hw, w.property⟩
variable [Algebra K L] (g : Gal(L/K)) (w : FinPlace L)
omit [NumberField K] in
lemma comap_smul_self : (g • w).comap (g : L →+* L) = w :=
  Place.fin.inj (Place.comap_smul_self g (fin w))
@[simp] lemma comap_smul :
    (g • w).comap (algebraMap K L) = w.comap (algebraMap K L) :=
  Place.fin.inj (Place.comap_smul g (fin w))
omit [NumberField K] in
@[simp] lemma resPrime_smul : (g • w).resPrime = w.resPrime := resPrime_comap ..
omit [NumberField K] in
@[simp] lemma e_smul : (g • w).e = w.e := by
  rw [e_eq (comap_smul_self g w)]
  exact (congrArg _ (relE_equiv g.toRingEquiv _)).trans (mul_one _)
@[simp] lemma relE_smul :
    (g • w).relE (algebraMap K L) = w.relE (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).e_pos
  rw [← e_eq (comap_smul g w), ← e_eq (i := algebraMap K L) rfl, e_smul]
omit [NumberField K] in
@[simp] lemma f_smul : (g • w).f = w.f := by
  rw [f_eq (comap_smul_self g w)]
  exact (congrArg _ (relF_equiv g.toRingEquiv _)).trans (mul_one _)
@[simp] lemma relF_smul :
    (g • w).relF (algebraMap K L) = w.relF (algebraMap K L) := by
  apply Nat.eq_of_mul_eq_mul_left (w.comap (algebraMap K L)).f_pos
  rw [← f_eq (comap_smul g w), ← f_eq (i := algebraMap K L) rfl, f_smul]
omit [NumberField K] in
@[simp] lemma absNorm_smul : (g • w).asIdeal.absNorm = w.asIdeal.absNorm := by
  simp [absNorm_eq]
omit [NumberField K] in
lemma abv_smul (x : L) : (g • w).abv x = w.abv (g.symm x) := Place.abv_smul g (fin w) x
open scoped Pointwise in
omit [NumberField K] in
lemma asIdeal_smul : (g • w).asIdeal = g • w.asIdeal :=
  Ideal.ext fun _ => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
end FinPlace
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
structure ScoreSystem (A : Type*) [AddCommMonoid A] (X : Type*) where
  shift : A → X → X
  base (x) : shift 0 x = x
  compose (a b x) : shift (a+b) x = shift a (shift b x)
  score : AddSubmonoid (X → ℝ)
  stable {f} : f ∈ score → ∀ a, f ∘ shift a ∈ score
  win {f} : f ∈ score → ∃ x, 0 ≤ f x
namespace ScoreSystem
variable {A : Type*} [AddCommMonoid A] {X : Type*} (E : ScoreSystem A X)
def ScoreApprox (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → A), ∃ g ∈ E.score,
      ∀ x, g x ≤ ∑ i, (f (E.shift (a i) x) + ε)
lemma score_approx {f} (h : f ∈ E.score) : E.ScoreApprox f := by
  intro ε he
  exact ⟨Unit, inferInstance, inferInstance, fun _ => 0, f, h, fun x => by simp [E.base, he.le]⟩
lemma add {f g} (hf : E.ScoreApprox f) (hg : E.ScoreApprox g) : E.ScoreApprox (f + g) := by
  intro ε he
  obtain ⟨I,_,_,a,F,hF,fF⟩ := hf _ (half_pos he)
  obtain ⟨J,_,_,b,G,hG,gG⟩ := hg _ (half_pos he)
  refine ⟨I × J, inferInstance, inferInstance, fun p => a p.1 + b p.2,
    (∑ j, F ∘ E.shift (b j)) + ∑ i, G ∘ E.shift (a i),
    E.score.add_mem (E.score.sum_mem fun _ _ => E.stable hF _)
      (E.score.sum_mem fun _ _ => E.stable hG _), fun x => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, Function.comp_apply]
  refine (add_le_add (Finset.sum_le_sum fun _ _ => fF _) (Finset.sum_le_sum fun _ _ => gG _)).trans ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← E.compose, ← E.compose, add_comm (b j) (a i)]
  exact le_of_eq (by ring)
variable [TopologicalSpace X] [CompactSpace X]
lemma pick {f} (cf : Continuous f) (hf : E.ScoreApprox f) : ∃ x, 0 ≤ f x := by
  obtain ⟨y,_⟩ := E.win E.score.zero_mem
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ cf.continuousOn
  refine ⟨x, ?_⟩
  by_contra! h
  obtain ⟨I,_,_,a,g,hg,hgf⟩ := hf (-f x / 2) (by linarith)
  obtain ⟨z,hz⟩ := E.win hg
  apply not_lt_of_ge (hz.trans (hgf z))
  refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
  have : f (E.shift (a i) z) ≤ f x := hx trivial
  linarith
def penalties (E : ScoreSystem A X) : AddSubmonoid (X → ℝ) where
  carrier := {g | E.ScoreApprox g ∧ Continuous g ∧ ∀ x, g x ≤ 0}
  zero_mem' := ⟨E.score_approx E.score.zero_mem, continuous_const, fun _ => le_rfl⟩
  add_mem' hf hg := ⟨E.add hf.1 hg.1, hf.2.1.add hg.2.1,
    fun x => add_nonpos (hf.2.2 x) (hg.2.2 x)⟩
theorem saturate {f} (cf : Continuous f) (hf : E.ScoreApprox f) :
    ∃ x, 0 ≤ f x ∧ ∀ g ∈ E.penalties, g x = 0 := by
  let t (p : E.penalties) : Set X := {x | 0 ≤ f x + p.1 x}
  have htc (p) : IsClosed (t p) := isClosed_le continuous_const (cf.add p.property.2.1)
  have hd : Directed (· ⊇ ·) t := by
    intro p q
    refine ⟨p+q, ?_, ?_⟩ <;> intro x h <;>
      change 0 ≤ f x + (p.1 x + q.1 x) at h <;> change 0 ≤ f x + _ <;>
      linarith [p.property.2.2 x, q.property.2.2 x]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd
    (fun p => E.pick (cf.add p.property.2.1) (E.add hf p.property.1))
    (fun p => (htc p).isCompact) htc
  have h (g) (hg : g ∈ E.penalties) : 0 ≤ f x + g x := Set.mem_iInter.mp hx ⟨g,hg⟩
  refine ⟨x, by simpa using h _ E.penalties.zero_mem, fun g hg => ?_⟩
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt (f x / -g x)
  rw [div_lt_iff₀ (neg_pos.mpr ((hg.2.2 x).lt_of_ne he))] at hn
  have := h _ (E.penalties.nsmul_mem hg n)
  rw [Pi.smul_apply, nsmul_eq_mul] at this
  linarith
end ScoreSystem
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Eigenvector ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Filter Topology
structure Extract (X : Type*) where
  ok : (X → ℝ) → Prop
  e : X
  act : X → X → X
  nonneg {p} : ok p → ∀ y, 0 ≤ p y
  smul {p} : ok p → ∀ c : ℝ, 0 ≤ c → ok (c • p)
  add {p q} : ok p → ok q → ok (p + q)
  shift {p} : ok p → ∀ x, ok (p ∘ act x)
  unit {p} : ok p → ∀ x, p (act x e) = p x
  commute {p} : ok p → ∀ x y z, p (act x (act y z)) = p (act y (act x z))
  bound (x) : ∃ C, ∀ p, ok p → p x ≤ C * p e
  closed : IsClosed {p | ok p}
namespace Extract
variable {X : Type*} (E : Extract X)
def slice : Set (X → ℝ) := {p | E.ok p ∧ p E.e = 1}
lemma compact : IsCompact E.slice := by
  choose C h using E.bound
  have K := isCompact_univ_pi (fun x => isCompact_Icc (a := (0:ℝ)) (b := C x))
  refine K.of_isClosed_subset (E.closed.inter (isClosed_eq (continuous_apply E.e) continuous_const)) ?_
  intro p hp x _
  exact ⟨E.nonneg hp.1 x, by simpa [hp.2] using h x p hp.1⟩
def half (x : X) (a b : ℝ) : Set (X → ℝ) :=
  {p | ∀ z, a * p z ≤ b * p (E.act x z)}
def split (x : X) (a : ℝ) := E.half x a 1 ∪ E.half x (-a) (-1)
lemma closed_half (x : X) (a b : ℝ) : IsClosed (E.half x a b) := by
  unfold half; rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_le (by fun_prop) (by fun_prop)
lemma closed_split (x : X) (a : ℝ) : IsClosed (E.split x a) :=
  (E.closed_half ..).union (E.closed_half ..)
def keeps (p q : X → ℝ) : Prop := ∀ x a b, p ∈ E.half x a b → q ∈ E.half x a b
lemma keeps_smul {p q : X → ℝ} (h : E.keeps p q) (c : ℝ) (hc : 0 ≤ c) : E.keeps p (c • q) := by
  intro x a b hp z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h x a b hp z) hc
lemma keeps_add {p q r : X → ℝ} (h : E.keeps p q) (g : E.keeps p r) : E.keeps p (q + r) := by
  intro x a b hp z
  rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add]
  exact add_le_add (h x a b hp z) (g x a b hp z)
lemma keeps_shift {p q : X → ℝ} (hq : E.ok q) (h : E.keeps p q) (y : X) :
    E.keeps p (q ∘ E.act y) := by
  intro x a b hp z
  rw [Function.comp_apply, Function.comp_apply, E.commute hq y x]
  exact h x a b hp _
def growth (p : X → ℝ) (x : X) (b : ℝ) : Prop :=
  ∃ᶠ n in atTop, b ^ n ≤ p ((E.act x)^[n] E.e)
lemma step {p} (hp : p ∈ E.slice) (x : X) {b : ℝ} (hb : 0 < b) :
    ∃ q ∈ E.slice, E.keeps p q ∧ q ∈ E.split x b ∧
      (E.growth p x b → q ∈ E.half x b 1) := by
  let f (n : ℕ) (y : X) := p ((E.act x)^[n] y) / b ^ n
  have f0 : f 0 = p := by ext; simp [f]
  have fs (n) : f (n+1) = b⁻¹ • (f n ∘ E.act x) := by
    ext; simp only [f, Function.iterate_succ_apply, pow_succ, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, div_mul_eq_div_div, ← div_eq_inv_mul]
  have fo (n) : E.ok (f n) ∧ E.keeps p (f n) := by
    induction n with
    | zero => rw [f0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [fs]
      exact ⟨E.smul (E.shift ih.1 x) _ (by positivity),
        E.keeps_smul (E.keeps_shift ih.1 ih.2 x) _ (by positivity)⟩
  have fn n := E.nonneg (fo n).1
  let t (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i
  have t0 : t 0 = p := by simp [t, f0]
  have ts (n) : t (n+1) = t n + f (n+1) := Finset.sum_range_succ _ _
  have t1 (n) : 1 ≤ t n E.e := by
    induction n with
    | zero => rw [t0, hp.2]
    | succ n ih => rw [ts, Pi.add_apply]; exact ih.trans (le_add_of_nonneg_right (fn _ _))
  have toK (n) : E.ok (t n) ∧ E.keeps p (t n) := by
    induction n with
    | zero => rw [t0]; exact ⟨hp.1, fun _ _ _ => id⟩
    | succ n ih =>
      rw [ts]
      exact ⟨E.add ih.1 (fo _).1, E.keeps_add ih.2 (fo _).2⟩
  have tel (n) (y) : t n (E.act x y) = b * (t n y + f (n+1) y - p y) := by
    have fact (m) : f m (E.act x y) = b * f (m+1) y := by
      simp [fs, mul_inv_cancel_left₀ hb.ne']
    induction n with
    | zero => simpa [t0, f0] using fact 0
    | succ n ih =>
      rw [ts, Pi.add_apply, Pi.add_apply, ih, fact]
      ring
  let g (n) := (t n E.e)⁻¹ • t n
  have tp (n) := zero_lt_one.trans_le (t1 n)
  have gm n : g n ∈ E.slice :=
    ⟨E.smul (toK n).1 _ (inv_pos.mpr (tp n)).le, inv_mul_cancel₀ (tp n).ne'⟩
  have gk n := E.keeps_smul (toK n).2 _ (inv_pos.mpr (tp n)).le
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨q,hq,hq'⟩ := E.compact.ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ n : ℕ in u, g n ∈ E.slice from .of_forall gm))
  have tend : Tendsto g u (𝓝 q) := hq'
  have tq := tendsto_pi_nhds.mp tend
  refine ⟨q, hq, fun x a c h => (E.closed_half ..).mem_of_tendsto tend
    (.of_forall fun n => gk n x a c h), ?_⟩
  by_cases hs : Summable (fun n => f n E.e)
  · have hng : ¬E.growth p x b := by
      intro hg
      obtain ⟨n,hl,hr⟩ := (hg.and_eventually
        (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
      exact (not_lt_of_ge ((le_div_iff₀ (pow_pos hb n)).mpr (by simpa using hl))) hr
    refine ⟨Or.inr ?_, fun h => (hng h).elim⟩
    intro y
    rw [neg_mul, neg_mul, one_mul, neg_le_neg_iff, ← add_zero (q y)]
    obtain ⟨C,hC⟩ := E.bound y
    have fz : Tendsto (fun n => f (n+1) y) u (𝓝 0) := by
      refine squeeze_zero (fun n => fn _ _) (fun n => hC _ (fo _).1) ?_
      simpa using (hs.tendsto_atTop_zero.comp ((tendsto_add_atTop_nat 1).mono_left ul)).const_mul C
    refine le_of_tendsto_of_tendsto (tq _) (((tq y).add fz).const_mul b) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul]
    rw [tel, mul_left_comm]
    gcongr
    rw [mul_sub, mul_add]
    exact (sub_le_self _ (mul_nonneg (inv_pos.mpr (tp n)).le (E.nonneg hp.1 y))).trans
      (add_le_add le_rfl (mul_le_of_le_one_left (fn _ _) (inv_le_one_of_one_le₀ (t1 n))))
  · suffices h : q ∈ E.half x b 1 from ⟨Or.inl h, fun _ => h⟩
    have ts' : Tendsto (fun n => t n E.e) u atTop := by
      simp only [t, Finset.sum_apply]
      exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => fn n E.e)).mp hs).comp
        ((tendsto_add_atTop_nat 1).mono_left ul)
    intro y
    rw [one_mul, ← sub_zero (q y), ← zero_mul (p y)]
    refine le_of_tendsto_of_tendsto (((tq y).sub
      (ts'.inv_tendsto_atTop.mul_const (p y))).const_mul b) (tq _) (.of_forall fun n => ?_)
    simp only [g, Pi.smul_apply, smul_eq_mul, Pi.inv_apply]
    rw [tel, ← mul_sub, mul_left_comm b]
    gcongr
    · exact (inv_pos.mpr (tp n)).le
    · exact le_add_of_nonneg_right (fn _ _)
lemma split_to_mul {q} (hq : q ∈ E.slice)
    (h : ∀ x b, 0 < b → q ∈ E.split x b) (x y : X) : q (E.act x y) = q x * q y := by
  have qn := E.nonneg hq.1
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (q x)))).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with b (hb : q x < b)
    rcases h x b ((qn _).trans_lt hb) with inc|dec
    · have := inc E.e
      rw [E.unit hq.1, hq.2, one_mul, mul_one] at this
      exact (hb.not_ge this).elim
    · simpa using dec y
  · rcases (qn x).eq_or_lt with hx | hx
    · simpa [← hx] using qn (E.act x y)
    refine le_of_tendsto_of_tendsto
      ((tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Iio (q x)))).mul_const _) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with b hb
    rcases h x b hb.1 with inc|dec
    · simpa using inc y
    · have := dec E.e
      rw [E.unit hq.1, hq.2, neg_one_mul, mul_one, neg_le_neg_iff] at this
      exact (hb.2.not_ge this).elim
theorem find {p} (hp : p ∈ E.slice) (x : X) :
    ∃ q ∈ E.slice, (∀ y z, q (E.act y z) = q y * q z) ∧
      ∀ b, q x < b → ∀ᶠ n in atTop, p ((E.act x)^[n] E.e) < b ^ n := by
  classical
  let B := {r : ℝ // 0 < r ∧ E.growth p x r}
  let target := ⋂ b : B, E.half x b.1 1
  have nt : (E.slice ∩ target).Nonempty := by
    refine E.compact.inter_iInter_nonempty _ (fun _ => E.closed_half ..) (fun s => ?_)
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨p,hp,by simp⟩
    let b := s.max' hne
    obtain ⟨q,hq,_,_,h⟩ := E.step hp x b.property.1
    refine ⟨q,hq,Set.mem_iInter₂.mpr fun a ha z => ?_⟩
    exact (mul_le_mul_of_nonneg_right (show a.1 ≤ b.1 from s.le_max' a ha)
      (E.nonneg hq.1 _)).trans (h b.property.2 z)
  have ct : IsCompact (E.slice ∩ target) :=
    E.compact.inter_right (isClosed_iInter fun _ => E.closed_half ..)
  refine Exists.elim (ct.inter_iInter_nonempty
    (fun a : X × {r : ℝ // 0 < r} => E.split a.1 a.2.1) (fun _ => E.closed_split ..) ?_) ?_
  swap
  · rintro q ⟨⟨hq,ht⟩,hs⟩
    refine ⟨q,hq,E.split_to_mul hq (fun y a ha => Set.mem_iInter.mp hs ⟨y,a,ha⟩), ?_⟩
    intro b hb
    by_contra! hg
    have := Set.mem_iInter.mp ht ⟨b,(E.nonneg hq.1 x).trans_lt hb,hg⟩ E.e
    change b * _ ≤ _ at this
    rw [hq.2, E.unit hq.1, mul_one, one_mul] at this
    exact hb.not_ge this
  · intro s
    induction s using Finset.induction with
    | empty => simpa using nt
    | @insert a s _ ih =>
      obtain ⟨q', ⟨hq',ht'⟩, hs'⟩ := ih
      obtain ⟨q,hq,hk,hs,_⟩ := E.step hq' a.1 a.2.2
      refine ⟨q, ⟨hq, Set.mem_iInter.mpr fun b => hk _ _ _ (Set.mem_iInter.mp ht' b)⟩,
        Set.mem_iInter₂.mpr fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hs
      · exact Or.imp (hk _ _ _) (hk _ _ _) (Set.mem_iInter₂.mp hs' z hz)
end Extract
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Extract ===
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open Filter OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
variable {M : Type*} [CommMonoid M] {p q : M → ℝ}
def OrbitCone (p q : M → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (a : ℝ) (b : I → ℝ) (x : M) (y : I → M),
    (∀ t, a * p (x * t) ≤ ∑ i, b i * p (y i * t)) →
      a * q x ≤ ∑ i, b i * q (y i)
namespace OrbitCone
lemma coeff_le (h : OrbitCone p q) {a b : ℝ} {x y : M}
    (hh : ∀ t, a * p (x * t) ≤ b * p (y * t)) :
    a * q x ≤ b * q y := by
  simpa using h a (fun _ : Unit => b) x (fun _ => y) (by simpa using hh)
lemma le_mul (h : OrbitCone p q) {b : ℝ} {x y : M}
    (hh : ∀ t, p (x * t) ≤ b * p (y * t)) :
    q x ≤ b * q y := by
  rw [← one_mul (q x)]
  apply h.coeff_le
  simpa using hh
lemma le (h : OrbitCone p q) {x y : M}
    (hh : ∀ t, p (x * t) ≤ p (y * t)) : q x ≤ q y := by
  rw [← one_mul (q y)]
  apply h.le_mul
  simpa using hh
lemma bound (h : OrbitCone p q) (hq : q 1 = 1) {x : M} {b : ℝ}
    (hh : ∀ t, p (x * t) ≤ b * p t) : q x ≤ b := by
  rw [← mul_one b, ← hq]
  apply h.le_mul
  simpa using hh
lemma le_sum (h : OrbitCone p q) {I : Type} [Fintype I] {x : M} {y : I → M}
    (hh : ∀ t, p (x * t) ≤ ∑ i, p (y i * t)) :
    q x ≤ ∑ i, q (y i) := by
  simpa using h 1 (fun _ => 1) x y (by simpa using hh)
lemma nonneg (h : OrbitCone p q) (hp : ∀ x, 0 ≤ p x) (x : M) : 0 ≤ q x := by
  rw [← one_mul (q x), ← zero_mul (q x)]
  exact h.coeff_le fun _ => by rw [zero_mul, one_mul]; apply hp
lemma refl (p : M → ℝ) : OrbitCone p p := by
  intro I _ a b x y h
  simpa using h 1
theorem extract (hn : ∀ x, 0 ≤ p x) (hu : p 1 = 1)
    (hb : ∀ x, ∃ C, ∀ t, p (x * t) ≤ C * p t) (x : M) :
    ∃ q : M →* ℝ, OrbitCone p q ∧
      ∀ b, q x < b → ∀ᶠ n : ℕ in atTop, p (x ^ n) < b ^ n := by
  let E : Extract M := {
    ok := OrbitCone p
    e := 1
    act := (· * ·)
    nonneg h := h.nonneg hn
    smul h c hc I _ a b x y hh := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h a b x y hh) hc
    add h h' I _ a b x y hh := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact add_le_add (h a b x y hh) (h' a b x y hh)
    shift h z I _ a b x y hh :=
      h a b (z * x) (fun i => z * y i) fun t => by
        simpa only [mul_assoc, mul_left_comm z] using hh (z * t)
    unit _ _ := congrArg _ (mul_one _)
    commute _ _ _ _ := congrArg _ (mul_left_comm ..)
    bound z := by
      obtain ⟨C, h⟩ := hb z
      exact ⟨C, fun q hq => hq.le_mul (by simpa using h)⟩
    closed := by
      simp only [OrbitCone, Set.ofPred_forall]
      repeat' refine isClosed_iInter fun _ => ?_
      exact isClosed_le (by fun_prop) (by fun_prop)
  }
  obtain ⟨q, ⟨hq, h1⟩, hm, hg⟩ := E.find (p := p) ⟨refl p, hu⟩ x
  refine ⟨⟨⟨q, h1⟩, hm⟩, hq, fun b h => ?_⟩
  simpa [E] using hg b h
end OrbitCone
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ZariskiCurve ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {K ι : Type*} [Field K]
def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}
theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx
@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)
theorem mapsTo_zcl_of_mul (s : ι → K) {S : Set (ι → K)}
    (hs : Set.MapsTo (fun x i ↦ s i * x i) S S) :
    Set.MapsTo (fun x i ↦ s i * x i) (zcl S) (zcl S) := by
  let f (i : ι) : MvPolynomial ι K := MvPolynomial.C (s i) * MvPolynomial.X i
  have heval (x : ι → K) (i : ι) : MvPolynomial.eval x (f i) = s i * x i := by simp [f]
  simpa only [heval] using mapsTo_zcl_of_polynomial f (S := S) (T := S)
    (by simpa only [heval] using hs)
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]
open MvPolynomial
theorem zcl_eq_zeroLocus (S : Set (ι → K)) :
    zcl S = zeroLocus K (vanishingIdeal K S) :=
  rfl
theorem zcl_mono {S T : Set (ι → K)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  fun _ hx p hp ↦ hx p fun _ hy ↦ hp _ (h hy)
theorem mem_zcl_iff {S : Set (ι → K)} {x : ι → K} :
    x ∈ zcl S ↔ ∀ p : MvPolynomial ι K, (∀ y ∈ S, eval y p = 0) → eval x p = 0 :=
  Iff.rfl
theorem zcl_subset_zcl {S T : Set (ι → K)} (h : S ⊆ zcl T) : zcl S ⊆ zcl T := by
  simpa using zcl_mono h
@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)
@[simp] theorem zcl_empty : zcl (∅ : Set (ι → K)) = ∅ := by
  simp [zcl_eq_zeroLocus, vanishingIdeal_empty]
theorem isClosed_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (S : Set (ι → K)) :
    IsClosed (zcl S) := by
  simp only [zcl, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval p)
theorem closure_subset_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (S : Set (ι → K)) : closure S ⊆ zcl S :=
  closure_minimal (subset_zcl _) (isClosed_zcl _)
theorem zcl_pi (s : ι → Set K) (hs : ∀ i, (s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ := by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp), map_zero]
theorem mem_zcl_of_grid {σ : Type*} {S : Set (ι → K)} (P : ι → MvPolynomial σ K)
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → (eval x ∘ P) ∈ S) (y : σ → K) :
    (eval y ∘ P) ∈ zcl S := by
  apply mapsTo_zcl_of_polynomial P (S := Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]
theorem mem_zcl_of_map_grid {k σ : Type*} [Field k] {S : Set (ι → K)} (φ : k →+* K)
    (P : ι → MvPolynomial σ k) (s : σ → Set k) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → k, (∀ i, x i ∈ s i) → (φ ∘ eval x ∘ P) ∈ S) (y : σ → K) :
    (eval₂Hom φ y ∘ P) ∈ zcl S := by
  have he : eval₂Hom φ y ∘ P = eval y ∘ (map φ ∘ P) :=
    funext fun i ↦ (eval_map φ y (P i)).symm
  rw [he]
  refine mem_zcl_of_grid _ (fun i ↦ φ '' s i)
    (fun i ↦ (hs i).image φ.injective.injOn) ?_ _
  rintro z hz
  choose x hx hxz using hz
  rw [← show φ ∘ x = z from funext hxz,
    ← show φ ∘ eval x ∘ P = eval (φ ∘ x) ∘ (map φ ∘ P) from
      funext fun i ↦ map_eval φ x (P i)]
  exact h x hx
variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x : K | IsOfFinOrder x} := by
  intro hc
  let := hc.fintype
  let S := {x : K | IsOfFinOrder x}
  let f (x : S) : S := ⟨x.val ^ 2, IsOfFinOrder.pow x.property⟩
  have hf : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x, IsOfFinOrder.of_pow hy (by decide)⟩, rfl⟩
  have hneg : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h : f ⟨-1, hneg⟩ = f ⟨1, IsOfFinOrder.one⟩ := by simp [f]
  have hn : (-1 : K) = 1 := congrArg Subtype.val (hf h)
  exact (by norm_num : (-1 : K) ≠ 1) hn
lemma isIntegral_root {x : K} (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  obtain ⟨n, hn, h⟩ := hx.exists_pow_eq_one
  exact IsIntegral.of_pow hn (h.symm ▸ isIntegral_one)
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.PowerSpan ===
section
section
namespace OAI.NumberTheory.Transcendence
section
variable {K : Type*} [Field K]
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy
end
namespace Tensor
variable {ι K : Type} [Field K]
theorem tpow_mem_span_of_zcl [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ zcl S) (n : ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w := by
    simp [f, tpow]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule, heval] at hh
  exact hh
end Tensor
end OAI.NumberTheory.Transcendence
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Tensor ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical
variable {K S S' S'' I X Y : Type} [Field K]
structure Raw (K S : Type) [Field K] where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → K
noncomputable instance _inst_raw_fin {K S : Type} [Field K] (r : Raw K S) : Finite r.X := r.finite
variable {r s t : Raw K S}
namespace Raw
abbrev of [Finite X] (L : Layout S X) (T : X → K) : Raw K S := ⟨X, L, T⟩
def Iso (r s : Raw K S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)
lemma Iso.refl (r : Raw K S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩
lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩
lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩
lemma Iso.zero (h : Iso r s) (z : s.val = 0) : r.val = 0 :=
  let ⟨_, _, hv⟩ := h
  funext fun x => by rw [hv, z]; rfl
def Rel (r s : Raw K S) := Iso r s ∨ (r.val = 0 ∧ s.val = 0)
lemma Rel.zero (h : Rel r s) (z : s.val = 0) : r.val = 0 :=
  h.elim (fun i => i.zero z) And.left
lemma Rel.refl (r : Raw K S) : Rel r r := .inl (.refl r)
lemma Rel.symm (h : Rel r s) : Rel s r := h.imp Iso.symm And.symm
lemma Rel.trans (h : Rel r s) (g : Rel s t) : Rel r t := by
  rcases g with g|⟨z,z'⟩
  · exact h.imp (fun i => i.trans g) (fun zz => ⟨zz.1,g.symm.zero zz.2⟩)
  · exact .inr ⟨h.zero z,z'⟩
def isoSetoid (K S : Type) [Field K] : Setoid (Raw K S) :=
  ⟨Rel, Rel.refl, Rel.symm, Rel.trans⟩
end Raw
def Obj (K S : Type) [Field K] := Quotient (Raw.isoSetoid K S)
def Raw.obj (r : Raw K S) : Obj K S := Quotient.mk _ r
lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Rel r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid K S) r s⟩
lemma Obj.induct {motive : Obj K S → Prop} (o : Obj K S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk
lemma Obj.exists_rep (o : Obj K S) : ∃ r : Raw K S, r.obj = o :=
  Quotient.mk_surjective o
abbrev Raw.one (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) (fun _ => 1)
abbrev Raw.prod (r s : Raw K S) : Raw K S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val)
lemma Raw.prod_zero_left (z : r.val = 0) : (r.prod s).val = 0 := by
  funext x
  change r.val x.1 * _ = 0
  rw [z]
  exact zero_mul _
lemma Raw.prod_zero_right (z : s.val = 0) : (r.prod s).val = 0 := by
  funext x
  change _ * s.val x.2 = 0
  rw [z]
  exact mul_zero _
instance : One (Obj K S) := ⟨(Raw.one K S).obj⟩
instance : Mul (Obj K S) where
  mul := Quotient.lift₂ (fun r s : Raw K S => (r.prod s).obj) (by
    intro r s r' s' h g
    rw [Raw.obj_eq]
    rcases (show Raw.Rel r r' from h) with ⟨e,he,hv⟩ | ⟨a,b⟩
    · rcases (show Raw.Rel s s' from g) with ⟨f,hf,hw⟩ | ⟨a,b⟩
      · exact .inl ⟨e.prodCongr f, fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
          fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩
      · exact .inr ⟨Raw.prod_zero_right a, Raw.prod_zero_right b⟩
    · exact .inr ⟨Raw.prod_zero_left a, Raw.prod_zero_left b⟩)
@[simp] lemma Raw.one_obj : (Raw.one K S).obj = 1 := rfl
@[simp] lemma Raw.prod_obj (r s : Raw K S) : (r.prod s).obj = r.obj * s.obj := rfl
instance : CommMonoid (Obj K S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact .inl ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩
namespace Raw
abbrev pi [Fintype I] (R : I → Raw K S) : Raw K S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val)
@[simp] lemma pi_obj [Fintype I] (R : I → Raw K S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact .inl ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact .inl ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩
abbrev power (r : Raw K S) (n : ℕ) := pi (fun _ : Fin n => r)
@[simp] lemma power_obj (r : Raw K S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
abbrev map (f : S → S') (r : Raw K S) : Raw K S' :=
  .of (r.lay.map f) r.val
lemma map_prod (f : S → S') (r s : Raw K S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L (r.prod s).val) (Layout.map_prod ..)
lemma map_one (f : S → S') : map f (one K S) = one K S' := by
  refine congrArg (fun L => of L (one K S).val)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  apply Layout.ext; intro _ _ _
  simp
lemma map_map (f : S → S') (g : S' → S'') (r : Raw K S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L r.val) (Layout.map_comp ..).symm
lemma map_id (r : Raw K S) : r.map id = r :=
  congrArg (fun L => of L r.val) (Layout.map_id _)
lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩
end Raw
abbrev Raw.zero (K S : Type) [Field K] : Raw K S :=
  .of (.subsingle S Unit) 0
instance : Zero (Obj K S) := ⟨(Raw.zero K S).obj⟩
@[simp] lemma Raw.zero_obj : (Raw.zero K S).obj = 0 := rfl
lemma Raw.obj_zero : r.obj = 0 ↔ r.val = 0 := by
  rw [← zero_obj, obj_eq]
  exact ⟨fun h => h.zero rfl, fun z => .inr ⟨z,rfl⟩⟩
lemma Raw.obj_ne : r.obj ≠ 0 ↔ r.val ≠ 0 := not_congr Raw.obj_zero
lemma Raw.exists_ne (h : r.obj ≠ 0) : ∃ i, r.val i ≠ 0 := by
  by_contra! g
  exact h (obj_zero.mpr (funext g))
lemma Raw.iso_of (h : r.obj = s.obj) (z : r.obj ≠ 0) : r.Iso s :=
  (obj_eq.mp h).resolve_right fun hz => z (obj_zero.mpr hz.1)
instance : CommMonoidWithZero (Obj K S) where
  zero_mul x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ ((Raw.zero K S).prod r)).mpr (Raw.prod_zero_left rfl)
  mul_zero x := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    exact (@Raw.obj_zero _ _ _ (r.prod (.zero K S))).mpr (Raw.prod_zero_right rfl)
instance : Nontrivial (Obj K S) :=
  ⟨1, 0, fun h => one_ne_zero (congrFun ((Raw.obj_zero (r := .one K S)).mp h) ())⟩
def Obj.map (f : S → S') : Obj K S →*₀ Obj K S' where
  map_zero' := Raw.obj_zero.mpr rfl
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun r s h => Raw.obj_eq.mpr ((show r.Rel s from h).imp (fun i => i.map f) id))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)
@[simp] lemma Raw.map_obj (f : S → S') (r : Raw K S) :
    (r.map f).obj = Obj.map f r.obj := rfl
lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj K S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)
lemma Obj.map_id (x : Obj K S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)
instance : NoZeroDivisors (Obj K S) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj,Raw.obj_zero] at h
    by_contra! g
    obtain ⟨i,hi⟩ := Raw.exists_ne g.1
    obtain ⟨j,hj⟩ := Raw.exists_ne g.2
    exact mul_ne_zero hi hj (congrFun h (i,j))
@[simp] lemma Obj.map_eq_zero (f : S → S') (x : Obj K S) : map f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj, Raw.obj_zero, Raw.obj_zero]
lemma Raw.res_zero (r : Raw K S) (z : s.val = 0) : r.lay.Res r.val s.lay s.val := by
  let := Fintype.ofFinite r.X
  rw [z]
  change r.lay.Res r.val s.lay (fun _ => 0)
  simpa using Layout.res_kernel r.val ((r.lay.prod s.lay).pure_const (0 : K))
lemma Raw.Rel.res (h : Rel r s) : r.lay.Res r.val s.lay s.val := by
  rcases h with i|z
  · obtain ⟨e,a,h⟩ := i.symm
    rw [funext h]
    exact Layout.res_pull _ a
  · exact Raw.res_zero r z.2
namespace Obj
def Res : Obj K S → Obj K S → Prop :=
  Quotient.lift₂ (fun r s : Raw K S => r.lay.Res r.val s.lay s.val) (by
    intro a b c d f g
    change a.Rel c at f
    change b.Rel d at g
    exact propext ⟨fun h => (f.symm.res.trans h).trans g.res,
      fun h => (f.res.trans h).trans g.symm.res⟩)
variable {x y z a b : Obj K S}
lemma res_obj : r.obj.Res s.obj ↔ r.lay.Res r.val s.lay s.val := Iff.rfl
lemma Res.refl (x : Obj K S) : x.Res x := by
  induction x using Obj.induct
  exact res_obj.mpr (Layout.res_refl _ _)
lemma Res.trans (h : x.Res y) (g : y.Res z) : x.Res z := by
  induction x using Obj.induct; induction y using Obj.induct; induction z using Obj.induct
  exact res_obj.mpr ((res_obj.mp h).trans (res_obj.mp g))
lemma Res.zero (x : Obj K S) : x.Res 0 := by
  induction x using Obj.induct
  rw [← Raw.zero_obj,res_obj]
  exact Raw.res_zero _ rfl
lemma Res.mul (h : x.Res y) (g : a.Res b) : (x * a).Res (y * b) := by
  induction x using Obj.induct; induction y using Obj.induct
  induction a using Obj.induct; induction b using Obj.induct
  rw [← Raw.prod_obj, ← Raw.prod_obj,res_obj]
  exact (res_obj.mp h).tmul (res_obj.mp g)
lemma Res.ne (h : x.Res y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨r,rfl⟩ := y.exists_rep
  rw [← Raw.zero_obj,res_obj] at h
  obtain ⟨_,_,e⟩ := h
  exact hy (Raw.obj_zero.mpr (funext fun i => by rw [e]; simp [Raw.zero,Raw.of]))
lemma Res.pure (hx : x ≠ 0) (h : r.lay.Pure r.val) : x.Res r.obj := by
  obtain ⟨s,rfl⟩ := x.exists_rep
  obtain ⟨i,hi⟩ := Raw.exists_ne hx
  rw [res_obj]
  have eq : r.val = fun j => s.val i * ((s.val i)⁻¹ * r.val j) := by
    funext j; rw [mul_inv_cancel_left₀ hi]
  rw [eq]
  exact Layout.res_pull_mul (f := fun _ => i) s.val (fun k _ _ _ => s.lay.refl k i)
    ((r.lay.pure_const _).mul h)
lemma Res.one (hx : x ≠ 0) : x.Res 1 :=
  Res.pure (r := .one K S) hx (Layout.pure_const _ 1)
lemma Res.map (h : x.Res y) (f : S → S') : (Obj.map f x).Res (Obj.map f y) := by
  induction x using Obj.induct; induction y using Obj.induct
  rw [← Raw.map_obj, ← Raw.map_obj,res_obj]
  exact (res_obj.mp h).map f
lemma Res.pow (h : x.Res y) (n : ℕ) : (x^n).Res (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Res.refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h
lemma Res.prod {J : Type*} {s : Finset J} {f g : J → Obj K S}
    (h : ∀ i ∈ s, (f i).Res (g i)) :
    (∏ i ∈ s, f i).Res (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Res.refl _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))
def supp (x : Obj K S) : Set S := if x = 0 then ∅ else (Quotient.out x).lay.supp
@[simp] lemma supp_zero : (0 : Obj K S).supp = ∅ := if_pos rfl
lemma supp_obj (hr : r.obj ≠ 0) : r.obj.supp = r.lay.supp := by
  rw [supp, if_neg hr]
  obtain ⟨e,he,_⟩ := Raw.iso_of (Quotient.out_eq r.obj).symm hr
  apply Set.Subset.antisymm
  · rintro i ⟨x,y,h⟩
    refine ⟨e.symm x, e.symm y, fun g => h ?_⟩
    simpa using he i g
  · rintro i ⟨x,y,h⟩
    refine ⟨e x, e y, fun g => h ?_⟩
    simpa using he.symm i g
lemma supp_obj_le (r : Raw K S) : r.obj.supp ⊆ r.lay.supp := by
  by_cases h : r.obj = 0
  · simp [h]
  · exact Set.Subset.rfl.trans (supp_obj h).subset
lemma finite_supp (x : Obj K S) : x.supp.Finite := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact r.lay.finite_supp.subset (supp_obj_le _)
lemma supp_mul (hx : x ≠ 0) (hy : y ≠ 0) : (x*y).supp = x.supp ∪ y.supp := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, supp_obj (by rw [Raw.prod_obj]; exact mul_ne_zero hx hy),
    supp_obj hx, supp_obj hy]
  apply Set.Subset.antisymm (Layout.supp_prod _ _)
  obtain ⟨i,_⟩ := Raw.exists_ne hx
  obtain ⟨j,_⟩ := Raw.exists_ne hy
  rintro k (⟨u,v,h⟩|⟨u,v,h⟩)
  · exact ⟨(u,j),(v,j), fun a => h a.1⟩
  · exact ⟨(i,u),(i,v), fun a => h a.2⟩
lemma supp_of_dvd (hy : y ≠ 0) (h : x ∣ y) : x.supp ⊆ y.supp := by
  obtain ⟨z,rfl⟩ := h
  rw [supp_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Set.subset_union_left
lemma supp_map (f : S → S') (x : Obj K S) : (map f x).supp = f '' x.supp := by
  by_cases h : x = 0
  · simp [h]
  · obtain ⟨r,rfl⟩ := x.exists_rep
    rw [supp_obj h, ← Raw.map_obj, supp_obj (by rwa [Raw.map_obj,Ne,map_eq_zero])]
    exact Layout.supp_map _ _
lemma map_congr {f g : S → S'} (h : Set.EqOn f g x.supp) : map f x = map g x := by
  by_cases z : x = 0
  · simp [z]
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [supp_obj z] at h
  exact congrArg (fun L => (Raw.of L r.val).obj) (r.lay.map_congr h)
end Obj
namespace Raw
variable (K)
abbrev edge (a b : S) (X : Type) [Finite X] : Raw K S :=
  .of (.wire a b X) (wire X K)
@[simp]
lemma edge_ne (a b : S) (X : Type) [Finite X] [Nonempty X] : (edge K a b X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
  simp [wire] at g
variable (a b : S) [Finite X]
lemma map_edge (f : S → S') : (edge K a b X).map f = edge K (f a) (f b) X := by
  refine congrArg (fun L => of L (wire X K))
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]
lemma edge_equiv [Finite Y] (e : X ≃ Y) :
    (edge K a b X).obj = (edge K a b Y).obj := by
  refine obj_eq.mpr (.inl ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩, ?_⟩)
  intro p
  change wire X K p = wire Y K (e p.1, e p.2)
  simp [wire]
lemma edge_pow (n : ℕ) :
    (edge K a b X).obj ^ n = (edge K a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X K (p i) = wire _ K (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]
variable [Finite I]
abbrev label (f : I → S) (X : Type) [Finite X] : Raw K S :=
  .of (.shared f X) (shared I X K)
@[simp] lemma label_ne (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    (label K f X).obj ≠ 0 := by
  rw [obj_ne]
  intro h
  have g := congrFun h (fun _ => Classical.arbitrary X)
  simp [shared] at g
lemma map_label (g : S → S') (f : I → S) :
    (label K f X).map g = label K (g ∘ f) X := by
  refine congrArg (fun L => of L (shared I X K))
    (show (Layout.shared f X).map g = .shared (g ∘ f) X from ?_)
  simp [Layout.shared]
lemma label_pow (f : I → S) (n : ℕ) :
    (label K f X).obj ^ n = (label K f (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine .inl ⟨Equiv.piComm (fun _ _ => X),
    fun _ _ _ h i g => funext (fun j => h j i g), ?_⟩
  intro p
  change ∏ j, shared I X K (p j) = shared I _ K (fun i j => p j i)
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr (forall_comm.trans (forall_congr' fun _ => forall_comm)) rfl rfl
end Raw
variable {L : Type} [Field L]
abbrev Raw.base (f : K →+* L) (r : Raw K S) : Raw L S :=
  .of r.lay (fun i => f (r.val i))
lemma Raw.base_obj_zero (f : K →+* L) : (r.base f).obj = 0 ↔ r.obj = 0 := by
  rw [obj_zero,obj_zero,funext_iff,funext_iff]
  refine forall_congr' fun i => ?_
  change f (r.val i) = 0 ↔ r.val i = 0
  constructor
  · exact fun h => of_not_not fun g => ((isUnit_iff_ne_zero.mpr g).map f).ne_zero h
  · rintro h; rw [h,map_zero]
def Obj.base (f : K →+* L) : Obj K S →*₀ Obj L S where
  toFun := Quotient.lift (fun r => (r.base f).obj) (by
    intro r s h
    rcases h with ⟨e,a,h⟩ | ⟨z,z'⟩
    · exact Raw.obj_eq.mpr (.inl ⟨e,a,fun i => congrArg f (h i)⟩)
    · exact ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z)).trans
        ((Raw.base_obj_zero f).mpr (Raw.obj_zero.mpr z')).symm)
  map_zero' := (Raw.base_obj_zero (r := .zero K S) f).mpr rfl
  map_one' := show ((Raw.one K S).base f).obj = (Raw.one L S).obj from
    congrArg (fun t => (Raw.of (.subsingle S Unit) t).obj) (funext fun _ => map_one f)
  map_mul' x y := by
    obtain ⟨r,rfl⟩ := x.exists_rep
    obtain ⟨s,rfl⟩ := y.exists_rep
    exact congrArg (fun t => (Raw.of (r.lay.prod s.lay) t).obj)
      (funext fun i => map_mul f (r.val i.1) (s.val i.2))
@[simp] lemma Raw.base_obj (f : K →+* L) : (r.base f).obj = Obj.base f r.obj := rfl
lemma Obj.Res.base {x y : Obj K S} (h : x.Res y) (f : K →+* L) :
    (Obj.base f x).Res (Obj.base f y) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.base_obj, ← Raw.base_obj, Obj.res_obj]
  exact (Obj.res_obj.mp h).hom f
@[simp]
lemma Obj.base_eq_zero (f : K →+* L) (x : Obj K S) : base f x = 0 ↔ x = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  exact Raw.base_obj_zero f
lemma Obj.map_base (g : S → S') (f : K →+* L) (x : Obj K S) :
    map g (base f x) = base f (map g x) := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rfl
end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S S' X Y Z : Type}
theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]
theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]
theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]
theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]
theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]
@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]
theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]
theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl
namespace Wires
def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet
theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]
theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)
def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit
def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X
def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty
theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))
def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2
theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))
theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i
end Wires
variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}
theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩
theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩
theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩
theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)
theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f
theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)
theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z
theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha
theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)
theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩
namespace ShortSupply
theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩
theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩
theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩
theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)
theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)
end ShortSupply
theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))
theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp
theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp
theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := W.supply.tp
theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp
namespace TP
theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl
theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h
theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..
theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp
theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)
theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)
theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])
theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))
theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))
theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))
theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]
theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]
theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg
end TP
namespace Width
variable {A B : Set S}
theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))
theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X
end Width
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Power ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}
namespace ShortSupply
theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h
theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]
theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]
theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)
theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))
end ShortSupply
def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)
theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)
theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)
theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)
theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))
theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Sums ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I : Type} {n : ℕ}
def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩
theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩
open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha
variable {S X : Type} [Dist S] {L : Layout S X}
omit [Dist S] in
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha
variable [Finite X] {w p q : ℝ}
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)
theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)
theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)
theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])
theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)
theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I K : Type} {n : ℕ}
def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w
theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)
theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'
section Linear
variable [Field K]
def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)
theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T
theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]
theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le
open MvPolynomial
theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨f, rfl⟩ := hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H := I → Fin (n+1)
  let e (h : H) (w) : K := if h = wordType w then 1 else 0
  have formula (g : H → K) :
      φ (g ∘ wordType) = ∑ h, φ (e h) * g h := by
    rw [show g ∘ wordType = ∑ h, g h • e h by ext; simp [e, H], map_sum]
    simp [mul_comm]
  let d (h : H) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => h i
  have inj : Function.Injective d := by
    intro h h' he
    exact _root_.funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq : ∑ h, monomial (d h) (φ (e h)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x, ?_⟩
    funext w
    simp only [tpow_apply, Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d, wordType, Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz : φ (e h) = 0 := by
    simpa [MvPolynomial.coeff_sum, coeff_monomial, inj.eq_iff, H] using congrArg (fun p : MvPolynomial I K => p.coeff (d h)) eq
  rw [hz, zero_mul]
end Linear
open Filter
variable [Finite I]
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk
variable {S : Type} [Dist S]
theorem eventually_tp_span {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (L : Layout S X), Width L.supp w →
      ∀ (f : ((Fin n → I) → ℂ) →ₗ[ℂ] (X → ℂ)) (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) → (∀ T ∈ A, TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP L (f U) (p + ε*n) := by
  filter_upwards [eventually_compress (I := I) (K := ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k, T, c, hk, hT, rfl⟩ := hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n := by field_simp
  · simp
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price.Width ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])
theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind
theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)
theorem width_empty : Width (∅ : Set S) 0 := by
  exact (width_range (f := Empty.elim (C := S)) le_rfl
    (by intro X _; rw [zero_mul]; exact (TP.const _ 1).congr (by simp [shared]))).subset (Set.empty_subset _)
theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]
namespace SharingCycle
variable {n q : ℕ}
abbrev Label (q : ℕ) := Fin q × Fin q
def atTime (x : Label q) (i : ℕ) : ℕ := x.1.val + i*x.2.val
abbrev Track (n q : ℕ) := Fin ((n+2)*q)
def packet (i : Fin n) (x : Label q) : Track n q :=
  ⟨atTime x (i.val+1), by
    unfold atTime
    calc
      _ < q + (n+1)*q := Nat.add_lt_add_of_lt_of_le x.1.isLt
        (Nat.mul_le_mul (by omega) x.2.isLt.le)
      _ = _ := by ring⟩
abbrev Scene (n q : ℕ) := Fin (n+1) → Label q
def valid (x : Scene n q) : Prop :=
  (x (Fin.last n)).2 = (x 0).2 ∧
  ∀ i : Fin n, packet i (x i.castSucc) = packet i (x i.succ)
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring
def energy (x : Scene n q) : ℤ :=
  (∑ i, ((x i).2.val : ℤ)^2) +
    (2 * (x 0).2.val * (atTime (x 0) 0 : ℤ) + (n+1 : ℤ) * ((x 0).2.val : ℤ)^2) +
    (-2 * (x (Fin.last n)).2.val * (atTime (x (Fin.last n)) (n+1) : ℤ))
theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring
theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp
variable (f : Fin (n+1) → S)
theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)
theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]
def path : ℝ := ∑ i : Fin n, dist (f i.castSucc) (f i.succ)
theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]
theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last
theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]
end SharingCycle
variable {n : ℕ}
def semiPerim (f : Fin (n+1) → S) : ℝ :=
  ((∑ i : Fin n, dist (f i.castSucc) (f i.succ)) + dist (f (Fin.last n)) (f 0)) / 2
theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)
open SharingCycle in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)
  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))
  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]
theorem exists_width {A : Set S} (h : A.Finite) : ∃ w, Width A w := by
  rcases A.eq_empty_or_nonempty with e | hne
  · exact e.symm ▸ ⟨_, width_empty⟩
  let := h.fintype
  have : Nonempty A := hne.to_subtype
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.card A ≠ 0 from Nat.card_pos.ne')
  let e := (Finite.equivFinOfCardEq hn).symm
  let f (i : Fin (n+1)) := (e i).val
  refine ⟨_, (width_polygon f).subset (fun a ha => ?_)⟩
  exact ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem Layout.exists_width [Finite X] (L : Layout S X) : ∃ w, Width L.supp w :=
  Tensor.exists_width L.finite_supp
theorem width_singleton (a : S) : Width ({a} : Set S) 0 := by
  simpa [semiPerim] using width_polygon (n:=0) (fun _ => a)
theorem width_pair (a b : S) : Width ({a,b} : Set S) (dist a b) := by
  refine ((width_polygon (n:=1) ![a,b]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,dist_comm b]
theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]
theorem width_quad (a b c d : S) :
    Width ({a,b,c,d} : Set S) ((dist a b + dist b c + dist c d + dist d a)/2) := by
  refine ((width_polygon (n:=3) ![a,b,c,d]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,Fin.sum_univ_succ,add_assoc]
theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind
variable {A B : Type}
def Band (L : Layout S X) (s : S) (a : X → A) (p : ℝ) : Prop :=
  TP (L.prod (Layout.atom s A)) (fun u => if a u.1 = u.2 then 1 else 0) p
variable {L : Layout S X} {s : S} {a : X → A} {p q : ℝ}
theorem Layout.At.band [Finite X] [Finite A] (h : L.At s a) :
    Band L s a 0 :=
  (Layout.pure_eq (h.local_atom.comp (L.local_fst _)) (L.local_snd _)).tp
theorem Layout.At.band_send [Finite A] (h : L.At s a) (t : S) :
    Band L t a (dist s t * bits A) :=
  (tp_wire s t A).pull ((h.local_atom.comp (L.local_fst _)).prod (L.local_snd _))
namespace Band
theorem mono (h : Band L s a p) (hp : p ≤ q) : Band L s a q := TP.mono h hp
theorem congr (h : Band L s a p) {a' : X → A} (he : ∀ x, a x = a' x) :
    Band L s a' p := (funext he : a = a') ▸ h
theorem const [Finite X] [Finite A] (v : A) :
    Band L s (fun _ => v) 0 :=
  Layout.At.band (fun _ _ _ => rfl)
theorem pull [Finite X] [Finite A] (h : Band L s a p)
    {M : Layout S Y} {f : Y → X} (hf : M.Local L f) :
    Band M s (fun y => a (f y)) p :=
  TP.pull h ((hf.comp (M.local_fst _)).prod (M.local_snd _))
theorem send [Finite X] [Finite A] (h : Band L s a p) (t : S) :
    Band L t a (p + dist s t * bits A) := by
  rw [dist_comm]
  exact TP.move h t
theorem sub [Finite X] [Finite A] (h : Band L s a p)
    {U : X × A → ℂ} (g : TP (L.prod (Layout.atom s A)) U q) :
    TP L (fun x => U (x, a x)) (p+q) := by
  let := Fintype.ofFinite A
  exact (TP.mul h g).contract.congr (by simp)
theorem tp [Finite X] [Finite A] (h : Band L s a p) (f : A → ℂ) :
    TP L (fun x => f (a x)) p := by
  have hat : (L.prod (Layout.atom s A)).At s (fun u => f u.2) :=
    fun _ _ e => congrArg f (e.2 rfl)
  exact (h.sub hat.tp).mono (add_zero p).le
theorem tp_of_factors [Finite X] [Finite A] (h : Band L s a p)
    {T : X → ℂ} (hf : Function.FactorsThrough T a) :
    TP L T p := by
  obtain ⟨f,rfl⟩ := (Function.factorsThrough_iff T).mp hf
  exact h.tp f
theorem tp_any [Finite X] [Finite A] (h : Band L s a p)
    (ha : Function.Injective a) (T : X → ℂ) :
    TP L T p := h.tp_of_factors (fun _ _ e => congrArg T (ha e))
theorem map [Finite X] [Finite A] [Finite B] (h : Band L s a p) (f : A → B) :
    Band L s (fun x => f (a x)) p := by
  have hat : ((L.prod (Layout.atom s B)).prod (Layout.atom s A)).At s
      (fun u => if f u.2 = u.1.2 then (1:ℂ) else 0) := by
    intro u v e
    simp only [e.2 rfl, e.1.2 rfl]
  exact ((h.pull (L.local_fst _)).sub hat.tp).mono (add_zero p).le
theorem prod [Finite X] [Finite A] [Finite B] (h : Band L s a p)
    {b : X → B} (g : Band L s b q) :
    Band L s (fun x => (a x, b x)) (p+q) := by
  have hf : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s A)) (fun u => (u.1, u.2.1)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg Prod.fst (e.2 t)⟩
  have hg : (L.prod (Layout.atom s (A×B))).Local
      (L.prod (Layout.atom s B)) (fun u => (u.1, u.2.2)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrArg (@Prod.snd A B) (e.2 t)⟩
  refine ((TP.pull h hf).mul (TP.pull g hg)).congr ?_
  rintro ⟨x,u,v⟩
  by_cases ha : a x = u <;> simp [ha]
theorem pi [Finite X] [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    {a : ∀ i, X → A i} {p : I → ℝ} (h : ∀ i, Band L s (a i) (p i)) :
    Band L s (fun x i => a i x) (∑ i, p i) := by
  have hf (i) : (L.prod (Layout.atom s (∀ i, A i))).Local
      (L.prod (Layout.atom s (A i))) (fun u => (u.1, u.2 i)) :=
    fun _ _ _ e => ⟨e.1, fun t => congrFun (e.2 t) i⟩
  exact (TP.prod (fun i _ => TP.pull (h i) (hf i))).congr (by
    intro
    rw [Finset.prod_boole]
    simp [funext_iff])
end Band
theorem tp_star [Fintype I] (f : I → S) (A : I → Type) [∀ i, Finite (A i)]
    (T : (∀ i, A i) → ℂ) (s : S) :
    TP (Layout.pi (fun i => Layout.atom (f i) (A i))) T
      (∑ i, dist (f i) s * bits (A i)) := by
  have h (i) : (Layout.pi (fun i => Layout.atom (f i) (A i))).At (f i)
      (fun x => x i) :=
    fun _ _ e => e i rfl
  exact (Band.pi (fun i => (h i).band_send s)).tp T
theorem ShortSupply.tp [Finite X] {T : X → ℂ}
    (h : ShortSupply L T p q) {w : ℝ} (hw : Width L.supp w) :
    TP L T (p + w*q) := by
  obtain ⟨I,inst,U,hc,hu,he⟩ := h
  rcases isEmpty_or_nonempty I with e | e
  · rw [he, Fintype.sum_empty]
    exact TP.zero _ _
  have hi := (bits_le_iff I q).mpr hc
  refine ((TP.sum hw (fun i => (hu i).tp)).mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hw.nonneg))).congr ?_
  intro x; rw [he, Finset.sum_apply]
theorem tp_format [Finite X] {w : ℝ} (hw : Width L.supp w) (T : X → ℂ) :
    TP L T (w * bits X) := by
  simpa using (ShortSupply.format L T).tp hw
theorem exists_tp_format [Finite X] (L : Layout S X) :
    ∃ p, ∀ T, TP L T p := by
  obtain ⟨_,h⟩ := L.exists_width
  exact ⟨_, tp_format h⟩
theorem isClosed_tp [Finite X] (L : Layout S X) (p : ℝ) :
    IsClosed {T | TP L T p} :=
  closure_subset_iff_isClosed.mp fun _ hx =>
    TP.of_mem_zcl (fun _ ht => ht) (closure_subset_zcl _ hx)
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Mask ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter
open scoped Classical
namespace Cap
lemma tp_zero_sum {X G : Type} [AddCommGroup G] [Fintype G]
    {L : Layout Plane X} {a b c : Plane} {f g h : X → G}
    (ha : L.At a f) (hb : L.At b g) (hc : L.At c h) :
    TP L (fun x => if f x + g x + h x = 0 then 1 else 0) (perim3 a b c * bits G) := by
  let M := Layout.triple a b c G
  have sub : M.supp ⊆ ({a, b, c} : Set Plane) :=
    (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))))
  let t (ψ : AddChar G ℂ) (x : G × G × G) := ψ (x.1 + x.2.1 + x.2.2)
  have ht (ψ) : TP M (t ψ) 0 := by
    have h₁ : M.At a (fun x => ψ x.1) := fun _ _ r => congrArg ψ (r.1 rfl)
    have h₂ : M.At b (fun x => ψ x.2.1) := fun _ _ r => congrArg ψ (r.2.1 rfl)
    have h₃ : M.At c (fun x => ψ x.2.2) := fun _ _ r => congrArg ψ (r.2.2 rfl)
    exact (((h₁.pure.mul h₂.pure).mul h₃.pure).congr (fun x => by
      simp only [t, AddChar.map_add_eq_mul])).tp
  have wt := (TP.sum ((Tensor.width_triangle a b c).subset sub) ht).smul (Fintype.card G : ℂ)⁻¹
  rw [zero_add, show bits (AddChar G ℂ) = bits G by rw [bits_eq, bits_eq, AddChar.card_eq]] at wt
  have hl : L.Local M (fun x => (f x, g x, h x)) :=
    ha.local_atom.prod (hb.local_atom.prod hc.local_atom)
  refine (wt.pull hl).congr (fun x => ?_)
  simp [t, AddChar.sum_apply_eq_ite]
structure Mask (a b c : Plane) (I : Type) (p : ℝ) where
  test : I → I → I → I → I → Prop
  diag (h u v g) : test h u h v g ↔ g = h ∧ u = v
  tp {X : Type} {L : Layout Plane X} {h₁ u h₂ v g : X → I}
      (hh₁ : L.At a h₁) (hu : L.At a u)
      (hh₂ : L.At b h₂) (hv : L.At b v)
      (hg : L.At c g) :
    TP L (fun x => if test (h₁ x) (u x) (h₂ x) (v x) (g x) then 1 else 0) p
namespace Code
abbrev Vec (k m : ℕ) := Fin k → Fin m
abbrev Group' (k m : ℕ) :=
  (Fin k → ZMod (4 * m)) × ZMod (k * m ^ 2 + 1)
variable {k m : ℕ}
def entry (x : Vec k m) (i : Fin k) : ℤ := x i
lemma bounds (x : Vec k m) (i : Fin k) :
    0 ≤ entry x i ∧ entry x i < m := by
  unfold entry
  omega
def left (h u : Vec k m) : Group' k m :=
  (fun i => ↑(-entry h i - entry u i),
    ↑(∑ i, (-(entry h i) ^ 2 - 2 * entry h i * entry u i) : ℤ))
def right (h v : Vec k m) : Group' k m :=
  (fun i => ↑(entry v i), ↑(∑ i, 2 * entry h i * entry v i))
def top (g : Vec k m) : Group' k m :=
  (fun i => ↑(entry g i), ↑(∑ i, (entry g i) ^ 2))
lemma diag (h u v g : Vec k m) :
    left h u + right h v + top g = 0 ↔ g = h ∧ u = v := by
  unfold left right top
  rw [Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
    funext_iff, Pi.add_apply, Pi.zero_apply, ← Int.cast_add,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ← Finset.sum_add_distrib]
  constructor
  · rintro ⟨lin, quad⟩
    have e (i) : -entry h i - entry u i + entry v i + entry g i = 0 := by
      apply abs_eq_zero.mp
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) ?_ ((dvd_abs _ _).mpr (lin i))
      have := bounds h i
      have := bounds u i
      have := bounds v i
      have := bounds g i
      rw [abs_lt]
      omega
    have eq (i) : -(entry h i) ^ 2 - 2 * entry h i * entry u i +
        2 * entry h i * entry v i + (entry g i) ^ 2 = (entry g i - entry h i) ^ 2 := by
      linear_combination 2 * entry h i * e i
    simp only [eq] at quad
    have eq0 : ∑ i, (entry g i - entry h i) ^ 2 = 0 := by
      refine Int.eq_zero_of_dvd_of_nonneg_of_lt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) ?_ quad
      have b (i) : (entry g i - entry h i) ^ 2 ≤ (m:ℤ) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have := bounds g i
        have := bounds h i
        rw [abs_le]
        omega
      refine (Finset.sum_le_sum (fun i _ => b i)).trans_lt ?_
      simp
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at eq0
    constructor <;> intro i
    all_goals
      have hg := eq0 _ (Finset.mem_univ i)
      rw [sq_eq_zero_iff] at hg
      have hl := e i
      unfold entry at hg hl
      omega
  · rintro ⟨h1, h2⟩
    rw [funext h1, funext h2]
    ring_nf
    simp
lemma exists_mask (a b c : Plane) [NeZero m] {I : Type} (e : I ↪ Vec k m)
    {p : ℝ} (hp : perim3 a b c * bits (Group' k m) ≤ p) :
    Nonempty (Mask a b c I p) := by
  refine ⟨{ test := fun h u h' v g => left (e h) (e u) + right (e h') (e v) + top (e g) = 0
            diag := fun h u v g => by simp [diag]
            tp := ?_ }⟩
  intro X L h u h' v g hh hu hh' hv hg
  have hl : L.At a (fun x => left (e (h x)) (e (u x))) :=
    fun x y r => by dsimp; rw [hh x y r, hu x y r]
  have hr : L.At b (fun x => right (e (h' x)) (e (v x))) :=
    fun x y r => by dsimp; rw [hh' x y r, hv x y r]
  exact (tp_zero_sum hl hr (hg.then_apply (fun z => top (e z)))).mono hp
lemma bits_group [NeZero m] : bits (Group' k m) ≤
    Real.logb 2 (4 ^ k * (k + 1 : ℝ)) + ((k:ℝ) + 2) * Real.logb 2 m := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hmp : (0:ℝ) < m := by positivity
  rw [bits_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ZMod.card,
    ← show ↑(k + 2 : ℕ) = (k : ℝ) + 2 by simp, ← Real.logb_pow]
  push_cast
  rw [← Real.logb_mul (by positivity) (by positivity)]
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  rw [pow_add, mul_pow]
  have h := one_le_pow₀ hm (n := 2)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) (by positivity)) ?_
  exact le_of_eq (by ring)
end Code
theorem eventually_mask (a b c : Plane) (I : Type) [Finite I] [Nonempty I]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Mask a b c (Fin n → I) ((perim3 a b c * bits I + ε) * n)) := by
  let := Fintype.ofFinite I
  let d := Fintype.card I
  have hd : 0 < d := Fintype.card_pos
  let w := perim3 a b c
  have hw : 0 ≤ w := by unfold w perim3; positivity
  have hb := bits_nonneg I
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * w * bits I / ε)
  have hkp : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hk)
  let C := Real.logb 2 (4 ^ k * (k + 1 : ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 * w * (C + (k + 2:ℝ) * bits I)/ε))] with n hn
  let m := d ^ (n / k + 1)
  have : NeZero m := ⟨(pow_pos hd _).ne'⟩
  obtain ⟨e⟩ : Nonempty ((Fin n → I) ↪ Code.Vec k m) := by
    apply Function.Embedding.nonempty_of_card_le
    unfold Code.Vec
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    unfold m
    rw [← pow_mul, add_mul, one_mul]
    exact Nat.pow_le_pow_right hd (Nat.lt_div_mul_add hkp).le
  apply Code.exists_mask a b c e
  refine (mul_le_mul_of_nonneg_left Code.bits_group hw).trans ?_
  have hm : Real.logb 2 m = (↑(n / k : ℕ) + 1) * bits I := by
    unfold m d
    rw [Nat.cast_pow, Real.logb_pow, bits_eq, Nat.cast_add, Nat.cast_one]
  rw [hm]
  change w * (C + _) ≤ (w * bits I + ε) * n
  have hn' : ↑(n / k : ℕ) * (k:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
  linarith only [(div_le_iff₀ he).mp hn,
    mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hk).le (Nat.cast_nonneg (n / k)),
    mul_le_mul_of_nonneg_right hn' he.le,
    mul_le_mul_of_nonneg_right hn' (mul_nonneg hw hb)]
end Cap
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Spec ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor
inductive IsTarget : {X : Type} → Layout Plane X → (X → ℂ) → ℝ → Prop where
  | wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.wire a b A) (wire A ℂ) (dist a b * bits A)
  | triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
      IsTarget (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A)
  | prod {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {p q : ℝ}
      (hT : IsTarget L T p) (hU : IsTarget M U q) :
      IsTarget (L.prod M) (tmul T U) (p + q)
  | pi {I : Type} [Fintype I] {X : I → Type} {L : ∀ i, Layout Plane (X i)}
      {T : ∀ i, X i → ℂ} {w : I → ℝ}
      (h : ∀ i, IsTarget (L i) (T i) (w i)) :
      IsTarget (Layout.pi L) (tpi T) (∑ i, w i)
  | reindex {X Z : Type} {L : Layout Plane X} {M : Layout Plane Z}
      {T : X → ℂ} {U : Z → ℂ} {w : ℝ}
      (h : IsTarget L T w) (e : Z ≃ X)
      (he : ∀ s x y, M.rel s x y ↔ L.rel s (e x) (e y))
      (hU : ∀ z, U z = T (e z)) :
      IsTarget M U w
class RobustPrice : Prop where
  obstruction {X : Type} [Fintype X] {L : Layout Plane X}
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w)
    {u v : ℕ} {g h : ℝ} (hg : 0 < g) (hh : 0 ≤ h)
    (hgap : u * h < v * g) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ Z D : (Fin n → X) → ℂ,
        TP (L.pow n) Z ((w - g) * n) ∧
        TP (L.pow n) D ((w + h) * n) ∧
        (∀ x, ∃ c : ℤ, Z x = (c : ℂ) / 2^(u*n)) ∧
        (∀ x, ∃ c : ℤ, D x = (2 : ℂ)^(v*n) * c) ∧
        ∑ x, ‖tpow Y n x - Z x - D x‖ ≤ ((2 : ℝ)^n)⁻¹
namespace IsTarget
variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
theorem pow (h : IsTarget L Y w) (n : ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n) := by
  simpa [mul_comm] using IsTarget.pi fun _ : Fin n => h
theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm
theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)
theorem exists_one (h : IsTarget L Y w) : ∃ x, Y x = 1 := by
  induction h with
  | wire _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a), by simp [Tensor.wire]⟩
  | triple _ _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a, a), by simp [Tensor.triple]⟩
  | prod _ _ iT iU =>
    obtain ⟨x, hx⟩ := iT
    obtain ⟨y, hy⟩ := iU
    exact ⟨(x, y), by simp [hx, hy]⟩
  | pi _ ih =>
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice ih
    exact ⟨x, by simp [hx]⟩
  | reindex _ e _ hU ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨e.symm x, by rw [hU, e.apply_symm_apply, hx]⟩
theorem nonempty (h : IsTarget L Y w) : Nonempty X := by
  obtain ⟨x, _⟩ := h.exists_one
  exact ⟨x⟩
theorem ne_zero (h : IsTarget L Y w) : Y ≠ 0 := by
  rintro rfl
  obtain ⟨_, h⟩ := h.exists_one
  exact zero_ne_one h
end IsTarget
theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..
end OAI.NumberTheory.Transcendence.Tensor
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.BlockRestrictions ===
section
noncomputable section
variable {X Y I S K : Type} [CommRing K] {R : Subring K}
  [Finite X] [Fintype I]
open OAI.NumberTheory.Transcendence.Tensor
variable {s : Finset S} {L : Layout S X} {M : Layout S Y}
lemma OAI.NumberTheory.Transcendence.Tensor.Layout.IRes.sum_shared
    {T : X → K} {U : I → Y → K} (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    (h : ∀ i, L.IRes R T M (U i)) :
    (L.prod (Layout.shared (Subtype.val : s → S) I)).IRes R
      (tmul T (OAI.NumberTheory.Transcendence.Tensor.shared s I K)) M (∑ i, U i) := by
  classical
  let := Fintype.ofFinite X
  have : Nonempty (↥s) := hs.to_subtype
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice h
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice fun i =>
    (hf i).1.factor_nonempty s hs
      ((L.supp_prod M).trans (Set.union_subset hL hM))
  let k (a : s) (p : (X × (s → I)) × Y) :=
    g (p.1.2 a) a (p.1.1, p.2)
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q e
    dsimp only [k]
    rw [e.1.2 a rfl]
    exact (hg _).1 _ _ _ ⟨e.1.1, e.2⟩
  intro y
  simp only [Finset.sum_apply, Fintype.sum_prod_type, tmul_apply,
    fun i => (hf i).2, mul_assoc, ← Finset.mul_sum, Layout.sum_shared_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hg i).2, ← Finset.prod_attach]
  rfl
lemma OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock.extract
    {T : I → X → K} {U : Y → K} (ht : OAI.NumberTheory.ExtendedRiemannHypothesis.IsBlock s L T) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e)
    (h : ∀ j, L.IRes R (T (e j)) M U) :
    L.IRes R (∑ i, T i) (M.prod (Layout.shared (Subtype.val : s → S) J))
      (tmul U (shared s J K)) := by
  classical
  let := Fintype.ofFinite X
  simp only [Layout.IRes, finsum_eq_sum_of_fintype] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ T (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p,
    Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) :
      T i x * (↑(∏ c, k c (x, y, f)) : K) = 0 := by
    by_cases hx : T i x = 0
    · rw [hx, zero_mul]
    have : k a (x, y, f) = 0 := by
      refine if_neg ?_
      rintro ⟨z, r, hz⟩
      exact hi (ht _ a.property _ _ _ _ r hx hz)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) this, Subring.coe_zero, mul_zero]
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : T (e (f b)) x = 0
    · simp [hx]
    rw [hprod, ← Finset.prod_attach]
    congr 2
    refine Finset.prod_congr rfl fun a _ => ?_
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [if_pos (show P a x (f a) from heq.symm ▸
      (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a :=
      not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch ===
section
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor
open NumberField
variable {K X Y I : Type} [Field K]
section
variable (v : InfinitePlace K)
lemma archEu_nonneg (T : X → K) : 0 ≤ archEu v T := Real.sqrt_nonneg _
@[simp] lemma archEu_zero : archEu v (0 : X → K) = 0 := by simp [archEu]
@[simp] lemma archEu_neg (T : X → K) : archEu v (-T) = archEu v T := by
  simp [archEu, InfinitePlace.coe_apply]
lemma archEu_unit [Unique X] : archEu v (1 : X → K) = 1 := by
  simp [archEu, finsum_eq_sum_of_fintype]
lemma archEu_mk [Fintype X] (σ : K →+* ℂ) (T : X → K) :
    archEu (.mk σ) T = ‖WithLp.toLp 2 (σ ∘ T)‖ := by
  rw [archEu, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq]
  rfl
lemma archEu_pos [Finite X] {T : X → K} (h : T ≠ 0) : 0 < archEu v T := by
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  rw [archEu, finsum_eq_sum_of_fintype, Real.sqrt_pos]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨x, Finset.mem_univ _, pow_pos (InfinitePlace.pos_iff.mpr hx) _⟩
lemma archEu_sum_le [Finite X] (s : Finset I) (T : I → X → K) :
    archEu v (∑ i ∈ s, T i) ≤ ∑ i ∈ s, archEu v (T i) := by
  let := Fintype.ofFinite X
  have eq : v.embedding ∘ (∑ i ∈ s, T i) = ∑ i ∈ s, (v.embedding ∘ T i) := by
    ext; simp [Finset.sum_apply]
  rw [← v.mk_embedding]
  simp_rw [archEu_mk, eq, WithLp.toLp_sum]
  exact norm_sum_le _ _
lemma archEu_smul [Finite X] (c : K) (T : X → K) :
    archEu v (c • T) = v c * archEu v T := by
  let := Fintype.ofFinite X
  simp only [archEu, finsum_eq_sum_of_fintype, Pi.smul_apply, smul_eq_mul, map_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq]
  exact v.val.nonneg _
lemma archEu_tmul [Finite X] [Finite Y] (T : X → K) (U : Y → K) :
    archEu v (tmul T U) = archEu v T * archEu v U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [archEu, finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    tmul, map_mul, mul_pow]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, Real.sqrt_mul (by positivity)]
lemma archEu_tpi [Fintype I] {A : I → Type} [∀ i, Finite (A i)] (T : ∀ i, A i → K) :
    archEu v (tpi T) = ∏ i, archEu v (T i) := by
  classical
  let := fun i => Fintype.ofFinite (A i)
  simp only [archEu, finsum_eq_sum_of_fintype, tpi, map_prod]
  rw [← Real.sqrt_prod _ (fun _ _ => by positivity), Fintype.prod_sum]
  simp only [Finset.prod_pow]
lemma archEu_tpow [Finite X] (T : X → K) (n : ℕ) :
    archEu v (tpow T n) = archEu v T ^ n := by simp [tpow, archEu_tpi]
end
variable [NumberField K]
lemma arch_unit [Unique X] : arch (1 : X → K) = 0 := by simp [arch, archEu_unit]
lemma arch_tmul [Finite X] [Finite Y] {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    arch (tmul T U) = arch T + arch U := by
  unfold arch
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [archEu_tmul, Real.log_mul (archEu_pos v hT).ne' (archEu_pos v hU).ne', mul_add]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Cost ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence.Tensor
variable {K S X Y : Type} [Field K] (v : AbsoluteValue K ℝ)
def logSup (T : X → K) : WithBot ℝ := ⨆ x, logBot (v (T x))
variable [Finite X] [Finite Y]
lemma entry_le_logSup (T : X → K) (x : X) :
    logBot (v (T x)) ≤ logSup v T :=
  Finite.le_ciSup (fun x => logBot (v (T x))) x
omit [Finite X] in
lemma logSup_le {T : X → K} {a : WithBot ℝ}
    (h : ∀ x, logBot (v (T x)) ≤ a) : logSup v T ≤ a :=
  ciSup_le' h
omit [Finite X] in
lemma logSup_nonpos {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    logSup v T ≤ 0 :=
  logSup_le v fun x => (logBot_mono (v.nonneg _) (h x)).trans_eq logBot_one
lemma logSup_eq_bot (T : X → K) : logSup v T = ⊥ ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have := entry_le_logSup v T x
    rwa [h, le_bot_iff, logBot_eq_bot, v.eq_zero] at this
  · rintro rfl
    exact le_bot_iff.mp <| logSup_le v (by simp)
lemma add_logSup_le {a b : WithBot ℝ} {T : X → K}
    (h : ∀ x, a + logBot (v (T x)) ≤ b) : a + logSup v T ≤ b := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [(logSup_eq_bot v T).mpr (Subsingleton.elim ..)]
    simp
  obtain ⟨x, hx⟩ := Finite.exists_max (fun x => logBot (v (T x)))
  exact (add_le_add le_rfl (logSup_le v hx)).trans (h x)
lemma logSup_tmul (T : X → K) (U : Y → K) :
    logSup v (tmul T U) = logSup v T + logSup v U := by
  apply le_antisymm
  · refine logSup_le v fun i => ?_
    rw [tmul_apply, map_mul, logBot_mul]
    exact add_le_add (entry_le_logSup ..) (entry_le_logSup ..)
  · refine add_logSup_le v fun y => ?_
    rw [add_comm]
    refine add_logSup_le v fun x => ?_
    rw [add_comm, ← logBot_mul, ← map_mul]
    exact entry_le_logSup v (tmul T U) (x, y)
lemma logSup_smul (c : K) (T : X → K) :
    logSup v (c • T) = logBot (v c) + logSup v T := by
  apply le_antisymm
  · refine logSup_le v fun x => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, logBot_mul]
    exact add_le_add le_rfl (entry_le_logSup ..)
  · refine add_logSup_le v fun x => ?_
    rw [← logBot_mul, ← map_mul]
    exact entry_le_logSup v (c • T) x
variable {v} (hv : IsNonarchimedean v)
include hv
lemma logBot_sum_le {I : Type*} [Fintype I] {t : I → K} {a : WithBot ℝ}
    (h : ∀ i, logBot (v (t i)) ≤ a) : logBot (v (∑ i, t i)) ≤ a := by
  rcases isEmpty_or_nonempty I with he | hn
  · simp
  obtain ⟨i, -, hi⟩ := hv.finset_image_add_of_nonempty t Finset.univ_nonempty
  exact (logBot_mono (v.nonneg _) hi).trans (h i)
lemma logSup_sum_le {I : Type*} [Fintype I] {T : I → X → K} {a : WithBot ℝ}
    (h : ∀ i, logSup v (T i) ≤ a) : logSup v (∑ i, T i) ≤ a := by
  refine logSup_le v fun x => ?_
  rw [Finset.sum_apply]
  exact logBot_sum_le hv fun i => (entry_le_logSup ..).trans (h i)
def cost (H : FlexPrice S (trivAV K)) : FlexPrice S v where
  ultra := hv
  val L T := H.val L T + logSup v T
  val_eq_bot := by simp [H.val_eq_bot, logSup_eq_bot]
  val_tmul L M T U := by
    rw [H.val_tmul, logSup_tmul, add_add_add_comm]
  val_smul L c T := by
    rw [H.val_smul, logSup_smul]
    by_cases hc : c = 0
    · simp [hc]
    · rw [trivAV_eq_one hc, logBot_one, zero_add, add_left_comm]
  mono_kernel hk hi h := by
    refine add_le_add (H.mono_kernel hk (fun _ => trivAV_le_one _) h) ?_
    refine logSup_le v fun y => ?_
    rw [h]
    refine logBot_sum_le hv fun x => ?_
    rw [map_mul]
    exact (logBot_mono (mul_nonneg (v.nonneg _) (v.nonneg _))
      (mul_le_of_le_one_right (v.nonneg _) (hi _))).trans (entry_le_logSup ..)
lemma cost_val (H : FlexPrice S (trivAV K)) (L : Layout S X) (T : X → K) :
    (cost hv H).val L T = H.val L T + logSup v T := rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Minorant ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Filter
private def expW (w : ℝ) (x : WithBot ℝ) := expBot (scaleBot w⁻¹ x)
private lemma expW_add (w x y) :
    expW w (x + y) = expW w x * expW w y := by
  simp only [expW, scaleBot_add, expBot_add]
private lemma expW_zero (w) : expW w 0 = 1 := by simp [expW]
private lemma expW_bot (w) : expW w ⊥ = 0 := by simp [expW]
private lemma expW_nsmul (w) (n : ℕ) (x) : expW w (n • x) = expW w x ^ n := by
  induction n with
  | zero => rw [zero_smul, expW_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, expW_add, ih, pow_succ]
private lemma expW_soft {w} (hw : 0 < w) {I : Type} [Fintype I] (f : I → WithBot ℝ) :
    expW w (soft w f) = ∑ i, expW w (f i) :=
  expBot_soft hw.ne' _
private lemma expW_nonneg (w x) : 0 ≤ expW w x := expBot_nonneg _
private lemma expW_strictMono {w : ℝ} (hw : 0 < w) : StrictMono (expW w) :=
  expBot_strictMono.comp (scaleBot_strictMono (inv_pos.mpr hw))
variable {K S X Y : Type} [Field K] {v : AbsoluteValue K ℝ}
  (p : FlexPrice S v)
private abbrev chip [Finite X] (L : Layout S X) (T : X → K) :=
  (Raw.of L T).obj
private lemma mul_chip [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    (T : X → K) (U : Y → K) :
    chip L T * chip M U = chip (L.prod M) (tmul T U) := rfl
private def rate (w : ℝ) [Finite X] (L : Layout S X) : (X → K) → ℝ :=
  hull (fun T => expW w (p.val L T))
private lemma rate_nonneg (w) [Finite X] (L : Layout S X) (T) :
    0 ≤ rate p w L T :=
  hull_nonneg (fun _ => expW_nonneg ..) _
private lemma rate_zero (w) [Finite X] (L : Layout S X) :
    rate p w L 0 = 0 :=
  hull_zero (fun _ => expW_nonneg ..)
variable {w : ℝ} (hw : 0 < w)
include hw
section
variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
private lemma rate_map (e : (X → K) →+ (Y → K))
    (h : ∀ T, p.val M (e T) ≤ p.val L T) (T : X → K) :
    rate p w M (e T) ≤ rate p w L T :=
  hull_map_le (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e
    (fun _ => (expW_strictMono hw).monotone (h _)) T
private lemma rate_map_mul (e : (X → K) →+ (Y → K)) {a : WithBot ℝ}
    (h : ∀ T, p.val M (e T) ≤ a + p.val L T) (T : X → K) :
    rate p w M (e T) ≤ expW w a * rate p w L T :=
  hull_map_le_mul (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e (expW_nonneg ..)
    (fun _ => ((expW_strictMono hw).monotone (h _)).trans_eq (expW_add ..)) T
private lemma rate_pull {f : Y → X} (hf : M.Local L f) (T : X → K) :
    rate p w M (T ∘ f) ≤ rate p w L T :=
  rate_map p hw ⟨⟨fun T => T ∘ f, rfl⟩, fun _ _ => rfl⟩
    (fun T => p.val_pull_le T hf) T
private lemma rate_tmul (L : Layout S X) (M : Layout S Y) (T U) :
    rate p w (L.prod M) (tmul T U) ≤ expW w (p.val L T) * rate p w M U :=
  rate_map_mul p hw
    ⟨⟨tmul T, funext fun _ => mul_zero _⟩, fun _ _ => funext fun _ => mul_add ..⟩
    (fun U => (p.val_tmul L M T U).le) U
private lemma rate_smul (L : Layout S X) (c : K) (T : X → K) :
    rate p w L (c • T) = expW w (logBot (v c)) * rate p w L T := by
  have h (d : K) (U : X → K) :
      rate p w L (d • U) ≤ expW w (logBot (v d)) * rate p w L U :=
    rate_map_mul p hw ⟨⟨(d • ·), smul_zero _⟩, smul_add _⟩
      (fun U => (p.val_smul L d U).le) U
  by_cases hc : c = 0
  · simp [hc, rate_zero, expW_bot]
  apply le_antisymm (h ..)
  have hh := mul_le_mul_of_nonneg_left (h c⁻¹ (c • T)) (expW_nonneg w (logBot (v c)))
  rwa [inv_smul_smul₀ hc, ← mul_assoc, ← expW_add, ← logBot_mul, ← map_mul,
    mul_inv_cancel₀ hc, map_one, logBot_one, expW_zero, one_mul] at hh
end
private lemma rate_le_rel {r s : Raw K S} (h : r.Rel s) :
    rate p w r.lay r.val ≤ rate p w s.lay s.val := by
  rcases h with ⟨e, he, h⟩ | ⟨hr, -⟩
  · rw [funext h]
    exact rate_pull p hw he _
  · rw [hr, rate_zero]
    exact rate_nonneg ..
private def envelope : Obj K S → ℝ :=
  Quotient.lift (fun r => rate p w r.lay r.val) fun _ _ h =>
    le_antisymm (rate_le_rel p hw h) (rate_le_rel p hw (Raw.Rel.symm h))
private lemma envelope_chip [Finite X] (L : Layout S X) (T) :
    envelope p hw (chip L T) = rate p w L T := rfl
private lemma envelope_nonneg (x) : 0 ≤ envelope p hw x := by
  induction x using Obj.induct
  exact rate_nonneg ..
private lemma envelope_one : envelope p hw 1 = 1 := by
  let L := Layout.subsingle S Unit
  let T : Unit → K := fun _ => 1
  change hull (fun U => expW w (p.val L U)) T = 1
  apply le_antisymm
  · exact (hull_le (fun _ => expW_nonneg ..) _).trans_eq (by rw [p.val_one, expW_zero])
  apply (hull_glb (fun _ => expW_nonneg ..) _).2
  rintro _ ⟨I, _, U, h, rfl⟩
  have he := congrFun h ()
  rw [Finset.sum_apply] at he
  rcases isEmpty_or_nonempty I with he' | hn
  · simp [T] at he
  obtain ⟨i, -, hi⟩ := p.ultra.finset_image_add_of_nonempty
    (fun i => U i ()) Finset.univ_nonempty
  rw [he, show T () = 1 from rfl, map_one] at hi
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => expW_nonneg ..) (Finset.mem_univ i))
  rw [← expW_zero w]
  exact (expW_strictMono hw).monotone
    ((logBot_one.symm.trans_le (logBot_mono zero_le_one hi)).trans (p.entry_le_val ..))
private lemma envelope_bound [Finite X] (L : Layout S X) (T) (t : Obj K S) :
    envelope p hw (chip L T * t) ≤ expW w (p.val L T) * envelope p hw t := by
  induction t using Obj.induct
  exact rate_tmul p hw ..
section
variable {p} {hw} {q : Obj K S →* ℝ} (hq : OrbitCone (envelope p hw) q)
include hq
private lemma q_nonneg (x) : 0 ≤ q x :=
  hq.nonneg (envelope_nonneg p hw) _
private lemma q_upper [Finite X] (L : Layout S X) (T) :
    q (chip L T) ≤ expW w (p.val L T) :=
  hq.bound (map_one q) (envelope_bound p hw L T)
private lemma q_eq_zero [Finite X] (L : Layout S X) (T) :
    q (chip L T) = 0 ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have lower : expW w (logBot (v (T x))) * q 1 ≤ 1 * q (chip L T) := by
      apply hq.coeff_le
      rintro t
      obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
      rw [one_mul, one_mul]
      change _ * rate p w M U ≤ rate p w (L.prod M) (tmul T U)
      rw [← rate_smul p hw]
      exact rate_pull p hw ((M.local_const L x).prod M.local_id) (tmul T U)
    rw [map_one, mul_one, h, one_mul, ← expW_bot w, (expW_strictMono hw).le_iff_le,
      le_bot_iff, logBot_eq_bot, v.eq_zero] at lower
    exact lower
  · rintro rfl
    exact le_antisymm (by simpa [expW_bot] using q_upper hq L 0) (q_nonneg hq _)
private lemma q_smul [Finite X] (L : Layout S X) (c : K) (T) :
    q (chip L (c • T)) = expW w (logBot (v c)) * q (chip L T) := by
  have he (t) : envelope p hw (chip L (c • T) * t) =
      expW w (logBot (v c)) * envelope p hw (chip L T * t) := by
    obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
    change rate p w (L.prod M) (tmul (c • T) U) = _ * rate p w (L.prod M) (tmul T U)
    rw [show tmul (c • T) U = c • tmul T U from funext fun _ => mul_assoc .., rate_smul p hw]
  apply le_antisymm (hq.le_mul fun t => (he t).le)
  rw [← one_mul (q (chip L (c • T)))]
  exact hq.coeff_le fun t => by rw [one_mul, he]
private lemma q_sum [Finite X] (L : Layout S X) {I : Type} [Fintype I] (T : I → X → K) :
    q (chip L (∑ i, T i)) ≤ ∑ i, q (chip L (T i)) := by
  apply hq.le_sum
  intro t
  obtain ⟨@⟨Y, _, M, U⟩, rfl⟩ := t.exists_rep
  change rate p w (L.prod M) (tmul (∑ i, T i) U) ≤ ∑ i, rate p w (L.prod M) (tmul (T i) U)
  rw [show tmul (∑ i, T i) U = ∑ i, tmul (T i) U by ext; simp [Finset.sum_mul]]
  exact hull_sum_le (fun _ => expW_nonneg ..) ..
private lemma q_mono [Fintype X] [Finite Y] {L : Layout S X} {M : Layout S Y} {T U}
    {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    q (chip M U) ≤ q (chip L T) := by
  apply hq.le
  intro t
  obtain ⟨@⟨Z, _, N, V⟩, rfl⟩ := t.exists_rep
  change rate p w (M.prod N) (tmul U V) ≤ rate p w (L.prod N) (tmul T V)
  let e : (X × Z → K) →+ (Y × Z → K) := {
    toFun A yz := ∑ x, A (x, yz.2) * f (x, yz.1)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  }
  rw [show tmul U V = e (tmul T V) from funext fun (y, z) => by
    rw [tmul_apply, h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..]
  apply rate_map p hw e
  intro A
  have hl : ((M.prod N).prod L).Local (L.prod M) (fun t => (t.2, t.1.1)) :=
    fun _ _ _ h => ⟨h.2, h.1.1⟩
  exact p.val_le_of_pull_contract L (fun t => (t.2, t.1.2)) _
    (fun _ _ _ h => ⟨h.2, h.1.2⟩) (hf.pull hl) (fun _ => hi _) (fun _ => rfl)
private def minorant : FlexPrice S v where
  val L T := scaleBot w (logBot (q (chip L T)))
  ultra := p.ultra
  val_eq_bot := by intros; rw [scaleBot_eq_bot, logBot_eq_bot, q_eq_zero hq]
  val_tmul L M T U := by rw [← mul_chip, map_mul, logBot_mul, scaleBot_add]
  val_smul L c T := by
    rw [q_smul hq, logBot_mul, scaleBot_add, expW, logBot_expBot,
      scaleBot_scaleBot, mul_inv_cancel₀ hw.ne', scaleBot_one]
  mono_kernel hf hi h := scaleBot_mono hw.le (logBot_mono (q_nonneg hq _) (q_mono hq hf hi h))
private lemma expW_minorant [Finite X] (L : Layout S X) (T) :
    expW w ((minorant hq).val L T) = q (chip L T) := by
  simp only [minorant, expW, scaleBot_scaleBot, inv_mul_cancel₀ hw.ne',
    scaleBot_one, expBot_logBot (q_nonneg hq _)]
end
theorem exists_minorant [Finite X] (L : Layout S X) (T : X → K) :
    ∃ m : FlexPrice S v,
      (∀ {Y : Type} [Finite Y] (M : Layout S Y) (U), m.val M U ≤ p.val M U) ∧
      (∀ {Y I : Type} [Finite Y] [Fintype I] (M : Layout S Y) (U : I → Y → K),
        m.val M (∑ i, U i) ≤ soft w (fun i => m.val M (U i))) ∧
      ∀ b : WithBot ℝ, m.val L T < b → ∀ᶠ n : ℕ in atTop,
        ∃ (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → K),
          ∑ i, U i = tpow T n ∧ soft w (fun i => p.val (L.pow n) (U i)) < n • b := by
  have hbound : ∀ x, ∃ C, ∀ t, envelope p hw (x * t) ≤ C * envelope p hw t := by
    intro x
    induction x using Obj.induct with
    | mk r => exact ⟨_, envelope_bound p hw r.lay r.val⟩
  obtain ⟨q, hq, hg⟩ := OrbitCone.extract (envelope_nonneg p hw) (envelope_one ..)
    hbound (chip L T)
  refine ⟨minorant hq, fun M U => ?_, fun M U => ?_, fun b hb => ?_⟩
  · rw [← (expW_strictMono hw).le_iff_le, expW_minorant]
    exact q_upper hq ..
  · rw [← (expW_strictMono hw).le_iff_le, expW_soft hw]
    simp only [expW_minorant]
    exact q_sum hq ..
  rw [← (expW_strictMono hw).lt_iff_lt, expW_minorant] at hb
  filter_upwards [hg _ hb] with n hn
  have he : chip (L.pow n) (tpow T n) = chip L T ^ n := (Raw.of L T).power_obj n
  rw [← expW_nsmul, ← he, envelope_chip, rate, hull] at hn
  obtain ⟨_, ⟨I, _, U, hU, rfl⟩, h⟩ := exists_lt_of_csInf_lt (offers_nonempty ..) hn
  refine ⟨I, inferInstance, U, hU, ?_⟩
  rwa [← (expW_strictMono hw).lt_iff_lt, expW_soft hw]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence.Tensor Filter Topology
variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]
structure Model (l : Filter I) (φ : ∀ i, A → F i) : Prop where
  zero : ∀ᶠ i in l, φ i 0 = 0
  one : ∀ᶠ i in l, φ i 1 = 1
  add (x y : A) : ∀ᶠ i in l, φ i (x + y) = φ i x + φ i y
  mul (x y : A) : ∀ᶠ i in l, φ i (x * y) = φ i x * φ i y
variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}
namespace Model
variable (m : Model l φ)
include m
lemma sum {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∑ j ∈ s, f j) = ∑ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih =>
    filter_upwards [ih, m.add (f a) (∑ j ∈ s, f j)] with i hi h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h, hi]
lemma prod {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∏ j ∈ s, f j) = ∏ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.one
  | insert a s ha ih =>
    filter_upwards [ih, m.mul (f a) (∏ j ∈ s, f j)] with i hi h
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h, hi]
lemma eq_zero (x : A) : ∀ᶠ i in l, φ i x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using m.zero
  filter_upwards [m.mul x x⁻¹, m.one] with i h h1
  rw [mul_inv_cancel₀ hx, h1] at h
  exact iff_of_false (left_ne_zero_of_mul_eq_one h.symm) hx
lemma comp_zero : ∀ᶠ i in l, φ i ∘ (0 : X → A) = 0 :=
  m.zero.mono fun _ h => funext fun _ => h
lemma pure [Finite X] {L : Layout S X} {T : X → A} (h : L.Pure T) :
    ∀ᶠ i in l, L.Pure (φ i ∘ T) := by
  obtain ⟨s, c, f, hf, h⟩ := h
  have eqn (x : X) : ∀ᶠ i in l, φ i (T x) = φ i c * ∏ a ∈ s, φ i (f a x) := by
    filter_upwards [m.mul c (∏ a ∈ s, f a x), m.prod s (fun a => f a x)] with i h₁ h₂
    rw [h, h₁, h₂]
  filter_upwards [eventually_all.mpr eqn] with i hi
  exact ⟨s, φ i c, fun a x => φ i (f a x),
    fun a x y e => congrArg (φ i) (hf a x y e), hi⟩
lemma transfer [Fintype X] [Finite Y] {T : X → A} {U : Y → A} {f : X × Y → A}
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    ∀ᶠ i in l, ∀ y, φ i (U y) = ∑ x, φ i (T x) * φ i (f (x, y)) := by
  rw [eventually_all]
  intro y
  filter_upwards [m.sum Finset.univ (fun x => T x * f (x, y)),
    eventually_all.mpr fun x => m.mul (T x) (f (x, y))] with i h₁ h₂
  simp only [h, h₁, h₂]
end Model
def Tracks (l : Filter I) (φ : ∀ i, A → F i)
    (w : ∀ i, AbsoluteValue (F i) ℝ) (v : AbsoluteValue A ℝ) : Prop :=
  ∀ x, ∀ᶠ i in l, w i (φ i x) = v x
variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}
lemma Tracks.all (h : Tracks l φ w v) [Finite X] (T : X → A) :
    ∀ᶠ i in l, ∀ x, w i (φ i (T x)) = v (T x) :=
  eventually_all.mpr fun x => h (T x)
namespace Model
lemma tracks_triv (m : Model l φ) :
    Tracks l φ (fun _ => trivAV _) (trivAV A) := by
  intro x
  filter_upwards [m.eq_zero x] with i h
  rw [trivAV_apply, trivAV_apply]
  classical
  exact if_congr h rfl rfl
lemma track_of_stable [l.NeBot] (m : Model l φ)
    (h : ∀ x, ∃ a, ∀ᶠ i in l, w i (φ i x) = a) :
    ∃ v, Tracks l φ w v := by
  choose f hf using h
  refine ⟨⟨⟨f, ?_⟩, ?_, ?_, ?_⟩, hf⟩
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x*y)).and (m.mul x y)))).exists
    rw [← hxy, ← hx, ← hy, e, map_mul]
  · intro x
    obtain ⟨i, hi⟩ := (hf x).exists
    change 0 ≤ f x
    rw [← hi]
    exact (w i).nonneg _
  · intro x
    obtain ⟨i, hi, e⟩ := ((hf x).and (m.eq_zero x)).exists
    change f x = 0 ↔ _
    rw [← hi, (w i).eq_zero, e]
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x+y)).and (m.add x y)))).exists
    change f (x + y) ≤ f x + f y
    rw [← hxy, ← hx, ← hy, e]
    exact (w i).add_le _ _
def flexPrice [l.NeBot] (m : Model l φ) (tr : Tracks l φ w v)
    (P : ∀ i, FlexPrice S (w i))
    (p : ∀ {X : Type} [Finite X], Layout S X → (X → A) → WithBot ℝ)
    (hp : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
      Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (p L T))) :
    FlexPrice S v where
  val := p
  ultra x y := by
    obtain ⟨i, hx, hy, hxy, e⟩ := ((tr x).and ((tr y).and ((tr (x+y)).and (m.add x y)))).exists
    rw [← hxy, ← hx, ← hy, e]
    exact (P i).ultra _ _
  val_eq_bot := by
    intro X _ L T
    constructor
    · intro hb
      funext x
      have h : logBot (v (T x)) ≤ p L T := by
        refine ge_of_tendsto (hp L T) ?_
        filter_upwards [tr (T x)] with i hi
        rw [← hi]
        exact (P i).entry_le_val L (φ i ∘ T) x
      simpa [hb, logBot] using h
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
        (m.comp_zero.mono fun i hi => (P i).val_eq_bot.mpr hi)
  val_tmul := by
    intro X Y _ _ L M T U
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
    filter_upwards [eventually_all.mpr fun z : X × Y => m.mul (T z.1) (U z.2)] with i hi
    have he : φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U) := funext hi
    rw [he, (P i).val_tmul]
  val_smul L c T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).const_add _) ?_
    filter_upwards [tr c, eventually_all.mpr fun x => m.mul c (T x)] with i hi h
    have he : φ i ∘ (c • T) = φ i c • (φ i ∘ T) := funext h
    rw [he, (P i).val_smul, hi]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    refine le_of_tendsto_of_tendsto (hp M U) (hp L T) ?_
    filter_upwards [m.pure hf, tr.all f, m.transfer h] with i hi htr h'
    exact (P i).mono_kernel hi (fun z => (htr z).le.trans (hv z)) h'
end Model
def Converges (l : Filter I) (φ : ∀ i, A → F i)
    (P : ∀ i, FlexPrice S (w i)) (Q : FlexPrice S v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
    Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (Q.val L T))
lemma Converges.real {P : ∀ i, FlexPrice S (w i)} {Q : FlexPrice S v}
    (h : Converges l φ P Q) (m : Model l φ)
    [Finite X] (L : Layout S X) (T : X → A) :
    Tendsto (fun i => (P i).real L (φ i ∘ T)) l (𝓝 (Q.real L T)) := by
  rcases eq_or_ne T 0 with rfl | hn
  · refine tendsto_const_nhds.congr' ((m.comp_zero (X := X)).mono fun i hi => ?_)
    simp [hi]
  rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ← Q.val_eq_real _ hn]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine (h L T).congr' ((m.eq_zero (T x)).mono fun i hi => (P i).val_eq_real _ ?_)
  exact Function.ne_iff.mpr ⟨x, hi.not.mpr hx⟩
namespace Model
theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (tr : Tracks u φ w v) (P : ∀ i, Price W (w i)) :
    ∃ Q : Price W v, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  let p {X : Type} [Finite X] (L : Layout S X) (T : X → A) :=
    limUnder u fun i => (P i).val L (φ i ∘ T)
  have hp {X : Type} [Finite X] (L : Layout S X) (T : X → A) :
      Tendsto (fun i => (P i).val L (φ i ∘ T)) u (𝓝 (p L T)) := by
    apply tendsto_nhds_limUnder
    let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨b, hb⟩ := (Set.finite_range (fun x => logBot (v (T x)))).bddAbove
    let B := b + ↑(W s * Real.log (Nat.card X))
    let g i := (P i).val L (φ i ∘ T)
    have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ B := by
      filter_upwards [tr.all T] with i hi
      exact ⟨bot_le, (P i).val_le_of_entry_le hs hL (fun x =>
        hb ⟨x, congrArg logBot (hi x).symm⟩)⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g)
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  obtain ⟨i₀, _⟩ := (u : Filter I).eventually_true.exists
  refine ⟨{
    toFlexPrice := m.flexPrice tr (fun i => (P i).toFlexPrice) p hp
    width_nonneg := (P i₀).width_nonneg
    width_singleton := (P i₀).width_singleton
    direct := ?_
  }, hp⟩
  intro X J _ _ s L T hs hL hT
  have hc := continuous_soft (I := J) ((P i₀).width_nonneg _ hs)
  refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑ j, T j))
    ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hp L (T j))) ?_
  filter_upwards [m.zero, eventually_all.mpr fun x => m.sum Finset.univ (fun j => T j x)]
    with i hi hsum
  have he : φ i ∘ (∑ j, T j) = ∑ j, φ i ∘ T j := funext fun x => by simp [hsum]
  rw [he]
  exact (P i).direct hs hL (fun a ha j k x y h hx hy =>
    hT a ha j k x y h (fun e => hx (by simp [e, hi])) (fun e => hy (by simp [e, hi])))
theorem cold_limit {u : Ultrafilter I} (m : Model u φ) (P : ∀ i, ColdPrice (F i)) :
    ∃ Q : ColdPrice A, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  obtain ⟨Q, hQ⟩ := m.price_limit m.tracks_triv fun i => (P i).toPrice
  refine ⟨⟨Q, ?_⟩, hQ⟩
  intro X _ L T a ha
  exact tendsto_nhds_unique_of_eventuallyEq (hQ _ T)
    (((continuous_scaleBot ha).tendsto _).comp (hQ L T))
    (.of_forall fun i => (P i).hom _ _ ha)
end Model
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith NumberField
variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]
namespace Price
private def logArch (T : X → K) : Place K → ℝ
  | .inf v => Real.log (archEu v T)
  | .fin _ => 0
private lemma finite_arch (T : X → K) : Function.HasFiniteSupport (logArch T) :=
  (Set.finite_range Place.inf).subset (by
    rintro (_ | _) h
    · exact ⟨_, rfl⟩
    · exact (h rfl).elim)
private lemma arch_eq (T : X → K) :
    arch T = ∑ᶠ v, v.weight * logArch T v := by
  have hf : Function.HasFiniteSupport (fun v => v.weight * logArch T v) :=
    (finite_arch T).mul_right Place.weight
  rw [Place.finsum_split hf]
  simp [logArch, arch]
lemma arch_map (i : K →+* F) (T : X → K) : arch (i ∘ T) = arch T := by
  rw [arch_eq, arch_eq, ← Place.weighted_comap i (finite_arch T)]
  exact finsum_congr fun w => by cases w <;> rfl
end Price
namespace ColdPrice
variable [Finite X] {A : Type} [Field A]
private lemma weight_above (i : K →+* F) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl
theorem ProductFormulaAt.from_subfield {H : ColdPrice A} {j : F →+* A}
    (h : H.ProductFormulaAt j) (i : K →+* F) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
    ∃ P : s → (Σ w, Sample H j t w),
      (∀ v : s, ∀ x : K, (P v).2.av (j (i x)) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (j ∘ i ∘ T) - H.real L (j ∘ i ∘ T))) + t * Price.arch T := by
  have hinj : Function.Injective
      (fun k : (Σ v : s, FinPlace.Above i v) => k.2.val) := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, e])
    subst v'
    cases Subtype.ext e
    rfl
  have hn' : i ∘ T ≠ 0 := by simpa [funext_iff] using hn
  have hi' : ∀ x, IsIntegral ℤ ((i ∘ T) x) := fun x =>
    (hi x).map_of_comp_eq (.id ℤ) i (Subsingleton.elim ..)
  obtain ⟨P, hP⟩ := h.query L hn' hi' hinj ht
  rw [Price.arch_map, Fintype.sum_sigma] at hP
  choose w hw using fun v : s => Finite.exists_max (fun w =>
    (P ⟨v, w⟩).price.real L (j ∘ i ∘ T))
  refine ⟨fun v => ⟨_, P ⟨v, w v⟩⟩, fun v x => ?_, ?_⟩
  · refine ((P ⟨v, w v⟩).av_map _).trans ?_
    change (w v).val.abv (i x) ^ t = _
    rw [← FinPlace.abv_comap, (w v).property]
  · refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
    rw [← weight_above i v, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le
end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
open OAI.NumberTheory.Transcendence Tensor Arith Filter Topology IntermediateField
variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
namespace Tower
variable {I : Type} {F : I → Type} [∀ i, Field (F i)]
def Grows (u : Ultrafilter I) (φ : ∀ i, A → F i) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (j : K →+* A),
    ∀ᶠ i in u, ∃ e : K →+* F i, φ i ∘ j = e
variable {u : Ultrafilter I} {φ : ∀ i, A → F i}
lemma in_number_field (x y : A) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* A) (a b : K),
      x = j a ∧ y = j b := by
  let K := adjoin ℚ ({x, y} : Set A)
  have : FiniteDimensional ℚ K :=
    finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  exact ⟨K, inferInstance, .mk, K.val.toRingHom,
    ⟨x, subset_adjoin _ _ (by simp)⟩, ⟨y, subset_adjoin _ _ (by simp)⟩, rfl, rfl⟩
lemma Grows.model (g : Grows u φ) : Model u φ := by
  have aux (x y : A) : ∀ᶠ i in u,
      φ i 0 = 0 ∧ φ i 1 = 1 ∧
      φ i (x+y) = φ i x + φ i y ∧ φ i (x*y) = φ i x * φ i y := by
    obtain ⟨K, _, _, j, a, b, rfl, rfl⟩ := in_number_field x y
    filter_upwards [g j] with i ⟨e, h⟩
    have h' (z : K) : φ i (j z) = e z := congrFun h z
    rw [← map_zero j, ← map_one j, ← map_add j, ← map_mul j]
    simp only [h']
    simp
  exact ⟨(aux 0 0).mono fun _ => And.left,
    (aux 0 0).mono fun _ h => h.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.1,
    fun x y => (aux x y).mono fun _ h => h.2.2.2⟩
variable {K : Type} [Field K] [NumberField K]
lemma finite_range (x : K) :
    (Set.range (fun v : Place K => v.abv x)).Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (Set.finite_singleton 0).subset (by rintro _ ⟨v, rfl⟩; simp)
  have hs := eventually_cofinite.mp (Place.eventually_one hx)
  apply ((hs.image (fun v => v.abv x)).insert 1).subset
  rintro _ ⟨v, rfl⟩
  exact (eq_or_ne (v.abv x) 1).imp id (fun h => ⟨v, h, rfl⟩)
variable [∀ i, NumberField (F i)]
lemma Grows.stable (g : Grows u φ) (w : ∀ i, FinPlace (F i)) (x : A) :
    ∃ b, ∀ᶠ i in u, (w i).abv (φ i x) = b := by
  obtain ⟨E, _, _, j, a, _, rfl, _⟩ := in_number_field x 0
  let s := Set.range (fun v : Place E => v.abv a)
  have : Finite s := (finite_range a).to_subtype
  have h : ∀ᶠ i in u, ∃ b : s, (w i).abv (φ i (j a)) = b := by
    filter_upwards [g j] with i ⟨e, h⟩
    rw [show φ i (j a) = e a from congrFun h a, ← FinPlace.abv_comap]
    exact ⟨⟨_, Place.fin _, rfl⟩, rfl⟩
  obtain ⟨b, hb⟩ := frequently_exists.mp h.frequently
  exact ⟨b, Ultrafilter.frequently_iff_eventually.mp hb⟩
abbrev Local (p : ColdPrice K) (t : ℝ) :=
  Σ w, p.Sample (.id K) t w
lemma local_nonempty (p : ColdPrice K) (hp : p.ProductFormulaAt (.id K)) {t : ℝ} (ht : 0 < t) :
    Nonempty (Local p t) := by
  obtain ⟨w, h⟩ := Place.base_surjective (K := K) (some ⟨2, Nat.prime_two⟩)
  cases w with
  | inf => cases h
  | fin w => exact ⟨⟨w, (hp.sample_nonempty ht w).some⟩⟩
variable {p : ∀ i, ColdPrice (F i)} {H : ColdPrice A} {j : K →+* A} {t : ℝ}
lemma Grows.sample (g : Grows u φ)
    (hH : Converges u φ (fun i => (p i).toFlexPrice) H.toFlexPrice)
    (P : ∀ i, Local (p i) t) {v : FinPlace K}
    (hv : ∀ᶠ i in u, ∀ x : K, (P i).2.av (φ i (j x)) = v.abv x ^ t) :
    ∃ Q : H.Sample j t v,
      Converges u φ (fun i => (P i).2.price.toFlexPrice) Q.price.toFlexPrice := by
  obtain ⟨av, tr⟩ : ∃ av, Tracks u φ (fun i => (P i).2.av) av := by
    apply g.model.track_of_stable
    intro x
    obtain ⟨b, hb⟩ := g.stable (fun i => (P i).1) x
    refine ⟨b ^ t, hb.mono fun i hi => ?_⟩
    exact ((P i).2.av_map _).trans (congrArg (· ^ t) hi)
  obtain ⟨Q, hQ⟩ := g.model.price_limit tr fun i => (P i).2.price
  refine ⟨⟨av, Q, ?_, ?_⟩, hQ⟩
  · intro x
    obtain ⟨i, hi, h⟩ := (hv.and (tr (j x))).exists
    exact h.symm.trans (hi x)
  · intro X _ L T h
    refine le_of_tendsto_of_tendsto (hQ L T) (hH L T) ?_
    filter_upwards [tr.all T] with i hi
    exact (P i).2.upper L fun x => (hi x).le.trans (h x)
lemma Grows.pf (g : Grows u φ)
    (h : ∀ i, ∃ q : ColdPrice (F i), q.ProductFormulaAt (.id _)) :
    ∃ q : ColdPrice A, q.ProductFormula := by
  choose p hp using h
  obtain ⟨H, hH⟩ := g.model.cold_limit p
  refine ⟨H, ?_⟩
  intro K _ _ j X _ L T hn hi s t ht
  have stage : ∀ᶠ i in u, ∃ P : s → Local (p i) t,
      (∀ v : s, ∀ x, (P v).2.av ((φ i ∘ j) x) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (φ i ∘ j ∘ T) - (p i).real L (φ i ∘ j ∘ T))) + t * arch T := by
    filter_upwards [g j] with i ⟨e, he⟩
    rw [← Function.comp_assoc, he]
    exact ColdPrice.ProductFormulaAt.from_subfield (hp i) e L hn hi s ht
  obtain ⟨B, hB, h⟩ := eventually_iff_exists_mem.mp stage
  have : ∀ i, Nonempty (Local (p i) t) := fun i => local_nonempty (p i) (hp i) ht
  choose! P hP using h
  choose Q hQ using fun v : s =>
    g.sample hH (fun i => P i v) (v := v.val) (j := j)
      (mem_of_superset hB fun i hi => (hP i hi).1 v)
  exact ⟨Q, ge_of_tendsto ((tendsto_finsetSum _ fun v _ =>
    ((Converges.real (hQ v) g.model L _).sub (hH.real g.model L _)).const_mul _).add_const _)
    (mem_of_superset hB fun i hi => (hP i hi).2)⟩
end Tower
namespace Tower
open scoped Classical
structure Stage where
  field : IntermediateField ℚ ℂ
  [fd : FiniteDimensional ℚ field]
  mem : Complex.I ∈ field
local instance _inst_stage_fd (s : Stage) : FiniteDimensional ℚ s.field := s.fd
instance : Nonempty Stage := by
  have hI : IsIntegral ℚ Complex.I := ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 two_ne_zero, by simp⟩
  have := adjoin.finiteDimensional hI
  exact ⟨⟨ℚ⟮Complex.I⟯, mem_adjoin_simple_self _ _⟩⟩
instance : Preorder Stage := Preorder.lift Stage.field
def Stage.enlarge (s : Stage) (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] : Stage :=
  ⟨s.field ⊔ E, (le_sup_left : s.field ≤ s.field ⊔ E) s.mem⟩
instance : IsDirectedOrder Stage :=
  ⟨fun s t => ⟨s.enlarge t.field,
    (le_sup_left : s.field ≤ s.field ⊔ t.field),
    (le_sup_right : t.field ≤ s.field ⊔ t.field)⟩⟩
def project (σ : A →+* ℂ) (s : Stage) (x : A) : s.field.toSubfield :=
  if h : σ x ∈ s.field then ⟨σ x, h⟩ else 0
omit [CharZero A] [Algebra.IsAlgebraic ℚ A] in
lemma grows_project (σ : A →+* ℂ) : Grows (Ultrafilter.of atTop) (project σ) := by
  intro K _ _ j
  let f := (σ.comp j).toRatAlgHom
  have := f.equivFieldRange.toLinearEquiv.finiteDimensional
  let s₀ := (Classical.arbitrary Stage).enlarge f.fieldRange
  filter_upwards [(eventually_ge_atTop s₀).filter_mono (Ultrafilter.of_le _)] with s hs
  have hr : f.fieldRange ≤ s₀.field := le_sup_right
  have h (x : K) : σ (j x) ∈ s.field :=
    (hr.trans hs) (show f x ∈ f.fieldRange from ⟨x, rfl⟩)
  exact ⟨(σ.comp j).codRestrict _ h, funext fun x => dif_pos (h x)⟩
instance (s : Stage) : NumberField s.field.toSubfield :=
  @NumberField.mk _ _ _ s.fd
end Tower
open Tower
theorem LocalProductFormula.global (h : LocalProductFormula) : ∃ H : ColdPrice A, H.ProductFormula := by
  let σ : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  exact Grows.pf (grows_project σ.toRingHom) fun s => h _ s.mem
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.FlexTopology ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology
variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
def pointwise (P : FlexPrice S v) (T : Raw K S) : WithBot ℝ := P.val T.lay T.val
instance : TopologicalSpace (FlexPrice S v) :=
  .induced pointwise inferInstance
lemma isEmbedding_pointwise : IsEmbedding (pointwise (S := S) (v := v)) :=
  ⟨⟨rfl⟩, by
    rintro ⟨f, _⟩ ⟨g, _⟩ h
    suffices @f = @g by cases this; rfl
    funext X _ L T
    exact congrFun h (.of L T)⟩
instance : T2Space (FlexPrice S v) :=
  isEmbedding_pointwise.t2Space
lemma continuous_val [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.val L T) :=
  (continuous_apply (.of L T)).comp isEmbedding_pointwise.continuous
lemma continuous_of_val {Y : Type*} [TopologicalSpace Y] {p : Y → FlexPrice S v}
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) T, Continuous fun y => (p y).val L T) :
    Continuous p :=
  isEmbedding_pointwise.continuous_iff.2 (continuous_pi fun _ => h _ _)
lemma continuous_real [Finite X] (L : Layout S X) (T : X → K) :
    Continuous (fun P : FlexPrice S v => P.real L T) := by
  by_cases h : T = 0
  · exact continuous_const.congr (f := fun _ => (⊥ : WithBot ℝ).unbotD 0)
      (fun P => congrArg (WithBot.unbotD 0) (P.val_eq_bot.2 h).symm)
  exact (WithBot.continuousOn_unbotD 0).comp_continuous
    (continuous_val L T) fun P => mt P.val_eq_bot.1 h
open Filter
lemma isClosedEmbedding_pointwise :
    IsClosedEmbedding (pointwise (S := S) (v := v)) where
  toIsEmbedding := isEmbedding_pointwise
  isClosed_range := by
    refine isClosed_iff_frequently.mpr fun y hy => ?_
    let l := comap (pointwise (v := v)) (𝓝 y)
    have : l.NeBot := comap_neBot_iff_frequently.2 hy
    have t : Tendsto pointwise l (𝓝 y) := tendsto_comap
    have m : Price.Model l (fun _ => @id K) := by constructor <;> simp
    exact ⟨m.flexPrice (w := fun _ => v) (fun _ => .of_forall fun _ => rfl) id
      (fun L T => y (.of L T))
      (fun L T => tendsto_pi_nhds.mp t (.of L T)), rfl⟩
lemma isCompact_of_bddAbove {C : Set (FlexPrice S v)} (hc : IsClosed C)
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → K),
      ∃ z, ∀ p ∈ C, p.val L T ≤ z) :
    IsCompact C := by
  choose hi bdd using fun T : Raw K S => h T.lay T.val
  exact (isClosedEmbedding_pointwise.isCompact_preimage
    (isCompact_univ_pi fun T => isCompact_Icc (a := ⊥) (b := hi T))).of_isClosed_subset hc
      (fun p hp T _ => ⟨bot_le, bdd T p hp⟩)
end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Profile ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter Topology
open scoped Classical
abbrev sh (s : Finset Plane) (I : Type) := Layout.shared (fun x : s => x.val) I
structure Profile where
  ρ {X : Type} (L : Layout Plane X) (T : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (T) : 0 ≤ ρ L T
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {T U} :
    L.Res T M U → ρ M U ≤ ρ L T
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (T) :
    ρ (Layout.pi L) (tpi T) = ∏ i, ρ (L i) (T i)
  weak (s : Finset Plane) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X), L.supp ⊆ s →
    ∀ {I} [Fintype I] [Nonempty I] (T : I → X → ℂ), ∃ i,
      ρ L (∑ i, T i) ≤ ρ L (T i) * 2 ^ (c * bits I)
namespace Profile
variable (v : Profile) {s : Finset Plane}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}
lemma pull {f : Y → X} (hf : M.Local L f) (h : ∀ y, U y = T (f y)) : v.ρ M U ≤ v.ρ L T := by
  rw [funext h]
  exact v.mono (Layout.res_pull _ hf)
lemma equiv (e : Y ≃ X) (hf : M.Local L e) (h : ∀ y, U y = T (e y)) : v.ρ M U = v.ρ L T :=
  le_antisymm (v.pull hf h) (v.pull hf.symm (fun x => by rw [h, e.apply_symm_apply]))
lemma mul (L : Layout Plane X) (M : Layout Plane Y) (T U) :
    v.ρ (L.prod M) (tmul T U) = v.ρ L T * v.ρ M U := by
  let A (i : Bool) := cond i X Y
  have fa (i) : Finite (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  have ne (i) : Nonempty (A i) := by cases i <;> simp only [A, cond] <;> infer_instance
  let l (i : Bool) : Layout Plane (A i) := Bool.rec M L i
  let t (i : Bool) : A i → ℂ := Bool.rec U T i
  let e : (∀ i, A i) ≃ X × Y :=
    ⟨fun a => (a true, a false), fun p i => Bool.rec p.2 p.1 i,
      fun _ => funext (by rintro (_|_) <;> rfl), fun _ => rfl⟩
  rw [← v.equiv e (M := Layout.pi l) (U := tpi t), v.prod]
  · rw [Fintype.prod_bool]
  · exact fun _ _ _ h => ⟨h true, h false⟩
  · intro; rw [tpi_apply, Fintype.prod_bool]; rfl
lemma pow (L : Layout Plane X) (T) (n : ℕ) :
    v.ρ (L.pow n) (tpow T n) = v.ρ L T ^ n :=
  (v.prod _ _).trans (by simp)
lemma pure_le (h : M.Pure U) (hne : T ≠ 0) : v.ρ M U ≤ v.ρ L T := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun h => hne (funext h))
  simpa only [← mul_assoc, mul_inv_cancel₀ hx, one_mul] using
    v.mono (Layout.res_pull_mul T (M.local_const L x) ((M.pure_const (T x)⁻¹).mul h))
lemma one_le (L : Layout Plane X) (h : T ≠ 0) : 1 ≤ v.ρ L T := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  exact v.pure_le (((L.pow 0).pure_const 1).congr (fun x => by simp)) h
lemma le_one (h : L.Pure T) : v.ρ L T ≤ 1 := by
  rw [← pow_zero (v.ρ L T), ← v.pow]
  apply v.pure_le h
  intro hz
  simpa using congrFun hz (Classical.arbitrary _)
lemma smul_le (L : Layout Plane X) (T) (c : ℂ) : v.ρ L (c • T) ≤ v.ρ L T := by
  rw [show c • T = fun x => T x * c from funext (fun x => mul_comm ..)]
  exact v.mono (Layout.res_mul T (L.pure_const c))
def log (L : Layout Plane X) (T : X → ℂ) := Real.logb 2 (v.ρ L T)
lemma log_nn (L : Layout Plane X) (T : X → ℂ) : 0 ≤ v.log L T := by
  by_cases h : T = 0
  · simp [log, h, v.zero]
  exact Real.logb_nonneg (by norm_num) (v.one_le L h)
lemma rpow_log (L : Layout Plane X) (h : T ≠ 0) : (2:ℝ) ^ v.log L T = v.ρ L T :=
  Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le (v.one_le L h))
def shPrice (s : Finset Plane) (I : Type) := v.log (sh s I) (shared _ _ ℂ)
def overhead (s : Finset Plane) := v.shPrice s Bool
lemma overhead_nn (s : Finset Plane) : 0 ≤ v.overhead s := v.log_nn ..
lemma shared_ne (J I : Type) [Nonempty I] : shared J I ℂ ≠ 0 := fun h => by
  simpa [shared] using congrFun h (fun _ => Classical.arbitrary I)
lemma sh_pow (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] (n : ℕ) :
    v.shPrice s (Fin n → I) = n * v.shPrice s I := by
  unfold shPrice log
  rw [← Real.logb_pow, ← v.pow]
  refine congrArg _ (v.equiv (Equiv.piComm _) (fun _ _ _ h i j t => congrFun (h j t) i) ?_)
  intro y
  simp [shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl
lemma sh_mono (s : Finset Plane) (h : bits X ≤ bits Y) :
    v.shPrice s X ≤ v.shPrice s Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [bits_le_iff, rpow_bits, Nat.cast_le] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _)))
    (v.pull (f := fun a i => e (a i)) (fun _ _ _ h i t => congrArg e (h i t)) ?_)
  simp [shared]
lemma sh_eq (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.shPrice s I = v.overhead s * bits I := by
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n, hn⟩ := exists_nat_gt (v.overhead s / |v.shPrice s I - v.overhead s * bits I|)
  rw [div_lt_iff₀ hp, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at hn
  let m := ⌊n * bits I⌋₊
  have lo : (m:ℝ) ≤ n * bits I :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))
  have hi : n * bits I ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have h1 : m * v.overhead s ≤ n * v.shPrice s I := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  have h2 : n * v.shPrice s I ≤ ↑(m + 1 : ℕ) * v.overhead s := by
    rw [overhead, ← v.sh_pow, ← v.sh_pow]
    apply v.sh_mono
    simpa [bits_fun]
  push_cast at h2
  apply hn.not_ge
  rw [abs_le]
  constructor <;> linarith only [h1, h2, mul_le_mul_of_nonneg_right lo (v.overhead_nn s),
    mul_le_mul_of_nonneg_right hi (v.overhead_nn s)]
lemma sh_eq_exp (s : Finset Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (sh s I) (shared _ _ ℂ) = 2 ^ (v.overhead s * bits I) := by
  rw [← v.sh_eq]
  exact (v.rpow_log _ (shared_ne _ _)).symm
lemma le_of_slow (I : Type) [Finite I] {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * 2 ^ (c * bits (I → Fin (n + 1)))) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ => y * (2:ℝ) ^ (c * ε)) (𝓝[>] 0)
      (𝓝 (y * (2:ℝ) ^ (c * (0:ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.rpow
      (tendsto_const_nhds.mul nhdsWithin_le_nhds) (.inl (by norm_num)))
  rw [mul_zero, Real.rpow_zero, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
    (eventually_bits_types I (show 0 < ε from hε))).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ((h n).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
  gcongr
  norm_num
variable {I : Type} [Fintype I] {n : ℕ}
abbrev fiber (f : Fin n → I) := {g // wordType g = wordType f}
abbrev word (t : I → X → ℂ) (f : Fin n → I) := tpi (fun j => t (f j))
def weight (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) (f : Fin n → I) :=
  v.ρ (L.pow n) (word t f) * 2 ^ (v.overhead s * bits (fiber f))
omit [Finite X] [Nonempty X] in
lemma pow_words (t : I → X → ℂ) (n : ℕ) :
    tpow (∑ i, t i) n = ∑ f, word t f := by
  funext x
  simp [word, Fintype.prod_sum]
lemma le_of_weight (hL : L.supp ⊆ s) (t : I → X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n (f : Fin n → I), v.weight s L t f ≤ B ^ n) :
    v.ρ L (∑ i, t i) ≤ B := by
  obtain ⟨c, hc, weak⟩ := v.weak s
  refine le_of_slow I hB hc fun n => ?_
  rw [← v.pow, pow_words, ← Fintype.sum_fiberwise wordType]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨a, ha⟩ := weak _ hL' (fun a => ∑ f : {f // wordType f = a}, word t f.val)
  refine ha.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|hne
  · simpa only [Fintype.sum_empty, v.zero] using pow_nonneg hB n
  obtain ⟨⟨f, rfl⟩⟩ := hne
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  refine le_trans ?_ (h n f)
  rw [weight, ← v.sh_eq_exp, ← v.mul]
  apply v.mono
  simpa only [← Finset.sum_apply] using Layout.res_sum_shared s hL' hL'
    (fun g : fiber f => res_of_wordType_eq g.property.symm L t)
lemma sum [Nonempty I] (hL : L.supp ⊆ s) (t : I → X → ℂ) :
    ∃ i, v.ρ L (∑ i, t i) ≤ v.ρ L (t i) * 2 ^ (v.overhead s * bits I) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => v.ρ L (t i))
    Finset.univ_nonempty
  refine ⟨i, v.le_of_weight hL t (mul_nonneg (v.nonneg ..) (by positivity)) (fun n f => ?_)⟩
  rw [weight, mul_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (pow_nonneg (v.nonneg ..) _)
  · refine (v.prod _ _).trans_le ((Finset.prod_le_prod
      (fun _ _ => v.nonneg ..) (fun j _ => hi (f j) (Finset.mem_univ _))).trans_eq ?_)
    simp
  · rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_assoc]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (v.overhead_nn s)
    have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
    have h : bits (fiber f) ≤ bits (Fin n → I) := by
      rw [bits_le_iff, rpow_bits, Nat.cast_le]
      exact Fintype.card_subtype_le _
    simpa [bits_fun, mul_comm] using h
def group (L : Layout Plane X) (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : ℝ :=
  ∑ f : {f // wordType f = a}, v.ρ (L.pow n) (word t f) ^ p
lemma group_nn (t : I → X → ℂ) (p : ℝ) (a : I → Fin (n + 1)) : 0 ≤ v.group L t p a :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
lemma group_eq (t : I → X → ℂ) (f : Fin n → I) (hd : 0 < v.overhead s) :
    v.group L t (v.overhead s)⁻¹ (wordType f) = v.weight s L t f ^ (v.overhead s)⁻¹ := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [weight, Real.mul_rpow (v.nonneg ..) (by positivity),
    mul_comm (v.overhead s), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_rpow_inv (by positivity) hd.ne', rpow_bits, mul_comm, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl (fun g _ => congrArg (· ^ (v.overhead s)⁻¹)
    (le_antisymm (v.mono (res_of_wordType_eq g.property.symm L t))
      (v.mono (res_of_wordType_eq g.property L t))))
lemma pow_sum (t : I → X → ℂ) (p : ℝ) (n : ℕ) :
    (∑ i, v.ρ L (t i) ^ p) ^ n = ∑ a : I → Fin (n + 1), v.group L t p a := by
  unfold group
  rw [Fintype.sum_fiberwise wordType (fun f => v.ρ (L.pow n) (word t f) ^ p)]
  have h (f : Fin n → I) : ∏ j, v.ρ L (t (f j)) ^ p = v.ρ (L.pow n) (word t f) ^ p :=
    (Real.finsetProd_rpow _ _ (fun _ _ => v.nonneg ..) p).trans
      (congrArg (· ^ p) (v.prod _ _).symm)
  rw [Finset.sum_congr rfl (fun f _ => (h f).symm), ← Fintype.prod_sum (fun (_ : Fin n) i => v.ρ L (t i) ^ p)]
  simp
lemma pow_rpow_comm {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (p : ℝ) :
    (x ^ p) ^ n = (x ^ n) ^ p := by
  rw [← Real.rpow_mul_natCast hx, mul_comm, Real.rpow_natCast_mul hx]
lemma sum_le (hL : L.supp ⊆ s) (t : I → X → ℂ) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hh : 0 ≤ ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (v.nonneg ..) _)
  rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (v.nonneg ..) _) hh hd,
    Real.rpow_inv_rpow (v.nonneg ..) hd.ne']
  refine v.le_of_weight hL t (by positivity) (fun n f => ?_)
  have hw : 0 ≤ v.weight s L t f := mul_nonneg (v.nonneg ..) (by positivity)
  rw [pow_rpow_comm hh, ← Real.rpow_inv_rpow hw hd.ne', ← v.group_eq _ f hd, v.pow_sum]
  exact Real.rpow_le_rpow (v.group_nn ..) (Finset.single_le_sum
    (fun a _ => v.group_nn (L := L) t (v.overhead s)⁻¹ a) (Finset.mem_univ _)) hd.le
def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j
omit [Nonempty X] [Finite Y] [Nonempty Y] in
lemma Block.extract {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s)
    {J : Type} (e : J → I) (he : Function.Injective e) (h : ∀ j, L.Res (t (e j)) M U) :
    L.Res (∑ i, t i) (M.prod (sh s J)) (tmul U (shared _ _ ℂ)) := by
  let := Fintype.ofFinite X
  simp only [Layout.res_iff] at h ⊢
  choose F hF hU using h
  choose g hg hprod using fun j => (hF j).factor_nonempty s hs
    ((L.supp_prod M).trans (Set.union_subset hL hM))
  let P (a : s) (x : X) (j : J) := ∃ z, L.rel a x z ∧ t (e j) z ≠ 0
  let k (a : s) (p : X × Y × (s → J)) :=
    if P a p.1 (p.2.2 a) then g (p.2.2 a) a (p.1, p.2.1) else 0
  refine ⟨fun p => ∏ a, k a p, Layout.pure_prod (fun a _ => Layout.At.pure (s := a.val) ?_), ?_⟩
  · intro p q r
    dsimp only [k]
    rw [r.2.2 a rfl]
    exact if_congr (exists_congr (fun z => and_congr_left (fun _ =>
      ⟨L.trans (L.symm r.1), L.trans r.1⟩))) (hg _ _ _ _ ⟨r.1, r.2.1⟩) rfl
  rintro ⟨y, f⟩
  let b : s := ⟨hs.choose, hs.choose_spec⟩
  rw [tmul_apply, hU (f b) y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have zero (i) (a : s) (hi : i ≠ e (f a)) : t i x * ∏ c, k c (x, y, f) = 0 := by
    refine mul_eq_zero.mpr (or_iff_not_imp_left.mpr fun hx => ?_)
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    refine if_neg ?_
    rintro ⟨z, r, hz⟩
    exact hi (ht _ a.property _ _ _ _ r hx hz)
  rw [Finset.sum_apply, Finset.sum_mul, Finset.sum_eq_single (e (f b))
    (fun i _ hi => zero i b hi) (by simp)]
  unfold shared
  split
  · rename_i hf
    rw [mul_one]
    by_cases hx : t (e (f b)) x = 0
    · simp [hx]
    rw [hprod, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    dsimp only [k]
    have heq : f a = f b := hf a b
    rw [if_pos (show P a x (f a) from heq.symm ▸ (show P a x (f b) from ⟨x, L.refl _ _, hx⟩)), heq]
  · rename_i hf
    obtain ⟨a, ha⟩ : ∃ a, f b ≠ f a := not_forall.mp (fun h => hf (fun i j => (h i).symm.trans (h j)))
    rw [mul_zero, zero _ a (he.ne ha)]
lemma weight_le {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (f : Fin n → I) :
    v.weight s L t f ≤ v.ρ L (∑ i, t i) ^ n := by
  have : Nonempty (fiber f) := ⟨⟨f, rfl⟩⟩
  rw [← v.pow, pow_words, weight, ← v.sh_eq_exp, ← v.mul]
  have hL' := (L.supp_pow n).trans hL
  refine v.mono (Block.extract ?_ hs hL' hL' Subtype.val Subtype.val_injective
    (fun g => res_of_wordType_eq g.property L t))
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => ht a ha _ _ _ _ (r k) (hx k) (hy k))
lemma direct {t : I → X → ℂ} (ht : Block s L t) (hs : s.Nonempty)
    (hL : L.supp ⊆ s) (hd : 0 < v.overhead s) :
    v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ = ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  have hy : 0 ≤ v.ρ L (∑ i, t i) ^ (v.overhead s)⁻¹ :=
    Real.rpow_nonneg (v.nonneg ..) _
  refine le_antisymm (v.sum_le hL t hd) (le_of_slow I hy zero_le_one (fun n => ?_))
  rw [v.pow_sum, one_mul, rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun a _ => ?_)
  rcases isEmpty_or_nonempty {f // wordType f = a} with he|⟨⟨f, rfl⟩⟩
  · rw [group, Fintype.sum_empty]
    positivity
  rw [v.group_eq _ _ hd, pow_rpow_comm (v.nonneg ..)]
  exact Real.rpow_le_rpow (mul_nonneg (v.nonneg ..) (by positivity)) (v.weight_le ht hs hL f)
    (by positivity)
end Profile
lemma sh_supp (s : Finset Plane) (I : Type) : (sh s I).supp ⊆ s :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr i.property))
section
variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}
def Push {X Y : Type} [Fintype X] [Fintype Y]
    (L : Layout Plane X) (T : X → K) (M : Layout Plane Y) (U : Y → K) : Prop :=
  ∃ f, L.Local M f ∧ ∀ g : Y → K, ∑ x, T x * g (f x) = ∑ y, U y * g y
namespace Push
variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}
lemma formula (h : Push L T M U) [DecidableEq Y] :
    ∃ f, L.Local M f ∧ ∀ y, U y = ∑ x, T x * (if f x = y then 1 else 0) := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, hf, fun y => by simpa using (e (fun z => if z = y then 1 else 0)).symm⟩
lemma res (h : Push L T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h.formula
  rw [Layout.res_iff]
  exact ⟨_, Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M), e⟩
lemma sh_drop (h : t ⊆ s) (ht : t.Nonempty) :
    Push (sh s I) (shared _ _ K) (sh t I) (shared _ _ K) := by
  have := ht.to_subtype
  have := (ht.mono h).to_subtype
  refine ⟨fun x i => x ⟨_, h i.property⟩, fun _ _ _ r i e => r _ e, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (fun i => x ⟨_, h i.property⟩)), Layout.sum_shared_mul]
lemma wire_mul (g : I × I → K) : ∑ x, wire I K x * g x = ∑ i, g (i, i) := by
  simp [Fintype.sum_prod_type, wire]
lemma sh_wire (ha : a ∈ s) (hb : b ∈ s) :
    Push (sh s I) (shared _ _ K) (Layout.wire a b I) (wire I K) := by
  have : Nonempty (↥s) := ⟨⟨a, ha⟩⟩
  refine ⟨fun x => (x ⟨_, ha⟩, x ⟨_, hb⟩), fun _ _ _ r => ⟨r ⟨_, ha⟩, r ⟨_, hb⟩⟩, fun g => ?_⟩
  rw [Layout.sum_shared_mul (fun x : s → I => g (x ⟨_, ha⟩, x ⟨_, hb⟩)), wire_mul]
lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split
    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp
end Push
end
namespace Profile
variable (v : Profile) {s t : Finset Plane}
lemma overhead_subsingleton (hs : s.card ≤ 1) : v.overhead s = 0 := by
  have : Subsingleton (↥s) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
  have hp : (sh s Bool).Pure (shared _ _ ℂ) :=
    ((sh s Bool).pure_const 1).congr (fun x => (if_pos
      (show ∀ i j, x i = x j from fun i j => congrArg x (Subsingleton.elim _ _))).symm)
  unfold overhead shPrice log
  rw [le_antisymm (v.le_one hp) (v.one_le _ (shared_ne _ _)), Real.logb_one]
lemma overhead_mono (h : s ⊆ t) : v.overhead s ≤ v.overhead t := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    exact v.overhead_nn _
  exact Real.logb_le_logb_of_le (by norm_num)
    (zero_lt_one.trans_le (v.one_le _ (shared_ne _ _))) (v.mono (Push.sh_drop h hs).res)
lemma wire_eq (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    v.ρ (Layout.wire a b I) (wire I ℂ) = 2 ^ (v.overhead {a, b} * bits I) := by
  let := Fintype.ofFinite I
  rw [← v.sh_eq_exp]
  exact le_antisymm (v.mono (Push.sh_wire (by simp) (by simp)).res) (v.mono (Push.wire_sh _ _).res)
def Good : Prop := ∀ a b, v.overhead {a, b} ≤ dist a b
def Tight : Prop := ∀ a b, v.overhead {a, b} = dist a b
lemma bound_sum {X I : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
    (hL : L.supp ⊆ s) [Fintype I] {T : I → X → ℂ} {p : ℝ} (h : ∀ i, v.ρ L (T i) ≤ 2 ^ p) :
    v.ρ L (∑ i, T i) ≤ 2 ^ (p + v.overhead s * bits I) := by
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
  obtain ⟨i, hi⟩ := v.sum hL T
  exact hi.trans (mul_le_mul_of_nonneg_right (h i) (by positivity))
variable {v} {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X} {T : X → ℂ} {p : ℝ}
lemma Tight.good (h : v.Tight) : v.Good := fun a b => (h a b).le
lemma Good.supply (hv : v.Good) (h : Supply L T p) : v.ρ L T ≤ 2 ^ p := by
  obtain ⟨W, hc, hr⟩ := h
  refine (v.mono hr).trans (le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc))
  rw [Wires.layout, Wires.tensor, Wires.cost, v.prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  refine Finset.prod_le_prod (fun _ _ => v.nonneg ..) fun i _ => ?_
  rw [v.wire_eq]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (hv _ _) (bits_nonneg _))
lemma le_exp_of_forall {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ 2 ^ (p+ε)) : x ≤ 2 ^ p := by
  rcases le_or_gt x 0 with hx|hx
  · exact hx.trans (by positivity)
  simp only [← Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hx] at h ⊢
  exact le_of_forall_pos_le_add h
lemma Good.tp (hv : v.Good) (h : TP L T p) : v.ρ L T ≤ 2 ^ p := by
  let s := L.finite_supp.toFinset
  have sub : L.supp ⊆ s := by simp [s]
  have hnn := v.overhead_nn s
  refine le_exp_of_forall fun ε hε => ?_
  obtain ⟨n, hn, I, _, U, hc, hU, he⟩ := ((eventually_gt_atTop 0).and
    (h (ε / (1 + v.overhead s)) (by positivity))).exists
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← v.pow, he]
  rcases isEmpty_or_nonempty I with he|hne
  · rw [Fintype.sum_empty, v.zero]
    positivity
  refine (v.bound_sum ((L.supp_pow n).trans sub) (fun i => hv.supply (hU i))).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ((add_le_add_right
    (mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr hc) hnn) _).trans_eq ?_)
  field_simp
  ring
open SensorTwo
lemma Tight.pos (hv : v.Tight) (hs : 2 ≤ s.card) : 0 < v.overhead s := by
  obtain ⟨a, ha, b, hb, h⟩ := Finset.one_lt_card.mp hs
  have h' : ({a, b} : Finset Plane) ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  exact (show 0 < v.overhead {a, b} from (hv _ _).symm ▸ dist_pos.mpr h).trans_le
    (v.overhead_mono h')
lemma directSum (hs : s.Nonempty) (hL : L.supp ⊆ s) (hd : 0 < v.overhead s)
    {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ) :
    v.ρ (L.prod (sh s I)) (blockTensor s t) ^ (v.overhead s)⁻¹ =
      ∑ i, v.ρ L (t i) ^ (v.overhead s)⁻¹ := by
  let d (i : I) (z : s → I) := if z = (fun _ => i) then (1:ℂ) else 0
  have he : blockTensor s t = ∑ i, tmul (t i) (d i) := by funext; simp [blockTensor, d]
  have hb : Block s (L.prod (sh s I)) (fun i => tmul (t i) (d i)) := by
    intro a ha i j x y r hx hy
    simp [d] at hx hy
    have hr := r.2 ⟨a, ha⟩ rfl
    rwa [hx.1, hy.1] at hr
  rw [he, v.direct hb hs ((L.supp_prod _).trans
    (Set.union_subset hL (sh_supp _ _))) hd]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (sh s I).Pure (d i) :=
    Layout.pure_eq (Layout.local_id _) (Layout.local_const _ _ (fun _ => i))
  have hn : d i ≠ 0 := fun h => by simpa [d] using congrFun h (fun _ => i)
  rw [v.mul, le_antisymm (v.le_one hp) (v.one_le _ hn), mul_one]
def Tight.test (hv : v.Tight) : FlatTest where
  ρ := v.ρ
  nonneg := v.nonneg
  zero := v.zero
  mono := v.mono
  prod := v.prod
  directSum _ hs := ⟨_, hv.pos hs, fun _ hL =>
    directSum (Finset.card_pos.mp (by omega)) hL (hv.pos hs)⟩
  bit a b := by rw [v.wire_eq, hv, bits_bool, mul_one]
omit [Nonempty X] in
lemma block_res {I : Type} [Fintype I] (t : I → X → ℂ) :
    (L.prod (sh s I)).Res (blockTensor s t) L (∑ i, t i) := by
  have eq : ∑ i, t i = fun x => ∑ y, blockTensor s t (x, y) := by
    funext
    unfold blockTensor
    rw [Finset.sum_comm]
    simp
  rw [eq]
  exact Layout.res_contract ..
def ofTest (w : FlatTest) : Profile where
  ρ := w.ρ
  nonneg := w.nonneg
  zero := w.zero
  mono := w.mono
  prod := w.prod
  weak s := by
    obtain ⟨a, b, h⟩ := exists_pair_ne Plane
    let s' := insert a (insert b s)
    obtain ⟨c, hc, he⟩ := w.directSum s' (Finset.one_lt_card.mpr
      ⟨a, by simp [s'], b, by simp [s'], h⟩)
    refine ⟨c, hc.le, ?_⟩
    intro X _ _ L hL I _ _ T
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => w.ρ L (T i)) Finset.univ_nonempty
    refine ⟨i, (w.mono (block_res (s := s') T)).trans ?_⟩
    have sub : L.supp ⊆ s' := fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hL hx))
    unfold sh
    rw [← Real.rpow_le_rpow_iff (w.nonneg ..) (mul_nonneg (w.nonneg ..) (by positivity))
        (inv_pos.mpr hc), he L sub,
      Real.mul_rpow (w.nonneg ..) (by positivity), mul_comm c,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_rpow_inv (by positivity) hc.ne',
      rpow_bits, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun j hj => Real.rpow_le_rpow (w.nonneg ..) (hi j hj) (by positivity))
lemma tight_ofTest (w : FlatTest) : (ofTest w).Tight := by
  intro a b
  have h := (ofTest w).wire_eq a b Bool
  rw [bits_bool, mul_one] at h
  exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective (h.symm.trans (w.bit ..))
omit [Finite X] [Nonempty X] in
lemma ftp_iff : FTP L T p ↔ ∀ v : Profile, v.Tight → v.ρ L T ≤ 2 ^ p :=
  ⟨fun h _ hv => h hv.test, fun h w => h _ (tight_ofTest w)⟩
end Profile
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Direct ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence.Tensor
variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice S v)
def Crude (s : Finset S) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
      L.supp ⊆ s →
      ∀ (T : I → X → K) {b : WithBot ℝ}, (∀ i, p.val L (T i) ≤ b) →
        p.val L (∑ i, T i) ≤ b + ↑(c * Real.log (Fintype.card I))
def Fold (s : Finset S) (w : ℝ) : Prop :=
  ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
    L.supp ⊆ s →
    ∀ T : I → X → K, p.val L (∑ i, T i) ≤ soft w (fun i => p.val L (T i))
lemma Fold.crude {p : FlexPrice S v} {s : Finset S} {w : ℝ}
    (h : p.Fold s w) (hw : 0 ≤ w) : p.Crude s :=
  ⟨w, hw, fun hL T _ hub => (h hL T).trans (soft_le_add_log_card hw hub)⟩
variable {s : Finset S} {w : ℝ} {X I : Type} [Finite X] [Fintype I]
  {n : ℕ}
private lemma expBot_nsmul (x) (n : ℕ) : expBot (n • x) = expBot x ^ n := by
  simpa using expBot_sum (Finset.range n) (fun _ => x)
open scoped Classical in
private lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) :
    x ≤ y := by
  rw [← expBot_le_expBot]
  apply Flat.Profile.le_of_slow I (expBot_nonneg y) hc
  intro n
  rw [mul_comm c, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_bits,
    Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm (Real.log _) c, ← expBot_coe, ← expBot_nsmul, ← expBot_nsmul,
    ← expBot_add, expBot_le_expBot]
  exact h n
private abbrev word (T : I → X → K) (f : Fin n → I) := tpi (fun j => T (f j))
omit [Finite X] in
private lemma pow_expand (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f, word T f := by
  funext x
  simp [word, Fintype.prod_sum]
omit [Fintype I] in
private lemma word_ires (R : Subring K) (L : Layout S X) (T : I → X → K)
    {f g : Fin n → I} (h : wordType f = wordType g) :
    (L.pow n).IRes R (word T f) (L.pow n) (word T g) := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq h
  have hf : (L.pow n).Local (L.pow n) (fun x j => x (e j)) :=
    fun _ _ _ h j => h _
  have eq : (fun x => word T f (fun j => x (e j))) = word T g := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.IRes.pull _ _ hf
private abbrev Fiber (a : I → Fin (n + 1)) := {f // wordType f = a}
private def pot (w : ℝ) (L : Layout S X) (T : I → X → K) (a : I → Fin (n + 1)) :=
  soft w fun f : Fiber a => p.val (L.pow n) (word T f.val)
open scoped Classical in
private lemma soft_expand (w : ℝ) (L : Layout S X) (T : I → X → K) (n : ℕ) :
    n • soft w (fun i => p.val L (T i)) =
      soft w (fun a : I → Fin (n + 1) => pot p w L T a) := by
  rw [nsmul_soft]
  simp only [pot, word, Layout.pow, p.val_tpi]
  exact soft_fiberwise w wordType _
private lemma pot_eq (w : ℝ) (L : Layout S X) (T : I → X → K)
    {a : I → Fin (n + 1)} (f : Fiber a) :
    pot p w L T a = p.val (L.pow n) (word T f.val) +
      ↑(w * Real.log (Fintype.card (Fiber a))) := by
  have : Nonempty (Fiber a) := ⟨f⟩
  rw [pot, ← soft_const]
  refine congrArg _ (funext fun g => ?_)
  have h := f.property.trans g.property.symm
  exact le_antisymm (p.val_le_of_ires p.integral_bot (word_ires _ L T h))
    (p.val_le_of_ires p.integral_bot (word_ires _ L T h.symm))
lemma Crude.fold_of_shared {p : FlexPrice S v} (h : p.Crude s)
    (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh : ∀ (J : Type) [Fintype J] [Nonempty J],
      p.val (Layout.shared (Subtype.val : s → S) J) (shared s J K) ≤
        ↑(w * Real.log (Fintype.card J))) :
    p.Fold s w := by
  classical
  obtain ⟨c, hc, h⟩ := h
  intro X I _ _ L hL T
  refine le_of_log_types I hc fun n => ?_
  rw [← p.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
  have hLn := (L.supp_pow n).trans hL
  refine h hLn _ fun a => le_trans ?_ (le_soft hw _ a)
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [Fintype.sum_empty, p.val_zero]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  refine le_trans ?_ (add_le_add le_rfl (hsh (Fiber a)))
  rw [← p.val_tmul]
  exact p.val_le_of_ires p.integral_bot (Layout.IRes.sum_shared hs hLn hLn fun g =>
    word_ires _ L T (f.property.trans g.property.symm))
omit [Finite X] [Fintype I] in
private lemma word_block {L : Layout S X} {T : I → X → K}
    (hb : IsBlock s L T) (n : ℕ) : IsBlock s (L.pow n) (word T) := by
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => hb a ha _ _ _ _ (r k) (hx k) (hy k))
lemma le_block_of_shared (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh : ∀ (J : Type) [Fintype J] [Nonempty J],
      ↑(w * Real.log (Fintype.card J)) ≤
        p.val (Layout.shared (Subtype.val : s → S) J) (shared s J K))
    {L : Layout S X} (hL : L.supp ⊆ s) {T : I → X → K} (hb : IsBlock s L T) :
    soft w (fun i => p.val L (T i)) ≤ p.val L (∑ i, T i) := by
  classical
  refine le_of_log_types I hw fun n => ?_
  rw [soft_expand, ← p.val_tpow, pow_expand]
  refine soft_le_add_log_card hw fun a => ?_
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [pot, soft_empty]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  refine le_trans (add_le_add le_rfl (hsh (Fiber a))) ?_
  rw [← p.val_tmul]
  have hLn := (L.supp_pow n).trans hL
  exact p.val_le_of_ires p.integral_bot ((word_block hb n).extract hs hLn hLn
    Subtype.val Subtype.val_injective fun g =>
      word_ires _ L T (g.property.trans f.property.symm))
end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Admissible ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence.Tensor Flat Filter
variable {K : Type} [Field K] (H : ColdPrice K) {v : AbsoluteValue K ℝ}
def BelowCost (p : FlexPrice Plane v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → K),
    p.val L T ≤ H.val L T + logSup v T
def Admissible (p : FlexPrice Plane v) : Prop :=
  BelowCost H p ∧ ∀ s : Finset Plane, s.Nonempty → p.Fold s (width s)
abbrev Points (v : AbsoluteValue K ℝ) := {p : FlexPrice Plane v // Admissible H p}
instance : CompactSpace (Points H v) := by
  refine isCompact_iff_compactSpace.mp <| FlexPrice.isCompact_of_bddAbove ?_
    (fun L T => ⟨_, fun p hp => hp.1 L T⟩)
  change IsClosed {p : FlexPrice Plane v | Admissible H p}
  simp only [Admissible, BelowCost, FlexPrice.Fold, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (isClosed_iInter fun s => isClosed_iInter fun hs => ?_)
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..) continuous_const
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..)
      ((continuous_soft (H.width_nonneg s hs)).comp (continuous_pi fun _ =>
        FlexPrice.continuous_val ..))
variable {p : FlexPrice Plane v} {s : Finset Plane} {w : ℝ}
  {X : Type} [Finite X]
lemma upper {H : ColdPrice K} (hp : BelowCost H p)
    (L : Layout Plane X) {T : X → K} (h : ∀ x, v (T x) ≤ 1) :
    p.val L T ≤ H.val L T :=
  (hp L T).trans (add_le_of_nonpos_right (logSup_nonpos v h))
lemma cold_shared (hs : s.Nonempty) (I : Type) [Fintype I] [Nonempty I] :
    H.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) =
      ↑(width s * Real.log (Fintype.card I)) := by
  have := hs.to_subtype
  rw [H.val_shared, Nat.card_eq_fintype_card]
  simp
lemma admissible_of_crude {H : ColdPrice K} (hp : BelowCost H p)
    (hc : ∀ s : Finset Plane, s.Nonempty → p.Crude s) :
    Admissible H p := by
  refine ⟨hp, fun s hs => (hc s hs).fold_of_shared hs (H.width_nonneg _ hs) ?_⟩
  intro I _ _
  rw [← cold_shared H hs I]
  exact upper hp _ (fun _ => by unfold shared; split <;> simp)
private lemma cold_fold (hs : s.Nonempty) (hw : width s ≤ w) :
    H.Fold s w := by
  have h : H.Fold s (width s) := fun hL T => H.val_sum_le_soft hs hL T
  have hn := H.width_nonneg s hs
  apply (h.crude hn).fold_of_shared hs (hn.trans hw)
  intro I _ _
  rw [cold_shared H hs I]
  exact WithBot.coe_le_coe.mpr <| mul_le_mul_of_nonneg_right hw
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
lemma split (hv : IsNonarchimedean v) (hs : s.Nonempty)
    {L : Layout Plane X} (hL : L.supp ⊆ s) (hw : width s ≤ w)
    {I : Type} [Fintype I] (U : I → X → K) {a b : ℝ}
    (h : soft w (fun i => H.val L (U i) + logSup v (U i)) ≤ ↑(a + b)) :
    ∃ Z, H.val L Z ≤ ↑a ∧ logSup v ((∑ i, U i) - Z) ≤ ↑b := by
  let C : I → X → K := fun i => if ↑b ≤ logSup v (U i) then U i else 0
  refine ⟨∑ i, C i, ?_, ?_⟩
  · rw [WithBot.coe_add] at h
    apply WithBot.le_of_add_le_add_right (WithBot.coe_ne_bot (a := b))
    refine le_trans (add_le_add (cold_fold H hs hw hL C) le_rfl) ?_
    rw [← soft_add_const]
    refine le_trans (soft_mono ((H.width_nonneg _ hs).trans hw) ?_) h
    intro i
    dsimp only [C]
    split
    · exact add_le_add le_rfl ‹_›
    · simp
  · rw [← Finset.sum_sub_distrib]
    refine logSup_sum_le hv fun i => ?_
    dsimp only [C]
    split
    · rw [sub_self, (logSup_eq_bot ..).mpr rfl]; exact bot_le
    · rw [sub_zero]; exact le_of_not_ge ‹_›
theorem exists_approx (hv : IsNonarchimedean v) (L : Layout Plane X)
    {T : X → K} (hT : T ≠ 0) :
    ∃ p : Points H v, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∃ Z, H.val (L.pow n) Z ≤ ↑(n * (H.real L T - δ)) ∧
        logSup v (tpow T n - Z) ≤ ↑(n * (p.val.real L T - H.real L T + 2 * δ)) := by
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := fun _ hx =>
    Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
  obtain ⟨w, hw⟩ := exists_gt (width s)
  have hpos := (H.width_nonneg _ hs).trans_lt hw
  obtain ⟨p, hp, hf, hg⟩ := exists_minorant (cost hv H.toFlexPrice) hpos L T
  have hadm : Admissible H p := by
    refine admissible_of_crude hp fun s' _ => ?_
    have hfold : p.Fold s' w := fun _ U => hf _ U
    exact hfold.crude hpos.le
  refine ⟨⟨p, hadm⟩, fun δ hδ => ?_⟩
  have hb : p.val L T < ↑(p.real L T + δ) := by
    rw [p.val_eq_real L hT, WithBot.coe_lt_coe]
    exact lt_add_of_pos_right _ hδ
  filter_upwards [hg _ hb] with n hn
  obtain ⟨I, _, U, he, hU⟩ := hn
  rw [← he]
  apply split H hv hs ((L.supp_pow n).trans hL) hw.le
  refine hU.le.trans_eq ?_
  rw [← WithBot.coe_nsmul, nsmul_eq_mul]
  congr 1
  ring
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Score ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology
structure Setting (K : Type) [Field K] [NumberField K] where
  H : ColdPrice K
  height : H.height
  s : Finset (FinPlace K)
  t : ℝ
  pos : 0 < t
variable {K : Type} [Field K] [NumberField K]
namespace Setting
variable (C : Setting K)
section
variable (v : C.s)
lemma ultra_aux : IsNonarchimedean (fun x => v.val.abv x ^ C.t) := by
  intro x y
  rcases le_max_iff.mp (v.val.isNonarchimedean x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.val.abv.nonneg _) h C.pos.le)
def av : AbsoluteValue K ℝ where
  toFun x := v.val.abv x ^ C.t
  map_mul' x y := by rw [map_mul, Real.mul_rpow (v.val.abv.nonneg _) (v.val.abv.nonneg _)]
  nonneg' x := Real.rpow_nonneg (v.val.abv.nonneg _) _
  eq_zero' x := by simp [Real.rpow_eq_zero_iff_of_nonneg (v.val.abv.nonneg _), C.pos.ne']
  add_le' _ _ := (C.ultra_aux v).add_le (fun _ => Real.rpow_nonneg (v.val.abv.nonneg _) _)
lemma av_apply (x : K) : C.av v x = v.val.abv x ^ C.t := rfl
lemma ultra : IsNonarchimedean (C.av v) := C.ultra_aux v
private lemma av_bound {x : K} {b : ℝ} (h : logBot (C.av v x) ≤ ↑b) :
    v.val.abv x ≤ Real.exp (b / C.t) := by
  rw [← Real.rpow_le_rpow_iff (v.val.abv.nonneg _) (Real.exp_pos _).le C.pos,
    ← Real.exp_mul, div_mul_cancel₀ _ C.pos.ne', ← C.av_apply]
  rwa [← logBot_le_logBot ((C.av v).nonneg _) (Real.exp_pos _).le, logBot_exp]
end
abbrev Space := (v : C.s) → Points C.H (C.av v)
variable {X Y : Type} [Finite X] [Finite Y]
def gap (L : Layout Plane X) (T : X → K) (v : C.s) (p : C.Space) :=
  (p v).val.real L T - C.H.real L T
def balance (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  ∑ v : C.s, v.val.place.weight * C.gap L T v p
def score (L : Layout Plane X) (T : X → K) (p : C.Space) :=
  C.balance L T p + C.t * Price.arch T
lemma continuous_balance (L : Layout Plane X) (T) : Continuous (C.balance L T) := by
  unfold balance gap
  exact continuous_finsetSum _ fun v _ => continuous_const.mul
    (((FlexPrice.continuous_real L T).comp (continuous_subtype_val.comp (continuous_apply v))).sub continuous_const)
lemma continuous_score (L : Layout Plane X) (T) : Continuous (C.score L T) :=
  (C.continuous_balance ..).add continuous_const
lemma score_tmul (L : Layout Plane X) (M : Layout Plane Y)
    {T : X → K} {U : Y → K} (hT : T ≠ 0) (hU : U ≠ 0) :
    C.score (L.prod M) (tmul T U) = C.score L T + C.score M U := by
  funext p
  have add (v) : C.gap (L.prod M) (tmul T U) v p = C.gap L T v p + C.gap M U v p := by
    unfold gap
    rw [(p v).val.real_tmul L M hT hU, C.H.real_tmul L M hT hU, add_sub_add_comm]
  simp only [Pi.add_apply, score, balance, add, Price.arch_tmul hT hU,
    mul_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..
def scores : AddSubmonoid (C.Space → ℝ) where
  carrier := {f | ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (T : X → K),
    T ≠ 0 ∧ (∀ x, IsIntegral ℤ (T x)) ∧ C.score L T = f}
  add_mem' := by
    rintro _ _ ⟨X, _, L, T, hT, ht, rfl⟩ ⟨Y, _, M, U, hU, hu, rfl⟩
    exact ⟨_, inferInstance, L.prod M, tmul T U, tmul_ne_zero hT hU,
      fun _ => (ht _).mul (hu _), C.score_tmul L M hT hU⟩
  zero_mem' := by
    refine ⟨Unit, inferInstance, .subsingle _ _, 1, one_ne_zero, fun _ => isIntegral_one, ?_⟩
    funext p
    rw [score, Price.arch_unit, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [gap, FlexPrice.real, FlexPrice.real, show (1 : Unit → K) = fun _ => 1 from rfl,
      (p v).val.val_one, C.H.val_one, sub_self, mul_zero]
lemma score_mem (L : Layout Plane X) {T : X → K} (hT : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) :
    C.score L T ∈ C.scores := ⟨_, inferInstance, L, T, hT, ht, rfl⟩
theorem win {f : C.Space → ℝ} (hf : f ∈ C.scores) : ∃ p, 0 ≤ f p := by
  obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
  choose p hp using fun v => exists_approx C.H (C.ultra v) L hT
  refine ⟨p, ?_⟩
  let g := C.gap L T
  let a (δ : ℝ) (v : C.s) := (g v p + 2 * δ) / C.t
  let b (δ : ℝ) := (∑ v : C.s, v.val.place.weight * a δ v) + Price.arch T
  have eq : C.score L T p = C.t * b 0 := by
    unfold score balance b
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [a, g]
    rw [mul_zero, add_zero, mul_left_comm, mul_div_cancel₀ _ C.pos.ne']
  rw [eq]
  have cb : Continuous b := by unfold b a; fun_prop
  refine mul_nonneg C.pos.le (ge_of_tendsto (cb.continuousWithinAt (s := Set.Ioi 0)) ?_)
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  apply C.height L hT ht C.s (a δ) hδ
  refine Eventually.frequently (eventually_all.mpr fun v => ?_)
  filter_upwards [hp v δ hδ] with n hn
  obtain ⟨Z, hZ, he⟩ := hn
  refine ⟨Z, hZ, fun x => ?_⟩
  dsimp only [a]
  rw [← mul_div_assoc]
  exact C.av_bound v ((entry_le_logSup ..).trans he)
end Setting
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Wire ===
section
noncomputable section
open OAI.NumberTheory.Transcendence Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {K : Type} [Field K]
lemma wire_ne_zero (X : Type) [Finite X] [Nonempty X] :
    wire X K ≠ 0 :=
  Schanuel.TensorPrice.Raw.obj_ne.mp (Schanuel.TensorPrice.Raw.edge_ne K () () X)
namespace FlexPrice
variable {S R : Type} {v : AbsoluteValue K ℝ} (p : FlexPrice S v)
def onSites (f : R → S) : FlexPrice R v where
  val L T := p.val (L.map f) T
  ultra := p.ultra
  val_eq_bot := p.val_eq_bot
  val_tmul L M T U := by rw [Layout.map_prod, p.val_tmul]
  val_smul L c T := p.val_smul ..
  mono_kernel hk hi he := p.mono_kernel (by rw [← Layout.map_prod]; exact hk.map f) hi he
lemma wire_triangle (a b c : S) (X : Type) [Finite X] [Nonempty X] :
    p.real (Layout.wire a c X) (wire X K) ≤
      p.real (Layout.wire a b X) (wire X K) + p.real (Layout.wire b c X) (wire X K) := by
  classical
  let := Fintype.ofFinite X
  rw [← WithBot.coe_le_coe, WithBot.coe_add]
  simp only [← p.val_eq_real _ (wire_ne_zero X), ← p.val_tmul]
  exact p.val_le_of_pull_contract (Layout.atom b X)
    (fun ((x, z), y) => ((x, y), (y, z))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.2, h.1.2⟩) (Layout.pure_const ..)
    (by simp) (by simp [wire])
end FlexPrice
namespace Envelope
variable {v : AbsoluteValue K ℝ} {H : ColdPrice K}
private lemma admissible_shift {p : FlexPrice Plane v} (hp : Admissible H p)
    (z : Plane) : Admissible H (p.onSites (· + z)) := by
  apply admissible_of_crude
  · intro X _ L T
    rw [← H.val_translation L T z]
    exact hp.1 (L.map _) T
  · intro s hs
    let t := s.image (· + z)
    have ht : t.Nonempty := hs.image _
    apply FlexPrice.Fold.crude _ (H.width_nonneg t ht)
    intro X I _ _ L hL T
    have hl : (L.map (· + z)).supp ⊆ t := by
      rw [Layout.supp_map]
      exact fun _ ⟨_, hx, he⟩ => Finset.mem_image.mpr ⟨_, hL hx, he⟩
    exact hp.2 t ht hl T
def WireTight (H : ColdPrice K) (p : FlexPrice Plane v) : Prop :=
  ∀ (a b : Plane) (X : Type) [Finite X] [Nonempty X],
    p.val (Layout.wire a b X) (wire X K) = H.val (Layout.wire a b X) (wire X K)
lemma val_wire (H : ColdPrice K) (a b : Plane) (X : Type) [Finite X] [Nonempty X] :
    H.val (Layout.wire a b X) (wire X K) = ↑(dist a b * Real.log (Nat.card X)) := by
  rw [H.val_wire, Flat.Cap.width_pair]
namespace Setting
open Schanuel.ThermalPrice
variable [NumberField K] (C : Setting K) {X : Type} [Finite X]
private def shift (z : Plane) (p : C.Space) : C.Space :=
  fun v => ⟨(p v).val.onSites (· + z), admissible_shift (p v).property z⟩
private lemma balance_shift (L : Layout Plane X) (T : X → K) (p : C.Space) (z : Plane) :
    C.balance L T (C.shift z p) = C.balance (L.map (· + z)) T p := by
  unfold balance gap
  rw [C.H.translation]
  rfl
private def scoreSystem : ScoreSystem Plane C.Space where
  shift := C.shift
  base p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites, show (fun x : Plane => x) = id from rfl,
      Layout.map_id]
  compose a b p := by
    funext v
    apply Subtype.ext
    apply FlexPrice.isEmbedding_pointwise.injective
    funext T
    simp [shift, FlexPrice.pointwise, FlexPrice.onSites, ← Layout.map_comp,
      Function.comp_def, add_assoc]
  score := C.scores
  stable hf z := by
    obtain ⟨X, _, L, T, hT, ht, rfl⟩ := hf
    refine ⟨X, inferInstance, L.map (· + z), T, hT, ht, ?_⟩
    funext p
    rw [Function.comp_apply, score, score, C.balance_shift]
  win := C.win
variable (X) [Nonempty X]
private lemma wire_nonpos (a b : Plane) (p : C.Space) (v : C.s) :
    C.gap (Layout.wire a b X) (wire X K) v p ≤ 0 := by
  unfold gap
  rw [sub_nonpos, ← WithBot.coe_le_coe, ← (p v).val.val_eq_real _ (wire_ne_zero X),
    ← C.H.val_eq_real _ (wire_ne_zero X)]
  exact upper (p v).property.1 _ fun _ => by unfold wire; split <;> simp
private abbrev wireBal (a b : Plane) := C.balance (Layout.wire a b X) (wire X K)
private lemma wireBal_nonpos (a b : Plane) (p : C.Space) : C.wireBal X a b p ≤ 0 :=
  Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonneg_of_nonpos
    (Arith.Place.weight_pos _).le (C.wire_nonpos ..)
private lemma wire_triangle {a b c : Plane} (h : dist a c = dist a b + dist b c)
    (p : C.Space) :
    C.wireBal X a c p ≤ C.wireBal X a b p + C.wireBal X b c p := by
  have he (x y : Plane) : C.H.real (Layout.wire x y X) (wire X K) =
      dist x y * Real.log (Nat.card X) := by rw [FlexPrice.real, val_wire]; rfl
  unfold wireBal balance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.place.weight_pos.le
  unfold gap
  rw [he, he, he, h, add_mul, ← add_sub_add_comm]
  exact sub_le_sub ((p v).val.wire_triangle ..) le_rfl
private lemma wire_chain (a d : Plane) (p : C.Space) (n : ℕ) :
    C.wireBal X a (a + n • d) p ≤
      ∑ i : Fin n, C.wireBal X a (a + d) (C.shift (i.val • d) p) := by
  induction n with
  | zero => rw [Fintype.sum_empty]; exact C.wireBal_nonpos ..
  | succ n ih =>
    have he : a + d + n • d = a + (n + 1) • d := by rw [succ_nsmul']; abel
    have h : dist a (a + (n + 1) • d) =
        dist a (a + n • d) + dist (a + n • d) (a + (n + 1) • d) := by
      have hnorm (m : ℕ) : ‖m • d‖ = m * ‖d‖ := by
        simpa only [Nat.cast_smul_eq_nsmul] using norm_smul_of_nonneg (Nat.cast_nonneg m) d
      rw [dist_self_add_right, dist_self_add_right, ← he, dist_add_right, dist_self_add_right,
        hnorm, hnorm]
      push_cast
      rw [add_mul, one_mul]
    rw [Fin.sum_univ_castSucc]
    refine (C.wire_triangle X h p).trans (add_le_add ih (le_of_eq ?_))
    unfold wireBal
    rw [C.balance_shift]
    simp [Layout.wire, he]
private lemma wire_penalty (a b : Plane) :
    C.wireBal X a b ∈ C.scoreSystem.penalties := by
  refine ⟨?_, C.continuous_balance .., C.wireBal_nonpos X a b⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨_, (add_sub_cancel a b).symm⟩
  intro ε hε
  obtain ⟨n, hn, h⟩ := exists_nat_gt (max 0 (C.t * Price.arch (wire X K) / ε))
    |>.imp (fun _ hn => max_lt_iff.mp hn)
  have : NeZero n := ⟨(show 0 < n from by exact_mod_cast hn).ne'⟩
  refine ⟨Fin n, inferInstance, inferInstance, (fun i => i.val • d), _,
    C.score_mem (Layout.wire a (a + n • d) X) (wire_ne_zero X) ?_, fun p => ?_⟩
  · intro x
    unfold wire
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add (C.wire_chain X a d p n) ((div_lt_iff₀ hε).mp h).le
theorem exists_wire_tight {Y : Type} [Finite Y] (L : Layout Plane Y)
    {T : Y → K} (hT : T ≠ 0) (ht : ∀ y, IsIntegral ℤ (T y)) :
    ∃ p : C.Space, 0 ≤ C.score L T p ∧ ∀ v, WireTight C.H (p v).val := by
  obtain ⟨p, hp, sat⟩ := C.scoreSystem.saturate (C.continuous_score L T)
    (C.scoreSystem.score_approx (C.score_mem L hT ht))
  refine ⟨p, hp, fun v a b J _ _ => ?_⟩
  rw [(p v).val.val_eq_real _ (wire_ne_zero J), C.H.val_eq_real _ (wire_ne_zero J),
    WithBot.coe_eq_coe]
  have h := sat _ (C.wire_penalty J a b)
  unfold wireBal balance at h
  rw [Finset.sum_eq_zero_iff_of_nonpos (fun w _ =>
    mul_nonpos_of_nonneg_of_nonpos w.val.place.weight_pos.le (C.wire_nonpos ..))] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h v (Finset.mem_univ _))).resolve_left
    v.val.place.weight_pos.ne')
end Setting
end Envelope
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open Filter
open scoped Classical
structure Reso where
  X : Type
  [fin : Fintype X]
  [ne : Nonempty X]
  L : Layout Plane X
  T : X → ℂ
noncomputable instance _inst_reso_fin (r : Reso) : Fintype r.X := r.fin
noncomputable instance _inst_reso_ne (r : Reso) : Nonempty r.X := r.ne
namespace Reso
variable {A B C : Reso} {p q b c : ℝ} {J : Type} [Fintype J] [DecidableEq J]
def mul (A B : Reso) : Reso where
  X := A.X × B.X
  L := A.L.prod B.L
  T := tmul A.T B.T
def pi (f : J → Reso) : Reso where
  X := ∀ i, (f i).X
  L := Layout.pi (fun i => (f i).L)
  T := tpi (fun i => (f i).T)
abbrev pow (A : Reso) (n : ℕ) := pi fun _ : Fin n => A
def price (v : Profile) (A : Reso) := v.ρ A.L A.T
abbrev ints := (Int.castRingHom ℂ).range
structure Relay (A B : Reso) (p b : ℝ) where
  k : A.X × B.X → ℂ
  int (z) : k z ∈ ints
  budget : TP (A.L.prod B.L) k p
  amp (x) : ∑ y, ‖k (x, y)‖ ≤ 2 ^ b
  send (y) : ∑ x, A.T x * k (x, y) = B.T y
abbrev Gives (A B : Reso) (p b : ℝ) := Nonempty (Relay A B p b)
namespace Gives
lemma mono (h : A.Gives B p b) (hp : p ≤ q) (hb : b ≤ c) : A.Gives B q c :=
  ⟨⟨_, h.some.int, h.some.budget.mono hp, fun x => (h.some.amp x).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hb), h.some.send⟩⟩
lemma push (h : Push A.L A.T B.L B.T) : A.Gives B 0 0 := by
  obtain ⟨f, hf, e⟩ := h.formula
  refine ⟨⟨_, ?_, (Layout.pure_eq (hf.comp (A.L.local_fst B.L)) (A.L.local_snd B.L)).tp,
    ?_, fun y => (e y).symm⟩⟩
  · intro z; split <;> simp
  · intro x; simp [apply_ite norm]
lemma equiv (e : A.X ≃ B.X) (he : A.L.Local B.L e) (eq : ∀ x, A.T x = B.T (e x)) :
    A.Gives B 0 0 ∧ B.Gives A 0 0 :=
  ⟨push ⟨e, he, fun g => Fintype.sum_equiv e _ _ (fun x => by rw [eq])⟩,
   push ⟨e.symm, he.symm, fun g => Fintype.sum_equiv e.symm _ _ (fun y => by rw [eq (e.symm y), e.apply_symm_apply])⟩⟩
lemma refl (A : Reso) : A.Gives A 0 0 := push ⟨id, A.L.local_id, fun _ => rfl⟩
lemma price_le (h : A.Gives B p b) {v : Profile} (hv : v.Good) :
    B.price v ≤ A.price v * 2 ^ p := by
  obtain ⟨r⟩ := h
  unfold price
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv.tp r.budget) (v.nonneg ..))
  rw [← v.mul]
  apply v.mono
  have hs : (B.L.prod A.L).Local (A.L.prod (A.L.prod B.L))
      (fun z => (z.2, z.2, z.1)) := fun _ _ _ e => ⟨e.2, e.2, e.1⟩
  simpa only [mul_one, tmul_apply, r.send] using Layout.res_pull_contract (tmul A.T r.k) hs
    ((B.L.prod A.L).pure_const 1)
lemma sum_amp (r : Relay A B p b) (f : A.X → ℂ) :
    ∑ y, ‖∑ x, f x * r.k (x, y)‖ ≤ (∑ x, ‖f x‖) * 2 ^ b := by
  refine (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum (fun x _ => ?_)
  simp only [norm_mul, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (r.amp x) (norm_nonneg _)
lemma trans (h : A.Gives B p b) (g : B.Gives C q c) :
    A.Gives C (p + q) (b + c) := by
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  refine ⟨⟨fun z => ∑ y, r.k (z.1, y) * s.k (y, z.2), fun z => sum_mem fun _ _ =>
    mul_mem (r.int _) (s.int _), ?_, fun x => ?_, fun z => ?_⟩⟩
  · have he : ((A.L.prod C.L).prod B.L).Local ((A.L.prod B.L).prod (B.L.prod C.L))
        (fun x => ((x.1.1, x.2), x.2, x.1.2)) :=
      fun _ _ _ e => ⟨⟨e.1.1, e.2⟩, e.2, e.1.2⟩
    exact ((r.budget.tmul s.budget).pull he).contract
  · rw [Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact (sum_amp s (fun y => r.k (x, y))).trans
      (mul_le_mul_of_nonneg_right (r.amp x) (by positivity))
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, r.send, s.send]
lemma pre (h : B.Gives C p b) (g : A.Gives B 0 0) : A.Gives C p b := by
  simpa using g.trans h
lemma post (h : A.Gives B p b) (g : B.Gives C 0 0) : A.Gives C p b := by
  simpa using h.trans g
lemma mul {D : Reso} (h : A.Gives B p b) (g : C.Gives D q c) :
    (A.mul C).Gives (B.mul D) (p + q) (b + c) := by
  obtain ⟨r⟩ := h
  obtain ⟨s⟩ := g
  have he : ((A.L.prod C.L).prod (B.L.prod D.L)).Local ((A.L.prod B.L).prod (C.L.prod D.L))
      (fun x => ((x.1.1, x.2.1), x.1.2, x.2.2)) :=
    fun _ _ _ e => ⟨⟨e.1.1, e.2.1⟩, e.1.2, e.2.2⟩
  unfold Reso.mul
  refine ⟨⟨_, fun _ => mul_mem (r.int _) (s.int _), (r.budget.tmul s.budget).pull he,
    fun x => ?_, fun z => ?_⟩⟩
  · simp only [Fintype.sum_prod_type, norm_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (r.amp _) (s.amp _) (by positivity) (by positivity)
  · simp only [Fintype.sum_prod_type, tmul_apply, ← r.send, ← s.send]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
lemma carry (h : A.Gives B p b) (C : Reso) : (A.mul C).Gives (B.mul C) p b := by
  simpa using h.mul (refl C)
lemma pi {f g : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Gives (g i) (P i) (S i)) :
    (Reso.pi f).Gives (Reso.pi g) (∑ i, P i) (∑ i, S i) := by
  let r i := (h i).some
  have he : ((Reso.pi f).L.prod (Reso.pi g).L).Local
      (Layout.pi (fun i => (f i).L.prod (g i).L)) (fun x i => (x.1 i, x.2 i)) :=
    fun _ _ _ e i => ⟨e.1 i, e.2 i⟩
  unfold Reso.pi at *
  refine ⟨⟨_, ?_, (TP.tpi (fun i => (r i).budget)).pull he, fun x => ?_, fun z => ?_⟩⟩
  · exact fun _ => prod_mem fun i _ => (r i).int _
  · simp only [tpi_apply, norm_prod, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
    rw [← Fintype.prod_sum (fun i y => ‖(r i).k (x i, y)‖)]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => (r i).amp _
  · simp only [tpi_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => (f i).T x * (r i).k (x, z i))]
    exact Finset.prod_congr rfl fun i _ => (r i).send _
lemma pow0 (h : A.Gives B 0 0) (n : ℕ) : (A.pow n).Gives (B.pow n) 0 0 := by
  simpa using pi (fun _ : Fin n => h)
lemma fold_mul (A B : Reso) (n : ℕ) :
    ((A.pow n).mul (B.pow n)).Gives ((A.mul B).pow n) 0 0 := by
  refine (equiv (A := (A.mul B).pow n) (B := (A.pow n).mul (B.pow n))
    (Equiv.arrowProdEquivProdArrow ..) (fun _ _ _ e => ⟨fun i => (e i).1, fun i => (e i).2⟩) ?_).2
  exact fun x => Finset.prod_mul_distrib (s := Finset.univ)
    (f := fun i => A.T (x i).1) (g := fun i => B.T (x i).2)
lemma fold_pi (f : J → Reso) (n : ℕ) :
    let A := (Reso.pi f).pow n
    let B := Reso.pi (fun i => (f i).pow n)
    A.Gives B 0 0 ∧ B.Gives A 0 0 :=
  equiv (Equiv.piComm _) (fun _ _ _ e i j => e j i) (fun x =>
    Finset.prod_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => (f i).T (x j i)))
end Gives
def Done (A : Reso) (p : ℝ) : Prop :=
  IsTarget A.L A.T p ∧ ∀ v : Profile, v.Tight → A.price v = 2 ^ p
def Ready (A : Reso) (p b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B q, Done B q ∧
    ∀ᶠ n : ℕ in atTop, (A.pow n).Gives (B.pow n) ((q - p + ε) * n) (b * n)
lemma price_mul (A B : Reso) (v : Profile) : (A.mul B).price v = A.price v * B.price v :=
  v.mul A.L B.L A.T B.T
lemma price_pow (A : Reso) (v : Profile) (n : ℕ) : (A.pow n).price v = A.price v ^ n :=
  v.pow A.L A.T n
lemma Done.mul (h : A.Done p) (g : B.Done q) : (A.mul B).Done (p + q) :=
  ⟨h.1.prod g.1, fun v hv => by rw [price_mul, h.2 v hv, g.2 v hv,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]⟩
lemma Done.pi {f : J → Reso} {P : J → ℝ} (h : ∀ i, (f i).Done (P i)) :
    (Reso.pi f).Done (∑ i, P i) := by
  refine ⟨IsTarget.pi (fun i => (h i).1), fun v hv => ?_⟩
  rw [Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact (v.prod (fun i => (f i).L) (fun i => (f i).T)).trans
    (Finset.prod_congr rfl (fun i _ => (h i).2 v hv))
namespace Ready
lemma mono (h : A.Ready p b) (hp : q ≤ p) (hb : b ≤ c) : A.Ready q c := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h ε he
  exact ⟨B, r, hr, g.mono (fun _ hn => hn.mono (by gcongr) (by gcongr))⟩
lemma closed (h : ∀ ε : ℝ, 0 < ε → A.Ready (p-ε) b) : A.Ready p b := by
  intro ε he
  obtain ⟨B, r, hr, g⟩ := h _ (half_pos he) _ (half_pos he)
  rw [show r - (p - ε/2) + ε/2 = r-p+ε by ring] at g
  exact ⟨B, r, hr, g⟩
lemma of_done (h : A.Gives B 0 0) (g : B.Done p) : A.Ready p 0 :=
  fun _ he => ⟨B, p, g, .of_forall fun n => (h.pow0 n).mono (by rw [sub_self]; positivity)
    (by simp)⟩
lemma step {r : ℝ} (hc : C.Done r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (A.pow n).Gives ((B.pow n).mul (C.pow n)) ((q-p + r+ε) * n) (b * n))
    (g : B.Ready q c) : A.Ready p (b + c) := by
  intro ε he
  obtain ⟨D, d, hd, gd⟩ := g _ (half_pos he)
  refine ⟨_, _, hd.mul hc, ?_⟩
  filter_upwards [h _ (half_pos he), gd] with n s f
  exact ((s.trans (f.carry _)).post (Gives.fold_mul D C n)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))
lemma pi {f : J → Reso} {P S : J → ℝ}
    (h : ∀ i, (f i).Ready (P i) (S i)) :
    (Reso.pi f).Ready (∑ i, P i) (∑ i, S i) := by
  intro ε he
  let δ := ε / (Fintype.card J + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose g Q hg e using fun i => h i δ hd
  refine ⟨_, _, Done.pi hg, ?_⟩
  filter_upwards [eventually_all.mpr e] with n hn
  refine (((Gives.pi hn).pre (Gives.fold_pi f n).1).post (Gives.fold_pi g n).2).mono ?_
    (by rw [Finset.sum_mul])
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hm : δ * (Fintype.card J + 1) = ε := div_mul_cancel₀ _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith only [hd, hm]) (Nat.cast_nonneg _)
end Ready
lemma log_le {v : Profile} (hv : v.Good) {r x y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : A.Gives B (r * n) b) (hx : A.price v = 2 ^ (x * n)) (hy : B.price v = 2 ^ (y * n)) :
    y ≤ x + r := by
  have ht := h.price_le hv
  rwa [hy, hx, ← Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2), ← add_mul,
    mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<n)] at ht
lemma price_pow_eq {v : Profile} (hp : A.price v = 2 ^ p) (n : ℕ) :
    (A.pow n).price v = 2 ^ (p * n) := by
  rw [price_pow, hp, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
lemma Ready.lower (h : A.Ready p b) {v : Profile} (hv : v.Tight) (hq : A.price v = 2 ^ q) :
    p ≤ q := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨B, r, hr, g⟩ := h ε he
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and g).exists
  have hb := log_le hv.good hn f (price_pow_eq hq n) (price_pow_eq (hr.2 _ hv) n)
  linarith only [hb]
end Reso
open Reso
namespace Cap
def label (s : Finset Plane) (I : Type) [Fintype I] [Nonempty I] : Reso where
  X := s → I
  L := sh s I
  T := shared _ _ _
def edge (a b : Plane) (I : Type) [Fintype I] [Nonempty I] : Reso where
  X := I × I
  L := Layout.wire a b I
  T := wire I ℂ
lemma edge_done (a b : Plane) (I : Type) [Fintype I] [Nonempty I] :
    (edge a b I).Done (dist a b * bits I) :=
  ⟨.wire .., fun v hv => by rw [← hv]; exact v.wire_eq ..⟩
variable {s t : Finset Plane} {a b c : Plane} (I : Type) [Fintype I] [Nonempty I]
lemma label_fold (s : Finset Plane) (n : ℕ) :
    let A := label s (Fin n → I)
    let B := (label s I).pow n
    A.Gives B 0 0 ∧ B.Gives A 0 0 := by
  refine Gives.equiv (Equiv.piComm _)
    (fun _ _ _ h i j t => congrFun (h j t) i) ?_
  intro x
  simp [label, pow, Reso.pi, shared, Finset.prod_boole, funext_iff]
  exact if_congr ⟨fun h i a b c d => h a b c d i, fun h a b c d i => h i a b c d⟩ rfl rfl
lemma edge_fold (a b : Plane) (n : ℕ) :
    (edge a b (Fin n → I)).Gives ((edge a b I).pow n) 0 0 := by
  refine (Gives.equiv (B := edge a b (Fin n → I)) (A := (edge a b I).pow n)
    (Equiv.arrowProdEquivProdArrow ..)
    (fun _ _ _ h => ⟨fun e => funext fun i => (h i).1 e, fun e => funext fun i => (h i).2 e⟩) ?_).2
  simp [edge, pow, Reso.pi, wire, Finset.prod_boole, funext_iff]
  exact fun _ => if_congr Iff.rfl rfl rfl
variable {I}
lemma graft {A B : Reso} {p : ℝ} (d : B.X → A.X) (hd : B.L.Local A.L d)
    (g : B.X → I) (hin : ∀ y z, d y = d z → g y = g z → y = z) (m : B.X → Prop)
    (hm : TP B.L (fun y => if m y then 1 else 0) p)
    (h : ∀ y, A.T (d y) * (if m y then 1 else 0) = B.T y) : A.Gives B p (bits I) := by
  refine ⟨⟨fun z => (if d z.2 = z.1 then 1 else 0) * if m z.2 then 1 else 0, ?_, ?_, ?_, ?_⟩⟩
  · intro z; split <;> split <;> simp
  · rw [← zero_add p]
    exact (Layout.pure_eq (hd.comp (A.L.local_snd B.L)) (A.L.local_fst B.L)).tp.mul
      (hm.pull (A.L.local_snd B.L))
  · intro x
    simp only [apply_ite norm, norm_one, norm_zero, ite_mul, one_mul, zero_mul,
      rpow_bits]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, Nat.cast_le, ← Finset.card_univ]
    exact Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _)
      (fun y hy z hz => hin y z (((Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2).trans
        ((Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2).symm))
  · intro y
    simpa using h y
lemma insert_gives (ha : a ∈ s) (hb : b ∈ s) {p : ℝ}
    (m : Mask a b c I p) :
    (label s I).Gives ((label (insert c s) I).mul (edge a b I)) p (3 * bits I) := by
  let t := insert c s
  let j (x : s) : t := ⟨_, Finset.mem_insert_of_mem x.property⟩
  let ia : s := ⟨a, ha⟩
  let ib : s := ⟨b, hb⟩
  let ic : t := ⟨c, Finset.mem_insert_self ..⟩
  have sites (w : t) : w = ic ∨ ∃ x, w = j x :=
    (Finset.mem_insert.mp w.property).imp Subtype.ext (fun h => ⟨⟨_, h⟩, rfl⟩)
  rw [show 3 * bits I = bits (I × I × I) by rw [bits_prod, bits_prod]; ring]
  refine graft (fun z i => z.1 (j i)) (fun _ _ _ h i => h.1 (j i))
    (fun z => (z.1 ic, z.2)) ?_
    (fun z => m.test (z.1 (j ia)) z.2.1 (z.1 (j ib)) z.2.2 (z.1 ic))
    (m.tp (fun _ _ h => h.1 (j ia) rfl) (fun _ _ h => h.2.1 rfl)
      (fun _ _ h => h.1 (j ib) rfl) (fun _ _ h => h.2.2 rfl)
      (fun _ _ h => h.1 ic rfl)) ?_
  · intro y z hd hg
    refine Prod.ext (funext fun w => ?_) ((Prod.mk.inj hg).2)
    rcases sites w with rfl|⟨x, rfl⟩
    · exact (Prod.mk.inj hg).1
    · exact congrFun hd x
  rintro ⟨y, u, v⟩
  simp only [label, Reso.mul, edge, shared, tmul_apply, wire, ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hy, hm⟩
    rw [hy ib ia, m.diag] at hm
    have e (w) : y w = y (j ia) := by
      rcases sites w with rfl|⟨x, rfl⟩
      · exact hm.1
      · exact hy x ia
    exact ⟨fun x z => (e x).trans (e z).symm, hm.2⟩
  · rintro ⟨hy, h⟩
    refine ⟨fun _ _ => hy _ _, ?_⟩
    rw [hy (j ib) (j ia), m.diag]
    exact ⟨hy _ _, h⟩
variable (I)
lemma Step.relay (h : Step s t a b c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((label s I).pow n).Gives (((label t I).pow n).mul ((edge a b I).pow n))
        ((perim3 a b c * bits I + ε) * n) (3 * bits I * n) := by
  filter_upwards [eventually_mask a b c I he] with n hm
  have drop : (label (insert c s) (Fin n → I)).Gives (label t (Fin n → I)) 0 0 :=
    Gives.push (Push.sh_drop h.sub h.ne)
  have post := ((label_fold I t n).1.pre drop).mul (edge_fold I a b n)
  rw [add_zero] at post
  have g := ((insert_gives h.left h.right hm.some).pre (label_fold I s n).2).post post
  exact g.mono le_rfl (by simp [bits_fun]; exact le_of_eq (by ring))
variable {k : ℕ}
lemma Chain.ready (h : Chain s t k) {δ r : ℝ}
    (g : (label t I).Ready (width t * bits I - δ) r) :
    (label s I).Ready (width s * bits I - δ) (3 * bits I * k + r) := by
  induction h with
  | refl =>
    have := bits_nonneg I
    exact g.mono le_rfl (le_add_of_nonneg_left (by positivity))
  | @cons s t u a b c n step _ ih =>
    rw [Nat.cast_add, Nat.cast_one, show 3 * bits I * (n + 1) + r =
      3 * bits I + (3 * bits I * n + r) by ring]
    refine Ready.step (edge_done a b I) ?_ (ih g)
    intro ε he
    rw [show (width t * bits I - δ) - (width s * bits I - δ) + dist a b * bits I =
      perim3 a b c * bits I by linear_combination bits I * step.exact_gain]
    exact step.relay I he
lemma ready (hs : s.Nonempty) :
    (label s I).Ready (width s * bits I) (10 * bits (s → I)) := by
  refine Ready.closed (fun δ hd => ?_)
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hw⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  have c1 : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c2 : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    simp [t]
    exact fun x hx => (hz x hx).le
  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have last : (label u I).Ready (width u * bits I - δ) 0 :=
    (Ready.of_done drop (edge_done ..)).mono (by
      change width u ≤ _ at hw
      linarith only [he, hm, mul_le_mul_of_nonneg_right hw hb]) le_rfl
  refine (c1.ready I (c2.ready I last)).mono le_rfl ?_
  have ht : (t.card : ℝ) ≤ s.card + 1 := by exact_mod_cast Finset.card_insert_le ..
  have hs1 : (1:ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  simp [bits_fun]
  linarith only [mul_le_mul_of_nonneg_right ht hb, mul_le_mul_of_nonneg_right hs1 hb, hb]
variable {v : Profile}
lemma bool_price (v : Profile) (s : Finset Plane) :
    (label s Bool).price v = 2 ^ v.overhead s :=
  (v.rpow_log _ (Profile.shared_ne _ _)).symm
lemma Step.upper (h : Step s t a b c) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨n, hn, f⟩ := ((eventually_gt_atTop 0).and (h.relay Bool he)).exists
  rw [bits_bool, mul_one] at f
  have e : (edge a b Bool).price v = 2 ^ dist a b := by
    rw [(edge_done a b Bool).2 v hv, bits_bool, mul_one]
  have hb := log_le hv.good hn f (y := v.overhead t + dist a b)
    (price_pow_eq (bool_price ..) _) (by
      rw [price_mul, price_pow_eq (bool_price ..), price_pow_eq e, add_mul,
        Real.rpow_add (by norm_num : (0:ℝ)<2)])
  linarith only [hb, h.exact_gain]
lemma Chain.upper (h : Chain s t k) (hv : v.Tight) :
    v.overhead t - width t ≤ v.overhead s - width s := by
  induction h with
  | refl => exact le_rfl
  | cons step _ ih => exact ih.trans (step.upper hv)
end Cap
theorem Profile.Tight.overhead {v : Profile} (hv : v.Tight) (s : Finset Plane) :
    v.overhead s = width s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [v.overhead_subsingleton (by simp)]
    simp [width]
  have lo := (Cap.ready Bool hs).lower hv (Cap.bool_price v s)
  rw [bits_bool, mul_one] at lo
  refine le_antisymm ?_ lo
  clear lo
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image s norm hs
    rw [← Finset.insert_erase hz]
    rcases (s.erase z).eq_empty_or_nonempty with he|hne
    · have eq : width {z} = 0 := by simpa using Cap.width_pair z z
      rw [he, v.overhead_subsingleton (by simp)]
      simp [eq]
    have hu := (Cap.chain hne (fun x hx => hm x (Finset.mem_of_mem_erase hx))).upper hv
    exact sub_nonpos.mp (hu.trans (sub_nonpos.mpr (ih _ (Finset.erase_ssubset hz) hne)))
namespace Label
variable (l : Label)
lemma cost_eq : l.cost = width l.S * bits (Fin l.size) := by simp [cost, bits_eq]
abbrev resource := Cap.label l.S (Fin l.size)
lemma coeff (x : l.Index) : l.resource.T x = ↑(l.tensor x) := by
  change shared _ _ ℂ x = ↑(shared _ _ ℤ x)
  unfold shared
  split <;> simp
lemma price {v : Profile} (hv : v.Tight) : l.resource.price v = 2 ^ l.cost := by
  rw [l.cost_eq, ← hv.overhead]
  exact v.sh_eq_exp ..
lemma ready : l.resource.Ready l.cost (10 * bits l.Index) := by
  rw [l.cost_eq]
  exact Cap.ready _ l.nonempty
end Label
namespace Target
variable (t : Target)
def val : t.Index → ℂ := fun x => ↑(t.Y x)
def resource : Reso where
  X := t.Index
  L := t.layout
  T := t.val
lemma resource_eq : t.resource = Reso.pi (fun i => (t.label i).resource) := by
  have eq : t.val = tpi (fun i => (t.label i).resource.T) := by
    funext x
    erw [val, Y, tpi_apply, Int.cast_prod, tpi_apply]
    exact Finset.prod_congr rfl fun i _ => ((t.label i).coeff (x i)).symm
  unfold resource
  rw [eq]
  rfl
theorem ready : t.resource.Ready t.cost (10 * bits t.Index) := by
  rw [resource_eq, bits_pi, Finset.mul_sum]
  exact Ready.pi (fun i => (t.label i).ready)
lemma supp : t.layout.supp ⊆ t.support :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (sh_supp ..).trans (fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩))
theorem price {v : Profile} (hv : v.Tight) :
    v.ρ t.layout t.val = 2 ^ t.cost := by
  change t.resource.price v = _
  rw [resource_eq, cost, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  exact (v.prod (fun i => (t.label i).resource.L) (fun i => (t.label i).resource.T)).trans
    (Finset.prod_congr rfl (fun i _ => (t.label i).price hv))
lemma cost_nn {v : Profile} (hv : v.Tight) : 0 ≤ t.cost := by
  refine Finset.sum_nonneg (fun i _ => ?_)
  rw [Label.cost_eq, ← hv.overhead]
  exact mul_nonneg (v.overhead_nn _) (bits_nonneg _)
end Target
namespace Profile
variable (v : Profile) {X : Type} [Finite X] [Nonempty X] {L : Layout Plane X}
  {s : Finset Plane} {T U : X → ℂ} {p q : ℝ}
lemma bound_add (hL : L.supp ⊆ s) (ht : v.ρ L T ≤ 2 ^ p) (hu : v.ρ L U ≤ 2 ^ p) :
    v.ρ L (T + U) ≤ 2 ^ (p + v.overhead s) := by
  simpa [Fintype.sum_bool] using v.bound_sum hL (T := fun i => cond i T U)
    (fun | true => ht | false => hu)
lemma bound_any (hL : L.supp ⊆ s) (T : X → ℂ) :
    v.ρ L T ≤ 2 ^ (v.overhead s * bits X) := by
  let := Fintype.ofFinite X
  let d (x y : X) := (if x = y then 1 else 0) * T x
  have eq : T = ∑ x, d x := by funext; simp [d]
  rw [eq, ← zero_add (v.overhead s * bits X)]
  refine v.bound_sum hL (fun x => ?_)
  rw [Real.rpow_zero]
  exact v.le_one ((Layout.pure_eq (L.local_const _ x) L.local_id).mul (L.pure_const _))
lemma ftp_add (hw : width s ≤ 3) (hL : L.supp ⊆ s) (ht : FTP L T p) (hu : FTP L U q) :
    FTP L (T + U) (max p q + 3) := by
  refine ftp_iff.mpr fun w h => (w.bound_add hL
    (ht.mono (le_max_left p q) h.test) (hu.mono (le_max_right p q) h.test)).trans ?_
  rw [h.overhead]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
end Profile
lemma Target.ftp_any (t : Target) (hw : width t.support ≤ 3) {B : ℝ}
    (hB : bits t.Index ≤ B) (T : t.Index → ℂ) :
    FTP t.layout T (t.cost + 3 * B) := by
  refine Profile.ftp_iff.mpr fun v h => (v.bound_any t.supp T).trans ?_
  rw [h.overhead]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_add_of_nonneg_of_le (t.cost_nn h) (mul_le_mul hw hB (bits_nonneg _) (by norm_num)))
end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Relay ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence.Tensor Flat Flat.Cap
variable {K : Subfield ℂ} {H : ColdPrice K} {v : AbsoluteValue K ℝ} {p : FlexPrice Plane v}
private lemma log_two : 0 < Real.log 2 := Real.log_pos (by norm_num)
private def Priced (p : FlexPrice Plane v) (A : Reso) (x : ℝ) : Prop :=
  ∃ T : A.X → K, (∀ i, K.subtype (T i) = A.T i) ∧ p.val A.L T = ↑(x * Real.log 2)
variable {A B : Reso} {x y : ℝ}
private lemma Priced.mul (h : Priced p A x) (g : Priced p B y) :
    Priced p (A.mul B) (x + y) := by
  obtain ⟨T, ht, hx⟩ := h
  obtain ⟨U, hu, hy⟩ := g
  unfold Reso.mul
  refine ⟨tmul T U, fun i => ?_, ?_⟩
  · simp only [tmul_apply, map_mul, ht, hu]
  · dsimp only
    rw [p.val_tmul, hx, hy, add_mul, WithBot.coe_add]
private lemma Priced.pow (h : Priced p A x) (n : ℕ) : Priced p (A.pow n) (x * n) := by
  obtain ⟨T, ht, hx⟩ := h
  refine ⟨tpow T n, fun i => ?_, ?_⟩
  · change (Fin n → A.X) at i
    change K.subtype (tpow T n i) = tpow A.T n i
    simp only [tpow_apply, map_prod, ht]
  · change p.val (A.L.pow n) _ = _
    rw [p.val_tpow, hx, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_comm x (n : ℝ), mul_assoc]
private lemma relay_le (htp : H.tpUpper) (hp : BelowCost H p)
    (ha : Priced p A x) (hb : Priced p B y)
    {r b : ℝ} (h : A.Gives B r b) : y ≤ x + r := by
  obtain ⟨T, ht, hx⟩ := ha
  obtain ⟨U, hu, hy⟩ := hb
  obtain ⟨R⟩ := h
  choose f hf using fun i => (show ∃ n : ℤ, (n : ℂ) = R.k i from R.int i)
  let k := fun i => (f i : K)
  have hk (i) : K.subtype (k i) = R.k i := (map_intCast _ _).trans (hf i)
  have hk_le : p.val (A.L.prod B.L) k ≤ ↑(r * Real.log 2) := by
    have hi (i) : v (k i) ≤ 1 := p.ultra.apply_intCast_le_one
    refine (upper hp _ hi).trans (htp ?_)
    rw [show K.subtype ∘ k = R.k from funext hk]
    exact R.budget
  rw [← mul_le_mul_iff_left₀ log_two, add_mul, ← WithBot.coe_le_coe,
    WithBot.coe_add, ← hx, ← hy]
  refine le_trans ?_ (add_le_add le_rfl hk_le)
  rw [← p.val_tmul]
  refine p.val_le_of_pull_contract A.L (fun z => (z.2, z.2, z.1)) (fun _ => 1)
    (fun _ _ _ e => ⟨e.2, e.2, e.1⟩) (Layout.pure_const ..) (by simp) (fun y => ?_)
  apply K.subtype.injective
  simp only [mul_one, tmul_apply, map_sum, map_mul, ht, hk, hu, R.send]
variable (I : Type) [Fintype I] [Nonempty I] {s t : Finset Plane}
private def price (p : FlexPrice Plane v) (s : Finset Plane) : ℝ :=
  p.real (sh s I) (shared s I K) / Real.log 2
private lemma price_val (p : FlexPrice Plane v) (s : Finset Plane) :
    p.val (sh s I) (shared s I K) = ↑(price I p s * Real.log 2) := by
  rw [price, div_mul_cancel₀ _ log_two.ne']
  apply p.val_eq_real _ (Function.ne_iff.mpr ⟨(fun _ => Classical.arbitrary I), ?_⟩)
  simp [shared]
private lemma label_priced (p : FlexPrice Plane v) (s : Finset Plane) :
    Priced p (label s I) (price I p s) :=
  ⟨_, fun i => by simp [label, shared, apply_ite K.subtype], price_val I p s⟩
omit [Nonempty I] in
private lemma bits_mul : bits I * Real.log 2 = Real.log (Fintype.card I) := by
  rw [bits_eq, Real.logb, div_mul_cancel₀ _ log_two.ne']
private lemma edge_priced (hw : WireTight H p) (a b : Plane) :
    Priced p (edge a b I) (dist a b * bits I) := by
  refine ⟨wire I K, fun i => ?_, ?_⟩
  · simp [edge, wire, apply_ite K.subtype]
  · unfold edge
    dsimp only
    rw [hw, val_wire, mul_assoc, bits_mul, Nat.card_eq_fintype_card]
private def slack (p : FlexPrice Plane v) (s : Finset Plane) :=
  width s * bits I - price I p s
variable (htp : H.tpUpper) (hp : BelowCost H p) (hw : WireTight H p)
include htp hp hw
private lemma slack_chain {k : ℕ} (h : Chain s t k) :
    slack I p s ≤ slack I p t := by
  induction h with
  | refl => exact le_rfl
  | @cons s t _ a b _ _ step _ ih =>
    apply le_trans _ ih
    refine le_of_forall_pos_le_add (fun ε he => ?_)
    obtain ⟨n, hn, relay⟩ := ((Filter.eventually_gt_atTop 0).and (step.relay I he)).exists
    have hb := relay_le htp hp ((label_priced I p s).pow n)
      (((label_priced I p t).pow n).mul ((edge_priced I hw a b).pow n)) relay
    rw [← add_mul, ← add_mul, mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hn)] at hb
    unfold slack
    linear_combination hb - bits I * step.exact_gain
theorem le_shared (hs : s.Nonempty) :
    ↑(width s * Real.log (Fintype.card I)) ≤
      p.val (Layout.shared (Subtype.val : s → Plane) I) (shared s I K) := by
  change _ ≤ p.val (sh s I) _
  rw [price_val, ← bits_mul, ← mul_assoc, WithBot.coe_le_coe, mul_le_mul_iff_left₀ log_two]
  change width s * bits I ≤ price I p s
  suffices slack I p s ≤ 0 from sub_nonpos.mp this
  refine le_of_forall_pos_le_add fun δ hd => ?_
  have hb := bits_nonneg I
  let ε := δ / (1 + bits I)
  have he : 0 < ε := by unfold ε; positivity
  have hm : ε * (1 + bits I) = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨z, hz, hu⟩ := far hs he
  let t := insert z s
  let u := insert (-z) t
  change width u ≤ _ at hu
  have c₁ : Chain s t s.card := chain hs (fun x hx => (hz x hx).le)
  have c₂ : Chain t u t.card := by
    refine chain (Finset.insert_nonempty ..) ?_
    intro x hx
    rw [norm_neg]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    exact (hz x hx).le
  refine (slack_chain I htp hp hw c₁).trans ((slack_chain I htp hp hw c₂).trans ?_)
  have drop : (label u I).Gives (edge (-z) z I) 0 0 :=
    Reso.Gives.push (Push.sh_wire (by simp [u]) (by simp [u, t]))
  have hl := relay_le htp hp (label_priced I p u) (edge_priced I hw (-z) z) drop
  unfold slack
  linarith only [mul_le_mul_of_nonneg_right hu hb, hl, he, hm]
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close ===
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open OAI.NumberTheory.Transcendence.Tensor
variable {K : Subfield ℂ}
private def upgrade {H : ColdPrice K} {v : AbsoluteValue K ℝ} (htp : H.tpUpper)
    (p : Points H v) (hw : WireTight H p.val) : PlanePrice v where
  toFlexPrice := p.val
  width_nonneg := H.width_nonneg
  width_singleton := H.width_singleton
  direct hs hL hb := le_antisymm
    (p.property.2 _ hs hL _)
    (p.val.le_block_of_shared hs (H.width_nonneg _ hs)
      (fun I _ _ => le_shared I htp p.property.1 hw hs) hL hb)
variable [NumberField K]
private def Setting.samples (C : Setting K) (htp : C.H.tpUpper)
    (p : C.Space) (hw : ∀ v, WireTight C.H (p v).val) (v : C.s) :
    C.H.Sample (RingHom.id K) C.t v where
  av := C.av v
  price := upgrade htp (p v) (hw v)
  av_map := C.av_apply v
  upper L _ h := upper (p v).property.1 L h
theorem thermalize (H : ColdPrice K) (height : H.height) (htp : H.tpUpper) :
    H.ProductFormulaAt (RingHom.id K) := by
  intro X _ L T hT h s t ht
  let C : Setting K := ⟨H, height, s, t, ht⟩
  obtain ⟨p, hp, hw⟩ := C.exists_wire_tight L hT h
  exact ⟨C.samples htp p hw, hp⟩
theorem localProductFormula_of_height (h : Price.HeightInput) : Price.LocalProductFormula := by
  intro K _ hI
  obtain ⟨H, height, htp⟩ := h K hI
  exact ⟨H, thermalize H height htp⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end


theorem OMAFold.N9e4dba0423e1.sol_H3 : OMAFold.N9e4dba0423e1.H3 :=
  fun hH A _ _ _ =>
    @OAI.NumberTheory.ExtendedRiemannHypothesis.Price.LocalProductFormula.global A _ _ _
      (OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.localProductFormula_of_height hH)
end


theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R1_H1_R2_H3_R1.H2 := OMAFold.N9e4dba0423e1.main OMAFold.N9e4dba0423e1.sol_H1 OMAFold.N9e4dba0423e1.sol_H2 OMAFold.N9e4dba0423e1.sol_H3
