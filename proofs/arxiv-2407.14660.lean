import OMAStatements.S_arxiv_2407_14660
import Mathlib

/-!
# Proof of `arxiv-2407.14660` (Carlet's Conjecture on Sum-Freedom of the Inverse Function)

Proves that for all `4 ≤ k`, `k + 4 ≤ n`, `Nat.Coprime k n`, there exists a `k`-dimensional
`ZMod 2`-subspace `E` of `GaloisField 2 n` such that
`∑ᶠ x ∈ (E : Set (GaloisField 2 n)), x⁻¹ = 0`.

Method:
1. Subspace-polynomial complement symmetry (`k ↔ n - k`) and trace-adjoint duality
   (`S(A) = τ(H)^2`), reducing the problem to finding a `k`-space with `τ(H) = 0` for
   `4 ≤ k` and `2 * k + 1 ≤ n`.
2. Closed transfer-operator recursion `p_{d+1} = T_{2^d} p_d` for the distribution of `τ(H)`
   among `d`-spaces containing `1`, via the Artin-Schreier map `x ↦ x^2 + x` and additive
   character orthogonality (following Kaimin Cheng, arXiv:2610.06445, Oct 2026).
3. Sharpened 1-step coupled Parseval identity and Cauchy-Schwarz contraction at `0`,
   directly proving `(p_k(0) - 1/q)^2 < 1/q^2` (hence `p_k(0) > 0`) for all `k ≥ 4`,
   `n ≥ 2 * k + 1` except `(k, n) ∈ {(4, 9), (5, 11)}`.
4. Explicit bit-encoded irreducible-polynomial certificates in `AdjoinRoot` transferred to
   `GaloisField 2 9` (`k = 4`, `X^9 + X + 1`) and `GaloisField 2 11` (`k = 5`, `X^11 + X^2 + 1`).
-/

open scoped BigOperators
open Polynomial

namespace ARXIV2407_14660

-- ===== SubspacePoly.lean =====



section BasicCharTwo

variable {K : Type*} [Field K] [CharP K 2]

lemma add_self_char2 (x : K) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

lemma neg_eq_self_char2 (x : K) : -x = x :=
  CharTwo.neg_eq x

lemma sub_eq_add_char2 (x y : K) : x - y = x + y :=
  CharTwo.sub_eq_add x y

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma add_pow_two_pow_char2 {R : Type*} [CommSemiring R] [CharP R 2] (x y : R) :
    ∀ i : ℕ, (x + y) ^ (2 ^ i) = x ^ (2 ^ i) + y ^ (2 ^ i)
  | 0 => by simp
  | i + 1 => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_two_pow_char2 x y i, add_pow_two]
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    simp [h2]

lemma sum_pow_two_char2 {R : Type*} [CommSemiring R] [CharP R 2] {ι : Type*}
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two, ih]
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    simp [h2]

end BasicCharTwo

section SubspacePoly

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]

omit [DecidableEq K] [CharP K 2] in
lemma card_eq_two_pow_finrank :
    Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  simpa [ZMod.card] using h

/-- Finset of elements of a subspace `H ≤ K`. -/
noncomputable def subFinset (H : Submodule (ZMod 2) K) : Finset K := by
  classical
  exact Finset.univ.filter (fun x => x ∈ H)

omit [DecidableEq K] [CharP K 2] in
lemma mem_subFinset (H : Submodule (ZMod 2) K) (x : K) : x ∈ subFinset H ↔ x ∈ H := by
  classical
  simp [subFinset]

omit [DecidableEq K] [CharP K 2] in
lemma card_subFinset (H : Submodule (ZMod 2) K) :
    (subFinset H).card = 2 ^ Module.finrank (ZMod 2) H := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have h1 : (subFinset H).card = Fintype.card H := by
    rw [Fintype.card_subtype]
    rfl
  rw [h1]
  have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := H)
  simpa [ZMod.card] using h2

omit [Fintype K] [Algebra (ZMod 2) K] in
lemma eq_prod_X_add_C_of_monic_of_eval_eq_zero {P : Polynomial K} {S : Finset K}
    (hM : P.Monic) (hD : P.natDegree = S.card) (hR : ∀ s ∈ S, P.eval s = 0) :
    P = ∏ s ∈ S, (Polynomial.X + Polynomial.C s) := by
  set Q : Polynomial K := ∏ s ∈ S, (Polynomial.X + Polynomial.C s)
  have hQM : Q.Monic :=
    Polynomial.monic_prod_of_monic S _ (fun s _ => Polynomial.monic_X_add_C s)
  have hQD : Q.natDegree = S.card := by
    rw [Polynomial.natDegree_prod _ _ (fun s _ => (Polynomial.monic_X_add_C s).ne_zero)]
    simp
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hlt : (P - Q).natDegree < S.card := by
    by_cases hS : S.card = 0
    · exfalso
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM (by omega)
      have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQM (by omega)
      exact hne (hP1.trans hQ1.symm)
    · have hle : (P - Q).natDegree ≤ S.card :=
        le_trans (Polynomial.natDegree_sub_le P Q) (by rw [hD, hQD]; exact (max_self S.card).le)
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hlc : (P - Q).coeff S.card = 0 := by
        rw [Polynomial.coeff_sub, ← hD, hM.coeff_natDegree, hD, ← hQD, hQM.coeff_natDegree, sub_self]
      have hlc_ne : (P - Q).coeff S.card ≠ 0 := by
        rw [← heq]
        exact Polynomial.leadingCoeff_ne_zero.mpr hsub_ne
      exact hlc_ne hlc
  have hsub_roots : S.val ≤ (P - Q).roots := by
    rw [Multiset.le_iff_count]
    intro s
    by_cases hs : s ∈ S
    · have hcS : Multiset.count s S.val = 1 := Multiset.count_eq_one_of_mem S.nodup hs
      rw [hcS]
      have hrt : (P - Q).eval s = 0 := by
        rw [Polynomial.eval_sub, hR s hs, Polynomial.eval_prod]
        have hzero : ∏ t ∈ S, (Polynomial.X + Polynomial.C t).eval s = 0 := by
          refine Finset.prod_eq_zero hs ?_
          simp [add_self_char2]
        rw [hzero, sub_zero]
      have hmem : s ∈ (P - Q).roots := (Polynomial.mem_roots hsub_ne).mpr hrt
      exact Multiset.one_le_count_iff_mem.mpr hmem
    · have hcS : Multiset.count s S.val = 0 := by
        rw [Multiset.count_eq_zero]
        exact hs
      rw [hcS]
      exact Nat.zero_le _
  have hcard_le : S.card ≤ (P - Q).roots.card := by
    rw [Finset.card_def]
    exact Multiset.card_le_card hsub_roots
  have hroots_le : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  omega

noncomputable def subspacePoly (H : Submodule (ZMod 2) K) : Polynomial K :=
  ∏ h ∈ subFinset H, (Polynomial.X + Polynomial.C h)

omit [DecidableEq K] [CharP K 2] in
lemma subspacePoly_monic (H : Submodule (ZMod 2) K) : (subspacePoly H).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun h _ => Polynomial.monic_X_add_C h)

omit [DecidableEq K] [CharP K 2] in
lemma subspacePoly_ne_zero (H : Submodule (ZMod 2) K) : subspacePoly H ≠ 0 :=
  (subspacePoly_monic H).ne_zero

omit [DecidableEq K] [CharP K 2] in
lemma subspacePoly_natDegree (H : Submodule (ZMod 2) K) :
    (subspacePoly H).natDegree = 2 ^ Module.finrank (ZMod 2) H := by
  unfold subspacePoly
  rw [Polynomial.natDegree_prod _ _ (fun h _ => (Polynomial.monic_X_add_C h).ne_zero)]
  simp [card_subFinset]

omit [DecidableEq K] in
lemma subspacePoly_eval_eq_zero_iff (H : Submodule (ZMod 2) K) (x : K) :
    (subspacePoly H).eval x = 0 ↔ x ∈ H := by
  unfold subspacePoly
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨h, hh, hev⟩
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hev
    have hx : x = h := by
      have := congrArg (· + h) hev
      simpa [add_assoc, add_self_char2] using this
    rw [hx]
    exact (mem_subFinset H h).mp hh
  · intro hx
    refine ⟨x, (mem_subFinset H x).mpr hx, ?_⟩
    simp [add_self_char2]

omit [DecidableEq K] in
lemma subspacePoly_eval_zero (H : Submodule (ZMod 2) K) :
    (subspacePoly H).eval 0 = 0 :=
  (subspacePoly_eval_eq_zero_iff H 0).mpr H.zero_mem

omit [DecidableEq K] [CharP K 2] in
lemma subspacePoly_bot : subspacePoly (⊥ : Submodule (ZMod 2) K) = Polynomial.X := by
  unfold subspacePoly
  have hset : subFinset (⊥ : Submodule (ZMod 2) K) = {0} := by
    ext x
    simp [mem_subFinset]
  rw [hset]
  simp

/-- Any subspace polynomial over `F_(2^n)` is a linearized polynomial `∑_{i=0}^d b_i X^(2^i)`. -/
lemma subspacePoly_linearized :
    ∀ d : ℕ, ∀ H : Submodule (ZMod 2) K, Module.finrank (ZMod 2) H = d →
      ∃ b : ℕ → K,
        subspacePoly H =
          ∑ i ∈ Finset.range (d + 1), Polynomial.C (b i) * Polynomial.X ^ (2 ^ i) := by
  intro d
  induction d with
  | zero =>
    intro H hd
    have hbot : H = ⊥ := Submodule.finrank_eq_zero.mp hd
    subst hbot
    refine ⟨fun _ => 1, ?_⟩
    simp [subspacePoly_bot]
  | succ m ih =>
    intro H hd
    classical
    let bH : Module.Basis (Fin (m + 1)) (ZMod 2) H :=
      (Module.finBasis (ZMod 2) H).reindex (finCongr hd)
    let v : K := (bH (Fin.last m) : K)
    let H' : Submodule (ZMod 2) K :=
      Submodule.span (ZMod 2) (Set.range (fun i : Fin m => (bH i.castSucc : K)))
    have hH'_le : H' ≤ H := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (bH i.castSucc).2
    have hv_mem : v ∈ H := (bH (Fin.last m)).2
    have hlin_sub : LinearIndependent (ZMod 2) (fun i : Fin m => (bH i.castSucc : K)) := by
      have h1 : LinearIndependent (ZMod 2) (fun i : Fin (m + 1) => (bH i : K)) :=
        bH.linearIndependent.map' H.subtype (Submodule.ker_subtype H)
      exact h1.comp (fun i : Fin m => i.castSucc) (Fin.castSucc_injective m)
    have hdim_H' : Module.finrank (ZMod 2) H' = m := by
      have h := finrank_span_eq_card hlin_sub
      simpa [H'] using h
    have hv_not_mem : v ∉ H' := by
      intro hvH'
      rw [Submodule.mem_span_range_iff_exists_fun] at hvH'
      rcases hvH' with ⟨c, hc⟩
      have h1 : LinearIndependent (ZMod 2) (fun i : Fin (m + 1) => (bH i : K)) :=
        bH.linearIndependent.map' H.subtype (Submodule.ker_subtype H)
      let f : Fin (m + 1) → ZMod 2 := Fin.lastCases 1 c
      have hsum : ∑ i : Fin (m + 1), f i • (bH i : K) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, one_smul]
        rw [hc]
        exact add_self_char2 v
      have h0 := (Fintype.linearIndependent_iff.mp h1) f hsum (Fin.last m)
      simp [f] at h0
    have hdisj : Disjoint (subFinset H') ((subFinset H').image (fun h => h + v)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨h, hh, rfl⟩
      have hxH' : h + v ∈ H' := (mem_subFinset H' (h + v)).mp hx1
      have hhH' : h ∈ H' := (mem_subFinset H' h).mp hh
      have hv_eq : v = (h + v) + h := by
        rw [add_comm h v, add_assoc, add_self_char2, add_zero]
      rw [hv_eq] at hv_not_mem
      exact hv_not_mem (H'.add_mem hxH' hhH')
    have hunion : subFinset H =
        subFinset H' ∪ (subFinset H').image (fun h => h + v) := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · rw [Finset.union_subset_iff]
        refine ⟨?_, ?_⟩
        · intro x hx
          exact (mem_subFinset H x).mpr (hH'_le ((mem_subFinset H' x).mp hx))
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨h, hh, rfl⟩
          exact (mem_subFinset H (h + v)).mpr (H.add_mem (hH'_le ((mem_subFinset H' h).mp hh)) hv_mem)
      · rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (fun a b hab => add_right_cancel hab),
            card_subFinset H, card_subFinset H', hd, hdim_H', pow_succ]
        omega
    have hfactor : subspacePoly H =
        subspacePoly H' * (subspacePoly H').comp (Polynomial.X + Polynomial.C v) := by
      unfold subspacePoly
      rw [hunion, Finset.prod_union hdisj,
          Finset.prod_image (fun a _ b _ hab => add_right_cancel hab)]
      congr 1
      rw [Polynomial.prod_comp]
      refine Finset.prod_congr rfl (fun h _ => ?_)
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
      ring
    rcases ih H' hdim_H' with ⟨a, ha⟩
    have hcomp : (subspacePoly H').comp (Polynomial.X + Polynomial.C v) =
        subspacePoly H' + Polynomial.C ((subspacePoly H').eval v) := by
      rw [ha, Polynomial.sum_comp, Polynomial.eval_finsetSum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          add_pow_two_pow_char2, mul_add]
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
            map_mul, map_pow]
    set c : K := (subspacePoly H').eval v
    have hLH : subspacePoly H = (subspacePoly H') ^ 2 + Polynomial.C c * subspacePoly H' := by
      rw [hfactor, hcomp, mul_add, sq, mul_comm (subspacePoly H') (Polynomial.C c)]
    rw [hLH, ha, sum_pow_two_char2, Finset.mul_sum]
    let b : ℕ → K := fun i =>
      (if i = 0 then 0 else if i ≤ m + 1 then (a (i - 1)) ^ 2 else 0) +
      (if i ≤ m then c * a i else 0)
    refine ⟨b, ?_⟩
    have hsq : ∑ i ∈ Finset.range (m + 1), (Polynomial.C (a i) * Polynomial.X ^ (2 ^ i)) ^ 2 =
        ∑ j ∈ Finset.range (m + 2),
          Polynomial.C (if j = 0 then 0 else if j ≤ m + 1 then (a (j - 1)) ^ 2 else 0) *
            Polynomial.X ^ (2 ^ j) := by
      conv_rhs => rw [Finset.sum_range_succ']
      rw [if_pos rfl, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i + 1 ≤ m + 1 := by
        have := Finset.mem_range.mp hi
        omega
      rw [if_neg (Nat.succ_ne_zero i), if_pos hi', Nat.add_sub_cancel]
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_succ]
    have hlin : ∑ i ∈ Finset.range (m + 1),
          Polynomial.C c * (Polynomial.C (a i) * Polynomial.X ^ (2 ^ i)) =
        ∑ j ∈ Finset.range (m + 2),
          Polynomial.C (if j ≤ m then c * a j else 0) * Polynomial.X ^ (2 ^ j) := by
      conv_rhs => rw [Finset.sum_range_succ]
      have hlast : ¬ (m + 1 ≤ m) := by omega
      rw [if_neg hlast, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i ≤ m := by
        have := Finset.mem_range.mp hi
        omega
      rw [if_pos hi', map_mul, mul_assoc]
    rw [hsq, hlin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [b, map_add, add_mul]

lemma subspacePoly_eq_sum_coeff (H : Submodule (ZMod 2) K) :
    subspacePoly H =
      ∑ i ∈ Finset.range (Module.finrank (ZMod 2) H + 1),
        Polynomial.C ((subspacePoly H).coeff (2 ^ i)) * Polynomial.X ^ (2 ^ i) := by
  rcases subspacePoly_linearized (Module.finrank (ZMod 2) H) H rfl with ⟨b, hb⟩
  have hcoeff : ∀ j ∈ Finset.range (Module.finrank (ZMod 2) H + 1),
      (subspacePoly H).coeff (2 ^ j) = b j := by
    intro j hj
    rw [hb, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro i _ hij
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne : 2 ^ j ≠ 2 ^ i := fun heq =>
        hij ((Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq).symm)
      simp [hne]
    · intro hnot
      exact absurd hj hnot
  conv_lhs => rw [hb]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [hcoeff i hi]

lemma subspacePoly_eval_add (H : Submodule (ZMod 2) K) (x y : K) :
    (subspacePoly H).eval (x + y) = (subspacePoly H).eval x + (subspacePoly H).eval y := by
  rw [subspacePoly_eq_sum_coeff H]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_pow_two_pow_char2, mul_add]

noncomputable def subspacePolyLinearMap (H : Submodule (ZMod 2) K) : K →ₗ[ZMod 2] K where
  toFun x := (subspacePoly H).eval x
  map_add' x y := subspacePoly_eval_add H x y
  map_smul' c x := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp [subspacePoly_eval_zero]
    · simp

lemma subspacePolyLinearMap_ker (H : Submodule (ZMod 2) K) :
    LinearMap.ker (subspacePolyLinearMap H) = H := by
  ext x
  exact subspacePoly_eval_eq_zero_iff H x

lemma finrank_range_subspacePolyLinearMap (H : Submodule (ZMod 2) K) :
    Module.finrank (ZMod 2) (LinearMap.range (subspacePolyLinearMap H)) +
      Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) K := by
  have h := LinearMap.finrank_range_add_finrank_ker (subspacePolyLinearMap H)
  rwa [subspacePolyLinearMap_ker] at h

/-- Sum of inverses over a subspace (with `0⁻¹ = 0`). -/
noncomputable def invSum (H : Submodule (ZMod 2) K) : K :=
  ∑ x ∈ subFinset H, x⁻¹

omit [DecidableEq K] [CharP K 2] in
lemma finsum_inv_eq_invSum (H : Submodule (ZMod 2) K) :
    (∑ᶠ x ∈ (H : Set K), x⁻¹) = invSum H := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite (H : Set K))]
  unfold invSum
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp [mem_subFinset]

/-- Next-to-leading coefficient `τ(H)` of the subspace polynomial `L_H`. -/
noncomputable def tau (H : Submodule (ZMod 2) K) : K :=
  (subspacePoly H).coeff (2 ^ (Module.finrank (ZMod 2) H - 1))

omit [CharP K 2] in
lemma subspacePoly_eq_X_mul_erase_zero (H : Submodule (ZMod 2) K) :
    subspacePoly H =
      Polynomial.X * ∏ h ∈ (subFinset H).erase 0, (Polynomial.X + Polynomial.C h) := by
  unfold subspacePoly
  have h0 : (0 : K) ∈ subFinset H := (mem_subFinset H 0).mpr H.zero_mem
  rw [← Finset.mul_prod_erase _ _ h0]
  simp

omit [CharP K 2] in
lemma subspacePoly_coeff_one (H : Submodule (ZMod 2) K) :
    (subspacePoly H).coeff 1 = ∏ h ∈ (subFinset H).erase 0, h := by
  rw [subspacePoly_eq_X_mul_erase_zero H, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_prod]
  refine Finset.prod_congr rfl (fun h _ => ?_)
  simp

omit [CharP K 2] in
lemma subspacePoly_coeff_one_ne_zero (H : Submodule (ZMod 2) K) :
    (subspacePoly H).coeff 1 ≠ 0 := by
  rw [subspacePoly_coeff_one]
  refine Finset.prod_ne_zero_iff.mpr (fun h hh => ?_)
  exact (Finset.mem_erase.mp hh).1

omit [CharP K 2] in
lemma subspacePoly_coeff_two (H : Submodule (ZMod 2) K) :
    (subspacePoly H).coeff 2 = (subspacePoly H).coeff 1 * invSum H := by
  set S : Finset K := (subFinset H).erase 0
  set Q : Polynomial K := ∏ h ∈ S, (Polynomial.X + Polynomial.C h)
  have hLH : subspacePoly H = Polynomial.X * Q := subspacePoly_eq_X_mul_erase_zero H
  have hc2 : (subspacePoly H).coeff 2 = Q.coeff 1 := by
    rw [hLH, Polynomial.coeff_X_mul]
  have hQ1 : Q.coeff 1 = (Polynomial.derivative Q).eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [hc2, hQ1]
  have hder : Polynomial.derivative Q =
      ∑ h ∈ S, ∏ h' ∈ S.erase h, (Polynomial.X + Polynomial.C h') := by
    rw [Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp
  rw [hder, Polynomial.eval_finsetSum]
  have hinv : invSum H = ∑ h ∈ S, h⁻¹ := by
    unfold invSum
    have h0 : (0 : K) ∈ subFinset H := (mem_subFinset H 0).mpr H.zero_mem
    rw [← Finset.add_sum_erase _ _ h0, inv_zero, zero_add]
  rw [hinv, subspacePoly_coeff_one, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun h hh => ?_)
  rw [Polynomial.eval_prod]
  have hprod : ∏ h' ∈ S.erase h, (Polynomial.X + Polynomial.C h').eval 0 =
      ∏ h' ∈ S.erase h, h' := by
    refine Finset.prod_congr rfl (fun h' _ => ?_)
    simp
  rw [hprod]
  have hh0 : h ≠ 0 := (Finset.mem_erase.mp hh).1
  have hmul : h * ∏ h' ∈ S.erase h, h' = ∏ h' ∈ S, h' := Finset.mul_prod_erase S (fun x => x) hh
  change ∏ h' ∈ S.erase h, h' = (∏ h' ∈ S, h') * h⁻¹
  rw [← hmul, mul_comm h, mul_assoc, mul_inv_cancel₀ hh0, mul_one]

omit [CharP K 2] in
lemma invSum_eq_zero_iff_coeff_two (H : Submodule (ZMod 2) K) :
    invSum H = 0 ↔ (subspacePoly H).coeff 2 = 0 := by
  rw [subspacePoly_coeff_two, mul_eq_zero]
  simp [subspacePoly_coeff_one_ne_zero H]

/-- Complement symmetry (`Lemma 2.1`): if `1 ≤ dim H < n` and `invSum H = 0`,
then `U = im L_H` has `dim U = n - dim H` and `invSum U = 0`. -/
lemma exists_complement_invSum_eq_zero (H : Submodule (ZMod 2) K)
    (h1 : 1 ≤ Module.finrank (ZMod 2) H)
    (h2 : Module.finrank (ZMod 2) H < Module.finrank (ZMod 2) K)
    (hS : invSum H = 0) :
    ∃ U : Submodule (ZMod 2) K,
      Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) K - Module.finrank (ZMod 2) H ∧
      invSum U = 0 := by
  let U : Submodule (ZMod 2) K := LinearMap.range (subspacePolyLinearMap H)
  have hdimU_add : Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) H =
      Module.finrank (ZMod 2) K := finrank_range_subspacePolyLinearMap H
  have hdimU : Module.finrank (ZMod 2) U =
      Module.finrank (ZMod 2) K - Module.finrank (ZMod 2) H := by omega
  refine ⟨U, hdimU, ?_⟩
  set n := Module.finrank (ZMod 2) K
  have hcomp_monic : ((subspacePoly U).comp (subspacePoly H)).Monic :=
    (subspacePoly_monic U).comp (subspacePoly_monic H) (by
      rw [subspacePoly_natDegree H]
      exact pow_ne_zero _ (by norm_num))
  have hcomp_deg : ((subspacePoly U).comp (subspacePoly H)).natDegree = 2 ^ n := by
    rw [Polynomial.natDegree_comp, subspacePoly_natDegree U, subspacePoly_natDegree H,
        ← pow_add, hdimU, Nat.sub_add_cancel (le_of_lt h2)]
  have hcomp_eval : ∀ x : K, ((subspacePoly U).comp (subspacePoly H)).eval x = 0 := by
    intro x
    rw [Polynomial.eval_comp, subspacePoly_eval_eq_zero_iff U]
    exact ⟨x, rfl⟩
  have hgt_nat : (Polynomial.X : Polynomial K).natDegree <
      (Polynomial.X ^ (2 ^ n) : Polynomial K).natDegree := by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    have hn2 : 2 ≤ n := by omega
    calc 1 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
  have hXqn_monic : (Polynomial.X ^ (2 ^ n) + (Polynomial.X : Polynomial K)).Monic :=
    (Polynomial.monic_X_pow (2 ^ n)).add_of_left (Polynomial.degree_lt_degree hgt_nat)
  have hXqn_deg : (Polynomial.X ^ (2 ^ n) + (Polynomial.X : Polynomial K)).natDegree = 2 ^ n := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hgt_nat, Polynomial.natDegree_X_pow]
  have hXqn_eval : ∀ x : K, (Polynomial.X ^ (2 ^ n) + (Polynomial.X : Polynomial K)).eval x = 0 := by
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : x ^ (2 ^ n) = x := by
      rw [← card_eq_two_pow_finrank]
      exact FiniteField.pow_card x
    rw [hpow, add_self_char2]
  have hcomp_eq : (subspacePoly U).comp (subspacePoly H) =
      Polynomial.X ^ (2 ^ n) + Polynomial.X := by
    have h1' := eq_prod_X_add_C_of_monic_of_eval_eq_zero hcomp_monic
      (by rw [hcomp_deg, Finset.card_univ, card_eq_two_pow_finrank])
      (fun x _ => hcomp_eval x)
    have h2' := eq_prod_X_add_C_of_monic_of_eval_eq_zero hXqn_monic
      (by rw [hXqn_deg, Finset.card_univ, card_eq_two_pow_finrank])
      (fun x _ => hXqn_eval x)
    exact h1'.trans h2'.symm
  have hcoeff2_rhs : (Polynomial.X ^ (2 ^ n) + (Polynomial.X : Polynomial K)).coeff 2 = 0 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    have hne : 2 ≠ 2 ^ n := by
      have hn2 : 2 ≤ n := by omega
      have h4 : 4 ≤ 2 ^ n := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
      omega
    simp [hne]
  have hcoeff2_lhs : ((subspacePoly U).comp (subspacePoly H)).coeff 2 =
      (subspacePoly U).coeff 1 * (subspacePoly H).coeff 2 +
      (subspacePoly U).coeff 2 * ((subspacePoly H).coeff 1) ^ 2 := by
    conv_lhs => rw [subspacePoly_eq_sum_coeff U, Polynomial.sum_comp, Polynomial.finsetSum_coeff]
    have h0_mem : 0 ∈ Finset.range (Module.finrank (ZMod 2) U + 1) := Finset.mem_range.mpr (by omega)
    have h1_mem : 1 ∈ (Finset.range (Module.finrank (ZMod 2) U + 1)).erase 0 := by
      rw [Finset.mem_erase]
      exact ⟨by norm_num, Finset.mem_range.mpr (by omega)⟩
    have hterm_zero : ∀ i ∈ Finset.range (Module.finrank (ZMod 2) U + 1), i ≠ 0 → i ≠ 1 →
        ((Polynomial.C ((subspacePoly U).coeff (2 ^ i)) * Polynomial.X ^ (2 ^ i)).comp
          (subspacePoly H)).coeff 2 = 0 := by
      intro i _ hi0 hi1
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
          Polynomial.coeff_C_mul]
      have hX : Polynomial.X ∣ subspacePoly H := by
        rw [subspacePoly_eq_X_mul_erase_zero H]
        exact dvd_mul_right _ _
      rcases hX with ⟨Q, hQ⟩
      rw [hQ, mul_pow]
      have hge4 : 4 ≤ 2 ^ i := by
        have hi2 : 2 ≤ i := by omega
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi2
      rw [Polynomial.coeff_X_pow_mul']
      have hlt : ¬ (2 ^ i ≤ 2) := by omega
      simp [hlt]
    rw [← Finset.add_sum_erase _ _ h0_mem]
    rw [← Finset.add_sum_erase _ _ h1_mem]
    have hrest : ∑ x ∈ ((Finset.range (Module.finrank (ZMod 2) U + 1)).erase 0).erase 1,
        ((Polynomial.C ((subspacePoly U).coeff (2 ^ x)) * Polynomial.X ^ (2 ^ x)).comp
          (subspacePoly H)).coeff 2 = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have h1' := Finset.mem_erase.mp hi
      have h0' := Finset.mem_erase.mp h1'.2
      exact hterm_zero i h0'.2 h0'.1 h1'.1
    rw [hrest, add_zero]
    simp only [pow_zero, pow_one, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.coeff_C_mul]
    congr 1
    have hsq2 : ((subspacePoly H) ^ 2).coeff 2 = ((subspacePoly H).coeff 1) ^ 2 := by
      rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (subspacePoly H).coeff i * (subspacePoly H).coeff j) 2]
      have hc0 : (subspacePoly H).coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, subspacePoly_eval_zero]
      simp [Finset.sum_range_succ, hc0, sq]
    rw [hsq2]
  have h2eq : (subspacePoly U).coeff 2 * ((subspacePoly H).coeff 1) ^ 2 = 0 := by
    have hH2 : (subspacePoly H).coeff 2 = 0 := (invSum_eq_zero_iff_coeff_two H).mp hS
    have hboth := congrArg (fun p : Polynomial K => p.coeff 2) hcomp_eq
    rw [hcoeff2_lhs, hcoeff2_rhs, hH2, mul_zero, zero_add] at hboth
    exact hboth
  rw [invSum_eq_zero_iff_coeff_two U]
  exact (mul_eq_zero.mp h2eq).resolve_right (pow_ne_zero 2 (subspacePoly_coeff_one_ne_zero H))

/-! ### Trace and Adjoint Duality (`Lemma 2.2`) -/

noncomputable def tr : K →ₗ[ZMod 2] ZMod 2 :=
  Algebra.trace (ZMod 2) K

/-- Frobenius `x ↦ x^2` as a `ZMod 2`-linear equivalence on `K`. -/
noncomputable def frobLinearEquiv : K ≃ₗ[ZMod 2] K :=
  LinearEquiv.ofBijective
    { toFun := fun x => x ^ 2
      map_add' := fun x y => by
        rw [add_pow_two]
        have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        simp [h2]
      map_smul' := fun c x => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
    (by
      have hinj : Function.Injective (fun x : K => x ^ 2) := by
        intro x y hxy
        have h0 : (x + y) ^ 2 = 0 := by
          rw [add_pow_two]
          have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
          simp [h2, hxy, add_self_char2]
        have hxy0 : x + y = 0 := sq_eq_zero_iff.mp h0
        have := congrArg (· + y) hxy0
        simpa [add_assoc, add_self_char2] using this
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

omit [DecidableEq K] in
lemma tr_sq (x : K) : tr (x ^ 2) = tr x := by
  unfold tr Algebra.trace
  change LinearMap.trace (ZMod 2) K (Algebra.lmul (ZMod 2) K (x ^ 2)) =
    LinearMap.trace (ZMod 2) K (Algebra.lmul (ZMod 2) K x)
  have hconj : frobLinearEquiv.conj (Algebra.lmul (ZMod 2) K x) =
      Algebra.lmul (ZMod 2) K (x ^ 2) := by
    ext y
    change (x * frobLinearEquiv.symm y) ^ 2 = x ^ 2 * y
    rw [mul_pow]
    have hsymm : (frobLinearEquiv.symm y) ^ 2 = y := frobLinearEquiv.apply_symm_apply y
    rw [hsymm]
  rw [← hconj]
  exact LinearMap.trace_conj' (Algebra.lmul (ZMod 2) K x) (frobLinearEquiv (K := K))

omit [DecidableEq K] in
lemma tr_pow_two_pow (x : K) : ∀ i : ℕ, tr (x ^ (2 ^ i)) = tr x
  | 0 => by simp
  | i + 1 => by
    rw [pow_succ, pow_mul, tr_sq, tr_pow_two_pow x i]

omit [DecidableEq K] [CharP K 2] in
lemma tr_nondegenerate (y : K) (hy : ∀ x : K, tr (x * y) = 0) : y = 0 := by
  have hnd := traceForm_nondegenerate (ZMod 2) K
  exact hnd.1 y (fun x => by
    have := hy x
    simpa [Algebra.traceForm_apply, tr, mul_comm] using this)

omit [DecidableEq K] [CharP K 2] in
lemma tr_exists_one : ∃ x : K, tr x = 1 := by
  by_contra h
  push Not at h
  have hall : ∀ x : K, tr (x * 1) = 0 := by
    intro x
    rw [mul_one]
    have hne : tr x ≠ 1 := h x
    rcases zmod2_eq_zero_or_one (tr x) with h0 | h1
    · exact h0
    · exact absurd h1 hne
  exact one_ne_zero (tr_nondegenerate 1 hall)

omit [DecidableEq K] [CharP K 2] in
lemma finrank_ker_tr :
    Module.finrank (ZMod 2) (LinearMap.ker (tr (K := K))) + 1 =
      Module.finrank (ZMod 2) K := by
  have h := LinearMap.finrank_range_add_finrank_ker (tr (K := K))
  have htop : LinearMap.range (tr (K := K)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    rcases zmod2_eq_zero_or_one z with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact tr_exists_one
  rw [htop, finrank_top, Module.finrank_self, add_comm] at h
  exact h

/-- Orthogonal complement of a subspace `U` under the trace pairing `⟨x, y⟩ = tr (x * y)`. -/
noncomputable def traceOrth (U : Submodule (ZMod 2) K) : Submodule (ZMod 2) K where
  carrier := {y : K | ∀ u ∈ U, tr (y * u) = 0}
  add_mem' := fun {a b} ha hb u hu => by
    rw [add_mul, map_add, ha u hu, hb u hu, add_zero]
  zero_mem' := fun u _ => by simp
  smul_mem' := fun c a ha u hu => by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · simpa using ha u hu

omit [DecidableEq K] [CharP K 2] in
lemma finrank_traceOrth (U : Submodule (ZMod 2) K) :
    Module.finrank (ZMod 2) (traceOrth U) + Module.finrank (ZMod 2) U =
      Module.finrank (ZMod 2) K := by
  let φ : K →ₗ[ZMod 2] (U →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun y =>
        { toFun := fun u => tr (y * u.1)
          map_add' := fun u v => by rw [Submodule.coe_add, mul_add, map_add]
          map_smul' := fun c u => by
            rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
      map_add' := fun y z => by
        ext u
        simp [add_mul]
      map_smul' := fun c y => by
        ext u
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
  have hker : LinearMap.ker φ = traceOrth U := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, φ, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Subtype.forall]
    rfl
  let Φ : K →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun y =>
        { toFun := fun x => tr (y * x)
          map_add' := fun x z => by rw [mul_add, map_add]
          map_smul' := fun c x => by
            rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
      map_add' := fun y z => by ext x; simp [add_mul]
      map_smul' := fun c y => by
        ext x
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    refine tr_nondegenerate y (fun x => ?_)
    have hx := LinearMap.congr_fun hy x
    simpa [Φ, mul_comm] using hx
  have hΦ_surj : Function.Surjective Φ := by
    have hdim : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) :=
      (Subspace.dual_finrank_eq (K := ZMod 2) (V := K)).symm
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hΦ_inj
  have hφ_surj : Function.Surjective φ := by
    intro f
    rcases Submodule.exists_isCompl U with ⟨W, hW⟩
    let proj : K →ₗ[ZMod 2] U := Submodule.projectionOnto U W hW
    rcases hΦ_surj (f.comp proj) with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    ext u
    have h1 := LinearMap.congr_fun hy u.1
    have h2 : proj u.1 = u := Submodule.projectionOnto_apply_left hW u
    simpa [φ, Φ, h2] using h1
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Subspace.dual_finrank_eq, add_comm] at hrk
  exact hrk

/-- Adjoint duality (`Lemma 2.2`): if `1 ≤ dim H < n` and `tau H = 0`,
then `A = (im L_H)⊥` has `dim A = dim H` and `invSum A = 0`. -/
lemma exists_invSum_eq_zero_of_tau_eq_zero (H : Submodule (ZMod 2) K)
    (h1 : 1 ≤ Module.finrank (ZMod 2) H)
    (h2 : Module.finrank (ZMod 2) H < Module.finrank (ZMod 2) K)
    (htau : tau H = 0) :
    ∃ A : Submodule (ZMod 2) K,
      Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) H ∧ invSum A = 0 := by
  let n := Module.finrank (ZMod 2) K
  let d := Module.finrank (ZMod 2) H
  let U : Submodule (ZMod 2) K := LinearMap.range (subspacePolyLinearMap H)
  let A : Submodule (ZMod 2) K := traceOrth U
  have hU_dim : Module.finrank (ZMod 2) U + d = n := finrank_range_subspacePolyLinearMap H
  have hA_dim : Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) U = n := finrank_traceOrth U
  have hdimA : Module.finrank (ZMod 2) A = d := by omega
  refine ⟨A, hdimA, ?_⟩
  let b : ℕ → K := fun i => (subspacePoly H).coeff (2 ^ i)
  have hb0 : b 0 ≠ 0 := by
    simpa [b] using subspacePoly_coeff_one_ne_zero H
  have hbd1 : b (d - 1) = 0 := by
    simpa [b, tau, d] using htau
  let P : Polynomial K :=
    Polynomial.C ((b 0) ^ (2 ^ d))⁻¹ *
      ∑ i ∈ Finset.range (d + 1),
        Polynomial.C ((b i) ^ (2 ^ (d - i))) * Polynomial.X ^ (2 ^ (d - i))
  have hPeval_iff : ∀ y : K, P.eval y = 0 ↔ y ∈ A := by
    intro y
    have hinv_ne : ((b 0) ^ (2 ^ d))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hb0)
    let adjY : K := ∑ i ∈ Finset.range (d + 1), (b i) ^ (2 ^ (n - i)) * y ^ (2 ^ (n - i))
    have hadj_mem : y ∈ A ↔ adjY = 0 := by
      have hstep : ∀ x : K, tr (x * adjY) = tr (y * (subspacePoly H).eval x) := by
        intro x
        rw [subspacePoly_eq_sum_coeff H, Polynomial.eval_finsetSum, Finset.mul_sum,
            Finset.mul_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi_le : i ≤ n := by
          have := Finset.mem_range.mp hi
          omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, b]
        rw [← tr_pow_two_pow (y * ((subspacePoly H).coeff (2 ^ i) * x ^ (2 ^ i))) (n - i)]
        congr 1
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_add,
            Nat.add_sub_of_le hi_le, ← card_eq_two_pow_finrank, FiniteField.pow_card]
        ring
      constructor
      · intro hyA
        refine tr_nondegenerate adjY (fun x => ?_)
        have hxu : (subspacePoly H).eval x ∈ U := ⟨x, rfl⟩
        have hyu : tr (y * (subspacePoly H).eval x) = 0 := hyA _ hxu
        rw [hstep x, hyu]
      · intro hadj0 u hu
        rcases hu with ⟨x, rfl⟩
        change tr (y * (subspacePoly H).eval x) = 0
        rw [← hstep x, hadj0, mul_zero, map_zero]
    have hadj_pow : adjY ^ (2 ^ d) =
        ∑ i ∈ Finset.range (d + 1), (b i) ^ (2 ^ (d - i)) * y ^ (2 ^ (d - i)) := by
      have hpow_sum : ∀ s : Finset ℕ, ∀ f : ℕ → K, ∀ k : ℕ,
          (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
        intro s f k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_mul, ih, sum_pow_two_char2]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← pow_mul, ← pow_succ]
      rw [hpow_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hexp : (n - i) + d = n + (d - i) := by omega
      have hpow_reduce : ∀ z : K, z ^ (2 ^ (n - i + d)) = z ^ (2 ^ (d - i)) := by
        intro z
        rw [hexp, pow_add, pow_mul, ← card_eq_two_pow_finrank, FiniteField.pow_card]
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, hpow_reduce, hpow_reduce]
    rw [hadj_mem]
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero, hinv_ne, false_or]
    rw [← hadj_pow]
    exact pow_eq_zero_iff (pow_ne_zero d (by norm_num))
  have hP_coeff_pow : ∀ j : ℕ, j ≤ d →
      P.coeff (2 ^ j) = ((b 0) ^ (2 ^ d))⁻¹ * (b (d - j)) ^ (2 ^ j) := by
    intro j hj
    simp only [P, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    congr 1
    rw [Finset.sum_eq_single (d - j)]
    · have hsub : d - (d - j) = j := Nat.sub_sub_self hj
      simp [hsub, Polynomial.coeff_X_pow]
    · intro i hi hne
      rw [Polynomial.coeff_X_pow]
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne_exp : 2 ^ j ≠ 2 ^ (d - i) := by
        intro heq
        have hjeq := Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq
        omega
      simp [hne_exp]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hP_deg_le : P.natDegree ≤ 2 ^ d := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le d i)
  have hP_coeff_top : P.coeff (2 ^ d) = 1 := by
    rw [hP_coeff_pow d le_rfl, Nat.sub_self, inv_mul_cancel₀ (pow_ne_zero _ hb0)]
  have hP_deg : P.natDegree = 2 ^ d := by
    refine le_antisymm hP_deg_le ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hP_coeff_top]
    exact one_ne_zero
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff_top]
  have hP_eq : P = subspacePoly A := by
    refine eq_prod_X_add_C_of_monic_of_eval_eq_zero hP_monic ?_ ?_
    · rw [hP_deg, card_subFinset A, hdimA]
    · intro a ha
      exact (hPeval_iff a).mpr ((mem_subFinset A a).mp ha)
  rw [invSum_eq_zero_iff_coeff_two A, ← hP_eq]
  have hc2 := hP_coeff_pow 1 h1
  simpa [hbd1] using hc2

/-! ### Scaling of subspaces and `τ(cH) = c^(2^(d-1)) τ(H)` -/

noncomputable def scaleSubspace (c : K) (H : Submodule (ZMod 2) K) : Submodule (ZMod 2) K :=
  H.map (LinearMap.mulLeft (ZMod 2) c)

omit [Fintype K] [DecidableEq K] [CharP K 2] in
lemma mem_scaleSubspace {c : K} (hc : c ≠ 0) (H : Submodule (ZMod 2) K) (x : K) :
    x ∈ scaleSubspace c H ↔ c⁻¹ * x ∈ H := by
  simp only [scaleSubspace, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [inv_mul_cancel_left₀ hc] using hh
  · intro hx
    exact ⟨c⁻¹ * x, hx, mul_inv_cancel_left₀ hc x⟩

omit [DecidableEq K] [CharP K 2] in
lemma finrank_scaleSubspace {c : K} (hc : c ≠ 0) (H : Submodule (ZMod 2) K) :
    Module.finrank (ZMod 2) (scaleSubspace c H) = Module.finrank (ZMod 2) H := by
  have hker : LinearMap.ker ((LinearMap.mulLeft (ZMod 2) c).domRestrict H) = ⊥ := by
    ext ⟨x, hx⟩
    simp [hc]
  have h := LinearMap.finrank_range_add_finrank_ker ((LinearMap.mulLeft (ZMod 2) c).domRestrict H)
  rw [hker, finrank_bot, add_zero] at h
  have hr : LinearMap.range ((LinearMap.mulLeft (ZMod 2) c).domRestrict H) = scaleSubspace c H := by
    ext x
    simp [scaleSubspace]
  rwa [hr] at h

lemma subspacePoly_scaleSubspace {c : K} (hc : c ≠ 0) (H : Submodule (ZMod 2) K) :
    subspacePoly (scaleSubspace c H) =
      Polynomial.C (c ^ (2 ^ Module.finrank (ZMod 2) H)) *
        (subspacePoly H).comp (Polynomial.C c⁻¹ * Polynomial.X) := by
  set d := Module.finrank (ZMod 2) H
  set P : Polynomial K :=
    Polynomial.C (c ^ (2 ^ d)) * (subspacePoly H).comp (Polynomial.C c⁻¹ * Polynomial.X)
  have hcomp_coeff : ∀ k : ℕ,
      P.coeff k = c ^ (2 ^ d) * (c⁻¹) ^ k * (subspacePoly H).coeff k := by
    intro k
    simp only [P, Polynomial.coeff_C_mul]
    rw [Polynomial.comp_C_mul_X_coeff]
    ring
  have hP_deg_le : P.natDegree ≤ 2 ^ d := by
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_comp, subspacePoly_natDegree H,
        Polynomial.natDegree_C_mul (inv_ne_zero hc), Polynomial.natDegree_X, mul_one]
  have hP_top : P.coeff (2 ^ d) = 1 := by
    rw [hcomp_coeff (2 ^ d), ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]
    rw [← subspacePoly_natDegree H]
    exact (subspacePoly_monic H).coeff_natDegree
  have hP_deg : P.natDegree = 2 ^ d :=
    le_antisymm hP_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hP_top]; exact one_ne_zero))
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_top]
  symm
  refine eq_prod_X_add_C_of_monic_of_eval_eq_zero hP_monic ?_ ?_
  · rw [hP_deg, card_subFinset, finrank_scaleSubspace hc H]
  · intro x hx
    have hx' : c⁻¹ * x ∈ H := (mem_scaleSubspace hc H x).mp ((mem_subFinset _ x).mp hx)
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
    rw [(subspacePoly_eval_eq_zero_iff H (c⁻¹ * x)).mpr hx', mul_zero]

lemma tau_scaleSubspace {c : K} (hc : c ≠ 0) (H : Submodule (ZMod 2) K)
    (h1 : 1 ≤ Module.finrank (ZMod 2) H) :
    tau (scaleSubspace c H) = c ^ (2 ^ (Module.finrank (ZMod 2) H - 1)) * tau H := by
  unfold tau
  rw [finrank_scaleSubspace hc H, subspacePoly_scaleSubspace hc H]
  set d := Module.finrank (ZMod 2) H
  rw [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff]
  have h2 : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
    have hd : d = (d - 1) + 1 := (Nat.sub_add_cancel h1).symm
    conv_lhs => rw [hd]
    rw [pow_succ]
    omega
  rw [h2, pow_add]
  have hinv : c ^ (2 ^ (d - 1)) * (c⁻¹) ^ (2 ^ (d - 1)) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hc, one_pow]
  calc c ^ (2 ^ (d - 1)) * c ^ (2 ^ (d - 1)) * ((subspacePoly H).coeff (2 ^ (d - 1)) * (c⁻¹) ^ (2 ^ (d - 1)))
      = c ^ (2 ^ (d - 1)) * (c ^ (2 ^ (d - 1)) * (c⁻¹) ^ (2 ^ (d - 1))) *
          (subspacePoly H).coeff (2 ^ (d - 1)) := by ring
    _ = c ^ (2 ^ (d - 1)) * (subspacePoly H).coeff (2 ^ (d - 1)) := by rw [hinv, mul_one]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
lemma scaleSubspace_one (H : Submodule (ZMod 2) K) : scaleSubspace (1 : K) H = H := by
  ext x
  simp [scaleSubspace]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
lemma scaleSubspace_mul (c₁ c₂ : K) (H : Submodule (ZMod 2) K) :
    scaleSubspace c₁ (scaleSubspace c₂ H) = scaleSubspace (c₁ * c₂) H := by
  ext x
  simp only [scaleSubspace, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨h, hh, mul_assoc c₁ c₂ h⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨c₂ * h, ⟨h, hh, rfl⟩, (mul_assoc c₁ c₂ h).symm⟩

end SubspacePoly


-- ===== Transfer.lean =====



section Transfer

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]

/-! ### Finite sets of subspaces and counts `B_d, G_d, h_d, M_d, p_d` -/

noncomputable def subFinsetDim (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K] (d : ℕ) :
    Finset (Submodule (ZMod 2) K) := by
  classical
  have : Finite (Submodule (ZMod 2) K) :=
    Finite.of_injective (fun H : Submodule (ZMod 2) K => (H : Set K)) SetLike.coe_injective
  exact (Set.toFinite {H : Submodule (ZMod 2) K | Module.finrank (ZMod 2) H = d}).toFinset

omit [DecidableEq K] [CharP K 2] in
lemma mem_subFinsetDim (d : ℕ) (H : Submodule (ZMod 2) K) :
    H ∈ subFinsetDim K d ↔ Module.finrank (ZMod 2) H = d := by
  classical
  simp [subFinsetDim]

noncomputable def subFinsetDim1 (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K] (d : ℕ) :
    Finset (Submodule (ZMod 2) K) := by
  classical
  exact (subFinsetDim K d).filter (fun H => (1 : K) ∈ H)

omit [DecidableEq K] [CharP K 2] in
lemma mem_subFinsetDim1 (d : ℕ) (H : Submodule (ZMod 2) K) :
    H ∈ subFinsetDim1 K d ↔ Module.finrank (ZMod 2) H = d ∧ (1 : K) ∈ H := by
  classical
  simp [subFinsetDim1, mem_subFinsetDim]

noncomputable def B_cnt (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K] (d : ℕ) : ℕ :=
  (subFinsetDim1 K d).card

noncomputable def G_cnt (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K] (d : ℕ) : ℕ :=
  (subFinsetDim K d).card

noncomputable def h_cnt (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    [Algebra (ZMod 2) K] (d : ℕ) (b : K) : ℕ := by
  classical
  exact ((subFinsetDim1 K d).filter (fun H => tau H = b)).card

noncomputable def M_cnt (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    [Algebra (ZMod 2) K] (d : ℕ) (b : K) : ℕ := by
  classical
  exact ((subFinsetDim K d).filter (fun H => tau H = b)).card

noncomputable def p_dist (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    [Algebra (ZMod 2) K] (d : ℕ) (b : K) : ℝ :=
  (h_cnt K d b : ℝ) / (B_cnt K d : ℝ)

/-! ### Base case `d = 1` -/

noncomputable def F2Sub (K : Type*) [Field K] [Algebra (ZMod 2) K] : Submodule (ZMod 2) K :=
  Submodule.span (ZMod 2) {(1 : K)}

omit [Fintype K] [DecidableEq K] [CharP K 2] in
lemma mem_F2Sub (x : K) : x ∈ F2Sub K ↔ x = 0 ∨ x = 1 := by
  simp only [F2Sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

omit [Fintype K] [DecidableEq K] [CharP K 2] in
lemma finrank_F2Sub : Module.finrank (ZMod 2) (F2Sub K) = 1 :=
  finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)

omit [DecidableEq K] [CharP K 2] in
lemma subFinsetDim1_one : subFinsetDim1 K 1 = {F2Sub K} := by
  ext H
  rw [mem_subFinsetDim1, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, h1⟩
    have hle : F2Sub K ≤ H := Submodule.span_le.mpr (by simpa using h1)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_F2Sub, hd])).symm
  · rintro rfl
    exact ⟨finrank_F2Sub, (mem_F2Sub (K := K) 1).mpr (Or.inr rfl)⟩

omit [DecidableEq K] [CharP K 2] in
lemma B_cnt_one : B_cnt K 1 = 1 := by
  simp [B_cnt, subFinsetDim1_one]

omit [CharP K 2] in
lemma tau_F2Sub : tau (F2Sub K) = 1 := by
  unfold tau
  rw [finrank_F2Sub]
  have hset : subFinset (F2Sub K) = {0, 1} := by
    ext x
    simp [mem_subFinset, mem_F2Sub]
  have hpoly : subspacePoly (F2Sub K) = Polynomial.X * (Polynomial.X + 1) := by
    unfold subspacePoly
    rw [hset, Finset.prod_pair (zero_ne_one : (0 : K) ≠ 1)]
    simp
  rw [hpoly, mul_add, mul_one, ← sq, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  simp

lemma p_dist_one (b : K) : p_dist K 1 b = if b = 1 then 1 else 0 := by
  classical
  unfold p_dist h_cnt
  rw [subFinsetDim1_one, B_cnt_one]
  by_cases hb : b = 1
  · subst hb
    rw [if_pos rfl, Finset.filter_singleton, if_pos tau_F2Sub]
    simp
  · have hne : tau (F2Sub K) ≠ b := by rw [tau_F2Sub]; exact Ne.symm hb
    rw [if_neg hb, Finset.filter_singleton, if_neg hne]
    simp

/-! ### Positivity and recursion for `B_cnt` -/

omit [DecidableEq K] [CharP K 2] in
lemma finrank_sup_span_singleton {H : Submodule (ZMod 2) K} {x : K} (hx : x ∉ H) :
    Module.finrank (ZMod 2) ↥(H ⊔ Submodule.span (ZMod 2) {x}) =
      Module.finrank (ZMod 2) H + 1 := by
  have hinf : H ⊓ Submodule.span (ZMod 2) {x} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rcases hy with ⟨hyH, hyspan⟩
    change y ∈ Submodule.span (ZMod 2) {x} at hyspan
    rw [Submodule.mem_span_singleton] at hyspan
    rcases hyspan with ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · exfalso; exact hx (by simpa using hyH)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq H (Submodule.span (ZMod 2) {x})
  rw [hinf, finrank_bot, add_zero] at hmod
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ H.zero_mem)
  rw [finrank_span_singleton hx0] at hmod
  exact hmod

omit [DecidableEq K] [CharP K 2] in
lemma B_cnt_pos : ∀ d : ℕ, 1 ≤ d → d ≤ Module.finrank (ZMod 2) K → 0 < B_cnt K d := by
  intro d h1 hd
  induction d with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      rw [B_cnt_one]
      norm_num
    · have hpos : 0 < B_cnt K m := ih (by omega) (by omega)
      unfold B_cnt at hpos ⊢
      rcases Finset.card_pos.mp hpos with ⟨H, hH⟩
      rcases (mem_subFinsetDim1 m H).mp hH with ⟨hdimH, h1H⟩
      have hne_top : H ≠ ⊤ := by
        intro htop
        rw [htop, finrank_top] at hdimH
        omega
      have hex : ∃ x : K, x ∉ H := by
        by_contra hall
        push Not at hall
        exact hne_top (Submodule.eq_top_iff'.mpr hall)
      rcases hex with ⟨x, hx⟩
      refine Finset.card_pos.mpr ⟨H ⊔ Submodule.span (ZMod 2) {x}, ?_⟩
      rw [mem_subFinsetDim1]
      exact ⟨by rw [finrank_sup_span_singleton hx, hdimH], Submodule.mem_sup_left h1H⟩

lemma sum_p_dist (d : ℕ) (h1 : 1 ≤ d) (hd : d ≤ Module.finrank (ZMod 2) K) :
    ∑ b : K, p_dist K d b = 1 := by
  classical
  have hBpos : (B_cnt K d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (B_cnt_pos d h1 hd))
  unfold p_dist
  rw [← Finset.sum_div]
  have hsum_nat : ∑ b : K, h_cnt K d b = B_cnt K d := by
    unfold h_cnt B_cnt
    rw [← Finset.card_biUnion]
    · congr 1
      ext H
      simp
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro H hH1 hH2
      simp only [Finset.mem_filter] at hH1 hH2
      exact hne (hH1.2.symm.trans hH2.2)
  have hsum_real : ∑ b : K, (h_cnt K d b : ℝ) = (B_cnt K d : ℝ) := by
    rw [← Nat.cast_sum, hsum_nat]
  rw [hsum_real, div_self hBpos]

omit [DecidableEq K] [CharP K 2] in
/-- Exact Gaussian-binomial step: `2^d * (2^d - 1) * B_{d+1} = (q - 2^d) * B_d`. -/
lemma B_cnt_succ (d : ℕ) :
    2 ^ d * (2 ^ d - 1) * B_cnt K (d + 1) = (Fintype.card K - 2 ^ d) * B_cnt K d := by
  classical
  set S_d := subFinsetDim1 K d
  set S_d1 := subFinsetDim1 K (d + 1)
  -- Double count pairs (H, W) ∈ S_d × S_d1 with H ≤ W.
  -- 1. For each fixed H ∈ S_d: 2^d * #{W ∈ S_d1 | H ≤ W} = q - 2^d.
  have hfiber_H : ∀ H ∈ S_d,
      2 ^ d * (S_d1.filter (fun W => H ≤ W)).card = Fintype.card K - 2 ^ d := by
    intro H hH
    rcases (mem_subFinsetDim1 d H).mp hH with ⟨hdimH, h1H⟩
    set Wset := S_d1.filter (fun W => H ≤ W)
    -- Map x ∈ K \ H to H ⊔ span {x} ∈ Wset; each W ∈ Wset has fiber W \ H of size 2^d.
    have hcard_compl : (Finset.univ \ subFinset H).card = Fintype.card K - 2 ^ d := by
      rw [Finset.card_sdiff, Finset.inter_univ, card_subFinset H, hdimH, Finset.card_univ]
    rw [← hcard_compl]
    have hmaps : ∀ x ∈ Finset.univ \ subFinset H,
        H ⊔ Submodule.span (ZMod 2) {x} ∈ Wset := by
      intro x hx
      have hxH : x ∉ H := by
        have := (Finset.mem_sdiff.mp hx).2
        rwa [mem_subFinset] at this
      simp only [Wset, S_d1, Finset.mem_filter, mem_subFinsetDim1]
      exact ⟨⟨by rw [finrank_sup_span_singleton hxH, hdimH], Submodule.mem_sup_left h1H⟩,
             le_sup_left⟩
    have hfiber_card : ∀ W ∈ Wset,
        ((Finset.univ \ subFinset H).filter (fun x => H ⊔ Submodule.span (ZMod 2) {x} = W)).card =
          2 ^ d := by
      intro W hW
      simp only [Wset, S_d1, Finset.mem_filter, mem_subFinsetDim1] at hW
      rcases hW with ⟨⟨hdimW, _⟩, hHW⟩
      have hset_eq :
          (Finset.univ \ subFinset H).filter (fun x => H ⊔ Submodule.span (ZMod 2) {x} = W) =
            subFinset W \ subFinset H := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_subFinset]
        constructor
        · rintro ⟨hxH, rfl⟩
          exact ⟨Submodule.mem_sup_right (Submodule.subset_span rfl), hxH⟩
        · rintro ⟨hxW, hxH⟩
          refine ⟨hxH, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
          · exact sup_le hHW (Submodule.span_le.mpr (by simpa using hxW))
          · rw [finrank_sup_span_singleton hxH, hdimH, hdimW]
      rw [hset_eq, Finset.card_sdiff]
      have hsub : subFinset H ⊆ subFinset W := fun x hx =>
        (mem_subFinset W x).mpr (hHW ((mem_subFinset H x).mp hx))
      rw [Finset.inter_eq_left.mpr hsub, card_subFinset W, card_subFinset H, hdimW, hdimH, pow_succ]
      omega
    have hpart := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hpart, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul, mul_comm]
  -- 2. For each fixed W ∈ S_d1: #{H ∈ S_d | H ≤ W} = 2^d - 1.
  have hfiber_W : ∀ W ∈ S_d1, (S_d.filter (fun H => H ≤ W)).card = 2 ^ d - 1 := by
    intro W hW
    rcases (mem_subFinsetDim1 (d + 1) W).mp hW with ⟨hdimW, h1W⟩
    -- Nonzero functionals φ : W →ₗ[ZMod 2] ZMod 2 vanishing at ⟨1, h1W⟩.
    have : Finite (W →ₗ[ZMod 2] ZMod 2) :=
      Finite.of_injective (fun φ => (φ : W → ZMod 2)) DFunLike.coe_injective
    let : Fintype (W →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
    let ev1 : (W →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun φ => φ ⟨1, h1W⟩
        map_add' := fun φ₁ φ₂ => rfl
        map_smul' := fun c φ => rfl }
    have hev1_surj : Function.Surjective ev1 := by
      let L1 : Submodule (ZMod 2) W := Submodule.span (ZMod 2) {(⟨1, h1W⟩ : W)}
      rcases Submodule.exists_isCompl L1 with ⟨W', hW'⟩
      let proj : W →ₗ[ZMod 2] L1 := Submodule.projectionOnto L1 W' hW'
      have hne : (⟨1, h1W⟩ : W) ≠ 0 := by
        intro h0
        exact one_ne_zero (congrArg Subtype.val h0)
      let b1 : Module.Basis (Fin 1) (ZMod 2) L1 :=
        Module.Basis.singleton (Fin 1) (ZMod 2) |>.map
          (LinearEquiv.ofBijective
            { toFun := fun c : ZMod 2 => ⟨c • (⟨1, h1W⟩ : W), Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩
              map_add' := fun a b => Subtype.ext (add_smul a b _)
              map_smul' := fun a b => Subtype.ext (mul_smul a b _) }
            (by
              have hinj : Function.Injective (fun c : ZMod 2 =>
                  (⟨c • (⟨1, h1W⟩ : W), Submodule.mem_span_singleton.mpr ⟨c, rfl⟩⟩ : L1)) := by
                intro a b hab
                have hab' := congrArg Subtype.val hab
                rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
                rcases zmod2_eq_zero_or_one b with rfl | rfl
                · rfl
                · exfalso; simp only [zero_smul, one_smul] at hab'; exact hne hab'.symm
                · exfalso; simp only [zero_smul, one_smul] at hab'; exact hne hab'
                · rfl
              exact ⟨hinj, fun y => by
                rcases Submodule.mem_span_singleton.mp y.2 with ⟨c, hc⟩
                exact ⟨c, Subtype.ext hc⟩⟩))
      let φ1 : W →ₗ[ZMod 2] ZMod 2 := (b1.coord 0).comp proj
      have hφ1 : φ1 ⟨1, h1W⟩ = 1 := by
        have hmem1 : (⟨1, h1W⟩ : W) ∈ L1 := Submodule.subset_span rfl
        have hp : proj ⟨1, h1W⟩ = ⟨⟨1, h1W⟩, hmem1⟩ :=
          Submodule.projectionOnto_apply_left hW' ⟨⟨1, h1W⟩, hmem1⟩
        have hb0 : b1 0 = ⟨⟨1, h1W⟩, hmem1⟩ := by
          simp [b1]
        change (b1.coord 0) (proj ⟨1, h1W⟩) = 1
        rw [hp, ← hb0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      intro z
      rcases zmod2_eq_zero_or_one z with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨φ1, hφ1⟩
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ev1) = d := by
      have hrk := LinearMap.finrank_range_add_finrank_ker ev1
      rw [LinearMap.range_eq_top.mpr hev1_surj, finrank_top, Module.finrank_self,
          Subspace.dual_finrank_eq, hdimW] at hrk
      omega
    let : Fintype (LinearMap.ker ev1) := Fintype.ofFinite _
    have hker_card : (Finset.univ.filter (fun φ : W →ₗ[ZMod 2] ZMod 2 => φ ⟨1, h1W⟩ = 0 ∧ φ ≠ 0)).card =
        2 ^ d - 1 := by
      have h1 : (Finset.univ.filter (fun φ : W →ₗ[ZMod 2] ZMod 2 => φ ⟨1, h1W⟩ = 0)).card = 2 ^ d := by
        have hc : (Finset.univ.filter (fun φ : W →ₗ[ZMod 2] ZMod 2 => φ ∈ LinearMap.ker ev1)).card =
            Fintype.card (LinearMap.ker ev1) := by
          rw [Fintype.card_subtype]
        have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker ev1)
        simp only [ZMod.card, hker_dim] at hpow
        simpa [LinearMap.mem_ker, ev1] using hc.trans hpow
      have hset : Finset.univ.filter (fun φ : W →ₗ[ZMod 2] ZMod 2 => φ ⟨1, h1W⟩ = 0 ∧ φ ≠ 0) =
          (Finset.univ.filter (fun φ : W →ₗ[ZMod 2] ZMod 2 => φ ⟨1, h1W⟩ = 0)).erase 0 := by
        ext φ
        simp [and_comm]
      rw [hset, Finset.card_erase_of_mem (by simp), h1]
    rw [← hker_card]
    -- Bijection between nonzero φ ∈ ker ev1 and H ∈ S_d with H ≤ W via φ ↦ (ker φ).map W.subtype.
    symm
    refine Finset.card_bij
      (fun φ _ => (LinearMap.ker φ).map W.subtype) ?_ ?_ ?_
    · intro φ hφ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      rcases hφ with ⟨hφ1, hφne⟩
      simp only [S_d, Finset.mem_filter, mem_subFinsetDim1]
      have hsurj : Function.Surjective φ := by
        have hex : ∃ w : W, φ w ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hφne (LinearMap.ext hall)
        rcases hex with ⟨w, hw⟩
        intro z
        rcases zmod2_eq_zero_or_one z with rfl | rfl
        · exact ⟨0, map_zero φ⟩
        · refine ⟨w, ?_⟩
          rcases zmod2_eq_zero_or_one (φ w) with h0 | h1'
          · exact absurd h0 hw
          · exact h1'
      have hdim_ker : Module.finrank (ZMod 2) (LinearMap.ker φ) = d := by
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdimW] at hrk
        omega
      refine ⟨⟨?_, ?_⟩, Submodule.map_subtype_le W _⟩
      · rw [Submodule.finrank_map_subtype_eq, hdim_ker]
      · exact ⟨⟨1, h1W⟩, hφ1, rfl⟩
    · intro φ₁ hφ₁ φ₂ hφ₂ heq
      ext w
      have hmem_iff : ∀ u : W, φ₁ u = 0 ↔ φ₂ u = 0 := by
        intro u
        have h1' : (u : K) ∈ (LinearMap.ker φ₁).map W.subtype ↔
            (u : K) ∈ (LinearMap.ker φ₂).map W.subtype := by rw [heq]
        simpa [Submodule.mem_map, LinearMap.mem_ker] using h1'
      rcases zmod2_eq_zero_or_one (φ₁ w) with h0 | h1'
      · rw [h0, (hmem_iff w).mp h0]
      · rw [h1']
        rcases zmod2_eq_zero_or_one (φ₂ w) with h20 | h21
        · exfalso
          have := (hmem_iff w).mpr h20
          rw [h1'] at this
          exact one_ne_zero this
        · exact h21.symm
    · intro H hH
      simp only [S_d, Finset.mem_filter, mem_subFinsetDim1] at hH
      rcases hH with ⟨⟨hdimH, h1H⟩, hHW⟩
      let Hsub : Submodule (ZMod 2) W := H.comap W.subtype
      have hHsub_map : Hsub.map W.subtype = H :=
        Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
      have hdimHsub : Module.finrank (ZMod 2) Hsub = d := by
        have h := Submodule.finrank_map_subtype_eq W Hsub
        rw [hHsub_map, hdimH] at h
        exact h.symm
      rcases Submodule.exists_isCompl Hsub with ⟨L, hL⟩
      have hdimL : Module.finrank (ZMod 2) L = 1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq Hsub L
        rw [hL.sup_eq_top, hL.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimW, hdimHsub] at h
        omega
      let bL : Module.Basis (Fin 1) (ZMod 2) L :=
        (Module.finBasis (ZMod 2) L).reindex (finCongr hdimL)
      let projL : W →ₗ[ZMod 2] L := Submodule.projectionOnto L Hsub hL.symm
      let φ : W →ₗ[ZMod 2] ZMod 2 := (bL.coord 0).comp projL
      have hkerφ : LinearMap.ker φ = Hsub := by
        ext w
        simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply]
        constructor
        · intro hw
          have hpw0 : projL w = 0 := by
            rw [← bL.linearCombination_repr (projL w)]
            have h0 : bL.repr (projL w) 0 = 0 := hw
            have hall : bL.repr (projL w) = 0 :=
              Finsupp.ext (fun i => by fin_cases i; exact h0)
            rw [hall, map_zero]
          have hw_top : w ∈ Hsub ⊔ L := by rw [hL.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hw_top with ⟨h', hh', l', hl', rfl⟩
          have hpl : projL (h' + l') = ⟨l', hl'⟩ := by
            rw [map_add, Submodule.projectionOnto_apply_right hL.symm ⟨h', hh'⟩,
                Submodule.projectionOnto_apply_left hL.symm ⟨l', hl'⟩, zero_add]
          rw [hpl] at hpw0
          have hl0 : l' = 0 := congrArg Subtype.val hpw0
          simpa [hl0] using hh'
        · intro hw
          have hpw0 : projL w = 0 := Submodule.projectionOnto_apply_right hL.symm ⟨w, hw⟩
          rw [hpw0, map_zero]
      refine ⟨φ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · change (⟨1, h1W⟩ : W) ∈ LinearMap.ker φ
          rw [hkerφ]
          exact h1H
        · intro hφ0
          have hker_top : LinearMap.ker φ = ⊤ := by rw [hφ0]; exact LinearMap.ker_zero
          rw [hkerφ] at hker_top
          rw [hker_top, finrank_top, hdimW] at hdimHsub
          omega
      · rw [hkerφ, hHsub_map]
  -- 3. Combine the two double counts!
  have hdouble :
      ∑ H ∈ S_d, (S_d1.filter (fun W => H ≤ W)).card =
        ∑ W ∈ S_d1, (S_d.filter (fun H => H ≤ W)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hLHS : 2 ^ d * ∑ H ∈ S_d, (S_d1.filter (fun W => H ≤ W)).card =
      (Fintype.card K - 2 ^ d) * B_cnt K d := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hfiber_H, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have hRHS : ∑ W ∈ S_d1, (S_d.filter (fun H => H ≤ W)).card =
      (2 ^ d - 1) * B_cnt K (d + 1) := by
    rw [Finset.sum_congr rfl hfiber_W, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  rw [← hLHS, hdouble, hRHS, mul_assoc]

/-! ### Counting formulas (`Lemma 2.3`) -/

lemma M_cnt_zero (d : ℕ) (h1 : 1 ≤ d) :
    (2 ^ d - 1) * M_cnt K d 0 = (Fintype.card K - 1) * h_cnt K d 0 := by
  classical
  set S0 := (subFinsetDim K d).filter (fun H => tau H = 0)
  set S10 := (subFinsetDim1 K d).filter (fun H => tau H = 0)
  set Kstar : Finset K := Finset.univ.erase 0
  have hdouble :
      ∑ H ∈ S0, ((subFinset H).erase 0).card =
        ∑ v ∈ Kstar, (S0.filter (fun H => v ∈ H)).card := by
    have hL : ∀ H ∈ S0, ((subFinset H).erase 0).card =
        ∑ v ∈ Kstar, if v ∈ H then 1 else 0 := by
      intro H _
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp [Kstar, mem_subFinset, and_comm]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.card_filter]
  have hLHS : ∑ H ∈ S0, ((subFinset H).erase 0).card = (2 ^ d - 1) * M_cnt K d 0 := by
    have hcard : ∀ H ∈ S0, ((subFinset H).erase 0).card = 2 ^ d - 1 := by
      intro H hH
      have hdimH : Module.finrank (ZMod 2) H = d :=
        (mem_subFinsetDim d H).mp (Finset.mem_filter.mp hH).1
      rw [Finset.card_erase_of_mem ((mem_subFinset H 0).mpr H.zero_mem), card_subFinset H, hdimH]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have hRHS : ∑ v ∈ Kstar, (S0.filter (fun H => v ∈ H)).card =
      (Fintype.card K - 1) * h_cnt K d 0 := by
    have hfiber : ∀ v ∈ Kstar, (S0.filter (fun H => v ∈ H)).card = h_cnt K d 0 := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      unfold h_cnt
      refine Finset.card_bij (fun H _ => scaleSubspace v⁻¹ H) ?_ ?_ ?_
      · intro H hH
        simp only [S0, Finset.mem_filter, mem_subFinsetDim] at hH
        rcases hH with ⟨⟨hdimH, htauH⟩, hvH⟩
        simp only [Finset.mem_filter, mem_subFinsetDim1]
        refine ⟨⟨by rw [finrank_scaleSubspace (inv_ne_zero hv0), hdimH], ?_⟩, ?_⟩
        · rw [mem_scaleSubspace (inv_ne_zero hv0), inv_inv, mul_one]
          exact hvH
        · rw [tau_scaleSubspace (inv_ne_zero hv0) H (by omega), htauH, mul_zero]
      · intro H₁ _ H₂ _ heq
        have h := congrArg (scaleSubspace v) heq
        simpa [scaleSubspace_mul, mul_inv_cancel₀ hv0, scaleSubspace_one] using h
      · intro W hW
        simp only [Finset.mem_filter, mem_subFinsetDim1] at hW
        rcases hW with ⟨⟨hdimW, h1W⟩, htauW⟩
        refine ⟨scaleSubspace v W, ?_, ?_⟩
        · simp only [S0, Finset.mem_filter, mem_subFinsetDim]
          refine ⟨⟨by rw [finrank_scaleSubspace hv0, hdimW], ?_⟩, ?_⟩
          · rw [tau_scaleSubspace hv0 W (by omega), htauW, mul_zero]
          · rw [mem_scaleSubspace hv0, inv_mul_cancel₀ hv0]
            exact h1W
        · rw [scaleSubspace_mul, inv_mul_cancel₀ hv0, scaleSubspace_one]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    have hKs : Kstar.card = Fintype.card K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    rw [hKs]
  rw [← hLHS, hdouble, hRHS]

omit [CharP K 2] in
lemma G_cnt_eq (d : ℕ) :
    (2 ^ d - 1) * G_cnt K d = (Fintype.card K - 1) * B_cnt K d := by
  classical
  set S := subFinsetDim K d
  set Kstar : Finset K := Finset.univ.erase 0
  have hdouble :
      ∑ H ∈ S, ((subFinset H).erase 0).card =
        ∑ v ∈ Kstar, (S.filter (fun H => v ∈ H)).card := by
    have hL : ∀ H ∈ S, ((subFinset H).erase 0).card =
        ∑ v ∈ Kstar, if v ∈ H then 1 else 0 := by
      intro H _
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp [Kstar, mem_subFinset, and_comm]
    rw [Finset.sum_congr rfl hL, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.card_filter]
  have hLHS : ∑ H ∈ S, ((subFinset H).erase 0).card = (2 ^ d - 1) * G_cnt K d := by
    have hcard : ∀ H ∈ S, ((subFinset H).erase 0).card = 2 ^ d - 1 := by
      intro H hH
      have hdimH : Module.finrank (ZMod 2) H = d := (mem_subFinsetDim d H).mp hH
      rw [Finset.card_erase_of_mem ((mem_subFinset H 0).mpr H.zero_mem), card_subFinset H, hdimH]
    rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have hRHS : ∑ v ∈ Kstar, (S.filter (fun H => v ∈ H)).card =
      (Fintype.card K - 1) * B_cnt K d := by
    have hfiber : ∀ v ∈ Kstar, (S.filter (fun H => v ∈ H)).card = B_cnt K d := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      unfold B_cnt
      refine Finset.card_bij (fun H _ => scaleSubspace v⁻¹ H) ?_ ?_ ?_
      · intro H hH
        simp only [S, Finset.mem_filter, mem_subFinsetDim] at hH
        rw [mem_subFinsetDim1]
        refine ⟨by rw [finrank_scaleSubspace (inv_ne_zero hv0), hH.1], ?_⟩
        rw [mem_scaleSubspace (inv_ne_zero hv0), inv_inv, mul_one]
        exact hH.2
      · intro H₁ _ H₂ _ heq
        have h := congrArg (scaleSubspace v) heq
        simpa [scaleSubspace_mul, mul_inv_cancel₀ hv0, scaleSubspace_one] using h
      · intro W hW
        rcases (mem_subFinsetDim1 d W).mp hW with ⟨hdimW, h1W⟩
        refine ⟨scaleSubspace v W, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, mem_subFinsetDim]
          refine ⟨by rw [finrank_scaleSubspace hv0, hdimW], ?_⟩
          rw [mem_scaleSubspace hv0, inv_mul_cancel₀ hv0]
          exact h1W
        · rw [scaleSubspace_mul, inv_mul_cancel₀ hv0, scaleSubspace_one]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    have hKs : Kstar.card = Fintype.card K - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    rw [hKs]
  rw [← hLHS, hdouble, hRHS]

omit [DecidableEq K] in
lemma pow_two_pow_bijective (i : ℕ) : Function.Bijective (fun x : K => x ^ (2 ^ i)) := by
  induction i with
  | zero =>
    simp
  | succ i ih =>
    have hsq : Function.Bijective (fun x : K => x ^ 2) := frobLinearEquiv.bijective
    have hcomp : (fun x : K => x ^ (2 ^ (i + 1))) = (fun x : K => x ^ 2) ∘ (fun x : K => x ^ (2 ^ i)) := by
      ext x
      simp [pow_succ, pow_mul]
    rw [hcomp]
    exact hsq.comp ih

lemma M_cnt_eq_of_ne_zero (d : ℕ) (h1 : 1 ≤ d) {b₁ b₂ : K} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    M_cnt K d b₁ = M_cnt K d b₂ := by
  classical
  rcases (pow_two_pow_bijective (K := K) (d - 1)).2 (b₂ * b₁⁻¹) with ⟨c, hc⟩
  dsimp only at hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero _ (by norm_num))] at hc
    exact mul_ne_zero hb₂ (inv_ne_zero hb₁) hc.symm
  unfold M_cnt
  refine Finset.card_bij (fun H _ => scaleSubspace c H) ?_ ?_ ?_
  · intro H hH
    simp only [Finset.mem_filter, mem_subFinsetDim] at hH ⊢
    refine ⟨by rw [finrank_scaleSubspace hc0, hH.1], ?_⟩
    rw [tau_scaleSubspace hc0 H (by omega), hH.1, hH.2, hc, inv_mul_cancel_right₀ hb₁]
  · intro H₁ _ H₂ _ heq
    have h := congrArg (scaleSubspace c⁻¹) heq
    simpa [scaleSubspace_mul, inv_mul_cancel₀ hc0, scaleSubspace_one] using h
  · intro W hW
    simp only [Finset.mem_filter, mem_subFinsetDim] at hW
    refine ⟨scaleSubspace c⁻¹ W, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_subFinsetDim]
      refine ⟨by rw [finrank_scaleSubspace (inv_ne_zero hc0), hW.1], ?_⟩
      rw [tau_scaleSubspace (inv_ne_zero hc0) W (by omega), hW.1, hW.2, inv_pow, hc]
      field_simp [hb₁, hb₂]
    · rw [scaleSubspace_mul, mul_inv_cancel₀ hc0, scaleSubspace_one]

lemma M_cnt_ne_zero (d : ℕ) (h1 : 1 ≤ d) {b : K} (hb : b ≠ 0) :
    (2 ^ d - 1) * M_cnt K d b + h_cnt K d 0 = B_cnt K d := by
  classical
  have hsum_M : ∑ x : K, M_cnt K d x = G_cnt K d := by
    unfold M_cnt G_cnt
    rw [← Finset.card_biUnion]
    · congr 1; ext H; simp
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro H h1' h2'
      simp only [Finset.mem_filter] at h1' h2'
      exact hne (h1'.2.symm.trans h2'.2)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at hsum_M
  have hconst : ∑ x ∈ Finset.univ.erase (0 : K), M_cnt K d x =
      (Fintype.card K - 1) * M_cnt K d b := by
    have hcongr : ∀ x ∈ Finset.univ.erase (0 : K), M_cnt K d x = M_cnt K d b :=
      fun x hx => M_cnt_eq_of_ne_zero d h1 (Finset.mem_erase.mp hx).1 hb
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  rw [hconst] at hsum_M
  have hG := G_cnt_eq (K := K) d
  have hM0 := M_cnt_zero (K := K) d h1
  have hmul : (Fintype.card K - 1) * ((2 ^ d - 1) * M_cnt K d b + h_cnt K d 0) =
      (Fintype.card K - 1) * B_cnt K d := by
    calc (Fintype.card K - 1) * ((2 ^ d - 1) * M_cnt K d b + h_cnt K d 0)
        = (2 ^ d - 1) * ((Fintype.card K - 1) * M_cnt K d b) + (Fintype.card K - 1) * h_cnt K d 0 := by ring
      _ = (2 ^ d - 1) * ((Fintype.card K - 1) * M_cnt K d b) + (2 ^ d - 1) * M_cnt K d 0 := by rw [hM0]
      _ = (2 ^ d - 1) * (M_cnt K d 0 + (Fintype.card K - 1) * M_cnt K d b) := by ring
      _ = (2 ^ d - 1) * G_cnt K d := by rw [hsum_M]
      _ = (Fintype.card K - 1) * B_cnt K d := hG
  have hq1 : 0 < Fintype.card K - 1 := by
    have hcard : 2 ≤ Fintype.card K := Fintype.one_lt_card
    omega
  exact Nat.eq_of_mul_eq_mul_left hq1 hmul

/-! ### Additive character `ψ` and Artin–Schreier map `φ(x) = x^2 + x` -/

noncomputable def psi (x : K) : ℝ :=
  if tr x = 0 then 1 else -1

omit [Fintype K] [DecidableEq K] [CharP K 2] in
lemma psi_zero : psi (0 : K) = 1 := by
  simp [psi]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
lemma psi_add (x y : K) : psi (x + y) = psi x * psi y := by
  unfold psi
  rw [map_add]
  rcases zmod2_eq_zero_or_one (tr x) with hx | hx <;>
  rcases zmod2_eq_zero_or_one (tr y) with hy | hy <;>
  simp [hx, hy]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [h11]

omit [DecidableEq K] in
lemma psi_sq (x : K) : psi (x ^ 2) = psi x := by
  simp [psi, tr_sq]

omit [DecidableEq K] in
lemma psi_pow_two_pow (x : K) (i : ℕ) : psi (x ^ (2 ^ i)) = psi x := by
  simp [psi, tr_pow_two_pow]

omit [Fintype K] [DecidableEq K] [CharP K 2] in
lemma psi_mul_self (x : K) : psi x * psi x = 1 := by
  unfold psi
  split_ifs <;> norm_num

omit [DecidableEq K] [CharP K 2] in
lemma sum_psi_univ : ∑ x : K, psi x = 0 := by
  rcases tr_exists_one (K := K) with ⟨a, ha⟩
  have hpa : psi a = -1 := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [psi, ha, h10]
  have hshift : ∑ x : K, psi (x + a) = ∑ x : K, psi x :=
    Fintype.sum_equiv (Equiv.addRight a) (fun x => psi (x + a)) (fun x => psi x) (fun _ => rfl)
  have hneg : ∑ x : K, psi (x + a) = -(∑ x : K, psi x) := by
    simp only [psi_add, hpa, mul_neg, mul_one, Finset.sum_neg_distrib]
  linarith

omit [CharP K 2] in
lemma sum_psi_erase_zero : ∑ x ∈ Finset.univ.erase (0 : K), psi x = -1 := by
  have h := sum_psi_univ (K := K)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), psi_zero] at h
  linarith

omit [DecidableEq K] [CharP K 2] in
lemma sum_psi_subspace_of_le (V : Submodule (ZMod 2) K) (hV : V ≤ LinearMap.ker (tr (K := K))) :
    ∑ v ∈ subFinset V, psi v = (2 ^ Module.finrank (ZMod 2) V : ℝ) := by
  have hall : ∀ v ∈ subFinset V, psi v = 1 := by
    intro v hv
    have hv' : tr v = 0 := hV ((mem_subFinset V v).mp hv)
    simp [psi, hv']
  rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one, card_subFinset V]
  norm_cast

omit [DecidableEq K] [CharP K 2] in
lemma sum_psi_subspace_of_not_le (V : Submodule (ZMod 2) K)
    (hV : ¬ V ≤ LinearMap.ker (tr (K := K))) :
    ∑ v ∈ subFinset V, psi v = 0 := by
  have hex : ∃ a ∈ V, tr a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hV hall
  rcases hex with ⟨a, haV, ha⟩
  have hpa : psi a = -1 := by simp [psi, ha]
  have hshift : ∑ v ∈ subFinset V, psi (v + a) = ∑ v ∈ subFinset V, psi v := by
    refine Finset.sum_bij (fun v _ => v + a) ?_ ?_ ?_ ?_
    · intro v hv
      exact (mem_subFinset V _).mpr (V.add_mem ((mem_subFinset V v).mp hv) haV)
    · intro v₁ _ v₂ _ h
      exact add_right_cancel h
    · intro v hv
      refine ⟨v - a, (mem_subFinset V _).mpr (V.sub_mem ((mem_subFinset V v).mp hv) haV), ?_⟩
      simp
    · intro v _
      rfl
  have hneg : ∑ v ∈ subFinset V, psi (v + a) = -(∑ v ∈ subFinset V, psi v) := by
    simp only [psi_add, hpa, mul_neg, mul_one, Finset.sum_neg_distrib]
  linarith

/-- Artin–Schreier linear map `φ(x) = x^2 + x`. -/
noncomputable def asMap : K →ₗ[ZMod 2] K where
  toFun x := x ^ 2 + x
  map_add' x y := by
    rw [add_pow_two]
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    simp only [h2, zero_mul, add_zero]
    ring
  map_smul' c x := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

omit [Fintype K] [DecidableEq K] in
lemma asMap_ker : LinearMap.ker (asMap (K := K)) = F2Sub K := by
  ext x
  rw [LinearMap.mem_ker, mem_F2Sub]
  change x ^ 2 + x = 0 ↔ x = 0 ∨ x = 1
  have hfac : x ^ 2 + x = x * (x + 1) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (rfl | hx1)
    · exact Or.inl rfl
    · right
      have := congrArg (· + 1) hx1
      simpa [add_assoc, add_self_char2] using this
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (add_self_char2 1)

omit [DecidableEq K] in
lemma asMap_range : LinearMap.range (asMap (K := K)) = LinearMap.ker (tr (K := K)) := by
  have hle : LinearMap.range (asMap (K := K)) ≤ LinearMap.ker (tr (K := K)) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change tr (x ^ 2 + x) = 0
    rw [map_add, tr_sq]
    exact CharTwo.add_self_eq_zero (tr x)
  have hdim_range : Module.finrank (ZMod 2) (LinearMap.range (asMap (K := K))) + 1 =
      Module.finrank (ZMod 2) K := by
    have h := LinearMap.finrank_range_add_finrank_ker (asMap (K := K))
    rwa [asMap_ker, finrank_F2Sub] at h
  have hdim_ker : Module.finrank (ZMod 2) (LinearMap.ker (tr (K := K))) + 1 =
      Module.finrank (ZMod 2) K := finrank_ker_tr
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

lemma tau_asMap {d : ℕ} (hd : 1 ≤ d) (H : Submodule (ZMod 2) K)
    (hdimH : Module.finrank (ZMod 2) H = d + 1) (h1H : (1 : K) ∈ H) :
    Module.finrank (ZMod 2) (H.map asMap) = d ∧
      H.map asMap ≤ LinearMap.ker (tr (K := K)) ∧
      tau H = 1 + tau (H.map asMap) := by
  set V : Submodule (ZMod 2) K := H.map asMap
  have hF2_le : F2Sub K ≤ H := Submodule.span_le.mpr (by simpa using h1H)
  have hker_restrict : LinearMap.ker (asMap.domRestrict H) = (F2Sub K).comap H.subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.coe_subtype]
    have := LinearMap.mem_ker (f := asMap (K := K)) (y := x)
    rw [asMap_ker] at this
    exact this.symm
  have hdim_ker : Module.finrank (ZMod 2) (LinearMap.ker (asMap.domRestrict H)) = 1 := by
    rw [hker_restrict]
    have h := Submodule.finrank_map_subtype_eq H ((F2Sub K).comap H.subtype)
    rw [Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype]), finrank_F2Sub] at h
    exact h.symm
  have hrange_restrict : LinearMap.range (asMap.domRestrict H) = V := by
    ext y
    simp [V, Submodule.mem_map]
  have hdimV : Module.finrank (ZMod 2) V = d := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (asMap.domRestrict H)
    rw [hrange_restrict, hdim_ker, hdimH] at hrk
    omega
  have hV_le : V ≤ LinearMap.ker (tr (K := K)) := by
    rw [← asMap_range]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  refine ⟨hdimV, hV_le, ?_⟩
  -- Prove subspacePoly H = (subspacePoly V).comp (X^2 + X).
  set P : Polynomial K := (subspacePoly V).comp (Polynomial.X ^ 2 + Polynomial.X)
  have hX2X_monic : (Polynomial.X ^ 2 + (Polynomial.X : Polynomial K)).Monic := by
    have hlt : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ 2 : Polynomial K).natDegree := by
      simp
    exact (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hlt)
  have hX2X_deg : (Polynomial.X ^ 2 + (Polynomial.X : Polynomial K)).natDegree = 2 := by
    have hlt : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ 2 : Polynomial K).natDegree := by
      simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP_monic : P.Monic :=
    (subspacePoly_monic V).comp hX2X_monic (by rw [hX2X_deg]; norm_num)
  have hP_deg : P.natDegree = 2 ^ (d + 1) := by
    rw [Polynomial.natDegree_comp, subspacePoly_natDegree V, hdimV, hX2X_deg, pow_succ]
  have hP_eq : P = subspacePoly H := by
    refine eq_prod_X_add_C_of_monic_of_eval_eq_zero hP_monic ?_ ?_
    · rw [hP_deg, card_subFinset H, hdimH]
    · intro h hh
      rw [Polynomial.eval_comp, subspacePoly_eval_eq_zero_iff V]
      have hh' : h ∈ H := (mem_subFinset H h).mp hh
      refine ⟨h, hh', ?_⟩
      simp [asMap]
  -- Extract coefficient of X^(2^d) in P = subspacePoly H.
  unfold tau
  rw [hdimH, hdimV, Nat.add_sub_cancel, ← hP_eq]
  simp only [P]
  rw [subspacePoly_eq_sum_coeff V, hdimV, Polynomial.sum_comp, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (d + 1),
      ((Polynomial.C ((subspacePoly V).coeff (2 ^ i)) * Polynomial.X ^ (2 ^ i)).comp
        (Polynomial.X ^ 2 + Polynomial.X)).coeff (2 ^ d) =
        (subspacePoly V).coeff (2 ^ i) *
          ((if 2 ^ d = 2 ^ (i + 1) then 1 else 0) + (if 2 ^ d = 2 ^ i then 1 else 0)) := by
    intro i _
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        add_pow_two_pow_char2, ← pow_mul, ← pow_succ', Polynomial.coeff_C_mul,
        Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  rw [Finset.sum_congr rfl hterm]
  have hd_mem : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have hd1_mem : d - 1 ∈ (Finset.range (d + 1)).erase d := by
    rw [Finset.mem_erase]
    exact ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hd_mem, ← Finset.add_sum_erase _ _ hd1_mem]
  have hrest : ∑ x ∈ ((Finset.range (d + 1)).erase d).erase (d - 1),
      (subspacePoly V).coeff (2 ^ x) *
        ((if 2 ^ d = 2 ^ (x + 1) then (1 : K) else 0) + (if 2 ^ d = 2 ^ x then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have h1' := Finset.mem_erase.mp hi
    have h2' := Finset.mem_erase.mp h1'.2
    have hi_le : i < d + 1 := Finset.mem_range.mp h2'.2
    have hne1 : 2 ^ d ≠ 2 ^ (i + 1) := fun heq => by
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq
      omega
    have hne2 : 2 ^ d ≠ 2 ^ i := fun heq => by
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq
      omega
    simp [hne1, hne2]
  rw [hrest, add_zero]
  have hne_succ : 2 ^ d ≠ 2 ^ (d + 1) := fun heq => by
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq
    omega
  have hne_pred : 2 ^ d ≠ 2 ^ (d - 1) := fun heq => by
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq
    omega
  have hpred_succ : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have htopV : (subspacePoly V).coeff (2 ^ d) = 1 := by
    rw [← hdimV, ← subspacePoly_natDegree V]
    exact (subspacePoly_monic V).coeff_natDegree
  simp [hne_succ, hne_pred, hpred_succ, htopV]

/-! ### Exact transfer recursion (`Theorem 3.1`) -/

noncomputable def T_op (s : ℝ) (f : K → ℝ) (b : K) : ℝ :=
  if b = 1 then f 0
  else
    (∑ v ∈ Finset.univ.erase (0 : K), (1 + (s - 1) * psi ((b + 1) * v⁻¹)) * f v) /
      ((Fintype.card K : ℝ) - s)

lemma p_dist_succ (d : ℕ) (h1 : 1 ≤ d) (hd : d < Module.finrank (ZMod 2) K) :
    p_dist K (d + 1) = T_op (2 ^ d : ℝ) (p_dist K d) := by
  classical
  ext b
  set x : K := b + 1
  set s : ℕ := 2 ^ d
  set q : ℕ := Fintype.card K
  have hq_eq : q = 2 ^ Module.finrank (ZMod 2) K := card_eq_two_pow_finrank
  have hs_lt_q : s < q := by
    rw [hq_eq]
    exact Nat.pow_lt_pow_right (by norm_num) hd
  have hs_ge2 : 2 ≤ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) h1
  have hBd_pos : (B_cnt K d : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (B_cnt_pos d h1 (le_of_lt hd)))
  have hBd1_pos : (B_cnt K (d + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (B_cnt_pos (d + 1) (by omega) hd))
  -- Step 1: Bijection H ↦ H.map asMap shows h_{d+1}(b) = #{V ∈ subFinsetDim K d | V ≤ ker tr ∧ tau V = x}.
  have hh_bij : h_cnt K (d + 1) b =
      ((subFinsetDim K d).filter (fun V => V ≤ LinearMap.ker (tr (K := K)) ∧ tau V = x)).card := by
    unfold h_cnt
    refine Finset.card_bij (fun H _ => H.map asMap) ?_ ?_ ?_
    · intro H hH
      simp only [Finset.mem_filter, mem_subFinsetDim1] at hH
      rcases hH with ⟨⟨hdimH, h1H⟩, htauH⟩
      rcases tau_asMap h1 H hdimH h1H with ⟨hdimV, hVle, htau_rel⟩
      simp only [Finset.mem_filter, mem_subFinsetDim]
      refine ⟨hdimV, hVle, ?_⟩
      have hxb : 1 + tau (H.map asMap) = b := htau_rel.symm.trans htauH
      have := congrArg (1 + ·) hxb
      simpa [x, ← add_assoc, add_self_char2, add_comm] using this
    · intro H₁ hH₁ H₂ hH₂ heq
      simp only [Finset.mem_filter, mem_subFinsetDim1] at hH₁ hH₂
      have hker1 : LinearMap.ker (asMap (K := K)) ≤ H₁ := by
        rw [asMap_ker]
        exact Submodule.span_le.mpr (by simpa using hH₁.1.2)
      have hker2 : LinearMap.ker (asMap (K := K)) ≤ H₂ := by
        rw [asMap_ker]
        exact Submodule.span_le.mpr (by simpa using hH₂.1.2)
      have h1' : (H₁.map asMap).comap asMap = H₁ :=
        Submodule.comap_map_eq_self hker1
      have h2' : (H₂.map asMap).comap asMap = H₂ :=
        Submodule.comap_map_eq_self hker2
      rw [← h1', heq, h2']
    · intro V hV
      simp only [Finset.mem_filter, mem_subFinsetDim] at hV
      rcases hV with ⟨hdimV, hVle, htauV⟩
      set H := V.comap asMap
      have hHmap : H.map asMap = V := by
        rw [Submodule.map_comap_eq, asMap_range, inf_eq_right.mpr hVle]
      have h1H : (1 : K) ∈ H := by
        change asMap (1 : K) ∈ V
        have h0 : asMap (1 : K) = 0 := by simp [asMap, add_self_char2]
        rw [h0]
        exact V.zero_mem
      have hF2_le : F2Sub K ≤ H := Submodule.span_le.mpr (by simpa using h1H)
      have hdimH : Module.finrank (ZMod 2) H = d + 1 := by
        have hker_r : LinearMap.ker (asMap.domRestrict H) = (F2Sub K).comap H.subtype := by
          ext ⟨y, hy⟩
          simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
            Submodule.coe_subtype]
          have := LinearMap.mem_ker (f := asMap (K := K)) (y := y)
          rw [asMap_ker] at this
          exact this.symm
        have hdk : Module.finrank (ZMod 2) (LinearMap.ker (asMap.domRestrict H)) = 1 := by
          rw [hker_r]
          have h := Submodule.finrank_map_subtype_eq H ((F2Sub K).comap H.subtype)
          rw [Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype]), finrank_F2Sub] at h
          exact h.symm
        have hr : LinearMap.range (asMap.domRestrict H) = V := by
          rw [← hHmap]
          ext y; simp [Submodule.mem_map]
        have hrk := LinearMap.finrank_range_add_finrank_ker (asMap.domRestrict H)
        rw [hr, hdk, hdimV] at hrk
        omega
      rcases tau_asMap h1 H hdimH h1H with ⟨_, _, htau_rel⟩
      refine ⟨H, ?_, hHmap⟩
      simp only [Finset.mem_filter, mem_subFinsetDim1]
      refine ⟨⟨hdimH, h1H⟩, ?_⟩
      rw [htau_rel, hHmap, htauV]
      simp only [x]
      rw [add_comm b 1, ← add_assoc, add_self_char2, zero_add]
  -- Step 2: Express s * h_{d+1}(b) = M_d(x) + ∑_{w ≠ 0} psi(w) * h_d(x / w).
  have hraw : (s : ℝ) * (h_cnt K (d + 1) b : ℝ) =
      (M_cnt K d x : ℝ) + ∑ w ∈ Finset.univ.erase (0 : K), psi w * (h_cnt K d (x * w⁻¹) : ℝ) := by
    set Sx := (subFinsetDim K d).filter (fun V => tau V = x)
    have hstep1 : (s : ℝ) * (h_cnt K (d + 1) b : ℝ) =
        ∑ V ∈ Sx, ∑ v ∈ subFinset V, psi v := by
      rw [hh_bij]
      have hterm : ∀ V ∈ Sx,
          ∑ v ∈ subFinset V, psi v =
            if V ≤ LinearMap.ker (tr (K := K)) then (s : ℝ) else 0 := by
        intro V hV
        have hdimV : Module.finrank (ZMod 2) V = d :=
          (mem_subFinsetDim d V).mp (Finset.mem_filter.mp hV).1
        split_ifs with hVle
        · rw [sum_psi_subspace_of_le V hVle, hdimV]
          norm_cast
        · exact sum_psi_subspace_of_not_le V hVle
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hfeq : Sx.filter (fun V => V ≤ LinearMap.ker (tr (K := K))) =
          (subFinsetDim K d).filter (fun V => V ≤ LinearMap.ker (tr (K := K)) ∧ tau V = x) := by
        ext V
        simp only [Sx, Finset.mem_filter]
        tauto
      rw [hfeq]
    have hstep2 : ∑ V ∈ Sx, ∑ v ∈ subFinset V, psi v =
        (M_cnt K d x : ℝ) +
          ∑ v ∈ Finset.univ.erase (0 : K),
            psi v * ((Sx.filter (fun V => v ∈ V)).card : ℝ) := by
      have hsplit : ∀ V ∈ Sx, ∑ v ∈ subFinset V, psi v =
          1 + ∑ v ∈ (subFinset V).erase 0, psi v := by
        intro V _
        rw [← Finset.add_sum_erase _ _ ((mem_subFinset V 0).mpr V.zero_mem), psi_zero]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      congr 1
      have hswap : ∀ V ∈ Sx, ∑ v ∈ (subFinset V).erase 0, psi v =
          ∑ v ∈ Finset.univ.erase (0 : K), if v ∈ V then psi v else 0 := by
        intro V _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v
        simp [mem_subFinset, and_comm]
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hfiber_v : ∀ v ∈ Finset.univ.erase (0 : K),
        (Sx.filter (fun V => v ∈ V)).card = h_cnt K d (x * (v ^ (2 ^ (d - 1)))⁻¹) := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      unfold h_cnt
      refine Finset.card_bij (fun V _ => scaleSubspace v⁻¹ V) ?_ ?_ ?_
      · intro V hV
        simp only [Sx, Finset.mem_filter, mem_subFinsetDim] at hV
        rcases hV with ⟨⟨hdimV, htauV⟩, hvV⟩
        simp only [Finset.mem_filter, mem_subFinsetDim1]
        refine ⟨⟨by rw [finrank_scaleSubspace (inv_ne_zero hv0), hdimV], ?_⟩, ?_⟩
        · rw [mem_scaleSubspace (inv_ne_zero hv0), inv_inv, mul_one]; exact hvV
        · rw [tau_scaleSubspace (inv_ne_zero hv0) V (by omega), hdimV, htauV, inv_pow, mul_comm]
      · intro V₁ _ V₂ _ heq
        have h := congrArg (scaleSubspace v) heq
        simpa [scaleSubspace_mul, mul_inv_cancel₀ hv0, scaleSubspace_one] using h
      · intro W hW
        simp only [Finset.mem_filter, mem_subFinsetDim1] at hW
        rcases hW with ⟨⟨hdimW, h1W⟩, htauW⟩
        refine ⟨scaleSubspace v W, ?_, ?_⟩
        · simp only [Sx, Finset.mem_filter, mem_subFinsetDim]
          refine ⟨⟨by rw [finrank_scaleSubspace hv0, hdimW], ?_⟩, ?_⟩
          · rw [tau_scaleSubspace hv0 W (by omega), hdimW, htauW]
            have hp0 : v ^ (2 ^ (d - 1)) ≠ 0 := pow_ne_zero _ hv0
            rw [mul_comm x, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
          · rw [mem_scaleSubspace hv0, inv_mul_cancel₀ hv0]; exact h1W
        · rw [scaleSubspace_mul, inv_mul_cancel₀ hv0, scaleSubspace_one]
    rw [hstep1, hstep2]
    congr 1
    rw [Finset.sum_congr rfl (fun v hv => by rw [hfiber_v v hv])]
    -- Change of variable w = v^(2^(d-1)) on K^* using psi(v^(2^(d-1))) = psi(v).
    refine Finset.sum_bij (fun v _ => v ^ (2 ^ (d - 1))) ?_ ?_ ?_ ?_
    · intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      exact Finset.mem_erase.mpr ⟨pow_ne_zero _ hv0, Finset.mem_univ _⟩
    · intro v₁ _ v₂ _ heq
      exact (pow_two_pow_bijective (K := K) (d - 1)).1 heq
    · intro w hw
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
      rcases (pow_two_pow_bijective (K := K) (d - 1)).2 w with ⟨v, hv⟩
      dsimp only at hv
      have hv0 : v ≠ 0 := by
        intro h0
        rw [h0, zero_pow (pow_ne_zero _ (by norm_num))] at hv
        exact hw0 hv.symm
      exact ⟨v, Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩, hv⟩
    · intro v _
      rw [psi_pow_two_pow]
  -- Cast B_cnt_succ to ℝ: s * (s - 1) * B_{d+1} = (q - s) * B_d.
  have hB_rel : (s : ℝ) * ((s : ℝ) - 1) * (B_cnt K (d + 1) : ℝ) =
      ((q : ℝ) - (s : ℝ)) * (B_cnt K d : ℝ) := by
    have hnat := B_cnt_succ (K := K) d
    have hcast : ((s * (s - 1) * B_cnt K (d + 1) : ℕ) : ℝ) =
        (((q - s) * B_cnt K d : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub (le_of_lt hs_lt_q)] at hcast
    exact hcast
  have hs1_ne : ((s : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
    linarith
  have hqs_ne : ((q : ℝ) - (s : ℝ)) ≠ 0 := by
    have : (s : ℝ) < (q : ℝ) := by exact_mod_cast hs_lt_q
    linarith
  have hs_ne : (s : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
    linarith
  -- Step 3: Split into b = 1 (x = 0) and b ≠ 1 (x ≠ 0).
  unfold T_op
  by_cases hb : b = 1
  · rw [if_pos hb]
    have hx0 : x = 0 := by simp [x, hb, add_self_char2]
    rw [hx0] at hraw
    have hsum0 : ∑ w ∈ Finset.univ.erase (0 : K), psi w * (h_cnt K d (0 * w⁻¹) : ℝ) =
        -(h_cnt K d 0 : ℝ) := by
      simp only [zero_mul, ← Finset.sum_mul, sum_psi_erase_zero, neg_one_mul]
    rw [hsum0] at hraw
    have hM0_real : ((s : ℝ) - 1) * (M_cnt K d 0 : ℝ) = ((q : ℝ) - 1) * (h_cnt K d 0 : ℝ) := by
      have hnat := M_cnt_zero (K := K) d h1
      have hcast : (((s - 1) * M_cnt K d 0 : ℕ) : ℝ) = (((q - 1) * h_cnt K d 0 : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      have h1q : 1 ≤ q := by omega
      push_cast [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_sub h1q] at hcast
      exact hcast
    -- Multiply hraw by (s - 1): s * (s - 1) * h_{d+1}(1) = (q - s) * h_d(0).
    have hmul_eq : (s : ℝ) * ((s : ℝ) - 1) * (h_cnt K (d + 1) b : ℝ) =
        ((q : ℝ) - (s : ℝ)) * (h_cnt K d 0 : ℝ) := by
      have h1' : ((s : ℝ) - 1) * ((s : ℝ) * (h_cnt K (d + 1) b : ℝ)) =
          ((s : ℝ) - 1) * (M_cnt K d 0 : ℝ) - ((s : ℝ) - 1) * (h_cnt K d 0 : ℝ) := by
        linear_combination ((s : ℝ) - 1) * hraw
      rw [hM0_real] at h1'
      linarith
    unfold p_dist
    rw [div_eq_div_iff hBd1_pos hBd_pos]
    -- Need h_{d+1}(b) * B_d = h_d(0) * B_{d+1}.
    have hcancel : ((q : ℝ) - (s : ℝ)) * ((s : ℝ) * ((s : ℝ) - 1)) ≠ 0 :=
      mul_ne_zero hqs_ne (mul_ne_zero hs_ne hs1_ne)
    apply mul_left_cancel₀ hqs_ne
    apply mul_left_cancel₀ (mul_ne_zero hs_ne hs1_ne)
    calc (s : ℝ) * ((s : ℝ) - 1) * (((q : ℝ) - (s : ℝ)) * ((h_cnt K (d + 1) b : ℝ) * (B_cnt K d : ℝ)))
        = ((q : ℝ) - (s : ℝ)) * (((s : ℝ) * ((s : ℝ) - 1) * (h_cnt K (d + 1) b : ℝ)) * (B_cnt K d : ℝ)) := by ring
      _ = ((q : ℝ) - (s : ℝ)) * ((((q : ℝ) - (s : ℝ)) * (h_cnt K d 0 : ℝ)) * (B_cnt K d : ℝ)) := by rw [hmul_eq]
      _ = ((q : ℝ) - (s : ℝ)) * ((h_cnt K d 0 : ℝ) * (((q : ℝ) - (s : ℝ)) * (B_cnt K d : ℝ))) := by ring
      _ = ((q : ℝ) - (s : ℝ)) * ((h_cnt K d 0 : ℝ) * ((s : ℝ) * ((s : ℝ) - 1) * (B_cnt K (d + 1) : ℝ))) := by rw [← hB_rel]
      _ = (s : ℝ) * ((s : ℝ) - 1) * (((q : ℝ) - (s : ℝ)) * ((h_cnt K d 0 : ℝ) * (B_cnt K (d + 1) : ℝ))) := by ring
  · rw [if_neg hb]
    have hx_ne : x ≠ 0 := by
      intro h0
      apply hb
      have := congrArg (· + 1) h0
      simpa [x, add_assoc, add_self_char2] using this
    -- Change variable t = x * w⁻¹ in the sum!
    have hchg : ∑ w ∈ Finset.univ.erase (0 : K), psi w * (h_cnt K d (x * w⁻¹) : ℝ) =
        ∑ t ∈ Finset.univ.erase (0 : K), psi (x * t⁻¹) * (h_cnt K d t : ℝ) := by
      refine Finset.sum_bij (fun w _ => x * w⁻¹) ?_ ?_ ?_ ?_
      · intro w hw
        have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
        exact Finset.mem_erase.mpr ⟨mul_ne_zero hx_ne (inv_ne_zero hw0), Finset.mem_univ _⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1' : w₁⁻¹ = w₂⁻¹ := mul_left_cancel₀ hx_ne heq
        exact inv_injective h1'
      · intro t ht
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        refine ⟨x * t⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hx_ne (inv_ne_zero ht0), Finset.mem_univ _⟩, ?_⟩
        field_simp [hx_ne, ht0]
      · intro w hw
        have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
        congr 2
        field_simp [hx_ne, hw0]
    rw [hchg] at hraw
    have hMx_real : ((s : ℝ) - 1) * (M_cnt K d x : ℝ) = (B_cnt K d : ℝ) - (h_cnt K d 0 : ℝ) := by
      have hnat := M_cnt_ne_zero (K := K) d h1 hx_ne
      have hcast : (((s - 1) * M_cnt K d x + h_cnt K d 0 : ℕ) : ℝ) = (B_cnt K d : ℝ) :=
        congrArg Nat.cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ s)] at hcast
      linarith
    have hsum_h : ∑ t ∈ Finset.univ.erase (0 : K), (h_cnt K d t : ℝ) =
        (B_cnt K d : ℝ) - (h_cnt K d 0 : ℝ) := by
      have hsum1 := sum_p_dist d h1 (le_of_lt hd)
      unfold p_dist at hsum1
      rw [← Finset.sum_div, div_eq_one_iff_eq hBd_pos,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at hsum1
      linarith
    -- Multiply hraw by (s - 1) and substitute hMx_real and hsum_h:
    have hmul_eq : (s : ℝ) * ((s : ℝ) - 1) * (h_cnt K (d + 1) b : ℝ) =
        ∑ t ∈ Finset.univ.erase (0 : K),
          (1 + ((s : ℝ) - 1) * psi (x * t⁻¹)) * (h_cnt K d t : ℝ) := by
      have h1' : (s : ℝ) * ((s : ℝ) - 1) * (h_cnt K (d + 1) b : ℝ) =
          ((s : ℝ) - 1) * (M_cnt K d x : ℝ) +
          ((s : ℝ) - 1) * ∑ t ∈ Finset.univ.erase (0 : K), psi (x * t⁻¹) * (h_cnt K d t : ℝ) := by
        linear_combination ((s : ℝ) - 1) * hraw
      rw [h1', hMx_real, ← hsum_h, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      ring
    -- Divide by (q - s) * B_d = s * (s - 1) * B_{d+1}.
    have hsum_p : ∑ t ∈ Finset.univ.erase (0 : K),
          (1 + ((s : ℝ) - 1) * psi (x * t⁻¹)) * p_dist K d t =
        (∑ t ∈ Finset.univ.erase (0 : K),
          (1 + ((s : ℝ) - 1) * psi (x * t⁻¹)) * (h_cnt K d t : ℝ)) / (B_cnt K d : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      unfold p_dist
      ring
    have hcast_s : ((2 : ℝ) ^ d) = (s : ℝ) := by simp [s]
    rw [hcast_s]
    change p_dist K (d + 1) b =
      (∑ t ∈ Finset.univ.erase (0 : K), (1 + ((s : ℝ) - 1) * psi (x * t⁻¹)) * p_dist K d t) /
        ((q : ℝ) - (s : ℝ))
    rw [hsum_p, div_div, ← hmul_eq]
    unfold p_dist
    rw [div_eq_div_iff hBd1_pos (mul_ne_zero hBd_pos hqs_ne)]
    calc (h_cnt K (d + 1) b : ℝ) * ((B_cnt K d : ℝ) * ((q : ℝ) - (s : ℝ)))
        = (h_cnt K (d + 1) b : ℝ) * (((q : ℝ) - (s : ℝ)) * (B_cnt K d : ℝ)) := by ring
      _ = (h_cnt K (d + 1) b : ℝ) * ((s : ℝ) * ((s : ℝ) - 1) * (B_cnt K (d + 1) : ℝ)) := by rw [← hB_rel]
      _ = (s : ℝ) * ((s : ℝ) - 1) * (h_cnt K (d + 1) b : ℝ) * (B_cnt K (d + 1) : ℝ) := by ring

end Transfer


-- ===== Analysis.lean =====



section Analysis

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K]

noncomputable def unif (K : Type*) [Fintype K] : K → ℝ :=
  fun _ => ((Fintype.card K : ℝ))⁻¹

noncomputable def f_dev (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    [Algebra (ZMod 2) K] (d : ℕ) : K → ℝ :=
  fun b => p_dist K d b - unif K b

noncomputable def normSq (f : K → ℝ) : ℝ :=
  ∑ x : K, (f x) ^ 2

noncomputable def alphaSq (q s : ℝ) : ℝ :=
  q * (s - 1) ^ 2 / (q - s) ^ 2

omit [Field K] [DecidableEq K] [CharP K 2] [Algebra (ZMod 2) K] in
lemma normSq_nonneg (f : K → ℝ) : 0 ≤ normSq f :=
  Finset.sum_nonneg (fun x _ => sq_nonneg (f x))

omit [CharP K 2] in
lemma sum_psi_mul_inv_erase_zero {a : K} (ha : a ≠ 0) :
    ∑ v ∈ Finset.univ.erase (0 : K), psi (a * v⁻¹) = -1 := by
  have hbij : ∑ v ∈ Finset.univ.erase (0 : K), psi (a * v⁻¹) =
      ∑ w ∈ Finset.univ.erase (0 : K), psi w := by
    refine Finset.sum_bij (fun v _ => a * v⁻¹) ?_ ?_ ?_ ?_
    · intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      exact Finset.mem_erase.mpr ⟨mul_ne_zero ha (inv_ne_zero hv0), Finset.mem_univ _⟩
    · intro v₁ _ v₂ _ heq
      exact inv_injective (mul_left_cancel₀ ha heq)
    · intro w hw
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
      refine ⟨a * w⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero ha (inv_ne_zero hw0), Finset.mem_univ _⟩, ?_⟩
      field_simp [ha, hw0]
    · intro v _
      rfl
  rw [hbij, sum_psi_erase_zero]

omit [DecidableEq K] [CharP K 2] in
lemma sum_psi_mul_univ {a : K} (ha : a ≠ 0) :
    ∑ x : K, psi (x * a) = 0 := by
  have hbij : ∑ x : K, psi (x * a) = ∑ y : K, psi y := by
    refine Fintype.sum_equiv (Equiv.mulRight₀ a ha) (fun x => psi (x * a)) (fun y => psi y) (fun _ => rfl)
  rw [hbij, sum_psi_univ]

omit [CharP K 2] in
lemma T_op_sub (s : ℝ) (f g : K → ℝ) :
    T_op s (fun x => f x - g x) = fun b => T_op s f b - T_op s g b := by
  ext b
  unfold T_op
  split_ifs with hb
  · rfl
  · rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring

lemma T_op_unif (s : ℝ) (hs : s ≠ (Fintype.card K : ℝ)) :
    T_op s (unif K) = unif K := by
  ext b
  set q : ℝ := (Fintype.card K : ℝ)
  have hqs : q - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold T_op unif
  split_ifs with hb
  · rfl
  · have hb1 : b + 1 ≠ 0 := by
      intro h0
      apply hb
      have := congrArg (· + 1) h0
      simpa [add_assoc, add_self_char2] using this
    have hsum : ∑ v ∈ Finset.univ.erase (0 : K), (1 + (s - 1) * psi ((b + 1) * v⁻¹)) * q⁻¹ =
        (q - s) * q⁻¹ := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum, sum_psi_mul_inv_erase_zero hb1,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ]
      have h1q : 1 ≤ Fintype.card K := Fintype.card_pos
      rw [Nat.cast_sub h1q, Nat.cast_one]
      change (q - 1) + (s - 1) * (-1) = q - s
      ring
    rw [hsum]
    change (q - s) * q⁻¹ / (q - s) = q⁻¹
    field_simp [hqs, hq0]

lemma sum_f_dev (d : ℕ) (h1 : 1 ≤ d) (hd : d ≤ Module.finrank (ZMod 2) K) :
    ∑ b : K, f_dev K d b = 0 := by
  unfold f_dev unif
  rw [Finset.sum_sub_distrib, sum_p_dist d h1 hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq0 : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_inv_cancel₀ hq0, sub_self]

lemma f_dev_succ (d : ℕ) (h1 : 1 ≤ d) (hd : d < Module.finrank (ZMod 2) K) :
    f_dev K (d + 1) = T_op (2 ^ d : ℝ) (f_dev K d) := by
  have hs_ne_q : (2 ^ d : ℝ) ≠ (Fintype.card K : ℝ) := by
    have hlt : 2 ^ d < Fintype.card K := by
      rw [card_eq_two_pow_finrank]
      exact Nat.pow_lt_pow_right (by norm_num) hd
    have hlt' : ((2 ^ d : ℕ) : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast hlt
    push_cast at hlt'
    exact ne_of_lt hlt'
  unfold f_dev
  rw [p_dist_succ d h1 hd, T_op_sub, T_op_unif (2 ^ d : ℝ) hs_ne_q]

/-! ### One-step exact Parseval identity (`Lemma 4.1`) -/

lemma normSq_T_op (s : ℝ) (f : K → ℝ) (hf : ∑ x : K, f x = 0)
    (hs : s ≠ (Fintype.card K : ℝ)) :
    normSq (T_op s f) =
      alphaSq (Fintype.card K : ℝ) s * normSq f +
        (1 - alphaSq (Fintype.card K : ℝ) s) *
          ((Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1)) * (f 0) ^ 2 := by
  set q : ℝ := (Fintype.card K : ℝ)
  set a : ℝ := f 0
  have hqs : q - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hq1_nat : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq1_ne : q - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq1_nat
    linarith
  have hsum_erase : ∑ v ∈ Finset.univ.erase (0 : K), f v = -a := by
    have h := hf
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at h
    linarith
  let F : K → ℝ := fun x => ∑ v ∈ Finset.univ.erase (0 : K), psi (x * v⁻¹) * f v
  have hF0 : F 0 = -a := by
    simp only [F, zero_mul, psi_zero, one_mul, hsum_erase]
  have hsumF : ∑ x ∈ Finset.univ.erase (0 : K), F x = a := by
    simp only [F]
    rw [Finset.sum_comm]
    have hinner : ∀ v ∈ Finset.univ.erase (0 : K),
        ∑ x ∈ Finset.univ.erase (0 : K), psi (x * v⁻¹) * f v = -f v := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      rw [← Finset.sum_mul]
      have hbij : ∑ x ∈ Finset.univ.erase (0 : K), psi (x * v⁻¹) =
          ∑ y ∈ Finset.univ.erase (0 : K), psi y := by
        refine Finset.sum_bij (fun x _ => x * v⁻¹) ?_ ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp hx).1 (inv_ne_zero hv0),
            Finset.mem_univ _⟩
        · intro x₁ _ x₂ _ heq
          exact mul_right_cancel₀ (inv_ne_zero hv0) heq
        · intro y hy
          refine ⟨y * v, Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp hy).1 hv0,
            Finset.mem_univ _⟩, by field_simp [hv0]⟩
        · intro _ _; rfl
      rw [hbij, sum_psi_erase_zero, neg_one_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_neg_distrib, hsum_erase, neg_neg]
  have hsumFsq_univ : ∑ x : K, (F x) ^ 2 = q * (normSq f - a ^ 2) := by
    have hexp : ∀ x : K, (F x) ^ 2 =
        ∑ v ∈ Finset.univ.erase (0 : K), ∑ w ∈ Finset.univ.erase (0 : K),
          f v * f w * psi (x * (v⁻¹ + w⁻¹)) := by
      intro x
      simp only [F, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
      rw [mul_add, psi_add]
      ring
    rw [Finset.sum_congr rfl (fun x _ => hexp x), Finset.sum_comm]
    have hinner : ∀ v ∈ Finset.univ.erase (0 : K),
        ∑ x : K, ∑ w ∈ Finset.univ.erase (0 : K), f v * f w * psi (x * (v⁻¹ + w⁻¹)) =
          q * (f v) ^ 2 := by
      intro v hv
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single v]
      · simp only [add_self_char2, mul_zero, psi_zero, mul_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, sq]
        ring
      · intro w hw hne
        rw [← Finset.mul_sum]
        have hsum_ne : v⁻¹ + w⁻¹ ≠ 0 := by
          intro h0
          apply hne
          have h1' : w⁻¹ = v⁻¹ := by
            have := congrArg (· + w⁻¹) h0
            simpa [add_assoc, add_self_char2] using this.symm
          exact inv_injective h1'
        rw [sum_psi_mul_univ hsum_ne, mul_zero]
      · intro hnot
        exact absurd hv hnot
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    unfold normSq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    ring
  have hsumFsq : ∑ x ∈ Finset.univ.erase (0 : K), (F x) ^ 2 = q * (normSq f - a ^ 2) - a ^ 2 := by
    have h := hsumFsq_univ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), hF0, neg_sq] at h
    linarith
  have hT_other : ∀ b : K, b ≠ 1 → T_op s f b = (-a + (s - 1) * F (b + 1)) / (q - s) := by
    intro b hb
    unfold T_op
    rw [if_neg hb]
    congr 1
    have hsplit : ∑ v ∈ Finset.univ.erase (0 : K), (1 + (s - 1) * psi ((b + 1) * v⁻¹)) * f v =
        (∑ v ∈ Finset.univ.erase (0 : K), f v) +
          (s - 1) * ∑ v ∈ Finset.univ.erase (0 : K), psi ((b + 1) * v⁻¹) * f v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v _ => by ring)
    rw [hsplit, hsum_erase]
  -- Evaluate normSq (T_op s f) by splitting b = 1 and b ≠ 1 (reindexed by x = b + 1 ∈ K^*).
  unfold normSq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : K))]
  have hT1 : T_op s f 1 = a := by simp [T_op, a]
  rw [hT1]
  have hreidx : ∑ b ∈ Finset.univ.erase (1 : K), (T_op s f b) ^ 2 =
      ∑ x ∈ Finset.univ.erase (0 : K), ((-a + (s - 1) * F x) / (q - s)) ^ 2 := by
    refine Finset.sum_bij (fun b _ => b + 1) ?_ ?_ ?_ ?_
    · intro b hb
      have hb1 : b ≠ 1 := (Finset.mem_erase.mp hb).1
      have hne0 : b + 1 ≠ 0 := by
        intro h0; apply hb1
        have := congrArg (· + 1) h0
        simpa [add_assoc, add_self_char2] using this
      exact Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩
    · intro b₁ _ b₂ _ heq
      exact add_right_cancel heq
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hne1 : x + 1 ≠ 1 := by
        intro h1'; apply hx0
        have := congrArg (· + 1) h1'
        simpa [add_assoc, add_self_char2] using this
      exact ⟨x + 1, Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ _⟩,
        by rw [add_assoc, add_self_char2, add_zero]⟩
    · intro b hb
      rw [hT_other b (Finset.mem_erase.mp hb).1]
  rw [hreidx]
  have hexpand : ∑ x ∈ Finset.univ.erase (0 : K), ((-a + (s - 1) * F x) / (q - s)) ^ 2 =
      ((q - 1) * a ^ 2 - 2 * a * (s - 1) * (∑ x ∈ Finset.univ.erase (0 : K), F x) +
        (s - 1) ^ 2 * (∑ x ∈ Finset.univ.erase (0 : K), (F x) ^ 2)) / (q - s) ^ 2 := by
    have hterm : ∀ x ∈ Finset.univ.erase (0 : K),
        ((-a + (s - 1) * F x) / (q - s)) ^ 2 =
          (a ^ 2 - 2 * a * (s - 1) * F x + (s - 1) ^ 2 * (F x) ^ 2) / (q - s) ^ 2 := by
      intro x _
      rw [div_pow]
      congr 1
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ]
    have h1q : 1 ≤ Fintype.card K := Fintype.card_pos
    rw [Nat.cast_sub h1q]
    simp [q]
  rw [hexpand, hsumF, hsumFsq]
  unfold alphaSq
  change a ^ 2 + ((q - 1) * a ^ 2 - 2 * a * (s - 1) * a + (s - 1) ^ 2 * (q * (normSq f - a ^ 2) - a ^ 2)) /
      (q - s) ^ 2 =
    q * (s - 1) ^ 2 / (q - s) ^ 2 * normSq f +
      (1 - q * (s - 1) ^ 2 / (q - s) ^ 2) * (q / (q - 1)) * a ^ 2
  field_simp [hqs, hq1_ne]
  ring

/-! ### One-step Cauchy–Schwarz bound at `b = 0` -/

omit [CharP K 2] in
lemma eval_zero_sq_T_op_le (s : ℝ) (f : K → ℝ) (hf : ∑ x : K, f x = 0)
    (hs2 : 2 ≤ s) (hsq : s < (Fintype.card K : ℝ)) :
    (T_op s f 0) ^ 2 ≤ alphaSq (Fintype.card K : ℝ) s * normSq f := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hqs_pos : 0 < q - s := by linarith
  have hq_pos : 0 < q := by linarith
  let c : K → ℝ := fun v => if v = 0 then -1 / (q - s) else (s - 1) * psi v⁻¹ / (q - s)
  let μ : ℝ := -s / (q * (q - s))
  have hT0 : T_op s f 0 = ∑ v : K, (c v - μ) * f v := by
    have hsum_mu : ∑ v : K, μ * f v = 0 := by rw [← Finset.mul_sum, hf, mul_zero]
    have hsplit : ∑ v : K, (c v - μ) * f v = (∑ v : K, c v * f v) - ∑ v : K, μ * f v := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun v _ => by ring)
    rw [hsplit, hsum_mu, sub_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    have hc0 : c 0 = -1 / (q - s) := by simp [c]
    have hsum_erase : ∑ v ∈ Finset.univ.erase (0 : K), f v = -f 0 := by
      have h := hf
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at h
      linarith
    unfold T_op
    rw [if_neg (zero_ne_one : (0 : K) ≠ 1)]
    have hrewrite : ∑ v ∈ Finset.univ.erase (0 : K),
          (1 + (s - 1) * psi ((0 + 1) * v⁻¹)) * f v =
        -f 0 + ∑ v ∈ Finset.univ.erase (0 : K), (s - 1) * psi v⁻¹ * f v := by
      rw [← hsum_erase, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v _ => by simp only [zero_add, one_mul]; ring)
    rw [hrewrite, add_div, Finset.sum_div, hc0]
    congr 1
    · ring
    · refine Finset.sum_congr rfl (fun v hv => ?_)
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      simp only [c, if_neg hv0]
      ring
  rw [hT0]
  have hcs : (∑ v : K, (c v - μ) * f v) ^ 2 ≤
      (∑ v : K, (c v - μ) ^ 2) * normSq f :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => c v - μ) f
  refine le_trans hcs (mul_le_mul_of_nonneg_right ?_ (normSq_nonneg f))
  -- Compute ∑ (c v - μ)^2 explicitly and compare with alphaSq q s.
  have hsum_c : ∑ v : K, c v = q * μ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    have hc0 : c 0 = -1 / (q - s) := by simp [c]
    have hrest : ∑ v ∈ Finset.univ.erase (0 : K), c v = -(s - 1) / (q - s) := by
      have hterm : ∀ v ∈ Finset.univ.erase (0 : K), c v = (s - 1) / (q - s) * psi (1 * v⁻¹) := by
        intro v hv
        simp only [c, if_neg (Finset.mem_erase.mp hv).1, one_mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
          sum_psi_mul_inv_erase_zero (one_ne_zero : (1 : K) ≠ 0)]
      ring
    rw [hc0, hrest]
    simp only [μ]
    field_simp [ne_of_gt hq_pos, ne_of_gt hqs_pos]
    ring
  have hsum_csq : ∑ v : K, (c v) ^ 2 = (1 + (q - 1) * (s - 1) ^ 2) / (q - s) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    have hc0 : (c 0) ^ 2 = 1 / (q - s) ^ 2 := by
      simp only [c, if_pos rfl]
      rw [div_pow]
      ring
    have hrest : ∑ v ∈ Finset.univ.erase (0 : K), (c v) ^ 2 =
        (q - 1) * (s - 1) ^ 2 / (q - s) ^ 2 := by
      have hterm : ∀ v ∈ Finset.univ.erase (0 : K), (c v) ^ 2 = (s - 1) ^ 2 / (q - s) ^ 2 := by
        intro v hv
        simp only [c, if_neg (Finset.mem_erase.mp hv).1, div_pow, mul_pow]
        have hps : (psi v⁻¹) ^ 2 = 1 := by rw [sq, psi_mul_self]
        rw [hps, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ]
      have h1q : 1 ≤ Fintype.card K := Fintype.card_pos
      rw [Nat.cast_sub h1q]
      simp [q, mul_div_assoc]
    rw [hc0, hrest, ← add_div]
  have hsum_var : ∑ v : K, (c v - μ) ^ 2 = (∑ v : K, (c v) ^ 2) - q * μ ^ 2 := by
    have hexp : ∀ v : K, (c v - μ) ^ 2 = (c v) ^ 2 - 2 * μ * c v + μ ^ 2 := fun v => by ring
    rw [Finset.sum_congr rfl (fun v _ => hexp v), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum_c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ v : K, (c v) ^ 2) - 2 * μ * (q * μ) + q * μ ^ 2 = _
    ring
  rw [hsum_var, hsum_csq]
  unfold alphaSq
  simp only [μ]
  rw [sub_le_iff_le_add', ← sub_nonneg, add_comm (q * (-s / (q * (q - s))) ^ 2)]
  have hdiff : q * (s - 1) ^ 2 / (q - s) ^ 2 + q * (-s / (q * (q - s))) ^ 2 -
      (1 + (q - 1) * (s - 1) ^ 2) / (q - s) ^ 2 =
      (q * ((s - 1) ^ 2 - 1) + s ^ 2) / (q * (q - s) ^ 2) := by
    field_simp [ne_of_gt hq_pos, ne_of_gt hqs_pos]
    ring
  rw [hdiff]
  apply div_nonneg
  · have hs1 : 0 ≤ (s - 1) ^ 2 - 1 := by nlinarith
    nlinarith
  · positivity

/-! ### Elementary rational inequalities for `alphaSq` -/

lemma alphaSq_le_one {q s : ℝ} (hs2 : 2 ≤ s) (hsq : s ^ 2 ≤ q) :
    alphaSq q s ≤ 1 := by
  have hqs_pos : 0 < q - s := by nlinarith
  unfold alphaSq
  rw [div_le_one (sq_pos_of_pos hqs_pos)]
  have h1 : (q - s) ^ 2 - q * (s - 1) ^ 2 = (q - 1) * (q - s ^ 2) := by ring
  nlinarith

lemma alphaSq_le_div {q s : ℝ} (hs2 : 2 ≤ s) (hsq : s ^ 2 ≤ q) :
    alphaSq q s ≤ s ^ 2 / q := by
  have hq_pos : 0 < q := by nlinarith
  have hqs_pos : 0 < q - s := by nlinarith
  unfold alphaSq
  rw [div_le_div_iff₀ (sq_pos_of_pos hqs_pos) hq_pos]
  have h1 : s ^ 2 * (q - s) ^ 2 - q * (s - 1) ^ 2 * q =
      (q - s ^ 2) * (s * (q - s) + q * (s - 1)) := by ring
  have h2 : 0 ≤ s * (q - s) + q * (s - 1) := by nlinarith
  nlinarith

lemma q_div_sub_one_mul_alphaSq_le {q s : ℝ} (hs4 : 4 ≤ s) (hsq : 32 * s ^ 2 ≤ q) :
    (q / (q - 1)) * alphaSq q s ≤ s ^ 2 / q := by
  have hq_pos : 0 < q := by nlinarith
  have hq1_pos : 0 < q - 1 := by nlinarith
  have hqs_pos : 0 < q - s := by nlinarith
  unfold alphaSq
  have hrew : q / (q - 1) * (q * (s - 1) ^ 2 / (q - s) ^ 2) =
      q ^ 2 * (s - 1) ^ 2 / ((q - 1) * (q - s) ^ 2) := by
    field_simp [ne_of_gt hq1_pos, ne_of_gt hqs_pos]
  rw [hrew, div_le_div_iff₀ (mul_pos hq1_pos (sq_pos_of_pos hqs_pos)) hq_pos]
  -- Need q^3 * (s-1)^2 <= s^2 * (q-1) * (q-s)^2.
  -- Difference = q^2 * (q*(2s-1) - s^2*(2s+1)) + s^2 * (q*(s^2+2s) - s^2) >= 0.
  have hdiff : s ^ 2 * ((q - 1) * (q - s) ^ 2) - q ^ 2 * (s - 1) ^ 2 * q =
      q ^ 2 * (q * (2 * s - 1) - s ^ 2 * (2 * s + 1)) + s ^ 2 * (q * (s ^ 2 + 2 * s) - s ^ 2) := by
    ring
  have hA : 0 ≤ q * (2 * s - 1) - s ^ 2 * (2 * s + 1) := by nlinarith
  have hB : 0 ≤ q * (s ^ 2 + 2 * s) - s ^ 2 := by nlinarith
  nlinarith

/-! ### Exact base cases `d = 1, 2` -/

lemma normSq_f_dev_one :
    normSq (f_dev K 1) = 1 - ((Fintype.card K : ℝ))⁻¹ := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold normSq f_dev unif
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : K))]
  have h1 : p_dist K 1 1 = 1 := by simp [p_dist_one]
  have hrest : ∑ x ∈ Finset.univ.erase (1 : K), (p_dist K 1 x - q⁻¹) ^ 2 =
      (q - 1) * (q⁻¹) ^ 2 := by
    have hterm : ∀ x ∈ Finset.univ.erase (1 : K), (p_dist K 1 x - q⁻¹) ^ 2 = (q⁻¹) ^ 2 := by
      intro x hx
      rw [p_dist_one, if_neg (Finset.mem_erase.mp hx).1]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ (1 : K)), Finset.card_univ]
    have h1q : 1 ≤ Fintype.card K := Fintype.card_pos
    rw [Nat.cast_sub h1q]
    simp [q]
  rw [h1, hrest]
  field_simp [hq0]
  ring

lemma f_dev_one_zero :
    f_dev K 1 0 = -((Fintype.card K : ℝ))⁻¹ := by
  unfold f_dev unif
  rw [p_dist_one, if_neg (zero_ne_one : (0 : K) ≠ 1)]
  ring

lemma normSq_f_dev_two (hn : 2 ≤ Module.finrank (ZMod 2) K) :
    normSq (f_dev K 2) =
      ((Fintype.card K : ℝ) + 2) / ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 2)) := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq4 : 4 ≤ q := by
    have h : 4 ≤ Fintype.card K := by
      rw [card_eq_two_pow_finrank]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ Module.finrank (ZMod 2) K := Nat.pow_le_pow_right (by norm_num) hn
    dsimp only [q]
    exact_mod_cast h
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hq2 : q - 2 ≠ 0 := by linarith
  have hf2 : f_dev K 2 = T_op 2 (f_dev K 1) := by
    simpa using f_dev_succ (K := K) 1 le_rfl (by omega)
  rw [hf2, normSq_T_op 2 (f_dev K 1) (sum_f_dev 1 le_rfl (by omega)) (by linarith),
      normSq_f_dev_one, f_dev_one_zero]
  unfold alphaSq
  change q * ((2 : ℝ) - 1) ^ 2 / (q - 2) ^ 2 * (1 - q⁻¹) +
      (1 - q * (2 - 1) ^ 2 / (q - 2) ^ 2) * (q / (q - 1)) * (-q⁻¹) ^ 2 =
    (q + 2) / (q * (q - 2))
  field_simp [hq0, hq1, hq2]
  ring

lemma f_dev_two_zero_sq_le (hn : 2 ≤ Module.finrank (ZMod 2) K) :
    (f_dev K 2 0) ^ 2 ≤
      (((Fintype.card K : ℝ) + 2) / ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 2))) ^ 2 := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq4 : 4 ≤ q := by
    have h : 4 ≤ Fintype.card K := by
      rw [card_eq_two_pow_finrank]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ Module.finrank (ZMod 2) K := Nat.pow_le_pow_right (by norm_num) hn
    dsimp only [q]
    exact_mod_cast h
  have hq0 : q ≠ 0 := by linarith
  have hq2_pos : 0 < q - 2 := by linarith
  have hq2 : q - 2 ≠ 0 := by linarith
  have hp2 : p_dist K 2 0 = (1 + psi (1 : K)) / (q - 2) := by
    have h := congrFun (p_dist_succ (K := K) 1 le_rfl (by omega)) 0
    simp only [pow_one, T_op, if_neg (zero_ne_one : (0 : K) ≠ 1)] at h
    rw [h]
    congr 1
    rw [Finset.sum_eq_single (1 : K)]
    · simp only [zero_add, inv_one, mul_one, p_dist_one, ↓reduceIte]
      ring
    · intro v _ hv1
      rw [p_dist_one, if_neg hv1, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩) hnot
  unfold f_dev unif
  rw [hp2]
  change ((1 + psi (1 : K)) / (q - 2) - q⁻¹) ^ 2 ≤ ((q + 2) / (q * (q - 2))) ^ 2
  unfold psi
  split_ifs
  · have heq : (1 + (1 : ℝ)) / (q - 2) - q⁻¹ = (q + 2) / (q * (q - 2)) := by
      field_simp [hq0, hq2]; ring
    rw [heq]
  · have heq : (1 + (-1 : ℝ)) / (q - 2) - q⁻¹ = -q⁻¹ := by ring
    rw [heq, neg_sq]
    have hq_pos : 0 < q := by linarith
    have hle : q⁻¹ ≤ (q + 2) / (q * (q - 2)) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hq_pos (mul_pos hq_pos hq2_pos)]
      nlinarith
    rw [sq, sq]
    exact mul_le_mul hle hle (inv_nonneg.mpr (le_of_lt hq_pos)) (by positivity)

/-! ### Coupled 1-step recursion bound for `normSq` -/

lemma normSq_f_dev_succ_le (d : ℕ) (h1 : 1 ≤ d) (hd : d < Module.finrank (ZMod 2) K)
    (hs_sq : (2 ^ d : ℝ) ^ 2 ≤ (Fintype.card K : ℝ)) :
    normSq (f_dev K (d + 1)) ≤
      alphaSq (Fintype.card K : ℝ) (2 ^ d : ℝ) * normSq (f_dev K d) +
        ((Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1)) * (f_dev K d 0) ^ 2 := by
  set q : ℝ := (Fintype.card K : ℝ)
  set s : ℝ := (2 ^ d : ℝ)
  have hs2 : 2 ≤ s := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) h1
    dsimp only [s]
    exact_mod_cast this
  have hsq_lt : s < q := by nlinarith
  have hal_nonneg : 0 ≤ alphaSq q s := by
    unfold alphaSq
    positivity
  have hq1_pos : 0 < q - 1 := by linarith
  rw [f_dev_succ d h1 hd, normSq_T_op s (f_dev K d) (sum_f_dev d h1 (le_of_lt hd)) (ne_of_lt hsq_lt)]
  have h1 : (1 - alphaSq q s) * (q / (q - 1)) * (f_dev K d 0) ^ 2 ≤
      (q / (q - 1)) * (f_dev K d 0) ^ 2 := by
    have hcoeff : 1 - alphaSq q s ≤ 1 := by linarith
    have hnonneg : 0 ≤ (q / (q - 1)) * (f_dev K d 0) ^ 2 := by positivity
    nlinarith
  linarith

lemma f_dev_zero_sq_succ_le (d : ℕ) (h1 : 1 ≤ d) (hd : d < Module.finrank (ZMod 2) K)
    (hsq : (2 ^ d : ℝ) < (Fintype.card K : ℝ)) :
    (f_dev K (d + 1) 0) ^ 2 ≤
      alphaSq (Fintype.card K : ℝ) (2 ^ d : ℝ) * normSq (f_dev K d) := by
  have hs2 : (2 : ℝ) ≤ (2 ^ d : ℝ) := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) h1
    exact_mod_cast this
  rw [f_dev_succ d h1 hd]
  exact eval_zero_sq_T_op_le (2 ^ d : ℝ) (f_dev K d) (sum_f_dev d h1 (le_of_lt hd)) hs2 hsq

/-! ### Case 1: `k = 4`, `n ≥ 10` -/

lemma normSq_f_dev_three_le (hn : 10 ≤ Module.finrank (ZMod 2) K) :
    normSq (f_dev K 3) ≤ 11 / (Fintype.card K : ℝ) ^ 2 := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq1024 : 1024 ≤ q := by
    have h : 1024 ≤ Fintype.card K := by
      rw [card_eq_two_pow_finrank]
      calc 1024 = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ Module.finrank (ZMod 2) K := Nat.pow_le_pow_right (by norm_num) hn
    dsimp only [q]
    exact_mod_cast h
  have hN2 : normSq (f_dev K 2) = (q + 2) / (q * (q - 2)) := normSq_f_dev_two (by omega)
  have hA2 : (f_dev K 2 0) ^ 2 ≤ ((q + 2) / (q * (q - 2))) ^ 2 := f_dev_two_zero_sq_le (by omega)
  have hstep := normSq_f_dev_succ_le (K := K) 2 (by norm_num) (by omega)
    (by change (2 ^ 2 : ℝ) ^ 2 ≤ q; norm_num; linarith)
  have hq2_pos : 0 < q - 2 := by linarith
  have hq4_pos : 0 < q - 4 := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hq_pos : 0 < q := by linarith
  have hN2_le : normSq (f_dev K 2) ≤ (1026 / 1022) / q := by
    rw [hN2, div_le_div_iff₀ (by positivity) hq_pos]
    nlinarith
  have hA2_le : (f_dev K 2 0) ^ 2 ≤ (1026 / 1022) ^ 2 / q ^ 2 := by
    refine le_trans hA2 ?_
    have h1 : (q + 2) / (q * (q - 2)) ≤ (1026 / 1022) / q := by
      rw [div_le_div_iff₀ (by positivity) hq_pos]
      nlinarith
    have hnn : 0 ≤ (q + 2) / (q * (q - 2)) := by positivity
    have hsq : ((q + 2) / (q * (q - 2))) ^ 2 ≤ ((1026 / 1022) / q) ^ 2 := by
      rw [sq, sq]; exact mul_le_mul h1 h1 hnn (by positivity)
    simpa [div_pow] using hsq
  have hal4_le : alphaSq q 4 ≤ (92 / 10) / q := by
    unfold alphaSq
    rw [div_le_div_iff₀ (sq_pos_of_pos hq4_pos) hq_pos]
    nlinarith
  have hq1_le : q / (q - 1) ≤ 1024 / 1023 := by
    rw [div_le_div_iff₀ hq1_pos (by norm_num)]
    linarith
  have h1 : alphaSq q (2 ^ 2 : ℝ) * normSq (f_dev K 2) ≤ ((92 / 10) * (1026 / 1022)) / q ^ 2 := by
    have h2 : alphaSq q 4 * normSq (f_dev K 2) ≤ ((92 / 10) / q) * ((1026 / 1022) / q) :=
      mul_le_mul hal4_le hN2_le (normSq_nonneg _) (by positivity)
    have h3 : ((92 / 10) / q) * ((1026 / 1022) / q) = ((92 / 10) * (1026 / 1022)) / q ^ 2 := by ring
    norm_num at h2 ⊢
    linarith
  have h2 : q / (q - 1) * (f_dev K 2 0) ^ 2 ≤ ((1024 / 1023) * (1026 / 1022) ^ 2) / q ^ 2 := by
    have h3 := mul_le_mul hq1_le hA2_le (sq_nonneg _) (by positivity)
    have h4 : (1024 / 1023 : ℝ) * ((1026 / 1022) ^ 2 / q ^ 2) =
        ((1024 / 1023) * (1026 / 1022) ^ 2) / q ^ 2 := by ring
    linarith
  have h3 : ((92 / 10) * (1026 / 1022) + (1024 / 1023) * (1026 / 1022) ^ 2 : ℝ) ≤ 11 := by
    norm_num
  have h4 : (((92 / 10) * (1026 / 1022) + (1024 / 1023) * (1026 / 1022) ^ 2) : ℝ) / q ^ 2 ≤
      11 / q ^ 2 := div_le_div_of_nonneg_right h3 (sq_nonneg q)
  have hsum : ((92 / 10) * (1026 / 1022)) / q ^ 2 +
      ((1024 / 1023) * (1026 / 1022) ^ 2) / q ^ 2 =
      ((92 / 10) * (1026 / 1022) + (1024 / 1023) * (1026 / 1022) ^ 2) / q ^ 2 := by ring
  linarith

lemma f_dev_zero_sq_lt_k4 (hn : 10 ≤ Module.finrank (ZMod 2) K) :
    (f_dev K 4 0) ^ 2 < 1 / (Fintype.card K : ℝ) ^ 2 := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq1024 : 1024 ≤ q := by
    have h : 1024 ≤ Fintype.card K := by
      rw [card_eq_two_pow_finrank]
      calc 1024 = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ Module.finrank (ZMod 2) K := Nat.pow_le_pow_right (by norm_num) hn
    dsimp only [q]
    exact_mod_cast h
  have hN3 : normSq (f_dev K 3) ≤ 11 / q ^ 2 := normSq_f_dev_three_le hn
  have hcs := f_dev_zero_sq_succ_le (K := K) 3 (by norm_num) (by omega)
    (by change (2 ^ 3 : ℝ) < q; norm_num; linarith)
  have hal8 : alphaSq q 8 < 1 / 11 := by
    unfold alphaSq
    rw [div_lt_div_iff₀ (sq_pos_of_pos (by linarith : 0 < q - 8)) (by norm_num)]
    nlinarith
  have hq_pos : 0 < q := by linarith
  have hal8_nonneg : 0 ≤ alphaSq q (2 ^ 3 : ℝ) := by unfold alphaSq; positivity
  calc (f_dev K 4 0) ^ 2
      ≤ alphaSq q (2 ^ 3 : ℝ) * normSq (f_dev K 3) := hcs
    _ ≤ alphaSq q (2 ^ 3 : ℝ) * (11 / q ^ 2) := mul_le_mul_of_nonneg_left hN3 hal8_nonneg
    _ < (1 / 11) * (11 / q ^ 2) := by
      have h8 : alphaSq q (2 ^ 3 : ℝ) < 1 / 11 := by norm_num; exact hal8
      exact mul_lt_mul_of_pos_right h8 (by positivity)
    _ = 1 / q ^ 2 := by ring

/-! ### Case 2: `k = 5`, `n ≥ 12` -/

lemma f_dev_zero_sq_lt_k5 (hn : 12 ≤ Module.finrank (ZMod 2) K) :
    (f_dev K 5 0) ^ 2 < 1 / (Fintype.card K : ℝ) ^ 2 := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq4096 : 4096 ≤ q := by
    have h : 4096 ≤ Fintype.card K := by
      rw [card_eq_two_pow_finrank]
      calc 4096 = 2 ^ 12 := by norm_num
        _ ≤ 2 ^ Module.finrank (ZMod 2) K := Nat.pow_le_pow_right (by norm_num) hn
    dsimp only [q]
    exact_mod_cast h
  have hq_pos : 0 < q := by linarith
  have hq2_pos : 0 < q - 2 := by linarith
  have hN2 : normSq (f_dev K 2) = (q + 2) / (q * (q - 2)) := normSq_f_dev_two (by omega)
  have hN3 : normSq (f_dev K 3) ≤ 11 / q ^ 2 := normSq_f_dev_three_le (by omega)
  have hA3 : (f_dev K 3 0) ^ 2 ≤ alphaSq q 4 * normSq (f_dev K 2) := by
    have h := f_dev_zero_sq_succ_le (K := K) 2 (by norm_num) (by omega)
      (by change (2 ^ 2 : ℝ) < q; norm_num; linarith)
    norm_num at h ⊢
    exact h
  have hstep4 := normSq_f_dev_succ_le (K := K) 3 (by norm_num) (by omega)
    (by change (2 ^ 3 : ℝ) ^ 2 ≤ q; norm_num; linarith)
  have hN2_le : normSq (f_dev K 2) ≤ (4098 / 4094) / q := by
    rw [hN2, div_le_div_iff₀ (mul_pos hq_pos hq2_pos) hq_pos]
    nlinarith
  have hal4_le : alphaSq q 4 ≤ (91 / 10) / q := by
    unfold alphaSq
    rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < q - 4)) (by linarith)]
    nlinarith
  have hal8_le : alphaSq q 8 ≤ 50 / q := by
    unfold alphaSq
    rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < q - 8)) (by linarith)]
    nlinarith
  have hq1_le : q / (q - 1) ≤ 4096 / 4095 := by
    rw [div_le_div_iff₀ (by linarith : 0 < q - 1) (by norm_num)]
    linarith
  have hA3_le : (f_dev K 3 0) ^ 2 ≤ ((91 / 10) * (4098 / 4094)) / q ^ 2 := by
    have h1 := mul_le_mul hal4_le hN2_le (normSq_nonneg _) (by positivity)
    have h2 : ((91 / 10) / q) * ((4098 / 4094) / q) = ((91 / 10) * (4098 / 4094)) / q ^ 2 := by ring
    linarith
  have hterm1 : alphaSq q (2 ^ 3 : ℝ) * normSq (f_dev K 3) ≤ (550 / 4096) / q ^ 2 := by
    have h1 : alphaSq q 8 * normSq (f_dev K 3) ≤ (50 / q) * (11 / q ^ 2) :=
      mul_le_mul hal8_le hN3 (normSq_nonneg _) (by positivity)
    have h2 : (50 / q) * (11 / q ^ 2) ≤ (550 / 4096) / q ^ 2 := by
      have hrew : (50 / q) * (11 / q ^ 2) = (550 / q) / q ^ 2 := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg q)
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    norm_num at h1 ⊢
    linarith
  have hterm2 : q / (q - 1) * (f_dev K 3 0) ^ 2 ≤
      ((4096 / 4095) * (91 / 10) * (4098 / 4094)) / q ^ 2 := by
    have h1 := mul_le_mul hq1_le hA3_le (sq_nonneg _) (by positivity)
    have h2 : (4096 / 4095 : ℝ) * (((91 / 10) * (4098 / 4094)) / q ^ 2) =
        ((4096 / 4095) * (91 / 10) * (4098 / 4094)) / q ^ 2 := by ring
    linarith
  have hN4 : normSq (f_dev K 4) ≤ 10 / q ^ 2 := by
    have hnum : (550 / 4096 + (4096 / 4095) * (91 / 10) * (4098 / 4094) : ℝ) ≤ 10 := by norm_num
    have hdiv : (550 / 4096 + (4096 / 4095) * (91 / 10) * (4098 / 4094) : ℝ) / q ^ 2 ≤ 10 / q ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg q)
    have hadd : (550 / 4096 : ℝ) / q ^ 2 +
        ((4096 / 4095) * (91 / 10) * (4098 / 4094)) / q ^ 2 =
        (550 / 4096 + (4096 / 4095) * (91 / 10) * (4098 / 4094)) / q ^ 2 := by ring
    linarith
  have hcs5 := f_dev_zero_sq_succ_le (K := K) 4 (by norm_num) (by omega)
    (by change (2 ^ 4 : ℝ) < q; norm_num; linarith)
  have hal16 : alphaSq q 16 < 1 / 10 := by
    unfold alphaSq
    rw [div_lt_div_iff₀ (sq_pos_of_pos (by linarith : 0 < q - 16)) (by norm_num)]
    nlinarith
  have hal16_nonneg : 0 ≤ alphaSq q (2 ^ 4 : ℝ) := by unfold alphaSq; positivity
  calc (f_dev K 5 0) ^ 2
      ≤ alphaSq q (2 ^ 4 : ℝ) * normSq (f_dev K 4) := hcs5
    _ ≤ alphaSq q (2 ^ 4 : ℝ) * (10 / q ^ 2) := mul_le_mul_of_nonneg_left hN4 hal16_nonneg
    _ < (1 / 10) * (10 / q ^ 2) := by
      have h16 : alphaSq q (2 ^ 4 : ℝ) < 1 / 10 := by norm_num; exact hal16
      exact mul_lt_mul_of_pos_right h16 (by positivity)
    _ = 1 / q ^ 2 := by ring

/-! ### Case 3: ALL `k ≥ 6` and `n ≥ 2 * k + 1` via 1-step Fibonacci induction -/

def expE (d : ℕ) : ℕ :=
  if d % 2 = 0 then 2 * (d / 2) ^ 2 - (d / 2)
  else 2 * (d / 2) ^ 2 + 3 * (d / 2) + 1

lemma expE_two : expE 2 = 1 := by decide
lemma expE_three : expE 3 = 6 := by decide

lemma expE_even (j : ℕ) : expE (2 * j) = 2 * j ^ 2 - j := by
  unfold expE
  have hmod : (2 * j) % 2 = 0 := Nat.mul_mod_right 2 j
  have hdiv : (2 * j) / 2 = j := Nat.mul_div_right j (by norm_num)
  rw [if_pos hmod, hdiv]

lemma expE_odd (j : ℕ) : expE (2 * j + 1) = 2 * j ^ 2 + 3 * j + 1 := by
  unfold expE
  have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  rw [if_neg hmod, hdiv]

lemma normSq_f_dev_ind {k : ℕ} (hk : 4 ≤ k) (hn : 2 * k + 1 ≤ Module.finrank (ZMod 2) K) :
    ∀ d : ℕ, 2 ≤ d → d ≤ k →
      normSq (f_dev K d) ≤ (2 : ℝ) ^ (expE d) / (Fintype.card K : ℝ) ^ ((d + 1) / 2) := by
  set n := Module.finrank (ZMod 2) K
  set q : ℝ := (Fintype.card K : ℝ)
  have hq_eq : q = (2 : ℝ) ^ n := by
    have h := card_eq_two_pow_finrank (K := K)
    dsimp only [q, n]
    exact_mod_cast h
  have hq512 : 512 ≤ q := by
    rw [hq_eq]
    have h : 512 ≤ 2 ^ n := by
      calc 512 = 2 ^ 9 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h
  have hq_pos : 0 < q := by linarith
  have hq2_pos : 0 < q - 2 := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  -- Prove by strong induction on d.
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd2 hdk
    by_cases h2 : d = 2
    · subst h2
      rw [expE_two, normSq_f_dev_two (by omega)]
      norm_num
      rw [div_le_div_iff₀ (mul_pos hq_pos hq2_pos) hq_pos]
      nlinarith
    · by_cases h3 : d = 3
      · subst h3
        rw [expE_three]
        have hstep := normSq_f_dev_succ_le (K := K) 2 (by norm_num) (by omega)
          (by change (2 ^ 2 : ℝ) ^ 2 ≤ q; norm_num; linarith)
        have hN2 : normSq (f_dev K 2) ≤ 2 / q := by
          rw [normSq_f_dev_two (by omega), div_le_div_iff₀ (mul_pos hq_pos hq2_pos) hq_pos]
          nlinarith
        have hA2 : (f_dev K 2 0) ^ 2 ≤ 4 / q ^ 2 := by
          refine le_trans (f_dev_two_zero_sq_le (by omega)) ?_
          have h1 : (q + 2) / (q * (q - 2)) ≤ 2 / q := by
            rw [div_le_div_iff₀ (mul_pos hq_pos hq2_pos) hq_pos]
            nlinarith
          have hnn : 0 ≤ (q + 2) / (q * (q - 2)) := by positivity
          have hsq : ((q + 2) / (q * (q - 2))) ^ 2 ≤ (2 / q) ^ 2 := by
            rw [sq, sq]; exact mul_le_mul h1 h1 hnn (by positivity)
          have h4 : (2 / q) ^ 2 = 4 / q ^ 2 := by ring
          linarith
        have hal4 : alphaSq q (2 ^ 2 : ℝ) ≤ 16 / q := by
          have h := alphaSq_le_div (q := q) (s := 4) (by norm_num) (by norm_num; linarith)
          norm_num at h ⊢
          exact h
        have hq1_le : q / (q - 1) ≤ 2 := by
          rw [div_le_iff₀ hq1_pos]
          linarith
        have hT1 : alphaSq q (2 ^ 2 : ℝ) * normSq (f_dev K 2) ≤ 32 / q ^ 2 := by
          have h1 := mul_le_mul hal4 hN2 (normSq_nonneg _) (by positivity)
          have h2 : (16 / q) * (2 / q) = 32 / q ^ 2 := by ring
          linarith
        have hT2 : q / (q - 1) * (f_dev K 2 0) ^ 2 ≤ 8 / q ^ 2 := by
          have h1 := mul_le_mul hq1_le hA2 (sq_nonneg _) (by positivity)
          have h2 : (2 : ℝ) * (4 / q ^ 2) = 8 / q ^ 2 := by ring
          linarith
        have h40 : (40 : ℝ) / q ^ 2 ≤ (2 : ℝ) ^ 6 / q ^ 2 := by
          refine div_le_div_of_nonneg_right (by norm_num) (sq_nonneg q)
        have hsum : (32 : ℝ) / q ^ 2 + 8 / q ^ 2 = 40 / q ^ 2 := by ring
        norm_num at hstep ⊢
        linarith
      · -- Inductive step: d = m + 1 with m ≥ 3 and m ≤ k - 1.
        set m := d - 1
        have hm3 : 3 ≤ m := by omega
        have hmd : m + 1 = d := by omega
        have hmk : m ≤ k - 1 := by omega
        have h2m_n : 2 * m + 3 ≤ n := by omega
        have hs_sq_le : 8 * ((2 ^ m : ℝ) ^ 2) ≤ q := by
          rw [hq_eq]
          have h : 8 * (2 ^ m) ^ 2 ≤ 2 ^ n := by
            calc 8 * (2 ^ m) ^ 2 = 2 ^ (2 * m + 3) := by ring
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2m_n
          exact_mod_cast h
        have hsp_sq_le : 32 * ((2 ^ (m - 1) : ℝ) ^ 2) ≤ q := by
          rw [hq_eq]
          have h : 32 * (2 ^ (m - 1)) ^ 2 ≤ 2 ^ n := by
            have heq : 2 * (m - 1) + 5 = 2 * m + 3 := by omega
            calc 32 * (2 ^ (m - 1)) ^ 2 = 2 ^ (2 * (m - 1) + 5) := by ring
              _ = 2 ^ (2 * m + 3) := by rw [heq]
              _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2m_n
          exact_mod_cast h
        have hsp_ge4 : (4 : ℝ) ≤ (2 ^ (m - 1) : ℝ) := by
          have h : 4 ≤ 2 ^ (m - 1) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast h
        have hs_ge2 : (2 : ℝ) ≤ (2 ^ m : ℝ) := by
          have h : 2 ≤ 2 ^ m := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast h
        have hstep := normSq_f_dev_succ_le (K := K) m (by omega) (by omega) (by linarith)
        have hcs := f_dev_zero_sq_succ_le (K := K) (m - 1) (by omega) (by omega) (by nlinarith)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hcs
        rw [hmd] at hstep
        have hal_m : alphaSq q (2 ^ m : ℝ) ≤ ((2 ^ m : ℝ) ^ 2) / q :=
          alphaSq_le_div hs_ge2 (by linarith)
        have hal_prev : (q / (q - 1)) * alphaSq q (2 ^ (m - 1) : ℝ) ≤ ((2 ^ (m - 1) : ℝ) ^ 2) / q :=
          q_div_sub_one_mul_alphaSq_le hsp_ge4 hsp_sq_le
        have hIH_m : normSq (f_dev K m) ≤ (2 : ℝ) ^ (expE m) / q ^ ((m + 1) / 2) :=
          ih m (by omega) (by omega) (by omega)
        have hIH_prev : normSq (f_dev K (m - 1)) ≤ (2 : ℝ) ^ (expE (m - 1)) / q ^ (m / 2) := by
          have h := ih (m - 1) (by omega) (by omega) (by omega)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
        have hfib : normSq (f_dev K d) ≤
            ((2 ^ m : ℝ) ^ 2 / q) * ((2 : ℝ) ^ (expE m) / q ^ ((m + 1) / 2)) +
            ((2 ^ (m - 1) : ℝ) ^ 2 / q) * ((2 : ℝ) ^ (expE (m - 1)) / q ^ (m / 2)) := by
          have hT1 : alphaSq q (2 ^ m : ℝ) * normSq (f_dev K m) ≤
              ((2 ^ m : ℝ) ^ 2 / q) * ((2 : ℝ) ^ (expE m) / q ^ ((m + 1) / 2)) :=
            mul_le_mul hal_m hIH_m (normSq_nonneg _) (by positivity)
          have hT2 : (q / (q - 1)) * (f_dev K m 0) ^ 2 ≤
              ((2 ^ (m - 1) : ℝ) ^ 2 / q) * ((2 : ℝ) ^ (expE (m - 1)) / q ^ (m / 2)) := by
            have h1 : (q / (q - 1)) * (f_dev K m 0) ^ 2 ≤
                ((q / (q - 1)) * alphaSq q (2 ^ (m - 1) : ℝ)) * normSq (f_dev K (m - 1)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hcs (div_nonneg (le_of_lt hq_pos) (le_of_lt hq1_pos))
            exact le_trans h1 (mul_le_mul hal_prev hIH_prev (normSq_nonneg _) (by positivity))
          linarith
        refine le_trans hfib ?_
        rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
        · have hj2 : 2 ≤ j := by omega
          have hm_eq : m = 2 * j := by omega
          have hd_eq : d = 2 * j + 1 := by omega
          have hm1_eq : m - 1 = 2 * (j - 1) + 1 := by omega
          have hdiv_d : (d + 1) / 2 = j + 1 := by omega
          have hdiv_m : (m + 1) / 2 = j := by omega
          have hdiv_m1 : m / 2 = j := by omega
          rw [hdiv_d, hdiv_m, hdiv_m1, hm1_eq, hm_eq, hd_eq, expE_even, expE_odd, expE_odd]
          have hE1 : 2 * (2 * j) + (2 * j ^ 2 - j) + 1 = 2 * j ^ 2 + 3 * j + 1 := by
            have hle : j ≤ 2 * j ^ 2 := by nlinarith
            omega
          have hE2 : 2 * (2 * (j - 1) + 1) + (2 * (j - 1) ^ 2 + 3 * (j - 1) + 1) + 3 =
              2 * j ^ 2 + 3 * j + 1 := by
            have hj1 : 1 ≤ j := by omega
            zify [hj1]
            ring
          have h2eq : (2 * (j - 1) + 1) * 2 = 2 * (2 * (j - 1) + 1) := by ring
          have h2eq' : (2 * j) * 2 = 2 * (2 * j) := by ring
          rw [show ((2 ^ (2 * j) : ℝ) ^ 2) = (2 : ℝ) ^ (2 * (2 * j)) by rw [← pow_mul, h2eq'],
              show ((2 ^ (2 * (j - 1) + 1) : ℝ) ^ 2) = (2 : ℝ) ^ (2 * (2 * (j - 1) + 1)) by
                rw [← pow_mul, h2eq]]
          have hA : ((2 : ℝ) ^ (2 * (2 * j)) / q) * ((2 : ℝ) ^ (2 * j ^ 2 - j) / q ^ j) =
              (1 / 2) * ((2 : ℝ) ^ (2 * j ^ 2 + 3 * j + 1) / q ^ (j + 1)) := by
            rw [div_mul_div_comm, ← pow_add, ← pow_succ', ← hE1, pow_succ]
            ring
          have hB : ((2 : ℝ) ^ (2 * (2 * (j - 1) + 1)) / q) *
                ((2 : ℝ) ^ (2 * (j - 1) ^ 2 + 3 * (j - 1) + 1) / q ^ j) =
              (1 / 8) * ((2 : ℝ) ^ (2 * j ^ 2 + 3 * j + 1) / q ^ (j + 1)) := by
            rw [div_mul_div_comm, ← pow_add, ← pow_succ', ← hE2, pow_add]
            norm_num
            ring
          rw [hA, hB]
          have hpos : 0 ≤ (2 : ℝ) ^ (2 * j ^ 2 + 3 * j + 1) / q ^ (j + 1) := by positivity
          linarith
        · have hj1 : 1 ≤ j := by omega
          have hm_eq : m = 2 * j + 1 := by omega
          have hd_eq : d = 2 * (j + 1) := by omega
          have hm1_eq : m - 1 = 2 * j := by omega
          have hdiv_d : (d + 1) / 2 = j + 1 := by omega
          have hdiv_m : (m + 1) / 2 = j + 1 := by omega
          have hdiv_m1 : m / 2 = j := by omega
          have hrat_le : (2 ^ m : ℝ) ^ 2 / q ≤ 1 / 8 := by
            rw [div_le_div_iff₀ hq_pos (by norm_num)]
            linarith
          have hterm1 : ((2 ^ m : ℝ) ^ 2 / q) * ((2 : ℝ) ^ (expE m) / q ^ ((m + 1) / 2)) ≤
              (1 / 8) * ((2 : ℝ) ^ (expE m) / q ^ ((m + 1) / 2)) :=
            mul_le_mul_of_nonneg_right hrat_le (by positivity)
          refine le_trans (add_le_add hterm1 le_rfl) ?_
          rw [hdiv_d, hdiv_m, hdiv_m1, hm1_eq, hm_eq, hd_eq, expE_odd, expE_even, expE_even]
          have hE_eq : 2 * (j + 1) ^ 2 - (j + 1) = 2 * j ^ 2 + 3 * j + 1 := by
            zify [show j + 1 ≤ 2 * (j + 1) ^ 2 by nlinarith]
            ring
          have hE2 : 2 * (2 * j) + (2 * j ^ 2 - j) + 1 = 2 * j ^ 2 + 3 * j + 1 := by
            have hle : j ≤ 2 * j ^ 2 := by nlinarith
            omega
          have hB : ((2 ^ (2 * j) : ℝ) ^ 2 / q) * ((2 : ℝ) ^ (2 * j ^ 2 - j) / q ^ j) =
              (1 / 2) * ((2 : ℝ) ^ (2 * j ^ 2 + 3 * j + 1) / q ^ (j + 1)) := by
            have h2eq : (2 * j) * 2 = 2 * (2 * j) := by ring
            rw [show ((2 ^ (2 * j) : ℝ) ^ 2) = (2 : ℝ) ^ (2 * (2 * j)) by rw [← pow_mul, h2eq]]
            rw [div_mul_div_comm, ← pow_add, ← pow_succ', ← hE2, pow_succ]
            ring
          rw [hE_eq, hB]
          have hpos : 0 ≤ (2 : ℝ) ^ (2 * j ^ 2 + 3 * j + 1) / q ^ (j + 1) := by positivity
          linarith

lemma f_dev_zero_sq_lt_ge6 {k : ℕ} (hk : 6 ≤ k) (hn : 2 * k + 1 ≤ Module.finrank (ZMod 2) K) :
    (f_dev K k 0) ^ 2 < 1 / (Fintype.card K : ℝ) ^ 2 := by
  set n := Module.finrank (ZMod 2) K
  set q : ℝ := (Fintype.card K : ℝ)
  have hq_eq : q = (2 : ℝ) ^ n := by
    have h := card_eq_two_pow_finrank (K := K)
    dsimp only [q, n]
    exact_mod_cast h
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  have hs_sq_le : (2 ^ (k - 1) : ℝ) ^ 2 ≤ q := by
    rw [hq_eq]
    have h : (2 ^ (k - 1)) ^ 2 ≤ 2 ^ n := by
      calc (2 ^ (k - 1)) ^ 2 = 2 ^ (2 * (k - 1)) := by rw [← pow_mul]; ring_nf
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h
  have hs_ge2 : (2 : ℝ) ≤ (2 ^ (k - 1) : ℝ) := by
    have : 2 ≤ 2 ^ (k - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hs_lt : (2 ^ (k - 1) : ℝ) < q := by nlinarith
  have hcs := f_dev_zero_sq_succ_le (K := K) (k - 1) (by omega) (by omega) hs_lt
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hcs
  have hal : alphaSq q (2 ^ (k - 1) : ℝ) ≤ ((2 ^ (k - 1) : ℝ) ^ 2) / q :=
    alphaSq_le_div hs_ge2 hs_sq_le
  have hNk1 : normSq (f_dev K (k - 1)) ≤ (2 : ℝ) ^ (expE (k - 1)) / q ^ (k / 2) := by
    have h := normSq_f_dev_ind (K := K) (by omega) hn (k - 1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  have hbound : (f_dev K k 0) ^ 2 ≤
      ((2 : ℝ) ^ (2 * (k - 1) + expE (k - 1))) / q ^ (k / 2 + 1) := by
    have h1 := le_trans hcs (mul_le_mul hal hNk1 (normSq_nonneg _) (by positivity))
    have h2 : ((2 ^ (k - 1) : ℝ) ^ 2 / q) * ((2 : ℝ) ^ (expE (k - 1)) / q ^ (k / 2)) =
        (2 : ℝ) ^ (2 * (k - 1) + expE (k - 1)) / q ^ (k / 2 + 1) := by
      have h2e : (k - 1) * 2 = 2 * (k - 1) := by ring
      rw [show ((2 ^ (k - 1) : ℝ) ^ 2) = (2 : ℝ) ^ (2 * (k - 1)) by rw [← pow_mul, h2e],
          div_mul_div_comm, ← pow_add, ← pow_succ']
    linarith
  refine lt_of_le_of_lt hbound ?_
  have hexp_lt : 2 * (k - 1) + expE (k - 1) < n * (k / 2 - 1) := by
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj3 : 3 ≤ j := by omega
      have hk1 : k - 1 = 2 * (j - 1) + 1 := by omega
      have hkd : k / 2 - 1 = j - 1 := by omega
      have hnj : 4 * j + 1 ≤ n := by omega
      rw [hk1, hkd, expE_odd]
      have hmul : (4 * j + 1) * (j - 1) ≤ n * (j - 1) := Nat.mul_le_mul_right (j - 1) hnj
      have hstrict : 2 * (2 * (j - 1) + 1) + (2 * (j - 1) ^ 2 + 3 * (j - 1) + 1) <
          (4 * j + 1) * (j - 1) := by
        zify [show 1 ≤ j by omega]
        nlinarith
      omega
    · have hj3 : 3 ≤ j := by omega
      have hk1 : k - 1 = 2 * j := by omega
      have hkd : k / 2 - 1 = j - 1 := by omega
      have hnj : 4 * j + 3 ≤ n := by omega
      rw [hk1, hkd, expE_even]
      have hmul : (4 * j + 3) * (j - 1) ≤ n * (j - 1) := Nat.mul_le_mul_right (j - 1) hnj
      have hstrict : 2 * (2 * j) + (2 * j ^ 2 - j) < (4 * j + 3) * (j - 1) := by
        have hjle : j ≤ 2 * j ^ 2 := by nlinarith
        zify [hjle, show 1 ≤ j by omega]
        nlinarith
      omega
  have hpow_lt : (2 : ℝ) ^ (2 * (k - 1) + expE (k - 1)) < q ^ (k / 2 - 1) := by
    rw [hq_eq, ← pow_mul]
    have hnat : 2 ^ (2 * (k - 1) + expE (k - 1)) < 2 ^ (n * (k / 2 - 1)) :=
      Nat.pow_lt_pow_right (by norm_num) hexp_lt
    exact_mod_cast hnat
  have hsplit : q ^ (k / 2 + 1) = q ^ (k / 2 - 1) * q ^ 2 := by
    have heq : k / 2 + 1 = (k / 2 - 1) + 2 := by omega
    rw [heq, pow_add]
  rw [hsplit, ← div_div]
  exact div_lt_div_of_pos_right ((div_lt_one (by positivity)).mpr hpow_lt) (sq_pos_of_pos hq_pos)

/-! ### Existence of a zero-`tau` subspace for all non-exceptional `(k, n)` -/

lemma exists_tau_eq_zero_of_f_dev_lt {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Module.finrank (ZMod 2) K)
    (hlt : (f_dev K k 0) ^ 2 < 1 / (Fintype.card K : ℝ) ^ 2) :
    ∃ H : Submodule (ZMod 2) K, Module.finrank (ZMod 2) H = k ∧ tau H = 0 := by
  set q : ℝ := (Fintype.card K : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hp_pos : 0 < p_dist K k 0 := by
    by_contra hle
    push Not at hle
    have hp0 : p_dist K k 0 = 0 := by
      have hnn : 0 ≤ p_dist K k 0 := by unfold p_dist; positivity
      linarith
    have hf : f_dev K k 0 = -q⁻¹ := by
      unfold f_dev unif
      rw [hp0, zero_sub]
    rw [hf, neg_sq, inv_pow, ← one_div] at hlt
    exact lt_irrefl _ hlt
  have hB_pos : 0 < (B_cnt K k : ℝ) := Nat.cast_pos.mpr (B_cnt_pos k hk hkn)
  have hh_pos : 0 < h_cnt K k 0 := by
    unfold p_dist at hp_pos
    have hreal : 0 < (h_cnt K k 0 : ℝ) := (div_pos_iff_of_pos_right hB_pos).mp hp_pos
    exact_mod_cast hreal
  unfold h_cnt at hh_pos
  rcases Finset.card_pos.mp hh_pos with ⟨H, hH⟩
  classical
  simp only [Finset.mem_filter, mem_subFinsetDim1] at hH
  exact ⟨H, hH.1.1, hH.2⟩

lemma exists_invSum_eq_zero_of_ge_four_not_exceptional {k : ℕ} (hk : 4 ≤ k)
    (hn : 2 * k + 1 ≤ Module.finrank (ZMod 2) K)
    (hne49 : ¬ (k = 4 ∧ Module.finrank (ZMod 2) K = 9))
    (hne511 : ¬ (k = 5 ∧ Module.finrank (ZMod 2) K = 11)) :
    ∃ E : Submodule (ZMod 2) K, Module.finrank (ZMod 2) E = k ∧ invSum E = 0 := by
  have hlt : (f_dev K k 0) ^ 2 < 1 / (Fintype.card K : ℝ) ^ 2 := by
    by_cases hk4 : k = 4
    · subst hk4
      have hn10 : 10 ≤ Module.finrank (ZMod 2) K := by omega
      exact f_dev_zero_sq_lt_k4 hn10
    · by_cases hk5 : k = 5
      · subst hk5
        have hn12 : 12 ≤ Module.finrank (ZMod 2) K := by omega
        exact f_dev_zero_sq_lt_k5 hn12
      · exact f_dev_zero_sq_lt_ge6 (by omega) hn
  rcases exists_tau_eq_zero_of_f_dev_lt (by omega) (by omega) hlt with ⟨H, hdimH, htauH⟩
  rcases exists_invSum_eq_zero_of_tau_eq_zero H (by omega) (by omega) htauH with ⟨A, hdimA, hinvA⟩
  exact ⟨A, by rw [hdimA, hdimH], hinvA⟩

end Analysis


-- ===== SmallCases.lean =====



section BitPoly

/-! ### Bit-encoded polynomials over `ZMod 2` for `(k, n) ∈ {(4, 9), (5, 11)}` -/

noncomputable def natToPoly : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | n + 1 =>
    (if (n + 1) % 2 = 1 then 1 else 0) + Polynomial.X * natToPoly ((n + 1) / 2)

lemma natToPoly_zero : natToPoly 0 = 0 := by
  rw [natToPoly]

lemma natToPoly_eq (n : ℕ) :
    natToPoly n = (if n % 2 = 1 then 1 else 0) + Polynomial.X * natToPoly (n / 2) := by
  cases n with
  | zero => simp [natToPoly_zero]
  | succ m => rw [natToPoly]

lemma natToPoly_one : natToPoly 1 = 1 := by
  rw [natToPoly_eq]
  simp [natToPoly_zero]

lemma natToPoly_two_mul (n : ℕ) : natToPoly (2 * n) = Polynomial.X * natToPoly n := by
  rw [natToPoly_eq]
  have hm : (2 * n) % 2 = 0 := Nat.mul_mod_right 2 n
  have hd : (2 * n) / 2 = n := Nat.mul_div_right n (by norm_num)
  simp [hm, hd]

lemma natToPoly_shiftLeft (n : ℕ) :
    ∀ s : ℕ, natToPoly (n <<< s) = Polynomial.X ^ s * natToPoly n
  | 0 => by simp
  | s + 1 => by
    rw [Nat.shiftLeft_succ, natToPoly_two_mul, natToPoly_shiftLeft n s, pow_succ', mul_assoc]

lemma testBit_zero_eq_mod_two (n : ℕ) : n.testBit 0 = decide (n % 2 = 1) := by
  simp [Nat.testBit_zero]

lemma natToPoly_xor : ∀ a b : ℕ, natToPoly (a ^^^ b) = natToPoly a + natToPoly b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b
    by_cases ha : a = 0
    · subst ha; simp [natToPoly_zero]
    · by_cases hb : b = 0
      · subst hb; simp [natToPoly_zero]
      · rw [natToPoly_eq (a ^^^ b), natToPoly_eq a, natToPoly_eq b]
        have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
          simp only [← Nat.shiftRight_eq_div_pow _ 1, Nat.shiftRight_xor_distrib]
        have htb0 : (a ^^^ b).testBit 0 = (a.testBit 0 ^^ b.testBit 0) := Nat.testBit_xor a b 0
        rw [testBit_zero_eq_mod_two, testBit_zero_eq_mod_two, testBit_zero_eq_mod_two] at htb0
        have hconst : (if (a ^^^ b) % 2 = 1 then (1 : Polynomial (ZMod 2)) else 0) =
            (if a % 2 = 1 then 1 else 0) + (if b % 2 = 1 then 1 else 0) := by
          have ha2 : a % 2 < 2 := Nat.mod_lt a (by norm_num)
          have hb2 : b % 2 < 2 := Nat.mod_lt b (by norm_num)
          have hab2 : (a ^^^ b) % 2 < 2 := Nat.mod_lt _ (by norm_num)
          have h11 : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
            rw [← map_one Polynomial.C, ← map_add]
            have : (1 : ZMod 2) + 1 = 0 := by decide
            rw [this, map_zero]
          interval_cases (a % 2) <;> interval_cases (b % 2) <;> interval_cases ((a ^^^ b) % 2) <;>
            simp_all
        rw [hdiv, ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by norm_num)) (b / 2),
            mul_add, hconst]
        ring

/-- Fuel-bounded carryless multiplication over `F_2` (structurally recursive for instant `decide`). -/
def bitMulAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    (if a % 2 = 1 then b else 0) ^^^ (2 * bitMulAux fuel (a / 2) b)

def bitMul (a b : ℕ) : ℕ := bitMulAux 16 a b

lemma natToPoly_bitMulAux :
    ∀ fuel a b : ℕ, a < 2 ^ fuel → natToPoly (bitMulAux fuel a b) = natToPoly a * natToPoly b
  | 0, a, b, ha => by
    have ha0 : a = 0 := by omega
    subst ha0
    simp [bitMulAux, natToPoly_zero]
  | fuel + 1, a, b, ha => by
    have hdiv_lt : a / 2 < 2 ^ fuel := by rw [pow_succ] at ha; omega
    rw [bitMulAux, natToPoly_xor, natToPoly_two_mul,
        natToPoly_bitMulAux fuel (a / 2) b hdiv_lt, natToPoly_eq a]
    split_ifs <;> simp [natToPoly_zero, add_mul, mul_assoc]

lemma natToPoly_bitMul {a b : ℕ} (ha : a < 2 ^ 16) :
    natToPoly (bitMul a b) = natToPoly a * natToPoly b :=
  natToPoly_bitMulAux 16 a b ha

lemma natToPoly_coeff_zero (n : ℕ) :
    (natToPoly n).coeff 0 = if n % 2 = 1 then 1 else 0 := by
  rw [natToPoly_eq, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero]
  split_ifs <;> simp

lemma natToPoly_eq_zero_imp : ∀ m : ℕ, natToPoly m = 0 → m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ihm =>
    intro hm0
    by_cases hm : m = 0
    · exact hm
    · have hc0 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hm0
      rw [natToPoly_coeff_zero, Polynomial.coeff_zero] at hc0
      have hmod : m % 2 = 0 := by
        have hlt : m % 2 < 2 := Nat.mod_lt m (by norm_num)
        by_contra hne0
        have hm1 : m % 2 = 1 := by omega
        simp [hm1] at hc0
      rw [natToPoly_eq, if_neg (by omega), zero_add] at hm0
      have hdiv0 : natToPoly (m / 2) = 0 :=
        (mul_eq_zero.mp hm0).resolve_left Polynomial.X_ne_zero
      have hdiv_eq : m / 2 = 0 :=
        ihm (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by norm_num)) hdiv0
      omega

lemma natToPoly_eq_zero_iff (n : ℕ) : natToPoly n = 0 ↔ n = 0 :=
  ⟨natToPoly_eq_zero_imp n, fun h => h ▸ natToPoly_zero⟩

lemma natToPoly_injective : Function.Injective natToPoly := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hab
    by_cases ha : a = 0
    · subst ha
      rw [natToPoly_zero] at hab
      exact (natToPoly_eq_zero_imp b hab.symm).symm
    · have hc0 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) hab
      rw [natToPoly_coeff_zero, natToPoly_coeff_zero] at hc0
      have hmod_eq : a % 2 = b % 2 := by
        have ha2 : a % 2 < 2 := Nat.mod_lt a (by norm_num)
        have hb2 : b % 2 < 2 := Nat.mod_lt b (by norm_num)
        interval_cases (a % 2) <;> interval_cases (b % 2) <;> simp_all
      rw [natToPoly_eq a, natToPoly_eq b, hmod_eq] at hab
      have hXeq : Polynomial.X * natToPoly (a / 2) = Polynomial.X * natToPoly (b / 2) :=
        add_left_cancel hab
      have hdiv_poly : natToPoly (a / 2) = natToPoly (b / 2) :=
        mul_left_cancel₀ Polynomial.X_ne_zero hXeq
      have hdiv_eq : a / 2 = b / 2 :=
        ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by norm_num)) hdiv_poly
      omega

lemma natToPoly_natDegree_lt : ∀ d n : ℕ, n < 2 ^ d → n ≠ 0 → (natToPoly n).natDegree < d := by
  intro d
  induction d with
  | zero =>
    intro n hn hne
    omega
  | succ d ih =>
    intro n hn hne
    rw [natToPoly_eq]
    by_cases hdiv : n / 2 = 0
    · rw [hdiv, natToPoly_zero, mul_zero, add_zero]
      have hm1 : n % 2 = 1 := by omega
      rw [if_pos hm1, Polynomial.natDegree_one]
      omega
    · have hlt : (natToPoly (n / 2)).natDegree < d :=
        ih (n / 2) (by rw [pow_succ] at hn; omega) hdiv
      have hne_div : natToPoly (n / 2) ≠ 0 := fun h0 => hdiv ((natToPoly_eq_zero_iff _).mp h0)
      have hdeg_mul : (Polynomial.X * natToPoly (n / 2)).natDegree =
          (natToPoly (n / 2)).natDegree + 1 := Polynomial.natDegree_X_mul hne_div
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
      rw [max_lt_iff]
      refine ⟨?_, by omega⟩
      split_ifs <;> simp

lemma natToPoly_natDegree_eq : ∀ d n : ℕ, 2 ^ d ≤ n → n < 2 ^ (d + 1) →
    (natToPoly n).natDegree = d := by
  intro d
  induction d with
  | zero =>
    intro n h1 h2
    have hn : n = 1 := by omega
    subst hn
    rw [natToPoly_one, Polynomial.natDegree_one]
  | succ d ih =>
    intro n h1 h2
    rw [natToPoly_eq]
    have hdiv1 : 2 ^ d ≤ n / 2 := by rw [pow_succ] at h1; omega
    have hdiv2 : n / 2 < 2 ^ (d + 1) := by rw [pow_succ] at h2; omega
    have hdiv_ne : n / 2 ≠ 0 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hne_div : natToPoly (n / 2) ≠ 0 := fun h0 => hdiv_ne ((natToPoly_eq_zero_iff _).mp h0)
    have hdeg_div : (natToPoly (n / 2)).natDegree = d := ih (n / 2) hdiv1 hdiv2
    have hdeg_mul : (Polynomial.X * natToPoly (n / 2)).natDegree = d + 1 := by
      rw [Polynomial.natDegree_X_mul hne_div, hdeg_div]
    have hdeg_const : ((if n % 2 = 1 then (1 : Polynomial (ZMod 2)) else 0)).natDegree <
        (Polynomial.X * natToPoly (n / 2)).natDegree := by
      rw [hdeg_mul]
      split_ifs <;> simp
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_const, hdeg_mul]

lemma exists_natToPoly_of_natDegree_lt : ∀ d : ℕ, ∀ p : Polynomial (ZMod 2),
    (p = 0 ∨ p.natDegree < d) → ∃ m : ℕ, m < 2 ^ d ∧ natToPoly m = p := by
  intro d
  induction d with
  | zero =>
    intro p hp
    rcases hp with rfl | hlt
    · exact ⟨0, by norm_num, natToPoly_zero⟩
    · omega
  | succ d ih =>
    intro p hp
    let q : Polynomial (ZMod 2) := p.divX
    have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.X * q := by
      rw [add_comm]
      exact (Polynomial.X_mul_divX_add p).symm
    have hq_deg : q = 0 ∨ q.natDegree < d := by
      by_cases hq0 : q = 0
      · exact Or.inl hq0
      · right
        rcases hp with rfl | hlt
        · exfalso; exact hq0 (by simp [q])
        · have h1 : q.natDegree = p.natDegree - 1 := Polynomial.natDegree_divX_eq_natDegree_tsub_one
          have hpos : 0 < p.natDegree := by
            by_contra hp0
            have hdeg0 : p.natDegree = 0 := by omega
            have hq' : q = p.divX := rfl
            have : q = 0 := by
              rw [hq', Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
              simp
            exact hq0 this
          omega
    rcases ih q hq_deg with ⟨m, hm_lt, hm_eq⟩
    rcases zmod2_eq_zero_or_one (p.coeff 0) with hc | hc
    · refine ⟨2 * m, by rw [pow_succ]; omega, ?_⟩
      rw [natToPoly_two_mul, hm_eq, hp_eq, hc, map_zero, zero_add]
    · refine ⟨2 * m + 1, by rw [pow_succ]; omega, ?_⟩
      rw [natToPoly_eq]
      have hmod : (2 * m + 1) % 2 = 1 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [if_pos hmod, hdiv, hm_eq, hp_eq, hc, map_one]

/-! ### Bit-level polynomial division over `ZMod 2` for irreducibility certificates -/

def bitDivStep (u du shift a q : ℕ) : ℕ × ℕ :=
  if a.testBit (du + shift) then (a ^^^ (u <<< shift), q ^^^ (1 <<< shift))
  else (a, q)

def bitDivMod (u du : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, q => bitDivStep u du 0 a q
  | s + 1, a, q =>
    let p := bitDivStep u du (s + 1) a q
    bitDivMod u du s p.1 p.2

lemma bitDivStep_poly (u du shift a q : ℕ) :
    let p := bitDivStep u du shift a q
    natToPoly p.1 + natToPoly u * natToPoly p.2 = natToPoly a + natToPoly u * natToPoly q := by
  unfold bitDivStep
  split_ifs
  · dsimp only
    rw [natToPoly_xor, natToPoly_xor, natToPoly_shiftLeft, natToPoly_shiftLeft, natToPoly_one,
        mul_one, mul_add]
    have hself : ∀ x : Polynomial (ZMod 2), x + x = 0 := fun x => CharTwo.add_self_eq_zero x
    calc natToPoly a + Polynomial.X ^ shift * natToPoly u +
          (natToPoly u * natToPoly q + natToPoly u * Polynomial.X ^ shift)
        = natToPoly a + natToPoly u * natToPoly q +
          (Polynomial.X ^ shift * natToPoly u + Polynomial.X ^ shift * natToPoly u) := by ring
      _ = natToPoly a + natToPoly u * natToPoly q := by rw [hself, add_zero]
  · rfl

lemma bitDivMod_poly (u du : ℕ) :
    ∀ s a q : ℕ,
      let p := bitDivMod u du s a q
      natToPoly p.1 + natToPoly u * natToPoly p.2 = natToPoly a + natToPoly u * natToPoly q
  | 0, a, q => bitDivStep_poly u du 0 a q
  | s + 1, a, q => by
    dsimp only [bitDivMod]
    rw [bitDivMod_poly u du s, bitDivStep_poly]

lemma testBit_top_of_bounds {x k : ℕ} (h1 : 2 ^ k ≤ x) (h2 : x < 2 ^ (k + 1)) :
    x.testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : x / 2 ^ k = 1 := by
    have hle : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by simpa using h1)
    have hlt : x / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by
      rw [pow_succ] at h2; omega)
    omega
  simp [hdiv]

lemma lt_two_pow_of_forall_testBit_false {x k : ℕ} (h : ∀ i ≥ k, x.testBit i = false) :
    x < 2 ^ k := by
  by_contra hge
  push Not at hge
  have hx0 : x ≠ 0 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    omega
  set m := Nat.log 2 x
  have hm1 : 2 ^ m ≤ x := Nat.pow_log_le_self 2 hx0
  have hm2 : x < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hkm : k ≤ m := Nat.le_log_of_pow_le (by norm_num) hge
  have ht := testBit_top_of_bounds hm1 hm2
  have hf := h m hkm
  rw [ht] at hf
  cases hf

lemma bitDivStep_lt {u du shift a q : ℕ}
    (hu1 : 2 ^ du ≤ u) (hu2 : u < 2 ^ (du + 1)) (ha : a < 2 ^ (du + shift + 1)) :
    (bitDivStep u du shift a q).1 < 2 ^ (du + shift) := by
  unfold bitDivStep
  split_ifs with hbit
  · dsimp only
    apply lt_two_pow_of_forall_testBit_false
    intro i hi
    rw [Nat.testBit_xor]
    have ha_ge : a.testBit i = (if i = du + shift then true else false) := by
      by_cases hieq : i = du + shift
      · subst hieq; simp [hbit]
      · rw [if_neg hieq]
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hu_sh : (u <<< shift).testBit i = (if i = du + shift then true else false) := by
      rw [Nat.testBit_shiftLeft]
      by_cases hieq : i = du + shift
      · subst hieq
        have hge : shift ≤ du + shift := by omega
        have hsub : du + shift - shift = du := by omega
        simp [hge, hsub, testBit_top_of_bounds hu1 hu2]
      · rw [if_neg hieq]
        have hge : shift ≤ i := by omega
        have hlt_u : u < 2 ^ (i - shift) :=
          lt_of_lt_of_le hu2 (Nat.pow_le_pow_right (by norm_num) (by omega))
        simp [hge, Nat.testBit_lt_two_pow hlt_u]
    rw [ha_ge, hu_sh]
    split_ifs <;> rfl
  · dsimp only
    have htop_false : a.testBit (du + shift) = false := Bool.eq_false_iff.mpr hbit
    have hdiv : a / 2 ^ (du + shift) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      rw [pow_succ] at ha
      omega
    have hmod : (a / 2 ^ (du + shift)) % 2 = 0 := by
      have htb : a.testBit (du + shift) = decide (a / 2 ^ (du + shift) % 2 = 1) :=
        Nat.testBit_eq_decide_div_mod_eq
      rw [htop_false] at htb
      have : ¬ (a / 2 ^ (du + shift) % 2 = 1) := by simpa using htb.symm
      omega
    have hq0 : a / 2 ^ (du + shift) = 0 := by
      have hdm := Nat.div_add_mod (a / 2 ^ (du + shift)) 2
      rw [hmod, add_zero, Nat.div_eq_of_lt hdiv] at hdm
      simpa using hdm.symm
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hq0

lemma bitDivMod_lt {u du : ℕ} (hu1 : 2 ^ du ≤ u) (hu2 : u < 2 ^ (du + 1)) :
    ∀ s a q : ℕ, a < 2 ^ (du + s + 1) → (bitDivMod u du s a q).1 < 2 ^ du
  | 0, a, q, ha => by
    have h := bitDivStep_lt (shift := 0) (q := q) hu1 hu2 ha
    simpa [bitDivMod] using h
  | s + 1, a, q, ha => by
    dsimp only [bitDivMod]
    have h1 : (bitDivStep u du (s + 1) a q).1 < 2 ^ (du + s + 1) := by
      have := bitDivStep_lt (shift := s + 1) (q := q) hu1 hu2 (by simpa [add_assoc] using ha)
      simpa [add_assoc] using this
    exact bitDivMod_lt hu1 hu2 s _ _ h1

lemma bitDivMod_rem_eq_zero_of_dvd {pNat u du s : ℕ}
    (hu1 : 2 ^ du ≤ u) (hu2 : u < 2 ^ (du + 1)) (hp : pNat < 2 ^ (du + s + 1))
    (hdvd : natToPoly u ∣ natToPoly pNat) :
    (bitDivMod u du s pNat 0).1 = 0 := by
  let res := bitDivMod u du s pNat 0
  have hpoly : natToPoly res.1 + natToPoly u * natToPoly res.2 = natToPoly pNat := by
    have h := bitDivMod_poly u du s pNat 0
    simpa [res, natToPoly_zero] using h
  have hr_dvd : natToPoly u ∣ natToPoly res.1 := by
    have hr_eq : natToPoly res.1 = natToPoly pNat + natToPoly u * natToPoly res.2 := by
      have h := congrArg (· + natToPoly u * natToPoly res.2) hpoly
      have hself : natToPoly u * natToPoly res.2 + natToPoly u * natToPoly res.2 = 0 :=
        CharTwo.add_self_eq_zero _
      simpa [add_assoc, hself] using h
    rw [hr_eq]
    exact dvd_add hdvd (dvd_mul_right _ _)
  have hr_lt : res.1 < 2 ^ du := bitDivMod_lt hu1 hu2 s pNat 0 hp
  by_contra hr0
  have hr_poly_ne : natToPoly res.1 ≠ 0 := fun h0 => hr0 ((natToPoly_eq_zero_iff _).mp h0)
  have hdeg_r : (natToPoly res.1).natDegree < du := natToPoly_natDegree_lt du res.1 hr_lt hr0
  have hdeg_u : (natToPoly u).natDegree = du := natToPoly_natDegree_eq du u hu1 hu2
  have hle : (natToPoly u).natDegree ≤ (natToPoly res.1).natDegree :=
    Polynomial.natDegree_le_of_dvd hr_dvd hr_poly_ne
  omega

/-- Generic irreducibility certificate for `natToPoly pNat` of degree `n`. -/
lemma irreducible_natToPoly {pNat n : ℕ} (hn2 : 2 ≤ n)
    (hp1 : 2 ^ n ≤ pNat) (hp2 : pNat < 2 ^ (n + 1))
    (hcheck : ∀ d : Fin (n / 2), ∀ u : Fin (2 ^ (d.1 + 1)),
      (bitDivMod (u.1 + 2 ^ (d.1 + 1)) (d.1 + 1) (n - (d.1 + 1)) pNat 0).1 ≠ 0) :
    Irreducible (natToPoly pNat) := by
  have hdegP : (natToPoly pNat).natDegree = n := natToPoly_natDegree_eq n pNat hp1 hp2
  have hPne : natToPoly pNat ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdegP; omega
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hunit
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hPne (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hPne (by rw [hab, h, mul_zero])
    have hdeg_add : a.natDegree + b.natDegree = n := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdegP]
    by_cases hda : a.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha0, hda]
      rfl
    · by_cases hdb : b.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb0, hdb]
        rfl
      · exfalso
        have hex : ∃ f : Polynomial (ZMod 2), f ≠ 0 ∧ 1 ≤ f.natDegree ∧ f.natDegree ≤ n / 2 ∧
            f ∣ natToPoly pNat := by
          by_cases hle : a.natDegree ≤ b.natDegree
          · exact ⟨a, ha0, by omega, by omega, ⟨b, hab⟩⟩
          · exact ⟨b, hb0, by omega, by omega, ⟨a, by rw [mul_comm, hab]⟩⟩
        rcases hex with ⟨f, hf0, hfd1, hfd2, hfdvd⟩
        set du := f.natDegree
        rcases exists_natToPoly_of_natDegree_lt (du + 1) f (Or.inr (Nat.lt_succ_self _)) with
          ⟨u, hu_lt, hu_eq⟩
        have hu_ge : 2 ^ du ≤ u := by
          by_contra hlt
          push Not at hlt
          have hu0 : u ≠ 0 := fun h0 => hf0 (by rw [← hu_eq, h0, natToPoly_zero])
          have := natToPoly_natDegree_lt du u hlt hu0
          rw [hu_eq] at this
          omega
        have hrem0 : (bitDivMod u du (n - du) pNat 0).1 = 0 := by
          refine bitDivMod_rem_eq_zero_of_dvd hu_ge hu_lt ?_ (hu_eq.symm ▸ hfdvd)
          have heq : du + (n - du) + 1 = n + 1 := by omega
          rwa [heq]
        have hd_lt : du - 1 < n / 2 := by omega
        have hu_sub : u - 2 ^ du < 2 ^ du := by
          rw [pow_succ] at hu_lt
          omega
        have hchk := hcheck ⟨du - 1, hd_lt⟩ ⟨u - 2 ^ du, by rwa [Nat.sub_add_cancel hfd1]⟩
        have hdu_eq : (du - 1) + 1 = du := Nat.sub_add_cancel hfd1
        have hu_rec : u - 2 ^ du + 2 ^ du = u := Nat.sub_add_cancel hu_ge
        simp only [hdu_eq, hu_rec] at hchk
        exact hchk hrem0

/-! ### List XOR helpers and generic witness theorem -/

def xorList : List ℕ → ℕ
  | [] => 0
  | a :: l => a ^^^ xorList l

lemma natToPoly_xorList : ∀ l : List ℕ, natToPoly (xorList l) = (l.map natToPoly).sum
  | [] => by simp [xorList, natToPoly_zero]
  | a :: l => by simp [xorList, natToPoly_xor, natToPoly_xorList l]

def maskLinComb {k : ℕ} (basis : Fin k → ℕ) (mask : ℕ) : ℕ :=
  xorList ((List.finRange k).map (fun i => if mask.testBit i.1 then basis i else 0))

lemma sum_fin_eq_list_map_sum {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → M) :
    ∑ i : Fin m, f i = ((List.finRange m).map f).sum := by
  rw [Fin.sum_univ_def]

lemma add_eq_xor_of_disjoint_bits :
    ∀ a b : ℕ, (∀ i : ℕ, (a.testBit i && b.testBit i) = false) → a + b = a ^^^ b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hdisj
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · have hdiv_disj : ∀ i : ℕ, ((a / 2).testBit i && (b / 2).testBit i) = false := by
          intro i
          have h := hdisj (i + 1)
          simpa [Nat.testBit_succ] using h
        have hrec : a / 2 + b / 2 = (a / 2) ^^^ (b / 2) :=
          ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by norm_num)) (b / 2) hdiv_disj
        have h0 : (a.testBit 0 && b.testBit 0) = false := hdisj 0
        rw [testBit_zero_eq_mod_two, testBit_zero_eq_mod_two] at h0
        have ha2 : a % 2 < 2 := Nat.mod_lt a (by norm_num)
        have hb2 : b % 2 < 2 := Nat.mod_lt b (by norm_num)
        have hmod_sum : a % 2 + b % 2 < 2 := by
          interval_cases (a % 2) <;> interval_cases (b % 2) <;> simp_all
        have hdiv_xor : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
          simp only [← Nat.shiftRight_eq_div_pow _ 1, Nat.shiftRight_xor_distrib]
        have hmod_xor : (a ^^^ b) % 2 = a % 2 + b % 2 := by
          have htb0 : (a ^^^ b).testBit 0 = (a.testBit 0 ^^ b.testBit 0) := Nat.testBit_xor a b 0
          rw [testBit_zero_eq_mod_two, testBit_zero_eq_mod_two, testBit_zero_eq_mod_two] at htb0
          have hab2 : (a ^^^ b) % 2 < 2 := Nat.mod_lt _ (by norm_num)
          interval_cases (a % 2) <;> interval_cases (b % 2) <;> interval_cases ((a ^^^ b) % 2) <;>
            simp_all
        omega

lemma exists_zero_sum_from_certificate {n k pNat : ℕ} [NeZero n]
    (hIrred : Irreducible (natToPoly pNat))
    (hp1 : 2 ^ n ≤ pNat) (hp2 : pNat < 2 ^ (n + 1)) (hn15 : n ≤ 15)
    (basis : Fin k → ℕ)
    (invs quots : Fin (2 ^ k) → ℕ)
    (hlin_indep : ∀ m : Fin (2 ^ k), m.1 ≠ 0 → maskLinComb basis m.1 ≠ 0)
    (hcomb_lt : ∀ m : Fin (2 ^ k), maskLinComb basis m.1 < 2 ^ n)
    (hinv0 : invs ⟨0, Nat.two_pow_pos k⟩ = 0)
    (hinv_eq : ∀ m : Fin (2 ^ k), m.1 ≠ 0 →
      bitMul (maskLinComb basis m.1) (invs m) = 1 ^^^ bitMul pNat (quots m))
    (hsum_zero : xorList ((List.finRange (2 ^ k)).map invs) = 0) :
    ∃ E : Submodule (ZMod 2) (GaloisField 2 n),
      Module.finrank (ZMod 2) E = k ∧ ∑ᶠ x ∈ (E : Set (GaloisField 2 n)), x⁻¹ = 0 := by
  classical
  set P : Polynomial (ZMod 2) := natToPoly pNat
  have hdegP : P.natDegree = n := natToPoly_natDegree_eq n pNat hp1 hp2
  have hPne : P ≠ 0 := hIrred.ne_zero
  have : Fact (Irreducible P) := ⟨hIrred⟩
  let K' := AdjoinRoot P
  let pb : PowerBasis (ZMod 2) K' := AdjoinRoot.powerBasis hPne
  have hdimK' : Module.finrank (ZMod 2) K' = n := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdegP]
  have : FiniteDimensional (ZMod 2) K' := Module.Finite.of_basis pb.basis
  have : Finite K' := Module.finite_of_finite (ZMod 2)
  let : Fintype K' := Fintype.ofFinite K'
  have : Finite (GaloisField 2 n) := Module.finite_of_finite (ZMod 2)
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hcard_eq : Fintype.card K' = Fintype.card (GaloisField 2 n) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := K'),
        Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 n),
        hdimK', GaloisField.finrank 2 (NeZero.ne n)]
  let e : K' ≃ₐ[ZMod 2] GaloisField 2 n := FiniteField.algEquivOfCardEq 2 hcard_eq
  let v : Fin k → K' := fun i => AdjoinRoot.mk P (natToPoly (basis i))
  have hmk_eq_zero : ∀ m : ℕ, m < 2 ^ n → AdjoinRoot.mk P (natToPoly m) = 0 → m = 0 := by
    intro m hm h0
    have hdvd : P ∣ natToPoly m := (AdjoinRoot.mk_eq_zero).mp h0
    by_contra hm0
    have hpoly_ne : natToPoly m ≠ 0 := fun h => hm0 ((natToPoly_eq_zero_iff m).mp h)
    have hlt := natToPoly_natDegree_lt n m hm hm0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hpoly_ne
    omega
  let toMask : (Fin k → ZMod 2) → ℕ :=
    fun c => ∑ i : Fin k, if c i = 1 then 2 ^ i.1 else 0
  have htoMask_lt : ∀ c : Fin k → ZMod 2, toMask c < 2 ^ k := by
    intro c
    have hle : toMask c ≤ ∑ i : Fin k, 2 ^ i.1 := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      split_ifs <;> simp
    have hsum_pow : ∑ i : Fin k, 2 ^ i.1 = 2 ^ k - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) k]
      have h := Nat.geomSum_eq (by norm_num : 2 ≤ 2) k
      simpa using h
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    omega
  have htestBit_toMask : ∀ (c : Fin k → ZMod 2) (i : Fin k),
      (toMask c).testBit i.1 = decide (c i = 1) := by
    intro c i
    have hgen : ∀ (S : Finset ℕ) (t : ℕ), (∑ j ∈ S, 2 ^ j).testBit t = decide (t ∈ S) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro t; simp
      | @insert a S ha ih =>
        intro t
        rw [Finset.sum_insert ha]
        have hdisj : ∀ r : ℕ, ((2 ^ a).testBit r && (∑ j ∈ S, 2 ^ j).testBit r) = false := by
          intro r
          rw [Nat.testBit_two_pow, ih r]
          by_cases hra : a = r
          · subst hra; simp [ha]
          · simp [hra]
        rw [add_eq_xor_of_disjoint_bits _ _ hdisj, Nat.testBit_xor, Nat.testBit_two_pow, ih t]
        by_cases hta : a = t
        · subst hta; simp [ha]
        · simp [hta, Ne.symm hta]
    let S : Finset ℕ := (Finset.univ.filter (fun j : Fin k => c j = 1)).image Fin.val
    have htoMask_eq : toMask c = ∑ j ∈ S, 2 ^ j := by
      simp only [toMask, S]
      rw [Finset.sum_image (fun a _ b _ hab => Fin.ext hab), ← Finset.sum_filter]
    rw [htoMask_eq, hgen S i.1]
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hci : c i = 1
    · rw [decide_eq_true hci, decide_eq_true ⟨i, hci, rfl⟩]
    · rw [decide_eq_false hci, decide_eq_false]
      rintro ⟨j, hj, hji⟩
      have : j = i := Fin.ext hji
      subst this
      exact hci hj
  have hlinComb_eq : ∀ c : Fin k → ZMod 2,
      ∑ i : Fin k, c i • v i = AdjoinRoot.mk P (natToPoly (maskLinComb basis (toMask c))) := by
    intro c
    unfold maskLinComb
    rw [natToPoly_xorList, List.map_map, ← sum_fin_eq_list_map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [Function.comp_apply]
    rw [htestBit_toMask c i]
    rcases zmod2_eq_zero_or_one (c i) with h0 | h1
    · simp [h0, natToPoly_zero]
    · simp [h1, v]
  have hlin_ind : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [hlinComb_eq c] at hc
    have hm_lt : toMask c < 2 ^ k := htoMask_lt c
    have hcomb0 : maskLinComb basis (toMask c) = 0 :=
      hmk_eq_zero _ (hcomb_lt ⟨toMask c, hm_lt⟩) hc
    have hmask0 : toMask c = 0 := by
      by_contra hne
      exact hlin_indep ⟨toMask c, hm_lt⟩ hne hcomb0
    intro i
    have htb := htestBit_toMask c i
    rw [hmask0, Nat.zero_testBit] at htb
    have hne1 : c i ≠ 1 := by simpa using htb.symm
    rcases zmod2_eq_zero_or_one (c i) with h0 | h1
    · exact h0
    · exact absurd h1 hne1
  let E' : Submodule (ZMod 2) K' := Submodule.span (ZMod 2) (Set.range v)
  have hdimE' : Module.finrank (ZMod 2) E' = k := by
    simpa [E'] using finrank_span_eq_card hlin_ind
  have hmask_roundtrip : ∀ m : Fin (2 ^ k),
      toMask (fun i : Fin k => if m.1.testBit i.1 then 1 else 0) = m.1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < k
    · have h := htestBit_toMask (fun i : Fin k => if m.1.testBit i.1 then 1 else 0) ⟨r, hr⟩
      dsimp only at h
      rw [h]
      cases hb : m.1.testBit r <;> simp
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (htoMask_lt _) (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le m.2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  have hinv_sum_E' : ∑ x ∈ subFinset E', x⁻¹ = 0 := by
    let emb : Fin (2 ^ k) → K' := fun m => AdjoinRoot.mk P (natToPoly (maskLinComb basis m.1))
    have hemb_mem : ∀ m : Fin (2 ^ k), emb m ∈ subFinset E' := by
      intro m
      rw [mem_subFinset]
      let c : Fin k → ZMod 2 := fun i => if m.1.testBit i.1 then 1 else 0
      have heq : emb m = ∑ i : Fin k, c i • v i := by
        rw [hlinComb_eq c, hmask_roundtrip m]
      rw [heq]
      exact Submodule.sum_mem E' (fun i _ => E'.smul_mem (c i) (Submodule.subset_span ⟨i, rfl⟩))
    have hemb_inj : Function.Injective emb := by
      intro m₁ m₂ heq
      let c₁ : Fin k → ZMod 2 := fun i => if m₁.1.testBit i.1 then 1 else 0
      let c₂ : Fin k → ZMod 2 := fun i => if m₂.1.testBit i.1 then 1 else 0
      have hsum_eq : ∑ i : Fin k, c₁ i • v i = ∑ i : Fin k, c₂ i • v i := by
        rw [hlinComb_eq c₁, hlinComb_eq c₂, hmask_roundtrip m₁, hmask_roundtrip m₂]
        exact heq
      have hc_eq : c₁ = c₂ := by
        have hdiff : ∑ i : Fin k, (c₁ i - c₂ i) • v i = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, hsum_eq, sub_self]
        ext i
        exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hlin_ind) _ hdiff i)
      exact Fin.ext (by
        rw [← hmask_roundtrip m₁, ← hmask_roundtrip m₂]
        exact congrArg toMask hc_eq)
    have hE'_eq : subFinset E' = Finset.univ.image emb := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
        exact hemb_mem m
      · rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin,
            card_subFinset E', hdimE']
    rw [hE'_eq, Finset.sum_image (fun a _ b _ h => hemb_inj h)]
    have hinv_all : ∀ m : Fin (2 ^ k), (emb m)⁻¹ = AdjoinRoot.mk P (natToPoly (invs m)) := by
      intro m
      by_cases hm0 : m.1 = 0
      · have hmeq : m = ⟨0, Nat.two_pow_pos k⟩ := Fin.ext hm0
        subst hmeq
        rw [hinv0, natToPoly_zero, map_zero]
        have hcomb0 : natToPoly (maskLinComb basis 0) = 0 := by
          unfold maskLinComb
          rw [natToPoly_xorList, List.map_map, ← sum_fin_eq_list_map_sum]
          simp [natToPoly_zero]
        simp only [emb, hcomb0, map_zero, inv_zero]
      · have hmul_nat := hinv_eq m hm0
        have hcomb_16 : maskLinComb basis m.1 < 2 ^ 16 :=
          lt_of_lt_of_le (hcomb_lt m) (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hp_16 : pNat < 2 ^ 16 :=
          lt_of_lt_of_le hp2 (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hmul_poly := congrArg natToPoly hmul_nat
        rw [natToPoly_bitMul hcomb_16, natToPoly_xor, natToPoly_one, natToPoly_bitMul hp_16] at hmul_poly
        have hmul_K' := congrArg (AdjoinRoot.mk P) hmul_poly
        rw [map_mul, map_add, map_one, map_mul] at hmul_K'
        have hmkP : AdjoinRoot.mk P (natToPoly pNat) = 0 := AdjoinRoot.mk_self
        rw [hmkP, zero_mul, add_zero] at hmul_K'
        exact inv_eq_of_mul_eq_one_right hmul_K'
    rw [Finset.sum_congr rfl (fun m _ => hinv_all m), ← map_sum,
        sum_fin_eq_list_map_sum]
    have hmap : List.map (fun x => natToPoly (invs x)) (List.finRange (2 ^ k)) =
        List.map natToPoly (List.map invs (List.finRange (2 ^ k))) := by
      rw [List.map_map]
      rfl
    rw [hmap, ← natToPoly_xorList, hsum_zero, natToPoly_zero, map_zero]
  let E : Submodule (ZMod 2) (GaloisField 2 n) := E'.map e.toLinearMap
  have hdimE : Module.finrank (ZMod 2) E = k := by
    have hker : LinearMap.ker (e.toLinearMap.domRestrict E') = ⊥ := by
      ext ⟨x, hx⟩
      simp
    have hr : LinearMap.range (e.toLinearMap.domRestrict E') = E := by
      ext y; simp [E]
    have hrk := LinearMap.finrank_range_add_finrank_ker (e.toLinearMap.domRestrict E')
    rw [hr, hker, finrank_bot, add_zero, hdimE'] at hrk
    exact hrk
  refine ⟨E, hdimE, ?_⟩
  rw [finsum_inv_eq_invSum]
  unfold invSum
  have hsubE : subFinset E = (subFinset E').image e := by
    ext y
    simp only [mem_subFinset, Finset.mem_image, E, Submodule.mem_map]
    rfl
  rw [hsubE, Finset.sum_image (fun a _ b _ h => e.injective h)]
  have hmap_inv : ∑ x ∈ subFinset E', (e x)⁻¹ = e (∑ x ∈ subFinset E', x⁻¹) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun x _ => (map_inv₀ e x).symm)
  rw [hmap_inv, hinv_sum_E', map_zero]

/-! ### Explicit certificates for `(k, n) = (4, 9)` and `(k, n) = (5, 11)` -/

def basis49 : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 80
  | ⟨2, _⟩ => 132
  | ⟨3, _⟩ => 40
  | ⟨_ + 4, h⟩ => absurd h (by omega)

def invs49 : Fin 16 → ℕ
  | ⟨0, _⟩ => 0   | ⟨1, _⟩ => 1   | ⟨2, _⟩ => 202  | ⟨3, _⟩ => 498
  | ⟨4, _⟩ => 308 | ⟨5, _⟩ => 394 | ⟨6, _⟩ => 142  | ⟨7, _⟩ => 234
  | ⟨8, _⟩ => 404 | ⟨9, _⟩ => 460 | ⟨10, _⟩ => 140 | ⟨11, _⟩ => 194
  | ⟨12, _⟩ => 148 | ⟨13, _⟩ => 412 | ⟨14, _⟩ => 303 | ⟨15, _⟩ => 466
  | ⟨_ + 16, h⟩ => absurd h (by omega)

def quots49 : Fin 16 → ℕ
  | ⟨0, _⟩ => 0   | ⟨1, _⟩ => 0   | ⟨2, _⟩ => 31   | ⟨3, _⟩ => 49
  | ⟨4, _⟩ => 79  | ⟨5, _⟩ => 97  | ⟨6, _⟩ => 55   | ⟨7, _⟩ => 33
  | ⟨8, _⟩ => 31  | ⟨9, _⟩ => 27  | ⟨10, _⟩ => 31  | ⟨11, _⟩ => 17
  | ⟨12, _⟩ => 47 | ⟨13, _⟩ => 123 | ⟨14, _⟩ => 115 | ⟨15, _⟩ => 89
  | ⟨_ + 16, h⟩ => absurd h (by omega)

lemma exists_zero_sum_4_9 :
    ∃ E : Submodule (ZMod 2) (GaloisField 2 9),
      Module.finrank (ZMod 2) E = 4 ∧ ∑ᶠ x ∈ (E : Set (GaloisField 2 9)), x⁻¹ = 0 := by
  have hIrred : Irreducible (natToPoly 515) :=
    irreducible_natToPoly (pNat := 515) (n := 9) (by norm_num) (by norm_num) (by norm_num) (by decide)
  exact exists_zero_sum_from_certificate (n := 9) (k := 4) (pNat := 515) hIrred
    (by norm_num) (by norm_num) (by norm_num) basis49 invs49 quots49
    (by decide) (by decide) (by decide) (by decide) (by decide)

def basis511 : Fin 5 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 136
  | ⟨3, _⟩ => 48
  | ⟨4, _⟩ => 192
  | ⟨_ + 5, h⟩ => absurd h (by omega)

def invs511 : Fin 32 → ℕ
  | ⟨0, _⟩ => 0    | ⟨1, _⟩ => 1    | ⟨2, _⟩ => 1705 | ⟨3, _⟩ => 1837
  | ⟨4, _⟩ => 630  | ⟨5, _⟩ => 1390 | ⟨6, _⟩ => 600  | ⟨7, _⟩ => 1292
  | ⟨8, _⟩ => 1660 | ⟨9, _⟩ => 271  | ⟨10, _⟩ => 652 | ⟨11, _⟩ => 381
  | ⟨12, _⟩ => 650 | ⟨13, _⟩ => 2033 | ⟨14, _⟩ => 425 | ⟨15, _⟩ => 1992
  | ⟨16, _⟩ => 415 | ⟨17, _⟩ => 1556 | ⟨18, _⟩ => 952 | ⟨19, _⟩ => 123
  | ⟨20, _⟩ => 1062 | ⟨21, _⟩ => 36  | ⟨22, _⟩ => 1749 | ⟨23, _⟩ => 1641
  | ⟨24, _⟩ => 845 | ⟨25, _⟩ => 1420 | ⟨26, _⟩ => 642 | ⟨27, _⟩ => 726
  | ⟨28, _⟩ => 1690 | ⟨29, _⟩ => 1353 | ⟨30, _⟩ => 1560 | ⟨31, _⟩ => 1529
  | ⟨_ + 32, h⟩ => absurd h (by omega)

def quots511 : Fin 32 → ℕ
  | ⟨0, _⟩ => 0   | ⟨1, _⟩ => 0   | ⟨2, _⟩ => 7    | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 37  | ⟨5, _⟩ => 83  | ⟨6, _⟩ => 37   | ⟨7, _⟩ => 81
  | ⟨8, _⟩ => 21  | ⟨9, _⟩ => 6   | ⟨10, _⟩ => 13  | ⟨11, _⟩ => 6
  | ⟨12, _⟩ => 37 | ⟨13, _⟩ => 104 | ⟨14, _⟩ => 31 | ⟨15, _⟩ => 109
  | ⟨16, _⟩ => 21 | ⟨17, _⟩ => 81 | ⟨18, _⟩ => 37  | ⟨19, _⟩ => 4
  | ⟨20, _⟩ => 37 | ⟨21, _⟩ => 1  | ⟨22, _⟩ => 55  | ⟨23, _⟩ => 50
  | ⟨24, _⟩ => 37 | ⟨25, _⟩ => 105 | ⟨26, _⟩ => 49 | ⟨27, _⟩ => 55
  | ⟨28, _⟩ => 37 | ⟨29, _⟩ => 48 | ⟨30, _⟩ => 37  | ⟨31, _⟩ => 50
  | ⟨_ + 32, h⟩ => absurd h (by omega)

lemma exists_zero_sum_5_11 :
    ∃ E : Submodule (ZMod 2) (GaloisField 2 11),
      Module.finrank (ZMod 2) E = 5 ∧ ∑ᶠ x ∈ (E : Set (GaloisField 2 11)), x⁻¹ = 0 := by
  have hIrred : Irreducible (natToPoly 2053) :=
    irreducible_natToPoly (pNat := 2053) (n := 11) (by norm_num) (by norm_num) (by norm_num) (by decide)
  exact exists_zero_sum_from_certificate (n := 11) (k := 5) (pNat := 2053) hIrred
    (by norm_num) (by norm_num) (by norm_num) basis511 invs511 quots511
    (by decide) (by decide) (by decide) (by decide) (by decide)

end BitPoly


-- ===== Main.lean =====


lemma exists_zero_sum_of_two_mul_lt (n k : ℕ) (hk : 4 ≤ k) (hn : 2 * k + 1 ≤ n) :
    ∃ E : Submodule (ZMod 2) (GaloisField 2 n),
      Module.finrank (ZMod 2) E = k ∧ ∑ᶠ x ∈ (E : Set (GaloisField 2 n)), x⁻¹ = 0 := by
  by_cases h49 : k = 4 ∧ n = 9
  · rcases h49 with ⟨rfl, rfl⟩
    exact exists_zero_sum_4_9
  · by_cases h511 : k = 5 ∧ n = 11
    · rcases h511 with ⟨rfl, rfl⟩
      exact exists_zero_sum_5_11
    · classical
      have hn0 : n ≠ 0 := by omega
      have : NeZero n := ⟨hn0⟩
      have : Finite (GaloisField 2 n) := Module.finite_of_finite (ZMod 2)
      let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
      have hdim : Module.finrank (ZMod 2) (GaloisField 2 n) = n :=
        GaloisField.finrank 2 hn0
      rcases exists_invSum_eq_zero_of_ge_four_not_exceptional (K := GaloisField 2 n)
        hk (by rw [hdim]; exact hn) (by rw [hdim]; exact h49) (by rw [hdim]; exact h511) with
        ⟨E, hdimE, hinvE⟩
      exact ⟨E, hdimE, by rw [finsum_inv_eq_invSum, hinvE]⟩

/-- Full proof of `Carlet conjecture`. -/
theorem proof_main : ∀ n k : ℕ, 4 ≤ k → k + 4 ≤ n → Nat.Coprime k n →
    ∃ E : Submodule (ZMod 2) (GaloisField 2 n),
      Module.finrank (ZMod 2) E = k ∧ ∑ᶠ x ∈ (E : Set (GaloisField 2 n)), x⁻¹ = 0 := by
  intro n k hk hkn hcop
  have hne2k : 2 * k ≠ n := by
    intro h2k
    have hdvd : k ∣ Nat.gcd k n := Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩
    rw [hcop.gcd_eq_one] at hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  by_cases hlt : 2 * k + 1 ≤ n
  · exact exists_zero_sum_of_two_mul_lt n k hk hlt
  · have hk' : 4 ≤ n - k := by omega
    have hn' : 2 * (n - k) + 1 ≤ n := by omega
    rcases exists_zero_sum_of_two_mul_lt n (n - k) hk' hn' with ⟨H, hdimH, hsumH⟩
    classical
    have hn0 : n ≠ 0 := by omega
    have : NeZero n := ⟨hn0⟩
    have : Finite (GaloisField 2 n) := Module.finite_of_finite (ZMod 2)
    let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
    have hdim : Module.finrank (ZMod 2) (GaloisField 2 n) = n :=
      GaloisField.finrank 2 hn0
    have hinvH : invSum H = 0 := by rwa [finsum_inv_eq_invSum] at hsumH
    rcases exists_complement_invSum_eq_zero H (by omega) (by rw [hdim, hdimH]; omega) hinvH with
      ⟨U, hdimU, hinvU⟩
    refine ⟨U, ?_, ?_⟩
    · rw [hdimU, hdim, hdimH]
      omega
    · rw [finsum_inv_eq_invSum, hinvU]


end ARXIV2407_14660

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_14660.main :=
  ARXIV2407_14660.proof_main
