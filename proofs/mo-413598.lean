import OMAStatements.S_mo_413598
import Mathlib

namespace MO413598

open MvPolynomial

noncomputable section

-- ==================== PolyBasics.lean ====================

/-! ### Homogeneity and Linear Coordinate Changes -/

lemma eval_smul_of_isHomogeneous {m k : ℕ} {p : MvPolynomial (Fin m) ℂ}
    (hp : p.IsHomogeneous k) (c : ℂ) (x : Fin m → ℂ) :
    MvPolynomial.eval (c • x) p = c ^ k * MvPolynomial.eval x p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = k := by
    have h0 : MvPolynomial.coeff d p ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hp h0
  have hprod : ∏ i : Fin m, (c * x i) ^ d i = c ^ k * ∏ i : Fin m, x i ^ d i := by
    rw [Finset.prod_congr rfl (fun i _ => mul_pow c (x i) (d i)), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  simpa [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_comm, mul_assoc] using
    congrArg (MvPolynomial.coeff d p * ·) hprod

lemma isHomogeneous_iff_eval_smul {m k : ℕ} {p : MvPolynomial (Fin m) ℂ} :
    p.IsHomogeneous k ↔
      ∀ (c : ℂ) (x : Fin m → ℂ), MvPolynomial.eval (c • x) p = c ^ k * MvPolynomial.eval x p := by
  constructor
  · exact fun hp c x => eval_smul_of_isHomogeneous hp c x
  · intro h d hd
    have hcomp : ∀ c : ℂ, MvPolynomial.aeval (fun i : Fin m => C c * X i) p =
        ∑ e ∈ p.support, MvPolynomial.monomial e (c ^ (∑ i, e i) * MvPolynomial.coeff e p) := by
      intro c
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
      have hterm : (e.prod fun a b => (MvPolynomial.aeval (fun i : Fin m => C c * X i))
          ((X a : MvPolynomial (Fin m) ℂ) ^ b)) =
          e.prod fun a b => (C c * X a : MvPolynomial (Fin m) ℂ) ^ b := by
        refine Finsupp.prod_congr fun a _ => ?_
        rw [map_pow, MvPolynomial.aeval_X]
      rw [hterm]
      have hp1 : (e.prod fun i a => (C c * X i : MvPolynomial (Fin m) ℂ) ^ a) =
          C (c ^ (∑ i, e i)) * (e.prod fun i a => X i ^ a) := by
        rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rw [Finset.prod_congr rfl (fun i _ => mul_pow (C c) (X i) (e i)),
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_pow]
      rw [hp1, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
        ← mul_assoc, ← map_mul, mul_comm (MvPolynomial.coeff e p), MvPolynomial.monomial_eq]
    have hpoly : ∀ c : ℂ, MvPolynomial.aeval (fun i => C c * X i) p = C (c ^ k) * p := by
      intro c
      rw [MvPolynomial.funext_iff]
      intro x
      have h1 : MvPolynomial.eval x (MvPolynomial.aeval (fun i => C c * X i) p) =
          MvPolynomial.eval (c • x) p := by
        rw [hcomp c, map_sum, MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.eval_monomial]
        have hp2 : ∏ i : Fin m, (c * x i) ^ e i = c ^ (∑ i, e i) * ∏ i : Fin m, x i ^ e i := by
          rw [Finset.prod_congr rfl (fun i _ => mul_pow c (x i) (e i)), Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum]
        rw [Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        simp only [Pi.smul_apply, smul_eq_mul, hp2]
        ring
      rw [h1, h c x, map_mul, MvPolynomial.eval_C]
    have hcoeff : ∀ c : ℂ, c ^ (∑ i, d i) * MvPolynomial.coeff d p =
        c ^ k * MvPolynomial.coeff d p := by
      intro c
      have hc := congrArg (MvPolynomial.coeff d) (hpoly c)
      rw [MvPolynomial.coeff_C_mul, hcomp c, MvPolynomial.coeff_sum, Finset.sum_eq_single d] at hc
      · simpa [MvPolynomial.coeff_monomial] using hc
      · intro b _ hbd
        rw [MvPolynomial.coeff_monomial, if_neg hbd]
      · intro hnot
        exact (hnot (MvPolynomial.mem_support_iff.mpr hd)).elim
    have hpow : (2 : ℂ) ^ (∑ i, d i) = (2 : ℂ) ^ k :=
      mul_right_cancel₀ hd (hcoeff 2)
    have h2nat : (2 : ℕ) ^ (∑ i, d i) = 2 ^ k := by exact_mod_cast hpow
    have hsum_eq : ∑ i, d i = k := Nat.pow_right_injective (by norm_num) h2nat
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hsum_eq

lemma eval_zero_of_isHomogeneous {m k : ℕ} {p : MvPolynomial (Fin m) ℂ}
    (hp : p.IsHomogeneous k) (hk : 1 ≤ k) : MvPolynomial.eval 0 p = 0 := by
  have h := eval_smul_of_isHomogeneous hp 0 0
  rw [zero_smul, zero_pow (by omega), zero_mul] at h
  exact h

private lemma finsupp_degree_eq_sum {m : ℕ} (u : Fin m →₀ ℕ) :
    Finsupp.degree u = ∑ i : Fin m, u i := by
  change (∑ i ∈ u.support, u i) = ∑ i : Fin m, u i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    Finsupp.notMem_support_iff.mp hi

private lemma homComp_mul_eq {m : ℕ} (f g : MvPolynomial (Fin m) ℂ) (d : ℕ) :
    MvPolynomial.homogeneousComponent d (f * g) =
      ∑ i ∈ Finset.range (d + 1),
        MvPolynomial.homogeneousComponent i f * MvPolynomial.homogeneousComponent (d - i) g := by
  ext s
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_mul]
  rw [Finset.sum_comm]
  have hdeg_add : ∀ a b : Fin m →₀ ℕ, a + b = s → (∑ i, a i) + (∑ i, b i) = ∑ i, s i := by
    intro a b hab
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finsupp.add_apply, hab]
  by_cases hsd : Finsupp.degree s = d
  · rw [if_pos hsd]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hsum : Finsupp.degree ab.1 + Finsupp.degree ab.2 = d := by
      rw [finsupp_degree_eq_sum, finsupp_degree_eq_sum, hdeg_add ab.1 ab.2 hab,
        ← finsupp_degree_eq_sum, hsd]
    rw [Finset.sum_eq_single (Finsupp.degree ab.1)]
    · rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
        if_pos rfl, if_pos (by omega)]
    · intro i _ hi
      rw [MvPolynomial.coeff_homogeneousComponent, if_neg (Ne.symm hi), zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hsd]
    symm
    refine Finset.sum_eq_zero fun ab hab => Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases h1 : Finsupp.degree ab.1 = i
    · by_cases h2 : Finsupp.degree ab.2 = d - i
      · exfalso; apply hsd
        rw [finsupp_degree_eq_sum, ← hdeg_add ab.1 ab.2 hab, ← finsupp_degree_eq_sum,
          ← finsupp_degree_eq_sum, h1, h2]
        omega
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma isHomogeneous_of_mul {m k : ℕ} {f g : MvPolynomial (Fin m) ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfg : (f * g).IsHomogeneous k) :
    f.IsHomogeneous f.totalDegree ∧ g.IsHomogeneous g.totalDegree ∧
      f.totalDegree + g.totalDegree = k := by
  have hsum_eq : ∀ u : Fin m →₀ ℕ, (u.sum fun _ e => e) = ∑ i, u i := fun u => by
    simp [Finsupp.sum_fintype]
  have hnz : ∀ p : MvPolynomial (Fin m) ℂ, p ≠ 0 →
      ∃ d ≤ p.totalDegree, MvPolynomial.homogeneousComponent d p ≠ 0 := fun p hp => by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hp
    refine ⟨∑ i, s i, ?_, ?_⟩
    · rw [← hsum_eq]; exact MvPolynomial.le_totalDegree hs
    · intro h0
      have := congrArg (MvPolynomial.coeff s) h0
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos (finsupp_degree_eq_sum s),
        MvPolynomial.coeff_zero] at this
      exact MvPolynomial.mem_support_iff.mp hs this
  have hcomp_zero_gt : ∀ (p : MvPolynomial (Fin m) ℂ) (d : ℕ), p.totalDegree < d →
      MvPolynomial.homogeneousComponent d p = 0 := by
    intro p d hd
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hs
    · by_contra hne
      have hle : ∑ i, s i ≤ p.totalDegree := by
        rw [← hsum_eq]; exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      rw [finsupp_degree_eq_sum] at hs
      omega
    · rfl
  have hfg_zero : ∀ d, d ≠ k → MvPolynomial.homogeneousComponent d (f * g) = 0 := by
    intro d hd
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hs
    · by_contra hne
      have hk' : ∑ i, s i = k := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hfg hne
      rw [finsupp_degree_eq_sum] at hs
      exact hd (hs.symm.trans hk')
    · rfl
  let Sf : Finset ℕ := (Finset.range (f.totalDegree + 1)).filter
    (fun d => MvPolynomial.homogeneousComponent d f ≠ 0)
  let Sg : Finset ℕ := (Finset.range (g.totalDegree + 1)).filter
    (fun d => MvPolynomial.homogeneousComponent d g ≠ 0)
  have hSf : Sf.Nonempty := by
    obtain ⟨d, hd, hne⟩ := hnz f hf
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩⟩
  have hSg : Sg.Nonempty := by
    obtain ⟨d, hd, hne⟩ := hnz g hg
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩⟩
  let lf := Sf.min' hSf
  let uf := Sf.max' hSf
  let lg := Sg.min' hSg
  let ug := Sg.max' hSg
  have hlf_mem : MvPolynomial.homogeneousComponent lf f ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem Sf hSf)).2
  have huf_mem : MvPolynomial.homogeneousComponent uf f ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Sf hSf)).2
  have hlg_mem : MvPolynomial.homogeneousComponent lg g ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem Sg hSg)).2
  have hug_mem : MvPolynomial.homogeneousComponent ug g ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem Sg hSg)).2
  have hlf_le_deg : lf < f.totalDegree + 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem Sf hSf)).1
  have hlg_le_deg : lg < g.totalDegree + 1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem Sg hSg)).1
  have hf_lt : ∀ d < lf, MvPolynomial.homogeneousComponent d f = 0 := by
    intro d hd
    by_contra hne
    have hmem : d ∈ Sf := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    exact absurd (Finset.min'_le Sf d hmem) (not_le_of_gt hd)
  have hg_lt : ∀ d < lg, MvPolynomial.homogeneousComponent d g = 0 := by
    intro d hd
    by_contra hne
    have hmem : d ∈ Sg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    exact absurd (Finset.min'_le Sg d hmem) (not_le_of_gt hd)
  have hf_gt : ∀ d > uf, MvPolynomial.homogeneousComponent d f = 0 := by
    intro d hd
    by_cases hle : d ≤ f.totalDegree
    · by_contra hne
      have hmem : d ∈ Sf := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      exact absurd (Finset.le_max' Sf d hmem) (not_le_of_gt hd)
    · exact hcomp_zero_gt f d (by omega)
  have hg_gt : ∀ d > ug, MvPolynomial.homogeneousComponent d g = 0 := by
    intro d hd
    by_cases hle : d ≤ g.totalDegree
    · by_contra hne
      have hmem : d ∈ Sg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      exact absurd (Finset.le_max' Sg d hmem) (not_le_of_gt hd)
    · exact hcomp_zero_gt g d (by omega)
  have hcomp_mul_min : MvPolynomial.homogeneousComponent (lf + lg) (f * g) =
      MvPolynomial.homogeneousComponent lf f * MvPolynomial.homogeneousComponent lg g := by
    rw [homComp_mul_eq, Finset.sum_eq_single lf]
    · simp
    · intro i hi hne
      have hi_le : i ≤ lf + lg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : i < lf
      · rw [hf_lt i h1, zero_mul]
      · rw [hg_lt (lf + lg - i) (by omega), mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hcomp_mul_max : MvPolynomial.homogeneousComponent (uf + ug) (f * g) =
      MvPolynomial.homogeneousComponent uf f * MvPolynomial.homogeneousComponent ug g := by
    rw [homComp_mul_eq, Finset.sum_eq_single uf]
    · simp
    · intro i hi hne
      have hi_le : i ≤ uf + ug := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : i > uf
      · rw [hf_gt i h1, zero_mul]
      · rw [hg_gt (uf + ug - i) (by omega), mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim
  have hmin_ne : MvPolynomial.homogeneousComponent (lf + lg) (f * g) ≠ 0 := by
    rw [hcomp_mul_min]; exact mul_ne_zero hlf_mem hlg_mem
  have hmax_ne : MvPolynomial.homogeneousComponent (uf + ug) (f * g) ≠ 0 := by
    rw [hcomp_mul_max]; exact mul_ne_zero huf_mem hug_mem
  have hmin_eq : lf + lg = k := by
    by_contra hne; exact hmin_ne (hfg_zero _ hne)
  have hmax_eq : uf + ug = k := by
    by_contra hne; exact hmax_ne (hfg_zero _ hne)
  have hlf_le : lf ≤ uf := Finset.min'_le Sf uf (Finset.max'_mem Sf hSf)
  have hlg_le : lg ≤ ug := Finset.min'_le Sg ug (Finset.max'_mem Sg hSg)
  have hfeq : lf = uf := by omega
  have hgeq : lg = ug := by omega
  have hf_hom : f.IsHomogeneous uf := by
    intro s hs
    have hdeg_le : ∑ i, s i ≤ f.totalDegree := by
      rw [← hsum_eq]; exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs)
    have hcomp_ne : MvPolynomial.homogeneousComponent (∑ i, s i) f ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.coeff s) h0
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos (finsupp_degree_eq_sum s),
        MvPolynomial.coeff_zero] at this
      exact hs this
    have hmem : (∑ i, s i) ∈ Sf := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcomp_ne⟩
    have h1 : lf ≤ ∑ i, s i := Finset.min'_le Sf _ hmem
    have h2 : ∑ i, s i ≤ uf := Finset.le_max' Sf _ hmem
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using (by omega : ∑ i, s i = uf)
  have hg_hom : g.IsHomogeneous ug := by
    intro s hs
    have hdeg_le : ∑ i, s i ≤ g.totalDegree := by
      rw [← hsum_eq]; exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hs)
    have hcomp_ne : MvPolynomial.homogeneousComponent (∑ i, s i) g ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.coeff s) h0
      rw [MvPolynomial.coeff_homogeneousComponent, if_pos (finsupp_degree_eq_sum s),
        MvPolynomial.coeff_zero] at this
      exact hs this
    have hmem : (∑ i, s i) ∈ Sg := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcomp_ne⟩
    have h1 : lg ≤ ∑ i, s i := Finset.min'_le Sg _ hmem
    have h2 : ∑ i, s i ≤ ug := Finset.le_max' Sg _ hmem
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using (by omega : ∑ i, s i = ug)
  have hfd : f.totalDegree = uf := hf_hom.totalDegree hf
  have hgd : g.totalDegree = ug := hg_hom.totalDegree hg
  exact ⟨hfd ▸ hf_hom, hgd ▸ hg_hom, by omega⟩

lemma isHomogeneous_of_dvd {m k : ℕ} {f p : MvPolynomial (Fin m) ℂ}
    (hp : p ≠ 0) (hph : p.IsHomogeneous k) (hdvd : f ∣ p) :
    f.IsHomogeneous f.totalDegree := by
  obtain ⟨g, rfl⟩ := hdvd
  exact (isHomogeneous_of_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp) hph).1

/-- Pullback of a multivariate polynomial along a linear map `T : (Fin m → ℂ) →ₗ[ℂ] (Fin r → ℂ)`. -/
def linAlgHom {m r : ℕ} (T : (Fin m → ℂ) →ₗ[ℂ] (Fin r → ℂ)) :
    MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  MvPolynomial.aeval fun j => ∑ i : Fin m, C (T (Pi.single i 1) j) * X i

lemma eval_linAlgHom {m r : ℕ} (T : (Fin m → ℂ) →ₗ[ℂ] (Fin r → ℂ))
    (p : MvPolynomial (Fin r) ℂ) (x : Fin m → ℂ) :
    MvPolynomial.eval x (linAlgHom T p) = MvPolynomial.eval (T x) p := by
  let φ : MvPolynomial (Fin r) ℂ →ₐ[ℂ] ℂ := (MvPolynomial.aeval x).comp (linAlgHom T)
  let ψ : MvPolynomial (Fin r) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (T x)
  have hEq : φ = ψ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [φ, ψ, AlgHom.coe_comp, Function.comp_apply, linAlgHom, MvPolynomial.aeval_X,
      map_sum, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ℂ) := by
      ext a
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    rw [map_sum]
    simp [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have h := AlgHom.congr_fun hEq p
  simpa [φ, ψ] using h

lemma isHomogeneous_linAlgHom {m r k : ℕ} (T : (Fin m → ℂ) →ₗ[ℂ] (Fin r → ℂ))
    {p : MvPolynomial (Fin r) ℂ} (hp : p.IsHomogeneous k) :
    (linAlgHom T p).IsHomogeneous k := by
  rw [isHomogeneous_iff_eval_smul]
  intro c x
  rw [eval_linAlgHom, map_smul, eval_smul_of_isHomogeneous hp, ← eval_linAlgHom]

lemma linAlgHom_comp {m r s : ℕ} (T : (Fin m → ℂ) →ₗ[ℂ] (Fin r → ℂ))
    (U : (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ)) (p : MvPolynomial (Fin s) ℂ) :
    linAlgHom T (linAlgHom U p) = linAlgHom (U.comp T) p := by
  rw [MvPolynomial.funext_iff]
  intro x
  simp [eval_linAlgHom]

lemma linAlgHom_id {m : ℕ} (p : MvPolynomial (Fin m) ℂ) :
    linAlgHom (LinearMap.id : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) p = p := by
  rw [MvPolynomial.funext_iff]
  intro x
  simp [eval_linAlgHom]

def linAlgEquiv {m : ℕ} (T : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)) :
    MvPolynomial (Fin m) ℂ ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  AlgEquiv.ofAlgHom (linAlgHom T.toLinearMap) (linAlgHom T.symm.toLinearMap)
    (by ext p; simp [linAlgHom_comp, linAlgHom_id])
    (by ext p; simp [linAlgHom_comp, linAlgHom_id])

lemma eval_linAlgEquiv {m : ℕ} (T : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ))
    (p : MvPolynomial (Fin m) ℂ) (x : Fin m → ℂ) :
    MvPolynomial.eval x (linAlgEquiv T p) = MvPolynomial.eval (T x) p :=
  eval_linAlgHom T.toLinearMap p x

lemma isDegreeHypersurface_iff_std {m k : ℕ} (X : Set (Projectivization ℂ (Fin m → ℂ))) :
    OMA.S_mo_413598.IsDegreeHypersurface m k X ↔
      ∃ p : MvPolynomial (Fin m) ℂ, p ≠ 0 ∧ p.IsHomogeneous k ∧
        ∀ (v : Fin m → ℂ) (hv : v ≠ 0),
          Projectivization.mk ℂ v hv ∈ X ↔ MvPolynomial.eval v p = 0 := by
  constructor
  · rintro ⟨coords, p, hp0, hph, hmem⟩
    refine ⟨linAlgEquiv coords p, ?_, isHomogeneous_linAlgHom coords.toLinearMap hph, ?_⟩
    · intro h0
      exact hp0 ((linAlgEquiv coords).injective (by simpa using h0))
    · intro v hv
      rw [eval_linAlgEquiv]
      exact hmem v hv
  · rintro ⟨p, hp0, hph, hmem⟩
    exact ⟨LinearEquiv.refl ℂ _, p, hp0, hph, hmem⟩

/-! ### Study's Lemma and Radical Factorization over `ℂ` -/

lemma study_lemma {m : ℕ} {f g : MvPolynomial (Fin m) ℂ}
    (hf : Irreducible f) (hsub : ∀ x : Fin m → ℂ, MvPolynomial.eval x f = 0 → MvPolynomial.eval x g = 0) :
    f ∣ g := by
  have hprime : (Ideal.span ({f} : Set (MvPolynomial (Fin m) ℂ))).IsPrime :=
    (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  have hmem : g ∈ MvPolynomial.vanishingIdeal ℂ
      (MvPolynomial.zeroLocus ℂ (Ideal.span ({f} : Set (MvPolynomial (Fin m) ℂ)))) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hfx : MvPolynomial.eval x f = 0 := by
      have := hx f (Ideal.subset_span (Set.mem_singleton f))
      simpa using this
    simpa using hsub x hfx
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hprime.radical] at hmem
  exact Ideal.mem_span_singleton.mp hmem

lemma study_lemma_hom {m k : ℕ} {f g : MvPolynomial (Fin m) ℂ}
    (hf : Irreducible f) (hgh : g.IsHomogeneous k) (hk : 1 ≤ k)
    (hsub : ∀ x : Fin m → ℂ, x ≠ 0 → MvPolynomial.eval x f = 0 → MvPolynomial.eval x g = 0) :
    f ∣ g := by
  refine study_lemma hf fun x hfx => ?_
  by_cases hx : x = 0
  · subst hx; exact eval_zero_of_isHomogeneous hgh hk
  · exact hsub x hx hfx

lemma associated_of_irreducible_dvd {α : Type*} [CommMonoidWithZero α] {a b : α}
    (ha : Irreducible a) (hb : Irreducible b) (h : a ∣ b) : Associated a b := by
  obtain ⟨c, rfl⟩ := h
  rcases hb.isUnit_or_isUnit rfl with hua | huc
  · exact (ha.not_isUnit hua).elim
  · exact ⟨huc.unit, rfl⟩

lemma associated_iff_exists_unit_C {m : ℕ} {f g : MvPolynomial (Fin m) ℂ} :
    Associated f g ↔ ∃ c : ℂ, c ≠ 0 ∧ g = C c * f := by
  constructor
  · rintro ⟨u, rfl⟩
    have hdeg : (u : MvPolynomial (Fin m) ℂ).totalDegree = 0 := by
      have h1 : (u : MvPolynomial (Fin m) ℂ) * ((u⁻¹ : (MvPolynomial (Fin m) ℂ)ˣ) : MvPolynomial (Fin m) ℂ) = 1 :=
        u.mul_inv
      have hhom : ((u : MvPolynomial (Fin m) ℂ) *
          ((u⁻¹ : (MvPolynomial (Fin m) ℂ)ˣ) : MvPolynomial (Fin m) ℂ)).IsHomogeneous 0 := by
        rw [h1]; exact MvPolynomial.isHomogeneous_one _ _
      have := (isHomogeneous_of_mul u.ne_zero u⁻¹.ne_zero hhom).2.2
      omega
    have huC : (u : MvPolynomial (Fin m) ℂ) = C (MvPolynomial.constantCoeff (u : MvPolynomial (Fin m) ℂ)) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
    have hc : MvPolynomial.constantCoeff (u : MvPolynomial (Fin m) ℂ) ≠ 0 := by
      intro h0
      apply u.ne_zero
      rw [huC, h0, map_zero]
    exact ⟨MvPolynomial.constantCoeff (u : MvPolynomial (Fin m) ℂ), hc, by rw [← huC, mul_comm]⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Units.map (MvPolynomial.C.toMonoidHom) (Units.mk0 c hc), ?_⟩
    simp [mul_comm]

lemma irreducible_totalDegree_pos {m : ℕ} {f : MvPolynomial (Fin m) ℂ} (hf : Irreducible f) :
    1 ≤ f.totalDegree := by
  by_contra h
  have h0 : f.totalDegree = 0 := by omega
  have hfC : f = C (MvPolynomial.constantCoeff f) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
  have hc : MvPolynomial.constantCoeff f ≠ 0 := by
    intro hzero; apply hf.ne_zero; rw [hfC, hzero, map_zero]
  have hu : IsUnit f := by
    rw [hfC]
    exact (IsUnit.mk0 _ hc).map MvPolynomial.C
  exact hf.not_isUnit hu

/-- Given a nonzero homogeneous polynomial `p`, build a squarefree homogeneous polynomial `q`
with the same zero locus, normalized at `e` when `eval e p ≠ 0`. -/
lemma exists_squarefree_same_zeroLocus {m k : ℕ} {p : MvPolynomial (Fin m) ℂ}
    (hp0 : p ≠ 0) (hph : p.IsHomogeneous k) (e : Fin m → ℂ) (he : MvPolynomial.eval e p ≠ 0) :
    ∃ (q : MvPolynomial (Fin m) ℂ) (d : ℕ),
      q ≠ 0 ∧ Squarefree q ∧ q.IsHomogeneous d ∧ d ≤ k ∧
      MvPolynomial.eval e q = 1 ∧
      (∀ x : Fin m → ℂ, MvPolynomial.eval x q = 0 ↔ MvPolynomial.eval x p = 0) := by
  classical
  let fs := UniqueFactorizationMonoid.factors p
  have hprod : Associated fs.prod p := UniqueFactorizationMonoid.factors_prod hp0
  have hirr : ∀ f ∈ fs, Irreducible f := fun f hf =>
    UniqueFactorizationMonoid.irreducible_of_factor f hf
  have hdedup : ∀ l : List (MvPolynomial (Fin m) ℂ),
      (∀ f ∈ l, Irreducible f) →
      ∃ l' : List (MvPolynomial (Fin m) ℂ),
        (∀ f ∈ l', Irreducible f) ∧
        l'.Pairwise (fun a b => ¬ Associated a b) ∧
        (∀ f ∈ l', f ∈ l) ∧
        (∀ f ∈ l, ∃ g ∈ l', Associated f g) ∧
        l'.prod ∣ l.prod := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨[], by simp, List.Pairwise.nil, by simp, by simp, dvd_refl 1⟩
    | cons a tl ih =>
      intro hall
      obtain ⟨l', hl'irr, hl'pw, hl'sub, hl'cov, hl'dvd⟩ :=
        ih (fun f hf => hall f (List.mem_cons_of_mem a hf))
      by_cases hex : ∃ g ∈ l', Associated a g
      · refine ⟨l', hl'irr, hl'pw, fun f hf => List.mem_cons_of_mem a (hl'sub f hf), ?_, ?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact hex
          · exact hl'cov f hf'
        · rw [List.prod_cons]
          exact dvd_mul_of_dvd_right hl'dvd a
      · refine ⟨a :: l', ?_, ?_, ?_, ?_, ?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact hall f List.mem_cons_self
          · exact hl'irr f hf'
        · exact List.pairwise_cons.mpr ⟨fun b hb hba => hex ⟨b, hb, hba⟩, hl'pw⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hl'sub f hf')
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf'
          · exact ⟨f, List.mem_cons_self, Associated.refl f⟩
          · obtain ⟨g, hg, hfg⟩ := hl'cov f hf'
            exact ⟨g, List.mem_cons_of_mem a hg, hfg⟩
        · rw [List.prod_cons, List.prod_cons]
          exact mul_dvd_mul_left a hl'dvd
  obtain ⟨l', hl'irr, hl'pw, _, hl'cov, hl'dvd⟩ :=
    hdedup fs.toList (fun f hf => hirr f (Multiset.mem_toList.mp hf))
  have hl'dvd_p : l'.prod ∣ p := by
    have h1 : fs.toList.prod = fs.prod := Multiset.prod_toList fs
    rw [h1] at hl'dvd
    exact hl'dvd.trans hprod.dvd
  have hl'ne : l'.prod ≠ 0 := fun h0 => hp0 (zero_dvd_iff.mp (h0 ▸ hl'dvd_p))
  have hl'hom : l'.prod.IsHomogeneous l'.prod.totalDegree :=
    isHomogeneous_of_dvd hp0 hph hl'dvd_p
  have hl'deg : l'.prod.totalDegree ≤ k := by
    obtain ⟨g, hg⟩ := hl'dvd_p
    have hgne : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hp0)
    have := (isHomogeneous_of_mul hl'ne hgne (hg ▸ hph)).2.2
    omega
  have hl'sq : Squarefree l'.prod := by
    have hsq : ∀ l : List (MvPolynomial (Fin m) ℂ),
        (∀ f ∈ l, Irreducible f) → l.Pairwise (fun u v => ¬ Associated u v) → Squarefree l.prod := by
      intro l
      induction l with
      | nil => intro _ _; exact squarefree_one
      | cons a tl ih =>
        intro hall hpw
        rw [List.pairwise_cons] at hpw
        have ha : Irreducible a := hall a List.mem_cons_self
        have htl : Squarefree tl.prod := ih (fun f hf => hall f (List.mem_cons_of_mem a hf)) hpw.2
        rw [List.prod_cons]
        have hndvd : ¬ a ∣ tl.prod := by
          intro hdiv
          have hprime : Prime a := ha.prime
          have hex_dvd : ∀ s : List (MvPolynomial (Fin m) ℂ), a ∣ s.prod → ∃ b ∈ s, a ∣ b := by
            intro s
            induction s with
            | nil => intro h1; exact (ha.not_isUnit (isUnit_of_dvd_one h1)).elim
            | cons b bs ihb =>
              intro h1
              rw [List.prod_cons] at h1
              rcases hprime.dvd_or_dvd h1 with h | h
              · exact ⟨b, List.mem_cons_self, h⟩
              · obtain ⟨c, hc, hac⟩ := ihb h
                exact ⟨c, List.mem_cons_of_mem b hc, hac⟩
          obtain ⟨b, hb, hab⟩ := hex_dvd tl hdiv
          have hb_irr : Irreducible b := hall b (List.mem_cons_of_mem a hb)
          exact hpw.1 b hb (associated_of_irreducible_dvd ha hb_irr hab)
        intro x hx
        by_contra hnu
        have hnz : a * tl.prod ≠ 0 := mul_ne_zero ha.ne_zero htl.ne_zero
        have hx0 : x ≠ 0 := fun h0 => hnz (zero_dvd_iff.mp (by simpa [h0] using hx))
        obtain ⟨q, hqirr, hqx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
        have hq2 : q * q ∣ a * tl.prod := (mul_dvd_mul hqx hqx).trans hx
        have hqp : Prime q := hqirr.prime
        rcases hqp.dvd_or_dvd (dvd_trans (dvd_mul_left q q) hq2) with hqa | hqtl
        · have hqa_assoc : Associated q a := associated_of_irreducible_dvd hqirr ha hqa
          have ha2 : a * a ∣ a * tl.prod :=
            (mul_dvd_mul hqa_assoc.symm.dvd hqa_assoc.symm.dvd).trans hq2
          exact hndvd ((mul_dvd_mul_iff_left ha.ne_zero).mp ha2)
        · have hqna : ¬ q ∣ a := fun hqa =>
            hndvd ((associated_of_irreducible_dvd hqirr ha hqa).symm.dvd.trans hqtl)
          have hq2tl : q * q ∣ tl.prod := by
            obtain ⟨y, hy⟩ := hqtl
            rw [hy, ← mul_assoc, mul_comm a q, mul_assoc] at hq2
            have hqay : q ∣ a * y := (mul_dvd_mul_iff_left hqp.ne_zero).mp hq2
            rcases hqp.dvd_or_dvd hqay with hqa | hqy
            · exact (hqna hqa).elim
            · rw [hy]; exact mul_dvd_mul_left q hqy
          exact hqirr.not_isUnit (htl q hq2tl)
    exact hsq l' hl'irr hl'pw
  have he_ne : MvPolynomial.eval e l'.prod ≠ 0 := by
    intro h0
    obtain ⟨g, hg⟩ := hl'dvd_p
    apply he
    rw [hg, map_mul, h0, zero_mul]
  let c : ℂ := (MvPolynomial.eval e l'.prod)⁻¹
  have hc : c ≠ 0 := inv_ne_zero he_ne
  let q : MvPolynomial (Fin m) ℂ := C c * l'.prod
  refine ⟨q, l'.prod.totalDegree, ?_, ?_, ?_, hl'deg, ?_, ?_⟩
  · exact mul_ne_zero (by simpa [MvPolynomial.C_eq_zero] using hc) hl'ne
  · exact (associated_iff_exists_unit_C.mpr ⟨c, hc, rfl⟩).squarefree_iff.mp hl'sq
  · simpa [q] using (MvPolynomial.isHomogeneous_C _ c).mul hl'hom
  · simp [q, c, inv_mul_cancel₀ he_ne]
  · intro x
    have hq0 : MvPolynomial.eval x q = 0 ↔ MvPolynomial.eval x l'.prod = 0 := by
      simp [q, hc]
    rw [hq0]
    constructor
    · intro h0
      obtain ⟨g, hg⟩ := hl'dvd_p
      rw [hg, map_mul, h0, zero_mul]
    · intro hp_zero
      obtain ⟨cu, hcu, hcu_eq⟩ := associated_iff_exists_unit_C.mp hprod
      have hfs0 : MvPolynomial.eval x fs.prod = 0 := by
        rw [hcu_eq, map_mul, MvPolynomial.eval_C] at hp_zero
        exact (mul_eq_zero.mp hp_zero).resolve_left hcu
      rw [← Multiset.prod_toList, map_list_prod] at hfs0
      have hmem0 : (0 : ℂ) ∈ fs.toList.map (MvPolynomial.eval x) :=
        List.prod_eq_zero_iff.mp hfs0
      obtain ⟨f', hf'mem, hf'x⟩ := List.mem_map.mp hmem0
      obtain ⟨g, hgmem, hfg⟩ := hl'cov f' hf'mem
      obtain ⟨cg, _, hcg_eq⟩ := associated_iff_exists_unit_C.mp hfg
      have hgx : MvPolynomial.eval x g = 0 := by
        rw [hcg_eq, map_mul, MvPolynomial.eval_C, hf'x, mul_zero]
      rw [map_list_prod]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨g, hgmem, hgx⟩)

/-- Degree-combination lemma: if `p` (degree `k ≥ 1`) and `∏ q_i` (`r > 0` distinct irreducible
homogeneous `q_i` of degrees `d_i ≥ 1`) have the same projective zero locus, then `k = ∑ a_i * d_i`
with `a_i ≥ 1`. -/
lemma exists_degree_combination {m k r : ℕ} {p : MvPolynomial (Fin m) ℂ}
    {qs : Fin r → MvPolynomial (Fin m) ℂ} {ds : Fin r → ℕ}
    (hr : 0 < r) (hp0 : p ≠ 0) (hph : p.IsHomogeneous k) (hk : 1 ≤ k)
    (hqirr : ∀ i, Irreducible (qs i))
    (hqhom : ∀ i, (qs i).IsHomogeneous (ds i))
    (hqpw : Pairwise fun i j => ¬ Associated (qs i) (qs j))
    (hsame : ∀ x : Fin m → ℂ, x ≠ 0 →
      (MvPolynomial.eval x p = 0 ↔ MvPolynomial.eval x (∏ i, qs i) = 0)) :
    ∃ a : Fin r → ℕ, (∀ i, 1 ≤ a i) ∧ ∑ i, a i * ds i = k := by
  classical
  have hds_pos : ∀ i, 1 ≤ ds i := fun i => by
    have h1 := irreducible_totalDegree_pos (hqirr i)
    rwa [(hqhom i).totalDegree (hqirr i).ne_zero] at h1
  have hqprod_hom : (∏ i, qs i).IsHomogeneous (∑ i, ds i) := by
    have : ∀ s : Finset (Fin r), (∏ i ∈ s, qs i).IsHomogeneous (∑ i ∈ s, ds i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin m) ℂ
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        exact (hqhom i).mul ih
    exact this Finset.univ
  have hr_pos : 1 ≤ ∑ i, ds i := by
    have i0 : Fin r := ⟨0, hr⟩
    exact le_trans (hds_pos i0) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
  let fs := UniqueFactorizationMonoid.factors p
  have hprod : Associated fs.prod p := UniqueFactorizationMonoid.factors_prod hp0
  have hfac_match : ∀ f ∈ fs, ∃! i : Fin r, Associated f (qs i) := by
    intro f hf
    have hfirr : Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor f hf
    have hfdvd : f ∣ p := (Multiset.dvd_prod hf).trans hprod.dvd
    have hfdvd_q : f ∣ ∏ i, qs i := by
      refine study_lemma_hom hfirr hqprod_hom hr_pos fun x hx hfx => ?_
      have hpx : MvPolynomial.eval x p = 0 := by
        obtain ⟨g, rfl⟩ := hfdvd
        rw [map_mul, hfx, zero_mul]
      exact (hsame x hx).mp hpx
    have hex : ∃ i : Fin r, f ∣ qs i := by
      have : ∀ s : Finset (Fin r), f ∣ ∏ i ∈ s, qs i → ∃ i ∈ s, f ∣ qs i := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro h1
          exact (hfirr.not_isUnit (isUnit_of_dvd_one (by simpa using h1))).elim
        | insert i s hi ih =>
          intro h1
          rw [Finset.prod_insert hi] at h1
          rcases hfirr.prime.dvd_or_dvd h1 with h | h
          · exact ⟨i, Finset.mem_insert_self i s, h⟩
          · obtain ⟨j, hj, hfj⟩ := ih h
            exact ⟨j, Finset.mem_insert_of_mem hj, hfj⟩
      obtain ⟨i, _, hi⟩ := this Finset.univ hfdvd_q
      exact ⟨i, hi⟩
    obtain ⟨i, hfi⟩ := hex
    have hassoc : Associated f (qs i) := associated_of_irreducible_dvd hfirr (hqirr i) hfi
    refine ⟨i, hassoc, fun j hj => ?_⟩
    by_contra hij
    exact hqpw hij (hj.symm.trans hassoc)
  let a : Fin r → ℕ := fun i => (fs.filter fun f => Associated f (qs i)).card
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hqdvd : qs i ∣ p := by
      refine study_lemma_hom (hqirr i) hph hk fun x hx hqx => ?_
      refine (hsame x hx).mpr ?_
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hqx
    have hqdvd_fs : qs i ∣ fs.prod := hqdvd.trans hprod.symm.dvd
    have hex : ∃ f ∈ fs, qs i ∣ f := by
      have : ∀ l : List (MvPolynomial (Fin m) ℂ), qs i ∣ l.prod → ∃ f ∈ l, qs i ∣ f := by
        intro l
        induction l with
        | nil =>
          intro h1
          exact ((hqirr i).not_isUnit (isUnit_of_dvd_one (by simpa using h1))).elim
        | cons b bs ih =>
          intro h1
          rw [List.prod_cons] at h1
          rcases (hqirr i).prime.dvd_or_dvd h1 with h | h
          · exact ⟨b, List.mem_cons_self, h⟩
          · obtain ⟨c, hc, hqc⟩ := ih h
            exact ⟨c, List.mem_cons_of_mem b hc, hqc⟩
      rw [← Multiset.prod_toList] at hqdvd_fs
      obtain ⟨f, hf, hqf⟩ := this fs.toList hqdvd_fs
      exact ⟨f, Multiset.mem_toList.mp hf, hqf⟩
    obtain ⟨f, hfm, hqf⟩ := hex
    have hfirr : Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor f hfm
    have hassoc : Associated f (qs i) := (associated_of_irreducible_dvd (hqirr i) hfirr hqf).symm
    have hmem : f ∈ fs.filter (fun g => Associated g (qs i)) :=
      Multiset.mem_filter.mpr ⟨hfm, hassoc⟩
    exact Nat.pos_of_ne_zero fun h0 => by
      have hmt := Multiset.card_eq_zero.mp h0
      rw [hmt] at hmem
      exact Multiset.notMem_zero f hmem
  · have hdeg_assoc : ∀ f g : MvPolynomial (Fin m) ℂ, Associated f g → f.totalDegree = g.totalDegree := by
      intro f g hfg
      obtain ⟨c, hc, rfl⟩ := associated_iff_exists_unit_C.mp hfg
      have hle1 : (C c * f).totalDegree ≤ f.totalDegree := by
        have := MvPolynomial.totalDegree_mul (C c) f
        rw [MvPolynomial.totalDegree_C, zero_add] at this
        exact this
      have hle2 : f.totalDegree ≤ (C c * f).totalDegree := by
        have heq : f = C c⁻¹ * (C c * f) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
        conv_lhs => rw [heq]
        have := MvPolynomial.totalDegree_mul (C c⁻¹) (C c * f)
        rw [MvPolynomial.totalDegree_C, zero_add] at this
        exact this
      exact le_antisymm hle2 hle1
    have hsum_fs : (fs.map MvPolynomial.totalDegree).sum = k := by
      have hhom_prod : ∀ (s : Multiset (MvPolynomial (Fin m) ℂ)),
          (∀ f ∈ s, f ≠ 0 ∧ f.IsHomogeneous f.totalDegree) →
          s.prod ≠ 0 ∧ s.prod.IsHomogeneous (s.map MvPolynomial.totalDegree).sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty =>
          intro _
          exact ⟨one_ne_zero, by simpa using MvPolynomial.isHomogeneous_one (Fin m) ℂ⟩
        | cons b bs ih =>
          intro hall
          have hb := hall b (Multiset.mem_cons_self b bs)
          have hbs := ih (fun f hf => hall f (Multiset.mem_cons_of_mem hf))
          refine ⟨?_, ?_⟩
          · rw [Multiset.prod_cons]; exact mul_ne_zero hb.1 hbs.1
          · rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
            exact hb.2.mul hbs.2
      have hall : ∀ f ∈ fs, f ≠ 0 ∧ f.IsHomogeneous f.totalDegree := by
        intro f hf
        have hfirr := UniqueFactorizationMonoid.irreducible_of_factor f hf
        have hfdvd : f ∣ p := (Multiset.dvd_prod hf).trans hprod.dvd
        exact ⟨hfirr.ne_zero, isHomogeneous_of_dvd hp0 hph hfdvd⟩
      have h1 := hhom_prod fs hall
      have htd : fs.prod.totalDegree = (fs.map MvPolynomial.totalDegree).sum :=
        h1.2.totalDegree h1.1
      have htk : fs.prod.totalDegree = k := by
        rw [hdeg_assoc fs.prod p hprod, hph.totalDegree hp0]
      omega
    have hpart : ∀ (s : Multiset (MvPolynomial (Fin m) ℂ)),
        (∀ f ∈ s, ∃! i : Fin r, Associated f (qs i)) →
        (s.map MvPolynomial.totalDegree).sum =
          ∑ i : Fin r, (s.filter fun f => Associated f (qs i)).card * ds i := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons b bs ih =>
        intro hall
        have hb := hall b (Multiset.mem_cons_self b bs)
        obtain ⟨i0, hi0, huniq⟩ := hb
        have hih := ih (fun f hf => hall f (Multiset.mem_cons_of_mem hf))
        rw [Multiset.map_cons, Multiset.sum_cons, hih]
        have hbdeg : b.totalDegree = ds i0 := by
          rw [hdeg_assoc b (qs i0) hi0, (hqhom i0).totalDegree (hqirr i0).ne_zero]
        rw [hbdeg]
        have hfilt : ∀ i : Fin r,
            ((b ::ₘ bs).filter fun f => Associated f (qs i)).card * ds i =
            (bs.filter fun f => Associated f (qs i)).card * ds i +
            (if i = i0 then ds i0 else 0) := by
          intro i
          rw [Multiset.filter_cons]
          by_cases heq : i = i0
          · subst heq
            rw [if_pos hi0, if_pos rfl, Multiset.card_add, Multiset.card_singleton]
            ring
          · have hna : ¬ Associated b (qs i) := fun h => heq (huniq i h)
            rw [if_neg hna, if_neg heq, zero_add, add_zero]
        simp_rw [hfilt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        omega
    rw [← hpart fs hfac_match, hsum_fs]

/-! ### Univariate Slice and Generic Distinct Roots of Squarefree Monic Polynomials -/

/-- Viewing `q ∈ ℂ[z₀, z₁, ..., zₙ]` as a univariate polynomial in `z₀` over `ℂ[z₁, ..., zₙ]`. -/
def qPoly {n : ℕ} (q : MvPolynomial (Fin (n + 1)) ℂ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  MvPolynomial.finSuccEquiv ℂ n q

def qSlice {n : ℕ} (q : MvPolynomial (Fin (n + 1)) ℂ) (w : Fin n → ℂ) : Polynomial ℂ :=
  (qPoly q).map (MvPolynomial.eval w)

lemma eval_qSlice {n : ℕ} (q : MvPolynomial (Fin (n + 1)) ℂ) (w : Fin n → ℂ) (z0 : ℂ) :
    (qSlice q w).eval z0 = MvPolynomial.eval (Fin.cons z0 w) q := by
  rw [qSlice, qPoly]
  exact (MvPolynomial.eval_eq_eval_mv_eval' w z0 q).symm

lemma qPoly_coeff_isHomogeneous {n d : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    (hqh : q.IsHomogeneous d) (i : ℕ) :
    ((qPoly q).coeff i).IsHomogeneous (d - i) := by
  intro m hm
  have h1 : MvPolynomial.coeff (Finsupp.cons i m) q ≠ 0 := by
    rwa [← MvPolynomial.finSuccEquiv_coeff_coeff m q i]
  have hdeg := hqh h1
  have hsum : ∑ j : Fin (n + 1), Finsupp.cons i m j = i + ∑ j : Fin n, m j := by
    rw [Fin.sum_univ_succ]
    simp [Finsupp.cons_zero, Finsupp.cons_succ]
  have hdeg' : ∑ j : Fin (n + 1), Finsupp.cons i m j = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
  have hm' : ∑ j : Fin n, m j = d - i := by omega
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hm'

lemma qPoly_coeff_eq_zero_of_gt {n d : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    (hqh : q.IsHomogeneous d) {i : ℕ} (hi : d < i) :
    (qPoly q).coeff i = 0 := by
  ext m
  rw [qPoly, MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_zero]
  by_contra hne
  have hdeg := hqh hne
  have hdeg' : ∑ j : Fin (n + 1), Finsupp.cons i m j = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
  have hsum : ∑ j : Fin (n + 1), Finsupp.cons i m j = i + ∑ j : Fin n, m j := by
    rw [Fin.sum_univ_succ]
    simp [Finsupp.cons_zero, Finsupp.cons_succ]
  omega

lemma qPoly_coeff_top_eq_C {n d : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    (hqh : q.IsHomogeneous d) :
    (qPoly q).coeff d = C (MvPolynomial.eval (Pi.single 0 1) q) := by
  have hhom0 : ((qPoly q).coeff d).IsHomogeneous 0 := by
    simpa using qPoly_coeff_isHomogeneous hqh d
  have hdeg0 : ((qPoly q).coeff d).totalDegree = 0 := by
    by_cases h0 : (qPoly q).coeff d = 0
    · simp [h0]
    · exact hhom0.totalDegree h0
  have hC : (qPoly q).coeff d = C (MvPolynomial.constantCoeff ((qPoly q).coeff d)) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
  have h0w : ∀ i < d, MvPolynomial.eval (0 : Fin n → ℂ) ((qPoly q).coeff i) = 0 := by
    intro i hi
    exact eval_zero_of_isHomogeneous (qPoly_coeff_isHomogeneous hqh i) (by omega)
  have hslice0 : qSlice q 0 = Polynomial.monomial d (MvPolynomial.constantCoeff ((qPoly q).coeff d)) := by
    ext i
    rw [qSlice, Polynomial.coeff_map, Polynomial.coeff_monomial]
    by_cases hlt : i < d
    · rw [if_neg (ne_of_gt hlt), h0w i hlt]
    · by_cases heq : d = i
      · subst heq
        rw [if_pos rfl]
        conv_lhs => rw [hC]
        rw [MvPolynomial.eval_C]
      · rw [if_neg heq, qPoly_coeff_eq_zero_of_gt hqh (by omega), map_zero]
  have heval1 : MvPolynomial.eval (Pi.single 0 1) q = MvPolynomial.constantCoeff ((qPoly q).coeff d) := by
    have hcons : (Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) = Fin.cons 1 (0 : Fin n → ℂ) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp
      · intro k; simp
    rw [hcons, ← eval_qSlice, hslice0, Polynomial.eval_monomial, one_pow, mul_one]
  rw [heval1, ← hC]

lemma qPoly_monic_and_natDegree {n d : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    (hqh : q.IsHomogeneous d) (hnorm : MvPolynomial.eval (Pi.single 0 1) q = 1) :
    (qPoly q).Monic ∧ (qPoly q).natDegree = d := by
  have htop : (qPoly q).coeff d = 1 := by
    rw [qPoly_coeff_top_eq_C hqh, hnorm, map_one]
  have hnd : (qPoly q).natDegree = d := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => qPoly_coeff_eq_zero_of_gt hqh hi
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero)
  refine ⟨?_, hnd⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, htop]

lemma qSlice_monic_and_natDegree {n d : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    (hqh : q.IsHomogeneous d) (hnorm : MvPolynomial.eval (Pi.single 0 1) q = 1)
    (w : Fin n → ℂ) :
    (qSlice q w).Monic ∧ (qSlice q w).natDegree = d := by
  obtain ⟨hm, hnd⟩ := qPoly_monic_and_natDegree hqh hnorm
  refine ⟨hm.map (MvPolynomial.eval w), ?_⟩
  rw [qSlice, hm.natDegree_map, hnd]

lemma separable_of_squarefree_charZero {K : Type*} [Field K] [CharZero K] {f : Polynomial K}
    (hsq : Squarefree f) : f.Separable := by
  classical
  rw [Polynomial.Separable]
  by_contra hnc
  have hng : ¬ IsUnit (EuclideanDomain.gcd f f.derivative) := by
    intro hu
    apply hnc
    have hab : f * EuclideanDomain.gcdA f f.derivative +
        f.derivative * EuclideanDomain.gcdB f f.derivative =
        EuclideanDomain.gcd f f.derivative :=
      (EuclideanDomain.gcd_eq_gcd_ab f f.derivative).symm
    obtain ⟨u, hu'⟩ := hu
    refine ⟨EuclideanDomain.gcdA f f.derivative * (u⁻¹ : (Polynomial K)ˣ),
      EuclideanDomain.gcdB f f.derivative * (u⁻¹ : (Polynomial K)ˣ), ?_⟩
    calc EuclideanDomain.gcdA f f.derivative * (u⁻¹ : (Polynomial K)ˣ) * f +
          EuclideanDomain.gcdB f f.derivative * (u⁻¹ : (Polynomial K)ˣ) * f.derivative
        = (f * EuclideanDomain.gcdA f f.derivative +
            f.derivative * EuclideanDomain.gcdB f f.derivative) * (u⁻¹ : (Polynomial K)ˣ) := by ring
      _ = (u : Polynomial K) * (u⁻¹ : (Polynomial K)ˣ) := by rw [hab, hu']
      _ = 1 := u.mul_inv
  have hne : EuclideanDomain.gcd f f.derivative ≠ 0 := by
    intro h0
    have hf0 : f = 0 := by
      have := EuclideanDomain.gcd_dvd_left f f.derivative
      rw [h0] at this; exact zero_dvd_iff.mp this
    exact hsq.ne_zero hf0
  obtain ⟨p, hpirr, hpdiv⟩ := WfDvdMonoid.exists_irreducible_factor hng hne
  have hpf : p ∣ f := hpdiv.trans (EuclideanDomain.gcd_dvd_left f f.derivative)
  have hpf' : p ∣ f.derivative := hpdiv.trans (EuclideanDomain.gcd_dvd_right f f.derivative)
  obtain ⟨r, rfl⟩ := hpf
  rw [Polynomial.derivative_mul] at hpf'
  have hppr : p ∣ p.derivative * r := by
    have : p.derivative * r = (p.derivative * r + p * r.derivative) - p * r.derivative := by ring
    rw [this]
    exact dvd_sub hpf' (dvd_mul_right p r.derivative)
  have hndp' : ¬ p ∣ p.derivative := by
    intro hdvd
    have hpdeg : 0 < p.natDegree := by
      by_contra hle
      have h0 : p.natDegree = 0 := by omega
      have pC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : p.coeff 0 ≠ 0 := fun hc => hpirr.ne_zero (by rw [pC, hc, map_zero])
      exact hpirr.not_isUnit (by rw [pC]; exact (IsUnit.mk0 _ hc0).map Polynomial.C)
    have hp'ne : p.derivative ≠ 0 := by
      intro h0
      have := Polynomial.derivative_eq_zero.mp h0
      omega
    have hle := Polynomial.natDegree_le_of_dvd hdvd hp'ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
    omega
  have hpr : p ∣ r := (hpirr.prime.dvd_or_dvd hppr).resolve_left hndp'
  have hp2 : p * p ∣ p * r := mul_dvd_mul_left p hpr
  exact hpirr.not_isUnit (hsq p hp2)

/-- A prime element `π` of a domain `A` remains prime as a constant polynomial `C π ∈ A[X]`. -/
lemma prime_C_of_prime {A : Type*} [CommRing A] [IsDomain A] {π : A} (hπ : Prime π) :
    Prime (Polynomial.C π) := by
  classical
  refine ⟨by simpa [Polynomial.C_eq_zero] using hπ.ne_zero, ?_, ?_⟩
  · intro hu
    have h0 := (Polynomial.isUnit_C).mp hu
    exact hπ.not_isUnit h0
  · intro f g hdiv
    by_contra hnot
    push Not at hnot
    obtain ⟨hnf, hng⟩ := hnot
    have hndvd : ∀ p : Polynomial A, ¬ Polynomial.C π ∣ p → ∃ i, ¬ π ∣ p.coeff i := by
      intro p hp
      by_contra hall
      push Not at hall
      apply hp
      let q : Polynomial A := ∑ i ∈ p.support, Polynomial.monomial i (Classical.choose (hall i))
      refine ⟨q, ?_⟩
      ext j
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      by_cases hj : j ∈ p.support
      · rw [Finset.sum_eq_single j]
        · rw [Polynomial.coeff_monomial, if_pos rfl]
          exact Classical.choose_spec (hall j)
        · intro b _ hbj; rw [Polynomial.coeff_monomial, if_neg hbj]
        · intro h; exact (h hj).elim
      · rw [Finset.sum_eq_zero]
        · rw [mul_zero]; exact Polynomial.notMem_support_iff.mp hj
        · intro b hb; rw [Polynomial.coeff_monomial, if_neg (fun h => by subst h; exact hj hb)]
    obtain ⟨i0, hi0⟩ := hndvd f hnf
    obtain ⟨j0, hj0⟩ := hndvd g hng
    let i := Nat.find (⟨i0, hi0⟩ : ∃ k, ¬ π ∣ f.coeff k)
    let j := Nat.find (⟨j0, hj0⟩ : ∃ k, ¬ π ∣ g.coeff k)
    have hi : ¬ π ∣ f.coeff i := Nat.find_spec (⟨i0, hi0⟩ : ∃ k, ¬ π ∣ f.coeff k)
    have hj : ¬ π ∣ g.coeff j := Nat.find_spec (⟨j0, hj0⟩ : ∃ k, ¬ π ∣ g.coeff k)
    have hi_min : ∀ k < i, π ∣ f.coeff k := fun k hk =>
      not_not.mp (Nat.find_min (⟨i0, hi0⟩ : ∃ k, ¬ π ∣ f.coeff k) hk)
    have hj_min : ∀ k < j, π ∣ g.coeff k := fun k hk =>
      not_not.mp (Nat.find_min (⟨j0, hj0⟩ : ∃ k, ¬ π ∣ g.coeff k) hk)
    have hfg_dvd : π ∣ (f * g).coeff (i + j) := by
      obtain ⟨q, hq⟩ := hdiv
      rw [hq, Polynomial.coeff_C_mul]
      exact dvd_mul_right π (q.coeff (i + j))
    rw [Polynomial.coeff_mul] at hfg_dvd
    have hrest : π ∣ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), f.coeff x.1 * g.coeff x.2 := by
      refine Finset.dvd_sum fun x hx => ?_
      have hne := (Finset.mem_erase.mp hx).1
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      by_cases h1 : x.1 < i
      · exact dvd_mul_of_dvd_left (hi_min x.1 h1) _
      · have h2 : x.2 < j := by
          rcases x with ⟨a, b⟩
          dsimp at h1 hsum ⊢
          by_contra hge
          apply hne
          ext <;> dsimp <;> omega
        exact dvd_mul_of_dvd_right (hj_min x.2 h2) _
    have hsplit : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (i + j), f.coeff x.1 * g.coeff x.2) =
        f.coeff i * g.coeff j +
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), f.coeff x.1 * g.coeff x.2 :=
      (Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (i + j))
        (fun x : ℕ × ℕ => f.coeff x.1 * g.coeff x.2)
        (a := (i, j))
        (Finset.HasAntidiagonal.mem_antidiagonal.mpr (rfl : i + j = i + j))).symm
    rw [hsplit] at hfg_dvd
    have hprod_dvd : π ∣ f.coeff i * g.coeff j := (dvd_add_left hrest).mp hfg_dvd
    rcases hπ.dvd_or_dvd hprod_dvd with h1 | h2
    · exact hi h1
    · exact hj h2

private lemma multiset_rel_card_eq {α : Type*} {r : α → α → Prop} {s t : Multiset α}
    (h : Multiset.Rel r s t) : s.card = t.card := by
  induction h with
  | zero => rfl
  | cons _ _ ih => simp [ih]

/-- Prime-cancellation Gauss lemma for square divisors of a monic polynomial over a UFD. -/
lemma squarefree_map_fractionRing_of_monic {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {q : Polynomial A} (hqm : q.Monic) (hsq : Squarefree q) :
    Squarefree (q.map (algebraMap A (FractionRing A))) := by
  classical
  let K := FractionRing A
  let ι : A →+* K := algebraMap A K
  have hι_inj : Function.Injective ι := IsFractionRing.injective A K
  intro g hg
  by_contra hnu
  have hg_ne : g ≠ 0 := fun h0 => (hqm.map ι).ne_zero (zero_dvd_iff.mp (by simpa [h0] using hg))
  have hg_deg : 0 < g.natDegree := by
    by_contra hle
    have h0 : g.natDegree = 0 := by omega
    have gC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : g.coeff 0 ≠ 0 := fun hc => hg_ne (by rw [gC, hc, map_zero])
    exact hnu (by rw [gC]; exact (IsUnit.mk0 _ hc0).map Polynomial.C)
  obtain ⟨h, hh⟩ := hg
  let G : Polynomial A := IsLocalization.integerNormalization (nonZeroDivisors A) g
  let H : Polynomial A := IsLocalization.integerNormalization (nonZeroDivisors A) h
  obtain ⟨bg, hbg_mem, hbg_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) g
  obtain ⟨bh, hbh_mem, hbh_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) h
  have hbg : bg ≠ 0 := nonZeroDivisors.ne_zero hbg_mem
  have hbh : bh ≠ 0 := nonZeroDivisors.ne_zero hbh_mem
  have hG_map : G.map ι = Polynomial.C (ι bg) * g := by
    rw [show G.map ι = bg • g from hbg_eq, Algebra.smul_def,
      IsScalarTower.algebraMap_apply A K (Polynomial K), Polynomial.algebraMap_eq]
  have hH_map : H.map ι = Polynomial.C (ι bh) * h := by
    rw [show H.map ι = bh • h from hbh_eq, Algebra.smul_def,
      IsScalarTower.algebraMap_apply A K (Polynomial K), Polynomial.algebraMap_eq]
  have hG_deg : 0 < G.natDegree := by
    have hbgK : ι bg ≠ 0 := fun h0 => hbg (hι_inj (by simpa using h0))
    have h1 : (G.map ι).natDegree = g.natDegree := by
      rw [hG_map, Polynomial.natDegree_C_mul hbgK]
    have hle : (G.map ι).natDegree ≤ G.natDegree := Polynomial.natDegree_map_le
    omega
  have hbase : Polynomial.C (bg * bg * bh) * q = G * G * H := by
    apply Polynomial.map_injective ι hι_inj
    simp only [Polynomial.map_mul, Polynomial.map_C, hG_map, hH_map, map_mul]
    calc Polynomial.C (ι bg) * Polynomial.C (ι bg) * Polynomial.C (ι bh) * q.map ι
        = Polynomial.C (ι bg) * Polynomial.C (ι bg) * Polynomial.C (ι bh) * (g * g * h) := by rw [hh]
      _ = Polynomial.C (ι bg) * g * (Polynomial.C (ι bg) * g) * (Polynomial.C (ι bh) * h) := by ring
  have hfac_pos : ∀ {π : A}, Irreducible π → 1 ≤ (UniqueFactorizationMonoid.factors π).card := by
    intro π hπ
    by_contra h0
    have hmt : UniqueFactorizationMonoid.factors π = 0 := Multiset.card_eq_zero.mp (by omega)
    have hprod := UniqueFactorizationMonoid.factors_prod hπ.ne_zero
    rw [hmt, Multiset.prod_zero] at hprod
    exact hπ.not_isUnit (hprod.isUnit_iff.mp isUnit_one)
  have hcancel : ∀ n : ℕ, ∀ (b : A) (G0 H0 : Polynomial A),
      b ≠ 0 → (UniqueFactorizationMonoid.factors b).card = n →
      0 < G0.natDegree → Polynomial.C b * q = G0 * G0 * H0 → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b G0 H0 hb hcard hG0deg heq
      by_cases hbu : IsUnit b
      · obtain ⟨u, rfl⟩ := hbu
        have hq_eq : q = G0 * G0 * (Polynomial.C ((u⁻¹ : Aˣ) : A) * H0) := by
          calc q = Polynomial.C ((u⁻¹ : Aˣ) : A) * (Polynomial.C (u : A) * q) := by
                rw [← mul_assoc, ← map_mul]; simp
            _ = Polynomial.C ((u⁻¹ : Aˣ) : A) * (G0 * G0 * H0) := by rw [heq]
            _ = G0 * G0 * (Polynomial.C ((u⁻¹ : Aˣ) : A) * H0) := by ring
        have hG0u : IsUnit G0 := hsq G0 ⟨Polynomial.C ((u⁻¹ : Aˣ) : A) * H0, hq_eq⟩
        have h0 : G0.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hG0u
        omega
      · obtain ⟨π, hπirr, hπb⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb
        have hπp : Prime π := hπirr.prime
        have hCπp : Prime (Polynomial.C π) := prime_C_of_prime hπp
        obtain ⟨b1, hb1⟩ := hπb
        have hb1_ne : b1 ≠ 0 := right_ne_zero_of_mul (hb1 ▸ hb)
        have hdiv : Polynomial.C π ∣ G0 * G0 * H0 := by
          rw [← heq, hb1, map_mul, mul_assoc]; exact dvd_mul_right _ _
        rcases hCπp.dvd_or_dvd hdiv with hG2 | hH
        · have hG : Polynomial.C π ∣ G0 := by
            rcases hCπp.dvd_or_dvd hG2 with h1 | h1 <;> exact h1
          obtain ⟨G1, hG1⟩ := hG
          have hG1deg : 0 < G1.natDegree := by
            have h1 : G0.natDegree = G1.natDegree := by
              rw [hG1, Polynomial.natDegree_C_mul hπp.ne_zero]
            omega
          have hstep1 : Polynomial.C b1 * q = Polynomial.C π * (G1 * G1 * H0) := by
            apply mul_left_cancel₀ hCπp.ne_zero
            calc Polynomial.C π * (Polynomial.C b1 * q) = Polynomial.C (π * b1) * q := by
                  rw [← mul_assoc, ← map_mul]
              _ = Polynomial.C b * q := by rw [← hb1]
              _ = G0 * G0 * H0 := heq
              _ = (Polynomial.C π * G1) * (Polynomial.C π * G1) * H0 := by rw [hG1]
              _ = Polynomial.C π * (Polynomial.C π * (G1 * G1 * H0)) := by ring
          have hπ_dvd_b1q : Polynomial.C π ∣ Polynomial.C b1 * q := ⟨G1 * G1 * H0, hstep1⟩
          have hπ_ndvd_q : ¬ Polynomial.C π ∣ q := by
            intro hqdiv
            obtain ⟨r, hr⟩ := hqdiv
            have hlead := congrArg (fun p : Polynomial A => p.coeff q.natDegree) hr
            rw [Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, hqm.leadingCoeff] at hlead
            exact hπp.not_isUnit (isUnit_of_dvd_one ⟨r.coeff q.natDegree, hlead⟩)
          have hπ_dvd_b1C : Polynomial.C π ∣ Polynomial.C b1 :=
            (hCπp.dvd_or_dvd hπ_dvd_b1q).resolve_right hπ_ndvd_q
          obtain ⟨r, hr⟩ := hπ_dvd_b1C
          have hπ_dvd_b1 : π ∣ b1 := by
            refine ⟨r.coeff 0, ?_⟩
            have := congrArg (fun p : Polynomial A => p.coeff 0) hr
            simpa [Polynomial.coeff_C_mul] using this
          obtain ⟨b2, hb2⟩ := hπ_dvd_b1
          have hb2_ne : b2 ≠ 0 := right_ne_zero_of_mul (hb2 ▸ hb1_ne)
          have hstep2 : Polynomial.C b2 * q = G1 * G1 * H0 := by
            apply mul_left_cancel₀ hCπp.ne_zero
            calc Polynomial.C π * (Polynomial.C b2 * q) = Polynomial.C (π * b2) * q := by
                  rw [← mul_assoc, ← map_mul]
              _ = Polynomial.C b1 * q := by rw [← hb2]
              _ = Polynomial.C π * (G1 * G1 * H0) := hstep1
          have hcard_lt : (UniqueFactorizationMonoid.factors b2).card < n := by
            rw [← hcard, hb1, hb2]
            have h1 : (UniqueFactorizationMonoid.factors (π * (π * b2))).card =
                (UniqueFactorizationMonoid.factors π).card +
                  (UniqueFactorizationMonoid.factors (π * b2)).card := by
              rw [← Multiset.card_add]
              exact multiset_rel_card_eq (UniqueFactorizationMonoid.factors_mul hπp.ne_zero
                (mul_ne_zero hπp.ne_zero hb2_ne))
            have h2 : (UniqueFactorizationMonoid.factors (π * b2)).card =
                (UniqueFactorizationMonoid.factors π).card +
                  (UniqueFactorizationMonoid.factors b2).card := by
              rw [← Multiset.card_add]
              exact multiset_rel_card_eq (UniqueFactorizationMonoid.factors_mul hπp.ne_zero hb2_ne)
            have h3 := hfac_pos hπirr
            omega
          exact ih _ hcard_lt b2 G1 H0 hb2_ne rfl hG1deg hstep2
        · obtain ⟨H1, hH1⟩ := hH
          have hstep : Polynomial.C b1 * q = G0 * G0 * H1 := by
            apply mul_left_cancel₀ hCπp.ne_zero
            calc Polynomial.C π * (Polynomial.C b1 * q) = Polynomial.C (π * b1) * q := by
                  rw [← mul_assoc, ← map_mul]
              _ = Polynomial.C b * q := by rw [← hb1]
              _ = G0 * G0 * H0 := heq
              _ = G0 * G0 * (Polynomial.C π * H1) := by rw [hH1]
              _ = Polynomial.C π * (G0 * G0 * H1) := by ring
          have hcard_lt : (UniqueFactorizationMonoid.factors b1).card < n := by
            rw [← hcard, hb1]
            have h2 : (UniqueFactorizationMonoid.factors (π * b1)).card =
                (UniqueFactorizationMonoid.factors π).card +
                  (UniqueFactorizationMonoid.factors b1).card := by
              rw [← Multiset.card_add]
              exact multiset_rel_card_eq (UniqueFactorizationMonoid.factors_mul hπp.ne_zero hb1_ne)
            have h3 := hfac_pos hπirr
            omega
          exact ih _ hcard_lt b1 G0 H1 hb1_ne rfl hG0deg hstep
  exact hcancel _ (bg * bg * bh) G H (mul_ne_zero (mul_ne_zero hbg hbg) hbh) rfl hG_deg hbase

/-- If `q ∈ ℂ[z₀, ..., zₙ]` is squarefree, homogeneous of degree `d`, and normalized so
`q(1, 0, ..., 0) = 1`, then there is a nonzero `R ∈ ℂ[z₁, ..., zₙ]` such that whenever `R(w) ≠ 0`,
`qSlice q w` has `d` distinct complex roots. -/
lemma exists_nonzero_disc_locus {n d : ℕ} {q : MvPolynomial (Fin (n + 1)) ℂ}
    (hsq : Squarefree q) (hqh : q.IsHomogeneous d)
    (hnorm : MvPolynomial.eval (Pi.single 0 1) q = 1) :
    ∃ R : MvPolynomial (Fin n) ℂ, R ≠ 0 ∧
      ∀ w : Fin n → ℂ, MvPolynomial.eval w R ≠ 0 →
        (qSlice q w).roots.Nodup ∧ (qSlice q w).roots.card = d := by
  classical
  let A := MvPolynomial (Fin n) ℂ
  let K := FractionRing A
  let ι : A →+* K := algebraMap A K
  have hι_inj : Function.Injective ι := IsFractionRing.injective A K
  have hqPoly_sq : Squarefree (qPoly q) := by
    intro x hx
    obtain ⟨y, hy⟩ := hx
    let e := MvPolynomial.finSuccEquiv ℂ n
    have h1 : e.symm x * e.symm x ∣ q := ⟨e.symm y, by
      apply e.injective
      simpa [qPoly, map_mul] using hy⟩
    have hu : IsUnit (e.symm x) := hsq (e.symm x) h1
    simpa using hu.map e.toRingHom
  obtain ⟨hm, _⟩ := qPoly_monic_and_natDegree hqh hnorm
  let qK : Polynomial K := (qPoly q).map ι
  have hqK_sq : Squarefree qK := squarefree_map_fractionRing_of_monic hm hqPoly_sq
  have hqK_sep : qK.Separable := separable_of_squarefree_charZero hqK_sq
  obtain ⟨uK, vK, huvK⟩ := hqK_sep
  let uA : Polynomial A := IsLocalization.integerNormalization (nonZeroDivisors A) uK
  let vA : Polynomial A := IsLocalization.integerNormalization (nonZeroDivisors A) vK
  obtain ⟨du, hdu_mem, hdu_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) uK
  obtain ⟨dv, hdv_mem, hdv_eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) vK
  have hdu : du ≠ 0 := nonZeroDivisors.ne_zero hdu_mem
  have hdv : dv ≠ 0 := nonZeroDivisors.ne_zero hdv_mem
  have hu_eq : uA.map ι = Polynomial.C (ι du) * uK := by
    rw [show uA.map ι = du • uK from hdu_eq, Algebra.smul_def,
      IsScalarTower.algebraMap_apply A K (Polynomial K), Polynomial.algebraMap_eq]
  have hv_eq : vA.map ι = Polynomial.C (ι dv) * vK := by
    rw [show vA.map ι = dv • vK from hdv_eq, Algebra.smul_def,
      IsScalarTower.algebraMap_apply A K (Polynomial K), Polynomial.algebraMap_eq]
  let R : A := du * dv
  have hR : R ≠ 0 := mul_ne_zero hdu hdv
  have huvA : Polynomial.C dv * uA * qPoly q + Polynomial.C du * vA * (qPoly q).derivative =
      Polynomial.C R := by
    apply Polynomial.map_injective ι hι_inj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu_eq, hv_eq, R, map_mul]
    rw [← Polynomial.derivative_map]
    calc Polynomial.C (ι dv) * (Polynomial.C (ι du) * uK) * qK +
          Polynomial.C (ι du) * (Polynomial.C (ι dv) * vK) * qK.derivative
        = Polynomial.C (ι du) * Polynomial.C (ι dv) * (uK * qK + vK * qK.derivative) := by ring
      _ = Polynomial.C (ι du) * Polynomial.C (ι dv) * 1 := by rw [huvK]
      _ = Polynomial.C (ι du) * Polynomial.C (ι dv) := mul_one _
  refine ⟨R, hR, fun w hw => ?_⟩
  have hcop_w : IsCoprime (qSlice q w) (qSlice q w).derivative := by
    let ev := MvPolynomial.eval w
    have hmap := congrArg (Polynomial.map ev) huvA
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hmap
    rw [← Polynomial.derivative_map] at hmap
    refine ⟨Polynomial.C (ev R)⁻¹ * (Polynomial.C (ev dv) * uA.map ev),
      Polynomial.C (ev R)⁻¹ * (Polynomial.C (ev du) * vA.map ev), ?_⟩
    calc Polynomial.C (ev R)⁻¹ * (Polynomial.C (ev dv) * uA.map ev) * qSlice q w +
          Polynomial.C (ev R)⁻¹ * (Polynomial.C (ev du) * vA.map ev) * (qSlice q w).derivative
        = Polynomial.C (ev R)⁻¹ * (Polynomial.C (ev dv) * uA.map ev * (qPoly q).map ev +
            Polynomial.C (ev du) * vA.map ev * ((qPoly q).map ev).derivative) := by
          simp only [qSlice]; ring
      _ = Polynomial.C (ev R)⁻¹ * Polynomial.C (ev R) := by rw [hmap]
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hw, map_one]
  refine ⟨Polynomial.nodup_roots hcop_w, ?_⟩
  have hsplits : (qSlice q w).Splits := IsAlgClosed.splits (qSlice q w)
  rw [← hsplits.natDegree_eq_card_roots]
  exact (qSlice_monic_and_natDegree hqh hnorm w).2

-- ==================== Interpolation.lean ====================

/-! ### Elementary Linear Algebra Helpers -/

/-- Explicit linear automorphism of `Fin (r + 1) → ℂ` sending `Pi.single 0 1` to any nonzero `v`. -/
lemma exists_linearEquiv_single_zero {r : ℕ} {v : Fin (r + 1) → ℂ} (hv : v ≠ 0) :
    ∃ T : (Fin (r + 1) → ℂ) ≃ₗ[ℂ] (Fin (r + 1) → ℂ), T (Pi.single 0 1) = v := by
  classical
  have hex : ∃ i : Fin (r + 1), v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i0, hi0⟩ := hex
  let S : (Fin (r + 1) → ℂ) ≃ₗ[ℂ] (Fin (r + 1) → ℂ) :=
    LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap (0 : Fin (r + 1)) i0)
  let w : Fin (r + 1) → ℂ := S v
  have hw0 : w 0 ≠ 0 := by
    simpa [w, S, LinearEquiv.funCongrLeft_apply] using hi0
  let fwd : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ) :=
    { toFun := fun x => x 0 • w + Fin.cons (α := fun _ => ℂ) (0 : ℂ) (Fin.tail x)
      map_add' := fun x y => by
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [add_smul]
        · simp [Fin.tail, add_smul]; ring
      map_smul' := fun c x => by
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [mul_smul]
        · simp [Fin.tail, mul_smul]; ring }
  let bwd : (Fin (r + 1) → ℂ) →ₗ[ℂ] (Fin (r + 1) → ℂ) :=
    { toFun := fun y => Fin.cons (α := fun _ => ℂ) ((w 0)⁻¹ * y 0)
        (fun j => y j.succ - ((w 0)⁻¹ * y 0) * w j.succ)
      map_add' := fun x y => by
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp; ring
        · simp; ring
      map_smul' := fun c x => by
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp; ring
        · simp; ring }
  let E : (Fin (r + 1) → ℂ) ≃ₗ[ℂ] (Fin (r + 1) → ℂ) :=
    LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext fun y => funext fun j => by
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [fwd, bwd, mul_assoc, mul_left_comm, inv_mul_cancel₀ hw0]
        · simp [fwd, bwd, mul_comm])
      (LinearMap.ext fun x => funext fun j => by
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [fwd, bwd, mul_left_comm, inv_mul_cancel₀ hw0]
        · simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, bwd, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ,
            Fin.tail, add_zero]
          have h0 : (w 0)⁻¹ * (x 0 * w 0) = x 0 := by
            rw [mul_comm (x 0), ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
          rw [h0]; ring)
  refine ⟨E.trans S.symm, ?_⟩
  have hE0 : E (Pi.single 0 1) = w := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [E, fwd]
    · intro k
      simp [E, fwd, Fin.tail]
  change S.symm (E (Pi.single 0 1)) = v
  rw [hE0]
  exact S.symm_apply_apply v

/-- Any injective linear map `ℂ^{m+2} → ℂ^{m+3}` has range equal to the kernel of a nonzero functional. -/
lemma exists_functional_ker_eq_range {m : ℕ}
    (ι : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 3) → ℂ)) (hι : Function.Injective ι) :
    ∃ ℓ' : (Fin (m + 3) → ℂ) →ₗ[ℂ] ℂ, ℓ' ≠ 0 ∧ LinearMap.ker ℓ' = LinearMap.range ι := by
  let R : Submodule ℂ (Fin (m + 3) → ℂ) := LinearMap.range ι
  have hfinR : Module.finrank ℂ R = m + 2 := by
    rw [LinearMap.finrank_range_of_inj hι, Module.finrank_fin_fun]
  have hfinQ : Module.finrank ℂ ((Fin (m + 3) → ℂ) ⧸ R) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank R
    rw [hfinR, Module.finrank_fin_fun] at h
    omega
  let eQ : ((Fin (m + 3) → ℂ) ⧸ R) ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hfinQ, Module.finrank_self])
  let ℓ' : (Fin (m + 3) → ℂ) →ₗ[ℂ] ℂ := eQ.toLinearMap.comp R.mkQ
  refine ⟨ℓ', ?_, ?_⟩
  · intro h0
    have hsurj : Function.Surjective ℓ' := eQ.surjective.comp (Submodule.mkQ_surjective R)
    obtain ⟨x, hx⟩ := hsurj 1
    rw [h0] at hx
    exact one_ne_zero hx.symm
  · ext x
    simp only [ℓ', LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      map_eq_zero_iff _ eQ.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl

/-- Given any `w : Fin (m + 3) → ℂ`, there is a hyperplane `range ι` containing both
`Pi.single 0 1` and `w`. -/
lemma exists_hyperplane_through_e0_and {m : ℕ} (w : Fin (m + 3) → ℂ) :
    ∃ ι : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 3) → ℂ), Function.Injective ι ∧
      Pi.single 0 1 ∈ LinearMap.range ι ∧ w ∈ LinearMap.range ι := by
  by_cases htw : Fin.tail w = 0
  · let ι : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 3) → ℂ) :=
      { toFun := fun u => Fin.snoc (α := fun _ => ℂ) u (0 : ℂ)
        map_add' := fun u v => by
          ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
        map_smul' := fun c u => by
          ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp }
    refine ⟨ι, ?_, ?_, ?_⟩
    · intro u v huv
      ext j
      have := congrFun huv j.castSucc
      simpa [ι] using this
    · refine ⟨Pi.single 0 1, ?_⟩
      ext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [ι]
      · simp [ι, Pi.single_apply, Fin.castSucc_eq_zero_iff]
    · refine ⟨w 0 • Pi.single 0 1, ?_⟩
      ext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]
        have hlast : Fin.last (m + 2) = (Fin.last (m + 1)).succ := rfl
        rw [hlast]
        exact (congrFun htw (Fin.last (m + 1))).symm
      · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply]
        refine Fin.cases ?_ (fun i => ?_) k
        · simp
        · simp only [Fin.succ_ne_zero, ↓reduceIte, mul_zero]
          have hs : i.succ.castSucc = i.castSucc.succ := rfl
          rw [hs]
          exact (congrFun htw i.castSucc).symm
  · obtain ⟨T, hT⟩ := exists_linearEquiv_single_zero (r := m + 1) htw
    let ι : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 3) → ℂ) :=
      { toFun := fun u => Fin.cons (α := fun _ => ℂ) (u 0)
          (T (Fin.snoc (α := fun _ => ℂ) (Fin.tail u) (0 : ℂ)))
        map_add' := fun u v => by
          have hsnoc : Fin.snoc (α := fun _ => ℂ) (Fin.tail (u + v)) (0 : ℂ) =
              Fin.snoc (α := fun _ => ℂ) (Fin.tail u) 0 +
                Fin.snoc (α := fun _ => ℂ) (Fin.tail v) 0 := by
            ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.tail]
          ext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simp
          · simp [hsnoc, map_add]
        map_smul' := fun c u => by
          have hsnoc : Fin.snoc (α := fun _ => ℂ) (Fin.tail (c • u)) (0 : ℂ) =
              c • Fin.snoc (α := fun _ => ℂ) (Fin.tail u) (0 : ℂ) := by
            ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [Fin.tail]
          ext j
          refine Fin.cases ?_ (fun k => ?_) j
          · simp
          · simp [hsnoc, map_smul] }
    refine ⟨ι, ?_, ?_, ?_⟩
    · intro u v huv
      have h0 : u 0 = v 0 := by simpa [ι] using congrFun huv 0
      have htail : T (Fin.snoc (α := fun _ => ℂ) (Fin.tail u) 0) =
          T (Fin.snoc (α := fun _ => ℂ) (Fin.tail v) 0) := by
        ext k; simpa [ι] using congrFun huv k.succ
      have hsn : Fin.snoc (α := fun _ => ℂ) (Fin.tail u) (0 : ℂ) =
          Fin.snoc (α := fun _ => ℂ) (Fin.tail v) 0 := T.injective htail
      ext j
      refine Fin.cases h0 (fun k => ?_) j
      have := congrFun hsn k.castSucc
      simpa [Fin.tail] using this
    · refine ⟨Pi.single 0 1, ?_⟩
      have hsn0 : Fin.snoc (α := fun _ => ℂ)
          (Fin.tail (Pi.single 0 (1 : ℂ) : Fin (m + 2) → ℂ)) (0 : ℂ) = 0 := by
        ext j; refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [Fin.tail]
      ext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [ι]
      · simp [ι, hsn0]
    · refine ⟨Fin.cons (α := fun _ => ℂ) (w 0) (Pi.single 0 1), ?_⟩
      have hsn1 : Fin.snoc (α := fun _ => ℂ)
          (Fin.tail (Fin.cons (α := fun _ => ℂ) (w 0) (Pi.single 0 1 : Fin (m + 1) → ℂ))) (0 : ℂ) =
          Pi.single 0 1 := by
        ext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · simp
        · simp [Pi.single_apply, Fin.castSucc_eq_zero_iff]
      ext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [ι]
      · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ]
        rw [hsn1, hT]
        rfl

/-! ### Finite Bad-Set Lemmas and Homogenization -/

lemma exists_eval_ne_zero {r : ℕ} {P : MvPolynomial (Fin r) ℂ} (hP : P ≠ 0) :
    ∃ x : Fin r → ℂ, MvPolynomial.eval x P ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hP (MvPolynomial.funext_iff.mpr fun x => by simpa using hall x)

/-- If `P ∈ ℂ[x₀, ..., x_r]` is nonzero, the set of `a ∈ ℂ` for which `P(a, ·) ≡ 0` is finite. -/
lemma finite_zero_slice_first {r : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P ≠ 0) :
    Set.Finite {a : ℂ | ∀ y : Fin r → ℂ, MvPolynomial.eval (Fin.cons a y) P = 0} := by
  have hpoly : qPoly P ≠ 0 := fun h0 => hP ((MvPolynomial.finSuccEquiv ℂ r).injective (by simpa [qPoly] using h0))
  have hex_coeff : ∃ i : ℕ, (qPoly P).coeff i ≠ 0 := by
    by_contra hall; push Not at hall; exact hpoly (Polynomial.ext fun i => by simpa using hall i)
  obtain ⟨i, hi⟩ := hex_coeff
  obtain ⟨y, hy⟩ := exists_eval_ne_zero hi
  have hslice_ne : qSlice P y ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℂ => p.coeff i) h0
    rw [qSlice, Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact hy this
  refine ((qSlice P y).roots.toFinset.finite_toSet).subset fun a ha => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hslice_ne, Polynomial.IsRoot,
    eval_qSlice]
  exact ha y

/-- If `P ∈ ℂ[x₀, ..., x_r]` is nonzero, the set of `a ∈ ℂ` for which `P(·, a) ≡ 0` is finite. -/
lemma finite_zero_slice_last {r : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P ≠ 0) :
    Set.Finite {a : ℂ | ∀ y : Fin r → ℂ, MvPolynomial.eval (Fin.snoc y a) P = 0} := by
  let σ : Fin (r + 1) ≃ Fin (r + 1) :=
    { toFun := fun i => Fin.cases (Fin.last r) Fin.castSucc i
      invFun := fun j => Fin.lastCases 0 Fin.succ j
      left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun j => by refine Fin.lastCases ?_ ?_ j <;> simp }
  let P' : MvPolynomial (Fin (r + 1)) ℂ := MvPolynomial.rename σ.symm P
  have hP' : P' ≠ 0 := fun h0 => hP ((MvPolynomial.renameEquiv ℂ σ.symm).injective (by simpa [P'] using h0))
  have hfin := finite_zero_slice_first hP'
  refine hfin.subset fun a ha y => ?_
  have heq : MvPolynomial.eval (Fin.cons a y) P' = MvPolynomial.eval (Fin.snoc y a) P := by
    dsimp only [P']
    rw [MvPolynomial.eval_rename]
    have hcomp : Fin.cons (α := fun _ => ℂ) a y ∘ ⇑σ.symm = Fin.snoc (α := fun _ => ℂ) y a := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [σ]
    rw [hcomp]
  rw [heq]
  exact ha y

/-- If two polynomials in `Fin (r + 1)` agree whenever `x 0 ∉ B` for a finite `B`, they are equal. -/
lemma mvPoly_eq_of_cofinite_first {r : ℕ} {P Q : MvPolynomial (Fin (r + 1)) ℂ}
    {B : Set ℂ} (hB : B.Finite)
    (hEq : ∀ (a : ℂ), a ∉ B → ∀ y : Fin r → ℂ,
      MvPolynomial.eval (Fin.cons a y) P = MvPolynomial.eval (Fin.cons a y) Q) :
    P = Q := by
  by_contra hne
  have hdiff : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hfin := finite_zero_slice_first hdiff
  have huniv : (Set.univ : Set ℂ) ⊆ B ∪ {a : ℂ | ∀ y : Fin r → ℂ, MvPolynomial.eval (Fin.cons a y) (P - Q) = 0} := by
    intro a _
    by_cases ha : a ∈ B
    · exact Or.inl ha
    · refine Or.inr fun y => ?_
      rw [map_sub, sub_eq_zero]
      exact hEq a ha y
  exact Set.infinite_univ ((hB.union hfin).subset huniv)

/-- Degree-`D` homogenization of `P : MvPolynomial (Fin r) ℂ` (of total degree `≤ D`) in `z_0`. -/
def homogenize {r : ℕ} (D : ℕ) (P : MvPolynomial (Fin r) ℂ) : MvPolynomial (Fin (r + 1)) ℂ :=
  ∑ s ∈ P.support, MvPolynomial.monomial (Finsupp.cons (D - ∑ i, s i) s) (MvPolynomial.coeff s P)

lemma isHomogeneous_homogenize {r : ℕ} {D : ℕ} {P : MvPolynomial (Fin r) ℂ}
    (hdeg : P.totalDegree ≤ D) :
    (homogenize D P).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hle : ∑ i, s i ≤ D := by
    have h1 : (s.sum fun _ e => e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    omega
  intro d hd
  have hdeq : d = Finsupp.cons (D - ∑ i, s i) s := by
    by_contra hne
    rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)] at hd
    exact hd rfl
  subst hdeq
  have hsum : ∑ j : Fin (r + 1), Finsupp.cons (D - ∑ i, s i) s j = D := by
    rw [Fin.sum_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ]
    omega
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hsum

lemma eval_cons_one_homogenize {r : ℕ} (D : ℕ) (P : MvPolynomial (Fin r) ℂ) (y : Fin r → ℂ) :
    MvPolynomial.eval (Fin.cons 1 y) (homogenize D P) = MvPolynomial.eval y P := by
  rw [homogenize, map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MvPolynomial.eval_monomial]
  have hprod : ((Finsupp.cons (D - ∑ i, s i) s).prod fun i a =>
      (Fin.cons (α := fun _ => ℂ) (1 : ℂ) y i) ^ a) =
      ∏ i : Fin r, y i ^ s i := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [Fin.prod_univ_succ]
    simp [Finsupp.cons_zero, Finsupp.cons_succ]
  rw [hprod]

/-- Total-degree bound via diagonal pencil `y_last = lam * y_0`. -/
lemma totalDegree_le_of_diag_slices {r D : ℕ} {P : MvPolynomial (Fin (r + 2)) ℂ}
    (hdiag : ∀ lam : ℂ, (MvPolynomial.aeval
      (Fin.snoc (fun i : Fin (r + 1) => (X i : MvPolynomial (Fin (r + 1)) ℂ))
        (C lam * X 0)) P).totalDegree ≤ D) :
    P.totalDegree ≤ D := by
  by_contra hgt
  let E := P.totalDegree
  have hED : D < E := by omega
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hgt; omega
  -- Pick the top homogeneous component H = homogeneousComponent E P ≠ 0
  have hH0 : MvPolynomial.homogeneousComponent E P ≠ 0 := by
    have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP0
    obtain ⟨s, hs, hsE⟩ := Finset.exists_mem_eq_sup P.support hne (fun s => s.sum fun _ e => e)
    intro hzero
    have hc := congrArg (MvPolynomial.coeff s) hzero
    have hdeg_s : Finsupp.degree s = E := by
      change (∑ i ∈ s.support, s i) = E
      exact hsE.symm
    rw [MvPolynomial.coeff_homogeneousComponent, if_pos hdeg_s, MvPolynomial.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc
  have hH_vanish : ∀ (y' : Fin (r + 1) → ℂ) (lam : ℂ),
      MvPolynomial.eval (Fin.snoc y' (lam * y' 0)) (MvPolynomial.homogeneousComponent E P) = 0 := by
    intro y' lam
    let Q := MvPolynomial.aeval
      (Fin.snoc (fun i : Fin (r + 1) => (X i : MvPolynomial (Fin (r + 1)) ℂ)) (C lam * X 0)) P
    have hQdeg : Q.totalDegree ≤ D := hdiag lam
    let v : Fin (r + 2) → ℂ := Fin.snoc y' (lam * y' 0)
    let f1 : Polynomial ℂ :=
      ∑ d ∈ Finset.range (E + 1),
        Polynomial.monomial d (MvPolynomial.eval v (MvPolynomial.homogeneousComponent d P))
    let f2 : Polynomial ℂ :=
      ∑ d ∈ Finset.range (D + 1),
        Polynomial.monomial d (MvPolynomial.eval y' (MvPolynomial.homogeneousComponent d Q))
    have hf_eval : ∀ t : ℂ, f1.eval t = f2.eval t := by
      intro t
      have h1 : f1.eval t = MvPolynomial.eval (t • v) P := by
        have hsumP : P = ∑ d ∈ Finset.range (E + 1), MvPolynomial.homogeneousComponent d P := by
          ext s
          rw [MvPolynomial.coeff_sum]
          by_cases hs : s ∈ P.support
          · have hle : Finsupp.degree s ≤ E := by
              change (∑ i ∈ s.support, s i) ≤ E
              exact MvPolynomial.le_totalDegree hs
            rw [Finset.sum_eq_single (Finsupp.degree s)]
            · rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl]
            · intro d _ hd; rw [MvPolynomial.coeff_homogeneousComponent, if_neg (Ne.symm hd)]
            · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
          · rw [MvPolynomial.notMem_support_iff.mp hs]
            symm
            refine Finset.sum_eq_zero fun d _ => ?_
            rw [MvPolynomial.coeff_homogeneousComponent]
            split_ifs
            · exact MvPolynomial.notMem_support_iff.mp hs
            · rfl
        conv_rhs => rw [hsumP]
        rw [map_sum]
        simp only [f1, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous d P), mul_comm]
      have h2 : f2.eval t = MvPolynomial.eval (t • y') Q := by
        have hsumQ : Q = ∑ d ∈ Finset.range (D + 1), MvPolynomial.homogeneousComponent d Q := by
          ext s
          rw [MvPolynomial.coeff_sum]
          by_cases hs : s ∈ Q.support
          · have hle : Finsupp.degree s ≤ D := by
              change (∑ i ∈ s.support, s i) ≤ D
              exact le_trans (MvPolynomial.le_totalDegree hs) hQdeg
            rw [Finset.sum_eq_single (Finsupp.degree s)]
            · rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl]
            · intro d _ hd; rw [MvPolynomial.coeff_homogeneousComponent, if_neg (Ne.symm hd)]
            · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
          · rw [MvPolynomial.notMem_support_iff.mp hs]
            symm
            refine Finset.sum_eq_zero fun d _ => ?_
            rw [MvPolynomial.coeff_homogeneousComponent]
            split_ifs
            · exact MvPolynomial.notMem_support_iff.mp hs
            · rfl
        conv_rhs => rw [hsumQ]
        rw [map_sum]
        simp only [f2, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous d Q), mul_comm]
      have h3 : MvPolynomial.eval (t • y') Q = MvPolynomial.eval (t • v) P := by
        let φ : MvPolynomial (Fin (r + 2)) ℂ →ₐ[ℂ] ℂ :=
          (MvPolynomial.aeval (t • y')).comp (MvPolynomial.aeval
            (Fin.snoc (fun i : Fin (r + 1) => (X i : MvPolynomial (Fin (r + 1)) ℂ)) (C lam * X 0)))
        let ψ : MvPolynomial (Fin (r + 2)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (t • v)
        have hφψ : φ = ψ := by
          apply MvPolynomial.algHom_ext
          intro j
          refine Fin.lastCases ?_ ?_ j
          · simp [φ, ψ, v, Pi.smul_apply, smul_eq_mul]; ring
          · intro i; simp [φ, ψ, v, Pi.smul_apply, smul_eq_mul]
        simpa [φ, ψ, Q] using AlgHom.congr_fun hφψ P
      rw [h1, h2, h3]
    have hf_eq : f1 = f2 := Polynomial.funext hf_eval
    have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff E) hf_eq
    have hlhs : f1.coeff E = MvPolynomial.eval v (MvPolynomial.homogeneousComponent E P) := by
      simp only [f1, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single E]
      · simp
      · intro d _ hd; rw [if_neg hd]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self E))).elim
    have hrhs : f2.coeff E = 0 := by
      simp only [f2, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hdD : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      rw [if_neg (by omega)]
    rw [hlhs, hrhs] at hcoeff
    exact hcoeff
  have hXH : (X 0 : MvPolynomial (Fin (r + 2)) ℂ) * MvPolynomial.homogeneousComponent E P = 0 := by
    rw [MvPolynomial.funext_iff]
    intro y
    rw [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases hy0 : y 0 = 0
    · rw [hy0, zero_mul]
    · have hy_eq : Fin.snoc (Fin.init y) ((y (Fin.last (r + 1)) / y 0) * (Fin.init y) 0) = y := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last, Fin.init_def]
          have h0 : (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 2)) := rfl
          rw [h0, div_mul_cancel₀ _ hy0]
        · intro i; simp [Fin.init_def]
      have h0 := hH_vanish (Fin.init y) (y (Fin.last (r + 1)) / y 0)
      rw [hy_eq] at h0
      rw [h0, mul_zero]
  exact hH0 ((mul_eq_zero.mp hXH).resolve_left (MvPolynomial.X_ne_zero 0))

/-! ### Main Hyperplane Patching Theorem -/

/-- Convenience predicate: `X ⊆ ℂℙⁿ` satisfies the hyperplane-section hypothesis of degree `k`. -/
def HasDegreeHyperplaneSections {n : ℕ} (k : ℕ)
    (X : Set (OMA.S_mo_413598.ComplexProjectiveSpace n)) : Prop :=
  ∀ ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ, ℓ ≠ 0 →
    OMA.S_mo_413598.IsDegreeHypersurface n k (OMA.S_mo_413598.hyperplaneSection X ℓ)

/-- Pulling back `X` by a linear automorphism preserves `HasDegreeHyperplaneSections` and
`IsDegreeHypersurface`. -/
lemma hasDegreeHyperplaneSections_preimage {n k : ℕ}
    {X : Set (OMA.S_mo_413598.ComplexProjectiveSpace n)}
    (hHyp : HasDegreeHyperplaneSections k X)
    (T : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ)) :
    HasDegreeHyperplaneSections k
      ((Projectivization.map T.toLinearMap T.injective) ⁻¹' X) := by
  intro ℓ hℓ
  let ℓ' : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ := ℓ.comp T.symm.toLinearMap
  have hℓ' : ℓ' ≠ 0 := by
    intro h0
    apply hℓ
    exact LinearMap.ext fun v => by
      have := LinearMap.congr_fun h0 (T v)
      simpa [ℓ'] using this
  obtain ⟨coords, p, hp0, hph, hmem⟩ := hHyp ℓ' hℓ'
  let eKer : LinearMap.ker ℓ ≃ₗ[ℂ] LinearMap.ker ℓ' :=
    { toFun := fun v => ⟨T v.1, by
        show ℓ (T.symm (T v.1)) = 0
        rw [T.symm_apply_apply]; exact v.2⟩
      invFun := fun w => ⟨T.symm w.1, w.2⟩
      left_inv := fun v => Subtype.ext (T.symm_apply_apply v.1)
      right_inv := fun w => Subtype.ext (T.apply_symm_apply w.1)
      map_add' := fun u v => Subtype.ext (map_add T u.1 v.1)
      map_smul' := fun c v => Subtype.ext (map_smul T c v.1) }
  refine ⟨eKer.trans coords, p, hp0, hph, fun v hv => ?_⟩
  have hTv : T v.1 ≠ 0 := fun h0 => hv (Subtype.ext (T.injective (by simpa using h0)))
  have heq : (eKer v : LinearMap.ker ℓ') ≠ 0 := fun h0 => hTv (congrArg Subtype.val h0)
  have h1 := hmem (eKer v) heq
  simpa [OMA.S_mo_413598.hyperplaneSection, Projectivization.map_mk, eKer] using h1

/-- Pull back a degree-`k` hyperplane section along an injective hyperplane parameterization `ι`
in the last `m + 3` coordinates (keeping `z₀` free). -/
lemma slice_poly_of_hyperplane {m k : ℕ}
    {Y : Set (OMA.S_mo_413598.ComplexProjectiveSpace (m + 3))}
    (hHyp : HasDegreeHyperplaneSections k Y)
    (ι : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 3) → ℂ)) (hι : Function.Injective ι) :
    ∃ p : MvPolynomial (Fin (m + 3)) ℂ, p ≠ 0 ∧ p.IsHomogeneous k ∧
      ∀ (z0 : ℂ) (u : Fin (m + 2) → ℂ) (hzu : Fin.cons (α := fun _ => ℂ) z0 (ι u) ≠ 0),
        Projectivization.mk ℂ (Fin.cons (α := fun _ => ℂ) z0 (ι u)) hzu ∈ Y ↔
          MvPolynomial.eval (Fin.cons (α := fun _ => ℂ) z0 u) p = 0 := by
  obtain ⟨ℓ', hℓ'0, hker⟩ := exists_functional_ker_eq_range ι hι
  let ℓ : (Fin (m + 4) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ℓ' (Fin.tail v)
      map_add' := fun u v => by
        have hta : Fin.tail (u + v) = Fin.tail u + Fin.tail v := rfl
        rw [hta, map_add]
      map_smul' := fun c v => by
        have hts : Fin.tail (c • v) = c • Fin.tail v := rfl
        simp only [hts, map_smul, RingHom.id_apply] }
  have hℓ0 : ℓ ≠ 0 := by
    intro h0
    apply hℓ'0
    exact LinearMap.ext fun w => by
      have := LinearMap.congr_fun h0 (Fin.cons (α := fun _ => ℂ) 0 w)
      simpa [ℓ, Fin.tail] using this
  obtain ⟨coords, p0, hp0, hph, hmem⟩ := hHyp ℓ hℓ0
  let emb : (Fin (m + 3) → ℂ) →ₗ[ℂ] LinearMap.ker ℓ :=
    { toFun := fun x => ⟨Fin.cons (α := fun _ => ℂ) (x 0) (ι (Fin.tail x)), by
        show ℓ' (Fin.tail (Fin.cons (α := fun _ => ℂ) (x 0) (ι (Fin.tail x)))) = 0
        rw [Fin.tail_cons]
        exact LinearMap.mem_ker.mp (hker.symm ▸ ⟨Fin.tail x, rfl⟩)⟩
      map_add' := fun x y => by
        have hta : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
        apply Subtype.ext
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [hta, map_add]
      map_smul' := fun c x => by
        have hts : Fin.tail (c • x) = c • Fin.tail x := rfl
        apply Subtype.ext
        ext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [hts, map_smul] }
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    have h0 : x 0 = y 0 := by simpa [emb] using congrFun hval 0
    have ht : ι (Fin.tail x) = ι (Fin.tail y) := by
      ext i; simpa [emb] using congrFun hval i.succ
    have ht' := hι ht
    ext j
    refine Fin.cases h0 (fun i => congrFun ht' i) j
  have hemb_bij : Function.Bijective emb := by
    refine ⟨hemb_inj, ?_⟩
    rintro ⟨v, hv⟩
    have hv' : Fin.tail v ∈ LinearMap.range ι := by
      rw [← hker]; exact hv
    obtain ⟨u, hu⟩ := hv'
    refine ⟨Fin.cons (α := fun _ => ℂ) (v 0) u, Subtype.ext ?_⟩
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [emb]
    · simp [emb, hu]
  let e : (Fin (m + 3) → ℂ) ≃ₗ[ℂ] LinearMap.ker ℓ := LinearEquiv.ofBijective emb hemb_bij
  let T : (Fin (m + 3) → ℂ) ≃ₗ[ℂ] (Fin (m + 3) → ℂ) := e.trans coords
  refine ⟨linAlgEquiv T p0, ?_, isHomogeneous_linAlgHom T.toLinearMap hph, ?_⟩
  · intro h0; exact hp0 ((linAlgEquiv T).injective (by simpa using h0))
  · intro z0 u hzu
    have hne : e (Fin.cons z0 u) ≠ 0 := by
      intro h0
      apply hzu
      have := congrArg Subtype.val h0
      simpa [e, emb, Fin.tail] using this
    have h1 := hmem (e (Fin.cons z0 u)) hne
    rw [eval_linAlgEquiv]
    simpa [OMA.S_mo_413598.hyperplaneSection, Projectivization.map_mk, T, e, emb, Fin.tail] using h1

/-- Monic polynomial determined by a finite set of distinct roots `S : Finset ℂ`. -/
def rootProd (S : Finset ℂ) : Polynomial ℂ :=
  ∏ α ∈ S, (Polynomial.X - Polynomial.C α)

lemma rootProd_monic (S : Finset ℂ) : (rootProd S).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun α _ => Polynomial.monic_X_sub_C α

lemma rootProd_natDegree (S : Finset ℂ) : (rootProd S).natDegree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rootProd]
  | insert a s ha ih =>
    rw [rootProd, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := Polynomial.monic_X_sub_C a
    have h2 := rootProd_monic s
    change ((Polynomial.X - Polynomial.C a) * rootProd s).natDegree = s.card + 1
    rw [Polynomial.natDegree_mul h1.ne_zero h2.ne_zero, Polynomial.natDegree_X_sub_C, ih]
    omega

lemma eq_rootProd_of_monic_card_roots {f : Polynomial ℂ} {S : Finset ℂ}
    (hfm : f.Monic) (hfdeg : f.natDegree = S.card)
    (hroot : ∀ α ∈ S, f.IsRoot α) :
    f = rootProd S := by
  classical
  have hdvd : rootProd S ∣ f := by
    have h : ∀ T : Finset ℂ, (∀ α ∈ T, f.IsRoot α) → rootProd T ∣ f := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp [rootProd]
      | insert a s ha ih =>
        intro hT
        rw [rootProd, Finset.prod_insert ha]
        have hd1 : (Polynomial.X - Polynomial.C a) ∣ f :=
          Polynomial.dvd_iff_isRoot.mpr (hT a (Finset.mem_insert_self a s))
        have hd2 : rootProd s ∣ f := ih fun α hα => hT α (Finset.mem_insert_of_mem hα)
        have hcop : IsCoprime (Polynomial.X - Polynomial.C a) (rootProd s) := by
          refine IsCoprime.prod_right fun b hb => ?_
          have hab : a ≠ b := fun h => ha (h ▸ hb)
          refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
          have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
          calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
                -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
              = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by
                simp only [map_sub]; ring
            _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hba, map_one]
        exact hcop.mul_dvd hd1 hd2
    exact h S hroot
  obtain ⟨g, hg⟩ := hdvd
  have hgne : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hfm.ne_zero)
  have hdeg_g : g.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hg
    rw [Polynomial.natDegree_mul (rootProd_monic S).ne_zero hgne, rootProd_natDegree, hfdeg] at h1
    omega
  have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_g
  have hlc := congrArg Polynomial.leadingCoeff hg
  rw [hfm.leadingCoeff, Polynomial.leadingCoeff_mul, (rootProd_monic S).leadingCoeff, one_mul,
    hgC, Polynomial.leadingCoeff_C] at hlc
  rw [hg, hgC, ← hlc, map_one, mul_one]

set_option maxHeartbeats 600000 in
/-- Core interpolation theorem: after a suitable linear coordinate change, `X` is the exact
projective zero locus of a squarefree homogeneous polynomial `Q` of degree `d` (`1 ≤ d ≤ k`)
normalized by `Q(1, 0, ..., 0) = 1`. -/
theorem exists_global_squarefree_poly {m k : ℕ}
    (Xset : Set (OMA.S_mo_413598.ComplexProjectiveSpace (m + 3)))
    (hXne : Xset.Nonempty) (hHyp : HasDegreeHyperplaneSections k Xset) :
    1 ≤ k ∧
    ∃ (T : (Fin (m + 4) → ℂ) ≃ₗ[ℂ] (Fin (m + 4) → ℂ))
      (Q : MvPolynomial (Fin (m + 4)) ℂ) (d : ℕ),
      1 ≤ d ∧ d ≤ k ∧ Q ≠ 0 ∧ Squarefree Q ∧ Q.IsHomogeneous d ∧
      MvPolynomial.eval (Pi.single 0 1) Q = 1 ∧
      (∀ (v : Fin (m + 4) → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv ∈ Xset ↔ MvPolynomial.eval (T v) Q = 0) := by
  classical
  -- Step 1: Show 1 ≤ k and find a point not in X
  have hk_pos : 1 ≤ k := by
    obtain ⟨x0, hx0⟩ := hXne
    induction x0 using Projectivization.ind with
    | h v0 hv0 =>
      -- Pick a nonzero functional vanishing on v0
      obtain ⟨T0, hT0⟩ := exists_linearEquiv_single_zero (r := m + 3) hv0
      let ℓ0 : (Fin (m + 4) → ℂ) →ₗ[ℂ] ℂ :=
        (LinearMap.proj (1 : Fin (m + 4))).comp T0.symm.toLinearMap
      have hℓ0_ne : ℓ0 ≠ 0 := by
        intro h0
        have := LinearMap.congr_fun h0 (T0 (Pi.single 1 1))
        simp [ℓ0] at this
      have hv0_ker : v0 ∈ LinearMap.ker ℓ0 := by
        show (T0.symm v0) 1 = 0
        rw [← hT0, T0.symm_apply_apply]
        simp
      obtain ⟨coords, p, hp0, hph, hmem⟩ := hHyp ℓ0 hℓ0_ne
      have hp_root : MvPolynomial.eval (coords ⟨v0, hv0_ker⟩) p = 0 := by
        have hne : (⟨v0, hv0_ker⟩ : LinearMap.ker ℓ0) ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
        exact (hmem ⟨v0, hv0_ker⟩ hne).mp hx0
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      have hdeg0 : p.totalDegree = 0 := hph.totalDegree hp0
      have hpC : p = C (MvPolynomial.constantCoeff p) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
      rw [hpC, MvPolynomial.eval_C] at hp_root
      exact hp0 (by rw [hpC, hp_root, map_zero])
  have hex_not_mem : ∃ e0 : Fin (m + 4) → ℂ, e0 ≠ 0 ∧
      ∀ he0 : e0 ≠ 0, Projectivization.mk ℂ e0 he0 ∉ Xset := by
    let ℓ0 : (Fin (m + 4) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
    have hℓ0_ne : ℓ0 ≠ 0 := by
      intro h0; have := LinearMap.congr_fun h0 (Pi.single 0 1); simp [ℓ0] at this
    obtain ⟨coords, p, hp0, hph, hmem⟩ := hHyp ℓ0 hℓ0_ne
    obtain ⟨u, hu⟩ := exists_eval_ne_zero hp0
    let w : LinearMap.ker ℓ0 := coords.symm u
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hu
      have : u = 0 := by
        have := congrArg coords h0
        simpa [w] using this
      rw [this]
      exact eval_zero_of_isHomogeneous hph hk_pos
    refine ⟨w.1, fun h0 => hw_ne (Subtype.ext h0), fun he0 hin => ?_⟩
    have h0 := (hmem w hw_ne).mp hin
    rw [show coords w = u by simp [w]] at h0
    exact hu h0
  obtain ⟨e0, he0, he0_not⟩ := hex_not_mem
  obtain ⟨T1, hT1⟩ := exists_linearEquiv_single_zero (r := m + 3) he0
  let Y1 : Set (OMA.S_mo_413598.ComplexProjectiveSpace (m + 3)) :=
    (Projectivization.map T1.toLinearMap T1.injective) ⁻¹' Xset
  have hHyp1 : HasDegreeHyperplaneSections k Y1 := hasDegreeHyperplaneSections_preimage hHyp T1
  have he0_Y1 : ∀ h : (Pi.single 0 (1 : ℂ) : Fin (m + 4) → ℂ) ≠ 0,
      Projectivization.mk ℂ (Pi.single 0 1) h ∉ Y1 := by
    intro h hin
    change Projectivization.mk ℂ (T1 (Pi.single 0 1)) _ ∈ Xset at hin
    exact he0_not he0 (by simpa [hT1] using hin)
  -- Helper: for any w ≠ 0 in Fin (m+3) → ℂ, fiber S1(w) = {z0 | [Fin.cons z0 w] ∈ Y1}
  have hfiber_fin : ∀ (Y : Set (OMA.S_mo_413598.ComplexProjectiveSpace (m + 3))),
      HasDegreeHyperplaneSections k Y →
      (∀ h : (Pi.single 0 (1 : ℂ) : Fin (m + 4) → ℂ) ≠ 0,
        Projectivization.mk ℂ (Pi.single 0 1) h ∉ Y) →
      ∀ (w : Fin (m + 3) → ℂ) (hw : w ≠ 0),
        ∃ S : Finset ℂ, 1 ≤ S.card ∧ S.card ≤ k ∧
          ∀ z0 : ℂ, z0 ∈ S ↔
            Projectivization.mk ℂ (Fin.cons z0 w) (fun h => hw (by
              ext i; have := congrFun h i.succ; simpa using this)) ∈ Y := by
    intro Y hHY he0Y w hw
    obtain ⟨ι, hι, _, hw_mem⟩ := exists_hyperplane_through_e0_and w
    obtain ⟨u, hu⟩ := hw_mem
    obtain ⟨p, hp0, hph, hp_mem⟩ := slice_poly_of_hyperplane hHY ι hι
    have hp_e0 : MvPolynomial.eval (Pi.single 0 1) p ≠ 0 := by
      intro h0
      have hne : (Pi.single 0 (1 : ℂ) : Fin (m + 4) → ℂ) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      have hcons : Fin.cons (α := fun _ => ℂ) (1 : ℂ) (ι 0) = Pi.single 0 1 := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [map_zero]
      have hin := (hp_mem 1 0 (by rw [hcons]; exact hne)).mpr (by
        have hcons2 : Fin.cons (α := fun _ => ℂ) (1 : ℂ) (0 : Fin (m + 2) → ℂ) = Pi.single 0 1 := by
          ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
        rw [hcons2]; exact h0)
      exact he0Y hne (by simpa only [hcons] using hin)
    let c0 : ℂ := MvPolynomial.eval (Pi.single 0 1) p
    let p' : MvPolynomial (Fin (m + 3)) ℂ := C c0⁻¹ * p
    have hp'h : p'.IsHomogeneous k := by simpa [p'] using (MvPolynomial.isHomogeneous_C _ c0⁻¹).mul hph
    have hp'norm : MvPolynomial.eval (Pi.single 0 1) p' = 1 := by
      simp [p', c0, inv_mul_cancel₀ hp_e0]
    obtain ⟨hsm, hsdeg⟩ := qSlice_monic_and_natDegree hp'h hp'norm u
    let S : Finset ℂ := (qSlice p' u).roots.toFinset
    have hS_iff : ∀ z0 : ℂ, z0 ∈ S ↔
        Projectivization.mk ℂ (Fin.cons (α := fun _ => ℂ) z0 w) (fun h => hw (by
          ext i; have := congrFun h i.succ; simpa using this)) ∈ Y := by
      intro z0
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsm.ne_zero, Polynomial.IsRoot, eval_qSlice]
      have hne : Fin.cons (α := fun _ => ℂ) z0 (ι u) ≠ 0 := fun h => hw (by
        ext i; have := congrFun h i.succ; simpa [hu] using this)
      have h1 := hp_mem z0 u hne
      have hp'0 : MvPolynomial.eval (Fin.cons z0 u) p' = 0 ↔ MvPolynomial.eval (Fin.cons z0 u) p = 0 := by
        simp [p', c0, hp_e0]
      rw [hp'0, ← h1]
      simp [hu]
    have hS_pos : 1 ≤ S.card := by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (qSlice p' u) (by
        rw [Polynomial.degree_eq_natDegree hsm.ne_zero, hsdeg]
        exact_mod_cast (by omega : k ≠ 0))
      have hrm : r ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsm.ne_zero).mpr hr)
      exact Finset.card_pos.mpr ⟨r, hrm⟩
    have hS_le : S.card ≤ k := by
      calc S.card ≤ (qSlice p' u).roots.card := Multiset.toFinset_card_le _
        _ ≤ (qSlice p' u).natDegree := Polynomial.card_roots' _
        _ = k := hsdeg
    exact ⟨S, hS_pos, hS_le, hS_iff⟩
  -- Step 2: Pick v0 maximizing |S1(w)|, and apply a second coordinate change keeping z0 fixed!
  let cardSet : Set ℕ := {c : ℕ | ∃ (w : Fin (m + 3) → ℂ) (hw : w ≠ 0),
    ∃ S : Finset ℂ, S.card = c ∧ ∀ z0 : ℂ, z0 ∈ S ↔
      Projectivization.mk ℂ (Fin.cons z0 w) (fun h => hw (by
        ext i; have := congrFun h i.succ; simpa using this)) ∈ Y1}
  have hcard_ne : cardSet.Nonempty := by
    have hne : (Pi.single 0 (1 : ℂ) : Fin (m + 3) → ℂ) ≠ 0 := fun h => by
      have := congrFun h 0; simp at this
    obtain ⟨S, _, _, hS⟩ := hfiber_fin Y1 hHyp1 he0_Y1 (Pi.single 0 1) hne
    exact ⟨S.card, Pi.single 0 1, hne, S, rfl, hS⟩
  have hcard_bdd : BddAbove cardSet := by
    refine ⟨k, ?_⟩
    rintro c ⟨w, hw, S, rfl, hS⟩
    obtain ⟨S', _, hS'le, hS'⟩ := hfiber_fin Y1 hHyp1 he0_Y1 w hw
    have hSeq : S = S' := Finset.ext fun z0 => (hS z0).trans (hS' z0).symm
    rw [hSeq]; exact hS'le
  let d : ℕ := sSup cardSet
  have hd_mem : d ∈ cardSet := Nat.sSup_mem hcard_ne hcard_bdd
  obtain ⟨v0, hv0, S0, hS0_card, hS0_iff⟩ := hd_mem
  have hd_le_k : d ≤ k := by
    obtain ⟨S', _, hS'le, hS'⟩ := hfiber_fin Y1 hHyp1 he0_Y1 v0 hv0
    have hSeq : S0 = S' := Finset.ext fun z0 => (hS0_iff z0).trans (hS' z0).symm
    rw [← hS0_card, hSeq]; exact hS'le
  have hd_pos : 1 ≤ d := by
    obtain ⟨S', hS'pos, _, hS'⟩ := hfiber_fin Y1 hHyp1 he0_Y1 v0 hv0
    have hSeq : S0 = S' := Finset.ext fun z0 => (hS0_iff z0).trans (hS' z0).symm
    rw [← hS0_card, hSeq]; exact hS'pos
  -- Change coordinates in the last m+3 variables so v0 becomes Pi.single 0 1
  obtain ⟨T2w, hT2w⟩ := exists_linearEquiv_single_zero (r := m + 2) hv0
  let T2 : (Fin (m + 4) → ℂ) ≃ₗ[ℂ] (Fin (m + 4) → ℂ) :=
    { toFun := fun v => Fin.cons (α := fun _ => ℂ) (v 0) (T2w (Fin.tail v))
      invFun := fun v => Fin.cons (α := fun _ => ℂ) (v 0) (T2w.symm (Fin.tail v))
      left_inv := fun v => by
        ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.tail]
      right_inv := fun v => by
        ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.tail]
      map_add' := fun u v => by
        have hta : Fin.tail (u + v) = Fin.tail u + Fin.tail v := rfl
        ext j; refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [hta, map_add]
      map_smul' := fun c v => by
        have hts : Fin.tail (c • v) = c • Fin.tail v := rfl
        ext j; refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [hts, map_smul] }
  let Y : Set (OMA.S_mo_413598.ComplexProjectiveSpace (m + 3)) :=
    (Projectivization.map T2.toLinearMap T2.injective) ⁻¹' Y1
  have hHypY : HasDegreeHyperplaneSections k Y := hasDegreeHyperplaneSections_preimage hHyp1 T2
  have he0Y : ∀ h : (Pi.single 0 (1 : ℂ) : Fin (m + 4) → ℂ) ≠ 0,
      Projectivization.mk ℂ (Pi.single 0 1) h ∉ Y := by
    intro h hin
    have hT2e0 : T2 (Pi.single 0 1) = Pi.single 0 1 := by
      have ht0 : Fin.tail (Pi.single 0 (1 : ℂ) : Fin (m + 4) → ℂ) = 0 := by
        ext i; simp [Fin.tail]
      ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [T2, ht0]
    change Projectivization.mk ℂ (T2 (Pi.single 0 1)) _ ∈ Y1 at hin
    exact he0_Y1 h (by simpa [hT2e0] using hin)
  -- Fiber function S_Y(w) for w ≠ 0
  let SY (w : Fin (m + 3) → ℂ) (hw : w ≠ 0) : Finset ℂ :=
    Classical.choose (hfiber_fin Y hHypY he0Y w hw)
  have hSY_spec : ∀ (w : Fin (m + 3) → ℂ) (hw : w ≠ 0),
      1 ≤ (SY w hw).card ∧ (SY w hw).card ≤ d ∧
      ∀ z0 : ℂ, z0 ∈ SY w hw ↔
        Projectivization.mk ℂ (Fin.cons z0 w) (fun h => hw (by
          ext i; have := congrFun h i.succ; simpa using this)) ∈ Y := by
    intro w hw
    have hsp := Classical.choose_spec (hfiber_fin Y hHypY he0Y w hw)
    refine ⟨hsp.1, ?_, hsp.2.2⟩
    have hTw_ne : T2w w ≠ 0 := fun h0 => hw (T2w.injective (by simpa using h0))
    have hmem_cs : (SY w hw).card ∈ cardSet := by
      refine ⟨T2w w, hTw_ne, SY w hw, rfl, fun z0 => ?_⟩
      rw [hsp.2.2 z0]
      have hcons : T2 (Fin.cons z0 w) = Fin.cons z0 (T2w w) := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [T2]
      change Projectivization.mk ℂ (T2 (Fin.cons z0 w)) _ ∈ Y1 ↔ _
      simp [hcons]
    exact le_csSup hcard_bdd hmem_cs
  have hv0Y_ne : (Pi.single 0 (1 : ℂ) : Fin (m + 3) → ℂ) ≠ 0 := fun h => by
    have := congrFun h 0; simp at this
  have hSY_v0 : (SY (Pi.single 0 1) hv0Y_ne).card = d := by
    have hSeq : SY (Pi.single 0 1) hv0Y_ne = S0 := by
      ext z0
      rw [(hSY_spec _ _).2.2 z0, hS0_iff z0]
      have hcons : T2 (Fin.cons z0 (Pi.single 0 1)) = Fin.cons z0 v0 := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [T2, hT2w]
      change Projectivization.mk ℂ (T2 (Fin.cons z0 (Pi.single 0 1))) _ ∈ Y1 ↔ _
      simp [hcons]
    rw [hSeq, hS0_card]
  -- Scale invariance of IsMaxFiber: multiplying w ≠ 0 by c ≠ 0 preserves |SY(w)|
  let IsMaxFiber (w : Fin (m + 3) → ℂ) : Prop :=
    ∃ hw : w ≠ 0, (SY w hw).card = d
  have hIsMaxFiber_smul : ∀ {w : Fin (m + 3) → ℂ} {c : ℂ}, c ≠ 0 →
      IsMaxFiber (c • w) → IsMaxFiber w := by
    intro w c hc ⟨hcw, hcard⟩
    have hw : w ≠ 0 := fun h0 => hcw (by simp [h0])
    refine ⟨hw, ?_⟩
    have hbij : SY (c • w) hcw = (SY w hw).image (fun z => c * z) := by
      ext z
      rw [Finset.mem_image, (hSY_spec (c • w) hcw).2.2 z]
      constructor
      · intro hin
        refine ⟨c⁻¹ * z, ?_, mul_inv_cancel_left₀ hc z⟩
        rw [(hSY_spec w hw).2.2]
        have hsm : c • Fin.cons (α := fun _ => ℂ) (c⁻¹ * z) w = Fin.cons (α := fun _ => ℂ) z (c • w) := by
          ext j; refine Fin.cases ?_ (fun i => ?_) j
          · simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc]
          · simp [Pi.smul_apply, smul_eq_mul]
        have hmk : Projectivization.mk ℂ (Fin.cons (α := fun _ => ℂ) (c⁻¹ * z) w) (fun h => hw (by
              ext i; have := congrFun h i.succ; simpa using this)) =
            Projectivization.mk ℂ (Fin.cons (α := fun _ => ℂ) z (c • w)) (fun h => hcw (by
              ext i; have := congrFun h i.succ; simpa using this)) := by
          symm
          rw [Projectivization.mk_eq_mk_iff]
          exact ⟨Units.mk0 c hc, by simpa using hsm⟩
        rwa [hmk]
      · rintro ⟨z0, hz0, rfl⟩
        have hin := ((hSY_spec w hw).2.2 z0).mp hz0
        have hsm : c • Fin.cons (α := fun _ => ℂ) z0 w = Fin.cons (α := fun _ => ℂ) (c * z0) (c • w) := by
          ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [Pi.smul_apply, smul_eq_mul]
        have hmk : Projectivization.mk ℂ (Fin.cons (α := fun _ => ℂ) (c * z0) (c • w)) (fun h => hcw (by
              ext i; have := congrFun h i.succ; simpa using this)) =
            Projectivization.mk ℂ (Fin.cons (α := fun _ => ℂ) z0 w) (fun h => hw (by
              ext i; have := congrFun h i.succ; simpa using this)) := by
          rw [Projectivization.mk_eq_mk_iff]
          exact ⟨Units.mk0 c hc, by simpa using hsm⟩
        rwa [hmk]
    rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hc)] at hcard
    exact hcard
  have hslice_unique : ∀ (ι : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 3) → ℂ)),
      Function.Injective ι → (∃ u0 : Fin (m + 2) → ℂ, IsMaxFiber (ι u0)) →
      ∃ (q : MvPolynomial (Fin (m + 3)) ℂ) (R : MvPolynomial (Fin (m + 2)) ℂ)
        (R1 : MvPolynomial (Fin (m + 1)) ℂ),
        q ≠ 0 ∧ Squarefree q ∧ q.IsHomogeneous d ∧
        MvPolynomial.eval (Pi.single 0 1) q = 1 ∧
        R ≠ 0 ∧ R1 ≠ 0 ∧
        (∀ (z0 : ℂ) (u : Fin (m + 2) → ℂ) (hzu : Fin.cons (α := fun _ => ℂ) z0 (ι u) ≠ 0),
          Projectivization.mk ℂ (Fin.cons (α := fun _ => ℂ) z0 (ι u)) hzu ∈ Y ↔
            MvPolynomial.eval (Fin.cons (α := fun _ => ℂ) z0 u) q = 0) ∧
        (∀ u : Fin (m + 2) → ℂ, MvPolynomial.eval u R ≠ 0 → u ≠ 0 → IsMaxFiber (ι u)) ∧
        (∀ y : Fin (m + 1) → ℂ, MvPolynomial.eval y R1 ≠ 0 → IsMaxFiber (ι (Fin.cons (α := fun _ => ℂ) 1 y))) ∧
        (∀ (u : Fin (m + 2) → ℂ) (hu : ι u ≠ 0), (SY (ι u) hu).card = d →
          qSlice q u = rootProd (SY (ι u) hu)) := by
    intro ι hι ⟨u0, hu0_ne, hu0_card⟩
    obtain ⟨p, hp0, hph, hp_mem⟩ := slice_poly_of_hyperplane hHypY ι hι
    have hp_e0 : MvPolynomial.eval (Pi.single 0 1) p ≠ 0 := by
      intro h0
      have hne : (Pi.single 0 (1 : ℂ) : Fin (m + 4) → ℂ) ≠ 0 := fun h => by
        have := congrFun h 0; simp at this
      have hcons : Fin.cons (α := fun _ => ℂ) (1 : ℂ) (ι 0) = Pi.single 0 1 := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [map_zero]
      have hcons2 : Fin.cons (α := fun _ => ℂ) (1 : ℂ) (0 : Fin (m + 2) → ℂ) = Pi.single 0 1 := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
      have hin := (hp_mem 1 0 (by rw [hcons]; exact hne)).mpr (by rw [hcons2]; exact h0)
      exact he0Y hne (by simpa only [hcons] using hin)
    obtain ⟨q, dq, hq0, hqsq, hqh, _, hqnorm, hqsame⟩ :=
      exists_squarefree_same_zeroLocus hp0 hph (Pi.single 0 1) hp_e0
    have hq_mem : ∀ (z0 : ℂ) (u : Fin (m + 2) → ℂ) (hzu : Fin.cons (α := fun _ => ℂ) z0 (ι u) ≠ 0),
        Projectivization.mk ℂ (Fin.cons (α := fun _ => ℂ) z0 (ι u)) hzu ∈ Y ↔
          MvPolynomial.eval (Fin.cons (α := fun _ => ℂ) z0 u) q = 0 := fun z0 u hzu =>
      (hp_mem z0 u hzu).trans (hqsame _).symm
    obtain ⟨R, hR0, hR_spec⟩ := exists_nonzero_disc_locus hqsq hqh hqnorm
    have hd_le_dq : d ≤ dq := by
      obtain ⟨hsm, hsdeg⟩ := qSlice_monic_and_natDegree hqh hqnorm u0
      have hsub : SY (ι u0) hu0_ne ⊆ (qSlice q u0).roots.toFinset := by
        intro z0 hz0
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsm.ne_zero, Polynomial.IsRoot, eval_qSlice]
        have hzu : Fin.cons (α := fun _ => ℂ) z0 (ι u0) ≠ 0 := fun h => hu0_ne (by
          ext i; have := congrFun h i.succ; simpa using this)
        exact (hq_mem z0 u0 hzu).mp (((hSY_spec (ι u0) hu0_ne).2.2 z0).mp hz0)
      calc d = (SY (ι u0) hu0_ne).card := hu0_card.symm
        _ ≤ (qSlice q u0).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (qSlice q u0).roots.card := Multiset.toFinset_card_le _
        _ ≤ (qSlice q u0).natDegree := Polynomial.card_roots' _
        _ = dq := hsdeg
    have hdq_le_d : dq ≤ d := by
      have hXR : (X 0 : MvPolynomial (Fin (m + 2)) ℂ) * R ≠ 0 :=
        mul_ne_zero (MvPolynomial.X_ne_zero 0) hR0
      obtain ⟨u1, hu1⟩ := exists_eval_ne_zero hXR
      rw [map_mul, MvPolynomial.eval_X] at hu1
      have hu1_0 : u1 0 ≠ 0 := left_ne_zero_of_mul hu1
      have hu1_R : MvPolynomial.eval u1 R ≠ 0 := right_ne_zero_of_mul hu1
      have hu1_ne : ι u1 ≠ 0 := fun h0 => hu1_0 (by
        have : u1 = 0 := hι (by simpa using h0)
        simp [this])
      obtain ⟨hnodup, hcard⟩ := hR_spec u1 hu1_R
      obtain ⟨hsm, _⟩ := qSlice_monic_and_natDegree hqh hqnorm u1
      have hsub : (qSlice q u1).roots.toFinset ⊆ SY (ι u1) hu1_ne := by
        intro z0 hz0
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsm.ne_zero, Polynomial.IsRoot, eval_qSlice] at hz0
        have hzu : Fin.cons (α := fun _ => ℂ) z0 (ι u1) ≠ 0 := fun h => hu1_ne (by
          ext i; have := congrFun h i.succ; simpa using this)
        exact ((hSY_spec (ι u1) hu1_ne).2.2 z0).mpr ((hq_mem z0 u1 hzu).mpr hz0)
      calc dq = (qSlice q u1).roots.card := hcard.symm
        _ = (qSlice q u1).roots.toFinset.card := (Multiset.toFinset_card_of_nodup hnodup).symm
        _ ≤ (SY (ι u1) hu1_ne).card := Finset.card_le_card hsub
        _ ≤ d := (hSY_spec (ι u1) hu1_ne).2.1
    have hdq : dq = d := le_antisymm hdq_le_d hd_le_dq
    subst hdq
    have hR_max : ∀ u : Fin (m + 2) → ℂ, MvPolynomial.eval u R ≠ 0 → u ≠ 0 → IsMaxFiber (ι u) := by
      intro u huR hu0
      have hιu : ι u ≠ 0 := fun h0 => hu0 (hι (by simpa using h0))
      refine ⟨hιu, ?_⟩
      obtain ⟨hnodup, hcard⟩ := hR_spec u huR
      obtain ⟨hsm, _⟩ := qSlice_monic_and_natDegree hqh hqnorm u
      have hsub : (qSlice q u).roots.toFinset ⊆ SY (ι u) hιu := by
        intro z0 hz0
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsm.ne_zero, Polynomial.IsRoot, eval_qSlice] at hz0
        have hzu : Fin.cons (α := fun _ => ℂ) z0 (ι u) ≠ 0 := fun h => hιu (by
          ext i; have := congrFun h i.succ; simpa using this)
        exact ((hSY_spec (ι u) hιu).2.2 z0).mpr ((hq_mem z0 u hzu).mpr hz0)
      apply le_antisymm (hSY_spec (ι u) hιu).2.1
      calc d = (qSlice q u).roots.card := hcard.symm
        _ = (qSlice q u).roots.toFinset.card := (Multiset.toFinset_card_of_nodup hnodup).symm
        _ ≤ (SY (ι u) hιu).card := Finset.card_le_card hsub
    -- Build affine disc polynomial R1(y) = R(c, c • y) with c ≠ 0
    have hfinR := finite_zero_slice_first hR0
    have hex_c : ∃ c : ℂ, c ≠ 0 ∧ ∃ y : Fin (m + 1) → ℂ, MvPolynomial.eval (Fin.cons c y) R ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : (Set.univ : Set ℂ) ⊆ {0} ∪ {a : ℂ | ∀ y : Fin (m + 1) → ℂ, MvPolynomial.eval (Fin.cons a y) R = 0} := by
        intro c _
        by_cases hc : c = 0
        · exact Or.inl hc
        · exact Or.inr (hall c hc)
      exact Set.infinite_univ (((Set.finite_singleton 0).union hfinR).subset hsub)
    obtain ⟨cR, hcR, yR, hyR⟩ := hex_c
    let R1 : MvPolynomial (Fin (m + 1)) ℂ :=
      MvPolynomial.aeval (Fin.cons (α := fun _ => MvPolynomial (Fin (m + 1)) ℂ) (C cR) (fun i : Fin (m + 1) => C cR * MvPolynomial.X i)) R
    have hR1_eval : ∀ y : Fin (m + 1) → ℂ,
        MvPolynomial.eval y R1 = MvPolynomial.eval (cR • Fin.cons (α := fun _ => ℂ) 1 y) R := by
      intro y
      let φ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
        (MvPolynomial.aeval y).comp (MvPolynomial.aeval (Fin.cons (α := fun _ => MvPolynomial (Fin (m + 1)) ℂ) (C cR) (fun i : Fin (m + 1) => C cR * MvPolynomial.X i)))
      let ψ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (cR • Fin.cons (α := fun _ => ℂ) 1 y)
      have hEq : φ = ψ := by
        apply MvPolynomial.algHom_ext
        intro j
        refine Fin.cases ?_ (fun i => ?_) j <;> simp [φ, ψ, Pi.smul_apply, smul_eq_mul]
      simpa [φ, ψ, R1] using AlgHom.congr_fun hEq R
    have hR1_ne : R1 ≠ 0 := by
      intro h0
      have h1 := hR1_eval (cR⁻¹ • yR)
      rw [h0, map_zero] at h1
      have hsm : cR • Fin.cons (α := fun _ => ℂ) (1 : ℂ) (cR⁻¹ • yR) = Fin.cons (α := fun _ => ℂ) cR yR := by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [Pi.smul_apply, smul_eq_mul]
        · intro i; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hcR]
      rw [hsm] at h1
      exact hyR h1.symm
    have hR1_max : ∀ y : Fin (m + 1) → ℂ, MvPolynomial.eval y R1 ≠ 0 → IsMaxFiber (ι (Fin.cons (α := fun _ => ℂ) 1 y)) := by
      intro y hy
      rw [hR1_eval] at hy
      have hne : cR • Fin.cons (α := fun _ => ℂ) (1 : ℂ) y ≠ 0 := fun h0 => hcR (by
        have := congrFun h0 0; simpa [Pi.smul_apply, smul_eq_mul] using this)
      have hmax := hR_max (cR • Fin.cons (α := fun _ => ℂ) 1 y) hy hne
      rw [map_smul] at hmax
      exact hIsMaxFiber_smul hcR hmax
    refine ⟨q, R, R1, hq0, hqsq, hqh, hqnorm, hR0, hR1_ne, hq_mem, hR_max, hR1_max, ?_⟩
    intro u hu hcard
    obtain ⟨hsm, hsdeg⟩ := qSlice_monic_and_natDegree hqh hqnorm u
    refine eq_rootProd_of_monic_card_roots hsm (hsdeg.trans hcard.symm) fun α hα => ?_
    rw [Polynomial.IsRoot, eval_qSlice]
    have hzu : Fin.cons (α := fun _ => ℂ) α (ι u) ≠ 0 := fun h => hu (by
      ext i; have := congrFun h i.succ; simpa using this)
    exact (hq_mem α u hzu).mp (((hSY_spec (ι u) hu).2.2 α).mp hα)
  -- Step 4: Define the three explicit hyperplane families embLast a, embOne b, embDiag lam
  let embLast (a : ℂ) : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 3) → ℂ) :=
    { toFun := fun u => Fin.snoc u (a * u 0)
      map_add' := fun u v => by
        ext j; refine Fin.lastCases ?_ ?_ j <;> simp [mul_add]
      map_smul' := fun c u => by
        ext j; refine Fin.lastCases ?_ ?_ j <;> simp [mul_left_comm] }
  have hembLast_inj : ∀ a : ℂ, Function.Injective (embLast a) := fun a u v h => by
    ext i; simpa [embLast] using congrFun h i.castSucc
  let embOne (b : ℂ) : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 3) → ℂ) :=
    { toFun := fun u => Fin.cons (u 0) (Fin.cons (b * u 0) (Fin.tail u))
      map_add' := fun u v => by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro k; refine Fin.cases ?_ ?_ k <;> simp [Fin.tail, mul_add]
      map_smul' := fun c u => by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro k; refine Fin.cases ?_ ?_ k <;> simp [Fin.tail, mul_left_comm] }
  have hembOne_inj : ∀ b : ℂ, Function.Injective (embOne b) := fun b u v h => by
    ext j
    refine Fin.cases ?_ ?_ j
    · simpa [embOne] using congrFun h 0
    · intro k; simpa [embOne, Fin.tail] using congrFun h k.succ.succ
  let embDiag (lam : ℂ) : (Fin (m + 2) → ℂ) →ₗ[ℂ] (Fin (m + 3) → ℂ) :=
    { toFun := fun u => Fin.snoc u (lam * u 1)
      map_add' := fun u v => by
        ext j; refine Fin.lastCases ?_ ?_ j <;> simp [mul_add]
      map_smul' := fun c u => by
        ext j; refine Fin.lastCases ?_ ?_ j <;> simp [mul_left_comm] }
  have hembDiag_inj : ∀ lam : ℂ, Function.Injective (embDiag lam) := fun lam u v h => by
    ext i; simpa [embDiag] using congrFun h i.castSucc
  -- Useful Fin identity: Fin.snoc (Fin.cons b yt) a = Fin.cons b (Fin.snoc yt a)
  have hsnoc_cons : ∀ (b a : ℂ) (yt : Fin m → ℂ),
      Fin.snoc (α := fun _ => ℂ) (Fin.cons (α := fun _ => ℂ) b yt) a =
        Fin.cons (α := fun _ => ℂ) b (Fin.snoc (α := fun _ => ℂ) yt a) := by
    intro b a yt
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change Fin.snoc (α := fun _ => ℂ) (Fin.cons (α := fun _ => ℂ) b yt) a (0 : Fin (m + 1)).castSucc = b
      rw [Fin.snoc_castSucc, Fin.cons_zero]
    · refine Fin.lastCases ?_ (fun i => ?_) k
      · change Fin.snoc (α := fun _ => ℂ) (Fin.cons (α := fun _ => ℂ) b yt) a (Fin.last (m + 1)) =
          Fin.snoc (α := fun _ => ℂ) yt a (Fin.last m)
        rw [Fin.snoc_last, Fin.snoc_last]
      · change Fin.snoc (α := fun _ => ℂ) (Fin.cons (α := fun _ => ℂ) b yt) a i.succ.castSucc =
          Fin.snoc (α := fun _ => ℂ) yt a i.castSucc
        rw [Fin.snoc_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
  have hembLast_eq_embOne : ∀ (a b : ℂ) (yt : Fin m → ℂ),
      embLast a (Fin.cons 1 (Fin.cons b yt)) = embOne b (Fin.cons 1 (Fin.snoc yt a)) := by
    intro a b yt
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · have h0 : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := rfl
      rw [h0]; simp [embLast, embOne]
    · have hk : embLast a (Fin.cons 1 (Fin.cons b yt)) k.succ =
          Fin.snoc (α := fun _ => ℂ) (Fin.cons (α := fun _ => ℂ) b yt) a k := by
        refine Fin.lastCases ?_ (fun i => ?_) k
        · have hl : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
          rw [hl]; simp [embLast]
        · have hs : i.castSucc.succ = i.succ.castSucc := rfl
          simp only [embLast, LinearMap.coe_mk, AddHom.coe_mk, hs, Fin.snoc_castSucc, Fin.cons_succ]
      rw [hk, hsnoc_cons]
      refine Fin.cases ?_ (fun i => ?_) k
      · simp [embOne]
      · simp [embOne]
  have hembDiag_eq_embOne : ∀ (lam b : ℂ) (yt : Fin m → ℂ),
      embDiag lam (Fin.cons 1 (Fin.cons b yt)) = embOne b (Fin.cons 1 (Fin.snoc yt (lam * b))) := by
    intro lam b yt
    have h1 : embDiag lam (Fin.cons 1 (Fin.cons b yt)) =
        embLast (lam * b) (Fin.cons 1 (Fin.cons b yt)) := by
      ext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [embDiag, embLast]
    rw [h1, hembLast_eq_embOne]
  -- Step 5: Pick d+1 good nodes a : Fin (d+1) → ℂ using embOne 0 ({z₂ = 0})
  have hembOne0_v0 : embOne 0 (Pi.single 0 1) = Pi.single 0 1 := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [embOne]
    · refine Fin.cases ?_ (fun i => ?_) k <;> simp [embOne, Fin.tail]
  obtain ⟨qStar, RStar, R1Star, _, _, hqStar_hom, hqStar_norm, _, hR1Star_ne, hqStar_mem, _, hR1Star_max, hqStar_root⟩ :=
    hslice_unique (embOne 0) (hembOne_inj 0) ⟨Pi.single 0 1, by rw [hembOne0_v0]; exact ⟨hv0Y_ne, hSY_v0⟩⟩
  let Bn : Set ℂ := {a : ℂ | ∀ yt : Fin m → ℂ, MvPolynomial.eval (Fin.snoc yt a) R1Star = 0}
  have hBn_fin : Bn.Finite := finite_zero_slice_last hR1Star_ne
  -- Choose injective a : Fin (d + 1) → ℂ avoiding Bn
  have hex_nodes : ∃ a : Fin (d + 1) → ℂ, Function.Injective a ∧ ∀ r, a r ∉ Bn := by
    have haux : ∀ s : ℕ, ∃ a : Fin s → ℂ, Function.Injective a ∧ ∀ r, a r ∉ Bn := by
      intro s
      induction s with
      | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
      | succ s ih =>
        obtain ⟨a, hainj, haBn⟩ := ih
        have hfin : (Bn ∪ Set.range a).Finite := hBn_fin.union (Set.finite_range a)
        have hne : (Bn ∪ Set.range a)ᶜ.Nonempty := by
          by_contra hmt
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hmt
          exact Set.infinite_univ (hmt ▸ hfin)
        obtain ⟨c, hc⟩ := hne
        rw [Set.mem_compl_iff, Set.mem_union, not_or] at hc
        refine ⟨Fin.cons c a, ?_, ?_⟩
        · intro i j hij
          refine Fin.cases (fun h => ?_) (fun i' h => ?_) i hij
          · refine Fin.cases (fun _ => rfl) (fun j' h' => (hc.2 ⟨j', h'.symm⟩).elim) j h
          · refine Fin.cases (fun h' => (hc.2 ⟨i', h'⟩).elim) (fun j' h' => congrArg Fin.succ (hainj h')) j h
        · intro r; refine Fin.cases hc.1 haBn r
    exact haux (d + 1)
  obtain ⟨a, ha_inj, ha_good⟩ := hex_nodes
  -- For each r : Fin (d+1), embLast (a r) meets U!
  have hembLast_meets : ∀ r : Fin (d + 1), ∃ u0 : Fin (m + 2) → ℂ, IsMaxFiber (embLast (a r) u0) := by
    intro r
    have hnot : ¬ ∀ yt : Fin m → ℂ, MvPolynomial.eval (Fin.snoc yt (a r)) R1Star = 0 := ha_good r
    push Not at hnot
    obtain ⟨yt, hyt⟩ := hnot
    refine ⟨Fin.cons 1 (Fin.cons 0 yt), ?_⟩
    rw [hembLast_eq_embOne]
    exact hR1Star_max (Fin.snoc yt (a r)) hyt
  let qH (r : Fin (d + 1)) : MvPolynomial (Fin (m + 3)) ℂ :=
    Classical.choose (hslice_unique (embLast (a r)) (hembLast_inj (a r)) (hembLast_meets r))
  have hqH_ex (r : Fin (d + 1)) :=
    Classical.choose_spec (hslice_unique (embLast (a r)) (hembLast_inj (a r)) (hembLast_meets r))
  let RH1 (r : Fin (d + 1)) : MvPolynomial (Fin (m + 1)) ℂ :=
    Classical.choose (Classical.choose_spec (hqH_ex r))
  have hRH1_spec (r : Fin (d + 1)) :=
    Classical.choose_spec (Classical.choose_spec (hqH_ex r))
  -- Affine coefficients Pr r i : MvPolynomial (Fin (m + 1)) ℂ
  let Pr (r : Fin (d + 1)) (i : ℕ) : MvPolynomial (Fin (m + 1)) ℂ :=
    MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin (m + 1)) ℂ) X) ((qPoly (qH r)).coeff i)
  have hPr_eval : ∀ r i (y' : Fin (m + 1) → ℂ),
      MvPolynomial.eval y' (Pr r i) = MvPolynomial.eval (Fin.cons (α := fun _ => ℂ) 1 y') ((qPoly (qH r)).coeff i) := by
    intro r i y'
    let φ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
      (MvPolynomial.aeval y').comp (MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin (m + 1)) ℂ) X))
    let ψ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (Fin.cons (α := fun _ => ℂ) 1 y')
    have hEq : φ = ψ := by
      apply MvPolynomial.algHom_ext
      intro j; refine Fin.cases ?_ ?_ j <;> simp [φ, ψ]
    simpa [φ, ψ, Pr] using AlgHom.congr_fun hEq ((qPoly (qH r)).coeff i)
  -- Lagrange interpolated global affine coefficient polynomials P i : MvPolynomial (Fin (m + 2)) ℂ
  let P (i : ℕ) : MvPolynomial (Fin (m + 2)) ℂ :=
    ∑ r : Fin (d + 1),
      MvPolynomial.rename Fin.castSucc (Pr r i) *
        Polynomial.aeval (X (Fin.last (m + 1)) : MvPolynomial (Fin (m + 2)) ℂ)
          (Lagrange.basis Finset.univ a r)
  have hP_eval : ∀ (i : ℕ) (y' : Fin (m + 1) → ℂ) (t : ℂ),
      MvPolynomial.eval (Fin.snoc y' t) (P i) =
        (Lagrange.interpolate Finset.univ a (fun r => MvPolynomial.eval y' (Pr r i))).eval t := by
    intro i y' t
    simp only [P, map_sum, map_mul, MvPolynomial.eval_rename, Lagrange.interpolate_apply,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : (Fin.snoc y' t) ∘ Fin.castSucc = y' := by ext j; simp
    have h2 : MvPolynomial.eval (Fin.snoc y' t)
        (Polynomial.aeval (X (Fin.last (m + 1)) : MvPolynomial (Fin (m + 2)) ℂ)
          (Lagrange.basis Finset.univ a r)) =
        (Lagrange.basis Finset.univ a r).eval t := by
      let evA : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (Fin.snoc y' t)
      have hc : (evA.comp (Polynomial.aeval (X (Fin.last (m + 1)) : MvPolynomial (Fin (m + 2)) ℂ))) =
          Polynomial.aeval t := by
        apply Polynomial.algHom_ext
        simp [evA]
      have := AlgHom.congr_fun hc (Lagrange.basis Finset.univ a r)
      simpa [evA] using this
    rw [h1, h2]
  -- Step 6: Show P i agrees with qK b on embOne b for all b outside a finite set B2
  have hembLast0_v0 : embLast 0 (Pi.single 0 1) = Pi.single 0 1 := by
    ext j; refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [embLast]
    · simp [embLast, Pi.single_apply, Fin.castSucc_eq_zero_iff]
  obtain ⟨_, _, R1Last0, _, _, _, _, _, hR1Last0_ne, _, _, hR1Last0_max, _⟩ :=
    hslice_unique (embLast 0) (hembLast_inj 0) ⟨Pi.single 0 1, by rw [hembLast0_v0]; exact ⟨hv0Y_ne, hSY_v0⟩⟩
  let B2_0 : Set ℂ := {b : ℂ | ∀ yt : Fin m → ℂ, MvPolynomial.eval (Fin.cons b yt) R1Last0 = 0}
  have hB2_0_fin : B2_0.Finite := finite_zero_slice_first hR1Last0_ne
  let B2_r (r : Fin (d + 1)) : Set ℂ :=
    {b : ℂ | ∀ yt : Fin m → ℂ, MvPolynomial.eval (Fin.cons b yt) (RH1 r) = 0}
  have hB2_r_fin : ∀ r : Fin (d + 1), (B2_r r).Finite := fun r =>
    finite_zero_slice_first (hRH1_spec r).2.2.2.2.2.1
  let B2 : Set ℂ := B2_0 ∪ ⋃ r : Fin (d + 1), B2_r r
  have hB2_fin : B2.Finite := hB2_0_fin.union (Set.finite_iUnion hB2_r_fin)
  have hembOne_meets : ∀ b : ℂ, b ∉ B2 → ∃ u0 : Fin (m + 2) → ℂ, IsMaxFiber (embOne b u0) := by
    intro b hb
    have hb0 : ¬ ∀ yt : Fin m → ℂ, MvPolynomial.eval (Fin.cons b yt) R1Last0 = 0 := fun h => hb (Or.inl h)
    push Not at hb0
    obtain ⟨yt, hyt⟩ := hb0
    refine ⟨Fin.cons 1 (Fin.snoc yt 0), ?_⟩
    rw [← hembLast_eq_embOne]
    exact hR1Last0_max (Fin.cons b yt) hyt
  -- Helper: given any homogeneous degree-D polynomial g on Fin (m + 2),
  -- t ↦ eval (Fin.cons 1 (Fin.snoc yt t)) g is a polynomial in t of natDegree ≤ D
  have hslice_last_poly : ∀ {D : ℕ} (g : MvPolynomial (Fin (m + 2)) ℂ), g.IsHomogeneous D →
      ∀ yt : Fin m → ℂ, ∃ f : Polynomial ℂ, f.natDegree ≤ D ∧
        ∀ t : ℂ, f.eval t = MvPolynomial.eval (Fin.cons 1 (Fin.snoc yt t)) g := by
    intro D g hgh yt
    let vals : Fin (m + 2) → Polynomial ℂ :=
      Fin.cons (1 : Polynomial ℂ) (Fin.snoc (fun i : Fin m => Polynomial.C (yt i)) Polynomial.X)
    let f : Polynomial ℂ := MvPolynomial.aeval vals g
    refine ⟨f, ?_, ?_⟩
    · have hf_eq : f = ∑ s ∈ g.support, Polynomial.C (MvPolynomial.coeff s g) *
          (s.prod fun j a => vals j ^ a) := by
        dsimp only [f]
        conv_lhs => rw [g.as_sum]
        simp only [map_sum, MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
          Polynomial.algebraMap_eq, map_finsuppProd]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        refine Finsupp.prod_congr fun j _ => ?_
        rw [map_pow, MvPolynomial.aeval_X]
      rw [hf_eq]
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le D, fun s hs => ?_⟩
      have hdeg_s : ∑ j : Fin (m + 2), s j = D := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hgh (MvPolynomial.mem_support_iff.mp hs)
      have hval_deg : ∀ j : Fin (m + 2), (vals j).natDegree ≤ 1 := by
        intro j
        refine Fin.cases ?_ ?_ j
        · simp [vals]
        · intro k; refine Fin.lastCases ?_ ?_ k <;> simp [vals]
      calc (Polynomial.C (MvPolynomial.coeff s g) * s.prod fun j a => vals j ^ a).natDegree
          ≤ (Polynomial.C (MvPolynomial.coeff s g)).natDegree +
              (s.prod fun j a => vals j ^ a).natDegree := Polynomial.natDegree_mul_le
        _ = (s.prod fun j a => vals j ^ a).natDegree := by simp
        _ ≤ ∑ j : Fin (m + 2), (vals j ^ s j).natDegree := by
            rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            exact Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ j : Fin (m + 2), s j * (vals j).natDegree :=
            Finset.sum_le_sum fun j _ => Polynomial.natDegree_pow_le
        _ ≤ ∑ j : Fin (m + 2), s j := Finset.sum_le_sum fun j _ => by
            have := hval_deg j; nlinarith
        _ = D := hdeg_s
    · intro t
      let φ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
        (Polynomial.aeval t).comp (MvPolynomial.aeval vals)
      let ψ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
        MvPolynomial.aeval (Fin.cons 1 (Fin.snoc yt t))
      have hEq : φ = ψ := by
        apply MvPolynomial.algHom_ext
        intro j
        refine Fin.cases ?_ ?_ j
        · simp [φ, ψ, vals]
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · simp [φ, ψ, vals]
          · intro i; simp [φ, ψ, vals]
      simpa [φ, ψ, f] using AlgHom.congr_fun hEq g
  -- On embOne b (b ∉ B2), qK b matches P i identically on the affine slice z₁ = 1!
  have hP_eq_embOne : ∀ (b : ℂ) (hb : b ∉ B2),
      ∀ (qK : MvPolynomial (Fin (m + 3)) ℂ),
        qK.IsHomogeneous d → MvPolynomial.eval (Pi.single 0 1) qK = 1 →
        (∀ (u : Fin (m + 2) → ℂ) (hu : embOne b u ≠ 0), (SY (embOne b u) hu).card = d →
          qSlice qK u = rootProd (SY (embOne b u) hu)) →
        ∀ (i : ℕ), i ≤ d → ∀ (yt : Fin m → ℂ) (t : ℂ),
          MvPolynomial.eval (Fin.snoc (Fin.cons b yt) t) (P i) =
            MvPolynomial.eval (Fin.cons 1 (Fin.snoc yt t)) ((qPoly qK).coeff i) := by
    intro b hb qK hqKh hqKnorm hqKroot i hi yt t
    -- First show agreement at every node t = a r (r : Fin (d + 1)) for all yt
    have hnodes : ∀ r : Fin (d + 1), ∀ yt' : Fin m → ℂ,
        MvPolynomial.eval (Fin.cons b yt') (Pr r i) =
          MvPolynomial.eval (Fin.cons 1 (Fin.snoc yt' (a r))) ((qPoly qK).coeff i) := by
      intro r
      -- Build two polynomials in MvPolynomial (Fin m) ℂ and cancel RH1 r(b, ·) ≠ 0
      let lhsP : MvPolynomial (Fin m) ℂ :=
        MvPolynomial.aeval (Fin.cons (C b) X) (Pr r i)
      let rhsP : MvPolynomial (Fin m) ℂ :=
        MvPolynomial.aeval (Fin.cons 1 (Fin.snoc X (C (a r)))) ((qPoly qK).coeff i)
      let discP : MvPolynomial (Fin m) ℂ :=
        MvPolynomial.aeval (Fin.cons (C b) X) (RH1 r)
      have hlhs_ev : ∀ yt' : Fin m → ℂ, MvPolynomial.eval yt' lhsP =
          MvPolynomial.eval (Fin.cons b yt') (Pr r i) := by
        intro yt'
        let φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ :=
          (MvPolynomial.aeval yt').comp (MvPolynomial.aeval (Fin.cons (C b) X))
        let ψ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (Fin.cons b yt')
        have hEq : φ = ψ := by
          apply MvPolynomial.algHom_ext; intro j; refine Fin.cases ?_ ?_ j <;> simp [φ, ψ]
        simpa [φ, ψ, lhsP] using AlgHom.congr_fun hEq (Pr r i)
      have hrhs_ev : ∀ yt' : Fin m → ℂ, MvPolynomial.eval yt' rhsP =
          MvPolynomial.eval (Fin.cons 1 (Fin.snoc yt' (a r))) ((qPoly qK).coeff i) := by
        intro yt'
        let φ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
          (MvPolynomial.aeval yt').comp (MvPolynomial.aeval (Fin.cons 1 (Fin.snoc X (C (a r)))))
        let ψ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
          MvPolynomial.aeval (Fin.cons 1 (Fin.snoc yt' (a r)))
        have hEq : φ = ψ := by
          apply MvPolynomial.algHom_ext; intro j
          refine Fin.cases ?_ ?_ j
          · simp [φ, ψ]
          · intro k; refine Fin.lastCases ?_ ?_ k <;> simp [φ, ψ]
        simpa [φ, ψ, rhsP] using AlgHom.congr_fun hEq ((qPoly qK).coeff i)
      have hdisc_ev : ∀ yt' : Fin m → ℂ, MvPolynomial.eval yt' discP =
          MvPolynomial.eval (Fin.cons b yt') (RH1 r) := by
        intro yt'
        let φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ :=
          (MvPolynomial.aeval yt').comp (MvPolynomial.aeval (Fin.cons (C b) X))
        let ψ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (Fin.cons b yt')
        have hEq : φ = ψ := by
          apply MvPolynomial.algHom_ext; intro j; refine Fin.cases ?_ ?_ j <;> simp [φ, ψ]
        simpa [φ, ψ, discP] using AlgHom.congr_fun hEq (RH1 r)
      have hdisc_ne : discP ≠ 0 := by
        intro h0
        apply hb
        refine Or.inr (Set.mem_iUnion.mpr ⟨r, fun yt' => ?_⟩)
        rw [← hdisc_ev, h0, map_zero]
      have hprod0 : (lhsP - rhsP) * discP = 0 := by
        rw [MvPolynomial.funext_iff]
        intro yt'
        rw [map_mul, map_sub, map_zero, hlhs_ev, hrhs_ev, hdisc_ev]
        by_cases h0 : MvPolynomial.eval (Fin.cons b yt') (RH1 r) = 0
        · rw [h0, mul_zero]
        · have hmax := (hRH1_spec r).2.2.2.2.2.2.2.2.1 (Fin.cons b yt') h0
          obtain ⟨hw_ne, hw_card⟩ := hmax
          have h1 := (hRH1_spec r).2.2.2.2.2.2.2.2.2 (Fin.cons 1 (Fin.cons b yt')) hw_ne hw_card
          have hw_ne2 : embOne b (Fin.cons 1 (Fin.snoc yt' (a r))) ≠ 0 := by
            rwa [← hembLast_eq_embOne]
          have hw_card2 : (SY (embOne b (Fin.cons 1 (Fin.snoc yt' (a r)))) hw_ne2).card = d := by
            have hSeq : SY (embOne b (Fin.cons 1 (Fin.snoc yt' (a r)))) hw_ne2 =
                SY (embLast (a r) (Fin.cons 1 (Fin.cons b yt'))) hw_ne := by
              ext z0
              rw [(hSY_spec _ _).2.2, (hSY_spec _ _).2.2]
              simp [hembLast_eq_embOne]
            rw [hSeq, hw_card]
          have h2 := hqKroot (Fin.cons 1 (Fin.snoc yt' (a r))) hw_ne2 hw_card2
          have hslice_eq : qSlice (qH r) (Fin.cons 1 (Fin.cons b yt')) =
              qSlice qK (Fin.cons 1 (Fin.snoc yt' (a r))) := by
            rw [h1, h2]
            congr 1
            ext z0
            rw [(hSY_spec _ _).2.2, (hSY_spec _ _).2.2]
            simp [hembLast_eq_embOne]
          have hci := congrArg (fun p : Polynomial ℂ => p.coeff i) hslice_eq
          simp only [qSlice, Polynomial.coeff_map] at hci
          rw [hPr_eval, hci, sub_self, zero_mul]
      have heqP : lhsP = rhsP := sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hdisc_ne)
      intro yt'
      rw [← hlhs_ev, ← hrhs_ev, heqP]
    -- Apply Lagrange.eq_interpolate to t ↦ eval (Fin.cons 1 (Fin.snoc yt t)) ((qPoly qK).coeff i)
    obtain ⟨f, hfdeg, hfeval⟩ := hslice_last_poly ((qPoly qK).coeff i) (qPoly_coeff_isHomogeneous hqKh i) yt
    have hdeg_lt : f.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      by_cases hf0 : f = 0
      · rw [hf0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hf0]
        exact_mod_cast (by omega : f.natDegree < d + 1)
    have hlag := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (d + 1)))) (v := a)
      (f := f) (fun _ _ _ _ h => ha_inj h) hdeg_lt
    have hvals : (fun r : Fin (d + 1) => f.eval (a r)) =
        (fun r : Fin (d + 1) => MvPolynomial.eval (Fin.cons b yt) (Pr r i)) := by
      ext r
      rw [hfeval (a r), ← hnodes r yt]
    rw [hP_eval, ← hvals, ← hlag, hfeval t]
  -- Step 7: Bound (P i).totalDegree ≤ d - i for all i ≤ d using embDiag lam
  have hP_deg : ∀ i : ℕ, i ≤ d → (P i).totalDegree ≤ d - i := by
    intro i hi
    refine totalDegree_le_of_diag_slices (r := m) (D := d - i) fun lam => ?_
    have hembDiag_v0 : embDiag lam (Pi.single 0 1) = Pi.single 0 1 := by
      ext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · have h01 : (1 : Fin (m + 2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
        simp [embDiag, h01]
      · simp [embDiag, Pi.single_apply, Fin.castSucc_eq_zero_iff]
    obtain ⟨qD, _, R1D, _, _, hqDh, hqDnorm, _, hR1D_ne, _, _, hR1D_max, hqDroot⟩ :=
      hslice_unique (embDiag lam) (hembDiag_inj lam) ⟨Pi.single 0 1, by rw [hembDiag_v0]; exact ⟨hv0Y_ne, hSY_v0⟩⟩
    let Blam : Set ℂ := B2 ∪ {b : ℂ | ∀ yt : Fin m → ℂ, MvPolynomial.eval (Fin.cons b yt) R1D = 0}
    have hBlam_fin : Blam.Finite := hB2_fin.union (finite_zero_slice_first hR1D_ne)
    let lhsD : MvPolynomial (Fin (m + 1)) ℂ :=
      MvPolynomial.aeval (Fin.snoc (fun j : Fin (m + 1) => (X j : MvPolynomial (Fin (m + 1)) ℂ))
        (C lam * X 0)) (P i)
    let rhsD : MvPolynomial (Fin (m + 1)) ℂ :=
      MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin (m + 1)) ℂ) X) ((qPoly qD).coeff i)
    have hEqD : lhsD = rhsD := by
      refine mvPoly_eq_of_cofinite_first hBlam_fin fun b hb => ?_
      have hb2 : b ∉ B2 := fun h => hb (Or.inl h)
      obtain ⟨qK, _, _, _, _, hqKh, hqKnorm, _, _, _, _, _, hqKroot⟩ :=
        hslice_unique (embOne b) (hembOne_inj b) (hembOne_meets b hb2)
      let p1 : MvPolynomial (Fin m) ℂ := MvPolynomial.aeval (Fin.cons (C b) X) lhsD
      let p2 : MvPolynomial (Fin m) ℂ := MvPolynomial.aeval (Fin.cons (C b) X) rhsD
      let dP : MvPolynomial (Fin m) ℂ := MvPolynomial.aeval (Fin.cons (C b) X) R1D
      have hp1_ev : ∀ yt : Fin m → ℂ, MvPolynomial.eval yt p1 =
          MvPolynomial.eval (Fin.snoc (Fin.cons b yt) (lam * b)) (P i) := by
        intro yt
        let φ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
          ((MvPolynomial.aeval yt).comp (MvPolynomial.aeval (Fin.cons (C b) X))).comp
            (MvPolynomial.aeval (Fin.snoc (fun j : Fin (m + 1) => (X j : MvPolynomial (Fin (m + 1)) ℂ)) (C lam * X 0)))
        let ψ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
          MvPolynomial.aeval (Fin.snoc (Fin.cons b yt) (lam * b))
        have hEq : φ = ψ := by
          apply MvPolynomial.algHom_ext; intro j
          refine Fin.lastCases ?_ (fun k => ?_) j
          · simp [φ, ψ]
          · simp only [φ, ψ, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
              Fin.snoc_castSucc]
            refine Fin.cases ?_ (fun i => ?_) k <;> simp
        simpa [φ, ψ, p1, lhsD] using AlgHom.congr_fun hEq (P i)
      have hp2_ev : ∀ yt : Fin m → ℂ, MvPolynomial.eval yt p2 =
          MvPolynomial.eval (Fin.cons 1 (Fin.cons b yt)) ((qPoly qD).coeff i) := by
        intro yt
        let φ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
          ((MvPolynomial.aeval yt).comp (MvPolynomial.aeval (Fin.cons (C b) X))).comp
            (MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin (m + 1)) ℂ) X))
        let ψ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
          MvPolynomial.aeval (Fin.cons 1 (Fin.cons b yt))
        have hEq : φ = ψ := by
          apply MvPolynomial.algHom_ext; intro j
          refine Fin.cases ?_ ?_ j
          · simp [φ, ψ]
          · intro k; refine Fin.cases ?_ ?_ k <;> simp [φ, ψ]
        simpa [φ, ψ, p2, rhsD] using AlgHom.congr_fun hEq ((qPoly qD).coeff i)
      have hdP_ev : ∀ yt : Fin m → ℂ, MvPolynomial.eval yt dP =
          MvPolynomial.eval (Fin.cons b yt) R1D := by
        intro yt
        let φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ :=
          (MvPolynomial.aeval yt).comp (MvPolynomial.aeval (Fin.cons (C b) X))
        let ψ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (Fin.cons b yt)
        have hEq : φ = ψ := by
          apply MvPolynomial.algHom_ext; intro j; refine Fin.cases ?_ ?_ j <;> simp [φ, ψ]
        simpa [φ, ψ, dP] using AlgHom.congr_fun hEq R1D
      have hdP_ne : dP ≠ 0 := by
        intro h0; apply hb; exact Or.inr fun yt => by rw [← hdP_ev, h0, map_zero]
      have hprod0 : (p1 - p2) * dP = 0 := by
        rw [MvPolynomial.funext_iff]
        intro yt
        rw [map_mul, map_sub, map_zero, hp1_ev, hp2_ev, hdP_ev]
        by_cases h0 : MvPolynomial.eval (Fin.cons b yt) R1D = 0
        · rw [h0, mul_zero]
        · obtain ⟨hw_ne, hw_card⟩ := hR1D_max (Fin.cons b yt) h0
          have h1 := hqDroot (Fin.cons 1 (Fin.cons b yt)) hw_ne hw_card
          have hw_ne2 : embOne b (Fin.cons 1 (Fin.snoc yt (lam * b))) ≠ 0 := by
            rwa [← hembDiag_eq_embOne]
          have hw_card2 : (SY (embOne b (Fin.cons 1 (Fin.snoc yt (lam * b)))) hw_ne2).card = d := by
            have hSeq : SY (embOne b (Fin.cons 1 (Fin.snoc yt (lam * b)))) hw_ne2 =
                SY (embDiag lam (Fin.cons 1 (Fin.cons b yt))) hw_ne := by
              ext z0; rw [(hSY_spec _ _).2.2, (hSY_spec _ _).2.2]; simp [hembDiag_eq_embOne]
            rw [hSeq, hw_card]
          have h2 := hqKroot (Fin.cons 1 (Fin.snoc yt (lam * b))) hw_ne2 hw_card2
          have hslice_eq : qSlice qK (Fin.cons 1 (Fin.snoc yt (lam * b))) =
              qSlice qD (Fin.cons 1 (Fin.cons b yt)) := by
            rw [h2, h1]; congr 1; ext z0
            rw [(hSY_spec _ _).2.2, (hSY_spec _ _).2.2]; simp [hembDiag_eq_embOne]
          have hci := congrArg (fun p : Polynomial ℂ => p.coeff i) hslice_eq
          simp only [qSlice, Polynomial.coeff_map] at hci
          rw [hP_eq_embOne b hb2 qK hqKh hqKnorm hqKroot i hi yt (lam * b), hci, sub_self, zero_mul]
      have hp12 : p1 = p2 := sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hdP_ne)
      intro yt
      have hev1 : MvPolynomial.eval (Fin.cons b yt) lhsD = MvPolynomial.eval yt p1 := by
        let φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ :=
          (MvPolynomial.aeval yt).comp (MvPolynomial.aeval (Fin.cons (C b) X))
        let ψ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (Fin.cons b yt)
        have hEq : φ = ψ := by
          apply MvPolynomial.algHom_ext; intro j; refine Fin.cases ?_ ?_ j <;> simp [φ, ψ]
        simpa [φ, ψ, p1] using (AlgHom.congr_fun hEq lhsD).symm
      have hev2 : MvPolynomial.eval (Fin.cons b yt) rhsD = MvPolynomial.eval yt p2 := by
        let φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ :=
          (MvPolynomial.aeval yt).comp (MvPolynomial.aeval (Fin.cons (C b) X))
        let ψ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (Fin.cons b yt)
        have hEq : φ = ψ := by
          apply MvPolynomial.algHom_ext; intro j; refine Fin.cases ?_ ?_ j <;> simp [φ, ψ]
        simpa [φ, ψ, p2] using (AlgHom.congr_fun hEq rhsD).symm
      rw [hev1, hev2, hp12]
    rw [show MvPolynomial.aeval
        (Fin.snoc (fun j : Fin (m + 1) => (X j : MvPolynomial (Fin (m + 1)) ℂ)) (C lam * X 0)) (P i) =
        lhsD from rfl, hEqD]
    -- Bound totalDegree of rhsD = aeval (Fin.cons 1 X) ((qPoly qD).coeff i) ≤ d - i
    let g := (qPoly qD).coeff i
    have hgh : g.IsHomogeneous (d - i) := qPoly_coeff_isHomogeneous hqDh i
    have hrhs_sum : rhsD = ∑ s ∈ g.support, MvPolynomial.monomial (Finsupp.tail s) (MvPolynomial.coeff s g) := by
      conv_lhs => rw [show rhsD = MvPolynomial.aeval (Fin.cons (1 : MvPolynomial (Fin (m + 1)) ℂ) X) g from rfl, g.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd,
        Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one, MvPolynomial.monomial_eq]
      congr 1
      rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) _ (fun _ _ => by rw [pow_zero, map_one])]
      rw [Finsupp.prod_of_support_subset (Finsupp.tail s) (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      rw [Fin.prod_univ_succ]
      simp [map_pow, Finsupp.tail_apply]
    rw [hrhs_sum]
    refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro s hs
    have hdeg_s : ∑ j : Fin (m + 2), s j = d - i := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hgh (MvPolynomial.mem_support_iff.mp hs)
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
    have htail_le : ((Finsupp.tail s).sum fun _ e => e) ≤ ∑ j : Fin (m + 2), s j := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      conv_rhs => rw [Fin.sum_univ_succ]
      have hts : ∑ j : Fin (m + 1), Finsupp.tail s j = ∑ j : Fin (m + 1), s j.succ :=
        Finset.sum_congr rfl fun _ _ => rfl
      rw [hts]
      exact Nat.le_add_left _ _
    exact le_trans htail_le (le_of_eq hdeg_s)
  -- Step 8: Assemble global homogeneous degree-d polynomial Q : MvPolynomial (Fin (m + 4)) ℂ
  let QPoly : Polynomial (MvPolynomial (Fin (m + 3)) ℂ) :=
    ∑ i ∈ Finset.range (d + 1),
      Polynomial.monomial i (if i = d then (1 : MvPolynomial (Fin (m + 3)) ℂ)
        else homogenize (d - i) (P i))
  let Q : MvPolynomial (Fin (m + 4)) ℂ := (MvPolynomial.finSuccEquiv ℂ (m + 3)).symm QPoly
  have hQPoly_eq : qPoly Q = QPoly := (MvPolynomial.finSuccEquiv ℂ (m + 3)).apply_symm_apply QPoly
  have hQPoly_coeff : ∀ i : ℕ, (qPoly Q).coeff i =
      if i < d then homogenize (d - i) (P i) else if i = d then 1 else 0 := by
    intro i
    rw [hQPoly_eq]
    simp only [QPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hlt : i < d
    · rw [if_pos hlt, Finset.sum_eq_single i]
      · rw [if_pos rfl, if_neg (ne_of_lt hlt)]
      · intro j _ hji; rw [if_neg hji]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [if_neg hlt]
      by_cases heq : i = d
      · rw [heq, if_pos rfl, Finset.sum_eq_single d]
        · simp
        · intro j _ hjd; rw [if_neg hjd]
        · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
      · rw [if_neg heq]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [if_neg (by omega)]
  have hQh : Q.IsHomogeneous d := by
    intro s hs
    have hs' : MvPolynomial.coeff (Finsupp.tail s) ((qPoly Q).coeff (s 0)) ≠ 0 := by
      have hcons : Finsupp.cons (s 0) (Finsupp.tail s) = s := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
      rwa [qPoly, MvPolynomial.finSuccEquiv_coeff_coeff, hcons]
    rw [hQPoly_coeff] at hs'
    have hsum_tail : ∑ j : Fin (m + 3), Finsupp.tail s j = d - s 0 := by
      by_cases hlt : s 0 < d
      · rw [if_pos hlt] at hs'
        have hhom := isHomogeneous_homogenize (hP_deg (s 0) (le_of_lt hlt)) hs'
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hhom
      · rw [if_neg hlt] at hs'
        by_cases heq : s 0 = d
        · rw [if_pos heq] at hs'
          have hhom := MvPolynomial.isHomogeneous_one (Fin (m + 3)) ℂ hs'
          have h0 : ∑ j : Fin (m + 3), Finsupp.tail s j = 0 := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hhom
          omega
        · rw [if_neg heq, MvPolynomial.coeff_zero] at hs'
          exact (hs' rfl).elim
    have hs0_le : s 0 ≤ d := by
      by_contra hgt
      rw [if_neg (by omega), if_neg (by omega), MvPolynomial.coeff_zero] at hs'
      exact hs' rfl
    have htot : ∑ j : Fin (m + 4), s j = d := by
      rw [Fin.sum_univ_succ]
      have htail : ∑ j : Fin (m + 3), s j.succ = ∑ j : Fin (m + 3), Finsupp.tail s j :=
        Finset.sum_congr rfl fun j _ => rfl
      omega
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using htot
  have hQnorm : MvPolynomial.eval (Pi.single 0 1) Q = 1 := by
    have htop := qPoly_coeff_top_eq_C hQh
    rw [hQPoly_coeff, if_neg (lt_irrefl d), if_pos rfl] at htop
    have h1 := congrArg (MvPolynomial.eval 0) htop
    simpa using h1.symm
  have hQ0 : Q ≠ 0 := fun h0 => one_ne_zero (by rw [← hQnorm, h0, map_zero])
  -- Helper: evaluate qSlice Q at Fin.cons (α := fun _ => ℂ) 1 y
  have hQSlice_one : ∀ (i : ℕ) (hi : i ≤ d) (y : Fin (m + 2) → ℂ),
      (qSlice Q (Fin.cons (α := fun _ => ℂ) 1 y)).coeff i =
        if i = d then 1 else MvPolynomial.eval y (P i) := by
    intro i hi y
    rw [qSlice, Polynomial.coeff_map, hQPoly_coeff]
    by_cases heq : i = d
    · subst heq; simp
    · rw [if_pos (by omega), if_neg heq, eval_cons_one_homogenize]
  -- Step 9: Show Q agrees with q_ι on EVERY hyperplane ι containing v₀ = Pi.single 0 1!
  -- First on embOne b for all b ∉ B2:
  have hQ_eq_embOne_good : ∀ (b : ℂ) (hb : b ∉ B2) (w : Fin (m + 3) → ℂ),
      w ∈ LinearMap.range (embOne b) → w 0 ≠ 0 →
      ∀ (qK : MvPolynomial (Fin (m + 3)) ℂ),
        qK.IsHomogeneous d → MvPolynomial.eval (Pi.single 0 1) qK = 1 →
        (∀ (u : Fin (m + 2) → ℂ) (hu : embOne b u ≠ 0), (SY (embOne b u) hu).card = d →
          qSlice qK u = rootProd (SY (embOne b u) hu)) →
        ∀ u : Fin (m + 2) → ℂ, embOne b u = w → qSlice Q w = qSlice qK u := by
    intro b hb w _ hw0 qK hqKh hqKnorm hqKroot u hu
    -- Scale by c = u 0 ≠ 0 so u = c • Fin.cons 1 (Fin.snoc yt t)
    have hu0 : u 0 ≠ 0 := by
      intro h0; apply hw0; rw [← hu]; simp [embOne, h0]
    let c := u 0
    let u1 : Fin (m + 2) → ℂ := c⁻¹ • u
    have hu1_0 : u1 0 = 1 := by simp [u1, c, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hu0]
    let yt : Fin m → ℂ := Fin.init (Fin.tail u1)
    let t : ℂ := (Fin.tail u1) (Fin.last m)
    have hu1_eq : u1 = Fin.cons 1 (Fin.snoc yt t) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simpa using hu1_0
      · intro k
        refine Fin.lastCases ?_ ?_ k
        · simp [t, Fin.tail]
        · intro i; simp [yt, Fin.init_def, Fin.tail]
    have hw1_eq : embOne b u1 = Fin.cons 1 (Fin.snoc (Fin.cons b yt) t) := by
      rw [hu1_eq, hsnoc_cons]
      ext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [embOne]
      · refine Fin.cases ?_ (fun i => ?_) k <;> simp [embOne]
    have hslice_u1 : qSlice Q (embOne b u1) = qSlice qK u1 := by
      ext i
      by_cases hi : i ≤ d
      · rw [hw1_eq, hQSlice_one i hi]
        by_cases heq : i = d
        · subst heq
          rw [if_pos rfl, qSlice, Polynomial.coeff_map, qPoly_coeff_top_eq_C hqKh, hqKnorm,
            map_one, map_one]
        · rw [if_neg heq, hP_eq_embOne b hb qK hqKh hqKnorm hqKroot i hi yt t,
            qSlice, Polynomial.coeff_map, hu1_eq]
      · rw [qSlice, qSlice, Polynomial.coeff_map, Polynomial.coeff_map,
          qPoly_coeff_eq_zero_of_gt hQh (by omega), qPoly_coeff_eq_zero_of_gt hqKh (by omega),
          map_zero, map_zero]
    -- Scale back by c: for homogeneous degree d, coeff i scales by c^(d - i)
    have huc : u = c • u1 := by simp [u1, c, smul_smul, mul_inv_cancel₀ hu0]
    have hwc : w = c • embOne b u1 := by rw [← hu, huc, map_smul]
    ext i
    rw [hwc, huc, qSlice, qSlice, Polynomial.coeff_map, Polynomial.coeff_map,
      eval_smul_of_isHomogeneous (qPoly_coeff_isHomogeneous hQh i),
      eval_smul_of_isHomogeneous (qPoly_coeff_isHomogeneous hqKh i)]
    have hci := congrArg (fun p : Polynomial ℂ => p.coeff i) hslice_u1
    simp only [qSlice, Polynomial.coeff_map] at hci
    rw [hci]
  -- Next: Q agrees with qStar on embOne 0 ({z₂ = 0})!
  have hQ_eq_qStar : ∀ (u : Fin (m + 2) → ℂ) (z0 : ℂ),
      MvPolynomial.eval (Fin.cons z0 (embOne 0 u)) Q = MvPolynomial.eval (Fin.cons z0 u) qStar := by
    -- Show coeff i agrees at u = Fin.cons 1 (Fin.snoc yt t) for all i ≤ d, yt, t
    have hcoeff_one : ∀ (i : ℕ) (hi : i ≤ d) (yt : Fin m → ℂ) (t : ℂ),
        MvPolynomial.eval (Fin.snoc (Fin.cons 0 yt) t) (P i) =
          MvPolynomial.eval (Fin.cons 1 (Fin.snoc yt t)) ((qPoly qStar).coeff i) := by
      intro i hi yt t
      have hnodes : ∀ r : Fin (d + 1), ∀ yt' : Fin m → ℂ,
          MvPolynomial.eval (Fin.cons 0 yt') (Pr r i) =
            MvPolynomial.eval (Fin.cons 1 (Fin.snoc yt' (a r))) ((qPoly qStar).coeff i) := by
        intro r
        let lhsP : MvPolynomial (Fin m) ℂ := MvPolynomial.aeval (Fin.cons 0 X) (Pr r i)
        let rhsP : MvPolynomial (Fin m) ℂ :=
          MvPolynomial.aeval (Fin.cons 1 (Fin.snoc X (C (a r)))) ((qPoly qStar).coeff i)
        let discP : MvPolynomial (Fin m) ℂ := MvPolynomial.aeval (Fin.snoc X (C (a r))) R1Star
        have hlhs_ev : ∀ yt' : Fin m → ℂ, MvPolynomial.eval yt' lhsP =
            MvPolynomial.eval (Fin.cons 0 yt') (Pr r i) := by
          intro yt'
          let φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ :=
            (MvPolynomial.aeval yt').comp (MvPolynomial.aeval (Fin.cons 0 X))
          let ψ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (Fin.cons 0 yt')
          have hEq : φ = ψ := by
            apply MvPolynomial.algHom_ext; intro j; refine Fin.cases ?_ ?_ j <;> simp [φ, ψ]
          simpa [φ, ψ, lhsP] using AlgHom.congr_fun hEq (Pr r i)
        have hrhs_ev : ∀ yt' : Fin m → ℂ, MvPolynomial.eval yt' rhsP =
            MvPolynomial.eval (Fin.cons 1 (Fin.snoc yt' (a r))) ((qPoly qStar).coeff i) := by
          intro yt'
          let φ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
            (MvPolynomial.aeval yt').comp (MvPolynomial.aeval (Fin.cons 1 (Fin.snoc X (C (a r)))))
          let ψ : MvPolynomial (Fin (m + 2)) ℂ →ₐ[ℂ] ℂ :=
            MvPolynomial.aeval (Fin.cons 1 (Fin.snoc yt' (a r)))
          have hEq : φ = ψ := by
            apply MvPolynomial.algHom_ext; intro j
            refine Fin.cases ?_ ?_ j
            · simp [φ, ψ]
            · intro k; refine Fin.lastCases ?_ ?_ k <;> simp [φ, ψ]
          simpa [φ, ψ, rhsP] using AlgHom.congr_fun hEq ((qPoly qStar).coeff i)
        have hdisc_ev : ∀ yt' : Fin m → ℂ, MvPolynomial.eval yt' discP =
            MvPolynomial.eval (Fin.snoc yt' (a r)) R1Star := by
          intro yt'
          let φ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ :=
            (MvPolynomial.aeval yt').comp (MvPolynomial.aeval (Fin.snoc X (C (a r))))
          let ψ : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (Fin.snoc yt' (a r))
          have hEq : φ = ψ := by
            apply MvPolynomial.algHom_ext; intro j; refine Fin.lastCases ?_ ?_ j <;> simp [φ, ψ]
          simpa [φ, ψ, discP] using AlgHom.congr_fun hEq R1Star
        have hdisc_ne : discP ≠ 0 := by
          intro h0
          apply ha_good r
          intro yt'
          rw [← hdisc_ev, h0, map_zero]
        have hprod0 : (lhsP - rhsP) * discP = 0 := by
          rw [MvPolynomial.funext_iff]
          intro yt'
          rw [map_mul, map_sub, map_zero, hlhs_ev, hrhs_ev, hdisc_ev]
          by_cases h0 : MvPolynomial.eval (Fin.snoc yt' (a r)) R1Star = 0
          · rw [h0, mul_zero]
          · obtain ⟨hw_ne, hw_card⟩ := hR1Star_max (Fin.snoc yt' (a r)) h0
            have h2 := hqStar_root (Fin.cons 1 (Fin.snoc yt' (a r))) hw_ne hw_card
            have hw_ne1 : embLast (a r) (Fin.cons 1 (Fin.cons 0 yt')) ≠ 0 := by
              rwa [hembLast_eq_embOne]
            have hw_card1 : (SY (embLast (a r) (Fin.cons 1 (Fin.cons 0 yt'))) hw_ne1).card = d := by
              have hSeq : SY (embLast (a r) (Fin.cons 1 (Fin.cons 0 yt'))) hw_ne1 =
                  SY (embOne 0 (Fin.cons 1 (Fin.snoc yt' (a r)))) hw_ne := by
                ext z0; rw [(hSY_spec _ _).2.2, (hSY_spec _ _).2.2]; simp [hembLast_eq_embOne]
              rw [hSeq, hw_card]
            have h1 := (hRH1_spec r).2.2.2.2.2.2.2.2.2 (Fin.cons 1 (Fin.cons 0 yt')) hw_ne1 hw_card1
            have hslice_eq : qSlice (qH r) (Fin.cons 1 (Fin.cons 0 yt')) =
                qSlice qStar (Fin.cons 1 (Fin.snoc yt' (a r))) := by
              rw [h1, h2]; congr 1; ext z0
              rw [(hSY_spec _ _).2.2, (hSY_spec _ _).2.2]; simp [hembLast_eq_embOne]
            have hci := congrArg (fun p : Polynomial ℂ => p.coeff i) hslice_eq
            simp only [qSlice, Polynomial.coeff_map] at hci
            rw [hPr_eval, hci, sub_self, zero_mul]
        have heqP : lhsP = rhsP := sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hdisc_ne)
        intro yt'
        rw [← hlhs_ev, ← hrhs_ev, heqP]
      obtain ⟨f, hfdeg, hfeval⟩ := hslice_last_poly ((qPoly qStar).coeff i) (qPoly_coeff_isHomogeneous hqStar_hom i) yt
      have hdeg_lt : f.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        by_cases hf0 : f = 0
        · rw [hf0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hf0]
          exact_mod_cast (by omega : f.natDegree < d + 1)
      have hlag := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (d + 1)))) (v := a)
        (f := f) (fun _ _ _ _ h => ha_inj h) hdeg_lt
      have hvals : (fun r : Fin (d + 1) => f.eval (a r)) =
          (fun r : Fin (d + 1) => MvPolynomial.eval (Fin.cons 0 yt) (Pr r i)) := by
        ext r; rw [hfeval (a r), ← hnodes r yt]
      rw [hP_eval, ← hvals, ← hlag, hfeval t]
    -- Lift from u 0 = 1 to all u by polynomial identity (cancel X 0)
    let liftEmb0 : (Fin (m + 3) → ℂ) →ₗ[ℂ] (Fin (m + 4) → ℂ) :=
      { toFun := fun x => Fin.cons (x 0) (embOne 0 (Fin.tail x))
        map_add' := fun x y => by
          have hta : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
          ext j; refine Fin.cases ?_ (fun i => ?_) j
          · simp
          · simp [hta, map_add]
        map_smul' := fun c x => by
          have hts : Fin.tail (c • x) = c • Fin.tail x := rfl
          ext j; refine Fin.cases ?_ (fun i => ?_) j
          · simp
          · simp [hts, map_smul] }
    have hpoly_eq : linAlgHom liftEmb0 Q = qStar := by
      have hmul0 : (X 1 : MvPolynomial (Fin (m + 3)) ℂ) * (linAlgHom liftEmb0 Q - qStar) = 0 := by
        rw [MvPolynomial.funext_iff]
        intro x
        rw [map_mul, map_sub, MvPolynomial.eval_X, eval_linAlgHom, map_zero]
        by_cases hx1 : x 1 = 0
        · rw [hx1, zero_mul]
        · let c := x 1
          let u := Fin.tail x
          have hu0 : u 0 ≠ 0 := hx1
          let u1 : Fin (m + 2) → ℂ := c⁻¹ • u
          let yt : Fin m → ℂ := Fin.init (Fin.tail u1)
          let t : ℂ := (Fin.tail u1) (Fin.last m)
          have hu1_eq : u1 = Fin.cons 1 (Fin.snoc yt t) := by
            ext j; refine Fin.cases ?_ (fun k => ?_) j
            · simp [u1, c, u, Fin.tail, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx1]
            · refine Fin.lastCases ?_ (fun i => ?_) k
              · simp [t, Fin.tail]
              · simp [yt, Fin.init_def, Fin.tail]
          have hw1_eq : embOne 0 u1 = Fin.cons 1 (Fin.snoc (Fin.cons 0 yt) t) := by
            rw [hu1_eq, hsnoc_cons]
            ext j; refine Fin.cases ?_ (fun k => ?_) j
            · simp [embOne]
            · refine Fin.cases ?_ (fun i => ?_) k <;> simp [embOne]
          have hslice1 : qSlice Q (embOne 0 u1) = qSlice qStar u1 := by
            ext i
            by_cases hi : i ≤ d
            · rw [hw1_eq, hQSlice_one i hi]
              by_cases heq : i = d
              · subst heq
                rw [if_pos rfl, qSlice, Polynomial.coeff_map, qPoly_coeff_top_eq_C hqStar_hom,
                  hqStar_norm, map_one, map_one]
              · rw [if_neg heq, hcoeff_one i hi yt t, qSlice, Polynomial.coeff_map, hu1_eq]
            · rw [qSlice, qSlice, Polynomial.coeff_map, Polynomial.coeff_map,
                qPoly_coeff_eq_zero_of_gt hQh (by omega), qPoly_coeff_eq_zero_of_gt hqStar_hom (by omega),
                map_zero, map_zero]
          have huc : u = c • u1 := by simp [u1, c, smul_smul, mul_inv_cancel₀ hx1]
          have hslice_u : qSlice Q (embOne 0 u) = qSlice qStar u := by
            ext i
            rw [huc, map_smul, qSlice, qSlice, Polynomial.coeff_map, Polynomial.coeff_map,
              eval_smul_of_isHomogeneous (qPoly_coeff_isHomogeneous hQh i),
              eval_smul_of_isHomogeneous (qPoly_coeff_isHomogeneous hqStar_hom i)]
            have hci := congrArg (fun p : Polynomial ℂ => p.coeff i) hslice1
            simp only [qSlice, Polynomial.coeff_map] at hci
            rw [hci]
          have hev := congrArg (fun p : Polynomial ℂ => p.eval (x 0)) hslice_u
          rw [eval_qSlice, eval_qSlice] at hev
          have hx_cons : Fin.cons (x 0) u = x := Fin.cons_self_tail x
          rw [hx_cons] at hev
          change x 1 * (MvPolynomial.eval (Fin.cons (x 0) (embOne 0 u)) Q - MvPolynomial.eval x qStar) = 0
          rw [hev, sub_self, mul_zero]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (MvPolynomial.X_ne_zero 1))
    intro u z0
    have h1 := congrArg (MvPolynomial.eval (Fin.cons z0 u)) hpoly_eq
    rw [eval_linAlgHom] at h1
    simpa [liftEmb0, Fin.tail] using h1
  -- Step 10: Prove Y = V(Q) for EVERY nonzero v : Fin (m + 4) → ℂ!
  have hY_eq_Q : ∀ (v : Fin (m + 4) → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ Y ↔ MvPolynomial.eval v Q = 0 := by
    intro v hv
    let w : Fin (m + 3) → ℂ := Fin.tail v
    by_cases hw : w = 0
    · -- v = v 0 • Pi.single 0 1, so [v] = [e0] ∉ Y and Q(v) = (v 0)^d ≠ 0
      have hv0_ne : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext j; refine Fin.cases h0 (fun i => congrFun hw i) j
      have hv_smul : v = v 0 • Pi.single 0 1 := by
        ext j; refine Fin.cases ?_ (fun i => ?_) j
        · simp [Pi.smul_apply, smul_eq_mul]
        · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero]
          exact congrFun hw i
      have hmk : Projectivization.mk ℂ v hv =
          Projectivization.mk ℂ (Pi.single 0 1) (fun h => by have := congrFun h 0; simp at this) := by
        rw [Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 (v 0) hv0_ne, hv_smul.symm⟩
      rw [hmk, hv_smul, eval_smul_of_isHomogeneous hQh, hQnorm, mul_one]
      exact ⟨fun hin => (he0Y _ hin).elim, fun h0 => (pow_ne_zero d hv0_ne h0).elim⟩
    · -- Pick hyperplane ι containing both v₀ = Pi.single 0 1 and w!
      obtain ⟨ι, hι, hv0_mem, hw_mem⟩ := exists_hyperplane_through_e0_and w
      obtain ⟨u_v0, hu_v0⟩ := hv0_mem
      obtain ⟨u_w, hu_w⟩ := hw_mem
      obtain ⟨qι, Rι, _, _, _, hqιh, hqιnorm, hRι_ne, _, hqι_mem, hRι_max, _, hqι_root⟩ :=
        hslice_unique ι hι ⟨u_v0, by rw [hu_v0]; exact ⟨hv0Y_ne, hSY_v0⟩⟩
      -- Show linAlgHom liftι Q = qι!
      let liftι : (Fin (m + 3) → ℂ) →ₗ[ℂ] (Fin (m + 4) → ℂ) :=
        { toFun := fun x => Fin.cons (x 0) (ι (Fin.tail x))
          map_add' := fun x y => by
            have hta : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
            ext j; refine Fin.cases ?_ (fun i => ?_) j
            · simp
            · simp [hta, map_add]
          map_smul' := fun c x => by
            have hts : Fin.tail (c • x) = c • Fin.tail x := rfl
            ext j; refine Fin.cases ?_ (fun i => ?_) j
            · simp
            · simp [hts, map_smul] }
      have hQ_eq_qι : linAlgHom liftι Q = qι := by
        by_cases hcol1 : ∀ u : Fin (m + 2) → ℂ, (ι u) 1 = 0
        · -- range ι ⊆ range (embOne 0), so every ι u lies in range (embOne 0)
          rw [MvPolynomial.funext_iff]
          intro x
          rw [eval_linAlgHom]
          have hmulR : MvPolynomial.rename Fin.succ Rι * (linAlgHom liftι Q - qι) = 0 := by
            rw [MvPolynomial.funext_iff]
            intro y
            rw [map_mul, map_sub, MvPolynomial.eval_rename, eval_linAlgHom, map_zero]
            by_cases hyR : MvPolynomial.eval (Fin.tail y) Rι = 0
            · have : y ∘ Fin.succ = Fin.tail y := rfl
              rw [this, hyR, zero_mul]
            · by_cases hyu0 : Fin.tail y = 0
              · have hy_eq : y = y 0 • Pi.single 0 1 := by
                  ext j; refine Fin.cases ?_ (fun i => ?_) j
                  · simp [Pi.smul_apply, smul_eq_mul]
                  · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero]
                    exact congrFun hyu0 i
                have hl_eq : liftι y = y 0 • Pi.single 0 1 := by
                  ext j; refine Fin.cases ?_ (fun i => ?_) j
                  · simp [liftι, Pi.smul_apply, smul_eq_mul]
                  · simp [liftι, hyu0, Pi.smul_apply, smul_eq_mul, map_zero]
                rw [hl_eq, eval_smul_of_isHomogeneous hQh, hQnorm]
                conv_lhs => arg 2; arg 2; rw [hy_eq]
                rw [eval_smul_of_isHomogeneous hqιh, hqιnorm, sub_self, mul_zero]
              · obtain ⟨hιy_ne, hιy_card⟩ := hRι_max (Fin.tail y) hyR hyu0
                let uy0 : Fin (m + 2) → ℂ :=
                  Fin.cons ((ι (Fin.tail y)) 0) (fun i : Fin (m + 1) => (ι (Fin.tail y)) i.succ.succ)
                have hιy_eq : ι (Fin.tail y) = embOne 0 uy0 := by
                  ext j; refine Fin.cases ?_ (fun k => ?_) j
                  · simp [embOne, uy0]
                  · refine Fin.cases ?_ (fun i => ?_) k
                    · simp [embOne, hcol1 (Fin.tail y)]
                    · simp [embOne, uy0]
                have h1 := hqι_root (Fin.tail y) hιy_ne hιy_card
                have h2 := hqStar_root uy0 (hιy_eq ▸ hιy_ne) (by
                  have hSeq : SY (embOne 0 uy0) (hιy_eq ▸ hιy_ne) = SY (ι (Fin.tail y)) hιy_ne := by
                    ext z; rw [(hSY_spec _ _).2.2, (hSY_spec _ _).2.2]; simp [hιy_eq]
                  rw [hSeq, hιy_card])
                have hslice_eq : qSlice qStar uy0 = qSlice qι (Fin.tail y) := by
                  rw [h2, h1]; congr 1; ext z
                  rw [(hSY_spec _ _).2.2, (hSY_spec _ _).2.2]; simp [hιy_eq]
                have hev := congrArg (fun p : Polynomial ℂ => p.eval (y 0)) hslice_eq
                rw [eval_qSlice, eval_qSlice, Fin.cons_self_tail] at hev
                have hQstar := hQ_eq_qStar uy0 (y 0)
                have hly : liftι y = Fin.cons (y 0) (embOne 0 uy0) := by
                  simp [liftι, hιy_eq]
                rw [hly, hQstar, hev, sub_self, mul_zero]
          have hR_ne : MvPolynomial.rename Fin.succ Rι ≠ 0 := by
            intro h0
            obtain ⟨u1, hu1⟩ := exists_eval_ne_zero hRι_ne
            have := congrArg (MvPolynomial.eval (Fin.cons 0 u1)) h0
            rw [MvPolynomial.eval_rename, map_zero] at this
            exact hu1 (by simpa [Function.comp] using this)
          have hdiff0 := (mul_eq_zero.mp hmulR).resolve_left hR_ne
          have hEq := congrArg (MvPolynomial.eval x) (sub_eq_zero.mp hdiff0)
          rwa [eval_linAlgHom] at hEq
        · -- Generic case: ∃ u1 with (ι u1) 1 ≠ 0!
          push Not at hcol1
          obtain ⟨u1, hu1_col1⟩ := hcol1
          let L0 : MvPolynomial (Fin (m + 2)) ℂ :=
            ∑ j : Fin (m + 2), C ((ι (Pi.single j 1)) 0) * X j
          let L1 : MvPolynomial (Fin (m + 2)) ℂ :=
            ∑ j : Fin (m + 2), C ((ι (Pi.single j 1)) 1) * X j
          have hL0_ev : ∀ u : Fin (m + 2) → ℂ, MvPolynomial.eval u L0 = (ι u) 0 := fun u => by
            have hu : u = ∑ j : Fin (m + 2), u j • Pi.single j (1 : ℂ) := by
              ext a; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
            conv_rhs => rw [hu, map_sum]
            simp [L0, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
          have hL1_ev : ∀ u : Fin (m + 2) → ℂ, MvPolynomial.eval u L1 = (ι u) 1 := fun u => by
            have hu : u = ∑ j : Fin (m + 2), u j • Pi.single j (1 : ℂ) := by
              ext a; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
            conv_rhs => rw [hu, map_sum]
            simp [L1, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
          let B2_finset : Finset ℂ := hB2_fin.toFinset
          let Pbad : MvPolynomial (Fin (m + 2)) ℂ :=
            L0 * ∏ b ∈ B2_finset, (L1 - C b * L0)
          have hPbad_ne : Pbad ≠ 0 := by
            refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun b _ => ?_)
            · intro h0
              have := congrArg (MvPolynomial.eval u_v0) h0
              rw [hL0_ev, hu_v0, map_zero] at this
              simp at this
            · intro h0
              by_cases hb0 : b = 0
              · subst hb0
                have := congrArg (MvPolynomial.eval u1) h0
                rw [map_sub, map_mul, MvPolynomial.eval_C, zero_mul, sub_zero, hL1_ev, map_zero] at this
                exact hu1_col1 this
              · have := congrArg (MvPolynomial.eval u_v0) h0
                rw [map_sub, map_mul, MvPolynomial.eval_C, hL1_ev, hL0_ev, hu_v0, map_zero] at this
                have h01 : (1 : Fin (m + 3)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
                simp [h01] at this
                exact hb0 this
          have hPR_ne : MvPolynomial.rename Fin.succ (Pbad * Rι) ≠ 0 := by
            intro h0
            obtain ⟨u_g, hu_g⟩ := exists_eval_ne_zero (mul_ne_zero hPbad_ne hRι_ne)
            have := congrArg (MvPolynomial.eval (Fin.cons 0 u_g)) h0
            rw [MvPolynomial.eval_rename, map_zero] at this
            exact hu_g (by simpa [Function.comp] using this)
          have hmul_zero : MvPolynomial.rename Fin.succ (Pbad * Rι) * (linAlgHom liftι Q - qι) = 0 := by
            rw [MvPolynomial.funext_iff]
            intro y
            rw [map_mul, map_sub, MvPolynomial.eval_rename, eval_linAlgHom, map_zero]
            have hcomp : y ∘ Fin.succ = Fin.tail y := rfl
            rw [hcomp]
            by_cases h0 : MvPolynomial.eval (Fin.tail y) (Pbad * Rι) = 0
            · rw [h0, zero_mul]
            · rw [map_mul] at h0
              have hPne : MvPolynomial.eval (Fin.tail y) Pbad ≠ 0 := left_ne_zero_of_mul h0
              have hRne : MvPolynomial.eval (Fin.tail y) Rι ≠ 0 := right_ne_zero_of_mul h0
              simp only [Pbad, map_mul, map_prod, map_sub, MvPolynomial.eval_C, hL0_ev, hL1_ev] at hPne
              have hw0_ne : (ι (Fin.tail y)) 0 ≠ 0 := left_ne_zero_of_mul hPne
              have hprod_ne := right_ne_zero_of_mul hPne
              let b : ℂ := (ι (Fin.tail y)) 1 / (ι (Fin.tail y)) 0
              have hb_not : b ∉ B2 := by
                intro hb_mem
                have hb_fs : b ∈ B2_finset := hB2_fin.mem_toFinset.mpr hb_mem
                apply hprod_ne
                refine Finset.prod_eq_zero hb_fs ?_
                simp [b, div_mul_cancel₀ _ hw0_ne]
              obtain ⟨qK, _, _, _, _, hqKh, hqKnorm, _, _, _, _, _, hqKroot⟩ :=
                hslice_unique (embOne b) (hembOne_inj b) (hembOne_meets b hb_not)
              let uK : Fin (m + 2) → ℂ :=
                Fin.cons ((ι (Fin.tail y)) 0) (fun i : Fin (m + 1) => (ι (Fin.tail y)) i.succ.succ)
              have huK_eq : embOne b uK = ι (Fin.tail y) := by
                ext j; refine Fin.cases ?_ (fun k => ?_) j
                · simp [embOne, uK]
                · refine Fin.cases ?_ (fun i => ?_) k
                  · simp [embOne, uK, b, div_mul_cancel₀ _ hw0_ne]
                  · simp [embOne, uK]
              have hQ_K := hQ_eq_embOne_good b hb_not (ι (Fin.tail y)) ⟨uK, huK_eq⟩ hw0_ne
                qK hqKh hqKnorm hqKroot uK huK_eq
              have htail_ne : Fin.tail y ≠ 0 := fun hz => hw0_ne (by simp [hz])
              obtain ⟨hιy_ne, hιy_card⟩ := hRι_max (Fin.tail y) hRne htail_ne
              have h1 := hqι_root (Fin.tail y) hιy_ne hιy_card
              have h2 := hqKroot uK (huK_eq.symm ▸ hιy_ne) (by
                have hSeq : SY (embOne b uK) (huK_eq.symm ▸ hιy_ne) = SY (ι (Fin.tail y)) hιy_ne := by
                  ext z; rw [(hSY_spec _ _).2.2, (hSY_spec _ _).2.2]; simp [huK_eq]
                rw [hSeq, hιy_card])
              have hslice_eq : qSlice Q (ι (Fin.tail y)) = qSlice qι (Fin.tail y) := by
                rw [hQ_K, h2, h1]; congr 1; ext z
                rw [(hSY_spec _ _).2.2, (hSY_spec _ _).2.2]; simp [huK_eq]
              have hev := congrArg (fun p : Polynomial ℂ => p.eval (y 0)) hslice_eq
              rw [eval_qSlice, eval_qSlice, Fin.cons_self_tail] at hev
              change MvPolynomial.eval (Fin.tail y) (Pbad * Rι) *
                (MvPolynomial.eval (Fin.cons (y 0) (ι (Fin.tail y))) Q - MvPolynomial.eval y qι) = 0
              rw [hev, sub_self, mul_zero]
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_left hPR_ne)
      have hvw : Fin.cons (α := fun _ => ℂ) (v 0) (ι u_w) = v := by
        rw [hu_w]; exact Fin.cons_self_tail v
      have hzu : Fin.cons (α := fun _ => ℂ) (v 0) (ι u_w) ≠ 0 := by rwa [hvw]
      have hmem := hqι_mem (v 0) u_w hzu
      have hQ_at := congrArg (MvPolynomial.eval (Fin.cons (v 0) u_w)) hQ_eq_qι
      rw [eval_linAlgHom] at hQ_at
      have hlift : liftι (Fin.cons (v 0) u_w) = v := by
        simp [liftι, hvw]
      rw [hlift] at hQ_at
      rw [hQ_at]
      simpa [hvw] using hmem
  -- Step 11: Q is automatically Squarefree (otherwise its squarefree part has degree < d, contradicting |SY(v0)| = d)!
  have hQ_sq : Squarefree Q := by
    obtain ⟨Qsf, dsf, _, hQsf_sq, hQsf_hom, hdsf_le, hQsf_norm, hQsf_same⟩ :=
      exists_squarefree_same_zeroLocus hQ0 hQh (Pi.single 0 1) (by rw [hQnorm]; exact one_ne_zero)
    have hd_le_dsf : d ≤ dsf := by
      obtain ⟨hsm, hsdeg⟩ := qSlice_monic_and_natDegree hQsf_hom hQsf_norm (Pi.single 0 1)
      have hsub : SY (Pi.single 0 1) hv0Y_ne ⊆ (qSlice Qsf (Pi.single 0 1)).roots.toFinset := by
        intro z0 hz0
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsm.ne_zero, Polynomial.IsRoot, eval_qSlice,
          hQsf_same]
        have hzu : Fin.cons (α := fun _ => ℂ) z0 (Pi.single 0 (1 : ℂ) : Fin (m + 3) → ℂ) ≠ 0 := fun h => hv0Y_ne (by
          ext i; have := congrFun h i.succ; simpa using this)
        exact (hY_eq_Q _ hzu).mp (((hSY_spec _ _).2.2 z0).mp hz0)
      calc d = (SY (Pi.single 0 1) hv0Y_ne).card := hSY_v0.symm
        _ ≤ (qSlice Qsf (Pi.single 0 1)).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (qSlice Qsf (Pi.single 0 1)).roots.card := Multiset.toFinset_card_le _
        _ ≤ (qSlice Qsf (Pi.single 0 1)).natDegree := Polynomial.card_roots' _
        _ = dsf := hsdeg
    have hdsf : dsf = d := le_antisymm hdsf_le hd_le_dsf
    -- Qsf ∣ Q (every irreducible factor of Qsf divides Q by Study's lemma, or even simpler:
    -- Q and Qsf have the same monic degree d and same zero locus, so Q = Qsf!)
    have hQ_eq_Qsf : Q = Qsf := by
      -- On the Zariski-open locus Rsf ≠ 0 of Qsf, qSlice Qsf w has d distinct roots, all roots of qSlice Q w!
      obtain ⟨Rsf, hRsf_ne, hRsf_spec⟩ := exists_nonzero_disc_locus hQsf_sq (hdsf ▸ hQsf_hom) hQsf_norm
      have hmul : MvPolynomial.rename Fin.succ Rsf * (Q - Qsf) = 0 := by
        rw [MvPolynomial.funext_iff]
        intro x
        rw [map_mul, map_sub, MvPolynomial.eval_rename, map_zero]
        have hcomp : x ∘ Fin.succ = Fin.tail x := rfl
        rw [hcomp]
        by_cases h0 : MvPolynomial.eval (Fin.tail x) Rsf = 0
        · rw [h0, zero_mul]
        · obtain ⟨hnodup, hcard⟩ := hRsf_spec (Fin.tail x) h0
          obtain ⟨hsm_sf, hsdeg_sf⟩ := qSlice_monic_and_natDegree (hdsf ▸ hQsf_hom) hQsf_norm (Fin.tail x)
          obtain ⟨hsm_Q, hsdeg_Q⟩ := qSlice_monic_and_natDegree hQh hQnorm (Fin.tail x)
          let S := (qSlice Qsf (Fin.tail x)).roots.toFinset
          have hScard : S.card = d := by rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
          have h1 : qSlice Qsf (Fin.tail x) = rootProd S :=
            eq_rootProd_of_monic_card_roots hsm_sf (hsdeg_sf.trans hScard.symm) fun α hα =>
              (Polynomial.mem_roots hsm_sf.ne_zero).mp (Multiset.mem_toFinset.mp hα)
          have h2 : qSlice Q (Fin.tail x) = rootProd S :=
            eq_rootProd_of_monic_card_roots hsm_Q (hsdeg_Q.trans hScard.symm) fun α hα => by
              have hrt := (Polynomial.mem_roots hsm_sf.ne_zero).mp (Multiset.mem_toFinset.mp hα)
              rw [Polynomial.IsRoot, eval_qSlice] at hrt ⊢
              exact (hQsf_same _).mp hrt
          have hev := congrArg (fun p : Polynomial ℂ => p.eval (x 0)) (h2.trans h1.symm)
          rw [eval_qSlice, eval_qSlice, Fin.cons_self_tail] at hev
          rw [hev, sub_self, mul_zero]
      have hR_ne : MvPolynomial.rename Fin.succ Rsf ≠ 0 := by
        intro h0
        obtain ⟨u1, hu1⟩ := exists_eval_ne_zero hRsf_ne
        have := congrArg (MvPolynomial.eval (Fin.cons 0 u1)) h0
        rw [MvPolynomial.eval_rename, map_zero] at this
        exact hu1 (by simpa [Function.comp] using this)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hR_ne)
    rwa [hQ_eq_Qsf]
  -- Step 12: Package T = (T2.trans T1).symm back for X!
  let Ttot : (Fin (m + 4) → ℂ) ≃ₗ[ℂ] (Fin (m + 4) → ℂ) := (T2.trans T1).symm
  refine ⟨hk_pos, Ttot, Q, d, hd_pos, hd_le_k, hQ0, hQ_sq, hQh, hQnorm, fun v hv => ?_⟩
  have hTv : Ttot v ≠ 0 := fun h0 => hv (Ttot.injective (by simpa using h0))
  have h1 := hY_eq_Q (Ttot v) hTv
  have hmap : Projectivization.mk ℂ (Ttot v) hTv ∈ Y ↔ Projectivization.mk ℂ v hv ∈ Xset := by
    change Projectivization.mk ℂ (T1 (T2 (Ttot v))) _ ∈ Xset ↔ _
    have heq : T1 (T2 (Ttot v)) = v := (T2.trans T1).apply_symm_apply v
    simp [heq]
  exact hmap.symm.trans h1

-- ==================== FieldDeriv.lean ====================

/-! ### Countable Subfields Closed Under Algebraicity in `ℂ` and Transcendental Tuples -/

/-- A subset of `ℂ` closed under finite field operations has cardinality `≤ ℵ₀` when generated
from a countable set `S`. -/
lemma cardinal_subfield_closure_le_aleph0 (S : Set ℂ) (hS : Cardinal.mk S ≤ Cardinal.aleph0) :
    Cardinal.mk (Subfield.closure S) ≤ Cardinal.aleph0 := by
  classical
  -- Build iterative layers L 0 = S ∪ {0, 1}, L (n+1) = L n ∪ (L n + L n) ∪ (-L n) ∪ (L n * L n) ∪ (L n)⁻¹
  let step : Set ℂ → Set ℂ := fun A =>
    A ∪ (Set.image2 (· + ·) A A) ∪ (Set.image Neg.neg A) ∪
      (Set.image2 (· * ·) A A) ∪ (Set.image Inv.inv A)
  let layer : ℕ → Set ℂ := fun n => Nat.rec (S ∪ ({0, 1} : Set ℂ)) (fun _ A => step A) n
  have hlayer_card : ∀ n : ℕ, Cardinal.mk ↥(layer n) ≤ Cardinal.aleph0 := by
    intro n
    induction n with
    | zero =>
      have hfin : Cardinal.mk ↥({0, 1} : Set ℂ) ≤ Cardinal.aleph0 :=
        le_of_lt ((Set.toFinite ({0, 1} : Set ℂ)).lt_aleph0)
      calc Cardinal.mk ↥(S ∪ ({0, 1} : Set ℂ))
          ≤ Cardinal.mk ↥S + Cardinal.mk ↥({0, 1} : Set ℂ) := Cardinal.mk_union_le _ _
        _ ≤ Cardinal.aleph0 + Cardinal.aleph0 := add_le_add hS hfin
        _ = Cardinal.aleph0 := Cardinal.add_eq_self le_rfl
    | succ n ih =>
      have hprod : Cardinal.mk ↥(layer n ×ˢ layer n) ≤ Cardinal.aleph0 := by
        rw [Cardinal.mk_congr (Equiv.Set.prod (layer n) (layer n)), Cardinal.mk_prod]
        simp only [Cardinal.lift_id]
        calc Cardinal.mk ↥(layer n) * Cardinal.mk ↥(layer n)
            ≤ Cardinal.aleph0 * Cardinal.aleph0 := mul_le_mul' ih ih
          _ = Cardinal.aleph0 := Cardinal.mul_eq_self le_rfl
      have him2 : ∀ f : ℂ → ℂ → ℂ, Cardinal.mk ↥(Set.image2 f (layer n) (layer n)) ≤ Cardinal.aleph0 := by
        intro f
        have hEq : Set.image2 f (layer n) (layer n) =
            (fun p : ℂ × ℂ => f p.1 p.2) '' (layer n ×ˢ layer n) := by
          ext z; simp [Set.mem_image2]
        rw [hEq]
        exact le_trans Cardinal.mk_image_le hprod
      have him1 : ∀ f : ℂ → ℂ, Cardinal.mk ↥(f '' layer n) ≤ Cardinal.aleph0 := fun f =>
        le_trans Cardinal.mk_image_le ih
      have hu : ∀ A B : Set ℂ, Cardinal.mk ↥A ≤ Cardinal.aleph0 → Cardinal.mk ↥B ≤ Cardinal.aleph0 →
          Cardinal.mk ↥(A ∪ B) ≤ Cardinal.aleph0 := fun A B hA hB => by
        calc Cardinal.mk ↥(A ∪ B) ≤ Cardinal.mk ↥A + Cardinal.mk ↥B := Cardinal.mk_union_le _ _
          _ ≤ Cardinal.aleph0 + Cardinal.aleph0 := add_le_add hA hB
          _ = Cardinal.aleph0 := Cardinal.add_eq_self le_rfl
      exact hu _ _ (hu _ _ (hu _ _ (hu _ _ ih (him2 _)) (him1 _)) (him2 _)) (him1 _)
  have hmono : ∀ {a b : ℕ}, a ≤ b → layer a ⊆ layer b := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step k _ ih =>
      intro x hx
      exact Or.inl (Or.inl (Or.inl (Or.inl (ih hx))))
  let U : Subfield ℂ :=
    { carrier := ⋃ n : ℕ, layer n
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Set.mem_insert 0 _)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))⟩
      add_mem' := by
        rintro x y hx hy
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max a b + 1, ?_⟩
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hmono (le_max_left a b) ha, y, hmono (le_max_right a b) hb, rfl⟩)))
      neg_mem' := by
        rintro x hx
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨a + 1, Or.inl (Or.inl (Or.inr ⟨x, ha, rfl⟩))⟩
      mul_mem' := by
        rintro x y hx hy
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hy
        refine Set.mem_iUnion.mpr ⟨max a b + 1, ?_⟩
        exact Or.inl (Or.inr ⟨x, hmono (le_max_left a b) ha, y, hmono (le_max_right a b) hb, rfl⟩)
      inv_mem' := by
        rintro x hx
        obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨a + 1, Or.inr ⟨x, ha, rfl⟩⟩ }
  have hsub : (Subfield.closure S : Set ℂ) ⊆ (U : Set ℂ) :=
    Subfield.closure_le.mpr fun x hx => Set.mem_iUnion.mpr ⟨0, Or.inl hx⟩
  calc Cardinal.mk (Subfield.closure S)
      ≤ Cardinal.mk (U : Set ℂ) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ Cardinal.mk ℕ * ⨆ n : ℕ, Cardinal.mk ↥(layer n) := Cardinal.mk_iUnion_le _
    _ ≤ Cardinal.mk ℕ * Cardinal.aleph0 := mul_le_mul' le_rfl (ciSup_le hlayer_card)
    _ = Cardinal.aleph0 * Cardinal.aleph0 := by rw [Cardinal.mk_nat]
    _ = Cardinal.aleph0 := Cardinal.mul_eq_self le_rfl

/-- Algebraic closure of a subfield `F ≤ ℂ` inside `ℂ` as an `IntermediateField F ℂ`. -/
def algIntermediateInC (F : Subfield ℂ) : IntermediateField F ℂ where
  carrier := {z : ℂ | IsIntegral F z}
  zero_mem' := isIntegral_zero
  one_mem' := isIntegral_one
  add_mem' := fun hx hy => hx.add hy
  mul_mem' := fun hx hy => hx.mul hy
  inv_mem' := fun _ hx => hx.isAlgebraic.inv.isIntegral
  algebraMap_mem' := fun _ => isIntegral_algebraMap

/-- Algebraic closure of a subfield `F ≤ ℂ` inside `ℂ` as a `Subfield ℂ`. -/
def algSubfieldInC (F : Subfield ℂ) : Subfield ℂ :=
  (algIntermediateInC F).toSubfield

lemma le_algSubfieldInC (F : Subfield ℂ) : F ≤ algSubfieldInC F := fun x hx =>
  (algIntermediateInC F).algebraMap_mem ⟨x, hx⟩

lemma mem_algSubfieldInC_iff (F : Subfield ℂ) (z : ℂ) :
    z ∈ algSubfieldInC F ↔ IsIntegral F z := Iff.rfl

lemma isAlgebraic_algIntermediateInC (F : Subfield ℂ) :
    Algebra.IsAlgebraic F (algIntermediateInC F) := by
  constructor
  intro ⟨z, hz⟩
  have h1 : IsIntegral F z := hz
  obtain ⟨p, hp0, hpz⟩ := h1.isAlgebraic
  refine ⟨p, hp0, ?_⟩
  apply Subtype.ext
  have heval : ((Polynomial.aeval (⟨z, hz⟩ : algIntermediateInC F) p : algIntermediateInC F) : ℂ) =
      Polynomial.aeval z p :=
    (Polynomial.aeval_algHom_apply (IntermediateField.val (algIntermediateInC F))
      (⟨z, hz⟩ : algIntermediateInC F) p).symm
  simpa [heval] using hpz

lemma algSubfieldInC_closed (F : Subfield ℂ) {z : ℂ} (hz : IsAlgebraic (algSubfieldInC F) z) :
    z ∈ algSubfieldInC F := by
  have : Algebra.IsAlgebraic F (algIntermediateInC F) := isAlgebraic_algIntermediateInC F
  have : Algebra.IsIntegral F (algIntermediateInC F) := Algebra.IsAlgebraic.isIntegral
  have h1 : IsIntegral (algIntermediateInC F) z := by
    obtain ⟨p, hp0, hpz⟩ := hz
    have hAlg : IsAlgebraic (algIntermediateInC F) z := ⟨p, hp0, hpz⟩
    exact hAlg.isIntegral
  exact isIntegral_trans (R := F) (A := algIntermediateInC F) z h1

lemma isAlgClosed_algSubfieldInC (F : Subfield ℂ) : IsAlgClosed (algSubfieldInC F) := by
  refine IsAlgClosed.of_exists_root _ fun p _ hp_irr => ?_
  let pC : Polynomial ℂ := p.map (algebraMap (algSubfieldInC F) ℂ)
  have hp_deg_pos : 0 < p.natDegree := by
    by_contra h0
    have hd0 : p.natDegree = 0 := by omega
    have hpC0 : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : p.coeff 0 ≠ 0 := fun h => hp_irr.ne_zero (by rw [hpC0, h, map_zero])
    exact hp_irr.not_isUnit (by rw [hpC0]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have hpC_deg : pC.degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap (algSubfieldInC F) ℂ).injective]
    rw [Polynomial.degree_eq_natDegree hp_irr.ne_zero]
    intro h0
    have : p.natDegree = 0 := WithBot.coe_eq_coe.mp h0
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root pC hpC_deg
  have hz_alg : IsAlgebraic (algSubfieldInC F) z := by
    refine ⟨p, hp_irr.ne_zero, ?_⟩
    simpa [pC, Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval_map] using hz
  have hz_mem : z ∈ algSubfieldInC F := algSubfieldInC_closed F hz_alg
  refine ⟨⟨z, hz_mem⟩, ?_⟩
  apply Subtype.ext
  have hmap : ((Polynomial.eval ⟨z, hz_mem⟩ p : algSubfieldInC F) : ℂ) =
      Polynomial.eval z pC := by
    have h := Polynomial.eval_map_apply (f := algebraMap (algSubfieldInC F) ℂ) (p := p) (x := ⟨z, hz_mem⟩)
    exact h.symm
  rw [hmap, Polynomial.IsRoot.def.mp hz]
  rfl

/-- Total degree of a product of nonzero multivariate polynomials over a domain equals the sum of total degrees. -/
lemma totalDegree_mul_eq {σ k : Type*} [Fintype σ] [CommRing k] [IsDomain k]
    {p q : MvPolynomial σ k} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  refine le_antisymm (MvPolynomial.totalDegree_mul p q) ?_
  let hpTop := MvPolynomial.homogeneousComponent p.totalDegree p
  let hqTop := MvPolynomial.homogeneousComponent q.totalDegree q
  have hpTop_ne : hpTop ≠ 0 := by
    obtain ⟨e, he, he_eq⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hp)
      (fun e => e.sum fun _ c => c)
    intro h0
    have h1 := congrArg (MvPolynomial.coeff e) h0
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero] at h1
    have hdeg : Finsupp.degree e = p.totalDegree := he_eq.symm
    rw [if_pos hdeg] at h1
    exact MvPolynomial.mem_support_iff.mp he h1
  have hqTop_ne : hqTop ≠ 0 := by
    obtain ⟨e, he, he_eq⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hq)
      (fun e => e.sum fun _ c => c)
    intro h0
    have h1 := congrArg (MvPolynomial.coeff e) h0
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero] at h1
    have hdeg : Finsupp.degree e = q.totalDegree := he_eq.symm
    rw [if_pos hdeg] at h1
    exact MvPolynomial.mem_support_iff.mp he h1
  have hprod_ne : hpTop * hqTop ≠ 0 := mul_ne_zero hpTop_ne hqTop_ne
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  have hhom : (hpTop * hqTop).IsHomogeneous (p.totalDegree + q.totalDegree) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous _ _).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous _ _)
  have hd_deg : (d.sum fun _ c => c) = p.totalDegree + q.totalDegree := by
    have h := hhom (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply] using h
  have hcoeff_eq : MvPolynomial.coeff d (p * q) = MvPolynomial.coeff d (hpTop * hqTop) := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hab_sum : ab.1 + ab.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hdeg_sum : (ab.1.sum fun _ c => c) + (ab.2.sum fun _ c => c) = p.totalDegree + q.totalDegree := by
      rw [← hd_deg, ← hab_sum, Finsupp.sum_fintype _ _ (fun _ => rfl),
        Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    by_cases h1 : MvPolynomial.coeff ab.1 p = 0
    · rw [h1, zero_mul, MvPolynomial.coeff_homogeneousComponent]
      split_ifs <;> simp [h1]
    · by_cases h2 : MvPolynomial.coeff ab.2 q = 0
      · rw [h2, mul_zero, MvPolynomial.coeff_homogeneousComponent (n := q.totalDegree)]
        split_ifs <;> simp [h2]
      · have hle1 : (ab.1.sum fun _ c => c) ≤ p.totalDegree :=
          MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h1)
        have hle2 : (ab.2.sum fun _ c => c) ≤ q.totalDegree :=
          MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h2)
        have heq1 : Finsupp.degree ab.1 = p.totalDegree := by change (ab.1.sum fun _ c => c) = _; omega
        have heq2 : Finsupp.degree ab.2 = q.totalDegree := by change (ab.2.sum fun _ c => c) = _; omega
        rw [MvPolynomial.coeff_homogeneousComponent, if_pos heq1,
          MvPolynomial.coeff_homogeneousComponent, if_pos heq2]
  have hd_mem : d ∈ (p * q).support := MvPolynomial.mem_support_iff.mpr (by
    rw [hcoeff_eq]; exact MvPolynomial.mem_support_iff.mp hd)
  calc p.totalDegree + q.totalDegree = (d.sum fun _ c => c) := hd_deg.symm
    _ ≤ (p * q).totalDegree := MvPolynomial.le_totalDegree hd_mem

/-- Partial derivative strictly lowers total degree whenever it is nonzero. -/
lemma totalDegree_pderiv_lt {σ k : Type*} [Fintype σ] [CommRing k]
    {j : σ} {f : MvPolynomial σ k} (hpd : MvPolynomial.pderiv j f ≠ 0) :
    (MvPolynomial.pderiv j f).totalDegree < f.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  obtain ⟨e, he, he_eq⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hpd)
    (fun e => e.sum fun _ c => c)
  rw [he_eq]
  have he_nz := MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.coeff_pderiv] at he_nz
  have hf_nz : MvPolynomial.coeff (e + Finsupp.single j 1) f ≠ 0 := left_ne_zero_of_mul he_nz
  have hle : ((e + Finsupp.single j 1).sum fun _ c => c) ≤ f.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hf_nz)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle ⊢
  have hsum_add : ∑ i : σ, (e + Finsupp.single j 1 : σ →₀ ℕ) i = (∑ i : σ, e i) + 1 := by
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  omega

lemma cardinal_algSubfieldInC_le_aleph0 (F : Subfield ℂ) (hF : Cardinal.mk F ≤ Cardinal.aleph0) :
    Cardinal.mk (algSubfieldInC F) ≤ Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic F (algIntermediateInC F) := isAlgebraic_algIntermediateInC F
  have hcard : Cardinal.mk (algSubfieldInC F) = Cardinal.mk (algIntermediateInC F) := rfl
  rw [hcard]
  calc Cardinal.mk (algIntermediateInC F)
      ≤ max (Cardinal.mk F) Cardinal.aleph0 := Algebra.IsAlgebraic.cardinalMk_le_max F (algIntermediateInC F)
    _ ≤ Cardinal.aleph0 := max_le hF le_rfl

/-- Given a finite set `S ⊆ ℂ`, there exists a countable subfield `k₀ ≤ ℂ` containing `S`,
closed under algebraicity in `ℂ`, together with `s` elements `a : Fin s → ℂ` algebraically
independent over `k₀` (i.e. `MvPolynomial.aeval a : MvPolynomial (Fin s) k₀ →ₐ[k₀] ℂ` is injective). -/
lemma exists_baseField_and_transcendental (S : Finset ℂ) (s : ℕ) :
    ∃ (k0 : Subfield ℂ) (a : Fin s → ℂ),
      (∀ x ∈ S, x ∈ k0) ∧
      (∀ z : ℂ, IsAlgebraic k0 z → z ∈ k0) ∧
      Function.Injective (MvPolynomial.aeval a : MvPolynomial (Fin s) k0 →ₐ[k0] ℂ) := by
  classical
  let F0 : Subfield ℂ := Subfield.closure (S : Set ℂ)
  have hF0_card : Cardinal.mk F0 ≤ Cardinal.aleph0 :=
    cardinal_subfield_closure_le_aleph0 (S : Set ℂ) (le_of_lt (S.finite_toSet.lt_aleph0))
  let k0 : Subfield ℂ := algSubfieldInC F0
  have hk0_card : Cardinal.mk k0 ≤ Cardinal.aleph0 := cardinal_algSubfieldInC_le_aleph0 F0 hF0_card
  have hk0_S : ∀ x ∈ S, x ∈ k0 := fun x hx => le_algSubfieldInC F0 (Subfield.subset_closure hx)
  have hk0_cl : ∀ z : ℂ, IsAlgebraic k0 z → z ∈ k0 := fun _ hz => algSubfieldInC_closed F0 hz
  have htrans : ∀ n : ℕ, ∃ a : Fin n → ℂ,
      Function.Injective (MvPolynomial.aeval a : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      intro p q hpq
      have h0 : ∀ P : MvPolynomial (Fin 0) k0, P = C (MvPolynomial.constantCoeff P) := fun P =>
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_eq_zero.mpr fun s _ => ?_
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          simp)
      rw [h0 p, h0 q] at hpq ⊢
      simp only [MvPolynomial.aeval_C] at hpq
      exact congrArg C (Subtype.ext hpq)
    | succ n ih =>
      obtain ⟨a, ha_inj⟩ := ih
      let E : Subfield ℂ := Subfield.closure ((k0 : Set ℂ) ∪ Set.range a)
      have hE_card : Cardinal.mk E ≤ Cardinal.aleph0 := by
        refine cardinal_subfield_closure_le_aleph0 _ ?_
        calc Cardinal.mk (((k0 : Set ℂ) ∪ Set.range a : Set ℂ))
            ≤ Cardinal.mk (k0 : Set ℂ) + Cardinal.mk (Set.range a) := Cardinal.mk_union_le _ _
          _ ≤ Cardinal.aleph0 + Cardinal.aleph0 := add_le_add hk0_card
              (le_of_lt ((Set.finite_range a).lt_aleph0))
          _ = Cardinal.aleph0 := Cardinal.add_eq_self le_rfl
      let Ealg : Subfield ℂ := algSubfieldInC E
      have hEalg_lt : Cardinal.mk Ealg < Cardinal.mk ℂ := by
        calc Cardinal.mk Ealg ≤ Cardinal.aleph0 := cardinal_algSubfieldInC_le_aleph0 E hE_card
          _ < Cardinal.continuum := Cardinal.aleph0_lt_continuum
          _ = Cardinal.mk ℂ := Cardinal.mk_complex.symm
      have hex_c : ∃ c : ℂ, c ∉ (Ealg : Set ℂ) := by
        by_contra hall
        push Not at hall
        have hle : Cardinal.mk ℂ ≤ Cardinal.mk Ealg := by
          have : (Set.univ : Set ℂ) ⊆ (Ealg : Set ℂ) := fun x _ => hall x
          simpa using Cardinal.mk_le_mk_of_subset this
        exact not_le_of_gt hEalg_lt hle
      obtain ⟨c, hc⟩ := hex_c
      refine ⟨Fin.cons c a, ?_⟩
      intro p q hpq
      have hdiff : MvPolynomial.aeval (Fin.cons c a) (p - q) = 0 := by
        rw [map_sub, hpq, sub_self]
      suffices h0 : p - q = 0 from sub_eq_zero.mp h0
      let P : Polynomial (MvPolynomial (Fin n) k0) := MvPolynomial.finSuccEquiv k0 n (p - q)
      let evA : MvPolynomial (Fin n) k0 →+* E :=
        MvPolynomial.eval₂Hom
          (RingHom.codRestrict (algebraMap k0 ℂ) E.toSubring fun x =>
            Subfield.subset_closure (Or.inl x.2))
          (fun i => ⟨a i, Subfield.subset_closure (Or.inr ⟨i, rfl⟩)⟩)
      have hevA_val : ∀ f : MvPolynomial (Fin n) k0, (evA f : ℂ) = MvPolynomial.aeval a f := by
        intro f
        let φ : MvPolynomial (Fin n) k0 →+* ℂ := E.subtype.comp evA
        have hEq : φ = (MvPolynomial.aeval a : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ).toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro x; simp [φ, evA]
          · intro i; simp [φ, evA]
        exact RingHom.congr_fun hEq f
      have hevA_inj : Function.Injective evA := fun f g hfg =>
        ha_inj (by rw [← hevA_val, ← hevA_val, hfg])
      let PE : Polynomial E := P.map evA
      have hPE_root : Polynomial.aeval c PE = 0 := by
        -- Show aeval c (P.map evA) = MvPolynomial.aeval (Fin.cons c a) (p - q)
        have h1 : Polynomial.aeval c PE =
            Polynomial.eval c (P.map (MvPolynomial.aeval a : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ).toRingHom) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map]
          have hcomp : (algebraMap E ℂ).comp evA =
              (MvPolynomial.aeval a : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ).toRingHom :=
            RingHom.ext fun f => hevA_val f
          rw [hcomp]
        have h2 : Polynomial.eval c (P.map (MvPolynomial.aeval a : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ).toRingHom) =
            MvPolynomial.aeval (Fin.cons c a) (p - q) := by
          let lhsH : MvPolynomial (Fin (n + 1)) k0 →+* ℂ :=
            (Polynomial.evalRingHom c).comp
              ((Polynomial.mapRingHom (MvPolynomial.aeval a : MvPolynomial (Fin n) k0 →ₐ[k0] ℂ).toRingHom).comp
                (MvPolynomial.finSuccEquiv k0 n).toRingHom)
          have hEq : lhsH = (MvPolynomial.aeval (Fin.cons c a) : MvPolynomial (Fin (n + 1)) k0 →ₐ[k0] ℂ).toRingHom := by
            apply MvPolynomial.ringHom_ext
            · intro x
              change Polynomial.eval c (Polynomial.map _ ((MvPolynomial.finSuccEquiv k0 n) (algebraMap k0 _ x))) = _
              rw [AlgEquiv.commutes]
              change Polynomial.eval c (Polynomial.map _ (Polynomial.C (MvPolynomial.C x))) = _
              simp
            · intro j; refine Fin.cases ?_ (fun i => ?_) j
              · change Polynomial.eval c (Polynomial.map _ ((MvPolynomial.finSuccEquiv k0 n) (X 0))) = _
                rw [MvPolynomial.finSuccEquiv_X_zero]; simp
              · change Polynomial.eval c (Polynomial.map _ ((MvPolynomial.finSuccEquiv k0 n) (X i.succ))) = _
                rw [MvPolynomial.finSuccEquiv_X_succ]; simp
          exact RingHom.congr_fun hEq (p - q)
        rw [h1, h2, hdiff]
      have hPE0 : PE = 0 := by
        by_contra hne
        have halg : IsAlgebraic E c := ⟨PE, hne, hPE_root⟩
        exact hc ((mem_algSubfieldInC_iff E c).mpr halg.isIntegral)
      have hP0 : P = 0 := Polynomial.map_injective evA hevA_inj (by simpa [PE] using hPE0)
      exact (MvPolynomial.finSuccEquiv k0 n).injective (by simpa [P] using hP0)
  obtain ⟨a, ha⟩ := htrans s
  exact ⟨k0, a, hk0_S, hk0_cl, ha⟩

/-! ### Ring Derivations, Extensions to Finite Extensions, and Nilpotent Kernels -/

/-- A plain ring derivation on a commutative ring `R` (additive + Leibniz rule). -/
structure RingDeriv (R : Type*) [CommRing R] where
  toFun : R → R
  map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y
  map_mul' : ∀ x y, toFun (x * y) = toFun x * y + x * toFun y

instance {R : Type*} [CommRing R] : FunLike (RingDeriv R) R R where
  coe := RingDeriv.toFun
  coe_injective := fun f g h => by cases f; cases g; congr

namespace RingDeriv

variable {R : Type*} [CommRing R]

protected lemma map_add (D : RingDeriv R) (x y : R) : D (x + y) = D x + D y := D.map_add' x y
protected lemma map_mul (D : RingDeriv R) (x y : R) : D (x * y) = D x * y + x * D y := D.map_mul' x y

protected lemma map_zero (D : RingDeriv R) : D 0 = 0 := by
  have h := D.map_add 0 0
  rw [add_zero] at h
  linear_combination -h

protected lemma map_one (D : RingDeriv R) : D 1 = 0 := by
  have h := D.map_mul 1 1
  rw [one_mul, mul_one] at h
  linear_combination -h

protected lemma map_neg (D : RingDeriv R) (x : R) : D (-x) = -D x := by
  have h := D.map_add x (-x)
  rw [add_neg_cancel, D.map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

protected lemma map_sub (D : RingDeriv R) (x y : R) : D (x - y) = D x - D y := by
  rw [sub_eq_add_neg, D.map_add, D.map_neg, sub_eq_add_neg]

protected lemma map_natCast (D : RingDeriv R) (n : ℕ) : D (n : R) = 0 := by
  induction n with
  | zero => simpa using D.map_zero
  | succ n ih => rw [Nat.cast_succ, D.map_add, ih, D.map_one, add_zero]

protected lemma map_pow (D : RingDeriv R) (x : R) (n : ℕ) : D (x ^ n) = (n : R) * x ^ (n - 1) * D x := by
  induction n with
  | zero => simp [D.map_one]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [pow_succ, D.map_mul, ih]
      simp only [Nat.add_sub_cancel, Nat.cast_succ, pow_succ]
      ring

protected lemma map_sum {ι : Type*} (D : RingDeriv R) (s : Finset ι) (f : ι → R) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D.map_add, ih]

/-- Commutator `[D₁, D₂]` of two ring derivations is a ring derivation. -/
def comm (D1 D2 : RingDeriv R) : RingDeriv R where
  toFun := fun x => D1 (D2 x) - D2 (D1 x)
  map_add' := fun x y => by simp only [D1.map_add, D2.map_add]; ring
  map_mul' := fun x y => by
    simp only [D1.map_mul, D2.map_mul, D1.map_add, D2.map_add]
    ring

/-- Lift a `RingDeriv` from a domain `A` to `FractionRing A` via the quotient rule. -/
lemma exists_liftFractionRing {A : Type*} [CommRing A] [IsDomain A] (D : RingDeriv A) :
    ∃ D' : RingDeriv (FractionRing A),
      ∀ a : A, D' (algebraMap A (FractionRing A) a) = algebraMap A (FractionRing A) (D a) := by
  classical
  let K := FractionRing A
  let ι : A →+* K := algebraMap A K
  have hι_ne : ∀ b ∈ nonZeroDivisors A, ι b ≠ 0 := fun b hb => by
    intro h0; exact nonZeroDivisors.ne_zero hb (IsFractionRing.injective A K (by rwa [map_zero]))
  let rep (x : K) : A × nonZeroDivisors A :=
    (IsLocalization.mk'_surjective (nonZeroDivisors A) x).choose
  have hrep (x : K) : IsLocalization.mk' K (rep x).1 (rep x).2 = x :=
    (IsLocalization.mk'_surjective (nonZeroDivisors A) x).choose_spec
  have hval (x : K) : x = ι (rep x).1 * (ι (rep x).2)⁻¹ := by
    nth_rw 1 [← hrep x]
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    have hinv : IsLocalization.mk' K (1 : A) (rep x).2 = (ι (rep x).2)⁻¹ := by
      apply mul_left_cancel₀ (hι_ne _ (rep x).2.2)
      rw [mul_inv_cancel₀ (hι_ne _ (rep x).2.2), ← IsLocalization.mk'_one (M := nonZeroDivisors A) K (rep x).2,
        ← IsLocalization.mk'_mul, mul_one, one_mul, IsLocalization.mk'_self']
    rw [hinv]
  let f (a : A) (b : nonZeroDivisors A) : K :=
    (ι (D a) * ι b - ι a * ι (D b)) * (ι b * ι b)⁻¹
  have hf_wd : ∀ (a1 a2 : A) (b1 b2 : nonZeroDivisors A),
      ι a1 * (ι b1)⁻¹ = ι a2 * (ι b2)⁻¹ → f a1 b1 = f a2 b2 := by
    intro a1 a2 b1 b2 h
    have hb1 : ι b1 ≠ 0 := hι_ne b1 b1.2
    have hb2 : ι b2 ≠ 0 := hι_ne b2 b2.2
    have hmul : a1 * b2 = a2 * b1 := by
      apply IsFractionRing.injective A K
      simp only [map_mul]
      have h1 := congrArg (· * (ι b1 * ι b2)) h
      have h2 : ι a1 * (ι b1)⁻¹ * (ι b1 * ι b2) = ι a1 * ι b2 := by
        calc ι a1 * (ι b1)⁻¹ * (ι b1 * ι b2) = ι a1 * ((ι b1)⁻¹ * ι b1) * ι b2 := by ring
          _ = ι a1 * 1 * ι b2 := by rw [inv_mul_cancel₀ hb1]
          _ = ι a1 * ι b2 := by ring
      have h3 : ι a2 * (ι b2)⁻¹ * (ι b1 * ι b2) = ι a2 * ι b1 := by
        calc ι a2 * (ι b2)⁻¹ * (ι b1 * ι b2) = ι a2 * ((ι b2)⁻¹ * ι b2) * ι b1 := by ring
          _ = ι a2 * 1 * ι b1 := by rw [inv_mul_cancel₀ hb2]
          _ = ι a2 * ι b1 := by ring
      rwa [h2, h3] at h1
    have hd := congrArg D hmul
    rw [D.map_mul, D.map_mul] at hd
    have hdK := congrArg ι hd
    simp only [map_add, map_mul] at hdK
    have hmulK : ι a1 * ι b2 = ι a2 * ι b1 := by
      have := congrArg ι hmul; simpa [map_mul] using this
    dsimp only [f]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero hb1 hb1) (mul_ne_zero hb2 hb2)]
    linear_combination ι b1 * ι b2 * hdK - (ι (D b1) * ι b2 + ι b1 * ι (D b2)) * hmulK
  refine ⟨
    { toFun := fun x => f (rep x).1 (rep x).2
      map_add' := fun x y => ?_
      map_mul' := fun x y => ?_ }, ?_⟩
  · let a1 := (rep x).1; let b1 := (rep x).2
    let a2 := (rep y).1; let b2 := (rep y).2
    have hb1 : ι b1 ≠ 0 := hι_ne b1 b1.2
    have hb2 : ι b2 ≠ 0 := hι_ne b2 b2.2
    have hxy : ι (rep (x + y)).1 * (ι (rep (x + y)).2)⁻¹ =
        ι (a1 * b2 + a2 * b1) * (ι (b1 * b2))⁻¹ := by
      rw [← hval (x + y), hval x, hval y]
      change ι a1 * (ι b1)⁻¹ + ι a2 * (ι b2)⁻¹ = ι (a1 * b2 + a2 * b1) * (ι (b1 * b2))⁻¹
      rw [map_add, map_mul, map_mul, map_mul]
      apply mul_right_cancel₀ (mul_ne_zero hb1 hb2)
      calc (ι a1 * (ι b1)⁻¹ + ι a2 * (ι b2)⁻¹) * (ι b1 * ι b2)
          = ι a1 * ((ι b1)⁻¹ * ι b1) * ι b2 + ι a2 * ((ι b2)⁻¹ * ι b2) * ι b1 := by ring
        _ = ι a1 * 1 * ι b2 + ι a2 * 1 * ι b1 := by rw [inv_mul_cancel₀ hb1, inv_mul_cancel₀ hb2]
        _ = (ι a1 * ι b2 + ι a2 * ι b1) * 1 := by ring
        _ = (ι a1 * ι b2 + ι a2 * ι b1) * ((ι b1 * ι b2)⁻¹ * (ι b1 * ι b2)) := by
            rw [inv_mul_cancel₀ (mul_ne_zero hb1 hb2)]
        _ = (ι a1 * ι b2 + ι a2 * ι b1) * (ι b1 * ι b2)⁻¹ * (ι b1 * ι b2) := by ring
    rw [hf_wd _ _ _ (b1 * b2) hxy]
    change f (a1 * b2 + a2 * b1) (b1 * b2) = f a1 b1 + f a2 b2
    dsimp only [f]
    rw [Submonoid.coe_mul, D.map_add, D.map_mul, D.map_mul, D.map_mul]
    simp only [map_add, map_mul]
    have hne12 : ι b1 * ι b2 * (ι b1 * ι b2) ≠ 0 := mul_ne_zero (mul_ne_zero hb1 hb2) (mul_ne_zero hb1 hb2)
    apply mul_right_cancel₀ hne12
    calc ((ι (D a1) * ι b2 + ι a1 * ι (D b2) + (ι (D a2) * ι b1 + ι a2 * ι (D b1))) * (ι b1 * ι b2) -
            (ι a1 * ι b2 + ι a2 * ι b1) * (ι (D b1) * ι b2 + ι b1 * ι (D b2))) *
            (ι b1 * ι b2 * (ι b1 * ι b2))⁻¹ * (ι b1 * ι b2 * (ι b1 * ι b2))
        = (ι (D a1) * ι b2 + ι a1 * ι (D b2) + (ι (D a2) * ι b1 + ι a2 * ι (D b1))) * (ι b1 * ι b2) -
            (ι a1 * ι b2 + ι a2 * ι b1) * (ι (D b1) * ι b2 + ι b1 * ι (D b2)) := by
            rw [mul_assoc, inv_mul_cancel₀ hne12, mul_one]
      _ = (ι (D a1) * ι b1 - ι a1 * ι (D b1)) * 1 * (ι b2 * ι b2) +
            (ι (D a2) * ι b2 - ι a2 * ι (D b2)) * 1 * (ι b1 * ι b1) := by ring
      _ = (ι (D a1) * ι b1 - ι a1 * ι (D b1)) * ((ι b1 * ι b1)⁻¹ * (ι b1 * ι b1)) * (ι b2 * ι b2) +
            (ι (D a2) * ι b2 - ι a2 * ι (D b2)) * ((ι b2 * ι b2)⁻¹ * (ι b2 * ι b2)) * (ι b1 * ι b1) := by
            rw [inv_mul_cancel₀ (mul_ne_zero hb1 hb1), inv_mul_cancel₀ (mul_ne_zero hb2 hb2)]
      _ = ((ι (D a1) * ι b1 - ι a1 * ι (D b1)) * (ι b1 * ι b1)⁻¹ +
            (ι (D a2) * ι b2 - ι a2 * ι (D b2)) * (ι b2 * ι b2)⁻¹) *
            (ι b1 * ι b2 * (ι b1 * ι b2)) := by ring
  · let a1 := (rep x).1; let b1 := (rep x).2
    let a2 := (rep y).1; let b2 := (rep y).2
    have hb1 : ι b1 ≠ 0 := hι_ne b1 b1.2
    have hb2 : ι b2 ≠ 0 := hι_ne b2 b2.2
    have hxy : ι (rep (x * y)).1 * (ι (rep (x * y)).2)⁻¹ =
        ι (a1 * a2) * (ι (b1 * b2))⁻¹ := by
      rw [← hval (x * y), hval x, hval y]
      change (ι a1 * (ι b1)⁻¹) * (ι a2 * (ι b2)⁻¹) = ι (a1 * a2) * (ι (b1 * b2))⁻¹
      rw [map_mul, map_mul]
      apply mul_right_cancel₀ (mul_ne_zero hb1 hb2)
      calc (ι a1 * (ι b1)⁻¹) * (ι a2 * (ι b2)⁻¹) * (ι b1 * ι b2)
          = ι a1 * ι a2 * ((ι b1)⁻¹ * ι b1) * ((ι b2)⁻¹ * ι b2) := by ring
        _ = ι a1 * ι a2 * 1 * 1 := by rw [inv_mul_cancel₀ hb1, inv_mul_cancel₀ hb2]
        _ = ι a1 * ι a2 * 1 := by ring
        _ = ι a1 * ι a2 * ((ι b1 * ι b2)⁻¹ * (ι b1 * ι b2)) := by
            rw [inv_mul_cancel₀ (mul_ne_zero hb1 hb2)]
        _ = ι a1 * ι a2 * (ι b1 * ι b2)⁻¹ * (ι b1 * ι b2) := by ring
    rw [hf_wd _ _ _ (b1 * b2) hxy]
    change f (a1 * a2) (b1 * b2) = f a1 b1 * y + x * f a2 b2
    rw [hval x, hval y]
    change f (a1 * a2) (b1 * b2) = f a1 b1 * (ι a2 * (ι b2)⁻¹) + (ι a1 * (ι b1)⁻¹) * f a2 b2
    dsimp only [f]
    rw [Submonoid.coe_mul, D.map_mul, D.map_mul]
    simp only [map_add, map_mul]
    have hne12 : ι b1 * ι b2 * (ι b1 * ι b2) ≠ 0 := mul_ne_zero (mul_ne_zero hb1 hb2) (mul_ne_zero hb1 hb2)
    apply mul_right_cancel₀ hne12
    calc ((ι (D a1) * ι a2 + ι a1 * ι (D a2)) * (ι b1 * ι b2) -
            ι a1 * ι a2 * (ι (D b1) * ι b2 + ι b1 * ι (D b2))) *
            (ι b1 * ι b2 * (ι b1 * ι b2))⁻¹ * (ι b1 * ι b2 * (ι b1 * ι b2))
        = (ι (D a1) * ι a2 + ι a1 * ι (D a2)) * (ι b1 * ι b2) -
            ι a1 * ι a2 * (ι (D b1) * ι b2 + ι b1 * ι (D b2)) := by
            rw [mul_assoc, inv_mul_cancel₀ hne12, mul_one]
      _ = (ι (D a1) * ι b1 - ι a1 * ι (D b1)) * ι a2 * 1 * 1 * ι b2 +
            ι a1 * (ι (D a2) * ι b2 - ι a2 * ι (D b2)) * 1 * 1 * ι b1 := by ring
      _ = (ι (D a1) * ι b1 - ι a1 * ι (D b1)) * ι a2 * ((ι b1 * ι b1)⁻¹ * (ι b1 * ι b1)) *
            ((ι b2)⁻¹ * ι b2) * ι b2 +
            ι a1 * (ι (D a2) * ι b2 - ι a2 * ι (D b2)) * ((ι b1)⁻¹ * ι b1) *
            ((ι b2 * ι b2)⁻¹ * (ι b2 * ι b2)) * ι b1 := by
            rw [inv_mul_cancel₀ (mul_ne_zero hb1 hb1), inv_mul_cancel₀ hb2,
              inv_mul_cancel₀ hb1, inv_mul_cancel₀ (mul_ne_zero hb2 hb2)]
      _ = ((ι (D a1) * ι b1 - ι a1 * ι (D b1)) * (ι b1 * ι b1)⁻¹ * (ι a2 * (ι b2)⁻¹) +
            ι a1 * (ι b1)⁻¹ * ((ι (D a2) * ι b2 - ι a2 * ι (D b2)) * (ι b2 * ι b2)⁻¹)) *
            (ι b1 * ι b2 * (ι b1 * ι b2)) := by ring
  · intro a
    have ha : ι (rep (ι a)).1 * (ι (rep (ι a)).2)⁻¹ = ι a * (ι (1 : nonZeroDivisors A))⁻¹ := by
      rw [← hval (ι a)]
      simp
    change f (rep (ι a)).1 (rep (ι a)).2 = ι (D a)
    rw [hf_wd _ _ _ 1 ha]
    simp [f, D.map_one]

def liftFractionRing {A : Type*} [CommRing A] [IsDomain A] (D : RingDeriv A) :
    RingDeriv (FractionRing A) :=
  Classical.choose (exists_liftFractionRing D)

lemma liftFractionRing_algebraMap {A : Type*} [CommRing A] [IsDomain A]
    (D : RingDeriv A) (a : A) :
    D.liftFractionRing (algebraMap A (FractionRing A) a) =
      algebraMap A (FractionRing A) (D a) :=
  Classical.choose_spec (exists_liftFractionRing D) a

/-- Apply a derivation `D` coefficientwise to a polynomial `P : Polynomial K`. -/
def mapPoly {K : Type*} [CommRing K] (D : RingDeriv K) (P : Polynomial K) : Polynomial K :=
  ∑ i ∈ P.support, Polynomial.monomial i (D (P.coeff i))

lemma coeff_mapPoly {K : Type*} [CommRing K] (D : RingDeriv K) (P : Polynomial K) (i : ℕ) :
    (D.mapPoly P).coeff i = D (P.coeff i) := by
  classical
  rw [mapPoly, Polynomial.finsetSum_coeff]
  by_cases hi : i ∈ P.support
  · rw [Finset.sum_eq_single i]
    · rw [Polynomial.coeff_monomial, if_pos rfl]
    · intro j _ hji; rw [Polynomial.coeff_monomial, if_neg hji]
    · intro h; exact (h hi).elim
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hi, D.map_zero]
    · intro j hj; rw [Polynomial.coeff_monomial, if_neg (fun h => by subst h; exact hi hj)]

lemma mapPoly_add {K : Type*} [CommRing K] (D : RingDeriv K) (P Q : Polynomial K) :
    D.mapPoly (P + Q) = D.mapPoly P + D.mapPoly Q := by
  ext i; simp [coeff_mapPoly, D.map_add]

lemma mapPoly_mul {K : Type*} [CommRing K] (D : RingDeriv K) (P Q : Polynomial K) :
    D.mapPoly (P * Q) = D.mapPoly P * Q + P * D.mapPoly Q := by
  ext i
  simp only [coeff_mapPoly, Polynomial.coeff_add, Polynomial.coeff_mul, D.map_sum, D.map_mul,
    Finset.sum_add_distrib]

lemma natDegree_mapPoly_lt_of_monic {K : Type*} [CommRing K] (D : RingDeriv K) {P : Polynomial K}
    (hPm : P.Monic) (hP0 : 0 < P.natDegree) :
    (D.mapPoly P).natDegree < P.natDegree := by
  by_cases h0 : D.mapPoly P = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hP0
  · refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_mapPoly]
    by_cases heq : m = P.natDegree
    · subst heq; rw [← Polynomial.leadingCoeff, hPm.leadingCoeff, D.map_one]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), D.map_zero]

/-- Chain rule for any extension `D̃ : L → L` of `D : K → K`:
`D̃ (aeval x P) = aeval x (D.mapPoly P) + aeval x P.derivative * D̃ x`. -/
lemma map_aeval {K L : Type*} [Field K] [Field L] [Algebra K L]
    (D : RingDeriv K) (D' : RingDeriv L)
    (hext : ∀ c : K, D' (algebraMap K L c) = algebraMap K L (D c))
    (P : Polynomial K) (x : L) :
    D' (Polynomial.aeval x P) =
      Polynomial.aeval x (D.mapPoly P) + Polynomial.aeval x P.derivative * D' x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, D'.map_add, D.mapPoly_add, ihp, ihq]
    ring
  | monomial n c =>
    have hmp : D.mapPoly (Polynomial.monomial n c) = Polynomial.monomial n (D c) := by
      ext i
      rw [coeff_mapPoly, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      split_ifs
      · rfl
      · exact D.map_zero
    rw [hmp, Polynomial.derivative_monomial]
    simp only [Polynomial.aeval_monomial, D'.map_mul, hext, D'.map_pow]
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.cast_succ, Nat.add_sub_cancel, map_mul, map_add, map_natCast, map_one]
      ring

/-- Extend a ring derivation `D : K → K` (char 0) to any finite field extension `L / K`. -/
lemma exists_extend_finite {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (D : RingDeriv K) :
    ∃ D' : RingDeriv L, ∀ c : K, D' (algebraMap K L c) = algebraMap K L (D c) := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element K L
  let μ : Polynomial K := minpoly K θ
  have hμ_deriv_ne : Polynomial.aeval θ μ.derivative ≠ 0 := by
    intro h0
    have hdvd : μ ∣ μ.derivative := minpoly.dvd K θ h0
    have hμ_deg : 0 < μ.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral θ)
    have hμ'_ne : μ.derivative ≠ 0 := by
      intro h'; exact absurd (Polynomial.derivative_eq_zero.mp h') (by omega)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hμ'_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : μ.natDegree ≠ 0)
    omega
  let cθ : L := -(Polynomial.aeval θ (D.mapPoly μ)) / Polynomial.aeval θ μ.derivative
  let dPoly (P : Polynomial K) : L :=
    Polynomial.aeval θ (D.mapPoly P) + Polynomial.aeval θ P.derivative * cθ
  have hdPoly_add : ∀ P Q, dPoly (P + Q) = dPoly P + dPoly Q := fun P Q => by
    simp only [dPoly, D.mapPoly_add, map_add]; ring
  have hdPoly_mul : ∀ P Q, dPoly (P * Q) =
      dPoly P * Polynomial.aeval θ Q + Polynomial.aeval θ P * dPoly Q := fun P Q => by
    simp only [dPoly, D.mapPoly_mul, Polynomial.derivative_mul, map_add, map_mul]; ring
  have hdPoly_μ : dPoly μ = 0 := by
    simp only [dPoly, cθ]
    field_simp [hμ_deriv_ne]
    ring
  have hdPoly_eq : ∀ P Q : Polynomial K, Polynomial.aeval θ P = Polynomial.aeval θ Q →
      dPoly P = dPoly Q := by
    intro P Q hPQ
    have hsub : Polynomial.aeval θ (P - Q) = 0 := by rw [map_sub, hPQ, sub_self]
    obtain ⟨R, hR⟩ := minpoly.dvd K θ hsub
    have h0 : dPoly (P - Q) = 0 := by
      rw [hR, hdPoly_mul, hdPoly_μ, minpoly.aeval, zero_mul, zero_mul, add_zero]
    have hadd := hdPoly_add (P - Q) Q
    rw [sub_add_cancel, h0, zero_add] at hadd
    exact hadd
  -- Every x : L is in the range of Polynomial.aeval θ (since K⟮θ⟯ = ⊤ and θ is integral)
  have hsurj : ∀ x : L, ∃ P : Polynomial K, Polynomial.aeval θ P = x := by
    intro x
    have hx : x ∈ (IntermediateField.adjoin K ({θ} : Set L)).toSubalgebra := by
      change x ∈ IntermediateField.adjoin K ({θ} : Set L)
      rw [hθ]; exact IntermediateField.mem_top
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral θ).isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval K θ] at hx
    exact hx
  let rep (x : L) : Polynomial K := Classical.choose (hsurj x)
  have hrep (x : L) : Polynomial.aeval θ (rep x) = x := Classical.choose_spec (hsurj x)
  refine ⟨⟨fun x => dPoly (rep x), ?_, ?_⟩, ?_⟩
  · intro x y
    have hEq : Polynomial.aeval θ (rep (x + y)) = Polynomial.aeval θ (rep x + rep y) := by
      rw [map_add, hrep, hrep, hrep]
    rw [hdPoly_eq _ _ hEq, hdPoly_add]
  · intro x y
    have hEq : Polynomial.aeval θ (rep (x * y)) = Polynomial.aeval θ (rep x * rep y) := by
      rw [map_mul, hrep, hrep, hrep]
    rw [hdPoly_eq _ _ hEq, hdPoly_mul, hrep, hrep]
  · intro c
    change dPoly (rep (algebraMap K L c)) = algebraMap K L (D c)
    have hEq : Polynomial.aeval θ (rep (algebraMap K L c)) = Polynomial.aeval θ (Polynomial.C c) := by
      rw [hrep, Polynomial.aeval_C]
    rw [hdPoly_eq _ _ hEq]
    have hC : D.mapPoly (Polynomial.C c) = Polynomial.C (D c) := by
      ext i
      rw [coeff_mapPoly, Polynomial.coeff_C, Polynomial.coeff_C]
      split_ifs
      · rfl
      · exact D.map_zero
    simp [dPoly, hC]

/-- Uniqueness / vanishing of a derivation on a finite extension of a char-0 field `K` that vanishes on `K`. -/
lemma eq_zero_of_algebraMap_eq_zero {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (D' : RingDeriv L)
    (hK : ∀ c : K, D' (algebraMap K L c) = 0) :
    ∀ x : L, D' x = 0 := by
  intro x
  let μ := minpoly K x
  have hμ_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hμ_deg : 0 < μ.natDegree := minpoly.natDegree_pos hμ_int
  have hμ'_ne : μ.derivative ≠ 0 := by
    intro h0; exact absurd (Polynomial.derivative_eq_zero.mp h0) (by omega)
  have hμ'_x : Polynomial.aeval x μ.derivative ≠ 0 := by
    intro h0
    have hdvd : μ ∣ μ.derivative := minpoly.dvd K x h0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hμ'_ne
    have hlt := Polynomial.natDegree_derivative_lt (by omega : μ.natDegree ≠ 0)
    omega
  let D0 : RingDeriv K := ⟨fun _ => 0, fun _ _ => by simp, fun _ _ => by simp⟩
  have hchain := map_aeval D0 D' (fun c => by rw [hK c]; change 0 = algebraMap K L 0; simp) μ x
  have hmp0 : D0.mapPoly μ = 0 := by ext i; rw [coeff_mapPoly, Polynomial.coeff_zero]; rfl
  rw [minpoly.aeval, D'.map_zero, hmp0, map_zero, zero_add] at hchain
  exact (mul_eq_zero.mp hchain.symm).resolve_left hμ'_x

/-- Two extensions of commuting derivations on `K` (char 0) to a finite extension `L / K` commute! -/
lemma comm_of_extend_finite {K L : Type*} [Field K] [CharZero K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {D1 D2 : RingDeriv K} {D1' D2' : RingDeriv L}
    (h1 : ∀ c : K, D1' (algebraMap K L c) = algebraMap K L (D1 c))
    (h2 : ∀ c : K, D2' (algebraMap K L c) = algebraMap K L (D2 c))
    (hcomm : ∀ c : K, D1 (D2 c) = D2 (D1 c)) :
    ∀ x : L, D1' (D2' x) = D2' (D1' x) := by
  intro x
  have h0 := eq_zero_of_algebraMap_eq_zero (K := K) (D1'.comm D2') (fun c => by
    change D1' (D2' (algebraMap K L c)) - D2' (D1' (algebraMap K L c)) = 0
    rw [h2, h1, h1, h2, hcomm, sub_self]) x
  exact sub_eq_zero.mp h0

end RingDeriv

/-! ### Nilpotent-Derivation Kernel Theorem for `K = Frac(k₀[t₀, ..., t_{s-1}])` -/

/-- If `u ∈ Frac(k₀[t₀, ..., t_{s-1}])` is annihilated by all partial derivatives `∂/∂t_j`,
then `u` comes from `k₀`. -/
lemma frac_mem_base_of_pderiv_zero {k0 : Type*} [Field k0] [CharZero k0] {s : ℕ}
    (dK : Fin s → RingDeriv (FractionRing (MvPolynomial (Fin s) k0)))
    (hdK : ∀ (j : Fin s) (p : MvPolynomial (Fin s) k0),
      dK j (algebraMap (MvPolynomial (Fin s) k0) (FractionRing (MvPolynomial (Fin s) k0)) p) =
        algebraMap _ _ (MvPolynomial.pderiv j p))
    {u : FractionRing (MvPolynomial (Fin s) k0)}
    (hu : ∀ j : Fin s, dK j u = 0) :
    ∃ c : k0, u = algebraMap (MvPolynomial (Fin s) k0) (FractionRing (MvPolynomial (Fin s) k0)) (C c) := by
  classical
  let R := MvPolynomial (Fin s) k0
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  -- Represent u = p / q with p, q ∈ R, q ≠ 0, and cancel all common irreducible factors in UFM R
  have hrel_card : ∀ {a b : Multiset R}, Multiset.Rel Associated a b → a.card = b.card := fun h => by
    induction h with
    | zero => rfl
    | cons _ _ ih => simp [ih]
  obtain ⟨⟨p0, q0, hq0_mem⟩, hrep0⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) u
  dsimp only at hrep0
  have hq0_ne : q0 ≠ 0 := nonZeroDivisors.ne_zero hq0_mem
  have hex_coprime : ∃ p q : R, q ≠ 0 ∧ ι p = u * ι q ∧
      ∀ π : R, Irreducible π → ¬ (π ∣ p ∧ π ∣ q) := by
    have haux : ∀ n : ℕ, ∀ p q : R, q ≠ 0 → (UniqueFactorizationMonoid.factors q).card = n →
        ι p = u * ι q → ∃ p' q' : R, q' ≠ 0 ∧ ι p' = u * ι q' ∧
          ∀ π : R, Irreducible π → ¬ (π ∣ p' ∧ π ∣ q') := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro p q hq hcard heq
        by_cases hex : ∃ π : R, Irreducible π ∧ π ∣ p ∧ π ∣ q
        · obtain ⟨π, hπ, ⟨p1, hp1⟩, ⟨q1, hq1⟩⟩ := hex
          have hq1_ne : q1 ≠ 0 := right_ne_zero_of_mul (hq1 ▸ hq)
          have hπ_ne : π ≠ 0 := hπ.ne_zero
          have heq1 : ι p1 = u * ι q1 := by
            have hπK : ι π ≠ 0 := fun h0 => hπ_ne (hι_inj (by simpa using h0))
            apply mul_left_cancel₀ hπK
            calc ι π * ι p1 = ι (π * p1) := (map_mul ι π p1).symm
              _ = ι p := by rw [← hp1]
              _ = u * ι q := heq
              _ = u * (ι π * ι q1) := by rw [hq1, map_mul]
              _ = ι π * (u * ι q1) := by ring
          have hcard_lt : (UniqueFactorizationMonoid.factors q1).card < n := by
            rw [← hcard, hq1]
            have hrel := UniqueFactorizationMonoid.factors_mul hπ_ne hq1_ne
            have hc_eq : (UniqueFactorizationMonoid.factors (π * q1)).card =
                (UniqueFactorizationMonoid.factors π).card + (UniqueFactorizationMonoid.factors q1).card := by
              rw [← Multiset.card_add]
              exact hrel_card hrel
            have hπ_pos : 1 ≤ (UniqueFactorizationMonoid.factors π).card := by
              by_contra h0
              have hmt : UniqueFactorizationMonoid.factors π = 0 :=
                Multiset.card_eq_zero.mp (by omega)
              have hpr := UniqueFactorizationMonoid.factors_prod hπ_ne
              rw [hmt, Multiset.prod_zero] at hpr
              exact hπ.not_isUnit (hpr.isUnit_iff.mp isUnit_one)
            omega
          exact ih _ hcard_lt p1 q1 hq1_ne rfl heq1
        · push Not at hex
          exact ⟨p, q, hq, heq, fun π hπ ⟨h1, h2⟩ => hex π hπ h1 h2⟩
    have heq0 : ι p0 = u * ι q0 := by
      have hspec := IsLocalization.mk'_spec' (S := K) (M := nonZeroDivisors R) p0 ⟨q0, hq0_mem⟩
      rw [hrep0] at hspec
      change ι q0 * u = ι p0 at hspec
      rw [← hspec, mul_comm]
    exact haux _ p0 q0 hq0_ne rfl heq0
  obtain ⟨p, q, hq_ne, hpq, hcop⟩ := hex_coprime
  -- For every j, dK j (ι p) = u * dK j (ι q), so (pderiv j p) * q = p * (pderiv j q)
  have hpd_rel : ∀ j : Fin s, MvPolynomial.pderiv j p * q = p * MvPolynomial.pderiv j q := by
    intro j
    apply hι_inj
    have h1 := congrArg (dK j) hpq
    rw [(dK j).map_mul, hu j, zero_mul, zero_add, hdK j p, hdK j q] at h1
    simp only [map_mul]
    calc ι (MvPolynomial.pderiv j p) * ι q = (u * ι (MvPolynomial.pderiv j q)) * ι q := by rw [h1]
      _ = (u * ι q) * ι (MvPolynomial.pderiv j q) := by ring
      _ = ι p * ι (MvPolynomial.pderiv j q) := by rw [← hpq]
  -- Helper: if pderiv j f = 0 for all j (char 0), then f = C (constantCoeff f)
  have hconst_of_pderiv0 : ∀ f : R, (∀ j : Fin s, MvPolynomial.pderiv j f = 0) →
      f = C (MvPolynomial.constantCoeff f) := by
    intro f hf
    ext d
    rw [MvPolynomial.coeff_C]
    split_ifs with hd
    · subst hd; rfl
    · have hex : ∃ j : Fin s, d j ≠ 0 := by
        by_contra hall; push Not at hall
        exact hd (Finsupp.ext fun j => (hall j).symm)
      obtain ⟨j, hj⟩ := hex
      let d' : Fin s →₀ ℕ := d - Finsupp.single j 1
      have h0 := congrArg (MvPolynomial.coeff d') (hf j)
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at h0
      have hadd : d' + Finsupp.single j 1 = d := by
        ext i
        by_cases hij : i = j
        · subst hij; simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [d', Finsupp.add_apply, Finsupp.tsub_apply, hij]
      rw [hadd] at h0
      have hdj_ne : ((d' j : k0) + 1) ≠ 0 := by
        have hval : d' j + 1 = d j := by
          simp only [d', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        have hcast : ((d' j : k0) + 1) = (d j : k0) := by
          rw [← Nat.cast_succ]
          exact congrArg (fun m : ℕ => (m : k0)) hval
        rw [hcast]
        exact Nat.cast_ne_zero.mpr hj
      exact (mul_eq_zero.mp h0).resolve_right hdj_ne
  -- For every j, q ∣ pderiv j q, hence pderiv j q = 0 (by totalDegree_mul_eq + totalDegree_pderiv_lt)
  have hpd_q0 : ∀ j : Fin s, MvPolynomial.pderiv j q = 0 := by
    intro j
    have hqdvd : q ∣ MvPolynomial.pderiv j q := by
      -- Since q ∣ p * pderiv j q and no irreducible divides both p and q, q ∣ pderiv j q
      have hdiv_prod : q ∣ p * MvPolynomial.pderiv j q :=
        ⟨MvPolynomial.pderiv j p, by rw [← hpd_rel j, mul_comm]⟩
      -- Induct on factors of q
      have hgen : ∀ n : ℕ, ∀ (a b : R), a ≠ 0 → (UniqueFactorizationMonoid.factors a).card = n →
          (∀ π : R, Irreducible π → ¬ (π ∣ p ∧ π ∣ a)) → a ∣ p * b → a ∣ b := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro a b ha hcard hca hdiv
          by_cases hau : IsUnit a
          · exact hau.dvd
          · obtain ⟨π, hπ, ⟨a1, ha1⟩⟩ := WfDvdMonoid.exists_irreducible_factor hau ha
            have ha1_ne : a1 ≠ 0 := right_ne_zero_of_mul (ha1 ▸ ha)
            have hπ_ndvd_p : ¬ π ∣ p := fun h => hca π hπ ⟨h, ⟨a1, ha1⟩⟩
            have hπ_dvd_pb : π ∣ p * b := (dvd_trans ⟨a1, ha1⟩ hdiv)
            have hπ_dvd_b : π ∣ b := (hπ.prime.dvd_or_dvd hπ_dvd_pb).resolve_left hπ_ndvd_p
            obtain ⟨b1, hb1⟩ := hπ_dvd_b
            have ha1_div : a1 ∣ p * b1 := by
              obtain ⟨r, hr⟩ := hdiv
              refine ⟨r, ?_⟩
              apply mul_left_cancel₀ hπ.ne_zero
              calc π * (p * b1) = p * (π * b1) := by ring
                _ = p * b := by rw [← hb1]
                _ = a * r := hr
                _ = π * (a1 * r) := by rw [ha1, mul_assoc]
            have hcard_lt : (UniqueFactorizationMonoid.factors a1).card < n := by
              rw [← hcard, ha1]
              have hrel := UniqueFactorizationMonoid.factors_mul hπ.ne_zero ha1_ne
              have hc_eq : (UniqueFactorizationMonoid.factors (π * a1)).card =
                  (UniqueFactorizationMonoid.factors π).card + (UniqueFactorizationMonoid.factors a1).card := by
                rw [← Multiset.card_add]
                exact hrel_card hrel
              have hπ_pos : 1 ≤ (UniqueFactorizationMonoid.factors π).card := by
                by_contra h0
                have hmt : UniqueFactorizationMonoid.factors π = 0 :=
                  Multiset.card_eq_zero.mp (by omega)
                have hpr := UniqueFactorizationMonoid.factors_prod hπ.ne_zero
                rw [hmt, Multiset.prod_zero] at hpr
                exact hπ.not_isUnit (hpr.isUnit_iff.mp isUnit_one)
              omega
            have hca1 : ∀ π' : R, Irreducible π' → ¬ (π' ∣ p ∧ π' ∣ a1) := fun π' hπ' ⟨h1, h2⟩ =>
              hca π' hπ' ⟨h1, h2.trans ⟨π, by rw [ha1, mul_comm]⟩⟩
            obtain ⟨c, hc⟩ := ih _ hcard_lt a1 b1 ha1_ne rfl hca1 ha1_div
            exact ⟨c, by rw [hb1, hc, ha1, mul_assoc]⟩
      exact hgen _ q (MvPolynomial.pderiv j q) hq_ne rfl hcop hdiv_prod
    by_contra hne
    obtain ⟨r, hr⟩ := hqdvd
    have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hne)
    have hdeg_eq : (MvPolynomial.pderiv j q).totalDegree = q.totalDegree + r.totalDegree := by
      rw [hr, totalDegree_mul_eq hq_ne hr_ne]
    have hdeg_lt : (MvPolynomial.pderiv j q).totalDegree < q.totalDegree :=
      totalDegree_pderiv_lt hne
    omega
  have hpd_p0 : ∀ j : Fin s, MvPolynomial.pderiv j p = 0 := by
    intro j
    have h1 := hpd_rel j
    rw [hpd_q0 j, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hq_ne
  have hpC := hconst_of_pderiv0 p hpd_p0
  have hqC := hconst_of_pderiv0 q hpd_q0
  have hqc_ne : MvPolynomial.constantCoeff q ≠ 0 := by
    intro h0; apply hq_ne; rw [hqC, h0, map_zero]
  refine ⟨MvPolynomial.constantCoeff p / MvPolynomial.constantCoeff q, ?_⟩
  have hqK : ι q ≠ 0 := fun h0 => hq_ne (hι_inj (by simpa using h0))
  apply mul_right_cancel₀ hqK
  have hpv : ι p = ι (C (MvPolynomial.constantCoeff p)) := congrArg ι hpC
  have hqv : ι q = ι (C (MvPolynomial.constantCoeff q)) := congrArg ι hqC
  rw [← hpq, hpv, hqv, ← map_mul, ← map_mul, div_mul_cancel₀ _ hqc_ne]

/-- Main Nilpotent-Derivation Kernel Theorem: if `L / K` is a finite extension of
`K = Frac(k₀[t₀, ..., t_{s-1}])` (`k₀ ≤ ℂ` closed under algebraicity in `ℂ`), `D̃_j` extend
`∂/∂t_j` to `L`, and `x ∈ L` satisfies `∀ j, (D̃_j)^[N] x = 0`, then `x` is the image of a
polynomial in `MvPolynomial (Fin s) k₀`! -/
theorem mem_mvPoly_of_nilpotent_derivs {k0 : Subfield ℂ}
    (hk0_cl : ∀ z : ℂ, IsAlgebraic k0 z → z ∈ k0)
    {s : ℕ} {L : Type*} [Field L] [Algebra (FractionRing (MvPolynomial (Fin s) k0)) L]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin s) k0)) L]
    (embL : L →+* ℂ)
    (hembL_k0 : ∀ c : k0,
      embL (algebraMap (FractionRing (MvPolynomial (Fin s) k0)) L
        (algebraMap (MvPolynomial (Fin s) k0) (FractionRing (MvPolynomial (Fin s) k0)) (C c))) = c)
    (dK : Fin s → RingDeriv (FractionRing (MvPolynomial (Fin s) k0)))
    (hdK : ∀ (j : Fin s) (p : MvPolynomial (Fin s) k0),
      dK j (algebraMap (MvPolynomial (Fin s) k0) (FractionRing (MvPolynomial (Fin s) k0)) p) =
        algebraMap (MvPolynomial (Fin s) k0) (FractionRing (MvPolynomial (Fin s) k0)) (MvPolynomial.pderiv j p))
    (dL : Fin s → RingDeriv L)
    (hdL : ∀ (j : Fin s) (c : FractionRing (MvPolynomial (Fin s) k0)),
      dL j (algebraMap (FractionRing (MvPolynomial (Fin s) k0)) L c) =
        algebraMap (FractionRing (MvPolynomial (Fin s) k0)) L (dK j c))
    {x : L} {N : ℕ} (hx : ∀ j : Fin s, (dL j)^[N] x = 0) :
    ∃ P : MvPolynomial (Fin s) k0,
      x = algebraMap (FractionRing (MvPolynomial (Fin s) k0)) L
        (algebraMap (MvPolynomial (Fin s) k0) (FractionRing (MvPolynomial (Fin s) k0)) P) := by
  classical
  let R := MvPolynomial (Fin s) k0
  let K := FractionRing R
  let ιR : R →+* K := algebraMap R K
  let ιK : K →+* L := algebraMap K L
  let t (j : Fin s) : L := ιK (ιR (X j))
  -- Commutativity of dK and dL
  have hcomm_K : ∀ (i j : Fin s) (c : K), dK i (dK j c) = dK j (dK i c) := by
    intro i j c
    -- First show pderiv i (pderiv j p) = pderiv j (pderiv i p) on R
    have hpd_comm : ∀ p : R, MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
        MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
      intro p
      ext d
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
        MvPolynomial.coeff_pderiv]
      by_cases hij : i = j
      · subst hij; rfl
      · rw [add_right_comm d (Finsupp.single j 1) (Finsupp.single i 1)]
        simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
        ring
    -- Lift commutator = 0 from R to K = FractionRing R
    obtain ⟨⟨p, q, hq⟩, hrep⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) c
    dsimp only at hrep
    have hqK : ιR q ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hq (IsFractionRing.injective R K (by rwa [map_zero]))
    have hc_eq : ιR p = c * ιR q := by
      have hspec := IsLocalization.mk'_spec' (S := K) (M := nonZeroDivisors R) p ⟨q, hq⟩
      rw [hrep] at hspec
      change ιR q * c = ιR p at hspec
      rw [← hspec, mul_comm]
    let Cij : RingDeriv K := (dK i).comm (dK j)
    have hC_R : ∀ r : R, Cij (ιR r) = 0 := fun r => by
      change dK i (dK j (ιR r)) - dK j (dK i (ιR r)) = 0
      rw [hdK j r, hdK i (MvPolynomial.pderiv j r), hdK i r, hdK j (MvPolynomial.pderiv i r),
        hpd_comm, sub_self]
    have h1 := congrArg Cij hc_eq
    rw [hC_R p, Cij.map_mul, hC_R q, mul_zero, add_zero] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_right hqK)
  have hcomm_L : ∀ (i j : Fin s) (y : L), dL i (dL j y) = dL j (dL i y) := fun i j =>
    RingDeriv.comm_of_extend_finite (hdL i) (hdL j) (hcomm_K i j)
  have hdt : ∀ i j : Fin s, dL i (t j) = if i = j then 1 else 0 := by
    intro i j
    dsimp only [t]
    rw [hdL, hdK, MvPolynomial.pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  -- Induct on r ≤ s: peel variables 0, 1, ..., r-1!
  -- Specifically, prove for every r ≤ s: if y ∈ L satisfies ∀ j ≥ r, dL j y = 0 AND ∀ j < r, (dL j)^[M] y = 0,
  -- then y is in the range of R → L (using only variables < r)!
  -- Even simpler: prove by induction on r ≤ s that for ANY y ∈ L with
  -- (∀ j : Fin s, r ≤ j.val → dL j y = 0) ∧ (∀ j : Fin s, j.val < r → ∃ M, (dL j)^[M] y = 0),
  -- ∃ P : R, y = ιK (ιR P)!
  have hpeel : ∀ r : ℕ, r ≤ s → ∀ y : L,
      (∀ j : Fin s, r ≤ j.val → dL j y = 0) →
      (∀ j : Fin s, j.val < r → ∃ M : ℕ, (dL j)^[M] y = 0) →
      ∃ P : R, y = ιK (ιR P) := by
    intro r
    induction r with
    | zero =>
      intro _ y hy _
      -- ∀ j, dL j y = 0 ⇒ coefficients of minpoly K y are in ker(dK j) for all j ⇒ in k0!
      let μ := minpoly K y
      have hy_int : IsIntegral K y := Algebra.IsIntegral.isIntegral y
      have hμ_monic : μ.Monic := minpoly.monic hy_int
      have hμ_pos : 0 < μ.natDegree := minpoly.natDegree_pos hy_int
      have hcoeff_k0 : ∀ i : ℕ, ∃ c : k0, μ.coeff i = ιR (C c) := by
        intro i
        refine frac_mem_base_of_pderiv_zero dK hdK fun j => ?_
        have hchain := RingDeriv.map_aeval (dK j) (dL j) (hdL j) μ y
        rw [minpoly.aeval, (dL j).map_zero, hy j (Nat.zero_le _), mul_zero, add_zero] at hchain
        have hmp0 : (dK j).mapPoly μ = 0 := by
          by_contra hne
          have hdvd : μ ∣ (dK j).mapPoly μ := minpoly.dvd K y hchain.symm
          have hle := Polynomial.natDegree_le_of_dvd hdvd hne
          have hlt := RingDeriv.natDegree_mapPoly_lt_of_monic (dK j) hμ_monic hμ_pos
          omega
        have := congrArg (fun p : Polynomial K => p.coeff i) hmp0
        rwa [RingDeriv.coeff_mapPoly, Polynomial.coeff_zero] at this
      -- Build μ0 : Polynomial k0 with μ0.map (C : k0 → R → K) = μ
      let μ0 : Polynomial k0 :=
        ∑ i ∈ μ.support, Polynomial.monomial i (Classical.choose (hcoeff_k0 i))
      have hμ0_map : μ0.map (ιR.comp C) = μ := by
        ext i
        rw [Polynomial.coeff_map]
        simp only [μ0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases hi : i ∈ μ.support
        · rw [Finset.sum_eq_single i]
          · rw [if_pos rfl]; exact (Classical.choose_spec (hcoeff_k0 i)).symm
          · intro b _ hbi; rw [if_neg hbi]
          · intro h; exact (h hi).elim
        · rw [Finset.sum_eq_zero, map_zero, Polynomial.notMem_support_iff.mp hi]
          intro b hb; rw [if_neg (fun h => by subst h; exact hi hb)]
      have hμ0_ne : μ0 ≠ 0 := fun h0 => hμ_monic.ne_zero (by rw [← hμ0_map, h0, Polynomial.map_zero])
      have halg : IsAlgebraic k0 (embL y) := by
        refine ⟨μ0, hμ0_ne, ?_⟩
        have h1 : Polynomial.aeval (embL y) μ0 = embL (Polynomial.aeval y μ) := by
          rw [← hμ0_map, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
          have hcomp : ((embL.comp ιK).comp ιR).comp C = algebraMap k0 ℂ :=
            RingHom.ext fun c => hembL_k0 c
          rw [Polynomial.hom_eval₂]
          exact congrArg (fun φ : k0 →+* ℂ => Polynomial.eval₂ φ (embL y) μ0) hcomp.symm
        rw [h1, minpoly.aeval, map_zero]
      have hy_k0 : embL y ∈ k0 := hk0_cl (embL y) halg
      refine ⟨C ⟨embL y, hy_k0⟩, ?_⟩
      apply embL.injective
      rw [hembL_k0]
    | succ r ih =>
      intro hrs y hy_hi hy_lo
      let j0 : Fin s := ⟨r, by omega⟩
      obtain ⟨M, hM⟩ := hy_lo j0 (Nat.lt_succ_self r)
      -- Induct on M: if (dL j0)^[M] y = 0 (and y satisfies the other conditions),
      -- write y = ∑_{k < M} c_k * t j0 ^ k with dL j0 c_k = 0!
      have hstep : ∀ M : ℕ, ∀ z : L,
          (∀ j : Fin s, r + 1 ≤ j.val → dL j z = 0) →
          (∀ j : Fin s, j.val < r → ∃ M' : ℕ, (dL j)^[M'] z = 0) →
          (dL j0)^[M] z = 0 →
          ∃ P : R, z = ιK (ιR P) := by
        intro M
        induction M with
        | zero =>
          intro z _ _ hz0
          exact ⟨0, by simpa using hz0⟩
        | succ M ihM =>
          intro z hz_hi hz_lo hzM
          let w := dL j0 z
          have hw_hi : ∀ j : Fin s, r + 1 ≤ j.val → dL j w = 0 := fun j hj => by
            rw [hcomm_L j j0 z, hz_hi j hj, (dL j0).map_zero]
          have hw_lo : ∀ j : Fin s, j.val < r → ∃ M' : ℕ, (dL j)^[M'] w = 0 := by
            intro j hj
            obtain ⟨M', hM'⟩ := hz_lo j hj
            refine ⟨M', ?_⟩
            have hcomm_iter : ∀ n : ℕ, (dL j)^[n] (dL j0 z) = dL j0 ((dL j)^[n] z) := by
              intro n; induction n with
              | zero => rfl
              | succ n ihn =>
                rw [Function.iterate_succ_apply' (dL j), Function.iterate_succ_apply' (dL j), ihn, hcomm_L j j0]
            rw [hcomm_iter M', hM', (dL j0).map_zero]
          have hwM : (dL j0)^[M] w = 0 := by
            rwa [← Function.iterate_succ_apply (dL j0) M z]
          obtain ⟨Pw, hPw⟩ := ihM w hw_hi hw_lo hwM
          -- Integrate Pw with respect to variable j0 in R = MvPolynomial (Fin s) k0!
          let Q : R := ∑ d ∈ Pw.support,
            MvPolynomial.monomial (d + Finsupp.single j0 1)
              (MvPolynomial.coeff d Pw / ((d j0 + 1 : ℕ) : k0))
          have hpdQ : MvPolynomial.pderiv j0 Q = Pw := by
            ext d
            rw [MvPolynomial.coeff_pderiv]
            have hcoeffQ : MvPolynomial.coeff (d + Finsupp.single j0 1) Q =
                ∑ e ∈ Pw.support, MvPolynomial.coeff (d + Finsupp.single j0 1)
                  (MvPolynomial.monomial (e + Finsupp.single j0 1)
                    (MvPolynomial.coeff e Pw / ((e j0 + 1 : ℕ) : k0))) := by
              change MvPolynomial.lcoeff k0 (d + Finsupp.single j0 1) Q = _
              dsimp only [Q]
              rw [map_sum]
              rfl
            rw [hcoeffQ]
            simp only [MvPolynomial.coeff_monomial]
            by_cases hd : d ∈ Pw.support
            · rw [Finset.sum_eq_single d]
              · rw [if_pos rfl]
                have hne : ((d j0 : k0) + 1) ≠ 0 := by
                  rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
                rw [Nat.cast_succ, div_mul_cancel₀ _ hne]
              · intro e _ hed
                rw [if_neg (fun h : e + Finsupp.single j0 1 = d + Finsupp.single j0 1 =>
                  hed (add_right_cancel h))]
              · intro h; exact (h hd).elim
            · rw [Finset.sum_eq_zero, zero_mul, MvPolynomial.notMem_support_iff.mp hd]
              intro e he
              rw [if_neg (fun h : e + Finsupp.single j0 1 = d + Finsupp.single j0 1 =>
                hd (add_right_cancel h ▸ he))]
          have hdz_Q : dL j0 (z - ιK (ιR Q)) = 0 := by
            rw [(dL j0).map_sub, hdL, hdK, hpdQ, ← hPw, sub_self]
          have hPw_hi : ∀ j : Fin s, r + 1 ≤ j.val → MvPolynomial.pderiv j Pw = 0 := by
            intro j hj
            apply IsFractionRing.injective R K
            apply ιK.injective
            rw [map_zero, map_zero, ← hdK j Pw, ← hdL j (ιR Pw), ← hPw]
            exact hw_hi j hj
          have hQ_hi : ∀ j : Fin s, r + 1 ≤ j.val → MvPolynomial.pderiv j Q = 0 := by
            intro j hj
            have hne_j : j ≠ j0 := fun h => by
              have := congrArg Fin.val h; simp [j0] at this; omega
            ext d
            rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
            have hcoeffQ : MvPolynomial.coeff (d + Finsupp.single j 1) Q =
                ∑ e ∈ Pw.support, MvPolynomial.coeff (d + Finsupp.single j 1)
                  (MvPolynomial.monomial (e + Finsupp.single j0 1)
                    (MvPolynomial.coeff e Pw / ((e j0 + 1 : ℕ) : k0))) := by
              change MvPolynomial.lcoeff k0 (d + Finsupp.single j 1) Q = _
              dsimp only [Q]
              rw [map_sum]
              rfl
            rw [hcoeffQ]
            simp only [MvPolynomial.coeff_monomial]
            by_cases hex : ∃ e ∈ Pw.support, e + Finsupp.single j0 1 = d + Finsupp.single j 1
            · obtain ⟨e, he, heq⟩ := hex
              exfalso
              have hej : e j = d j + 1 := by
                have := congrArg (fun f : Fin s →₀ ℕ => f j) heq
                simpa [Finsupp.single_eq_of_ne hne_j] using this
              let e' : Fin s →₀ ℕ := e - Finsupp.single j 1
              have h0 := congrArg (MvPolynomial.coeff e') (hPw_hi j hj)
              rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at h0
              have hadd : e' + Finsupp.single j 1 = e := by
                ext i
                by_cases hij : i = j
                · subst hij; simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
                · simp [e', Finsupp.add_apply, Finsupp.tsub_apply, hij]
              rw [hadd] at h0
              have hne_c : ((e' j : k0) + 1) ≠ 0 := by
                have hval : e' j + 1 = e j := by
                  simp only [e', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
                have hcast : ((e' j : k0) + 1) = (e j : k0) := by
                  rw [← Nat.cast_succ]
                  exact congrArg (fun m : ℕ => (m : k0)) hval
                rw [hcast]
                exact Nat.cast_ne_zero.mpr (by omega)
              exact MvPolynomial.mem_support_iff.mp he ((mul_eq_zero.mp h0).resolve_right hne_c)
            · push Not at hex
              rw [Finset.sum_eq_zero, zero_mul]
              intro e he; rw [if_neg (hex e he)]
          have hzQ_hi : ∀ j : Fin s, r ≤ j.val → dL j (z - ιK (ιR Q)) = 0 := by
            intro j hj
            by_cases hjr : j.val = r
            · have hjeq : j = j0 := Fin.ext hjr
              rw [hjeq]; exact hdz_Q
            · rw [(dL j).map_sub, hz_hi j (by omega), hdL, hdK, hQ_hi j (by omega),
                map_zero, map_zero, sub_self]
          have hzQ_lo : ∀ j : Fin s, j.val < r → ∃ M' : ℕ, (dL j)^[M'] (z - ιK (ιR Q)) = 0 := by
            intro j hj
            obtain ⟨M1, hM1⟩ := hz_lo j hj
            have hQ_nil : ∀ n : ℕ, ∀ f : R, f.totalDegree < n → (MvPolynomial.pderiv j)^[n] f = 0 := by
              intro n
              induction n with
              | zero => intro f hf; omega
              | succ n ihn =>
                intro f hf
                by_cases hf0 : f = 0
                · simp [hf0]
                · rw [Function.iterate_succ_apply]
                  by_cases hpd0 : MvPolynomial.pderiv j f = 0
                  · rw [hpd0]
                    have hzero : ∀ k : ℕ, (MvPolynomial.pderiv j)^[k] (0 : R) = 0 := by
                      intro k; induction k with | zero => rfl | succ k ihk => simp [Function.iterate_succ_apply', ihk]
                    exact hzero n
                  · refine ihn (MvPolynomial.pderiv j f) ?_
                    have hlt := totalDegree_pderiv_lt hpd0
                    omega
            let M' := max M1 (Q.totalDegree + 1)
            refine ⟨M', ?_⟩
            have hlin : ∀ n : ℕ, ∀ a b : L, (dL j)^[n] (a - b) = (dL j)^[n] a - (dL j)^[n] b := by
              intro n; induction n with
              | zero => intro a b; rfl
              | succ n ihn =>
                intro a b
                rw [Function.iterate_succ_apply' (dL j), Function.iterate_succ_apply' (dL j),
                  Function.iterate_succ_apply' (dL j), ihn, (dL j).map_sub]
            have hiter_zero : ∀ {n m : ℕ} {a : L}, n ≤ m → (dL j)^[n] a = 0 → (dL j)^[m] a = 0 := by
              intro n m a hnm ha
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
              rw [add_comm, Function.iterate_add_apply, ha]
              clear hnm
              induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply' (dL j), ihk, (dL j).map_zero]
            have hiter_R : ∀ n : ℕ, ∀ f : R, (dL j)^[n] (ιK (ιR f)) = ιK (ιR ((MvPolynomial.pderiv j)^[n] f)) := by
              intro n; induction n with
              | zero => intro f; rfl
              | succ n ihn =>
                intro f
                rw [Function.iterate_succ_apply' (dL j), Function.iterate_succ_apply' (MvPolynomial.pderiv j),
                  ihn, hdL, hdK]
            rw [hlin, hiter_zero (le_max_left _ _) hM1, hiter_R,
              hQ_nil M' Q (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)),
              map_zero, map_zero, sub_self]
          obtain ⟨P0, hP0⟩ := ih (by omega) (z - ιK (ιR Q)) hzQ_hi hzQ_lo
          refine ⟨P0 + Q, ?_⟩
          rw [map_add, map_add, ← hP0, sub_add_cancel]
      exact hstep M y hy_hi (fun j hj => hy_lo j (Nat.lt_succ_of_lt hj)) hM
  exact hpeel s le_rfl x (fun j hj => absurd hj (not_le_of_gt j.isLt)) (fun j _ => ⟨N, hx j⟩)

-- ==================== Bertini.lean ====================

/-! ### Hyperplane Embeddings and Restrictions -/

/-- Linear embedding `ℂ^{m+3} → ℂ^{m+4}` sending `w ↦ (w₀, …, w_{m+2}, ∑_k a_k w_{k+1})`. -/
def hyperplaneMap {m : ℕ} (a : Fin (m + 2) → ℂ) : (Fin (m + 3) → ℂ) →ₗ[ℂ] (Fin (m + 4) → ℂ) where
  toFun := fun w => Fin.snoc (α := fun _ => ℂ) w (∑ k : Fin (m + 2), a k * w k.succ)
  map_add' := fun u v => by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Pi.add_apply, Fin.snoc_last, mul_add, Finset.sum_add_distrib]
    · simp only [Pi.add_apply, Fin.snoc_castSucc]
  map_smul' := fun c w => by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.snoc_last, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.snoc_castSucc]

lemma hyperplaneMap_single_zero {m : ℕ} (a : Fin (m + 2) → ℂ) :
    hyperplaneMap a (Pi.single 0 1) = Pi.single 0 1 := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [hyperplaneMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]
    have h0 : ∑ k : Fin (m + 2), a k * (Pi.single 0 (1 : ℂ) : Fin (m + 3) → ℂ) k.succ = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k), mul_zero]
    rw [h0, Pi.single_eq_of_ne (Fin.last_pos.ne')]
  · simp only [hyperplaneMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero k)]
      have hne : k.succ.castSucc ≠ (0 : Fin (m + 4)) := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [Pi.single_eq_of_ne hne]

lemma hyperplaneMap_injective {m : ℕ} (a : Fin (m + 2) → ℂ) :
    Function.Injective (hyperplaneMap a) := by
  intro u v huv
  ext i
  have h := congrFun huv i.castSucc
  simpa [hyperplaneMap] using h

/-- Nonzero linear functional on `ℂ^{m+4}` whose kernel is the image of `hyperplaneMap a`. -/
def hyperplaneFunctional {m : ℕ} (a : Fin (m + 2) → ℂ) : (Fin (m + 4) → ℂ) →ₗ[ℂ] ℂ where
  toFun := fun v => v (Fin.last (m + 3)) - ∑ k : Fin (m + 2), a k * v k.succ.castSucc
  map_add' := fun u v => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' := fun c v => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring

lemma hyperplaneFunctional_ne_zero {m : ℕ} (a : Fin (m + 2) → ℂ) :
    hyperplaneFunctional a ≠ 0 := by
  intro h0
  have h := congrArg (fun f : (Fin (m + 4) → ℂ) →ₗ[ℂ] ℂ => f (Pi.single (Fin.last (m + 3)) 1)) h0
  simp only [hyperplaneFunctional, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
    Pi.single_eq_same] at h
  have hsum : ∑ k : Fin (m + 2), a k *
      (Pi.single (Fin.last (m + 3)) (1 : ℂ) : Fin (m + 4) → ℂ) k.succ.castSucc = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k.succ.castSucc ≠ Fin.last (m + 3) := Fin.castSucc_lt_last _ |>.ne
    rw [Pi.single_eq_of_ne hne, mul_zero]
  rw [hsum, sub_zero] at h
  exact one_ne_zero h

lemma mem_ker_hyperplaneFunctional_iff {m : ℕ} (a : Fin (m + 2) → ℂ) (v : Fin (m + 4) → ℂ) :
    v ∈ LinearMap.ker (hyperplaneFunctional a) ↔ ∃ w : Fin (m + 3) → ℂ, hyperplaneMap a w = v := by
  constructor
  · intro hv
    rw [LinearMap.mem_ker] at hv
    have hv' : v (Fin.last (m + 3)) = ∑ k : Fin (m + 2), a k * v k.succ.castSucc :=
      sub_eq_zero.mp hv
    refine ⟨Fin.init v, ?_⟩
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [hyperplaneMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Fin.init_def]
      exact hv'.symm
    · simp only [hyperplaneMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Fin.init_def]
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    simp only [hyperplaneFunctional, hyperplaneMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last]
    have hsum : ∑ k : Fin (m + 2), a k *
        Fin.snoc (α := fun _ => ℂ) w (∑ k : Fin (m + 2), a k * w k.succ) k.succ.castSucc =
        ∑ k : Fin (m + 2), a k * w k.succ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fin.snoc_castSucc]
    rw [hsum, sub_self]

/-- Pullback of a polynomial in `m + 4` variables along `hyperplaneMap a`. -/
def restrictHyperplane {m : ℕ} (a : Fin (m + 2) → ℂ) :
    MvPolynomial (Fin (m + 4)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 3)) ℂ :=
  linAlgHom (hyperplaneMap a)

lemma eval_restrictHyperplane {m : ℕ} (a : Fin (m + 2) → ℂ)
    (p : MvPolynomial (Fin (m + 4)) ℂ) (w : Fin (m + 3) → ℂ) :
    MvPolynomial.eval w (restrictHyperplane a p) = MvPolynomial.eval (hyperplaneMap a w) p :=
  eval_linAlgHom (hyperplaneMap a) p w

lemma isHomogeneous_restrictHyperplane {m d : ℕ} (a : Fin (m + 2) → ℂ)
    {p : MvPolynomial (Fin (m + 4)) ℂ} (hp : p.IsHomogeneous d) :
    (restrictHyperplane a p).IsHomogeneous d :=
  isHomogeneous_linAlgHom (hyperplaneMap a) hp

/-! ### Dehomogenization and Rehomogenization at Variable `1` -/

/-- Variable substitution skipping index `1` (`X 0 ↦ X 0`, `X 1 ↦ 1`, `X (k+2) ↦ X (k+1)`). -/
def skipOne {s : ℕ} {R : Type*} [CommRing R] : Fin (s + 2) → MvPolynomial (Fin (s + 1)) R :=
  Fin.cases (X 0) (Fin.cases 1 (fun k => X k.succ))

lemma skipOne_zero {s : ℕ} {R : Type*} [CommRing R] :
    (skipOne (s := s) (R := R) 0) = X 0 := rfl

lemma skipOne_succ_zero {s : ℕ} {R : Type*} [CommRing R] :
    (skipOne (s := s) (R := R) (0 : Fin (s + 1)).succ) = 1 := rfl

lemma skipOne_one {s : ℕ} {R : Type*} [CommRing R] :
    (skipOne (s := s) (R := R) 1) = 1 := rfl

lemma skipOne_succ_succ {s : ℕ} {R : Type*} [CommRing R] (k : Fin s) :
    (skipOne (s := s) (R := R) k.succ.succ) = X k.succ := rfl

/-- Dehomogenization `R[z₀, z₁, …, z_{s+1}] →ₐ[R] R[z₀, z₂, …, z_{s+1}]` setting `z₁ = 1`. -/
def dehom {s : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial (Fin (s + 2)) R →ₐ[R] MvPolynomial (Fin (s + 1)) R :=
  MvPolynomial.aeval skipOne

/-- Drop coordinate `1` from a multi-index on `Fin (s + 2)`. -/
def projExp {s : ℕ} (e : Fin (s + 2) →₀ ℕ) : Fin (s + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cases (e 0) (fun k : Fin s => e k.succ.succ))

/-- Insert coordinate `1 := D - ∑ e` into a multi-index on `Fin (s + 1)`. -/
def liftExp {s : ℕ} (D : ℕ) (e : Fin (s + 1) →₀ ℕ) : Fin (s + 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Fin.cases (e 0) (Fin.cases (D - e.sum fun _ c => c) (fun k : Fin s => e k.succ)))

lemma projExp_zero {s : ℕ} (e : Fin (s + 2) →₀ ℕ) : projExp e 0 = e 0 := rfl
lemma projExp_succ {s : ℕ} (e : Fin (s + 2) →₀ ℕ) (k : Fin s) : projExp e k.succ = e k.succ.succ := rfl
lemma liftExp_zero {s : ℕ} (D : ℕ) (e : Fin (s + 1) →₀ ℕ) : liftExp D e 0 = e 0 := rfl
lemma liftExp_succ_zero {s : ℕ} (D : ℕ) (e : Fin (s + 1) →₀ ℕ) :
    liftExp D e (0 : Fin (s + 1)).succ = D - e.sum fun _ c => c := rfl
lemma liftExp_succ_succ {s : ℕ} (D : ℕ) (e : Fin (s + 1) →₀ ℕ) (k : Fin s) :
    liftExp D e k.succ.succ = e k.succ := rfl

lemma projExp_sum_add_one {s : ℕ} (e : Fin (s + 2) →₀ ℕ) :
    ((projExp e).sum fun _ c => c) + e 1 = (e.sum fun _ c => c) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [projExp_zero, projExp_succ]
  have h1 : (0 : Fin (s + 1)).succ = (1 : Fin (s + 2)) := rfl
  rw [h1]
  omega

lemma projExp_liftExp {s : ℕ} (D : ℕ) (e : Fin (s + 1) →₀ ℕ) :
    projExp (liftExp D e) = e := by
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact projExp_zero _
  · exact projExp_succ _ k

lemma liftExp_projExp_of_sum_eq {s : ℕ} {D : ℕ} {e : Fin (s + 2) →₀ ℕ}
    (he : (e.sum fun _ c => c) = D) :
    liftExp D (projExp e) = e := by
  have hsum := projExp_sum_add_one e
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact liftExp_zero _ _
  · refine Fin.cases ?_ (fun k => ?_) i
    · rw [liftExp_succ_zero]
      have h1 : (0 : Fin (s + 1)).succ = (1 : Fin (s + 2)) := rfl
      rw [h1]; omega
    · exact liftExp_succ_succ _ _ k

lemma liftExp_sum_eq {s : ℕ} {D : ℕ} {e : Fin (s + 1) →₀ ℕ}
    (he : (e.sum fun _ c => c) ≤ D) :
    ((liftExp D e).sum fun _ c => c) = D := by
  have h := projExp_sum_add_one (liftExp D e)
  rw [projExp_liftExp] at h
  have h1 : liftExp D e 1 = D - (e.sum fun _ c => c) := liftExp_succ_zero D e
  rw [h1] at h
  omega

lemma dehom_monomial {s : ℕ} {R : Type*} [CommRing R] (e : Fin (s + 2) →₀ ℕ) (c : R) :
    dehom (MvPolynomial.monomial e c) = MvPolynomial.monomial (projExp e) c := by
  rw [dehom, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [skipOne_zero, skipOne_succ_zero, skipOne_succ_succ, projExp_zero, projExp_succ,
    one_pow, one_mul]

lemma dehom_totalDegree_le {s : ℕ} {R : Type*} [CommRing R] (p : MvPolynomial (Fin (s + 2)) R) :
    (dehom p).totalDegree ≤ p.totalDegree := by
  classical
  have hp_eq : p = ∑ e ∈ p.support, MvPolynomial.monomial e (MvPolynomial.coeff e p) :=
    p.as_sum
  conv_lhs => rw [hp_eq, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun e he => ?_)
  rw [dehom_monomial]
  refine le_trans (MvPolynomial.totalDegree_monomial_le (projExp e) (MvPolynomial.coeff e p)) ?_
  have hle1 : ((projExp e).sum fun _ c => c) ≤ (e.sum fun _ c => c) := by
    have := projExp_sum_add_one e; omega
  exact le_trans hle1 (MvPolynomial.le_totalDegree he)

lemma coeff_projExp_dehom_of_isHomogeneous {s D : ℕ} {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin (s + 2)) R} (hp : p.IsHomogeneous D)
    {e : Fin (s + 2) →₀ ℕ} (he : (e.sum fun _ c => c) = D) :
    MvPolynomial.coeff (projExp e) (dehom p) = MvPolynomial.coeff e p := by
  classical
  have hp_eq : p = ∑ a ∈ p.support, MvPolynomial.monomial a (MvPolynomial.coeff a p) := p.as_sum
  conv_lhs => rw [hp_eq, map_sum]
  change MvPolynomial.lcoeff R (projExp e) (∑ a ∈ p.support, dehom (MvPolynomial.monomial a (MvPolynomial.coeff a p))) = _
  rw [map_sum]
  simp only [MvPolynomial.lcoeff_apply, dehom_monomial, MvPolynomial.coeff_monomial]
  by_cases hmem : e ∈ p.support
  · rw [Finset.sum_eq_single e]
    · rw [if_pos rfl]
    · intro a ha hae
      rw [if_neg]
      intro hproj
      have ha_sum : (a.sum fun _ c => c) = D := by
        simpa [Finsupp.weight_apply] using hp (MvPolynomial.mem_support_iff.mp ha)
      have : a = e := by
        rw [← liftExp_projExp_of_sum_eq ha_sum, ← liftExp_projExp_of_sum_eq he, hproj]
      exact hae this
    · intro h; exact (h hmem).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hmem]
    intro a ha
    rw [if_neg]
    intro hproj
    have ha_sum : (a.sum fun _ c => c) = D := by
      simpa [Finsupp.weight_apply] using hp (MvPolynomial.mem_support_iff.mp ha)
    have : a = e := by
      rw [← liftExp_projExp_of_sum_eq ha_sum, ← liftExp_projExp_of_sum_eq he, hproj]
    exact hmem (this ▸ ha)

lemma dehom_injective_of_isHomogeneous {s D : ℕ} {R : Type*} [CommRing R]
    {p q : MvPolynomial (Fin (s + 2)) R} (hp : p.IsHomogeneous D) (hq : q.IsHomogeneous D)
    (h : dehom p = dehom q) : p = q := by
  ext e
  by_cases he : (e.sum fun _ c => c) = D
  · rw [← coeff_projExp_dehom_of_isHomogeneous hp he, ← coeff_projExp_dehom_of_isHomogeneous hq he, h]
  · have hp0 : MvPolynomial.coeff e p = 0 := by
      by_contra hne
      exact he (by simpa [Finsupp.weight_apply] using hp hne)
    have hq0 : MvPolynomial.coeff e q = 0 := by
      by_contra hne
      exact he (by simpa [Finsupp.weight_apply] using hq hne)
    rw [hp0, hq0]

/-- Rehomogenize `p : MvPolynomial (Fin (s + 1)) R` to degree `D` using variable `1`. -/
def homog {s : ℕ} {R : Type*} [CommRing R] (D : ℕ) (p : MvPolynomial (Fin (s + 1)) R) :
    MvPolynomial (Fin (s + 2)) R :=
  ∑ e ∈ p.support, MvPolynomial.monomial (liftExp D e) (MvPolynomial.coeff e p)

lemma homog_isHomogeneous {s D : ℕ} {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin (s + 1)) R} (hp : p.totalDegree ≤ D) :
    (homog D p).IsHomogeneous D := by
  classical
  rw [homog]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  have hle : (e.sum fun _ c => c) ≤ D := le_trans (MvPolynomial.le_totalDegree he) hp
  exact MvPolynomial.isHomogeneous_monomial (MvPolynomial.coeff e p) (liftExp_sum_eq hle)

lemma dehom_homog {s D : ℕ} {R : Type*} [CommRing R] (p : MvPolynomial (Fin (s + 1)) R) :
    dehom (homog D p) = p := by
  classical
  rw [homog, map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [dehom_monomial, projExp_liftExp]

lemma coeff_single_zero_dehom_of_isHomogeneous {s d : ℕ} {R : Type*} [CommRing R]
    {p : MvPolynomial (Fin (s + 2)) R} (hp : p.IsHomogeneous d) :
    MvPolynomial.coeff (Finsupp.single 0 d) (dehom p) = MvPolynomial.eval (Pi.single 0 1) p := by
  have he : ((Finsupp.single (0 : Fin (s + 2)) d).sum fun _ c => c) = d := by
    simp [Finsupp.sum_single_index]
  have hproj : projExp (Finsupp.single (0 : Fin (s + 2)) d) = Finsupp.single (0 : Fin (s + 1)) d := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [projExp_zero]
    · simp [projExp_succ, Finsupp.single_eq_of_ne (Fin.succ_ne_zero k)]
  rw [← hproj, coeff_projExp_dehom_of_isHomogeneous hp he]
  rw [MvPolynomial.eval_eq']
  have hprod_ne : ∀ b ∈ p.support, b ≠ Finsupp.single 0 d →
      ∏ i : Fin (s + 2), (Pi.single 0 (1 : R) : Fin (s + 2) → R) i ^ b i = 0 := by
    intro b hb hne
    have hne_zero : ∃ j : Fin (s + 2), j ≠ 0 ∧ b j ≠ 0 := by
      by_contra hall; push Not at hall
      have hb_deg : (b.sum fun _ c => c) = d := by
        simpa [Finsupp.weight_apply] using hp (MvPolynomial.mem_support_iff.mp hb)
      have hb0 : b 0 = d := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ] at hb_deg
        have hrest : ∑ x : Fin (s + 1), b x.succ = 0 :=
          Finset.sum_eq_zero fun x _ => hall x.succ (Fin.succ_ne_zero x)
        omega
      exact hne (Finsupp.ext fun j => Fin.cases (by simp [hb0])
        (fun k => by simp [hall k.succ (Fin.succ_ne_zero k), Finsupp.single_eq_of_ne (Fin.succ_ne_zero k)]) j)
    obtain ⟨j, hj0, hbj⟩ := hne_zero
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Pi.single_eq_of_ne hj0, zero_pow hbj]
  by_cases hmem : Finsupp.single (0 : Fin (s + 2)) d ∈ p.support
  · rw [Finset.sum_eq_single (Finsupp.single 0 d)]
    · have hprod1 : ∏ i : Fin (s + 2),
          (Pi.single 0 (1 : R) : Fin (s + 2) → R) i ^ (Finsupp.single (0 : Fin (s + 2)) d) i = 1 := by
        rw [Fin.prod_univ_succ, Pi.single_eq_same, one_pow, one_mul]
        refine Finset.prod_eq_one fun k _ => ?_
        rw [Finsupp.single_eq_of_ne (Fin.succ_ne_zero k), pow_zero]
      rw [hprod1, mul_one]
    · intro b hb hne
      rw [hprod_ne b hb hne, mul_zero]
    · intro h; exact (h hmem).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hmem]
    intro b hb
    rw [hprod_ne b hb (fun h => hmem (h ▸ hb)), mul_zero]

/-- If `q : MvPolynomial (Fin (s + 2)) ℂ` is irreducible, homogeneous of degree `d`,
and normalized `eval (Pi.single 0 1) q = 1`, then `dehom q` is irreducible! -/
lemma irreducible_dehom {s d : ℕ} {q : MvPolynomial (Fin (s + 2)) ℂ}
    (hq_irr : Irreducible q) (hq_hom : q.IsHomogeneous d)
    (hq_norm : MvPolynomial.eval (Pi.single 0 1) q = 1) :
    Irreducible (dehom q) := by
  have hd_pos : 1 ≤ d := by
    have := irreducible_totalDegree_pos hq_irr
    have hq_deg : q.totalDegree = d := hq_hom.totalDegree hq_irr.ne_zero
    omega
  have hfq_c : MvPolynomial.coeff (Finsupp.single 0 d) (dehom q) = 1 := by
    rw [coeff_single_zero_dehom_of_isHomogeneous hq_hom, hq_norm]
  have hfq_ne : dehom q ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.coeff (Finsupp.single 0 d)) h0
    rw [hfq_c, MvPolynomial.coeff_zero] at this
    exact one_ne_zero this
  have hfq_deg : (dehom q).totalDegree = d := by
    refine le_antisymm ?_ ?_
    · calc (dehom q).totalDegree ≤ q.totalDegree := dehom_totalDegree_le q
        _ = d := hq_hom.totalDegree hq_irr.ne_zero
    · have hmem : Finsupp.single (0 : Fin (s + 1)) d ∈ (dehom q).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hfq_c]; exact one_ne_zero)
      simpa [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem
  constructor
  · intro hu
    obtain ⟨c, hc, hC⟩ := associated_iff_exists_unit_C.mp (associated_one_iff_isUnit.mpr hu).symm
    have h0 : (dehom q).totalDegree = 0 := by
      rw [hC, mul_one, MvPolynomial.totalDegree_C]
    omega
  · intro A B hAB
    have hA0 : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hfq_ne)
    have hB0 : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hfq_ne)
    have hdeg_sum : A.totalDegree + B.totalDegree = d := by
      rw [← totalDegree_mul_eq hA0 hB0, ← hAB, hfq_deg]
    by_cases hAd : A.totalDegree = 0
    · left
      have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hAd
      have hc0 : MvPolynomial.coeff 0 A ≠ 0 := fun h0 => hA0 (by rw [hAC, h0, map_zero])
      rw [hAC]; exact (IsUnit.mk0 _ hc0).map MvPolynomial.C
    · by_cases hBd : B.totalDegree = 0
      · right
        have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hBd
        have hc0 : MvPolynomial.coeff 0 B ≠ 0 := fun h0 => hB0 (by rw [hBC, h0, map_zero])
        rw [hBC]; exact (IsUnit.mk0 _ hc0).map MvPolynomial.C
      · exfalso
        let P1 := homog A.totalDegree A
        let P2 := homog B.totalDegree B
        have hP1_hom : P1.IsHomogeneous A.totalDegree := homog_isHomogeneous le_rfl
        have hP2_hom : P2.IsHomogeneous B.totalDegree := homog_isHomogeneous le_rfl
        have hprod_hom : (P1 * P2).IsHomogeneous d := hdeg_sum ▸ hP1_hom.mul hP2_hom
        have hdehom_eq : dehom q = dehom (P1 * P2) := by
          rw [map_mul, dehom_homog, dehom_homog, hAB]
        have hq_eq : q = P1 * P2 := dehom_injective_of_isHomogeneous hq_hom hprod_hom hdehom_eq
        have hP1_ne : P1 ≠ 0 := fun h0 => hA0 (by rw [← dehom_homog (D := A.totalDegree) A]; simp [P1, h0])
        have hP2_ne : P2 ≠ 0 := fun h0 => hB0 (by rw [← dehom_homog (D := B.totalDegree) B]; simp [P2, h0])
        have hP1_nu : ¬ IsUnit P1 := fun hu => by
          obtain ⟨c, _, hC⟩ := associated_iff_exists_unit_C.mp (associated_one_iff_isUnit.mpr hu).symm
          have h0 : P1.totalDegree = 0 := by rw [hC, mul_one, MvPolynomial.totalDegree_C]
          rw [hP1_hom.totalDegree hP1_ne] at h0; exact hAd h0
        have hP2_nu : ¬ IsUnit P2 := fun hu => by
          obtain ⟨c, _, hC⟩ := associated_iff_exists_unit_C.mp (associated_one_iff_isUnit.mpr hu).symm
          have h0 : P2.totalDegree = 0 := by rw [hC, mul_one, MvPolynomial.totalDegree_C]
          rw [hP2_hom.totalDegree hP2_ne] at h0; exact hBd h0
        rcases hq_irr.isUnit_or_isUnit hq_eq with h1 | h2
        · exact hP1_nu h1
        · exact hP2_nu h2

/-! ### Coefficientwise Derivations on `MvPolynomial` and the `Δ_r` Operator -/

/-- Apply a ring derivation `D : RingDeriv L` coefficientwise to `MvPolynomial σ L`. -/
def RingDeriv.mapMv {σ L : Type*} [CommRing L] (D : RingDeriv L) (p : MvPolynomial σ L) :
    MvPolynomial σ L :=
  ∑ e ∈ p.support, MvPolynomial.monomial e (D (MvPolynomial.coeff e p))

lemma RingDeriv.coeff_mapMv {σ L : Type*} [CommRing L] (D : RingDeriv L)
    (p : MvPolynomial σ L) (e : σ →₀ ℕ) :
    MvPolynomial.coeff e (D.mapMv p) = D (MvPolynomial.coeff e p) := by
  classical
  change MvPolynomial.lcoeff L e (∑ a ∈ p.support, MvPolynomial.monomial a (D (MvPolynomial.coeff a p))) = _
  rw [map_sum]
  simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
  by_cases he : e ∈ p.support
  · rw [Finset.sum_eq_single e]
    · rw [if_pos rfl]
    · intro a _ hae; rw [if_neg hae]
    · intro h; exact (h he).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, D.map_zero]
    intro a ha; rw [if_neg (fun h : a = e => he (h ▸ ha))]

lemma RingDeriv.mapMv_add {σ L : Type*} [CommRing L] (D : RingDeriv L) (p q : MvPolynomial σ L) :
    D.mapMv (p + q) = D.mapMv p + D.mapMv q := by
  ext e; simp [RingDeriv.coeff_mapMv, D.map_add]

lemma RingDeriv.mapMv_sub {σ L : Type*} [CommRing L] (D : RingDeriv L) (p q : MvPolynomial σ L) :
    D.mapMv (p - q) = D.mapMv p - D.mapMv q := by
  ext e; simp [RingDeriv.coeff_mapMv, D.map_sub]

lemma RingDeriv.mapMv_mul {σ L : Type*} [CommRing L] (D : RingDeriv L) (p q : MvPolynomial σ L) :
    D.mapMv (p * q) = D.mapMv p * q + p * D.mapMv q := by
  classical
  ext e
  rw [RingDeriv.coeff_mapMv, MvPolynomial.coeff_add, MvPolynomial.coeff_mul,
    MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  simp only [RingDeriv.coeff_mapMv, D.map_sum, D.map_mul, Finset.sum_add_distrib]

lemma RingDeriv.mapMv_C {σ L : Type*} [CommRing L] (D : RingDeriv L) (c : L) :
    D.mapMv (C c : MvPolynomial σ L) = C (D c) := by
  classical
  ext e
  rw [RingDeriv.coeff_mapMv, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs
  · rfl
  · exact D.map_zero

lemma RingDeriv.mapMv_X {σ L : Type*} [CommRing L] (D : RingDeriv L) (i : σ) :
    D.mapMv (X i : MvPolynomial σ L) = 0 := by
  classical
  ext e
  rw [RingDeriv.coeff_mapMv, MvPolynomial.coeff_X, MvPolynomial.coeff_zero]
  split_ifs
  · exact D.map_one
  · exact D.map_zero

/-- The operator `Δ_r = D_{r+1} - X_{r+1} * D_0` on `MvPolynomial (Fin (m + 2)) L`. -/
def deltaOp {m : ℕ} {L : Type*} [CommRing L] (dL : Fin (m + 2) → RingDeriv L)
    (r : Fin (m + 1)) (p : MvPolynomial (Fin (m + 2)) L) : MvPolynomial (Fin (m + 2)) L :=
  (dL r.succ).mapMv p - X r.succ * (dL 0).mapMv p

lemma deltaOp_add {m : ℕ} {L : Type*} [CommRing L] (dL : Fin (m + 2) → RingDeriv L)
    (r : Fin (m + 1)) (p q : MvPolynomial (Fin (m + 2)) L) :
    deltaOp dL r (p + q) = deltaOp dL r p + deltaOp dL r q := by
  simp only [deltaOp, RingDeriv.mapMv_add]; ring

lemma deltaOp_mul {m : ℕ} {L : Type*} [CommRing L] (dL : Fin (m + 2) → RingDeriv L)
    (r : Fin (m + 1)) (p q : MvPolynomial (Fin (m + 2)) L) :
    deltaOp dL r (p * q) = deltaOp dL r p * q + p * deltaOp dL r q := by
  simp only [deltaOp, RingDeriv.mapMv_mul]; ring

lemma deltaOp_zero {m : ℕ} {L : Type*} [CommRing L] (dL : Fin (m + 2) → RingDeriv L)
    (r : Fin (m + 1)) : deltaOp dL r 0 = 0 := by
  have h := deltaOp_add dL r 0 0
  rw [add_zero] at h
  linear_combination -h

lemma deltaOp_one {m : ℕ} {L : Type*} [CommRing L] (dL : Fin (m + 2) → RingDeriv L)
    (r : Fin (m + 1)) : deltaOp dL r 1 = 0 := by
  have h := deltaOp_mul dL r 1 1
  rw [one_mul, mul_one] at h
  linear_combination -h

lemma deltaOp_X {m : ℕ} {L : Type*} [CommRing L] (dL : Fin (m + 2) → RingDeriv L)
    (r : Fin (m + 1)) (i : Fin (m + 2)) : deltaOp dL r (X i) = 0 := by
  simp [deltaOp, RingDeriv.mapMv_X]

lemma coeff_X_mul {σ L : Type*} [CommRing L] (i : σ) (p : MvPolynomial σ L) (e : σ →₀ ℕ) :
    MvPolynomial.coeff e (X i * p) =
      if e i = 0 then 0 else MvPolynomial.coeff (e - Finsupp.single i 1) p := by
  classical
  have hX : (X i : MvPolynomial σ L) = MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
  rw [hX, MvPolynomial.coeff_monomial_mul']
  by_cases h0 : e i = 0
  · rw [if_pos h0, if_neg]
    intro hle
    have := hle i
    simp [h0] at this
  · rw [if_neg h0, if_pos]
    · exact one_mul _
    · intro j
      by_cases hji : j = i
      · subst hji; simp only [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _

lemma coeff_deltaOp_eq_zero_of_le_zero {m d1 : ℕ} {L : Type*} [CommRing L]
    (dL : Fin (m + 2) → RingDeriv L) (r : Fin (m + 1))
    {A : MvPolynomial (Fin (m + 2)) L}
    (hA_deg : A.totalDegree ≤ d1) (hA_norm : MvPolynomial.coeff (Finsupp.single 0 d1) A = 1)
    {e : Fin (m + 2) →₀ ℕ} (he0 : d1 ≤ e 0) :
    MvPolynomial.coeff e (deltaOp dL r A) = 0 := by
  have hcoeff_const : ∀ a : Fin (m + 2) →₀ ℕ, d1 ≤ a 0 →
      (∀ j : Fin (m + 2), dL j (MvPolynomial.coeff a A) = 0) := by
    intro a ha0 j
    by_cases ha_eq : a = Finsupp.single 0 d1
    · rw [ha_eq, hA_norm, (dL j).map_one]
    · have hgt : d1 < (a.sum fun _ c => c) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]
        by_cases hrest : ∑ k : Fin (m + 1), a k.succ = 0
        · have hzero : ∀ k : Fin (m + 1), a k.succ = 0 := fun k =>
            (Finset.sum_eq_zero_iff.mp hrest) k (Finset.mem_univ k)
          have hne0 : a 0 ≠ d1 := fun h => ha_eq (Finsupp.ext fun i =>
            Fin.cases (by simp [h]) (fun k => by simp [hzero k, Finsupp.single_eq_of_ne (Fin.succ_ne_zero k)]) i)
          omega
        · omega
      have h0 : MvPolynomial.coeff a A = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        omega
      rw [h0, (dL j).map_zero]
  simp only [deltaOp, MvPolynomial.coeff_sub, RingDeriv.coeff_mapMv, coeff_X_mul]
  rw [hcoeff_const e he0 r.succ, zero_sub]
  split_ifs with h0
  · simp
  · have he'0 : d1 ≤ (e - Finsupp.single r.succ 1 : Fin (m + 2) →₀ ℕ) 0 := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero r).symm, he0]
    rw [hcoeff_const _ he'0 0, neg_zero]

/-- Top-degree peeling: if `deltaOp dL r A = 0` for all `r : Fin (m + 1)` and `dL` pairwise commute,
then every coefficient of `A` is annihilated by `(dL j)^[A.totalDegree + 1]` for every `j : Fin (m + 2)`! -/
lemma nilpotent_of_deltaOp_zero {m : ℕ} {L : Type*} [CommRing L]
    (dL : Fin (m + 2) → RingDeriv L)
    (hcomm : ∀ (i j : Fin (m + 2)) (x : L), dL i (dL j x) = dL j (dL i x))
    {A : MvPolynomial (Fin (m + 2)) L}
    (hΔ : ∀ r : Fin (m + 1), deltaOp dL r A = 0) :
    ∀ (e : Fin (m + 2) →₀ ℕ) (j : Fin (m + 2)),
      (dL j)^[A.totalDegree + 1] (MvPolynomial.coeff e A) = 0 := by
  -- Extract recurrence from coeff e (deltaOp dL r A) = 0:
  have hrec0 : ∀ (r : Fin (m + 1)) (e : Fin (m + 2) →₀ ℕ),
      e r.succ = 0 → dL r.succ (MvPolynomial.coeff e A) = 0 := by
    intro r e he0
    have h := congrArg (MvPolynomial.coeff e) (hΔ r)
    simp only [deltaOp, MvPolynomial.coeff_sub, RingDeriv.coeff_mapMv, coeff_X_mul,
      if_pos he0, sub_zero, MvPolynomial.coeff_zero] at h
    exact h
  have hrec1 : ∀ (r : Fin (m + 1)) (e : Fin (m + 2) →₀ ℕ),
      dL r.succ (MvPolynomial.coeff (e + Finsupp.single r.succ 1) A) =
        dL 0 (MvPolynomial.coeff e A) := by
    intro r e
    let e' : Fin (m + 2) →₀ ℕ := e + Finsupp.single r.succ 1
    have he'_ne : e' r.succ ≠ 0 := by simp [e']
    have he'_sub : e' - Finsupp.single r.succ 1 = e := by
      ext i
      by_cases hi : i = r.succ
      · subst hi; simp [e']
      · simp [e']
    have h := congrArg (MvPolynomial.coeff e') (hΔ r)
    simp only [deltaOp, MvPolynomial.coeff_sub, RingDeriv.coeff_mapMv, coeff_X_mul,
      if_neg he'_ne, he'_sub, MvPolynomial.coeff_zero] at h
    exact sub_eq_zero.mp h
  have hcomm_iter : ∀ (i j : Fin (m + 2)) (k : ℕ) (x : L),
      (dL i)^[k] (dL j x) = dL j ((dL i)^[k] x) := by
    intro i j k x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' (dL i), Function.iterate_succ_apply' (dL i), ih, hcomm i j]
  have hzero_iter : ∀ (j : Fin (m + 2)) (k : ℕ), (dL j)^[k] 0 = 0 := by
    intro j k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply' (dL j), ih, (dL j).map_zero]
  -- Step 1: j = 0 via downward induction on e 1 (using r = 0 : Fin (m + 1))
  let D := A.totalDegree
  have h0_aux : ∀ k : ℕ, ∀ e : Fin (m + 2) →₀ ℕ,
      D + 1 ≤ k + e (0 : Fin (m + 1)).succ →
      (dL 0)^[k] (MvPolynomial.coeff e A) = 0 := by
    intro k
    induction k with
    | zero =>
      intro e he
      have hc0 : MvPolynomial.coeff e A = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        have h1 : e (0 : Fin (m + 1)).succ ≤ (e.sum fun _ c => c) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        omega
      simpa using hc0
    | succ k ih =>
      intro e he
      let e' : Fin (m + 2) →₀ ℕ := e + Finsupp.single (0 : Fin (m + 1)).succ 1
      have he' : D + 1 ≤ k + e' (0 : Fin (m + 1)).succ := by
        simp only [e', Finsupp.add_apply, Finsupp.single_eq_same]; omega
      rw [Function.iterate_succ_apply (dL 0), ← hrec1 0 e, hcomm_iter 0 (0 : Fin (m + 1)).succ k,
        ih e' he', (dL (0 : Fin (m + 1)).succ).map_zero]
  -- Step 2: j = r.succ via upward induction on e r.succ
  have hr_aux : ∀ (r : Fin (m + 1)) (k : ℕ) (e : Fin (m + 2) →₀ ℕ),
      e r.succ < k → (dL r.succ)^[k] (MvPolynomial.coeff e A) = 0 := by
    intro r k
    induction k with
    | zero => intro e he; omega
    | succ k ih =>
      intro e he
      by_cases he0 : e r.succ = 0
      · rw [Function.iterate_succ_apply (dL r.succ), hrec0 r e he0, hzero_iter]
      · let e' : Fin (m + 2) →₀ ℕ := e - Finsupp.single r.succ 1
        have he'_add : e' + Finsupp.single r.succ 1 = e := by
          ext i
          by_cases hi : i = r.succ
          · subst hi; simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp [e', Finsupp.add_apply, Finsupp.tsub_apply, hi]
        have he'_lt : e' r.succ < k := by
          simp only [e', Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [Function.iterate_succ_apply (dL r.succ), ← he'_add, hrec1 r e',
          hcomm_iter r.succ 0 k, ih e' he'_lt, (dL 0).map_zero]
  intro e j
  refine Fin.cases ?_ (fun r => ?_) j
  · exact h0_aux (D + 1) e (by omega)
  · by_cases hle : e r.succ ≤ D
    · exact hr_aux r (D + 1) e (by omega)
    · have hc0 : MvPolynomial.coeff e A = 0 := by
        by_contra hne
        have htot := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        have h1 : e r.succ ≤ (e.sum fun _ c => c) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        omega
      rw [hc0, hzero_iter]

/-! ### Algebraic Bertini Irreducibility Theorem over `ℂ` (`n ≥ 3`) -/

/-- Match `MvPolynomial.coeff e (A * B)` against a filtered sum over `MA.attach ×ˢ MB.attach`. -/
lemma coeff_mul_eq_sum_filter {m : ℕ} {R : Type*} [CommRing R]
    {MA MB : Finset (Fin (m + 2) →₀ ℕ)}
    {A B : MvPolynomial (Fin (m + 2)) R}
    (hA : ∀ e, MvPolynomial.coeff e A ≠ 0 → e ∈ MA)
    (hB : ∀ e, MvPolynomial.coeff e B ≠ 0 → e ∈ MB)
    (e : Fin (m + 2) →₀ ℕ) :
    MvPolynomial.coeff e (A * B) =
      ∑ ab ∈ (MA.attach ×ˢ MB.attach).filter (fun ab => ab.1.1 + ab.2.1 = e),
        MvPolynomial.coeff ab.1.1 A * MvPolynomial.coeff ab.2.1 B := by
  classical
  rw [MvPolynomial.coeff_mul]
  let S1 := (Finset.HasAntidiagonal.antidiagonal e).filter (fun ab => ab.1 ∈ MA ∧ ab.2 ∈ MB)
  have hsub : ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal e, MvPolynomial.coeff ab.1 A * MvPolynomial.coeff ab.2 B =
      ∑ ab ∈ S1, MvPolynomial.coeff ab.1 A * MvPolynomial.coeff ab.2 B := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot => ?_
    have hnot' : ¬ (ab.1 ∈ MA ∧ ab.2 ∈ MB) := fun h => hnot (Finset.mem_filter.mpr ⟨hab, h⟩)
    by_cases h1 : MvPolynomial.coeff ab.1 A = 0
    · rw [h1, zero_mul]
    · have h2 : MvPolynomial.coeff ab.2 B = 0 := by
        by_contra h2; exact hnot' ⟨hA ab.1 h1, hB ab.2 h2⟩
      rw [h2, mul_zero]
  rw [hsub]
  refine Finset.sum_bij
    (fun ab hab => (⟨ab.1, (Finset.mem_filter.mp hab).2.1⟩, ⟨ab.2, (Finset.mem_filter.mp hab).2.2⟩))
    ?_ ?_ ?_ ?_
  · intro ab hab
    have h1 := Finset.mem_filter.mp hab
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩,
       Finset.HasAntidiagonal.mem_antidiagonal.mp h1.1⟩
  · intro a1 _ a2 _ heq
    have h1 : a1.1 = a2.1 := congrArg (fun p => p.1.1) heq
    have h2 : a1.2 = a2.2 := congrArg (fun p => p.2.1) heq
    exact Prod.ext h1 h2
  · intro b hb
    have hb' := Finset.mem_filter.mp hb
    refine ⟨(b.1.1, b.2.1), Finset.mem_filter.mpr
      ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hb'.2, b.1.2, b.2.2⟩, rfl⟩
  · intro _ _; rfl

/-- If `p : MvPolynomial (Fin (s + 1)) R` (over a nontrivial commutative ring `R`) satisfies
`p.totalDegree ≤ d` and `coeff (Finsupp.single 0 d) p = 1`, then `finSuccEquiv R s p` is monic of degree `d`. -/
lemma finSuccEquiv_monic_and_natDegree {s d : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {p : MvPolynomial (Fin (s + 1)) R}
    (hdeg : p.totalDegree ≤ d) (hnorm : MvPolynomial.coeff (Finsupp.single 0 d) p = 1) :
    (MvPolynomial.finSuccEquiv R s p).Monic ∧ (MvPolynomial.finSuccEquiv R s p).natDegree = d := by
  let P := MvPolynomial.finSuccEquiv R s p
  have hcons_sum : ∀ (n : ℕ) (e : Fin s →₀ ℕ),
      ((Finsupp.cons n e).sum fun _ c => c) = n + (e.sum fun _ c => c) := by
    intro n e
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_succ]
    simp [Finsupp.cons_zero, Finsupp.cons_succ]
  have hcoeff_gt : ∀ n : ℕ, d < n → P.coeff n = 0 := by
    intro n hn
    ext e
    rw [MvPolynomial.coeff_zero, MvPolynomial.finSuccEquiv_coeff_coeff]
    by_contra hne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    rw [hcons_sum] at hle
    omega
  have hcoeff_d : P.coeff d = 1 := by
    ext e
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    by_cases he : e = 0
    · subst he
      have hcons0 : Finsupp.cons d (0 : Fin s →₀ ℕ) = Finsupp.single 0 d := by
        ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [Finsupp.cons_zero, Finsupp.cons_succ]
      rw [hcons0, hnorm, MvPolynomial.coeff_one, if_pos rfl]
    · have he_pos : 0 < (e.sum fun _ c => c) := by
        by_contra h0
        have hsum0 : (e.sum fun _ c => c) = 0 := by omega
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsum0
        have hall : ∀ k : Fin s, e k = 0 := fun k =>
          (Finset.sum_eq_zero_iff.mp hsum0) k (Finset.mem_univ k)
        exact he (Finsupp.ext hall)
      have hc0 : MvPolynomial.coeff (Finsupp.cons d e) p = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        rw [hcons_sum] at hle
        omega
      rw [hc0, MvPolynomial.coeff_one, if_neg (Ne.symm he)]
  have hnd : P.natDegree = d := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [hcoeff_d]; exact one_ne_zero)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun n hn => hcoeff_gt n hn
  refine ⟨?_, hnd⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnd, hcoeff_d]

/-- Clear denominators of a polynomial over `FractionRing A` for a domain `A`. -/
lemma exists_clear_denom_poly {A : Type*} [CommRing A] [IsDomain A]
    (P : Polynomial (FractionRing A)) :
    ∃ (c : A) (P0 : Polynomial A), c ≠ 0 ∧
      P0.map (algebraMap A (FractionRing A)) =
        Polynomial.C (algebraMap A (FractionRing A) c) * P := by
  classical
  let K := FractionRing A
  let ι : A →+* K := algebraMap A K
  let rep (i : ℕ) : A × nonZeroDivisors A :=
    (IsLocalization.mk'_surjective (nonZeroDivisors A) (P.coeff i)).choose
  have hrep (i : ℕ) : ι (rep i).1 = P.coeff i * ι (rep i).2 := by
    have h := (IsLocalization.mk'_surjective (nonZeroDivisors A) (P.coeff i)).choose_spec
    dsimp only at h
    have hspec := IsLocalization.mk'_spec' (S := K) (M := nonZeroDivisors A) (rep i).1 (rep i).2
    rw [h] at hspec
    change ι (rep i).2 * P.coeff i = ι (rep i).1 at hspec
    rw [← hspec, mul_comm]
  let c : A := ∏ i ∈ P.support, ((rep i).2 : A)
  have hc_ne : c ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (rep i).2.2
  let P0 : Polynomial A :=
    ∑ i ∈ P.support, Polynomial.monomial i ((rep i).1 * ∏ j ∈ P.support.erase i, ((rep j).2 : A))
  refine ⟨c, P0, hc_ne, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  dsimp only [P0]
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial, if_pos rfl, map_mul, hrep n]
      have hc_split : c = ((rep n).2 : A) * ∏ j ∈ P.support.erase n, ((rep j).2 : A) :=
        (Finset.mul_prod_erase P.support (fun j => ((rep j).2 : A)) hn).symm
      rw [hc_split, map_mul]; ring
    · intro i _ hin; rw [Polynomial.coeff_monomial, if_neg hin]
    · intro h; exact (h hn).elim
  · rw [Finset.sum_eq_zero, map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]
    intro i hi; rw [Polynomial.coeff_monomial, if_neg (fun h : i = n => hn (h ▸ hi))]

/-- Mapping by an injective ring homomorphism preserves `totalDegree`. -/
lemma totalDegree_map_eq_of_injective {σ R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  classical
  have hsupp : (MvPolynomial.map f p).support = p.support := by
    ext e
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq]
    constructor
    · intro h h0; exact h (by rw [h0, map_zero])
    · intro h h0; exact h (hf (by rwa [map_zero]))
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsupp]

/-- Shared relation between `substR` over `R_t = k₀[t₀, …, t_{m+1}]` and `dehom ∘ restrictHyperplane a`. -/
lemma map_aeval_substR_dehom {m : ℕ} {k0 : Subfield ℂ} (a : Fin (m + 2) → ℂ)
    (q0 : MvPolynomial (Fin (m + 4)) k0) :
    let R_t := MvPolynomial (Fin (m + 2)) k0
    let substR_vars : Fin (m + 3) → MvPolynomial (Fin (m + 2)) R_t :=
      Fin.snoc (fun i : Fin (m + 2) => X i)
        (C (X 0) + ∑ r : Fin (m + 1), C (X r.succ) * X r.succ)
    let substR : MvPolynomial (Fin (m + 3)) k0 →+* MvPolynomial (Fin (m + 2)) R_t :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) substR_vars
    MvPolynomial.map (MvPolynomial.aeval a : R_t →ₐ[k0] ℂ).toRingHom (substR (dehom q0)) =
      dehom (restrictHyperplane a (MvPolynomial.map (algebraMap k0 ℂ) q0)) := by
  intro R_t substR_vars substR
  have hEq :
      (MvPolynomial.map (MvPolynomial.aeval a : R_t →ₐ[k0] ℂ).toRingHom).comp
        (substR.comp dehom.toRingHom) =
      (dehom.toRingHom.comp (restrictHyperplane a).toRingHom).comp
        (MvPolynomial.map (algebraMap k0 ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.map (MvPolynomial.aeval a : R_t →ₐ[k0] ℂ).toRingHom
          (substR (dehom (C c))) =
        dehom (restrictHyperplane a (MvPolynomial.map (algebraMap k0 ℂ) (C c)))
      simp only [dehom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, substR,
        MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.map_C,
        restrictHyperplane, linAlgHom]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.map_X]
      rw [MvPolynomial.funext_iff]
      intro w
      have hcomp_ev : ∀ P : MvPolynomial (Fin (m + 3)) ℂ,
          MvPolynomial.eval w (dehom P) =
            MvPolynomial.eval (Fin.cases (w 0) (Fin.cases 1 (fun k => w k.succ))) P := by
        intro P
        let φ1 : MvPolynomial (Fin (m + 3)) ℂ →ₐ[ℂ] ℂ := (MvPolynomial.aeval w).comp dehom
        let ψ1 : MvPolynomial (Fin (m + 3)) ℂ →ₐ[ℂ] ℂ :=
          MvPolynomial.aeval (Fin.cases (w 0) (Fin.cases 1 (fun k => w k.succ)))
        have he : φ1 = ψ1 := by
          apply MvPolynomial.algHom_ext; intro i
          refine Fin.cases ?_ (fun i1 => ?_) i
          · simp [φ1, ψ1, dehom, skipOne_zero]
          · refine Fin.cases ?_ (fun k => ?_) i1
            · simp only [φ1, ψ1, AlgHom.coe_comp, Function.comp_apply, dehom, MvPolynomial.aeval_X]
              change MvPolynomial.eval w (skipOne (0 : Fin (m + 2)).succ) = 1
              rw [skipOne_succ_zero, map_one]
            · simp [φ1, ψ1, dehom, skipOne_succ_succ]
        exact AlgHom.congr_fun he P
      rw [hcomp_ev, eval_restrictHyperplane, MvPolynomial.eval_X, dehom, MvPolynomial.aeval_X]
      refine Fin.cases ?_ (fun j1 => ?_) j
      · simp [skipOne_zero, substR, substR_vars, hyperplaneMap]
      · refine Fin.cases ?_ (fun j2 => ?_) j1
        · rw [skipOne_succ_zero, map_one, map_one, map_one]
          simp only [hyperplaneMap, LinearMap.coe_mk, AddHom.coe_mk]
          have h1 : (0 : Fin (m + 3)).succ = (0 : Fin (m + 2)).succ.castSucc := rfl
          rw [h1, Fin.snoc_castSucc]; rfl
        · refine Fin.lastCases ?_ (fun r => ?_) j2
          · have hlast : (Fin.last (m + 1) : Fin (m + 2)).succ.succ = Fin.last (m + 3) := by
              ext; simp
            have hlast2 : (Fin.last (m + 1) : Fin (m + 2)).succ = Fin.last (m + 2) := by
              ext; simp
            rw [skipOne_succ_succ, hlast, hlast2]
            simp only [substR, MvPolynomial.eval₂Hom_X', substR_vars, Fin.snoc_last,
              map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
              MvPolynomial.eval_C, MvPolynomial.eval_X, RingHom.coe_coe,
              MvPolynomial.aeval_X, hyperplaneMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_succ]
            simp only [Fin.cases_succ, Fin.cases_zero, mul_one]
          · have hcs : r.castSucc.succ = r.succ.castSucc := rfl
            have hcs2 : r.castSucc.succ.succ = r.succ.succ.castSucc := rfl
            rw [skipOne_succ_succ]
            simp only [substR, MvPolynomial.eval₂Hom_X', substR_vars, hyperplaneMap,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [hcs2, hcs, Fin.snoc_castSucc, Fin.snoc_castSucc]
            simp
  exact RingHom.congr_fun hEq q0

/-- Core finite-extension contradiction step for Bertini's theorem:
if `f0 ∈ k₀[z₀, z₂, …, z_{m+3}]` is irreducible of total degree `≤ d` with `coeff (single 0 d) f0 = 1`,
and `substR f0` factors as `A_L * B_L` over a finite extension `L / Frac(k₀[t₀, …, t_{m+1}])`
with both factors of positive `z₀`-degree (`1 ≤ d1, d2`, monic in `z₀`), then `False`! -/
lemma bertini_finite_ext_contradiction {m d d1 d2 : ℕ} {k0 : Subfield ℂ}
    (hk0_cl : ∀ z : ℂ, IsAlgebraic k0 z → z ∈ k0)
    {L : Type*} [Field L] [Algebra (FractionRing (MvPolynomial (Fin (m + 2)) k0)) L]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin (m + 2)) k0)) L]
    (embL : L →+* ℂ)
    (hembL_k0 : ∀ c : k0,
      embL (algebraMap (FractionRing (MvPolynomial (Fin (m + 2)) k0)) L
        (algebraMap (MvPolynomial (Fin (m + 2)) k0) (FractionRing (MvPolynomial (Fin (m + 2)) k0)) (C c))) = c)
    {f0 : MvPolynomial (Fin (m + 3)) k0}
    (hf0_irr : Irreducible f0) (hf0_deg : f0.totalDegree ≤ d)
    (hf0_norm : MvPolynomial.coeff (Finsupp.single 0 d) f0 = 1)
    {A_L B_L : MvPolynomial (Fin (m + 2)) L}
    (hd1_pos : 1 ≤ d1) (hd2_pos : 1 ≤ d2)
    (hA_L_deg : A_L.totalDegree ≤ d1) (hB_L_deg : B_L.totalDegree ≤ d2)
    (hA_L_norm : MvPolynomial.coeff (Finsupp.single 0 d1) A_L = 1)
    (hB_L_norm : MvPolynomial.coeff (Finsupp.single 0 d2) B_L = 1)
    (hG_L_AB :
      MvPolynomial.map
        ((algebraMap (FractionRing (MvPolynomial (Fin (m + 2)) k0)) L).comp
          (algebraMap (MvPolynomial (Fin (m + 2)) k0) (FractionRing (MvPolynomial (Fin (m + 2)) k0))))
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
          (Fin.snoc (fun i : Fin (m + 2) => X i)
            (C (X 0) + ∑ r : Fin (m + 1), C (X r.succ) * X r.succ)) f0) = A_L * B_L) :
    False := by
  classical
  let R_t := MvPolynomial (Fin (m + 2)) k0
  let K := FractionRing R_t
  let ιR : R_t →+* K := algebraMap R_t K
  let ιK : K →+* L := algebraMap K L
  let substR_vars : Fin (m + 3) → MvPolynomial (Fin (m + 2)) R_t :=
    Fin.snoc (fun i : Fin (m + 2) => X i)
      (C (X 0) + ∑ r : Fin (m + 1), C (X r.succ) * X r.succ)
  let substR : MvPolynomial (Fin (m + 3)) k0 →+* MvPolynomial (Fin (m + 2)) R_t :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) substR_vars
  let g_R : MvPolynomial (Fin (m + 2)) R_t := substR f0
  let G_L : MvPolynomial (Fin (m + 2)) L := MvPolynomial.map (ιK.comp ιR) g_R
  -- Construct commuting derivations dK on K and extend to dL on L
  let pdDeriv (j : Fin (m + 2)) : RingDeriv R_t :=
    { toFun := fun p => MvPolynomial.pderiv j p
      map_add' := fun p1 p2 => map_add (MvPolynomial.pderiv j) p1 p2
      map_mul' := fun p1 p2 => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring }
  let dK (j : Fin (m + 2)) : RingDeriv K := (pdDeriv j).liftFractionRing
  have hdK : ∀ (j : Fin (m + 2)) (p : R_t), dK j (ιR p) = ιR (MvPolynomial.pderiv j p) :=
    fun j p => (pdDeriv j).liftFractionRing_algebraMap p
  have : CharZero K := ⟨fun a b h => Nat.cast_injective (R := R_t)
    (IsFractionRing.injective R_t K (by simpa using h))⟩
  have hex_dL : ∀ j : Fin (m + 2), ∃ D' : RingDeriv L, ∀ c : K, D' (ιK c) = ιK (dK j c) :=
    fun j => RingDeriv.exists_extend_finite (dK j)
  let dL (j : Fin (m + 2)) : RingDeriv L := Classical.choose (hex_dL j)
  have hdL : ∀ (j : Fin (m + 2)) (c : K), dL j (ιK c) = ιK (dK j c) :=
    fun j => Classical.choose_spec (hex_dL j)
  -- Check Δ_r(G_L) = 0 for all r : Fin (m + 1)
  have hΔ_G : ∀ r : Fin (m + 1), deltaOp dL r G_L = 0 := by
    intro r
    let varsL : Fin (m + 3) → MvPolynomial (Fin (m + 2)) L :=
      Fin.snoc (α := fun _ => MvPolynomial (Fin (m + 2)) L) (fun i : Fin (m + 2) => X i)
        (C (ιK (ιR (X 0))) + ∑ k : Fin (m + 1), C (ιK (ιR (X k.succ))) * X k.succ)
    have hmap_sub : G_L = MvPolynomial.eval₂Hom
        (MvPolynomial.C.comp ((ιK.comp ιR).comp MvPolynomial.C)) varsL f0 := by
      dsimp only [G_L, g_R, substR]
      let φ1 : MvPolynomial (Fin (m + 3)) k0 →+* MvPolynomial (Fin (m + 2)) L :=
        (MvPolynomial.map (ιK.comp ιR)).comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) substR_vars)
      let φ2 : MvPolynomial (Fin (m + 3)) k0 →+* MvPolynomial (Fin (m + 2)) L :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp ((ιK.comp ιR).comp MvPolynomial.C)) varsL
      have hEq : φ1 = φ2 := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ1, φ2]
        · intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp [φ1, φ2, substR_vars, varsL]
          · simp [φ1, φ2, substR_vars, varsL]
      exact RingHom.congr_fun hEq f0
    rw [hmap_sub]
    have hvar : ∀ j : Fin (m + 3), deltaOp dL r (varsL j) = 0 := by
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [varsL, Fin.snoc_last, deltaOp, RingDeriv.mapMv_add, RingDeriv.mapMv_C]
        have hsum_map : ∀ (D : RingDeriv L) (s : Finset (Fin (m + 1))) (F : Fin (m + 1) → MvPolynomial (Fin (m + 2)) L),
            D.mapMv (∑ k ∈ s, F k) = ∑ k ∈ s, D.mapMv (F k) := by
          intro D s F
          induction s using Finset.induction_on with
          | empty => ext e; simp [RingDeriv.coeff_mapMv, D.map_zero]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D.mapMv_add, ih]
        rw [hsum_map, hsum_map]
        have h00 : dL 0 (ιK (ιR (X 0))) = 1 := by rw [hdL, hdK, MvPolynomial.pderiv_X_self]; simp
        have hr0 : dL r.succ (ιK (ιR (X 0))) = 0 := by
          rw [hdL, hdK, MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Fin.succ_ne_zero r).symm]; simp
        have h0k : ∀ k : Fin (m + 1), dL 0 (ιK (ιR (X k.succ))) = 0 := fun k => by
          rw [hdL, hdK, MvPolynomial.pderiv_X, Pi.single_eq_of_ne (Fin.succ_ne_zero k)]; simp
        have hrk : ∀ k : Fin (m + 1), dL r.succ (ιK (ιR (X k.succ))) = if k = r then 1 else 0 := fun k => by
          rw [hdL, hdK, MvPolynomial.pderiv_X]
          by_cases hkr : k = r
          · subst hkr; simp
          · simp [hkr]
        simp only [RingDeriv.mapMv_mul, RingDeriv.mapMv_C, RingDeriv.mapMv_X, mul_zero, add_zero,
          h00, hr0, h0k, hrk, map_zero, map_one, zero_mul, zero_add, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [hkr]
        · intro h; exact (h (Finset.mem_univ r)).elim
      · simp only [varsL, Fin.snoc_castSucc]; exact deltaOp_X dL r i
    refine MvPolynomial.induction_on (motive := fun P => deltaOp dL r (MvPolynomial.eval₂Hom _ _ P) = 0)
      f0 ?_ ?_ ?_
    · intro c
      simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, deltaOp, RingDeriv.mapMv_C]
      have h0 : ∀ j : Fin (m + 2), dL j (ιK (ιR (C c))) = 0 := fun j => by
        rw [hdL, hdK, MvPolynomial.pderiv_C]; simp
      simp [h0]
    · intro p1 p2 hp1 hp2
      rw [map_add, deltaOp_add, hp1, hp2, add_zero]
    · intro p1 j hp1
      rw [map_mul, MvPolynomial.eval₂Hom_X', deltaOp_mul, hp1, hvar j, zero_mul, mul_zero, add_zero]
  -- Coprimality of A_L and B_L as polynomials in X 0 over Frac(L[y₁, …, y_{m+1}])
  let Ry0 := MvPolynomial (Fin (m + 2)) k0
  let Fy0 := FractionRing Ry0
  let Pf0 : Polynomial Ry0 := MvPolynomial.finSuccEquiv k0 (m + 2) f0
  obtain ⟨hPf0_monic, _⟩ := finSuccEquiv_monic_and_natDegree hf0_deg hf0_norm
  have hPf0_sq : Squarefree Pf0 := by
    let e := MvPolynomial.finSuccEquiv k0 (m + 2)
    have hIrr : Irreducible Pf0 := by
      refine ⟨fun hu => hf0_irr.not_isUnit (by simpa [Pf0, e] using hu.map e.symm.toRingHom), fun a b hab => ?_⟩
      have hab' : f0 = e.symm a * e.symm b := by
        rw [← map_mul, ← hab]; exact (e.symm_apply_apply f0).symm
      rcases hf0_irr.isUnit_or_isUnit hab' with ha | hb
      · left; simpa [e] using ha.map e.toRingHom
      · right; simpa [e] using hb.map e.toRingHom
    exact hIrr.squarefree
  have hPf0_F_sq : Squarefree (Pf0.map (algebraMap Ry0 Fy0)) :=
    squarefree_map_fractionRing_of_monic hPf0_monic hPf0_sq
  have : CharZero Fy0 := ⟨fun a b h => Nat.cast_injective (R := Ry0)
    (IsFractionRing.injective Ry0 Fy0 (by simpa using h))⟩
  have hPf0_F_sep : (Pf0.map (algebraMap Ry0 Fy0)).Separable :=
    separable_of_squarefree_charZero hPf0_F_sq
  obtain ⟨U_F, V_F, hUV_F⟩ := hPf0_F_sep
  obtain ⟨cU, U0, hcU_ne, hU0⟩ := exists_clear_denom_poly U_F
  obtain ⟨cV, V0, hcV_ne, hV0⟩ := exists_clear_denom_poly V_F
  change U0.map (algebraMap Ry0 Fy0) = Polynomial.C (algebraMap Ry0 Fy0 cU) * U_F at hU0
  change V0.map (algebraMap Ry0 Fy0) = Polynomial.C (algebraMap Ry0 Fy0 cV) * V_F at hV0
  let D_y : Ry0 := cU * cV
  have hDy_ne : D_y ≠ 0 := mul_ne_zero hcU_ne hcV_ne
  let U_y : Polynomial Ry0 := Polynomial.C cV * U0
  let V_y : Polynomial Ry0 := Polynomial.C cU * V0
  have hBezout_y : U_y * Pf0 + V_y * Pf0.derivative = Polynomial.C D_y := by
    apply Polynomial.map_injective (algebraMap Ry0 Fy0) (IsFractionRing.injective Ry0 Fy0)
    simp only [U_y, V_y, D_y, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, hU0, hV0, map_mul]
    calc Polynomial.C (algebraMap Ry0 Fy0 cV) * (Polynomial.C (algebraMap Ry0 Fy0 cU) * U_F) *
            Pf0.map (algebraMap Ry0 Fy0) +
          Polynomial.C (algebraMap Ry0 Fy0 cU) * (Polynomial.C (algebraMap Ry0 Fy0 cV) * V_F) *
            (Pf0.map (algebraMap Ry0 Fy0)).derivative
        = Polynomial.C (algebraMap Ry0 Fy0 cU) * Polynomial.C (algebraMap Ry0 Fy0 cV) *
            (U_F * Pf0.map (algebraMap Ry0 Fy0) + V_F * (Pf0.map (algebraMap Ry0 Fy0)).derivative) := by ring
      _ = Polynomial.C (algebraMap Ry0 Fy0 cU) * Polynomial.C (algebraMap Ry0 Fy0 cV) * 1 := by rw [hUV_F]
      _ = Polynomial.C (algebraMap Ry0 Fy0 cU) * Polynomial.C (algebraMap Ry0 Fy0 cV) := by rw [mul_one]
  -- Coefficient ring hom σ_Ry : Ry0 →+* MvPolynomial (Fin (m + 1)) R_t and its left inverse spec_Ry
  let σ_Ry : Ry0 →+* MvPolynomial (Fin (m + 1)) R_t :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
      (Fin.snoc (fun r : Fin (m + 1) => X r)
        (C (X 0) + ∑ r : Fin (m + 1), C (X r.succ) * X r))
  let spec_tRy : R_t →+* Ry0 :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases (X (Fin.last (m + 1))) (fun _ => (0 : Ry0)))
  let spec_Ry : MvPolynomial (Fin (m + 1)) R_t →+* Ry0 :=
    MvPolynomial.eval₂Hom spec_tRy (fun r : Fin (m + 1) => X r.castSucc)
  have hspec_σ : spec_Ry.comp σ_Ry = RingHom.id Ry0 := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.id_apply]
      dsimp only [σ_Ry, spec_Ry, spec_tRy, R_t, Ry0]
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    · intro j
      rw [RingHom.comp_apply, RingHom.id_apply]
      refine Fin.lastCases ?_ (fun r => ?_) j
      · dsimp only [σ_Ry, spec_Ry, spec_tRy, R_t, Ry0]
        rw [MvPolynomial.eval₂Hom_X', Fin.snoc_last, map_add, map_sum]
        simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero]
      · dsimp only [σ_Ry, spec_Ry, R_t, Ry0]
        rw [MvPolynomial.eval₂Hom_X', Fin.snoc_castSucc, MvPolynomial.eval₂Hom_X']
  have hσ_Dy_ne : σ_Ry D_y ≠ 0 := fun h0 => hDy_ne (by
    have := congrArg spec_Ry h0
    rw [map_zero] at this
    have h1 := RingHom.congr_fun hspec_σ D_y
    exact h1.symm.trans this)
  -- Map Bezout identity to FyL[X] where FyL = FractionRing (MvPolynomial (Fin (m + 1)) L)
  let RyL := MvPolynomial (Fin (m + 1)) L
  let FyL := FractionRing RyL
  let ιRyL : RyL →+* FyL := algebraMap RyL FyL
  let ψ_R : Ry0 →+* RyL := (MvPolynomial.map (ιK.comp ιR)).comp σ_Ry
  let ψ : Ry0 →+* FyL := ιRyL.comp ψ_R
  have hιKR_inj : Function.Injective (ιK.comp ιR) :=
    ιK.injective.comp (IsFractionRing.injective R_t K)
  have hψ_Dy_ne : ψ D_y ≠ 0 := by
    intro h0
    have h1 : ψ_R D_y = 0 := IsFractionRing.injective RyL FyL (by rwa [map_zero])
    exact hσ_Dy_ne (MvPolynomial.map_injective _ hιKR_inj (by rwa [map_zero]))
  -- Verify Pf0.map ψ_R = MvPolynomial.finSuccEquiv L (m + 1) G_L
  have hPf0_G : Pf0.map ψ_R = MvPolynomial.finSuccEquiv L (m + 1) G_L := by
    let lhsH : MvPolynomial (Fin (m + 3)) k0 →+* Polynomial RyL :=
      (Polynomial.mapRingHom ψ_R).comp (MvPolynomial.finSuccEquiv k0 (m + 2)).toRingHom
    let rhsH : MvPolynomial (Fin (m + 3)) k0 →+* Polynomial RyL :=
      (MvPolynomial.finSuccEquiv L (m + 1)).toRingHom.comp
        ((MvPolynomial.map (ιK.comp ιR)).comp substR)
    have hEq : lhsH = rhsH := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change Polynomial.map ψ_R ((MvPolynomial.finSuccEquiv k0 (m + 2)) (C c)) =
          (MvPolynomial.finSuccEquiv L (m + 1)) (MvPolynomial.map (ιK.comp ιR) (substR (C c)))
        have hC_lhs : (MvPolynomial.finSuccEquiv k0 (m + 2)) (C c) = Polynomial.C (C c) := by
          change (MvPolynomial.finSuccEquiv k0 (m + 2)) (algebraMap k0 _ c) = _
          rw [AlgEquiv.commutes]; rfl
        have hC_rhs : MvPolynomial.map (ιK.comp ιR) (substR (C c)) = C (ιK (ιR (C c))) := by
          simp only [substR, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.map_C]
        rw [hC_lhs, Polynomial.map_C, hC_rhs]
        have hC_fse : (MvPolynomial.finSuccEquiv L (m + 1)) (C (ιK (ιR (C c)))) =
            Polynomial.C (C (ιK (ιR (C c)))) := by
          change (MvPolynomial.finSuccEquiv L (m + 1)) (algebraMap L _ (ιK (ιR (C c)))) = _
          rw [AlgEquiv.commutes]; rfl
        rw [hC_fse]
        dsimp only [ψ_R, σ_Ry, Ry0]
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.map_C]
        rfl
      · intro j
        refine Fin.cases ?_ (fun j1 => ?_) j
        · change Polynomial.map ψ_R ((MvPolynomial.finSuccEquiv k0 (m + 2)) (X 0)) =
            (MvPolynomial.finSuccEquiv L (m + 1)) (MvPolynomial.map (ιK.comp ιR) (substR (X 0)))
          rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
          have h0 : substR (X 0) = X 0 := by simp [substR, substR_vars]
          rw [h0, MvPolynomial.map_X, MvPolynomial.finSuccEquiv_X_zero]
        · refine Fin.lastCases ?_ (fun r => ?_) j1
          · have hlast : (Fin.last (m + 1) : Fin (m + 2)).succ = Fin.last (m + 2) := by ext; simp
            change Polynomial.map ψ_R ((MvPolynomial.finSuccEquiv k0 (m + 2)) (X (Fin.last (m + 1)).succ)) =
              (MvPolynomial.finSuccEquiv L (m + 1)) (MvPolynomial.map (ιK.comp ιR) (substR (X (Fin.last (m + 1)).succ)))
            rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, hlast]
            simp only [substR, MvPolynomial.eval₂Hom_X', substR_vars, Fin.snoc_last, map_add,
              map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
              MvPolynomial.finSuccEquiv_X_succ, ψ_R, σ_Ry, RingHom.comp_apply]
            have hC_fse : ∀ c : L, (MvPolynomial.finSuccEquiv L (m + 1)) (C c) = Polynomial.C (C c) := fun c => by
              change (MvPolynomial.finSuccEquiv L (m + 1)) (algebraMap L _ c) = _
              rw [AlgEquiv.commutes]; rfl
            simp only [hC_fse, ← Polynomial.C_mul, ← Polynomial.C_add, ← map_sum]
            congr 1
            rw [MvPolynomial.eval₂Hom_X', Fin.snoc_last]
            simp only [map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, RingHom.comp_apply]
          · change Polynomial.map ψ_R ((MvPolynomial.finSuccEquiv k0 (m + 2)) (X r.castSucc.succ)) =
              (MvPolynomial.finSuccEquiv L (m + 1)) (MvPolynomial.map (ιK.comp ιR) (substR (X r.castSucc.succ)))
            rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
            have hL : ψ_R (X r.castSucc) = X r := by
              dsimp only [ψ_R, σ_Ry, Ry0]
              rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Fin.snoc_castSucc, MvPolynomial.map_X]
            have hR : substR (X r.castSucc.succ) = X r.succ := by
              rw [show r.castSucc.succ = r.succ.castSucc from rfl]
              dsimp only [substR, substR_vars]
              rw [MvPolynomial.eval₂Hom_X', Fin.snoc_castSucc]
            rw [hL, hR, MvPolynomial.map_X, MvPolynomial.finSuccEquiv_X_succ]
    exact RingHom.congr_fun hEq f0
  let toFyL : MvPolynomial (Fin (m + 2)) L →+* Polynomial FyL :=
    (Polynomial.mapRingHom ιRyL).comp (MvPolynomial.finSuccEquiv L (m + 1)).toRingHom
  have htoFyL_inj : Function.Injective toFyL :=
    (Polynomial.map_injective ιRyL (IsFractionRing.injective RyL FyL)).comp
      (MvPolynomial.finSuccEquiv L (m + 1)).injective
  have hG_cop_deriv : IsCoprime (toFyL G_L) (toFyL G_L).derivative := by
    have hmapG : Pf0.map ψ = toFyL G_L := by
      change Pf0.map (ιRyL.comp ψ_R) = (MvPolynomial.finSuccEquiv L (m + 1) G_L).map ιRyL
      rw [← Polynomial.map_map, hPf0_G]
    refine ⟨Polynomial.C (ψ D_y)⁻¹ * U_y.map ψ, Polynomial.C (ψ D_y)⁻¹ * V_y.map ψ, ?_⟩
    have hB := congrArg (Polynomial.map ψ) hBezout_y
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      hmapG] at hB
    calc Polynomial.C (ψ D_y)⁻¹ * U_y.map ψ * toFyL G_L +
          Polynomial.C (ψ D_y)⁻¹ * V_y.map ψ * (toFyL G_L).derivative
        = Polynomial.C (ψ D_y)⁻¹ * (U_y.map ψ * toFyL G_L + V_y.map ψ * (toFyL G_L).derivative) := by ring
      _ = Polynomial.C (ψ D_y)⁻¹ * Polynomial.C (ψ D_y) := by rw [hB]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hψ_Dy_ne, map_one]
  have hAB_cop : IsCoprime (toFyL A_L) (toFyL B_L) := by
    obtain ⟨U1, V1, hUV1⟩ := hG_cop_deriv
    have hGL : G_L = A_L * B_L := hG_L_AB
    rw [hGL, map_mul, Polynomial.derivative_mul] at hUV1
    refine ⟨U1 * toFyL B_L + V1 * (toFyL B_L).derivative, V1 * (toFyL A_L).derivative, ?_⟩
    linear_combination hUV1
  -- Deduce Δ_r A_L = 0 and Δ_r B_L = 0 for all r : Fin (m + 1)
  have hAL_monic := finSuccEquiv_monic_and_natDegree hA_L_deg hA_L_norm
  have hBL_monic := finSuccEquiv_monic_and_natDegree hB_L_deg hB_L_norm
  have hΔ_AB_zero : ∀ r : Fin (m + 1), deltaOp dL r A_L = 0 ∧ deltaOp dL r B_L = 0 := by
    intro r
    have hrel : deltaOp dL r A_L * B_L + A_L * deltaOp dL r B_L = 0 := by
      rw [← deltaOp_mul, ← hG_L_AB, hΔ_G r]
    have hrelF : toFyL (deltaOp dL r A_L) * toFyL B_L + toFyL A_L * toFyL (deltaOp dL r B_L) = 0 := by
      simpa [map_add, map_mul] using congrArg toFyL hrel
    have hA_dvd : toFyL A_L ∣ toFyL (deltaOp dL r A_L) := by
      have hdvd_prod : toFyL A_L ∣ toFyL (deltaOp dL r A_L) * toFyL B_L :=
        ⟨-toFyL (deltaOp dL r B_L), by linear_combination hrelF⟩
      exact hAB_cop.dvd_of_dvd_mul_right hdvd_prod
    have hB_dvd : toFyL B_L ∣ toFyL (deltaOp dL r B_L) := by
      have hdvd_prod : toFyL B_L ∣ toFyL A_L * toFyL (deltaOp dL r B_L) :=
        ⟨-toFyL (deltaOp dL r A_L), by linear_combination hrelF⟩
      exact hAB_cop.symm.dvd_of_dvd_mul_left hdvd_prod
    have hΔA0 : deltaOp dL r A_L = 0 := by
      by_contra hne
      have hneF : toFyL (deltaOp dL r A_L) ≠ 0 := fun h0 => hne (htoFyL_inj (by rwa [map_zero]))
      have hdegA : (toFyL A_L).natDegree = d1 := by
        change ((MvPolynomial.finSuccEquiv L (m + 1) A_L).map ιRyL).natDegree = d1
        rw [hAL_monic.1.natDegree_map, hAL_monic.2]
      have hdegΔ : (toFyL (deltaOp dL r A_L)).natDegree < d1 := by
        refine (Polynomial.natDegree_lt_iff_degree_lt hneF).mpr ?_
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro n hn
        change ((MvPolynomial.finSuccEquiv L (m + 1) (deltaOp dL r A_L)).map ιRyL).coeff n = 0
        rw [Polynomial.coeff_map]
        have hc0 : (MvPolynomial.finSuccEquiv L (m + 1) (deltaOp dL r A_L)).coeff n = 0 := by
          ext e
          rw [MvPolynomial.coeff_zero, MvPolynomial.finSuccEquiv_coeff_coeff]
          exact coeff_deltaOp_eq_zero_of_le_zero dL r hA_L_deg hA_L_norm (by simp [Finsupp.cons_zero, hn])
        rw [hc0, map_zero]
      have hle := Polynomial.natDegree_le_of_dvd hA_dvd hneF
      omega
    have hΔB0 : deltaOp dL r B_L = 0 := by
      by_contra hne
      have hneF : toFyL (deltaOp dL r B_L) ≠ 0 := fun h0 => hne (htoFyL_inj (by rwa [map_zero]))
      have hdegB : (toFyL B_L).natDegree = d2 := by
        change ((MvPolynomial.finSuccEquiv L (m + 1) B_L).map ιRyL).natDegree = d2
        rw [hBL_monic.1.natDegree_map, hBL_monic.2]
      have hdegΔ : (toFyL (deltaOp dL r B_L)).natDegree < d2 := by
        refine (Polynomial.natDegree_lt_iff_degree_lt hneF).mpr ?_
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro n hn
        change ((MvPolynomial.finSuccEquiv L (m + 1) (deltaOp dL r B_L)).map ιRyL).coeff n = 0
        rw [Polynomial.coeff_map]
        have hc0 : (MvPolynomial.finSuccEquiv L (m + 1) (deltaOp dL r B_L)).coeff n = 0 := by
          ext e
          rw [MvPolynomial.coeff_zero, MvPolynomial.finSuccEquiv_coeff_coeff]
          exact coeff_deltaOp_eq_zero_of_le_zero dL r hB_L_deg hB_L_norm (by simp [Finsupp.cons_zero, hn])
        rw [hc0, map_zero]
      have hle := Polynomial.natDegree_le_of_dvd hB_dvd hneF
      omega
    exact ⟨hΔA0, hΔB0⟩
  -- Commutativity of dL and top-degree peeling ⇒ every coefficient of A_L and B_L is in R_t!
  have hcomm_K : ∀ (i j : Fin (m + 2)) (c : K), dK i (dK j c) = dK j (dK i c) := by
    intro i j c
    have hpd_comm : ∀ p : R_t, MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
        MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := fun p => by
      ext e
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
      by_cases hij : i = j
      · subst hij; rfl
      · rw [add_right_comm e (Finsupp.single j 1) (Finsupp.single i 1)]
        simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
        ring
    obtain ⟨⟨p, q', hq'⟩, hrep⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R_t) c
    dsimp only at hrep
    have hqK : ιR q' ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hq' (IsFractionRing.injective R_t K (by rwa [map_zero]))
    have hc_eq : ιR p = c * ιR q' := by
      have hspec := IsLocalization.mk'_spec' (S := K) (M := nonZeroDivisors R_t) p ⟨q', hq'⟩
      rw [hrep] at hspec; change ιR q' * c = ιR p at hspec; rw [← hspec, mul_comm]
    let Cij : RingDeriv K := (dK i).comm (dK j)
    have hC_R : ∀ r : R_t, Cij (ιR r) = 0 := fun r => by
      change dK i (dK j (ιR r)) - dK j (dK i (ιR r)) = 0
      rw [hdK j r, hdK i (MvPolynomial.pderiv j r), hdK i r, hdK j (MvPolynomial.pderiv i r), hpd_comm, sub_self]
    have h1 := congrArg Cij hc_eq
    rw [hC_R p, Cij.map_mul, hC_R q', mul_zero, add_zero] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_right hqK)
  have hcomm_L : ∀ (i j : Fin (m + 2)) (y : L), dL i (dL j y) = dL j (dL i y) := fun i j =>
    RingDeriv.comm_of_extend_finite (hdL i) (hdL j) (hcomm_K i j)
  have hA_in_R : ∀ e : Fin (m + 2) →₀ ℕ, ∃ p : R_t, MvPolynomial.coeff e A_L = ιK (ιR p) := fun e =>
    mem_mvPoly_of_nilpotent_derivs hk0_cl embL hembL_k0 dK hdK dL hdL
      (nilpotent_of_deltaOp_zero dL hcomm_L (fun r => (hΔ_AB_zero r).1) e)
  have hB_in_R : ∀ e : Fin (m + 2) →₀ ℕ, ∃ p : R_t, MvPolynomial.coeff e B_L = ιK (ιR p) := fun e =>
    mem_mvPoly_of_nilpotent_derivs hk0_cl embL hembL_k0 dK hdK dL hdL
      (nilpotent_of_deltaOp_zero dL hcomm_L (fun r => (hΔ_AB_zero r).2) e)
  let A_R : MvPolynomial (Fin (m + 2)) R_t :=
    ∑ e ∈ A_L.support, MvPolynomial.monomial e (Classical.choose (hA_in_R e))
  let B_R : MvPolynomial (Fin (m + 2)) R_t :=
    ∑ e ∈ B_L.support, MvPolynomial.monomial e (Classical.choose (hB_in_R e))
  have hA_R_map : MvPolynomial.map (ιK.comp ιR) A_R = A_L := by
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_map]
    change (ιK.comp ιR) (MvPolynomial.lcoeff R_t e A_R) = MvPolynomial.coeff e A_L
    dsimp only [A_R]; rw [map_sum]
    simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    by_cases he : e ∈ A_L.support
    · rw [Finset.sum_eq_single e]
      · rw [if_pos rfl]; exact (Classical.choose_spec (hA_in_R e)).symm
      · intro b _ hbe; rw [if_neg hbe]
      · intro h; exact (h he).elim
    · rw [Finset.sum_eq_zero, map_zero, MvPolynomial.notMem_support_iff.mp he]
      intro b hb; rw [if_neg (fun h : b = e => he (h ▸ hb))]
  have hB_R_map : MvPolynomial.map (ιK.comp ιR) B_R = B_L := by
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_map]
    change (ιK.comp ιR) (MvPolynomial.lcoeff R_t e B_R) = MvPolynomial.coeff e B_L
    dsimp only [B_R]; rw [map_sum]
    simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    by_cases he : e ∈ B_L.support
    · rw [Finset.sum_eq_single e]
      · rw [if_pos rfl]; exact (Classical.choose_spec (hB_in_R e)).symm
      · intro b _ hbe; rw [if_neg hbe]
      · intro h; exact (h he).elim
    · rw [Finset.sum_eq_zero, map_zero, MvPolynomial.notMem_support_iff.mp he]
      intro b hb; rw [if_neg (fun h : b = e => he (h ▸ hb))]
  have hgR_eq : g_R = A_R * B_R := by
    apply MvPolynomial.map_injective (ιK.comp ιR) hιKR_inj
    rw [map_mul, hA_R_map, hB_R_map]
    exact hG_L_AB
  have hA_R_deg : A_R.totalDegree ≤ d1 := by
    rw [← totalDegree_map_eq_of_injective _ hιKR_inj A_R, hA_R_map]; exact hA_L_deg
  have hB_R_deg : B_R.totalDegree ≤ d2 := by
    rw [← totalDegree_map_eq_of_injective _ hιKR_inj B_R, hB_R_map]; exact hB_L_deg
  have hA_R_norm : MvPolynomial.coeff (Finsupp.single 0 d1) A_R = 1 := by
    apply hιKR_inj
    rw [← MvPolynomial.coeff_map, hA_R_map, hA_L_norm, map_one]
  have hB_R_norm : MvPolynomial.coeff (Finsupp.single 0 d2) B_R = 1 := by
    apply hιKR_inj
    rw [← MvPolynomial.coeff_map, hB_R_map, hB_L_norm, map_one]
  -- Specialize t₀ ↦ z_{m+3}, t_{r+1} ↦ 0 to factor f0 = spec A_R * spec B_R in k₀[z₀, z₂, …, z_{m+3}]!
  let spec_t : R_t →+* MvPolynomial (Fin (m + 3)) k0 :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (Fin.cases (X (Fin.last (m + 2))) (fun _ => (0 : MvPolynomial (Fin (m + 3)) k0)))
  let spec : MvPolynomial (Fin (m + 2)) R_t →+* MvPolynomial (Fin (m + 3)) k0 :=
    MvPolynomial.eval₂Hom spec_t (fun i : Fin (m + 2) => X i.castSucc)
  have hspec_subst : spec.comp substR = RingHom.id (MvPolynomial (Fin (m + 3)) k0) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, RingHom.id_apply]
      dsimp only [substR, spec, spec_t, R_t]
      rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    · intro j
      rw [RingHom.comp_apply, RingHom.id_apply]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · dsimp only [substR, substR_vars, spec, spec_t, R_t]
        rw [MvPolynomial.eval₂Hom_X', Fin.snoc_last, map_add, map_sum]
        simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero]
      · dsimp only [substR, substR_vars, spec, R_t]
        rw [MvPolynomial.eval₂Hom_X', Fin.snoc_castSucc, MvPolynomial.eval₂Hom_X']
  have hf0_fac : f0 = spec A_R * spec B_R := by
    have h1 := RingHom.congr_fun hspec_subst f0
    change spec g_R = f0 at h1
    rw [← h1, hgR_eq, map_mul]
  have hspec_fse : ∀ P : MvPolynomial (Fin (m + 2)) R_t,
      MvPolynomial.finSuccEquiv k0 (m + 2) (spec P) =
        (MvPolynomial.finSuccEquiv R_t (m + 1) P).map spec_Ry := by
    intro P
    let lhsH : MvPolynomial (Fin (m + 2)) R_t →+* Polynomial Ry0 :=
      (MvPolynomial.finSuccEquiv k0 (m + 2)).toRingHom.comp spec
    let rhsH : MvPolynomial (Fin (m + 2)) R_t →+* Polynomial Ry0 :=
      (Polynomial.mapRingHom spec_Ry).comp (MvPolynomial.finSuccEquiv R_t (m + 1)).toRingHom
    have hEq : lhsH = rhsH := by
      apply MvPolynomial.ringHom_ext
      · intro p
        change (MvPolynomial.finSuccEquiv k0 (m + 2)) (spec (C p)) =
          Polynomial.map spec_Ry ((MvPolynomial.finSuccEquiv R_t (m + 1)) (C p))
        dsimp only [spec]
        rw [MvPolynomial.eval₂Hom_C]
        have hC_rhs : (MvPolynomial.finSuccEquiv R_t (m + 1)) (C p) = Polynomial.C (C p) := by
          change (MvPolynomial.finSuccEquiv R_t (m + 1)) (algebraMap R_t _ p) = _
          rw [AlgEquiv.commutes]; rfl
        rw [hC_rhs, Polynomial.map_C]
        let φ1 : R_t →+* Polynomial Ry0 := (MvPolynomial.finSuccEquiv k0 (m + 2)).toRingHom.comp spec_t
        let φ2 : R_t →+* Polynomial Ry0 := Polynomial.C.comp (spec_Ry.comp MvPolynomial.C)
        have hpEq : φ1 = φ2 := by
          apply MvPolynomial.ringHom_ext
          · intro c
            dsimp only [φ1, φ2, spec_t, spec_Ry, spec_tRy, R_t, Ry0]
            rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
              MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
            change (MvPolynomial.finSuccEquiv k0 (m + 2)) (algebraMap k0 _ c) = Polynomial.C (C c)
            rw [AlgEquiv.commutes]; rfl
          · intro j
            refine Fin.cases ?_ (fun r => ?_) j
            · have hlast : (Fin.last (m + 1) : Fin (m + 2)).succ = Fin.last (m + 2) := by ext; simp
              dsimp only [φ1, φ2, spec_t, spec_Ry, spec_tRy, R_t, Ry0]
              rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
                MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
              simp only [Fin.cases_zero]
              change (MvPolynomial.finSuccEquiv k0 (m + 2)) (X (Fin.last (m + 2))) =
                Polynomial.C (X (Fin.last (m + 1)))
              rw [← hlast, MvPolynomial.finSuccEquiv_X_succ]
            · dsimp only [φ1, φ2, spec_t, spec_Ry, spec_tRy, R_t, Ry0]
              rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
                MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
              simp only [Fin.cases_succ, map_zero]
        exact RingHom.congr_fun hpEq p
      · intro i
        change (MvPolynomial.finSuccEquiv k0 (m + 2)) (spec (X i)) =
          Polynomial.map spec_Ry ((MvPolynomial.finSuccEquiv R_t (m + 1)) (X i))
        dsimp only [spec]
        rw [MvPolynomial.eval₂Hom_X']
        refine Fin.cases ?_ (fun r => ?_) i
        · rw [show (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) from rfl,
            MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]
        · rw [show r.succ.castSucc = r.castSucc.succ from rfl,
            MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
          dsimp only [spec_Ry]
          rw [MvPolynomial.eval₂Hom_X']
    exact RingHom.congr_fun hEq P
  have hAR_monic := finSuccEquiv_monic_and_natDegree hA_R_deg hA_R_norm
  have hBR_monic := finSuccEquiv_monic_and_natDegree hB_R_deg hB_R_norm
  have hspecA_nu : ¬ IsUnit (spec A_R) := by
    intro hu
    have huP : IsUnit (MvPolynomial.finSuccEquiv k0 (m + 2) (spec A_R)) :=
      hu.map (MvPolynomial.finSuccEquiv k0 (m + 2)).toRingHom
    obtain ⟨u, hu_eq⟩ := huP
    have hmul : (u : Polynomial Ry0) * (u⁻¹ : (Polynomial Ry0)ˣ) = 1 := u.mul_inv
    have hnd0 : (u : Polynomial Ry0).natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hmul
      rw [Polynomial.natDegree_mul u.ne_zero u⁻¹.ne_zero, Polynomial.natDegree_one] at h
      omega
    rw [hu_eq, hspec_fse, hAR_monic.1.natDegree_map, hAR_monic.2] at hnd0
    omega
  have hspecB_nu : ¬ IsUnit (spec B_R) := by
    intro hu
    have huP : IsUnit (MvPolynomial.finSuccEquiv k0 (m + 2) (spec B_R)) :=
      hu.map (MvPolynomial.finSuccEquiv k0 (m + 2)).toRingHom
    obtain ⟨u, hu_eq⟩ := huP
    have hmul : (u : Polynomial Ry0) * (u⁻¹ : (Polynomial Ry0)ˣ) = 1 := u.mul_inv
    have hnd0 : (u : Polynomial Ry0).natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hmul
      rw [Polynomial.natDegree_mul u.ne_zero u⁻¹.ne_zero, Polynomial.natDegree_one] at h
      omega
    rw [hu_eq, hspec_fse, hBR_monic.1.natDegree_map, hBR_monic.2] at hnd0
    omega
  rcases hf0_irr.isUnit_or_isUnit hf0_fac with hA_u | hB_u
  · exact hspecA_nu hA_u
  · exact hspecB_nu hB_u

/-- Single-polynomial Bertini theorem: if `q ∈ ℂ[z₀, …, z_{m+3}]` is irreducible, homogeneous of
degree `d ≥ 2`, normalized `eval (Pi.single 0 1) q = 1`, with all coefficients in `k₀ ≤ ℂ`
(algebraically closed in `ℂ`), and `a : Fin (m + 2) → ℂ` are algebraically independent over `k₀`,
then `restrictHyperplane a q` is irreducible! -/
lemma bertini_single_irreducible {m d : ℕ} {k0 : Subfield ℂ}
    (hk0_cl : ∀ z : ℂ, IsAlgebraic k0 z → z ∈ k0)
    {a : Fin (m + 2) → ℂ}
    (ha_inj : Function.Injective (MvPolynomial.aeval a : MvPolynomial (Fin (m + 2)) k0 →ₐ[k0] ℂ))
    {q : MvPolynomial (Fin (m + 4)) ℂ}
    (hq_irr : Irreducible q) (hq_hom : q.IsHomogeneous d) (hd2 : 2 ≤ d)
    (hq_norm : MvPolynomial.eval (Pi.single 0 1) q = 1)
    (hq_k0 : ∀ e : Fin (m + 4) →₀ ℕ, MvPolynomial.coeff e q ∈ k0) :
    Irreducible (restrictHyperplane a q) := by
  classical
  let qH : MvPolynomial (Fin (m + 3)) ℂ := restrictHyperplane a q
  have hqH_hom : qH.IsHomogeneous d := isHomogeneous_restrictHyperplane a hq_hom
  have hqH_norm : MvPolynomial.eval (Pi.single 0 1) qH = 1 := by
    rw [eval_restrictHyperplane, hyperplaneMap_single_zero, hq_norm]
  have hqH_ne : qH ≠ 0 := fun h0 => one_ne_zero (by rw [← hqH_norm, h0, map_zero])
  have hqH_nu : ¬ IsUnit qH := fun hu => by
    obtain ⟨c, _, hC⟩ := associated_iff_exists_unit_C.mp (associated_one_iff_isUnit.mpr hu).symm
    have h0 : qH.totalDegree = 0 := by rw [hC, mul_one, MvPolynomial.totalDegree_C]
    rw [hqH_hom.totalDegree hqH_ne] at h0; omega
  -- Lift q to q0 ∈ k0[z₀, …, z_{m+3}] and dehomogenize to f0 ∈ k0[z₀, z₂, …, z_{m+3}]
  let q0 : MvPolynomial (Fin (m + 4)) k0 :=
    ∑ e ∈ q.support, MvPolynomial.monomial e ⟨MvPolynomial.coeff e q, hq_k0 e⟩
  have hq0_map : MvPolynomial.map (algebraMap k0 ℂ) q0 = q := by
    ext e
    rw [MvPolynomial.coeff_map]
    change (MvPolynomial.lcoeff k0 e q0 : ℂ) = MvPolynomial.coeff e q
    dsimp only [q0]; rw [map_sum]
    simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    by_cases he : e ∈ q.support
    · rw [Finset.sum_eq_single e]
      · rw [if_pos rfl]
      · intro b _ hbe; rw [if_neg hbe]
      · intro h; exact (h he).elim
    · rw [Finset.sum_eq_zero, Subfield.coe_zero, MvPolynomial.notMem_support_iff.mp he]
      intro b hb; rw [if_neg (fun h : b = e => he (h ▸ hb))]
  let f0 : MvPolynomial (Fin (m + 3)) k0 := dehom q0
  have hf0_map : MvPolynomial.map (algebraMap k0 ℂ) f0 = dehom q := by
    rw [← hq0_map]
    let lhsH : MvPolynomial (Fin (m + 4)) k0 →+* MvPolynomial (Fin (m + 3)) ℂ :=
      (MvPolynomial.map (algebraMap k0 ℂ)).comp dehom.toRingHom
    let rhsH : MvPolynomial (Fin (m + 4)) k0 →+* MvPolynomial (Fin (m + 3)) ℂ :=
      dehom.toRingHom.comp (MvPolynomial.map (algebraMap k0 ℂ))
    have hEq : lhsH = rhsH := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [lhsH, rhsH, dehom]
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [lhsH, rhsH, dehom, skipOne_zero]
        · refine Fin.cases ?_ (fun k => ?_) i
          · simp [lhsH, rhsH, dehom, skipOne_one]
          · simp [lhsH, rhsH, dehom, skipOne_succ_succ]
    exact RingHom.congr_fun hEq q0
  have hfq_irr : Irreducible (dehom q) := irreducible_dehom hq_irr hq_hom hq_norm
  have hf0_irr : Irreducible f0 := by
    constructor
    · intro hu; exact hfq_irr.not_isUnit (hf0_map ▸ hu.map _)
    · intro u v huv
      have hC : dehom q = MvPolynomial.map (algebraMap k0 ℂ) u * MvPolynomial.map (algebraMap k0 ℂ) v := by
        rw [← hf0_map, huv, map_mul]
      rcases hfq_irr.isUnit_or_isUnit hC with hu | hv
      · left
        have hdeg0 : (MvPolynomial.map (algebraMap k0 ℂ) u).totalDegree = 0 := by
          obtain ⟨c, _, hCc⟩ := associated_iff_exists_unit_C.mp (associated_one_iff_isUnit.mpr hu).symm
          rw [hCc, mul_one, MvPolynomial.totalDegree_C]
        have hu_deg0 : u.totalDegree = 0 := by
          rw [← hdeg0]
          exact (totalDegree_map_eq_of_injective _ (algebraMap k0 ℂ).injective u).symm
        have huC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hu_deg0
        have hc0 : MvPolynomial.coeff 0 u ≠ 0 := fun h0 => by
          apply hu.ne_zero; rw [huC, h0, map_zero, map_zero]
        rw [huC]; exact (IsUnit.mk0 _ hc0).map MvPolynomial.C
      · right
        have hdeg0 : (MvPolynomial.map (algebraMap k0 ℂ) v).totalDegree = 0 := by
          obtain ⟨c, _, hCc⟩ := associated_iff_exists_unit_C.mp (associated_one_iff_isUnit.mpr hv).symm
          rw [hCc, mul_one, MvPolynomial.totalDegree_C]
        have hv_deg0 : v.totalDegree = 0 := by
          rw [← hdeg0]
          exact (totalDegree_map_eq_of_injective _ (algebraMap k0 ℂ).injective v).symm
        have hvC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hv_deg0
        have hc0 : MvPolynomial.coeff 0 v ≠ 0 := fun h0 => by
          apply hv.ne_zero; rw [hvC, h0, map_zero, map_zero]
        rw [hvC]; exact (IsUnit.mk0 _ hc0).map MvPolynomial.C
  -- Prove Irreducible qH by contradiction
  refine ⟨hqH_nu, fun U V hUV => ?_⟩
  change qH = U * V at hUV
  by_contra hnu
  push Not at hnu
  obtain ⟨hU_nu, hV_nu⟩ := hnu
  have hU_ne : U ≠ 0 := left_ne_zero_of_mul (hUV ▸ hqH_ne)
  have hV_ne : V ≠ 0 := right_ne_zero_of_mul (hUV ▸ hqH_ne)
  obtain ⟨hU_hom, hV_hom, hd_sum⟩ := isHomogeneous_of_mul hU_ne hV_ne (hUV ▸ hqH_hom)
  let d1 := U.totalDegree
  let d2 := V.totalDegree
  have hd1_pos : 1 ≤ d1 := by
    by_contra h0
    have hU0 : U.totalDegree = 0 := by omega
    have hUC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hU0
    have hc0 : MvPolynomial.coeff 0 U ≠ 0 := fun h => hU_ne (by rw [hUC, h, map_zero])
    exact hU_nu (by rw [hUC]; exact (IsUnit.mk0 _ hc0).map MvPolynomial.C)
  have hd2_pos : 1 ≤ d2 := by
    by_contra h0
    have hV0 : V.totalDegree = 0 := by omega
    have hVC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hV0
    have hc0 : MvPolynomial.coeff 0 V ≠ 0 := fun h => hV_ne (by rw [hVC, h, map_zero])
    exact hV_nu (by rw [hVC]; exact (IsUnit.mk0 _ hc0).map MvPolynomial.C)
  -- Normalize U and V at Pi.single 0 1
  have hUV_eval : MvPolynomial.eval (Pi.single 0 1) U * MvPolynomial.eval (Pi.single 0 1) V = 1 := by
    rw [← map_mul, ← hUV, hqH_norm]
  have hcU_ne : MvPolynomial.eval (Pi.single 0 1) U ≠ 0 := left_ne_zero_of_mul (hUV_eval ▸ one_ne_zero)
  have hcV_ne : MvPolynomial.eval (Pi.single 0 1) V ≠ 0 := right_ne_zero_of_mul (hUV_eval ▸ one_ne_zero)
  let U' := C (MvPolynomial.eval (Pi.single 0 1) U)⁻¹ * U
  let V' := C (MvPolynomial.eval (Pi.single 0 1) V)⁻¹ * V
  have hU'_hom : U'.IsHomogeneous d1 := by
    simpa using (MvPolynomial.isHomogeneous_C _ _).mul hU_hom
  have hV'_hom : V'.IsHomogeneous d2 := by
    simpa using (MvPolynomial.isHomogeneous_C _ _).mul hV_hom
  have hU'_norm : MvPolynomial.eval (Pi.single 0 1) U' = 1 := by
    simp [U', inv_mul_cancel₀ hcU_ne]
  have hV'_norm : MvPolynomial.eval (Pi.single 0 1) V' = 1 := by
    simp [V', inv_mul_cancel₀ hcV_ne]
  have hUV'_eq : qH = U' * V' := by
    have hinv : (MvPolynomial.eval (Pi.single 0 1) U)⁻¹ * (MvPolynomial.eval (Pi.single 0 1) V)⁻¹ = 1 := by
      rw [← mul_inv, hUV_eval, inv_one]
    calc qH = U * V := hUV
      _ = C ((MvPolynomial.eval (Pi.single 0 1) U)⁻¹ * (MvPolynomial.eval (Pi.single 0 1) V)⁻¹) * (U * V) := by
          rw [hinv, map_one, one_mul]
      _ = U' * V' := by simp only [U', V', map_mul]; ring
  -- Dehomogenize qH = U' * V' to g = A * B in ℂ[z₀, z₂, …, z_{m+2}]
  let g : MvPolynomial (Fin (m + 2)) ℂ := dehom qH
  let A : MvPolynomial (Fin (m + 2)) ℂ := dehom U'
  let B : MvPolynomial (Fin (m + 2)) ℂ := dehom V'
  have hg_AB : g = A * B := by rw [← map_mul, ← hUV'_eq]
  have hA_deg : A.totalDegree ≤ d1 := by
    calc A.totalDegree ≤ U'.totalDegree := dehom_totalDegree_le U'
      _ ≤ d1 := hU'_hom.totalDegree_le
  have hB_deg : B.totalDegree ≤ d2 := by
    calc B.totalDegree ≤ V'.totalDegree := dehom_totalDegree_le V'
      _ ≤ d2 := hV'_hom.totalDegree_le
  have hA_norm : MvPolynomial.coeff (Finsupp.single 0 d1) A = 1 := by
    rw [coeff_single_zero_dehom_of_isHomogeneous hU'_hom, hU'_norm]
  have hB_norm : MvPolynomial.coeff (Finsupp.single 0 d2) B = 1 := by
    rw [coeff_single_zero_dehom_of_isHomogeneous hV'_hom, hV'_norm]
  -- Build R_t = k0[t₀, …, t_{m+1}], K = FractionRing R_t, K_sub ≤ ℂ, K_alg = algSubfieldInC K_sub
  let R_t := MvPolynomial (Fin (m + 2)) k0
  let K := FractionRing R_t
  let ιR : R_t →+* K := algebraMap R_t K
  let K_sub : Subfield ℂ := Subfield.closure ((k0 : Set ℂ) ∪ Set.range a)
  let K_alg : Subfield ℂ := algSubfieldInC K_sub
  have : IsAlgClosed K_alg := isAlgClosed_algSubfieldInC K_sub
  let ev_a : R_t →+* K_sub :=
    MvPolynomial.eval₂Hom
      (RingHom.codRestrict (algebraMap k0 ℂ) K_sub.toSubring fun x => Subfield.subset_closure (Or.inl x.2))
      (fun j => ⟨a j, Subfield.subset_closure (Or.inr ⟨j, rfl⟩)⟩)
  have hev_a_val : ∀ p : R_t, (ev_a p : ℂ) = MvPolynomial.aeval a p := by
    intro p
    let φ : R_t →+* ℂ := K_sub.subtype.comp ev_a
    have hEq : φ = (MvPolynomial.aeval a : R_t →ₐ[k0] ℂ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x; simp [φ, ev_a]
      · intro j; simp [φ, ev_a]
    exact RingHom.congr_fun hEq p
  have hev_a_inj : Function.Injective ev_a := fun p1 p2 h =>
    ha_inj (by rw [← hev_a_val, ← hev_a_val, h])
  let φK : K →+* K_sub := IsFractionRing.lift hev_a_inj
  have hφK_surj : Function.Surjective φK := by
    let imF : Subfield ℂ := φK.fieldRange.map K_sub.subtype
    have hle : K_sub ≤ imF := by
      refine Subfield.closure_le.mpr ?_
      rintro z (hz | ⟨j, rfl⟩)
      · refine ⟨⟨z, Subfield.subset_closure (Or.inl hz)⟩, ⟨ιR (C ⟨z, hz⟩), ?_⟩, rfl⟩
        apply Subtype.ext
        rw [IsFractionRing.lift_algebraMap, hev_a_val]
        simp only [MvPolynomial.aeval_C]
        rfl
      · refine ⟨⟨a j, Subfield.subset_closure (Or.inr ⟨j, rfl⟩)⟩, ⟨ιR (X j), ?_⟩, rfl⟩
        apply Subtype.ext
        rw [IsFractionRing.lift_algebraMap, hev_a_val]
        simp
    intro ⟨z, hz⟩
    obtain ⟨y, ⟨w, hw⟩, hyz⟩ := hle hz
    refine ⟨w, Subtype.ext ?_⟩
    simpa [hw] using hyz
  let eK : K ≃+* K_sub := RingEquiv.ofBijective φK ⟨φK.injective, hφK_surj⟩
  let ιK_alg : K →+* K_alg := (Subfield.inclusion (le_algSubfieldInC K_sub)).comp φK
  let : Algebra K K_alg := ιK_alg.toAlgebra
  have hK_alg_int : ∀ z : K_alg, IsIntegral K z := by
    intro z
    have hz_sub : IsIntegral K_sub (z : ℂ) := z.2
    obtain ⟨P, hP_mon, hPz⟩ := hz_sub
    refine ⟨P.map eK.symm.toRingHom, hP_mon.map _, ?_⟩
    apply Subtype.ext
    have h1 : ((Polynomial.eval₂ (algebraMap K K_alg) z (P.map eK.symm.toRingHom) : K_alg) : ℂ) =
        Polynomial.eval₂ (algebraMap K_sub ℂ) (z : ℂ) P := by
      rw [Polynomial.eval₂_map]
      have h2 := Polynomial.hom_eval₂ P ((algebraMap K K_alg).comp eK.symm.toRingHom) K_alg.subtype z
      change ((Polynomial.eval₂ ((algebraMap K K_alg).comp eK.symm.toRingHom) z P : K_alg) : ℂ) =
        Polynomial.eval₂ (K_alg.subtype.comp ((algebraMap K K_alg).comp eK.symm.toRingHom)) (z : ℂ) P at h2
      have hcomp : K_alg.subtype.comp ((algebraMap K K_alg).comp eK.symm.toRingHom) =
          algebraMap K_sub ℂ := by
        apply RingHom.ext
        intro x
        change ((φK (eK.symm x) : K_sub) : ℂ) = (x : ℂ)
        have hfx : φK (eK.symm x) = x := eK.apply_symm_apply x
        rw [hfx]
      rw [h2, hcomp]
    rw [h1, hPz]
    rfl
  -- Express g as substR f0 mapped along R_t → K → K_alg → ℂ!
  let substR_vars : Fin (m + 3) → MvPolynomial (Fin (m + 2)) R_t :=
    Fin.snoc (fun i : Fin (m + 2) => X i)
      (C (X 0) + ∑ r : Fin (m + 1), C (X r.succ) * X r.succ)
  let substR : MvPolynomial (Fin (m + 3)) k0 →+* MvPolynomial (Fin (m + 2)) R_t :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) substR_vars
  let g_R : MvPolynomial (Fin (m + 2)) R_t := substR f0
  let g_alg : MvPolynomial (Fin (m + 2)) K_alg := MvPolynomial.map (ιK_alg.comp ιR) g_R
  have hg_alg_map : MvPolynomial.map (algebraMap K_alg ℂ) g_alg = g := by
    have h1 : MvPolynomial.map (algebraMap K_alg ℂ) g_alg =
        MvPolynomial.map (MvPolynomial.aeval a : R_t →ₐ[k0] ℂ).toRingHom g_R := by
      rw [MvPolynomial.map_map]
      have hcomp : (algebraMap K_alg ℂ).comp (ιK_alg.comp ιR) =
          (MvPolynomial.aeval a : R_t →ₐ[k0] ℂ).toRingHom := by
        apply RingHom.ext
        intro p
        change ((φK (ιR p) : K_sub) : ℂ) = MvPolynomial.aeval a p
        rw [IsFractionRing.lift_algebraMap, hev_a_val]
      rw [hcomp]
    rw [h1]
    have hfun := map_aeval_substR_dehom a q0
    simpa [g_R, f0, g, qH, hq0_map, substR, substR_vars] using hfun
  -- Nullstellensatz descent from ℂ to K_alg: produce A_alg, B_alg ∈ K_alg[z₀, z₂, …, z_{m+2}]
  -- Build finite sets of multi-indices of total degree ≤ d1, ≤ d2, ≤ d
  let allExps (N : ℕ) : Finset (Fin (m + 2) →₀ ℕ) :=
    (Finset.univ : Finset (Fin (m + 2) → Fin (N + 1))).image
      (fun f => Finsupp.equivFunOnFinite.symm (fun i => (f i).val))
  have hallExps_mem : ∀ (N : ℕ) (e : Fin (m + 2) →₀ ℕ),
      (e.sum fun _ c => c) ≤ N → e ∈ allExps N := by
    intro N e he
    refine Finset.mem_image.mpr ⟨fun i => ⟨e i, ?_⟩, Finset.mem_univ _, ?_⟩
    · have h1 : e i ≤ (e.sum fun _ c => c) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · ext i; simp
  let MA : Finset (Fin (m + 2) →₀ ℕ) := (allExps d1).filter (fun e => (e.sum fun _ c => c) ≤ d1)
  let MB : Finset (Fin (m + 2) →₀ ℕ) := (allExps d2).filter (fun e => (e.sum fun _ c => c) ≤ d2)
  let MD : Finset (Fin (m + 2) →₀ ℕ) := (allExps d).filter (fun e => (e.sum fun _ c => c) ≤ d)
  have hMA_iff : ∀ e, e ∈ MA ↔ (e.sum fun _ c => c) ≤ d1 := fun e =>
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hallExps_mem d1 e h, h⟩⟩
  have hMB_iff : ∀ e, e ∈ MB ↔ (e.sum fun _ c => c) ≤ d2 := fun e =>
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hallExps_mem d2 e h, h⟩⟩
  have hMD_iff : ∀ e, e ∈ MD ↔ (e.sum fun _ c => c) ≤ d := fun e =>
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hallExps_mem d e h, h⟩⟩
  let ι := {e // e ∈ MA} ⊕ {e // e ∈ MB}
  have h0A : Finsupp.single (0 : Fin (m + 2)) d1 ∈ MA :=
    (hMA_iff _).mpr (by simp [Finsupp.sum_single_index])
  have h0B : Finsupp.single (0 : Fin (m + 2)) d2 ∈ MB :=
    (hMB_iff _).mpr (by simp [Finsupp.sum_single_index])
  let eqPoly (e : Fin (m + 2) →₀ ℕ) : MvPolynomial ι K_alg :=
    (∑ ab ∈ (MA.attach ×ˢ MB.attach).filter (fun ab => ab.1.1 + ab.2.1 = e),
      X (Sum.inl ab.1) * X (Sum.inr ab.2)) - C (MvPolynomial.coeff e g_alg)
  let eqNormA : MvPolynomial ι K_alg := X (Sum.inl ⟨Finsupp.single 0 d1, h0A⟩) - 1
  let eqNormB : MvPolynomial ι K_alg := X (Sum.inr ⟨Finsupp.single 0 d2, h0B⟩) - 1
  let S_eq : Set (MvPolynomial ι K_alg) :=
    {eqNormA, eqNormB} ∪ (fun e => eqPoly e) '' (MD : Set (Fin (m + 2) →₀ ℕ))
  let I : Ideal (MvPolynomial ι K_alg) := Ideal.span S_eq
  -- Witness x_C : ι → ℂ showing I ≠ ⊤
  let x_C : ι → ℂ := Sum.elim (fun e => MvPolynomial.coeff e.1 A) (fun e => MvPolynomial.coeff e.1 B)
  have hx_C_zero : ∀ p ∈ S_eq, MvPolynomial.aeval x_C p = 0 := by
    rintro p ((rfl | rfl) | ⟨e, _, rfl⟩)
    · simp [eqNormA, x_C, hA_norm]
    · simp [eqNormB, x_C, hB_norm]
    · simp only [eqPoly, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, x_C,
        Sum.elim_inl, Sum.elim_inr]
      have hg_coeff : ((MvPolynomial.coeff e g_alg : K_alg) : ℂ) = MvPolynomial.coeff e g := by
        rw [← hg_alg_map, MvPolynomial.coeff_map]; rfl
      change (∑ ab ∈ (MA.attach ×ˢ MB.attach).filter (fun ab => ab.1.1 + ab.2.1 = e),
        MvPolynomial.coeff ab.1.1 A * MvPolynomial.coeff ab.2.1 B) -
        ((MvPolynomial.coeff e g_alg : K_alg) : ℂ) = 0
      rw [hg_coeff, hg_AB, sub_eq_zero]
      exact (coeff_mul_eq_sum_filter
        (fun a ha => (hMA_iff a).mpr (le_trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ha)) hA_deg))
        (fun b hb => (hMB_iff b).mpr (le_trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hb)) hB_deg)) e).symm
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial ι K_alg) ∈ I := htop.symm ▸ Submodule.mem_top
    have hzero : ∀ p ∈ I, MvPolynomial.aeval x_C p = 0 := by
      intro p hp
      refine Submodule.span_induction (fun q hq => hx_C_zero q hq) (by simp)
        (fun x y _ _ hx hy => by simp [hx, hy])
        (fun r x _ hx => by simp [smul_eq_mul, hx]) hp
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using hzero 1 h1)
  have hloc_ne : (MvPolynomial.zeroLocus K_alg I).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1_rad : (1 : MvPolynomial ι K_alg) ∈ I.radical := by
      have hrad := @MvPolynomial.vanishingIdeal_zeroLocus_eq_radical _ K_alg _ _ _ _
        (isAlgClosed_algSubfieldInC K_sub) _ I
      rw [hemp] at hrad
      rw [← hrad, MvPolynomial.mem_vanishingIdeal_iff]
      intro _ hx; exact False.elim hx
    obtain ⟨n, hn⟩ := h1_rad
    rw [one_pow] at hn
    exact hI_ne_top (Ideal.eq_top_of_isUnit_mem I hn isUnit_one)
  obtain ⟨x_alg, hx_alg⟩ := hloc_ne
  let A_alg : MvPolynomial (Fin (m + 2)) K_alg :=
    ∑ e ∈ MA.attach, MvPolynomial.monomial e.1 (x_alg (Sum.inl e))
  let B_alg : MvPolynomial (Fin (m + 2)) K_alg :=
    ∑ e ∈ MB.attach, MvPolynomial.monomial e.1 (x_alg (Sum.inr e))
  have hA_alg_coeff : ∀ e : Fin (m + 2) →₀ ℕ,
      MvPolynomial.coeff e A_alg =
        if h : e ∈ MA then x_alg (Sum.inl ⟨e, h⟩) else 0 := by
    intro e
    change MvPolynomial.lcoeff K_alg e A_alg = _
    dsimp only [A_alg]; rw [map_sum]
    simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    by_cases h : e ∈ MA
    · rw [dif_pos h, Finset.sum_eq_single ⟨e, h⟩]
      · rw [if_pos rfl]
      · intro b _ hbe; rw [if_neg (fun h' => hbe (Subtype.ext h'))]
      · intro h'; exact (h' (Finset.mem_attach _ _)).elim
    · rw [dif_neg h, Finset.sum_eq_zero]
      intro b _; rw [if_neg (fun h' : b.1 = e => h (h' ▸ b.2))]
  have hB_alg_coeff : ∀ e : Fin (m + 2) →₀ ℕ,
      MvPolynomial.coeff e B_alg =
        if h : e ∈ MB then x_alg (Sum.inr ⟨e, h⟩) else 0 := by
    intro e
    change MvPolynomial.lcoeff K_alg e B_alg = _
    dsimp only [B_alg]; rw [map_sum]
    simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    by_cases h : e ∈ MB
    · rw [dif_pos h, Finset.sum_eq_single ⟨e, h⟩]
      · rw [if_pos rfl]
      · intro b _ hbe; rw [if_neg (fun h' => hbe (Subtype.ext h'))]
      · intro h'; exact (h' (Finset.mem_attach _ _)).elim
    · rw [dif_neg h, Finset.sum_eq_zero]
      intro b _; rw [if_neg (fun h' : b.1 = e => h (h' ▸ b.2))]
  have hA_alg_deg : A_alg.totalDegree ≤ d1 := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro e he
    have hne := MvPolynomial.mem_support_iff.mp he
    rw [hA_alg_coeff] at hne
    by_cases h : e ∈ MA
    · exact (hMA_iff e).mp h
    · rw [dif_neg h] at hne; exact (hne rfl).elim
  have hB_alg_deg : B_alg.totalDegree ≤ d2 := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro e he
    have hne := MvPolynomial.mem_support_iff.mp he
    rw [hB_alg_coeff] at hne
    by_cases h : e ∈ MB
    · exact (hMB_iff e).mp h
    · rw [dif_neg h] at hne; exact (hne rfl).elim
  have hA_alg_norm : MvPolynomial.coeff (Finsupp.single 0 d1) A_alg = 1 := by
    rw [hA_alg_coeff, dif_pos h0A]
    have h0 := hx_alg eqNormA (Ideal.subset_span (Or.inl (Set.mem_insert _ _)))
    simp only [eqNormA, map_sub, MvPolynomial.aeval_X, map_one] at h0
    exact sub_eq_zero.mp h0
  have hB_alg_norm : MvPolynomial.coeff (Finsupp.single 0 d2) B_alg = 1 := by
    rw [hB_alg_coeff, dif_pos h0B]
    have h0 := hx_alg eqNormB (Ideal.subset_span (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    simp only [eqNormB, map_sub, MvPolynomial.aeval_X, map_one] at h0
    exact sub_eq_zero.mp h0
  have hg_alg_deg : g_alg.totalDegree ≤ d := by
    have hdeg_eq : g_alg.totalDegree = g.totalDegree := by
      rw [← hg_alg_map]
      exact (totalDegree_map_eq_of_injective _ (algebraMap K_alg ℂ).injective g_alg).symm
    rw [hdeg_eq, hg_AB]
    exact le_trans (MvPolynomial.totalDegree_mul A B) (by omega)
  have hg_alg_AB : g_alg = A_alg * B_alg := by
    apply MvPolynomial.ext; intro e
    by_cases he : e ∈ MD
    · have h0 := hx_alg (eqPoly e) (Ideal.subset_span (Or.inr ⟨e, he, rfl⟩))
      simp only [eqPoly, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply] at h0
      have heq := sub_eq_zero.mp h0
      rw [← heq]
      rw [coeff_mul_eq_sum_filter
        (fun a ha => (hMA_iff a).mpr (le_trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ha)) hA_alg_deg))
        (fun b hb => (hMB_iff b).mpr (le_trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hb)) hB_alg_deg)) e]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [hA_alg_coeff, dif_pos ab.1.2, hB_alg_coeff, dif_pos ab.2.2]
    · have hgt : d < (e.sum fun _ c => c) := by
        have := (hMD_iff e).not.mp he; omega
      have hL : MvPolynomial.coeff e g_alg = 0 := by
        by_contra hne
        have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        omega
      have hR : MvPolynomial.coeff e (A_alg * B_alg) = 0 := by
        by_contra hne
        have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        have h2 := le_trans (MvPolynomial.totalDegree_mul A_alg B_alg) (by omega : A_alg.totalDegree + B_alg.totalDegree ≤ d)
        omega
      rw [hL, hR]
  -- Finite extension L / K generated by the finitely many coefficients of A_alg and B_alg
  let S_AB : Finset K_alg :=
    (A_alg.support.image fun e => MvPolynomial.coeff e A_alg) ∪
    (B_alg.support.image fun e => MvPolynomial.coeff e B_alg)
  let L : IntermediateField K K_alg := IntermediateField.adjoin K (S_AB : Set K_alg)
  have : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun z _ => hK_alg_int z
  have hA_memL : ∀ e : Fin (m + 2) →₀ ℕ, MvPolynomial.coeff e A_alg ∈ L := fun e => by
    by_cases he : e ∈ A_alg.support
    · exact IntermediateField.subset_adjoin K _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
    · rw [MvPolynomial.notMem_support_iff.mp he]; exact L.zero_mem
  have hB_memL : ∀ e : Fin (m + 2) →₀ ℕ, MvPolynomial.coeff e B_alg ∈ L := fun e => by
    by_cases he : e ∈ B_alg.support
    · exact IntermediateField.subset_adjoin K _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
    · rw [MvPolynomial.notMem_support_iff.mp he]; exact L.zero_mem
  let A_L : MvPolynomial (Fin (m + 2)) L :=
    ∑ e ∈ A_alg.support, MvPolynomial.monomial e ⟨MvPolynomial.coeff e A_alg, hA_memL e⟩
  let B_L : MvPolynomial (Fin (m + 2)) L :=
    ∑ e ∈ B_alg.support, MvPolynomial.monomial e ⟨MvPolynomial.coeff e B_alg, hB_memL e⟩
  have hA_L_map : MvPolynomial.map L.val.toRingHom A_L = A_alg := by
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_map]
    change (MvPolynomial.lcoeff L e A_L : K_alg) = MvPolynomial.coeff e A_alg
    dsimp only [A_L]; rw [map_sum]
    simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    by_cases he : e ∈ A_alg.support
    · rw [Finset.sum_eq_single e]
      · rw [if_pos rfl]
      · intro b _ hbe; rw [if_neg hbe]
      · intro h; exact (h he).elim
    · rw [Finset.sum_eq_zero, ZeroMemClass.coe_zero, MvPolynomial.notMem_support_iff.mp he]
      intro b hb; rw [if_neg (fun h : b = e => he (h ▸ hb))]
  have hB_L_map : MvPolynomial.map L.val.toRingHom B_L = B_alg := by
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_map]
    change (MvPolynomial.lcoeff L e B_L : K_alg) = MvPolynomial.coeff e B_alg
    dsimp only [B_L]; rw [map_sum]
    simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    by_cases he : e ∈ B_alg.support
    · rw [Finset.sum_eq_single e]
      · rw [if_pos rfl]
      · intro b _ hbe; rw [if_neg hbe]
      · intro h; exact (h he).elim
    · rw [Finset.sum_eq_zero, ZeroMemClass.coe_zero, MvPolynomial.notMem_support_iff.mp he]
      intro b hb; rw [if_neg (fun h : b = e => he (h ▸ hb))]
  let ιK : K →+* L := algebraMap K L
  let G_L : MvPolynomial (Fin (m + 2)) L := MvPolynomial.map (ιK.comp ιR) g_R
  have hG_L_map : MvPolynomial.map L.val.toRingHom G_L = g_alg := by
    rw [MvPolynomial.map_map]
    rfl
  have hG_L_AB : G_L = A_L * B_L := by
    apply MvPolynomial.map_injective L.val.toRingHom L.val.injective
    rw [hG_L_map, map_mul, hA_L_map, hB_L_map, hg_alg_AB]
  have hA_L_deg : A_L.totalDegree ≤ d1 := by
    rw [← totalDegree_map_eq_of_injective L.val.toRingHom L.val.injective A_L, hA_L_map]
    exact hA_alg_deg
  have hB_L_deg : B_L.totalDegree ≤ d2 := by
    rw [← totalDegree_map_eq_of_injective L.val.toRingHom L.val.injective B_L, hB_L_map]
    exact hB_alg_deg
  have hA_L_norm : MvPolynomial.coeff (Finsupp.single 0 d1) A_L = 1 := by
    apply L.val.injective
    change L.val.toRingHom (MvPolynomial.coeff (Finsupp.single (0 : Fin (m + 2)) d1) A_L) = 1
    rw [← MvPolynomial.coeff_map, hA_L_map, hA_alg_norm]
  have hB_L_norm : MvPolynomial.coeff (Finsupp.single 0 d2) B_L = 1 := by
    apply L.val.injective
    change L.val.toRingHom (MvPolynomial.coeff (Finsupp.single (0 : Fin (m + 2)) d2) B_L) = 1
    rw [← MvPolynomial.coeff_map, hB_L_map, hB_alg_norm]
  have hf0_deg : f0.totalDegree ≤ d := by
    rw [← totalDegree_map_eq_of_injective (algebraMap k0 ℂ) (algebraMap k0 ℂ).injective f0,
      hf0_map]
    exact le_trans (dehom_totalDegree_le q) (hq_hom.totalDegree_le)
  have hf0_norm : MvPolynomial.coeff (Finsupp.single 0 d) f0 = 1 := by
    apply (algebraMap k0 ℂ).injective
    rw [← MvPolynomial.coeff_map, hf0_map, coeff_single_zero_dehom_of_isHomogeneous hq_hom, hq_norm, map_one]
  let embL : L →+* ℂ := K_alg.subtype.comp L.val.toRingHom
  have hembL_k0 : ∀ c : k0, embL (ιK (ιR (C c))) = c := fun c => by
    change ((φK (ιR (C c)) : K_sub) : ℂ) = (c : ℂ)
    rw [IsFractionRing.lift_algebraMap, hev_a_val]
    simp only [MvPolynomial.aeval_C]; rfl
  exact bertini_finite_ext_contradiction hk0_cl embL hembL_k0 hf0_irr hf0_deg hf0_norm
    hd1_pos hd2_pos hA_L_deg hB_L_deg hA_L_norm hB_L_norm hG_L_AB

/-- Simultaneous Bertini theorem for a finite family of irreducible homogeneous polynomials
`qs : Fin r → MvPolynomial (Fin (m + 4)) ℂ` of degrees `ds i ≥ 2` normalized at `e₀`. -/
theorem exists_simultaneous_bertini_hyperplane {m r : ℕ}
    (qs : Fin r → MvPolynomial (Fin (m + 4)) ℂ) (ds : Fin r → ℕ)
    (hirr : ∀ i, Irreducible (qs i))
    (hhom : ∀ i, (qs i).IsHomogeneous (ds i))
    (hdeg : ∀ i, 2 ≤ ds i)
    (hnorm : ∀ i, MvPolynomial.eval (Pi.single 0 1) (qs i) = 1)
    (hpair : ∀ i j, i ≠ j → ¬ Associated (qs i) (qs j)) :
    ∃ a : Fin (m + 2) → ℂ,
      (∀ i, Irreducible (restrictHyperplane a (qs i))) ∧
      (∀ i, (restrictHyperplane a (qs i)).IsHomogeneous (ds i)) ∧
      (∀ i j, i ≠ j → ¬ Associated (restrictHyperplane a (qs i)) (restrictHyperplane a (qs j))) := by
  classical
  let S : Finset ℂ :=
    Finset.univ.biUnion fun i : Fin r => (qs i).support.image fun e => MvPolynomial.coeff e (qs i)
  obtain ⟨k0, a, hk0_S, hk0_cl, ha_inj⟩ := exists_baseField_and_transcendental S (m + 2)
  have hq_k0 : ∀ (i : Fin r) (e : Fin (m + 4) →₀ ℕ), MvPolynomial.coeff e (qs i) ∈ k0 := by
    intro i e
    by_cases he : e ∈ (qs i).support
    · exact hk0_S _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ he⟩)
    · rw [MvPolynomial.notMem_support_iff.mp he]; exact k0.zero_mem
  refine ⟨a, ?_, fun i => isHomogeneous_restrictHyperplane a (hhom i), ?_⟩
  · intro i
    exact bertini_single_irreducible hk0_cl ha_inj (hirr i) (hhom i) (hdeg i) (hnorm i) (hq_k0 i)
  · intro i j hij hassoc
    obtain ⟨c, _, hc_eq⟩ := associated_iff_exists_unit_C.mp hassoc
    have hc1 : c = 1 := by
      have h1 := congrArg (MvPolynomial.eval (Pi.single 0 1)) hc_eq
      simp only [map_mul, MvPolynomial.eval_C, eval_restrictHyperplane, hyperplaneMap_single_zero,
        hnorm i, hnorm j, mul_one] at h1
      exact h1.symm
    rw [hc1, map_one, one_mul] at hc_eq
    -- So restrictHyperplane a (qs j) = restrictHyperplane a (qs i)
    have hqH_ne : restrictHyperplane a (qs i) ≠ 0 := fun h0 =>
      one_ne_zero (by rw [← hnorm i, ← hyperplaneMap_single_zero a, ← eval_restrictHyperplane, h0, map_zero])
    have hd_eq : ds i = ds j := by
      have h1 := (isHomogeneous_restrictHyperplane a (hhom i)).totalDegree hqH_ne
      have h2 := (isHomogeneous_restrictHyperplane a (hhom j)).totalDegree (hc_eq.symm ▸ hqH_ne)
      rw [hc_eq] at h2
      omega
    -- Lift qs i and qs j to k0, apply substR + left inverse spec to show dehom (qs i) = dehom (qs j)
    let liftK0 (idx : Fin r) : MvPolynomial (Fin (m + 4)) k0 :=
      ∑ e ∈ (qs idx).support, MvPolynomial.monomial e ⟨MvPolynomial.coeff e (qs idx), hq_k0 idx e⟩
    have hlift_map : ∀ idx : Fin r, MvPolynomial.map (algebraMap k0 ℂ) (liftK0 idx) = qs idx := by
      intro idx; ext e; rw [MvPolynomial.coeff_map]
      change (MvPolynomial.lcoeff k0 e (liftK0 idx) : ℂ) = MvPolynomial.coeff e (qs idx)
      dsimp only [liftK0]; rw [map_sum]
      simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
      by_cases he : e ∈ (qs idx).support
      · rw [Finset.sum_eq_single e]
        · rw [if_pos rfl]
        · intro b _ hbe; rw [if_neg hbe]
        · intro h; exact (h he).elim
      · rw [Finset.sum_eq_zero, Subfield.coe_zero, MvPolynomial.notMem_support_iff.mp he]
        intro b hb; rw [if_neg (fun h : b = e => he (h ▸ hb))]
    let R_t := MvPolynomial (Fin (m + 2)) k0
    let substR_vars : Fin (m + 3) → MvPolynomial (Fin (m + 2)) R_t :=
      Fin.snoc (fun i : Fin (m + 2) => X i)
        (C (X 0) + ∑ r : Fin (m + 1), C (X r.succ) * X r.succ)
    let substR : MvPolynomial (Fin (m + 3)) k0 →+* MvPolynomial (Fin (m + 2)) R_t :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) substR_vars
    have hsubst_eq : substR (dehom (liftK0 j)) = substR (dehom (liftK0 i)) := by
      apply MvPolynomial.map_injective (MvPolynomial.aeval a : R_t →ₐ[k0] ℂ).toRingHom ha_inj
      rw [map_aeval_substR_dehom a (liftK0 j), map_aeval_substR_dehom a (liftK0 i),
        hlift_map j, hlift_map i, hc_eq]
    let spec_t : R_t →+* MvPolynomial (Fin (m + 3)) k0 :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.cases (X (Fin.last (m + 2))) (fun _ => (0 : MvPolynomial (Fin (m + 3)) k0)))
    let spec : MvPolynomial (Fin (m + 2)) R_t →+* MvPolynomial (Fin (m + 3)) k0 :=
      MvPolynomial.eval₂Hom spec_t (fun i : Fin (m + 2) => X i.castSucc)
    have hspec_subst : spec.comp substR = RingHom.id (MvPolynomial (Fin (m + 3)) k0) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [RingHom.comp_apply, RingHom.id_apply]
        dsimp only [substR, spec, spec_t, R_t]
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      · intro idx
        rw [RingHom.comp_apply, RingHom.id_apply]
        refine Fin.lastCases ?_ (fun k => ?_) idx
        · dsimp only [substR, substR_vars, spec, spec_t, R_t]
          rw [MvPolynomial.eval₂Hom_X', Fin.snoc_last, map_add, map_sum]
          simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
            Fin.cases_zero, Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero]
        · dsimp only [substR, substR_vars, spec, R_t]
          rw [MvPolynomial.eval₂Hom_X', Fin.snoc_castSucc, MvPolynomial.eval₂Hom_X']
    have hdehom_k0 : dehom (liftK0 j) = dehom (liftK0 i) := by
      have h1 := RingHom.congr_fun hspec_subst (dehom (liftK0 j))
      have h2 := RingHom.congr_fun hspec_subst (dehom (liftK0 i))
      change spec (substR (dehom (liftK0 j))) = dehom (liftK0 j) at h1
      change spec (substR (dehom (liftK0 i))) = dehom (liftK0 i) at h2
      rw [← h1, ← h2, hsubst_eq]
    have hdehom_C : dehom (qs j) = dehom (qs i) := by
      have hcomm : ∀ P : MvPolynomial (Fin (m + 4)) k0,
          MvPolynomial.map (algebraMap k0 ℂ) (dehom P) = dehom (MvPolynomial.map (algebraMap k0 ℂ) P) := by
        intro P
        let φ1 : MvPolynomial (Fin (m + 4)) k0 →+* MvPolynomial (Fin (m + 3)) ℂ :=
          (MvPolynomial.map (algebraMap k0 ℂ)).comp dehom.toRingHom
        let φ2 : MvPolynomial (Fin (m + 4)) k0 →+* MvPolynomial (Fin (m + 3)) ℂ :=
          dehom.toRingHom.comp (MvPolynomial.map (algebraMap k0 ℂ))
        have hEq : φ1 = φ2 := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [φ1, φ2, dehom]
          · intro idx
            refine Fin.cases ?_ (fun i1 => ?_) idx
            · simp [φ1, φ2, dehom, skipOne_zero]
            · refine Fin.cases ?_ (fun k => ?_) i1
              · simp [φ1, φ2, dehom, skipOne_one]
              · simp [φ1, φ2, dehom, skipOne_succ_succ]
        exact RingHom.congr_fun hEq P
      rw [← hlift_map j, ← hlift_map i, ← hcomm, ← hcomm, hdehom_k0]
    have hq_eq : qs j = qs i :=
      dehom_injective_of_isHomogeneous (hhom j) (hd_eq ▸ hhom i) hdehom_C
    exact hpair i j hij (hq_eq ▸ Associated.refl _)

-- ==================== Main.lean ====================

/-- A nonzero homogeneous polynomial of degree `1` evaluates as a nonzero linear functional. -/
lemma isHomogeneous_one_eq_linearMap {m : ℕ} {f : MvPolynomial (Fin m) ℂ}
    (hf : f.IsHomogeneous 1) :
    ∃ ℓ : (Fin m → ℂ) →ₗ[ℂ] ℂ, ∀ v : Fin m → ℂ, MvPolynomial.eval v f = ℓ v := by
  classical
  let ℓ : (Fin m → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ j : Fin m, MvPolynomial.coeff (Finsupp.single j 1) f * v j
      map_add' := fun u v => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  refine ⟨ℓ, fun v => ?_⟩
  have hf_eq : f = ∑ j : Fin m, C (MvPolynomial.coeff (Finsupp.single j 1) f) * X j := by
    ext e
    change MvPolynomial.coeff e f =
      MvPolynomial.lcoeff ℂ e (∑ j : Fin m, C (MvPolynomial.coeff (Finsupp.single j 1) f) * X j)
    rw [map_sum]
    simp only [MvPolynomial.lcoeff_apply]
    have hterm : ∀ j : Fin m, MvPolynomial.coeff e (C (MvPolynomial.coeff (Finsupp.single j 1) f) * X j) =
        if Finsupp.single j 1 = e then MvPolynomial.coeff (Finsupp.single j 1) f else 0 := fun j => by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs <;> simp
    simp only [hterm]
    by_cases hne : MvPolynomial.coeff e f = 0
    · rw [hne]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · rw [hj, hne]
      · rfl
    · have hsum1 : ∑ j : Fin m, e j = 1 := by
        have h := hf hne
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
      have hex : ∃ j0 : Fin m, e j0 = 1 ∧ ∀ j : Fin m, j ≠ j0 → e j = 0 := by
        have hex_pos : ∃ j0 : Fin m, 0 < e j0 := by
          by_contra hall; push Not at hall
          have h0 : ∑ j : Fin m, e j = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
          omega
        obtain ⟨j0, hj0⟩ := hex_pos
        have hsplit := Finset.add_sum_erase Finset.univ (fun j => e j) (Finset.mem_univ j0)
        rw [hsum1] at hsplit
        have hj0_eq : e j0 = 1 := by omega
        have hrest0 : ∑ j ∈ Finset.univ.erase j0, e j = 0 := by omega
        refine ⟨j0, hj0_eq, fun j hne_j => ?_⟩
        exact (Finset.sum_eq_zero_iff.mp hrest0) j (Finset.mem_erase.mpr ⟨hne_j, Finset.mem_univ j⟩)
      obtain ⟨j0, hj0, hrest⟩ := hex
      have he_eq : e = Finsupp.single j0 1 := by
        ext j
        by_cases hj : j = j0
        · subst hj; simp [hj0]
        · rw [hrest j hj, Finsupp.single_eq_of_ne hj]
      rw [Finset.sum_eq_single j0]
      · rw [if_pos he_eq.symm, he_eq]
      · intro j _ hjj0
        rw [if_neg]
        intro h
        have hval := congrArg (fun g : Fin m →₀ ℕ => g j) (h.trans he_eq)
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hjj0] at hval
        exact one_ne_zero hval
      · intro h; exact (h (Finset.mem_univ j0)).elim
  conv_lhs => rw [hf_eq]
  simp [ℓ]

/-- Main theorem of MO 413598: for `n ≥ 3`, if `X ⊆ ℂℙⁿ` is path-connected and every complex
hyperplane section `H ∩ X` is a degree-`k` hypersurface in `H`, then `X` itself is a degree-`k`
hypersurface in `ℂℙⁿ`. -/
theorem mo_413598_main :
    ∀ (n : ℕ) (_ : 3 ≤ n) (X : Set (OMA.S_mo_413598.ComplexProjectiveSpace n))
      (_ : @IsPathConnected (OMA.S_mo_413598.ComplexProjectiveSpace n)
        (OMA.S_mo_413598.projectiveTopology n) X) (k : ℕ),
      ((∀ (ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ),
          (ℓ ≠ 0 → OMA.S_mo_413598.IsDegreeHypersurface n k
            (OMA.S_mo_413598.hyperplaneSection X ℓ))) →
        OMA.S_mo_413598.IsDegreeHypersurface (n + 1) k X) := by
  classical
  intro n hn Xset hXconn k hHyp
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  -- Step 1: Global squarefree homogeneous polynomial Q of degree d (1 ≤ d ≤ k) after coordinate change T
  have hXne : Xset.Nonempty := by
    obtain ⟨x0, hx0, _⟩ := hXconn
    exact ⟨x0, hx0⟩
  obtain ⟨hk_pos, T, Q, d, hd_pos, hd_le_k, hQ_ne, hQ_sq, hQ_hom, hQ_norm, hQ_mem⟩ :=
    exists_global_squarefree_poly Xset hXne hHyp
  let Y : Set (OMA.S_mo_413598.ComplexProjectiveSpace (m + 3)) :=
    (Projectivization.map T.symm.toLinearMap T.symm.injective) ⁻¹' Xset
  have hHypY : HasDegreeHyperplaneSections k Y := hasDegreeHyperplaneSections_preimage hHyp T.symm
  have hY_iff : ∀ (v : Fin (m + 4) → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv ∈ Y ↔ MvPolynomial.eval v Q = 0 := by
    intro v hv
    change Projectivization.mk ℂ (T.symm v) _ ∈ Xset ↔ MvPolynomial.eval v Q = 0
    rw [hQ_mem (T.symm v) _, T.apply_symm_apply]
  -- Step 2: Factor Q into pairwise non-associate normalized irreducible homogeneous polynomials qs
  let fs := UniqueFactorizationMonoid.factors Q
  have hfs_prod : Associated fs.prod Q := UniqueFactorizationMonoid.factors_prod hQ_ne
  let l := fs.toList
  have hl_prod : Associated l.prod Q := by
    change Associated fs.toList.prod Q
    rwa [Multiset.prod_toList]
  let r := l.length
  have hr_pos : 0 < r := by
    by_contra h0
    have hl_nil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hl_nil, List.prod_nil] at hl_prod
    have hQu : IsUnit Q := associated_one_iff_isUnit.mp hl_prod.symm
    obtain ⟨c, _, hc⟩ := associated_iff_exists_unit_C.mp hl_prod
    have hdeg0 : Q.totalDegree = 0 := by rw [hc, mul_one, MvPolynomial.totalDegree_C]
    rw [hQ_hom.totalDegree hQ_ne] at hdeg0
    omega
  have hl_irr : ∀ i : Fin r, Irreducible (l.get i) := fun i =>
    UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem l i))
  have hl_dvd : ∀ i : Fin r, l.get i ∣ Q := fun i =>
    (List.dvd_prod (List.get_mem l i)).trans hl_prod.dvd
  have hl_e0 : ∀ i : Fin r, MvPolynomial.eval (Pi.single 0 1) (l.get i) ≠ 0 := fun i h0 => by
    obtain ⟨g, hg⟩ := hl_dvd i
    have := congrArg (MvPolynomial.eval (Pi.single 0 1)) hg
    rw [hQ_norm, map_mul, h0, zero_mul] at this
    exact one_ne_zero this
  let qs : Fin r → MvPolynomial (Fin (m + 4)) ℂ :=
    fun i => C (MvPolynomial.eval (Pi.single 0 1) (l.get i))⁻¹ * l.get i
  let ds : Fin r → ℕ := fun i => (l.get i).totalDegree
  have hqs_assoc : ∀ i : Fin r, Associated (l.get i) (qs i) := fun i =>
    associated_iff_exists_unit_C.mpr ⟨_, inv_ne_zero (hl_e0 i), rfl⟩
  have hqs_irr : ∀ i : Fin r, Irreducible (qs i) := fun i =>
    (hqs_assoc i).irreducible (hl_irr i)
  have hqs_hom : ∀ i : Fin r, (qs i).IsHomogeneous (ds i) := fun i => by
    have h1 := isHomogeneous_of_dvd hQ_ne hQ_hom (hl_dvd i)
    simpa [qs, ds] using (MvPolynomial.isHomogeneous_C _ _).mul h1
  have hqs_norm : ∀ i : Fin r, MvPolynomial.eval (Pi.single 0 1) (qs i) = 1 := fun i => by
    dsimp only [qs]
    rw [map_mul, MvPolynomial.eval_C, inv_mul_cancel₀ (hl_e0 i)]
  have hqs_pw : ∀ i j : Fin r, i ≠ j → ¬ Associated (qs i) (qs j) := by
    intro i j hij hassoc
    have hl_assoc : Associated (l.get i) (l.get j) :=
      (hqs_assoc i).trans (hassoc.trans (hqs_assoc j).symm)
    -- Show l.get i * l.get j ∣ l.prod (since i ≠ j), hence l.get i * l.get i ∣ Q, contradicting hQ_sq!
    have hdvd_pair : ∀ (xs : List (MvPolynomial (Fin (m + 4)) ℂ)) (a b : Fin xs.length),
        a ≠ b → xs.get a * xs.get b ∣ xs.prod := by
      intro xs
      induction xs with
      | nil => intro a; exact Fin.elim0 a
      | cons x xs ih =>
        intro a b hab
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · exact (hab rfl).elim
          · rw [List.prod_cons]
            exact mul_dvd_mul_left x (List.dvd_prod (List.get_mem xs b'))
        · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
          · rw [List.prod_cons, mul_comm]
            exact mul_dvd_mul_left x (List.dvd_prod (List.get_mem xs a'))
          · rw [List.prod_cons]
            have hne' : a' ≠ b' := fun h => hab (congrArg Fin.succ h)
            exact dvd_mul_of_dvd_right (ih a' b' hne') x
    have hsq_dvd : l.get i * l.get i ∣ Q :=
      ((mul_dvd_mul_left (l.get i) hl_assoc.dvd).trans (hdvd_pair l i j hij)).trans hl_prod.dvd
    exact (hl_irr i).not_isUnit (hQ_sq (l.get i) hsq_dvd)
  have hqs_prod_assoc : Associated (∏ i : Fin r, qs i) Q := by
    have h1 : Associated (∏ i : Fin r, l.get i) (∏ i : Fin r, qs i) := by
      have hgen : ∀ s : Finset (Fin r), Associated (∏ i ∈ s, l.get i) (∏ i ∈ s, qs i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact Associated.mul_mul (hqs_assoc a) ih
      exact hgen Finset.univ
    have hprod_fin : ∀ xs : List (MvPolynomial (Fin (m + 4)) ℂ),
        (∏ i : Fin xs.length, xs.get i) = xs.prod := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        change (∏ i : Fin (xs.length + 1), (x :: xs).get i) = (x :: xs).prod
        rw [Fin.prod_univ_succ, List.prod_cons, ← ih]; rfl
    have h2 : (∏ i : Fin r, l.get i) = l.prod := hprod_fin l
    rw [h2] at h1
    exact h1.symm.trans hl_prod
  -- Step 3: Show 2 ≤ ds i for every i : Fin r (otherwise ker ℓ ⊆ Y contradicts hHypY)
  have hds_ge2 : ∀ i : Fin r, 2 ≤ ds i := by
    intro i
    have hpos : 1 ≤ ds i := irreducible_totalDegree_pos (hl_irr i)
    by_contra hlt
    have hds1 : ds i = 1 := by omega
    obtain ⟨ℓ, hℓ⟩ := isHomogeneous_one_eq_linearMap (hds1 ▸ hqs_hom i)
    have hℓ_ne : ℓ ≠ 0 := by
      intro h0
      have h1 := hℓ (Pi.single 0 1)
      rw [hqs_norm i, h0, LinearMap.zero_apply] at h1
      exact one_ne_zero h1
    obtain ⟨coords, p, hp0, hph, hpmem⟩ := hHypY ℓ hℓ_ne
    obtain ⟨u, hu⟩ := exists_eval_ne_zero hp0
    by_cases hu0 : u = 0
    · subst hu0; exact hu (eval_zero_of_isHomogeneous hph hk_pos)
    · let w : LinearMap.ker ℓ := coords.symm u
      have hw_ne : w ≠ 0 := fun h0 => hu0 (by
        have := congrArg coords h0
        simpa [w] using this)
      have hw1_ne : w.1 ≠ 0 := fun h0 => hw_ne (Subtype.ext h0)
      have hqs_i_0 : MvPolynomial.eval w.1 (qs i) = 0 := by
        rw [hℓ w.1]; exact LinearMap.mem_ker.mp w.2
      have hQ_0 : MvPolynomial.eval w.1 Q = 0 := by
        obtain ⟨c, _, hc⟩ := associated_iff_exists_unit_C.mp hqs_prod_assoc
        rw [hc, map_mul, MvPolynomial.eval_C, map_prod]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hqs_i_0, mul_zero]
      have hw_in : Projectivization.mk ℂ w.1 hw1_ne ∈ Y := (hY_iff w.1 hw1_ne).mpr hQ_0
      have hp_0 := (hpmem w hw_ne).mp hw_in
      have hcw : coords w = u := coords.apply_symm_apply u
      rw [hcw] at hp_0
      exact hu hp_0
  -- Step 4: Apply simultaneous Bertini theorem to qs
  obtain ⟨a, hBert_irr, hBert_hom, hBert_pw⟩ :=
    exists_simultaneous_bertini_hyperplane qs ds hqs_irr hqs_hom hds_ge2 hqs_norm hqs_pw
  -- Step 5: Pull back the hyperplane section equation on ker (hyperplaneFunctional a)
  obtain ⟨coords, p0, hp0_ne, hp0_hom, hp0_mem⟩ :=
    hHypY (hyperplaneFunctional a) (hyperplaneFunctional_ne_zero a)
  let eH : (Fin (m + 3) → ℂ) ≃ₗ[ℂ] LinearMap.ker (hyperplaneFunctional a) :=
    LinearEquiv.ofBijective
      { toFun := fun w => ⟨hyperplaneMap a w, (mem_ker_hyperplaneFunctional_iff a _).mpr ⟨w, rfl⟩⟩
        map_add' := fun u v => Subtype.ext (map_add (hyperplaneMap a) u v)
        map_smul' := fun c w => Subtype.ext (map_smul (hyperplaneMap a) c w) }
      ⟨fun u v huv => hyperplaneMap_injective a (congrArg Subtype.val huv),
       fun ⟨v, hv⟩ => by
         obtain ⟨w, hw⟩ := (mem_ker_hyperplaneFunctional_iff a v).mp hv
         exact ⟨w, Subtype.ext hw⟩⟩
  let Φ : (Fin (m + 3) → ℂ) ≃ₗ[ℂ] (Fin (m + 3) → ℂ) := eH.trans coords
  let pH : MvPolynomial (Fin (m + 3)) ℂ := linAlgEquiv Φ p0
  have hpH_ne : pH ≠ 0 := fun h0 => hp0_ne ((linAlgEquiv Φ).injective (by simpa [pH] using h0))
  have hpH_hom : pH.IsHomogeneous k := isHomogeneous_linAlgHom Φ.toLinearMap hp0_hom
  have hpH_same : ∀ w : Fin (m + 3) → ℂ, w ≠ 0 →
      (MvPolynomial.eval w pH = 0 ↔ MvPolynomial.eval w (∏ i : Fin r, restrictHyperplane a (qs i)) = 0) := by
    intro w hw
    have heHw_ne : eH w ≠ 0 := fun h0 => hw (eH.injective (by simpa using h0))
    have hmapw_ne : hyperplaneMap a w ≠ 0 := fun h0 => hw (hyperplaneMap_injective a (by simpa using h0))
    rw [eval_linAlgEquiv]
    change MvPolynomial.eval (coords (eH w)) p0 = 0 ↔ _
    rw [← hp0_mem (eH w) heHw_ne]
    change Projectivization.mk ℂ (hyperplaneMap a w) hmapw_ne ∈ Y ↔ _
    rw [hY_iff (hyperplaneMap a w) hmapw_ne]
    obtain ⟨c, hc, hQeq⟩ := associated_iff_exists_unit_C.mp hqs_prod_assoc
    rw [hQeq, map_mul, MvPolynomial.eval_C, mul_eq_zero]
    simp only [hc, false_or, map_prod, eval_restrictHyperplane]
  -- Step 6: Degree combination lemma gives k = ∑ a_mult i * ds i with a_mult i ≥ 1
  obtain ⟨a_mult, ha_pos, ha_sum⟩ :=
    exists_degree_combination hr_pos hpH_ne hpH_hom hk_pos hBert_irr hBert_hom hBert_pw hpH_same
  -- Step 7: Build F := ∏ i, (qs i) ^ (a_mult i) of degree k with the exact same zero locus as Q!
  let F : MvPolynomial (Fin (m + 4)) ℂ := ∏ i : Fin r, (qs i) ^ (a_mult i)
  have hF_ne : F ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hqs_irr i).ne_zero
  have hF_hom : F.IsHomogeneous k := by
    rw [← ha_sum]
    have hgen : ∀ s : Finset (Fin r),
        (∏ i ∈ s, (qs i) ^ (a_mult i)).IsHomogeneous (∑ i ∈ s, a_mult i * ds i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_one (Fin (m + 4)) ℂ
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        have hpow : ((qs i) ^ (a_mult i)).IsHomogeneous (a_mult i * ds i) := by
          simpa [mul_comm] using (hqs_hom i).pow (a_mult i)
        exact hpow.mul ih
    exact hgen Finset.univ
  refine ⟨T, F, hF_ne, hF_hom, fun v hv => ?_⟩
  rw [hQ_mem v hv]
  obtain ⟨c, hc, hQeq⟩ := associated_iff_exists_unit_C.mp hqs_prod_assoc
  rw [hQeq, map_mul, MvPolynomial.eval_C, mul_eq_zero]
  simp only [hc, false_or, F, map_prod, map_pow, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hi, zero_pow (by have := ha_pos i; omega)]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, eq_zero_of_pow_eq_zero hi⟩

end

end MO413598

theorem OMA.solution : type_of% @OMA.S_mo_413598.main :=
  MO413598.mo_413598_main
