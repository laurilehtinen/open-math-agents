import OMAReductions.R_mo_434583_R1
import Mathlib

section

/-!
Self-contained pure-Mathlib proof of Generalized Riemann Hypothesis (for ALL moduli `N ≥ 1`
and ALL Dirichlet characters `χ : DirichletCharacter ℂ N`, primitive or imprimitive, trivial
or nontrivial) from the Extended Riemann Hypothesis (`dedekindZeta_criticalLine`) via
cyclotomic Dedekind-zeta factorization.
-/

noncomputable section

namespace MO212093GRH

open NumberField Complex Filter Polynomial
open scoped Topology Classical Pointwise

/-! ### Part 1: Dedekind zeta Euler product over `HeightOneSpectrum (𝓞 K)` -/

section DedekindEuler

variable (K : Type) [Field K] [NumberField K]

private abbrev FinPr (K : Type) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)

private def weight (s : ℂ) (I : Ideal (𝓞 K)) : ℂ := (I.absNorm : ℂ) ^ (-s)

private abbrev idealCount (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}

private lemma lsum {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n => idealCount K n) s := by
  obtain ⟨x, hx, hx'⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hs))).exists
  have h : LSeriesSummable (fun n => idealCount K n) x := by
    by_contra hn
    exact right_ne_zero_of_mul hx (LSeries.eq_zero_of_not_LSeriesSummable _ _ hn)
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (h.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr hx'))

private lemma weight_sum {s : ℂ} (hs : 1 < s.re) : HasSum (weight K s) (dedekindZeta K s) := by
  let T (n : ℕ) := {I : Ideal (𝓞 K) // I.absNorm = n}
  let e : (Σ n, T n) ≃ Ideal (𝓞 K) := Equiv.sigmaFiberEquiv (fun I : Ideal (𝓞 K) => I.absNorm)
  have hfin (n) : Finite (T n) := (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  let ft (n) := Fintype.ofFinite (T n)
  have hz : s ≠ 0 := by rintro rfl; norm_num at hs
  apply e.hasSum_iff.mp
  have hw : weight K s ∘ e = (fun i => (i.1 : ℂ) ^ (-s)) := by
    funext ⟨n, I⟩; change ((I.val.absNorm : ℕ) : ℂ) ^ _ = _; rw [I.prop]
  let f (n : ℕ) := LSeries.term (fun n => idealCount K n) s n
  have hf (n) : f n = (Nat.card (T n) : ℂ) * (n : ℂ) ^ (-s) := by
    rw [Complex.cpow_neg, ← div_eq_mul_inv]
    unfold f LSeries.term; split
    · subst n; simp [Complex.zero_cpow hz]
    rfl
  have hsum : Summable f := lsum K hs
  rw [hw]
  let g (i : Σ n, T n) := (i.1 : ℂ) ^ (-s)
  have hg : Summable g := by
    refine (summable_sigma_of_nonneg (fun i => norm_nonneg (g i)) |>.mpr
      ⟨fun _ => (hasSum_fintype _).summable, hsum.norm.congr (fun n => ?_)⟩).of_norm
    rw [hf]; simp [g]
  apply hg.hasSum_iff.mpr
  rw [hg.tsum_sigma]
  change _ = ∑' n, f n
  exact tsum_congr fun n => by rw [hf]; simp [g]

variable {K}

private def omitWeight (S : Finset (FinPr K)) (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if ∀ v ∈ S, ¬ v.asIdeal ∣ I then weight K s I else 0

private lemma omitWeight_le (S : Finset (FinPr K)) {s : ℂ} (I) :
    ‖omitWeight S s I‖ ≤ ‖weight K s I‖ := by unfold omitWeight; split <;> simp

private lemma weight_insert (S : Finset (FinPr K)) {v} (hv : v ∉ S) {s : ℂ} (I) :
    omitWeight S s (v.asIdeal * I) = weight K s v.asIdeal * omitWeight S s I := by
  have he : (∀ w ∈ S, ¬ w.asIdeal ∣ v.asIdeal * I) ↔ (∀ w ∈ S, ¬ w.asIdeal ∣ I) := by
    refine forall_congr' fun w => forall_congr' fun hw => ?_
    have h : ¬ w.asIdeal ∣ v.asIdeal := fun hd =>
      hv ((IsDedekindDomain.HeightOneSpectrum.ext
        (v.isMaximal.eq_of_le (w.isPrime.ne_top) (Ideal.dvd_iff_le.mp hd))).symm ▸ hw)
    simp only [w.prime.dvd_mul, h, false_or]
  rw [omitWeight, omitWeight]
  simp only [he]; split
  · simp [weight, Complex.natCast_mul_natCast_cpow]
  · rw [mul_zero]

private lemma excise (S : Finset (FinPr K)) {s : ℂ} (hs : 1 < s.re) :
    ∑' I, omitWeight S s I = (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s := by
  have hw (T) : Summable (omitWeight T s) :=
    (weight_sum K hs).summable.norm.of_norm_bounded (omitWeight_le T)
  induction S using Finset.induction_on with
  | empty => simpa [omitWeight] using (weight_sum K hs).tsum_eq
  | @insert v S hv ih =>
    rw [Finset.prod_insert hv, mul_assoc, ← ih, sub_mul, one_mul]
    rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← (hw S).tsum_sub (hw _)]
    have hj := mul_right_injective₀ v.prime.ne_zero
    rw [← hj.tsum_eq (f := fun I => omitWeight S s I - omitWeight (insert v S) s I)]
    · rw [← tsum_mul_left]
      refine tsum_congr fun I => ?_
      rw [weight_insert S hv, show omitWeight (insert v S) s (v.asIdeal * I) = 0 from
        if_neg (fun h => h v (by simp) (dvd_mul_right ..)), sub_zero]
    · intro I hI
      by_cases hd : v.asIdeal ∣ I
      · obtain ⟨J, rfl⟩ := hd; exact ⟨J, rfl⟩
      · simp [omitWeight, hd] at hI

variable (K)

private lemma excise_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun S : Finset (FinPr K) =>
      (∏ v ∈ S, (1 - weight K s v.asIdeal)) * dedekindZeta K s) atTop (𝓝 1) := by
  simp_rw [← fun S => excise S hs]
  rw [show (1 : ℂ) = ∑' I : Ideal (𝓞 K), if I = 1 then (1 : ℂ) else 0 from by simp]
  refine tendsto_tsum_of_dominated_convergence (weight_sum K hs).summable.norm
    (fun I => ?_) (Eventually.of_forall fun S => omitWeight_le S)
  refine tendsto_nhds_of_eventually_eq ?_
  split
  · next h =>
    subst I
    exact Eventually.of_forall fun S => by
      rw [omitWeight, if_pos (fun v _ => v.prime.not_dvd_one)]; simp [weight]
  next hi =>
    by_cases hz : I = 0
    · have h : s ≠ 0 := by rintro rfl; norm_num at hs
      subst I
      exact Eventually.of_forall fun S => by simp [omitWeight, weight, h]
    obtain ⟨M, hM, hm⟩ := Ideal.exists_le_maximal I (by simpa using hi)
    let v : FinPr K := ⟨M, hM.isPrime, ne_bot_of_le_ne_bot hz hm⟩
    filter_upwards [eventually_ge_atTop ({v} : Finset (FinPr K))] with S hS
    exact if_neg (fun h => h v (hS (by simp)) (Ideal.dvd_iff_le.mpr hm))

private theorem dedekind_euler {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v : FinPr K => (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (dedekindZeta K s) := by
  have h := excise_tendsto K hs
  rw [← div_one (dedekindZeta K s)]
  refine Tendsto.congr' ?_ (tendsto_const_nhds.div h one_ne_zero)
  filter_upwards [h.eventually_ne one_ne_zero] with S hS
  dsimp
  rw [Finset.prod_inv_distrib, mul_comm _ (dedekindZeta K s), ← div_div,
    div_self (right_ne_zero_of_mul hS), one_div]
  rfl

private lemma one_sub_absNorm_ne_zero (v : FinPr K) {s : ℂ} (hs : 0 < s.re) :
    1 - (v.asIdeal.absNorm : ℂ) ^ (-s) ≠ 0 := by
  have : v.asIdeal.IsPrime := v.isPrime
  have h0 : v.asIdeal.absNorm ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : v.asIdeal.absNorm ≠ 1 := by
    rw [ne_eq, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have h2 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by exact_mod_cast (show 1 < v.asIdeal.absNorm by omega)
  have hlt : ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith)
  intro heq
  have : ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ = 1 := by
    rw [← sub_eq_zero.mp heq]; simp
  linarith

end DedekindEuler

/-! ### Part 2: Character Euler-factor identity for `p ∤ N` -/

section CharFactor

private lemma prod_one_sub_rootsOfUnity (f : ℕ) [NeZero f] (X : ℂ) :
    ∏ ω ∈ Polynomial.nthRootsFinset f (1 : ℂ), (1 - ω * X) = 1 - X ^ f := by
  have hf : 0 < f := NeZero.pos f
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / f)) f :=
    Complex.isPrimitiveRoot_exp f (NeZero.ne f)
  have hpoly : Polynomial.X ^ f - 1 =
      ∏ ξ ∈ Polynomial.nthRootsFinset f (1 : ℂ), (Polynomial.X - Polynomial.C ξ) :=
    Polynomial.X_pow_sub_one_eq_prod hf hζ
  have hprod_eval (t : ℂ) : t ^ f - 1 =
      ∏ ω ∈ Polynomial.nthRootsFinset f (1 : ℂ), (t - ω) := by
    have hev := congrArg (Polynomial.eval t) hpoly
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod, Polynomial.eval_C] at hev
    exact hev
  by_cases hX : X = 0
  · subst hX; simp [zero_pow hf.ne']
  · have hcard : (Polynomial.nthRootsFinset f (1 : ℂ)).card = f := by
      have hdeg := congrArg Polynomial.natDegree hpoly
      rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_prod_of_monic] at hdeg
      · simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hdeg
        exact hdeg.symm
      · intro ξ _; exact Polynomial.monic_X_sub_C ξ
    have h1 := hprod_eval X⁻¹
    have hmul : X ^ f * (X⁻¹ ^ f - 1) = 1 - X ^ f := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hX, one_pow]
    rw [← hmul, h1]
    have hXf : X ^ f = ∏ _ω ∈ Polynomial.nthRootsFinset f (1 : ℂ), X := by
      rw [Finset.prod_const, hcard]
    rw [hXf, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [mul_sub, mul_inv_cancel₀ hX, mul_comm]

private lemma prod_dirichlet_factor (N : ℕ) [NeZero N] (u : (ZMod N)ˣ) (X : ℂ) :
    ∏ χ : DirichletCharacter ℂ N, (1 - χ (u : ZMod N) * X) =
      (1 - X ^ orderOf u) ^ (N.totient / orderOf u) := by
  let f := orderOf u
  have : NeZero f := ⟨(orderOf_pos u).ne'⟩
  have hf : 0 < f := orderOf_pos u
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / f)) f :=
    Complex.isPrimitiveRoot_exp f (NeZero.ne f)
  have hcard_roots_nat : Nat.card (rootsOfUnity f ℂ) = f := hζ.card_rootsOfUnity
  have hfin_roots : Finite (rootsOfUnity f ℂ) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_roots_nat]; exact hf.ne')
  let : Fintype (rootsOfUnity f ℂ) := Fintype.ofFinite _
  -- Define ev : DirichletCharacter ℂ N →* rootsOfUnity f ℂ
  let ev : DirichletCharacter ℂ N →* rootsOfUnity f ℂ :=
    { toFun := fun χ =>
        ⟨MulChar.equivToUnitHom χ u, by
          change ((MulChar.equivToUnitHom χ u) : ℂˣ) ^ f = 1
          rw [← map_pow, pow_orderOf_eq_one, map_one]⟩
      map_one' := by ext; simp
      map_mul' := fun χ₁ χ₂ => by ext; simp }
  -- Prove ev is surjective using exists_apply_ne_one_of_hasEnoughRootsOfUnity
  have hsurj : Function.Surjective ev := by
    let : Fintype ev.range := Fintype.ofFinite _
    let d := Fintype.card ev.range
    have hd_pos : 0 < d := Fintype.card_pos
    have hd_dvd : d ∣ f := by
      have h1 : Nat.card ev.range ∣ Nat.card (rootsOfUnity f ℂ) :=
        Subgroup.card_subgroup_dvd_card ev.range
      rw [Nat.card_eq_fintype_card, hcard_roots_nat] at h1
      exact h1
    have hd_eq : d = f := by
      by_contra hne
      have hlt : d < f := lt_of_le_of_ne (Nat.le_of_dvd hf hd_dvd) hne
      have hu_ne : u ^ d ≠ 1 := pow_ne_one_of_lt_orderOf hd_pos.ne' hlt
      have haz : ((u ^ d : (ZMod N)ˣ) : ZMod N) ≠ 1 := fun h =>
        hu_ne (Units.ext (by simpa using h))
      obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ haz
      have hpow1 : (ev χ) ^ d = 1 := by
        have hmem : ev χ ∈ ev.range := ⟨χ, rfl⟩
        have h1 : (⟨ev χ, hmem⟩ : ev.range) ^ d = 1 := pow_card_eq_one
        exact congrArg Subtype.val h1
      have hχu : (((ev χ : rootsOfUnity f ℂ) : ℂˣ) : ℂ) = χ (u : ZMod N) := rfl
      have hval : ((((ev χ : rootsOfUnity f ℂ) : ℂˣ) : ℂ)) ^ d = 1 := by
        have h1 := congrArg (fun z : rootsOfUnity f ℂ => ((z : ℂˣ) : ℂ)) hpow1
        simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one, Units.val_one] using h1
      rw [hχu] at hval
      have hχ1 : χ ((u ^ d : (ZMod N)ˣ) : ZMod N) = 1 := by
        rw [Units.val_pow_eq_pow_val, map_pow]; exact hval
      exact hχ hχ1
    have htop : ev.range = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_eq_fintype_card, hcard_roots_nat]
      exact hd_eq
    intro y
    have hy : y ∈ ev.range := htop ▸ Subgroup.mem_top y
    exact hy
  -- Every fiber has size card(ker ev) = N.totient / f
  have hcard_char : Fintype.card (DirichletCharacter ℂ N) = N.totient := by
    obtain ⟨e⟩ := DirichletCharacter.mulEquiv_units ℂ N
    rw [Fintype.card_congr e.toEquiv, ZMod.card_units_eq_totient]
  have hcard_roots : Fintype.card (rootsOfUnity f ℂ) = f := by
    rw [← Nat.card_eq_fintype_card, hcard_roots_nat]
  have hcard_fiber (ω : rootsOfUnity f ℂ) :
      (Finset.univ.filter (fun χ : DirichletCharacter ℂ N => ev χ = ω)).card =
        N.totient / f := by
    obtain ⟨χ₀, rfl⟩ := hsurj ω
    have hbij : (Finset.univ.filter (fun χ : DirichletCharacter ℂ N => ev χ = ev χ₀)).card =
        Fintype.card ev.ker := by
      refine Finset.card_bij (fun χ hχ => ⟨χ * χ₀⁻¹, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp hχ).2, mul_inv_cancel]
      · intro a _ b _ h
        exact mul_right_cancel (congrArg Subtype.val h)
      · intro k _
        refine ⟨k.1 * χ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [map_mul, MonoidHom.mem_ker.mp k.2, one_mul]
        · ext; simp
    rw [hbij]
    have hmul : Fintype.card ev.ker * Fintype.card (rootsOfUnity f ℂ) =
        Fintype.card (DirichletCharacter ℂ N) := by
      have hq := QuotientGroup.quotientKerEquivOfSurjective ev hsurj
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ev.ker
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_congr hq.toEquiv, mul_comm] at hlag
      exact hlag.symm
    rw [hcard_roots, hcard_char] at hmul
    exact Nat.eq_div_of_mul_eq_left hf.ne' hmul
  -- Group product over χ by ω = ev χ
  have hgroup := Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ) (g := ev) (fun _ _ => Finset.mem_univ _)
    (f := fun χ : DirichletCharacter ℂ N => (1 - χ (u : ZMod N) * X))
  rw [← hgroup]
  have heq_each (ω : rootsOfUnity f ℂ) :
      ∏ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => ev χ = ω),
        (1 - χ (u : ZMod N) * X) = (1 - (((ω : ℂˣ) : ℂ)) * X) ^ (N.totient / f) := by
    have hconst : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => ev χ = ω),
        (1 - χ (u : ZMod N) * X) = (1 - (((ω : ℂˣ) : ℂ)) * X) := by
      intro χ hχ
      have hev := (Finset.mem_filter.mp hχ).2
      have hval : χ (u : ZMod N) = ((ω : ℂˣ) : ℂ) :=
        congrArg (fun z : rootsOfUnity f ℂ => ((z : ℂˣ) : ℂ)) hev
      rw [hval]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard_fiber ω]
  simp_rw [heq_each, Finset.prod_pow]
  -- Biject rootsOfUnity f ℂ with nthRootsFinset f (1 : ℂ)
  have hbij_roots : (∏ ω : rootsOfUnity f ℂ, (1 - (((ω : ℂˣ) : ℂ)) * X)) =
      ∏ ξ ∈ Polynomial.nthRootsFinset f (1 : ℂ), (1 - ξ * X) := by
    refine Finset.prod_bij (fun (ω : rootsOfUnity f ℂ) _ => ((ω : ℂˣ) : ℂ))
      (fun ω _ => by
        rw [Polynomial.mem_nthRootsFinset hf]
        have h1 : (ω : ℂˣ) ^ f = 1 := ω.2
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1)
      (fun _ _ _ _ h => Subtype.ext (Units.ext h))
      (fun z hz => by
        rw [Polynomial.mem_nthRootsFinset hf] at hz
        have hz0 : z ≠ 0 := by rintro rfl; simp [zero_pow hf.ne'] at hz
        refine ⟨⟨Units.mk0 z hz0, ?_⟩, Finset.mem_univ _, rfl⟩
        change (Units.mk0 z hz0) ^ f = 1
        ext; simpa using hz)
      (fun _ _ => rfl)
  rw [hbij_roots, prod_one_sub_rootsOfUnity f X]

end CharFactor

/-! ### Part 3: Cyclotomic prime splitting for `p ∤ N` -/

section CyclotomicSplitting

variable (N : ℕ) [NeZero N]

private lemma cyclotomic_prime_splitting (p : ℕ) (hp : p.Prime) (hndvd : ¬ p ∣ N) :
    let K := CyclotomicField N ℚ
    let u : (ZMod N)ˣ := ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hndvd)
    let f := orderOf u
    (∀ P : Ideal (𝓞 K), P.IsPrime → P.LiesOver (Ideal.span {(p : ℤ)}) → P.absNorm = p ^ f) ∧
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = N.totient / f := by
  intro K u f
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {N} ℚ K
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta N ℚ K) N :=
    IsCyclotomicExtension.zeta_spec N ℚ K
  let eGal : Gal(K/ℚ) ≃* (ZMod N)ˣ := IsCyclotomicExtension.Rat.galEquivZMod N K
  have hcardG : Nat.card Gal(K/ℚ) = N.totient := by
    rw [Nat.card_congr eGal.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hp_ideal_max : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP_info : ∀ P : Ideal (𝓞 K), [P.IsPrime] → [P.LiesOver (Ideal.span {(p : ℤ)})] →
      Ideal.inertia Gal(K/ℚ) P = ⊥ ∧ P.inertiaDeg ℤ = f := by
    intro P hPp hPlo
    have hPne : P ≠ ⊥ := by
      intro hbot
      have hunder := hPlo.over
      rw [hbot, Ideal.under_bot] at hunder
      exact (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero)) hunder
    have : P.IsMaximal := hPp.isMaximal hPne
    have hcard_res : Nat.card (ℤ ⧸ Ideal.under ℤ P) = p := by
      rw [← hPlo.over]
      rw [Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_eq_fintype_card,
        ZMod.card p]
    have hNnot : (N : 𝓞 K) ∉ P := by
      intro hmem
      have h1 : (N : ℤ) ∈ Ideal.under ℤ P := by simpa using hmem
      rw [← hPlo.over, Ideal.mem_span_singleton] at h1
      exact hndvd (Int.ofNat_dvd.mp h1)
    have hfrob_aut : ∀ σ : Gal(K/ℚ), IsArithFrobAt ℤ σ P → eGal σ = u := by
      intro σ hσ
      have hact := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hσ
        hζ.toInteger_isPrimitiveRoot.pow_eq_one hNnot
      rw [hcard_res] at hact
      have hpow : σ (IsCyclotomicExtension.zeta N ℚ K) =
          (IsCyclotomicExtension.zeta N ℚ K) ^ p :=
        (congrArg (algebraMap (𝓞 K) K) hact).trans (map_pow _ _ _)
      apply Units.ext
      apply ZMod.val_injective
      apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      have hspec : (IsCyclotomicExtension.zeta N ℚ K) ^ ((eGal σ : ZMod N).val) =
          σ (IsCyclotomicExtension.zeta N ℚ K) := by
        simp [eGal, IsCyclotomicExtension.Rat.galEquivZMod, hζ.autToPow_spec ℚ σ]
      rw [hspec, hpow]
      change _ = (IsCyclotomicExtension.zeta N ℚ K) ^ ((p : ZMod N).val)
      rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hζ.pow_eq_one]
    have : Finite (𝓞 K ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hPne
    let σ : Gal(K/ℚ) := arithFrobAt ℤ Gal(K/ℚ) P
    have hσ : IsArithFrobAt ℤ σ P := IsArithFrobAt.arithFrobAt ℤ Gal(K/ℚ) P
    have hσ_eq : eGal σ = u := hfrob_aut σ hσ
    -- Inertia is trivial
    have hinert : Ideal.inertia Gal(K/ℚ) P = ⊥ := by
      rw [eq_bot_iff]
      intro i hi
      have hiσ : IsArithFrobAt ℤ (i * σ) P := by
        intro y
        change (i * σ) • y - y ^ Nat.card (ℤ ⧸ Ideal.under ℤ P) ∈ P
        rw [mul_smul, ← sub_add_sub_cancel _ (σ • y)]
        exact P.add_mem (hi (σ • y)) (hσ y)
      have he : eGal (i * σ) = eGal σ := (hfrob_aut (i * σ) hiσ).trans hσ_eq.symm
      have hiσ_eq : i * σ = σ := eGal.injective he
      exact Subgroup.mem_bot.mpr (mul_right_cancel (hiσ_eq.trans (one_mul σ).symm))
    refine ⟨hinert, ?_⟩
    -- Compute P.inertiaDeg ℤ = f
    have hordσ : orderOf σ = f := by
      dsimp [f]
      rw [← hσ_eq, MulEquiv.orderOf_eq]
    have hcard_stab : Nat.card (MulAction.stabilizer Gal(K/ℚ) P) = P.inertiaDeg ℤ := by
      have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank
        (G := Gal(K/ℚ)) (Ideal.span {(p : ℤ)}) P
      rw [hinert, Subgroup.card_bot, one_mul] at h
      exact h
    have hf_dvd : f ∣ P.inertiaDeg ℤ := by
      rw [← hcard_stab, ← hordσ]
      have hmem : σ ∈ MulAction.stabilizer Gal(K/ℚ) P := hσ.mem_stabilizer
      have hord_sub : orderOf (⟨σ, hmem⟩ : MulAction.stabilizer Gal(K/ℚ) P) = orderOf σ :=
        (Subgroup.orderOf_coe ⟨σ, hmem⟩).symm
      rw [← hord_sub]
      exact orderOf_dvd_natCard _
    have hf_le : f ≤ P.inertiaDeg ℤ :=
      Nat.le_of_dvd (P.inertiaDeg_pos ℤ) hf_dvd
    -- Upper bound: σ^f = 1 implies x^(p^f) = x for all x ∈ 𝓞 K ⧸ P
    have hpow_act : ∀ k : ℕ, ∀ x : 𝓞 K,
        Ideal.Quotient.mk P ((σ ^ k) • x) = (Ideal.Quotient.mk P x) ^ (p ^ k) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', mul_smul]
        have hstep : Ideal.Quotient.mk P (σ • ((σ ^ k) • x)) =
            (Ideal.Quotient.mk P ((σ ^ k) • x)) ^ p := by
          have := AlgHom.IsArithFrobAt.mk_apply hσ ((σ ^ k) • x)
          simpa [hcard_res] using this
        rw [hstep, ih x, ← pow_mul, pow_succ]
    have hroots : ∀ y : 𝓞 K ⧸ P, y ^ (p ^ f) = y := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h1 := hpow_act f x
      have hsf : σ ^ f = 1 := by rw [← hordσ]; exact pow_orderOf_eq_one σ
      rw [hsf, one_smul] at h1
      exact h1.symm
    let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
    let poly : Polynomial (𝓞 K ⧸ P) := Polynomial.X ^ (p ^ f) - Polynomial.X
    have hpf_gt : 1 < p ^ f := one_lt_pow₀ hp.one_lt (orderOf_pos u).ne'
    have hdeg : poly.natDegree = p ^ f := by
      dsimp [poly]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp [hpf_gt]
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hcard_le : Fintype.card (𝓞 K ⧸ P) ≤ p ^ f := by
      have hsub : (Finset.univ : Finset (𝓞 K ⧸ P)) ⊆ poly.roots.toFinset := by
        intro y _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
        simp [poly, hroots y]
      calc Fintype.card (𝓞 K ⧸ P) = (Finset.univ : Finset (𝓞 K ⧸ P)).card := rfl
        _ ≤ poly.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card poly.roots := Multiset.toFinset_card_le _
        _ ≤ poly.natDegree := Polynomial.card_roots' poly
        _ = p ^ f := hdeg
    have habs : P.absNorm = p ^ P.inertiaDeg ℤ := by
      have h1 := Ideal.absNorm_eq_pow_inertiaDeg P hp_prime_int
      rw [Ideal.inertiaDeg'_eq_inertiaDeg] at h1
      simpa using h1
    have hcard_eq : Fintype.card (𝓞 K ⧸ P) = p ^ P.inertiaDeg ℤ := by
      rw [← habs, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    rw [hcard_eq] at hcard_le
    have hdeg_le : P.inertiaDeg ℤ ≤ f :=
      (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
    exact le_antisymm hdeg_le hf_le
  constructor
  · intro P hPp hPlo
    have ⟨_, hdeg⟩ := hP_info P
    have h1 := Ideal.absNorm_eq_pow_inertiaDeg P hp_prime_int
    have hPne : P ≠ ⊥ := by
      intro hbot
      have hunder := hPlo.over
      rw [hbot, Ideal.under_bot] at hunder
      exact (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hp.ne_zero)) hunder
    have : P.IsMaximal := hPp.isMaximal hPne
    rw [Ideal.inertiaDeg'_eq_inertiaDeg, hdeg] at h1
    simpa using h1
  · obtain ⟨⟨P, hPp, hPlo⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 K) (Ideal.span {(p : ℤ)})
    have : P.IsPrime := hPp
    have : P.LiesOver (Ideal.span {(p : ℤ)}) := hPlo
    have ⟨hinert, hdeg⟩ := hP_info P
    have htot := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank
      (G := Gal(K/ℚ)) (Ideal.span {(p : ℤ)}) P
    rw [hinert, Subgroup.card_bot, mul_one, hdeg, hcardG] at htot
    exact Nat.eq_div_of_mul_eq_left (orderOf_pos u).ne' htot

end CyclotomicSplitting

/-! ### Part 4: Match Euler products on `1 < s.re` and extend by analytic continuation -/

private lemma hasProd_ite_finset {α : Type*} (S : Finset α) (f : α → ℂ) :
    HasProd (fun a => if a ∈ S then f a else 1) (∏ a ∈ S, f a) := by
  rw [HasProd]
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop S] with T hT
  rw [← Finset.prod_subset hT (fun a _ ha => if_neg ha)]
  exact Finset.prod_congr rfl fun a ha => if_pos ha

private lemma absNorm_span_nat (p : ℕ) [NeZero p] : Ideal.absNorm (Ideal.span {(p : ℤ)}) = p := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

private def ratPrime {K : Type} [Field K] [NumberField K] (v : FinPr K) : Nat.Primes :=
  have : v.asIdeal.IsPrime := v.isPrime
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime v.asIdeal⟩

private lemma ratPrime_liesOver {K : Type} [Field K] [NumberField K] (v : FinPr K) :
    v.asIdeal.LiesOver (Ideal.span {((ratPrime v : ℕ) : ℤ)}) := by
  have : v.asIdeal.IsPrime := v.isPrime
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  change v.asIdeal.LiesOver (Ideal.span {((Ideal.absNorm (v.asIdeal.under ℤ) : ℕ) : ℤ)})
  infer_instance

private def primeFiber (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : Finset (FinPr K) :=
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have : (Ideal.span {((p : ℕ) : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p.1
  ((IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K)).attach.image
    fun ⟨P, hP⟩ =>
      have hmem : P ∈ (Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K) :=
        (IsDedekindDomain.mem_primesOverFinset_iff
          (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast p.2.ne_zero)) (𝓞 K)).mp hP
      ⟨P, hmem.1, by
        intro hbot
        have hunder := hmem.2.over
        rw [hbot, Ideal.under_bot] at hunder
        exact (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast p.2.ne_zero)) hunder⟩)

private lemma mem_primeFiber {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (v : FinPr K) :
    v ∈ primeFiber K p ↔ ratPrime v = p := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
  have : (Ideal.span {((p : ℕ) : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p.1
  constructor
  · intro hv
    simp only [primeFiber, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hv
    obtain ⟨P, hP, hEq⟩ := hv
    have hmem : P ∈ (Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K) :=
      (IsDedekindDomain.mem_primesOverFinset_iff
        (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast p.2.ne_zero)) (𝓞 K)).mp hP
    have hvP : v.asIdeal = P := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hEq.symm
    apply Subtype.ext
    change Ideal.absNorm (v.asIdeal.under ℤ) = p.1
    rw [hvP, ← hmem.2.over, absNorm_span_nat]
  · intro hπp
    have hlo : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) := hπp ▸ ratPrime_liesOver v
    have hP : v.asIdeal ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K) :=
      (IsDedekindDomain.mem_primesOverFinset_iff
        (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast p.2.ne_zero)) (𝓞 K)).mpr
        ⟨v.isPrime, hlo⟩
    simp only [primeFiber, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨v.asIdeal, hP, IsDedekindDomain.HeightOneSpectrum.ext rfl⟩

private lemma card_primeFiber (K : Type) [Field K] [NumberField K] (p : Nat.Primes) :
    (primeFiber K p).card = ((Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K)).ncard := by
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
  have : (Ideal.span {((p : ℕ) : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p.1
  have hset : (IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K) : Set (Ideal (𝓞 K))) =
      (Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 K) := by
    ext P
    exact IsDedekindDomain.mem_primesOverFinset_iff
      (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast p.2.ne_zero)) (𝓞 K)
  rw [← hset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun v _ => v.asIdeal) ?_ ?_ ?_
  · intro v hv
    have hlo : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) := ((mem_primeFiber p v).mp hv) ▸ ratPrime_liesOver v
    exact (IsDedekindDomain.mem_primesOverFinset_iff
      (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast p.2.ne_zero)) (𝓞 K)).mpr
      ⟨v.isPrime, hlo⟩
  · intro v₁ _ v₂ _ h; exact IsDedekindDomain.HeightOneSpectrum.ext h
  · intro P hP
    have hmem := (IsDedekindDomain.mem_primesOverFinset_iff
      (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast p.2.ne_zero)) (𝓞 K)).mp hP
    let v : FinPr K := ⟨P, hmem.1, by
      intro hbot
      have hunder := hmem.2.over
      rw [hbot, Ideal.under_bot] at hunder
      exact (Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast p.2.ne_zero)) hunder⟩
    refine ⟨v, ?_, rfl⟩
    rw [mem_primeFiber]
    apply Subtype.ext
    change Ideal.absNorm (P.under ℤ) = p.1
    rw [← hmem.2.over, absNorm_span_nat]

private lemma local_factor_match (N : ℕ) [NeZero N] (S : Finset (FinPr (CyclotomicField N ℚ)))
    (hmem_S : ∀ v, v ∈ S ↔ (ratPrime v : ℕ) ∣ N) (s : ℂ) (p : Nat.Primes) :
    (∏ v ∈ primeFiber (CyclotomicField N ℚ) p,
        if v ∈ S then (1 : ℂ) else (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) =
      ∏ χ : DirichletCharacter ℂ N, (1 - χ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
  let K := CyclotomicField N ℚ
  by_cases hdvd : (p : ℕ) ∣ N
  · have h1 : (∏ v ∈ primeFiber K p, if v ∈ S then (1 : ℂ) else (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) = 1 := by
      refine Finset.prod_eq_one fun v hv => ?_
      rw [if_pos ((hmem_S v).mpr (by rw [(mem_primeFiber p v).mp hv]; exact hdvd))]
    have hnu : ¬ IsUnit ((p : ℕ) : ZMod N) := by
      rwa [ZMod.isUnit_iff_coprime, p.2.coprime_iff_not_dvd, not_not]
    have h2 : (∏ χ : DirichletCharacter ℂ N, (1 - χ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹) = 1 := by
      refine Finset.prod_eq_one fun χ _ => ?_
      rw [χ.map_nonunit hnu, zero_mul, sub_zero, inv_one]
    rw [h1, h2]
  · let u : (ZMod N)ˣ := ZMod.unitOfCoprime p.1 (p.2.coprime_iff_not_dvd.mpr hdvd)
    let f := orderOf u
    obtain ⟨hnorm, hcard⟩ := cyclotomic_prime_splitting N p.1 p.2 hdvd
    have hLHS : (∏ v ∈ primeFiber K p, if v ∈ S then (1 : ℂ) else (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) =
        ((1 - (((p : ℕ) : ℂ) ^ (-s)) ^ f)⁻¹) ^ (N.totient / f) := by
      have hconst : ∀ v ∈ primeFiber K p,
          (if v ∈ S then (1 : ℂ) else (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) =
            (1 - (((p : ℕ) : ℂ) ^ (-s)) ^ f)⁻¹ := by
        intro v hv
        have hπp : ratPrime v = p := (mem_primeFiber p v).mp hv
        rw [if_neg (by rw [hmem_S, hπp]; exact hdvd)]
        have hlo : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) := hπp ▸ ratPrime_liesOver v
        have hn := hnorm v.asIdeal v.isPrime hlo
        rw [hn]
        have hpow_cpow : (((p.1 ^ f : ℕ) : ℂ) ^ (-s)) = (((p.1 : ℕ) : ℂ) ^ (-s)) ^ f := by
          induction f with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]
        exact congrArg (fun z : ℂ => (1 - z)⁻¹) hpow_cpow
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, card_primeFiber K p, hcard]
    have hRHS : (∏ χ : DirichletCharacter ℂ N, (1 - χ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹) =
        ((1 - (((p : ℕ) : ℂ) ^ (-s)) ^ f)⁻¹) ^ (N.totient / f) := by
      rw [Finset.prod_inv_distrib, inv_pow]
      congr 1
      simpa [u] using prod_dirichlet_factor N u (((p : ℕ) : ℂ) ^ (-s))
    rw [hLHS, hRHS]

private lemma dedekind_hasProd_by_ratPrime (K : Type) [Field K] [NumberField K]
    (S : Finset (FinPr K)) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes =>
        ∏ v ∈ primeFiber K p, if v ∈ S then (1 : ℂ) else (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      ((∏ v ∈ S, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))) * dedekindZeta K s) := by
  have h0s : 0 < s.re := by linarith
  let F := ∏ v ∈ S, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))
  have hD1 : HasProd (fun v : FinPr K => (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (dedekindZeta K s) :=
    dedekind_euler K hs
  have hD2 : HasProd (fun v : FinPr K => if v ∈ S then (1 - (v.asIdeal.absNorm : ℂ) ^ (-s)) else 1) F :=
    hasProd_ite_finset S (fun v : FinPr K => 1 - (v.asIdeal.absNorm : ℂ) ^ (-s))
  let g : FinPr K → ℂ := fun v => if v ∈ S then (1 : ℂ) else (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹
  have hD : HasProd g (F * dedekindZeta K s) := by
    refine (hD2.mul hD1).congr_fun fun v => ?_
    dsimp only [g]
    by_cases hv : v ∈ S
    · rw [if_pos hv, if_pos hv, mul_inv_cancel₀ (one_sub_absNorm_ne_zero K v h0s)]
    · rw [if_neg hv, if_neg hv, one_mul]
  let e := Equiv.sigmaFiberEquiv (ratPrime (K := K))
  have hDsig : HasProd (g ∘ e) (F * dedekindZeta K s) := e.hasProd_iff.mpr hD
  refine hDsig.sigma fun p => ?_
  have : Finite {v : FinPr K // ratPrime v = p} := by
    refine Finite.of_injective (fun x : {v : FinPr K // ratPrime v = p} =>
      (⟨x.1, (mem_primeFiber p x.1).mpr x.2⟩ : primeFiber K p))
      (fun _ _ h => Subtype.ext (congrArg (fun z : primeFiber K p => z.1) h))
  let : Fintype {v : FinPr K // ratPrime v = p} := Fintype.ofFinite _
  have hprod := hasProd_fintype (fun x : {v : FinPr K // ratPrime v = p} => (g ∘ e) ⟨p, x⟩)
  have heq_f : (∏ x : {v : FinPr K // ratPrime v = p}, (g ∘ e) ⟨p, x⟩) =
      ∏ v ∈ primeFiber K p, g v := by
    refine Finset.prod_bij (fun x _ => x.1) (fun x _ => (mem_primeFiber p x.1).mpr x.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, (mem_primeFiber p v).mp hv⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rwa [heq_f] at hprod

private lemma dedekind_eq_prod_dirichlet (N : ℕ) [NeZero N] :
    let K := CyclotomicField N ℚ
    ∃ S : Finset (FinPr K),
      ∀ s : ℂ, 1 < s.re →
        (∏ v ∈ S, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))) * dedekindZeta K s =
          ∏ χ : DirichletCharacter ℂ N, χ.LFunction s := by
  intro K
  let S : Finset (FinPr K) :=
    N.primeFactors.attach.biUnion fun ⟨p, hp⟩ => primeFiber K ⟨p, Nat.prime_of_mem_primeFactors hp⟩
  have hmem_S (v : FinPr K) : v ∈ S ↔ (ratPrime v : ℕ) ∣ N := by
    simp only [S, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨p, hp, hv⟩
      have hEq : ratPrime v = ⟨p, Nat.prime_of_mem_primeFactors hp⟩ := (mem_primeFiber _ v).mp hv
      have hval : (ratPrime v : ℕ) = p := congrArg Subtype.val hEq
      rw [hval]
      exact Nat.dvd_of_mem_primeFactors hp
    · intro hdvd
      have hp : (ratPrime v : ℕ) ∈ N.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨(ratPrime v).2, hdvd, NeZero.ne N⟩
      exact ⟨(ratPrime v : ℕ), hp, (mem_primeFiber _ v).mpr (Subtype.ext rfl)⟩
  refine ⟨S, fun s hs => ?_⟩
  have hDprime := dedekind_hasProd_by_ratPrime K S hs
  have hL : HasProd (fun p : Nat.Primes =>
      ∏ χ : DirichletCharacter ℂ N, (1 - χ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      (∏ χ : DirichletCharacter ℂ N, χ.LFunction s) := by
    refine hasProd_prod fun χ _ => ?_
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact χ.LSeries_eulerProduct_hasProd hs
  exact hDprime.unique (hL.congr_fun fun p => local_factor_match N S hmem_S s p)

theorem grh_of_erh
    (hERH : ∀ (K : Type) [Field K] [NumberField K],
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
        (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
        (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2))
    (N : ℕ) [NeZero N] (χ₀ : DirichletCharacter ℂ N) (s₀ : ℂ)
    (hzero : χ₀.LFunction s₀ = 0) (h0 : 0 < s₀.re) (h1 : s₀.re < 1) :
    s₀.re = 1 / 2 := by
  let K := CyclotomicField N ℚ
  obtain ⟨g, hg, _, heq, hline⟩ := hERH K
  obtain ⟨S, hS⟩ := dedekind_eq_prod_dirichlet N
  let F : ℂ → ℂ := fun s => ∏ v ∈ S, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))
  let LHS : ℂ → ℂ := fun s => F s * g s
  let RHS : ℂ → ℂ := fun s => (s - 1) * ∏ χ : DirichletCharacter ℂ N, χ.LFunction s
  have hF_diff : Differentiable ℂ F := by
    have hterm : ∀ v ∈ S, Differentiable ℂ (fun w : ℂ => 1 - (v.asIdeal.absNorm : ℂ) ^ (-w)) := by
      intro v _
      refine (differentiable_const 1).sub ?_
      have : v.asIdeal.IsPrime := v.isPrime
      have h0' : v.asIdeal.absNorm ≠ 0 := by
        rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
      exact Differentiable.const_cpow differentiable_neg (Or.inl (by exact_mod_cast h0'))
    have hprod : Differentiable ℂ (∏ v ∈ S, fun w : ℂ => 1 - (v.asIdeal.absNorm : ℂ) ^ (-w)) :=
      Differentiable.finsetProd hterm
    convert hprod using 1
    funext w; simp [F, Finset.prod_apply]
  have hLHS_an : AnalyticOnNhd ℂ LHS {1}ᶜ :=
    (hF_diff.mul hg).differentiableOn.analyticOnNhd isOpen_compl_singleton
  have hL_diff (χ : DirichletCharacter ℂ N) : DifferentiableOn ℂ χ.LFunction {1}ᶜ := by
    by_cases hχ : χ = 1
    · subst hχ
      intro z hz
      have hz1 : z ≠ 1 := hz
      have hchange : ∀ᶠ w in 𝓝 z,
          (1 : DirichletCharacter ℂ N).LFunction w =
            riemannZeta w * ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-w)) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hz1] with w hw
        have h1' := DirichletCharacter.LFunction_changeLevel (one_dvd N) (1 : DirichletCharacter ℂ 1)
          (s := w) (Or.inr hw)
        have hchg : DirichletCharacter.changeLevel (one_dvd N) (1 : DirichletCharacter ℂ 1) = 1 :=
          map_one _
        rw [hchg, DirichletCharacter.LFunction_modOne_eq] at h1'
        rw [h1']
        congr 1
        refine Finset.prod_congr rfl fun p _ => ?_
        have h1p : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 :=
          MulChar.one_apply (isUnit_of_subsingleton _)
        rw [h1p, one_mul]
      have hprod_diff : DifferentiableAt ℂ (fun w => ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-w))) z := by
        have hp : DifferentiableAt ℂ (∏ p ∈ N.primeFactors, fun w : ℂ => 1 - (p : ℂ) ^ (-w)) z :=
          DifferentiableAt.finsetProd fun p hp =>
            (differentiableAt_const 1).sub (DifferentiableAt.const_cpow differentiableAt_id.neg
              (Or.inl (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)))
        convert hp using 1
        funext w; simp [Finset.prod_apply]
      exact (((differentiableAt_riemannZeta hz1).mul hprod_diff).congr_of_eventuallyEq hchange).differentiableWithinAt
    · exact (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hRHS_an : AnalyticOnNhd ℂ RHS {1}ᶜ := by
    have hprod_on : DifferentiableOn ℂ (fun s => ∏ χ : DirichletCharacter ℂ N, χ.LFunction s) {1}ᶜ := by
      have hp : DifferentiableOn ℂ (∏ χ : DirichletCharacter ℂ N, χ.LFunction) {1}ᶜ :=
        DifferentiableOn.finsetProd fun χ _ => hL_diff χ
      convert hp using 1
      funext w; simp [Finset.prod_apply]
    have hdiff : DifferentiableOn ℂ RHS {1}ᶜ :=
      (differentiableOn_id.sub (differentiableOn_const 1)).mul hprod_on
    exact hdiff.analyticOnNhd isOpen_compl_singleton
  have hEv : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
    Complex.continuous_re.continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))
  have hEq_all : Set.EqOn LHS RHS {1}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hLHS_an hRHS_an
      (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
        (1 : ℂ)).isPreconnected (z₀ := 2) (by norm_num) ?_
    filter_upwards [hEv] with z hz
    dsimp [LHS, RHS, F]
    rw [heq z hz, ← mul_assoc, mul_comm (∏ v ∈ S, _), mul_assoc, hS z hz]
  have hsne : s₀ ≠ 1 := by rintro rfl; simp at h1
  have hRHS0 : RHS s₀ = 0 := by
    dsimp [RHS]
    rw [Finset.prod_eq_zero (Finset.mem_univ χ₀) hzero, mul_zero]
  have hLHS0 : F s₀ * g s₀ = 0 := (hEq_all hsne).trans hRHS0
  have hFs₀ : F s₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => one_sub_absNorm_ne_zero K v h0
  have hgs₀ : g s₀ = 0 := (mul_eq_zero.mp hLHS0).resolve_left hFs₀
  exact hline s₀ h0 h1 hgs₀

end MO212093GRH

end
end

section

/-!
Self-contained pure-Mathlib proof of `mo-434583` (Zhang's Landau–Siegel theorem bounds)
from the Generalized Riemann Hypothesis (`GRH`) via elementary Abel summation,
Borel–Carathéodory, and our annulus maximum-modulus bound.
-/

noncomputable section

namespace MO434583Zhang

open Complex Metric Set Filter
open scoped Topology Classical

/-! ### Part 1: Elementary Annulus Maximum Modulus Bound -/

private lemma inv_one_sub_inv_succ_pow_le_exp (k : ℕ) :
    ((1 - 1 / ((k : ℝ) + 1))⁻¹) ^ k ≤ Real.exp 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have heq : (1 - 1 / ((k : ℝ) + 1))⁻¹ = 1 + 1 / (k : ℝ) := by
    field_simp [hkpos.ne', hk1.ne']; ring
  rw [heq]
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  calc (1 + 1 / (k : ℝ)) ^ k
      ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
    _ = Real.exp 1 := by rw [mul_one_div_cancel hkpos.ne']

private theorem annulus_log_bound
    {L : ℂ → ℂ} {c : ℂ} {M3 A B : ℝ}
    (hL_diff : DifferentiableOn ℂ L (ball c (11 / 8)))
    (hM3 : ∀ w ∈ closedBall c (5 / 4), ‖L w‖ ≤ M3)
    (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hInner : ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      ∀ w ∈ closedBall c (1 - η), ‖L w‖ ≤ A * Real.log (1 / η) + B) :
    let k : ℕ := ⌈Real.log (max M3 1) / Real.log (5 / 4)⌉₊ + 4
    ‖L (c - 1)‖ ≤ max 1 (Real.exp 1 * (A * Real.log ((k : ℝ) + 1) + B)) := by
  intro k
  have hk4 : 4 ≤ k := Nat.le_add_left 4 _
  let η : ℝ := 1 / ((k : ℝ) + 1)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / 4 := by
    dsimp [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    linarith
  have hlog54 : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have h54_pow : M3 ≤ (5 / 4 : ℝ) ^ k := by
    have hM1 : M3 ≤ max M3 1 := le_max_left _ _
    have hmax_pos : 0 < max M3 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hceil : Real.log (max M3 1) / Real.log (5 / 4) ≤ (k : ℝ) := by
      have h1 : Real.log (max M3 1) / Real.log (5 / 4) ≤
          (⌈Real.log (max M3 1) / Real.log (5 / 4)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.log (max M3 1) / Real.log (5 / 4)⌉₊ : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast Nat.le_add_right _ 4
      linarith
    have hlog_le : Real.log (max M3 1) ≤ (k : ℝ) * Real.log (5 / 4) :=
      (div_le_iff₀ hlog54).mp hceil
    calc M3 ≤ max M3 1 := hM1
      _ = Real.exp (Real.log (max M3 1)) := (Real.exp_log hmax_pos).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log (5 / 4)) := Real.exp_le_exp.mpr hlog_le
      _ = (Real.exp (Real.log (5 / 4))) ^ k := by rw [Real.exp_nat_mul]
      _ = (5 / 4 : ℝ) ^ k := by rw [Real.exp_log (by norm_num)]
  let r1 : ℝ := 1 - η
  let r3 : ℝ := 5 / 4
  have hr1_pos : 0 < r1 := by dsimp [r1]; linarith
  have hr3_lt : r3 < 11 / 8 := by dsimp [r3]; norm_num
  let U : Set ℂ := ball c r3 \ closedBall c r1
  have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset sdiff_subset
  have hclU_sub : closure U ⊆ closedBall c r3 \ ball c r1 :=
    closure_minimal (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
      (isClosed_closedBall.sdiff isOpen_ball)
  have hclU_in_ball : closure U ⊆ ball c (11 / 8) := fun w hw => by
    rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp (hclU_sub hw).1) hr3_lt
  have hclU_ne : ∀ w ∈ closure U, w - c ≠ 0 := fun w hw h0 => by
    have hnb := (hclU_sub hw).2
    rw [mem_ball, dist_eq_norm, h0, norm_zero] at hnb
    exact hnb hr1_pos
  let g : ℂ → ℂ := fun w => L w / (w - c) ^ k
  have hg_diff : DiffContOnCl ℂ g U := by
    have hg_on_cl : DifferentiableOn ℂ g (closure U) :=
      (hL_diff.mono hclU_in_ball).div
        ((differentiableOn_id.sub (differentiableOn_const c)).pow k)
        (fun w hw => pow_ne_zero k (hclU_ne w hw))
    exact ⟨hg_on_cl.mono subset_closure, hg_on_cl.continuousOn⟩
  have hfrU : frontier U ⊆ sphere c r3 ∪ sphere c r1 := by
    intro w hw
    have h1 := frontier_inter_subset (ball c r3) (closedBall c r1)ᶜ
    rcases h1 hw with ⟨hfr1, _⟩ | ⟨_, hfr2⟩
    · rw [frontier_ball c (by dsimp [r3]; norm_num)] at hfr1; exact Or.inl hfr1
    · rw [frontier_compl, frontier_closedBall c hr1_pos.ne'] at hfr2; exact Or.inr hfr2
  let C : ℝ := max 1 (Real.exp 1 * (A * Real.log ((k : ℝ) + 1) + B))
  have hg_fr : ∀ w ∈ frontier U, ‖g w‖ ≤ C := by
    intro w hw
    rcases hfrU hw with hw3 | hw1
    · have hnorm : ‖w - c‖ = r3 := by simpa [dist_eq_norm] using mem_sphere.mp hw3
      have hdiv : ‖g w‖ ≤ 1 := by
        dsimp [g]
        rw [norm_div, norm_pow, hnorm, div_le_one (pow_pos (by dsimp [r3]; norm_num) k)]
        exact (hM3 w (sphere_subset_closedBall hw3)).trans h54_pow
      exact hdiv.trans (le_max_left _ _)
    · have hnorm : ‖w - c‖ = r1 := by simpa [dist_eq_norm] using mem_sphere.mp hw1
      have hL_le : ‖L w‖ ≤ A * Real.log (1 / η) + B :=
        hInner η hη_pos hη_le w (sphere_subset_closedBall hw1)
      rw [show (1 / η : ℝ) = (k : ℝ) + 1 by dsimp [η]; field_simp] at hL_le
      have hinv_le : (r1 ^ k)⁻¹ ≤ Real.exp 1 := by
        rw [← inv_pow]; exact inv_one_sub_inv_succ_pow_le_exp k
      have hdiv : ‖g w‖ ≤ Real.exp 1 * (A * Real.log ((k : ℝ) + 1) + B) := by
        dsimp [g]
        rw [norm_div, norm_pow, hnorm, div_eq_mul_inv, mul_comm]
        exact mul_le_mul hinv_le hL_le (norm_nonneg _) (Real.exp_pos 1).le
      exact hdiv.trans (le_max_right _ _)
  have hmemU : c - 1 ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm]; simp [r3]; norm_num
    · rw [mem_closedBall, dist_eq_norm]; simp [r1]; linarith
  have hres := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hg_diff hg_fr (subset_closure hmemU)
  have hgc1 : ‖g (c - 1)‖ = ‖L (c - 1)‖ := by
    dsimp [g]
    rw [show c - 1 - c = (-1 : ℂ) by ring, norm_div, norm_pow, norm_neg, norm_one, one_pow, div_one]
  rwa [hgc1] at hres

private lemma exists_log_on_ball {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (ball s₀ r)) (hnz : ∀ z ∈ ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧ DifferentiableOn ℂ L (ball s₀ r) ∧
      ∀ z ∈ ball s₀ r, cexp (L z) = h z / h s₀ := by
  let H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (ball s₀ r) :=
    (hh.deriv isOpen_ball).div hh hnz
  obtain ⟨L, hL0, hL_deriv⟩ := hH_diff.isExactOn_ball.with_val_at s₀ 0
  refine ⟨L, hL0, fun z hz => (hL_deriv z hz).differentiableAt.differentiableWithinAt, fun z hz => ?_⟩
  let q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    refine (hh_at.mul hL_at.neg.cexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]; ring
  have hq_const : q z = q s₀ := by
    refine (convex_ball s₀ r).is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen isOpen_ball hw, ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]

private lemma int_valued_continuous_const_ball {c : ℂ} {r : ℝ} (_hr : 0 < r)
    {φ : ℂ → ℝ} (hcont : ContinuousOn φ (closedBall c r))
    (hint : ∀ w ∈ closedBall c r, ∃ k : ℤ, φ w = k) (hc : φ c = 0) :
    ∀ w ∈ closedBall c r, φ w = 0 := by
  intro w hw
  by_contra hne
  let γ : ℝ → ℂ := fun t => c + (t : ℂ) * (w - c)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall c r := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, show γ t - c = (t : ℂ) * (w - c) by dsimp [γ]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hwc : ‖w - c‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hw
    calc t * ‖w - c‖ ≤ 1 * r := mul_le_mul ht.2 hwc (norm_nonneg _) zero_le_one
      _ = r := one_mul r
  have hψ_cont : ContinuousOn (fun t : ℝ => φ (γ t)) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hcont.comp (by fun_prop) (fun t ht => hγ_mem t ht)
  obtain ⟨k, hk⟩ := hint w hw
  have hk_ne : k ≠ 0 := fun h0 => by subst h0; simp at hk; exact hne hk
  have hhalf_mem : (if 0 < k then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ∈
      Set.uIcc (φ (γ 0)) (φ (γ 1)) := by
    rw [show φ (γ 0) = 0 by simp [γ, hc], show φ (γ 1) = (k : ℝ) by simp [γ, hk]]
    split_ifs with hpos
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      rw [Set.uIcc_of_le (by linarith)]; constructor <;> linarith
    · have hkn : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      rw [Set.uIcc_of_ge (by linarith)]; constructor <;> linarith
  obtain ⟨t, ht, hval⟩ := intermediate_value_uIcc (f := fun t : ℝ => φ (γ t)) hψ_cont hhalf_mem
  rw [Set.uIcc_of_le zero_le_one] at ht
  obtain ⟨m, hm⟩ := hint (γ t) (hγ_mem t ht)
  dsimp only at hval
  rw [hm] at hval
  split_ifs at hval
  · have h2m : (2 * m : ℤ) = 1 := by
      have : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; linarith
      exact_mod_cast this
    omega
  · have h2m : (2 * m : ℤ) = -1 := by
      have : ((2 * m : ℤ) : ℝ) = -1 := by push_cast; linarith
      exact_mod_cast this
    omega

/-! ### Part 2: Elementary character sum, Abel summation, and `ζ(1 + η)` bounds -/

private lemma char_norm_le_one {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D) (x : ZMod D) : ‖χ x‖ ≤ 1 := by
  by_cases hu : IsUnit x
  · obtain ⟨u, rfl⟩ := hu
    have hpow : (χ (u : ZMod D)) ^ Fintype.card (ZMod D)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have h1 : ‖χ (u : ZMod D)‖ ^ Fintype.card (ZMod D)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hcard : 0 < Fintype.card (ZMod D)ˣ := Fintype.card_pos
    by_contra hgt
    push Not at hgt
    have : (1 : ℝ) < ‖χ (u : ZMod D)‖ ^ Fintype.card (ZMod D)ˣ := one_lt_pow₀ hgt hcard.ne'
    linarith
  · rw [χ.map_nonunit hu, norm_zero]; norm_num

private lemma char_sum_univ_eq_zero {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D} (hne : χ ≠ 1) :
    ∑ a : ZMod D, χ a = 0 := by
  have hex : ∃ u : (ZMod D)ˣ, χ (u : ZMod D) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hne
    ext u
    rw [hall u, MulChar.one_apply (Units.isUnit u)]
  obtain ⟨u, hu⟩ := hex
  have hmul : χ (u : ZMod D) * (∑ a : ZMod D, χ a) = ∑ a : ZMod D, χ a := by
    rw [Finset.mul_sum]
    have hbij : (∑ a : ZMod D, χ ((u : ZMod D) * a)) = ∑ a : ZMod D, χ a :=
      Fintype.sum_equiv (Units.mulLeft u) (fun a => χ ((u : ZMod D) * a)) (fun a => χ a) (fun _ => rfl)
    simpa only [map_mul] using hbij
  have h0 : (χ (u : ZMod D) - 1) * (∑ a : ZMod D, χ a) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hu)

private lemma char_partial_sum_le {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D} (hne : χ ≠ 1)
    (n : ℕ) : ‖∑ k ∈ Finset.range n, χ ((k + 1 : ℕ) : ZMod D)‖ ≤ (D : ℝ) := by
  have hperiod : ∀ m : ℕ, ∑ j ∈ Finset.range D, χ (((m + j : ℕ) : ZMod D)) = 0 := by
    intro m
    have h1 : (∑ j ∈ Finset.range D, χ (((m + j : ℕ) : ZMod D))) = ∑ a : ZMod D, χ a := by
      have hcard : Fintype.card (ZMod D) = D := ZMod.card D
      refine Finset.sum_bij (fun j _ => ((m + j : ℕ) : ZMod D)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        have hsub : ((a : ℕ) : ZMod D) = ((b : ℕ) : ZMod D) := by
          push_cast at hab; exact add_left_cancel hab
        have hmod := (ZMod.natCast_eq_natCast_iff' a b D).mp hsub
        rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
      · intro a _
        let r : ℕ := (a - (m : ZMod D)).val
        refine ⟨r, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        dsimp [r]
        push_cast
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
    rw [h1, char_sum_univ_eq_zero hne]
  have hmod_sum : ∀ q r : ℕ, ∑ k ∈ Finset.range (q * D + r), χ ((k + 1 : ℕ) : ZMod D) =
      ∑ j ∈ Finset.range r, χ (((q * D + 1 + j : ℕ) : ZMod D)) := by
    intro q r
    induction q with
    | zero => simp [add_comm]
    | succ q ih =>
      rw [show (q + 1) * D + r = (q * D + r) + D by ring, Finset.sum_range_add, ih]
      have hzero : ∑ x ∈ Finset.range D, χ (((q * D + r + x + 1 : ℕ) : ZMod D)) = 0 := by
        simpa [add_assoc, add_comm, add_left_comm] using hperiod (q * D + r + 1)
      have hshift : ∑ j ∈ Finset.range r, χ (((q * D + 1 + j : ℕ) : ZMod D)) =
          ∑ j ∈ Finset.range r, χ ((((q + 1) * D + 1 + j : ℕ) : ZMod D)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [show (q + 1) * D + 1 + j = (q * D + 1 + j) + D by ring]
        push_cast
        rw [ZMod.natCast_self, add_zero]
      rw [hshift, hzero, add_zero]
  have hdiv : n = (n / D) * D + n % D := by rw [mul_comm]; exact (Nat.div_add_mod n D).symm
  rw [hdiv, hmod_sum]
  calc ‖∑ j ∈ Finset.range (n % D), χ ((((n / D) * D + 1 + j : ℕ) : ZMod D))‖
      ≤ ∑ j ∈ Finset.range (n % D), ‖χ ((((n / D) * D + 1 + j : ℕ) : ZMod D))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (n % D), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => char_norm_le_one χ _
    _ = ((n % D : ℕ) : ℝ) := by simp
    _ ≤ (D : ℝ) := by exact_mod_cast (Nat.mod_lt n (NeZero.pos D)).le

private lemma real_rpow_sum_le {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + α))) ∧
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + α))) ≤ 1 + 1 / α := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + α))) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + α))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have h1 := (summable_nat_add_iff 1 (f := fun n : ℕ => ((n : ℝ) ^ (1 + α))⁻¹)).mpr h0
    exact h1.congr fun n => by rw [Real.rpow_neg (by positivity)]
  refine ⟨hsum, ?_⟩
  -- For n ≥ 1: ((n + 1) : ℝ)^(-(1 + α)) ≤ (1 / α) * (n^(-α) - (n + 1)^(-α)) by MVT on x ↦ -x^(-α)/α
  have hstep : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-(1 + α)) ≤
      (1 / α) * (((n + 1 : ℕ) : ℝ) ^ (-α) - ((n + 2 : ℕ) : ℝ) ^ (-α)) := by
    intro n
    let a : ℝ := (n + 1 : ℕ)
    let b : ℝ := (n + 2 : ℕ)
    have ha : 0 < a := by dsimp [a]; positivity
    have hab : a < b := by dsimp [a, b]; push_cast; linarith
    let f : ℝ → ℝ := fun x => -(1 / α) * x ^ (-α)
    have hf_cont : ContinuousOn f (Icc a b) := fun x hx =>
      (continuousAt_const.mul (Real.continuousAt_rpow_const x (-α)
        (Or.inl (lt_of_lt_of_le ha hx.1).ne'))).continuousWithinAt
    have hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt f (x ^ (-(1 + α))) x := by
      intro x hx
      have hxpos : 0 < x := ha.trans hx.1
      have h1 : HasDerivAt (fun t : ℝ => t ^ (-α)) ((-α) * x ^ (-α - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
      refine (h1.const_mul (-(1 / α))).congr_deriv ?_
      rw [show -α - 1 = -(1 + α) by ring]
      field_simp [hα.ne']
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f _ hab hf_cont hf_deriv
    have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
    have hfeq : f b - f a = (1 / α) * (a ^ (-α) - b ^ (-α)) := by dsimp [f]; ring
    rw [hba, div_one, hfeq] at hce
    have hmono : b ^ (-(1 + α)) ≤ c ^ (-(1 + α)) :=
      Real.rpow_le_rpow_of_nonpos (ha.trans hc.1) hc.2.le (by linarith)
    linarith
  have htail_partial : ∀ M : ℕ,
      (∑ n ∈ Finset.range M, ((n + 2 : ℕ) : ℝ) ^ (-(1 + α))) ≤ 1 / α := by
    intro M
    have htele : ∑ n ∈ Finset.range M,
        (((n + 1 : ℕ) : ℝ) ^ (-α) - ((n + 2 : ℕ) : ℝ) ^ (-α)) =
        (1 : ℝ) - ((M + 1 : ℕ) : ℝ) ^ (-α) := by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    calc ∑ n ∈ Finset.range M, ((n + 2 : ℕ) : ℝ) ^ (-(1 + α))
        ≤ ∑ n ∈ Finset.range M, (1 / α) * (((n + 1 : ℕ) : ℝ) ^ (-α) - ((n + 2 : ℕ) : ℝ) ^ (-α)) :=
          Finset.sum_le_sum fun n _ => hstep n
      _ = (1 / α) * (1 - ((M + 1 : ℕ) : ℝ) ^ (-α)) := by rw [← Finset.mul_sum, htele]
      _ ≤ 1 / α := by
          have hnn : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (-α) := Real.rpow_nonneg (by positivity) _
          nlinarith [div_nonneg zero_le_one hα.le]
  have hsum_shift : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-(1 + α))) :=
    (summable_nat_add_iff 1 (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + α)))).mpr hsum
  have htail_le : (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-(1 + α))) ≤ 1 / α :=
    hsum_shift.tsum_le_of_sum_range_le htail_partial
  rw [hsum.tsum_eq_zero_add]
  simp only [zero_add, Nat.cast_one, Real.one_rpow]
  linarith

private lemma norm_cpow_diff_le {w : ℂ} (hw_re : (5 / 8 : ℝ) ≤ w.re) (hw_norm : ‖w‖ ≤ 4) (n : ℕ) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)‖ ≤
      4 * ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ)) := by
  let a : ℝ := (n + 1 : ℕ)
  let b : ℝ := (n + 2 : ℕ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; push_cast; linarith
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-w)
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt f ((-w) * (t : ℂ) ^ (-w - 1)) (Icc a b) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 : HasDerivAt (fun x : ℂ => x ^ (-w)) ((-w) * (t : ℂ) ^ (-w - 1)) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).cpow_const (c := -w) (Or.inl (by simp [htpos]))
    have h2 : HasDerivAt f ((-w) * (t : ℂ) ^ (-w - 1)) t := by
      simpa using h1.comp_ofReal
    exact h2.hasDerivWithinAt
  have hbound : ∀ t ∈ Icc a b, ‖(-w) * (t : ℂ) ^ (-w - 1)‖ ≤ 4 * a ^ (-(13 / 8 : ℝ)) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hre : (-w - 1).re ≤ -(13 / 8 : ℝ) := by simp; linarith
    have ht1 : (1 : ℝ) ≤ t := by
      have ha1 : (1 : ℝ) ≤ a := by dsimp [a]; push_cast; linarith
      exact ha1.trans ht.1
    have hr1 : t ^ (-w - 1).re ≤ t ^ (-(13 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ht1 hre
    have hr2 : t ^ (-(13 / 8 : ℝ)) ≤ a ^ (-(13 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ha ht.1 (by norm_num)
    exact mul_le_mul hw_norm (hr1.trans hr2) (Real.rpow_nonneg htpos.le _) (by norm_num)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc a b)
    (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
  have hab_norm : ‖a - b‖ = 1 := by
    rw [norm_sub_rev, show b - a = 1 by dsimp [a, b]; push_cast; ring, norm_one]
  rw [hab_norm, mul_one] at hmvt
  simpa [f, a, b] using hmvt

private lemma lfunction_bound_on_ball {D : ℕ} [NeZero D] {χ : DirichletCharacter ℂ D} (hne : χ ≠ 1) :
    ∀ w ∈ ball (2 : ℂ) (11 / 8), ‖χ.LFunction w‖ ≤ 16 * (D : ℝ) := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1), χ ((k + 1 : ℕ) : ZMod D)
  have hS_le : ∀ n : ℕ, ‖S n‖ ≤ (D : ℝ) := fun n => char_partial_sum_le hne (n + 1)
  let term : ℕ → ℂ → ℂ := fun n w => S n * (((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w))
  let G : ℂ → ℂ := fun w => ∑' n : ℕ, term n w
  obtain ⟨hsum13, hsum13_le⟩ := real_rpow_sum_le (α := 5 / 8) (by norm_num)
  have h13_eq : (1 + (5 / 8 : ℝ)) = 13 / 8 := by norm_num
  rw [h13_eq] at hsum13 hsum13_le
  have hball_bounds : ∀ w ∈ ball (2 : ℂ) (11 / 8), (5 / 8 : ℝ) ≤ w.re ∧ ‖w‖ ≤ 4 := by
    intro w hw
    have hd : ‖w - 2‖ < 11 / 8 := by simpa [dist_eq_norm] using mem_ball.mp hw
    have hre := abs_le.mp ((abs_re_le_norm (w - 2)).trans hd.le)
    rw [sub_re, re_ofNat] at hre
    have hnorm : ‖w‖ ≤ 4 := by
      have h1 := norm_add_le (w - 2) 2
      rw [sub_add_cancel] at h1
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith
    exact ⟨by linarith, hnorm⟩
  have hterm_le : ∀ w ∈ ball (2 : ℂ) (11 / 8), ∀ n : ℕ,
      ‖term n w‖ ≤ (4 * (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ)) := by
    intro w hw n
    obtain ⟨hre, hnorm⟩ := hball_bounds w hw
    dsimp [term]
    rw [norm_mul]
    calc ‖S n‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)‖
        ≤ (D : ℝ) * (4 * ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ))) :=
          mul_le_mul (hS_le n) (norm_cpow_diff_le hre hnorm n) (norm_nonneg _) (Nat.cast_nonneg D)
      _ = (4 * (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ)) := by ring
  -- G is differentiable on ball 2 (11/8) via uniform convergence of partial sums
  have hG_diff : DifferentiableOn ℂ G (ball (2 : ℂ) (11 / 8)) := by
    have hunif : TendstoUniformlyOn (fun N w => ∑ n ∈ Finset.range N, term n w) G atTop
        (ball (2 : ℂ) (11 / 8)) :=
      tendstoUniformlyOn_tsum_nat (hsum13.mul_left (4 * (D : ℝ))) (fun n w hw => hterm_le w hw n)
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun N => ?_) isOpen_ball
    induction N with
    | zero => simp
    | succ N ih =>
      have hterm_diff : DifferentiableOn ℂ (term N) (ball (2 : ℂ) (11 / 8)) := by
        dsimp [term]
        refine DifferentiableOn.const_mul ?_ (S N)
        refine (Differentiable.const_cpow differentiable_neg
          (Or.inl (by exact_mod_cast (Nat.succ_ne_zero N)))).differentiableOn.sub ?_
        exact (Differentiable.const_cpow differentiable_neg
          (Or.inl (by exact_mod_cast (Nat.succ_ne_zero (N + 1))))).differentiableOn
      simpa only [Finset.sum_range_succ] using ih.fun_add hterm_diff
  -- On 1 < w.re, G w = χ.LFunction w via summation by parts
  have hG_eq_re : ∀ w : ℂ, 1 < w.re → G w = χ.LFunction w := by
    intro w hw
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw]
    -- Partial sum identity: ∑_{n < M + 1} χ(n+1) (n+1)^(-w) = S M * (M+2)^(-w) + ∑_{n < M + 1} term n w
    have hparts : ∀ M : ℕ,
        (∑ n ∈ Finset.range (M + 1), χ ((n + 1 : ℕ) : ZMod D) * ((n + 1 : ℕ) : ℂ) ^ (-w)) =
          S M * ((M + 2 : ℕ) : ℂ) ^ (-w) + ∑ n ∈ Finset.range (M + 1), term n w := by
      intro M
      induction M with
      | zero => simp [S, term]
      | succ M ih =>
        have hSsucc : S (M + 1) = S M + χ ((M + 2 : ℕ) : ZMod D) := by
          dsimp [S]; rw [Finset.sum_range_succ]
        rw [Finset.sum_range_succ (n := M + 1), ih, Finset.sum_range_succ (n := M + 1)]
        dsimp only [term]
        rw [hSsucc]
        ring
    have hLS : LSeriesSummable (fun n => χ (n : ZMod D)) w := by
      have h1 : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) w := LSeriesSummable_one_iff.mpr hw
      refine h1.norm.of_norm_bounded fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div, norm_one]
        exact div_le_div_of_nonneg_right (char_norm_le_one χ _) (norm_nonneg _)
    have hlim_L : Tendsto (fun M : ℕ =>
        ∑ n ∈ Finset.range (M + 1), χ ((n + 1 : ℕ) : ZMod D) * ((n + 1 : ℕ) : ℂ) ^ (-w))
        atTop (𝓝 (LSeries (fun n => χ (n : ZMod D)) w)) := by
      have h0 : HasSum (fun n : ℕ => LSeries.term (fun m => χ (m : ZMod D)) w n)
          (LSeries (fun n => χ (n : ZMod D)) w) := hLS.hasSum
      have hshift : HasSum (fun n : ℕ => χ ((n + 1 : ℕ) : ZMod D) * ((n + 1 : ℕ) : ℂ) ^ (-w))
          (LSeries (fun n => χ (n : ZMod D)) w) := by
        have h1 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => LSeries.term (fun m => χ (m : ZMod D)) w n)).mpr h0
        simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero] at h1
        exact h1.congr_fun fun n => by
          rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, Complex.cpow_neg]
      exact (hshift.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hlim_rem : Tendsto (fun M : ℕ => S M * ((M + 2 : ℕ) : ℂ) ^ (-w)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun M : ℕ => (D : ℝ) * ((M + 2 : ℕ) : ℝ) ^ (-w.re)) ?_ ?_
      · filter_upwards with M
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _), neg_re]
        exact mul_le_mul_of_nonneg_right (hS_le M) (Real.rpow_nonneg (by positivity) _)
      · have h0 : Tendsto (fun x : ℝ => x ^ (-w.re)) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by linarith : 0 < w.re)
        have h1 : Tendsto (fun M : ℕ => ((M + 2 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
        simpa using (h0.comp h1).const_mul (D : ℝ)
    have hterm_sum : Summable (fun n : ℕ => term n w) := by
      have hbd : ∀ n : ℕ, ‖term n w‖ ≤ (D : ℝ) * ‖((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)‖ :=
        fun n => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hS_le n) (norm_nonneg _)
      have h1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-w.re)) := by
        have h0 := Real.summable_nat_rpow_inv.mpr hw
        exact ((summable_nat_add_iff 1).mpr h0).congr fun n => by
          rw [Real.rpow_neg (by positivity)]
      have h2 : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ (-w.re)) :=
        (summable_nat_add_iff 1 (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-w.re))).mpr h1
      refine ((h1.add h2).mul_left (D : ℝ)).of_norm_bounded fun n => ?_
      refine (hbd n).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D))
      calc ‖((n + 1 : ℕ) : ℂ) ^ (-w) - ((n + 2 : ℕ) : ℂ) ^ (-w)‖
          ≤ ‖((n + 1 : ℕ) : ℂ) ^ (-w)‖ + ‖((n + 2 : ℕ) : ℂ) ^ (-w)‖ := norm_sub_le _ _
        _ = ((n + 1 : ℕ) : ℝ) ^ (-w.re) + ((n + 2 : ℕ) : ℝ) ^ (-w.re) := by
            rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _),
              Complex.norm_natCast_cpow_of_pos (Nat.succ_pos _), neg_re]
    have hlim_G : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), term n w) atTop (𝓝 (G w)) :=
      (hterm_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hlim_rhs : Tendsto (fun M : ℕ =>
        S M * ((M + 2 : ℕ) : ℂ) ^ (-w) + ∑ n ∈ Finset.range (M + 1), term n w) atTop (𝓝 (G w)) := by
      simpa using hlim_rem.add hlim_G
    have hlim_L' := hlim_L.congr hparts
    exact tendsto_nhds_unique hlim_rhs hlim_L'
  -- Identity theorem on ball 2 (11/8)
  have hEq_ball : Set.EqOn G χ.LFunction (ball (2 : ℂ) (11 / 8)) := by
    have hEv : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
      Complex.continuous_re.continuousAt.eventually
        (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re))
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hG_diff.analyticOnNhd isOpen_ball)
      ((DirichletCharacter.differentiable_LFunction hne).differentiableOn.analyticOnNhd isOpen_ball)
      (convex_ball (2 : ℂ) (11 / 8)).isPreconnected (z₀ := 2) (mem_ball_self (by norm_num)) ?_
    filter_upwards [hEv] with z hz
    exact hG_eq_re z hz
  -- Conclude ‖χ.LFunction w‖ = ‖G w‖ ≤ 16 * D on ball 2 (11/8)
  intro w hw
  rw [← hEq_ball hw]
  have hsum_norm : Summable (fun n : ℕ => ‖term n w‖) :=
    (hsum13.mul_left (4 * (D : ℝ))).of_nonneg_of_le (fun _ => norm_nonneg _) (hterm_le w hw)
  calc ‖G w‖ ≤ ∑' n : ℕ, ‖term n w‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (4 * (D : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ)) :=
        hsum_norm.tsum_le_tsum (hterm_le w hw) (hsum13.mul_left _)
    _ = (4 * (D : ℝ)) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(13 / 8 : ℝ)) := tsum_mul_left
    _ ≤ (4 * (D : ℝ)) * (1 + 1 / (5 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum13_le (by positivity)
    _ ≤ 16 * (D : ℝ) := by
        have hDnn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
        nlinarith

/-! ### Part 3: Explicit log L-series bound on `1 + η ≤ w.re` -/

private lemma riemannZeta_real_bound {η : ℝ} (hη : 0 < η) :
    ‖riemannZeta ((1 + η : ℝ) : ℂ)‖ ≤ 1 + 1 / η := by
  have hs : 1 < (((1 + η : ℝ) : ℂ)).re := by simp; linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  obtain ⟨hsum, hle⟩ := real_rpow_sum_le hη
  have hterm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ ((1 + η : ℝ) : ℂ)‖ =
      ((n + 1 : ℕ) : ℝ) ^ (-(1 + η)) := by
    intro n
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
      norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.ofReal_re,
      one_div, ← Real.rpow_neg (by positivity)]
  have hsum_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ ((1 + η : ℝ) : ℂ)‖) :=
    hsum.congr fun n => (hterm n).symm
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ ((1 + η : ℝ) : ℂ)‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ ((1 + η : ℝ) : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + η)) := tsum_congr hterm
    _ ≤ 1 + 1 / η := hle

private lemma log_LSeries_bound {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)
    {η : ℝ} (hη : 0 < η) :
    let F : ℂ → ℂ := fun w =>
      LSeries (fun n => χ (n : ZMod D) * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) w
    Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n / Real.log n) * (n : ℝ) ^ (-(1 + η))) ∧
    (∀ w : ℂ, 1 + η ≤ w.re → ‖F w‖ ≤ Real.log (1 + 1 / η)) := by
  intro F
  let σ : ℂ := ((1 + η : ℝ) : ℂ)
  have hσ : 1 < σ.re := by simp [σ]; linarith
  -- Compare with χ₁ = 1 mod 1 (whose LSeries is riemannZeta)
  have hsum1 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
      (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) σ := by
    have hzeta := LSeriesSummable_one_iff.mpr hσ
    refine hzeta.norm.of_norm_bounded fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_div, norm_div, norm_one]
      rw [← norm_div]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      have hle1 : ArithmeticFunction.vonMangoldt n / Real.log n ≤ 1 := by
        by_cases h1 : n ≤ 1
        · interval_cases n <;> simp
        · have hpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
          rw [div_le_one hpos]
          exact ArithmeticFunction.vonMangoldt_le_log
      have h1n : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
        MulChar.one_apply (isUnit_of_subsingleton _)
      rw [h1n, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))]
      exact hle1
  -- Wait: LSeries.term for n=0 is 0, for n≥1 is (Λ(n)/log n) * n^(-σ)
  have hterm1_eq : ∀ n : ℕ,
      (LSeries.term (fun m => (1 : DirichletCharacter ℂ 1) (m : ZMod 1) *
        (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) σ n).re =
      (ArithmeticFunction.vonMangoldt n / Real.log n) * (n : ℝ) ^ (-(1 + η)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have h1n : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
        MulChar.one_apply (isUnit_of_subsingleton _)
      rw [LSeries.term_of_ne_zero hn, h1n, one_mul]
      have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcast : ((ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) / (n : ℂ) ^ σ =
          (((ArithmeticFunction.vonMangoldt n / Real.log n) * (n : ℝ) ^ (-(1 + η)) : ℝ) : ℂ) := by
        rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_div, ← Complex.cpow_neg,
          show -σ = ((-(1 + η) : ℝ) : ℂ) by simp [σ], Complex.ofReal_cpow hpos.le, Complex.ofReal_natCast]
      rw [hcast, Complex.ofReal_re]
  have hsumR : Summable (fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n / Real.log n) * (n : ℝ) ^ (-(1 + η))) := by
    have := Complex.reCLM.summable hsum1
    exact this.congr hterm1_eq
  have hsumR_eq : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.log n) * (n : ℝ) ^ (-(1 + η))) =
      Real.log ‖riemannZeta σ‖ := by
    have hmap := (Complex.reCLM.map_tsum hsum1).symm
    change (∑' n : ℕ, (LSeries.term (fun m => (1 : DirichletCharacter ℂ 1) (m : ZMod 1) *
        (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) σ n).re) =
      (LSeries (fun m => (1 : DirichletCharacter ℂ 1) (m : ZMod 1) *
        (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) σ).re at hmap
    simp_rw [hterm1_eq] at hmap
    rw [hmap]
    have hexp := DirichletCharacter.LSeries_eq_exp_LSeries (1 : DirichletCharacter ℂ 1) hσ
    have hzeta : LSeries (fun n => (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) σ = riemannZeta σ := by
      rw [← DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hσ,
        DirichletCharacter.LFunction_modOne_eq]
    rw [hzeta] at hexp
    rw [← hexp, Complex.norm_exp, Real.log_exp]
  refine ⟨hsumR, fun w hw => ?_⟩
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (fun m => χ (m : ZMod D) * (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) w n‖ ≤
      (ArithmeticFunction.vonMangoldt n / Real.log n) * (n : ℝ) ^ (-(1 + η)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have h1le : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      rw [LSeries.term_of_ne_zero hn, norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Real.norm_of_nonneg (Real.log_nonneg h1le),
        Complex.norm_natCast_cpow_of_pos hpos, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
      have h1 : ‖χ (n : ZMod D)‖ * ArithmeticFunction.vonMangoldt n / Real.log n ≤
          ArithmeticFunction.vonMangoldt n / Real.log n := by
        apply div_le_div_of_nonneg_right _ (Real.log_nonneg h1le)
        calc ‖χ (n : ZMod D)‖ * ArithmeticFunction.vonMangoldt n
            ≤ 1 * ArithmeticFunction.vonMangoldt n :=
              mul_le_mul_of_nonneg_right (char_norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg
          _ = ArithmeticFunction.vonMangoldt n := one_mul _
      have h2 : (n : ℝ) ^ (-w.re) ≤ (n : ℝ) ^ (-(1 + η)) :=
        Real.rpow_le_rpow_of_exponent_le h1le (by linarith)
      exact mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg h1le))
  have hsum_n : Summable (fun n : ℕ =>
      ‖LSeries.term (fun m => χ (m : ZMod D) * (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) w n‖) :=
    hsumR.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  have hz_pos : 0 < ‖riemannZeta σ‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re hσ)
  calc ‖F w‖ ≤ ∑' n : ℕ, ‖LSeries.term _ w n‖ := norm_tsum_le_tsum_norm hsum_n
    _ ≤ ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n / Real.log n) * (n : ℝ) ^ (-(1 + η)) :=
        hsum_n.tsum_le_tsum hterm_le hsumR
    _ = Real.log ‖riemannZeta σ‖ := hsumR_eq
    _ ≤ Real.log (1 + 1 / η) := Real.log_le_log hz_pos (riemannZeta_real_bound hη)

/-! ### Part 4: Main theorem (`mo-434583` from GRH) -/

theorem zhang_of_grh
    (hGRH : ∀ (N : ℕ) [NeZero N], ∀ χ : DirichletCharacter ℂ N, ∀ s : ℂ,
      χ.LFunction s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
      ∀ (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D), 3 ≤ D → χ.IsPrimitive →
        (∀ n : ℤ, (χ n).im = 0) →
        c1 * (Real.log D) ^ (-2022 : ℤ) <
          (DirichletCharacter.LFunction χ 1).re ∧
        ∀ σ : ℝ, 1 - c2 * (Real.log D) ^ (-2024 : ℤ) < σ →
          DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0 := by
  let c1 : ℝ := 1 / (4 * Real.exp 5 * (600 : ℝ) ^ 3)
  let c2 : ℝ := 1 / 4
  refine ⟨c1, c2, by dsimp [c1]; positivity, by dsimp [c2]; norm_num, ?_⟩
  intro D _ χ hD3 hprim hreal
  have hne : χ ≠ 1 := by
    intro h1; subst h1
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hprim
    omega
  have hlogD_gt1 : (1 : ℝ) < Real.log D := by
    have he3 : Real.exp 1 < (D : ℝ) := by
      have : (3 : ℝ) ≤ D := by exact_mod_cast hD3
      linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at this
  have hlogD_pos : 0 < Real.log D := by linarith
  -- Second conjunct: zero-free region σ > 1 - (1/4) (log D)^(-2024)
  have hzero_free : ∀ σ : ℝ, 1 - c2 * (Real.log D) ^ (-2024 : ℤ) < σ →
      χ.LFunction (σ : ℂ) ≠ 0 := by
    intro σ hσ
    have hpow_le : (Real.log D) ^ (-2024 : ℤ) ≤ 1 := by
      rw [zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hlogD_gt1.le)
    have hσ_gt : (1 / 2 : ℝ) < σ := by
      dsimp [c2] at hσ; linarith
    by_cases h1 : σ < 1
    · intro hz
      have hre := hGRH D χ (σ : ℂ) hz (by simp; linarith) (by simp; exact h1)
      simp at hre
      linarith
    · push Not at h1
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) (by simp; exact h1)
  refine ⟨?_, hzero_free⟩
  -- First conjunct: lower bound on (χ.LFunction 1).re
  -- Step 1: Nonvanishing on ball 2 (11/8)
  have hnz_ball : ∀ w ∈ ball (2 : ℂ) (11 / 8), χ.LFunction w ≠ 0 := by
    intro w hw
    have hd : ‖w - 2‖ < 11 / 8 := by simpa [dist_eq_norm] using mem_ball.mp hw
    have hre := (abs_re_le_norm (w - 2)).trans_lt hd
    rw [sub_re, re_ofNat] at hre
    have hw_gt : (5 / 8 : ℝ) < w.re := by linarith [(abs_lt.mp hre).1]
    by_cases h1 : w.re < 1
    · intro hz
      have hhalf := hGRH D χ w hz (by linarith) h1
      linarith
    · push Not at h1
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) h1
  -- Step 2: Construct holomorphic log L on ball 2 (11/8) with L 2 = 0
  obtain ⟨L, hL0, hL_diff, hL_exp⟩ := exists_log_on_ball (by norm_num : (0 : ℝ) < 11 / 8)
    (DirichletCharacter.differentiable_LFunction hne).differentiableOn hnz_ball
  let F : ℂ → ℂ := fun w =>
    LSeries (fun n => χ (n : ZMod D) * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) w
  -- Step 3: ‖F 2‖ ≤ Real.log 2 and ‖χ.LFunction 2‖ ≥ 1/2
  have hF2_le : ‖F 2‖ ≤ Real.log 2 := by
    have ⟨_, hbd⟩ := log_LSeries_bound χ (η := 1) zero_lt_one
    have h1 := hbd 2 (by norm_num)
    rw [show (1 + 1 / 1 : ℝ) = 2 by norm_num] at h1
    exact h1
  have hL2_ge : (1 / 2 : ℝ) ≤ ‖χ.LFunction 2‖ := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num : 1 < (2 : ℂ).re),
      ← DirichletCharacter.LSeries_eq_exp_LSeries χ (by norm_num : 1 < (2 : ℂ).re),
      Complex.norm_exp]
    have hre : -(Real.log 2) ≤ (F 2).re := by
      have := (abs_re_le_norm (F 2)).trans hF2_le
      linarith [(abs_le.mp this).1]
    calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      _ ≤ Real.exp (F 2).re := Real.exp_le_exp.mpr hre
  -- Step 4: Outer bound ‖L w‖ ≤ 100 * Real.log D on closedBall 2 (5/4) via Borel-Carathéodory
  have hRe_L : ∀ w ∈ ball (2 : ℂ) (11 / 8), (L w).re ≤ 5 * Real.log D := by
    intro w hw
    have hre_eq : (L w).re = Real.log ‖χ.LFunction w / χ.LFunction 2‖ := by
      rw [← hL_exp w hw, Complex.norm_exp, Real.log_exp]
    have hnum := lfunction_bound_on_ball hne w hw
    have hdiv_le : ‖χ.LFunction w / χ.LFunction 2‖ ≤ 32 * (D : ℝ) := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      have hDnn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      nlinarith
    have hD5 : 32 * (D : ℝ) ≤ (D : ℝ) ^ 5 := by
      have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD3
      have h81 : (32 : ℝ) ≤ (D : ℝ) ^ 4 := by
        calc (32 : ℝ) ≤ 3 ^ 4 := by norm_num
          _ ≤ (D : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) h3 4
      calc 32 * (D : ℝ) ≤ (D : ℝ) ^ 4 * (D : ℝ) := mul_le_mul_of_nonneg_right h81 (by linarith)
        _ = (D : ℝ) ^ 5 := by ring
    have hpos_ratio : 0 < ‖χ.LFunction w / χ.LFunction 2‖ :=
      norm_pos_iff.mpr (div_ne_zero (hnz_ball w hw) (hnz_ball 2 (mem_ball_self (by norm_num))))
    rw [hre_eq]
    calc Real.log ‖χ.LFunction w / χ.LFunction 2‖
        ≤ Real.log ((D : ℝ) ^ 5) := Real.log_le_log hpos_ratio (hdiv_le.trans hD5)
      _ = 5 * Real.log D := by rw [Real.log_pow]; norm_num
  have hM3 : ∀ w ∈ closedBall (2 : ℂ) (5 / 4), ‖L w‖ ≤ 100 * Real.log D := by
    intro w hw
    have hwc : ‖w - 2‖ ≤ 5 / 4 := by simpa [dist_eq_norm] using mem_closedBall.mp hw
    have hw_ball : w - 2 ∈ ball (0 : ℂ) (11 / 8) := by
      rw [mem_ball, dist_zero_right]; linarith
    let g : ℂ → ℂ := fun z => L (2 + z)
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) (11 / 8)) := by
      refine hL_diff.comp (differentiableOn_const 2 |>.fun_add differentiableOn_id) ?_
      intro z hz; simpa [mem_ball, dist_eq_norm] using hz
    have hmaps : MapsTo g (ball (0 : ℂ) (11 / 8)) {z : ℂ | z.re ≤ 5 * Real.log D} := by
      intro z hz
      exact hRe_L (2 + z) (by simpa [mem_ball, dist_eq_norm] using hz)
    have hbc := Complex.borelCaratheodory_zero (by linarith : 0 < 5 * Real.log D)
      hg_diff hmaps (by norm_num : (0 : ℝ) < 11 / 8) hw_ball (by simp [g, hL0])
    have hgw : g (w - 2) = L w := by simp [g]
    rw [hgw] at hbc
    have hfrac : ‖w - 2‖ / (11 / 8 - ‖w - 2‖) ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hstep : 2 * (5 * Real.log D) * ‖w - 2‖ / (11 / 8 - ‖w - 2‖) ≤ 100 * Real.log D := by
      have : 2 * (5 * Real.log D) * ‖w - 2‖ / (11 / 8 - ‖w - 2‖) =
          (10 * Real.log D) * (‖w - 2‖ / (11 / 8 - ‖w - 2‖)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hfrac (by positivity) |>.trans (by linarith)
    exact hbc.trans hstep
  -- Step 5: Inner bound ‖L w‖ ≤ 1 * Real.log (1 / η) + Real.log 4 on closedBall 2 (1 - η)
  have hInner : ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      ∀ w ∈ closedBall (2 : ℂ) (1 - η), ‖L w‖ ≤ 1 * Real.log (1 / η) + Real.log 4 := by
    intro η hη_pos hη_le
    have hη_re : ∀ w ∈ closedBall (2 : ℂ) (1 - η), 1 + η ≤ w.re := by
      intro w hw
      have hwc : ‖w - 2‖ ≤ 1 - η := by simpa [dist_eq_norm] using mem_closedBall.mp hw
      have hre := abs_le.mp ((abs_re_le_norm (w - 2)).trans hwc)
      rw [sub_re, re_ofNat] at hre; linarith
    obtain ⟨hsumR, hF_le⟩ := log_LSeries_bound χ hη_pos
    have hF_cont : ContinuousOn F (closedBall (2 : ℂ) (1 - η)) := by
      have hterm_cont : ∀ n : ℕ, ContinuousOn (fun w : ℂ =>
          LSeries.term (fun m => χ (m : ZMod D) * (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) w n)
          (closedBall (2 : ℂ) (1 - η)) := by
        intro n
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term]; exact continuousOn_const
        · refine Continuous.continuousOn ?_
          have hfn : (fun w : ℂ => LSeries.term (fun m => χ (m : ZMod D) *
              (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) w n) =
            (fun w : ℂ => (χ (n : ZMod D) * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) *
              (n : ℂ) ^ (-w)) := funext fun w => by
            rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_neg]
          rw [hfn]
          exact continuous_const.mul (Differentiable.const_cpow differentiable_neg
            (Or.inl (by exact_mod_cast hn))).continuous
      have hterm_bd : ∀ n : ℕ, ∀ w ∈ closedBall (2 : ℂ) (1 - η),
          ‖LSeries.term (fun m => χ (m : ZMod D) * (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) w n‖ ≤
          (ArithmeticFunction.vonMangoldt n / Real.log n) * (n : ℝ) ^ (-(1 + η)) := by
        intro n w hw
        by_cases hn : n = 0
        · subst hn; simp [LSeries.term]
        · have hpos : 0 < n := Nat.pos_of_ne_zero hn
          have h1le : (1 : ℝ) ≤ n := by exact_mod_cast hpos
          rw [LSeries.term_of_ne_zero hn, norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Real.norm_of_nonneg (Real.log_nonneg h1le),
            Complex.norm_natCast_cpow_of_pos hpos, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
          have h1 : ‖χ (n : ZMod D)‖ * ArithmeticFunction.vonMangoldt n / Real.log n ≤
              ArithmeticFunction.vonMangoldt n / Real.log n :=
            div_le_div_of_nonneg_right
              ((mul_le_mul_of_nonneg_right (char_norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans
                (by rw [one_mul])) (Real.log_nonneg h1le)
          exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le h1le (by linarith [hη_re w hw]))
            (Real.rpow_nonneg (by positivity) _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_nonneg h1le))
      exact continuousOn_tsum hterm_cont hsumR hterm_bd
    have hL_eq_F : ∀ w ∈ closedBall (2 : ℂ) (1 - η), L w = F w - F 2 := by
      have hint : ∀ w ∈ closedBall (2 : ℂ) (1 - η),
          ∃ m : ℤ, L w - (F w - F 2) = m * (2 * Real.pi * I) := by
        intro w hw
        have hw_ball : w ∈ ball (2 : ℂ) (11 / 8) := closedBall_subset_ball (by linarith) hw
        have hre_w : 1 < w.re := by linarith [hη_re w hw]
        have hexp : cexp (L w - (F w - F 2)) = 1 := by
          rw [Complex.exp_sub, Complex.exp_sub, hL_exp w hw_ball,
            DirichletCharacter.LFunction_eq_LSeries χ hre_w,
            DirichletCharacter.LFunction_eq_LSeries χ (by norm_num : 1 < (2 : ℂ).re),
            ← DirichletCharacter.LSeries_eq_exp_LSeries χ hre_w,
            ← DirichletCharacter.LSeries_eq_exp_LSeries χ (by norm_num : 1 < (2 : ℂ).re)]
          exact div_self (div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
        exact Complex.exp_eq_one_iff.mp hexp
      let φ : ℂ → ℝ := fun w => ((L w - (F w - F 2)) / (2 * Real.pi * I)).re
      have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hφ_cont : ContinuousOn φ (closedBall (2 : ℂ) (1 - η)) :=
        Complex.continuous_re.comp_continuousOn
          (((hL_diff.mono (closedBall_subset_ball (by linarith))).continuousOn.sub
            (hF_cont.sub continuousOn_const)).div_const _)
      have hφ_int : ∀ w ∈ closedBall (2 : ℂ) (1 - η), ∃ m : ℤ, φ w = m := fun w hw => by
        obtain ⟨m, hm⟩ := hint w hw
        exact ⟨m, by dsimp [φ]; rw [hm, mul_div_cancel_right₀ _ h2pi_ne]; simp⟩
      have hφ_zero := int_valued_continuous_const_ball (by linarith : 0 < 1 - η)
        hφ_cont hφ_int (by simp [φ, hL0])
      intro w hw
      obtain ⟨m, hm⟩ := hint w hw
      have hm0 : (m : ℝ) = 0 := by
        have h1 := hφ_zero w hw
        dsimp [φ] at h1
        rw [hm, mul_div_cancel_right₀ _ h2pi_ne] at h1
        simpa using h1
      have hm0' : m = 0 := by exact_mod_cast hm0
      rw [hm0', Int.cast_zero, zero_mul] at hm
      exact sub_eq_zero.mp hm
    intro w hw
    rw [hL_eq_F w hw]
    have hlog_step : Real.log (1 + 1 / η) + Real.log 2 ≤ Real.log (1 / η) + Real.log 4 := by
      have h1 : 1 + 1 / η ≤ 2 * (1 / η) := by
        have : (1 : ℝ) ≤ 1 / η := (one_le_div hη_pos).mpr (by linarith)
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul (by norm_num) (by positivity)] at h2
      have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    calc ‖F w - F 2‖ ≤ ‖F w‖ + ‖F 2‖ := norm_sub_le _ _
      _ ≤ Real.log (1 + 1 / η) + Real.log 2 := add_le_add (hF_le w (hη_re w hw)) hF2_le
      _ ≤ 1 * Real.log (1 / η) + Real.log 4 := by rw [one_mul]; exact hlog_step
  -- Step 6: Apply AnnulusLogBound at c = 2!
  have hann := annulus_log_bound hL_diff hM3 zero_le_one (Real.log_nonneg (by norm_num)) hInner
  rw [show (2 : ℂ) - 1 = 1 by norm_num] at hann
  let k : ℕ := ⌈Real.log (max (100 * Real.log D) 1) / Real.log (5 / 4)⌉₊ + 4
  have h3log4 : 3 * Real.log 4 ≤ 5 := by
    have he25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    have h64 : (4 : ℝ) ^ 3 ≤ Real.exp 5 := by
      calc (4 : ℝ) ^ 3 = 64 := by norm_num
        _ ≤ (5 / 2 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he25 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog := Real.log_le_log (by norm_num) h64
    rw [Real.log_pow, Real.log_exp] at hlog
    simpa using hlog
  have hexp1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hL1_le : ‖L 1‖ ≤ 3 * Real.log ((k : ℝ) + 1) + 5 := by
    have hlogk_nn : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    have h1 : max 1 (Real.exp 1 * (1 * Real.log ((k : ℝ) + 1) + Real.log 4)) ≤
        3 * Real.log ((k : ℝ) + 1) + 5 := by
      apply max_le
      · linarith
      · rw [one_mul]
        have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith
    exact hann.trans h1
  -- Bound (k + 1) ≤ 600 * Real.log D
  have hk_le : (k : ℝ) + 1 ≤ 600 * Real.log D := by
    have hlog54_ge : (1 / 5 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
      have h1 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
        have h2 := Real.exp_bound (x := (1 / 5 : ℝ)) (n := 2) (by norm_num) (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial] at h2
        linarith [(abs_le.mp h2).2]
      have hlog := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at hlog
    have hmax_eq : max (100 * Real.log D) 1 = 100 * Real.log D :=
      max_eq_left (by linarith)
    have hlogM_le : Real.log (max (100 * Real.log D) 1) ≤ 100 * Real.log D := by
      rw [hmax_eq]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 100 * Real.log D)]
    have hdiv_le : Real.log (max (100 * Real.log D) 1) / Real.log (5 / 4) ≤ 500 * Real.log D := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hceil_le : (⌈Real.log (max (100 * Real.log D) 1) / Real.log (5 / 4)⌉₊ : ℝ) ≤
        Real.log (max (100 * Real.log D) 1) / Real.log (5 / 4) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (le_max_right _ _)) (by linarith))).le
    have hk_eq : (k : ℝ) + 1 = (⌈Real.log (max (100 * Real.log D) 1) / Real.log (5 / 4)⌉₊ : ℝ) + 5 := by
      dsimp [k]; push_cast; ring
    rw [hk_eq]; linarith
  -- Lower bound ‖χ.LFunction 1‖ > c1 * (Real.log D)^(-2022)
  have hnorm_L1_gt : c1 * (Real.log D) ^ (-2022 : ℤ) < ‖χ.LFunction 1‖ := by
    have h1_ball : (1 : ℂ) ∈ ball (2 : ℂ) (11 / 8) := by
      rw [mem_ball, dist_eq_norm]; norm_num
    have hmul : χ.LFunction 1 = χ.LFunction 2 * cexp (L 1) := by
      rw [hL_exp 1 h1_ball, mul_div_cancel₀ _ (hnz_ball 2 (mem_ball_self (by norm_num)))]
    have hRe_ge : -(3 * Real.log ((k : ℝ) + 1) + 5) ≤ (L 1).re := by
      have := (abs_re_le_norm (L 1)).trans hL1_le
      linarith [(abs_le.mp this).1]
    have hnorm_ge : 1 / (2 * Real.exp 5 * ((k : ℝ) + 1) ^ 3) ≤ ‖χ.LFunction 1‖ := by
      rw [hmul, norm_mul, Complex.norm_exp]
      have hexp_eq : Real.exp (-(3 * Real.log ((k : ℝ) + 1) + 5)) =
          1 / (Real.exp 5 * ((k : ℝ) + 1) ^ 3) := by
        rw [Real.exp_neg, Real.exp_add, show (3 : ℝ) * Real.log ((k : ℝ) + 1) =
          ((3 : ℕ) : ℝ) * Real.log ((k : ℝ) + 1) by norm_num, ← Real.log_pow,
          Real.exp_log (pow_pos (by positivity) 3), mul_comm, one_div]
      calc 1 / (2 * Real.exp 5 * ((k : ℝ) + 1) ^ 3)
          = (1 / 2) * (1 / (Real.exp 5 * ((k : ℝ) + 1) ^ 3)) := by field_simp
        _ = (1 / 2) * Real.exp (-(3 * Real.log ((k : ℝ) + 1) + 5)) := by rw [hexp_eq]
        _ ≤ ‖χ.LFunction 2‖ * Real.exp (L 1).re :=
            mul_le_mul hL2_ge (Real.exp_le_exp.mpr hRe_ge) (Real.exp_pos _).le (norm_nonneg _)
    have hpow_le : ((k : ℝ) + 1) ^ 3 ≤ (600 : ℝ) ^ 3 * (Real.log D) ^ 2022 := by
      have h3_le : (Real.log D) ^ 3 ≤ (Real.log D) ^ 2022 :=
        pow_le_pow_right₀ hlogD_gt1.le (by norm_num)
      calc ((k : ℝ) + 1) ^ 3 ≤ (600 * Real.log D) ^ 3 := pow_le_pow_left₀ (by positivity) hk_le 3
        _ = (600 : ℝ) ^ 3 * (Real.log D) ^ 3 := mul_pow _ _ _
        _ ≤ (600 : ℝ) ^ 3 * (Real.log D) ^ 2022 := mul_le_mul_of_nonneg_left h3_le (by positivity)
    have hstrict : c1 * (Real.log D) ^ (-2022 : ℤ) < 1 / (2 * Real.exp 5 * ((k : ℝ) + 1) ^ 3) := by
      rw [zpow_neg, show (Real.log D) ^ (2022 : ℤ) = (Real.log D) ^ (2022 : ℕ) by rfl, inv_eq_one_div]
      dsimp [c1]
      rw [div_mul_div_comm, one_mul, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpos5 : 0 < Real.exp 5 := Real.exp_pos 5
      have hpos_rhs : 0 < (600 : ℝ) ^ 3 * (Real.log D) ^ 2022 := by positivity
      nlinarith
    exact hstrict.trans_le hnorm_ge
  -- Step 7: Show (χ.LFunction 1).re = ‖χ.LFunction 1‖ using real-valuedness of χ
  have hL1_im : (χ.LFunction 1).im = 0 ∧ 0 ≤ (χ.LFunction 1).re := by
    have hreal_gt : ∀ σ : ℝ, 1 < σ →
        (χ.LFunction (σ : ℂ)).im = 0 ∧ 0 ≤ (χ.LFunction (σ : ℂ)).re := by
      intro σ hσ
      have hre : 1 < ((σ : ℂ)).re := by simpa using hσ
      rw [DirichletCharacter.LFunction_eq_LSeries χ hre,
        ← DirichletCharacter.LSeries_eq_exp_LSeries χ hre]
      have hFim : (F (σ : ℂ)).im = 0 := by
        have hsum_F : Summable (fun n : ℕ =>
            LSeries.term (fun m => χ (m : ZMod D) * (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) (σ : ℂ) n) := by
          obtain ⟨hsumR, _⟩ := log_LSeries_bound χ (η := σ - 1) (by linarith)
          refine hsumR.of_norm_bounded fun n => ?_
          by_cases hn : n = 0
          · subst hn; simp [LSeries.term]
          · have hpos : 0 < n := Nat.pos_of_ne_zero hn
            have h1le : (1 : ℝ) ≤ n := by exact_mod_cast hpos
            rw [LSeries.term_of_ne_zero hn, norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              Real.norm_of_nonneg (Real.log_nonneg h1le),
              Complex.norm_natCast_cpow_of_pos hpos, Complex.ofReal_re, div_eq_mul_inv,
              ← Real.rpow_neg (by positivity), show (1 + (σ - 1) : ℝ) = σ by ring]
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
            apply div_le_div_of_nonneg_right _ (Real.log_nonneg h1le)
            calc ‖χ (n : ZMod D)‖ * ArithmeticFunction.vonMangoldt n
                ≤ 1 * ArithmeticFunction.vonMangoldt n :=
                  mul_le_mul_of_nonneg_right (char_norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg
              _ = ArithmeticFunction.vonMangoldt n := one_mul _
        have hmap := (Complex.imCLM.map_tsum hsum_F).symm
        change (∑' n : ℕ, (LSeries.term (fun m => χ (m : ZMod D) *
            (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) (σ : ℂ) n).im) =
          (F (σ : ℂ)).im at hmap
        rw [← hmap]
        have hall0 : (fun n : ℕ => (LSeries.term (fun m => χ (m : ZMod D) *
            (ArithmeticFunction.vonMangoldt m : ℂ) / (Real.log m : ℂ)) (σ : ℂ) n).im) = fun _ => 0 := by
          funext n
          by_cases hn : n = 0
          · subst hn; simp [LSeries.term]
          · rw [LSeries.term_of_ne_zero hn]
            have hχim : (χ ((n : ℕ) : ZMod D)).im = 0 := by simpa using hreal (n : ℤ)
            have hχeq : χ ((n : ℕ) : ZMod D) = ((χ ((n : ℕ) : ZMod D)).re : ℂ) := by
              apply Complex.ext <;> simp [hχim]
            have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
            rw [hχeq, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hpos.le,
              ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_im]
        rw [hall0, tsum_zero]
      rw [Complex.exp_im, Complex.exp_re, hFim, Real.sin_zero, Real.cos_zero, mul_zero, mul_one]
      exact ⟨rfl, (Real.exp_pos _).le⟩
    have hcont : Continuous (fun σ : ℝ => χ.LFunction (σ : ℂ)) :=
      (DirichletCharacter.differentiable_LFunction hne).continuous.comp Complex.continuous_ofReal
    have htend : Tendsto (fun n : ℕ => χ.LFunction (((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)))
        atTop (𝓝 (χ.LFunction 1)) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 := (hcont.tendsto 1).comp h1
      simpa only [Function.comp_def, Complex.ofReal_one] using h2
    have hgt1 : ∀ n : ℕ, 1 < (1 : ℝ) + 1 / ((n : ℝ) + 1) := fun n => by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have him0 : (χ.LFunction 1).im = 0 := by
      have ht_im : Tendsto (fun n : ℕ => (χ.LFunction (((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))).im)
          atTop (𝓝 (χ.LFunction 1).im) := (Complex.continuous_im.tendsto _).comp htend
      have hconst : (fun n : ℕ => (χ.LFunction (((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))).im) = fun _ => 0 :=
        funext fun n => (hreal_gt _ (hgt1 n)).1
      rw [hconst] at ht_im
      exact tendsto_nhds_unique ht_im tendsto_const_nhds
    have hre0 : 0 ≤ (χ.LFunction 1).re := by
      have ht_re : Tendsto (fun n : ℕ => (χ.LFunction (((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))).re)
          atTop (𝓝 (χ.LFunction 1).re) := (Complex.continuous_re.tendsto _).comp htend
      exact ge_of_tendsto' ht_re fun n => (hreal_gt _ (hgt1 n)).2
    exact ⟨him0, hre0⟩
  have hnorm_eq_re : ‖χ.LFunction 1‖ = (χ.LFunction 1).re := by
    have hEq : χ.LFunction 1 = ((χ.LFunction 1).re : ℂ) := by
      apply Complex.ext <;> simp [hL1_im.1]
    conv_lhs => rw [hEq]
    rw [Complex.norm_real, Real.norm_of_nonneg hL1_im.2]
  rwa [hnorm_eq_re] at hnorm_L1_gt

end MO434583Zhang

end
end

theorem OMA.solution : OMA.R_mo_434583_R1.H2 :=
  fun hERH => MO434583Zhang.zhang_of_grh (fun N _ χ s hz h0 h1 =>
    MO212093GRH.grh_of_erh hERH N χ s hz h0 h1)
