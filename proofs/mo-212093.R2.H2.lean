import OMAReductions.R_mo_212093_R2
import Mathlib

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

theorem OMA.solution : OMA.R_mo_212093_R2.H2 :=
  fun hERH N _ χ s hz h0 h1 => MO212093GRH.grh_of_erh hERH N χ s hz h0 h1
