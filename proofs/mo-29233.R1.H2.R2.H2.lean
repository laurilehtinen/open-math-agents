import OMAReductions.R_mo_29233_R1_H2_R2
import Mathlib
open scoped BigOperators Real
open Polynomial Finset Real
namespace MO29233H2
noncomputable def qPoch (s m : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range m, (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (j + 1)))
@[simp] lemma qPoch_zero (s : ℕ) : qPoch s 0 = 1 := by
  simp [qPoch]
lemma qPoch_succ (s m : ℕ) :
    qPoch s (m + 1) = qPoch s m * (1 - Polynomial.X ^ (s * (m + 1))) := by
  simp [qPoch, Finset.prod_range_succ]
noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n (k + 1) + Polynomial.X ^ (n - k) * qBinom n k
@[simp] lemma qBinom_zero_right (n : ℕ) : qBinom n 0 = 1 := by
  cases n <;> simp [qBinom]
@[simp] lemma qBinom_zero_succ (k : ℕ) : qBinom 0 (k + 1) = 0 := by
  simp [qBinom]
lemma qBinom_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → qBinom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have hlt : n < k := Nat.lt_of_succ_lt_succ h
    simp [qBinom, qBinom_eq_zero_of_lt hlt, qBinom_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]
@[simp] lemma qBinom_self (n : ℕ) : qBinom n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), ih]
lemma qBinom_mul_qPoch : ∀ (n k : ℕ), k ≤ n →
    qBinom n k * qPoch 1 k * qPoch 1 (n - k) = qPoch 1 n
  | n, 0, _ => by simp
  | 0, k + 1, h => absurd h (Nat.not_succ_le_zero k)
  | n + 1, k + 1, h => by
    by_cases hk : k = n
    · subst hk; simp
    · have hle : k + 1 ≤ n := by omega
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub1, qBinom, add_mul, add_mul]
      have hA : qBinom n (k + 1) * qPoch 1 (k + 1) * qPoch 1 (n - k) =
          qPoch 1 n * (1 - Polynomial.X ^ (n - k)) := by
        calc qBinom n (k + 1) * qPoch 1 (k + 1) * qPoch 1 (n - k)
            = (qBinom n (k + 1) * qPoch 1 (k + 1) * qPoch 1 (n - (k + 1))) *
              (1 - Polynomial.X ^ (n - k)) := by
                rw [hsub2, qPoch_succ 1 (n - (k + 1)), one_mul, ← hsub2]; ring
          _ = qPoch 1 n * (1 - Polynomial.X ^ (n - k)) := by
                rw [qBinom_mul_qPoch n (k + 1) hle]
      have hB : Polynomial.X ^ (n - k) * qBinom n k * qPoch 1 (k + 1) * qPoch 1 (n - k) =
          qPoch 1 n * (Polynomial.X ^ (n - k) * (1 - Polynomial.X ^ (k + 1))) := by
        calc Polynomial.X ^ (n - k) * qBinom n k * qPoch 1 (k + 1) * qPoch 1 (n - k)
            = (qBinom n k * qPoch 1 k * qPoch 1 (n - k)) *
              (Polynomial.X ^ (n - k) * (1 - Polynomial.X ^ (k + 1))) := by
                rw [qPoch_succ 1 k]; simp only [one_mul]; ring
          _ = qPoch 1 n * (Polynomial.X ^ (n - k) * (1 - Polynomial.X ^ (k + 1))) := by
                rw [qBinom_mul_qPoch n k (by omega)]
      rw [hA, hB, ← mul_add, qPoch_succ 1 n]
      congr 1
      have : n - k + (k + 1) = n + 1 := by omega
      simp only [one_mul]
      calc (1 - (Polynomial.X : Polynomial ℤ) ^ (n - k)) +
            Polynomial.X ^ (n - k) * (1 - Polynomial.X ^ (k + 1))
          = 1 - Polynomial.X ^ (n - k) * Polynomial.X ^ (k + 1) := by ring
        _ = 1 - Polynomial.X ^ (n + 1) := by rw [← pow_add, this]
noncomputable def qFC (j : ℕ) : Polynomial ℤ :=
  ((Polynomial.X - 1) * qBinom (3 * j + 1) j) /ₘ (Polynomial.X ^ (3 * j + 1) - 1)
private lemma aeval_cyclotomic_eq_zero_int {d : ℕ} (hd : 0 < d) :
    Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d)) (Polynomial.cyclotomic d ℤ) = 0 := by
  have hprim := Complex.isPrimitiveRoot_exp d hd.ne'
  have hroot := hprim.isRoot_cyclotomic hd
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  simpa [Polynomial.map_cyclotomic] using hroot
private lemma aeval_cyclotomic_eq_zero_rat {d : ℕ} (hd : 0 < d) :
    Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d)) (Polynomial.cyclotomic d ℚ) = 0 := by
  have hprim := Complex.isPrimitiveRoot_exp d hd.ne'
  have hroot := hprim.isRoot_cyclotomic hd
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  simpa [Polynomial.map_cyclotomic] using hroot
private lemma cyclotomic_dvd_qBinom_coprime {m k d : ℕ} (hm : 0 < m) (hkm : k ≤ m)
    (hd : d ∣ m) (hdk : ¬ d ∣ k) :
    Polynomial.cyclotomic d ℤ ∣ qBinom m k := by
  have hprod := qBinom_mul_qPoch m k hkm
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have hirr : Irreducible (Polynomial.cyclotomic d ℤ) :=
    Polynomial.cyclotomic.irreducible hd_pos
  have hdvd_Xpow : ∀ r, 0 < r → (Polynomial.cyclotomic d ℤ ∣ (Polynomial.X ^ r - 1 : Polynomial ℤ) ↔ d ∣ r) := by
    intro r _
    constructor
    · intro h
      by_contra hnd
      have hprim := Complex.isPrimitiveRoot_exp d hd_pos.ne'
      have heval : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d))
          (Polynomial.X ^ r - 1 : Polynomial ℤ) = 0 := by
        rcases h with ⟨q, hq⟩
        rw [hq, map_mul, aeval_cyclotomic_eq_zero_int hd_pos, zero_mul]
      simp only [map_sub, map_pow, map_one, Polynomial.aeval_X, sub_eq_zero] at heval
      exact hnd (hprim.dvd_of_pow_eq_one r heval)
    · intro h
      exact (Polynomial.cyclotomic.dvd_X_pow_sub_one d ℤ).trans (by
        rcases h with ⟨t, rfl⟩
        simpa [pow_mul] using sub_dvd_pow_sub_pow (Polynomial.X ^ d : Polynomial ℤ) 1 t)
  have hsqfree : ∀ r, 0 < r → ¬ (Polynomial.cyclotomic d ℤ) ^ 2 ∣ (Polynomial.X ^ r - 1 : Polynomial ℤ) := by
    intro r hr h
    have hq := map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) h
    have hq' : (Polynomial.cyclotomic d ℚ) ^ 2 ∣ (Polynomial.X ^ r - 1 : Polynomial ℚ) := by
      simpa [Polynomial.map_cyclotomic] using hq
    have hderiv : Polynomial.cyclotomic d ℚ ∣
        Polynomial.derivative (Polynomial.X ^ r - 1 : Polynomial ℚ) := by
      rcases hq' with ⟨p, hp⟩
      have hd1 := congr_arg Polynomial.derivative hp
      rw [Polynomial.derivative_mul, sq, Polynomial.derivative_mul] at hd1
      refine ⟨Polynomial.derivative (Polynomial.cyclotomic d ℚ) * p +
        Polynomial.derivative (Polynomial.cyclotomic d ℚ) * p +
        Polynomial.cyclotomic d ℚ * Polynomial.derivative p, ?_⟩
      rw [hd1]; ring
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
      Polynomial.derivative_X_pow] at hderiv
    have hev : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d))
        ((r : ℚ) • Polynomial.X ^ (r - 1) : Polynomial ℚ) = 0 := by
      rcases hderiv with ⟨p, hp⟩
      rw [show Polynomial.C (r : ℚ) * Polynomial.X ^ (r - 1) = (r : ℚ) • Polynomial.X ^ (r - 1)
        by simp [Polynomial.smul_eq_C_mul]] at hp
      rw [hp, map_mul, aeval_cyclotomic_eq_zero_rat hd_pos, zero_mul]
    rw [map_smul, map_pow, Polynomial.aeval_X, Algebra.smul_def, mul_eq_zero] at hev
    rcases hev with h1 | h2
    · have h1' : (algebraMap ℚ ℂ) (r : ℚ) = 0 := h1
      have h1'' : (r : ℂ) = 0 := by simpa using h1'
      exact hr.ne' (Nat.cast_eq_zero.mp h1'')
    · by_cases h1r : r - 1 = 0
      · simp [h1r] at h2
      · exact (Complex.exp_ne_zero _) (pow_eq_zero_iff h1r |>.mp h2)
  have hexact : ∀ n, ∃ q, qPoch 1 n = (Polynomial.cyclotomic d ℤ) ^ (n / d) * q ∧
      ¬ Polynomial.cyclotomic d ℤ ∣ q := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, by simp, ?_⟩
      intro h
      exact hirr.not_isUnit (isUnit_of_dvd_one h)
    | succ n ih =>
      rcases ih with ⟨q, hq, hnq⟩
      rw [qPoch_succ, hq]
      by_cases hdn : d ∣ n + 1
      · have hdiv : (n + 1) / d = n / d + 1 := by
          rcases hdn with ⟨t, ht⟩
          have htpos : 0 < t := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at ht)
          have htm : 1 ≤ t := htpos
          have hn : n = d * (t - 1) + (d - 1) := by
            have hmul := Nat.mul_sub_left_distrib d t 1
            rw [mul_one] at hmul
            have hdle : d ≤ d * t := Nat.le_mul_of_pos_right d htpos
            omega
          rw [ht, Nat.mul_div_cancel_left _ hd_pos, hn,
            Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
          omega
        rcases (hdvd_Xpow (n + 1) (Nat.succ_pos n)).mpr hdn with ⟨r, hr⟩
        refine ⟨q * (-r), ?_, ?_⟩
        · rw [hdiv, pow_succ]
          have : (1 - Polynomial.X ^ (1 * (n + 1)) : Polynomial ℤ) = -(Polynomial.X ^ (n + 1) - 1) := by
            simp only [one_mul]; ring
          rw [this, hr]; ring
        · intro hdvd
          have hprime := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
          rcases hprime.dvd_or_dvd hdvd with h1 | h2
          · exact hnq h1
          · have h2' : Polynomial.cyclotomic d ℤ ∣ r := by
              have := dvd_neg.mp h2; simpa using this
            exact hsqfree (n + 1) (Nat.succ_pos n) (by
              rw [hr, sq]; exact mul_dvd_mul_left _ h2')
      · have hdiv : (n + 1) / d = n / d := by
          have hmod : (n + 1) % d ≠ 0 := by
            intro hm0; exact hdn (Nat.dvd_of_mod_eq_zero hm0)
          have h1 := Nat.div_add_mod (n + 1) d
          have h2 := Nat.div_add_mod n d
          have h3 := Nat.mod_lt n hd_pos
          have h4 := Nat.mod_lt (n + 1) hd_pos
          have h5 : (n + 1) / d * d = n / d * d := by
            have hmod_le : n % d + 1 < d := by
              by_contra hge
              push Not at hge
              have : n % d + 1 = d := by omega
              have : (n + 1) % d = 0 := by
                have hd_gt1 : 1 < d := by
                  by_contra h1; push Not at h1
                  have hd1 : d = 1 := by omega
                  subst hd1; exact hmod (Nat.mod_one _)
                rw [Nat.add_mod, Nat.mod_eq_of_lt hd_gt1, this, Nat.mod_self]
              exact hmod this
            have hstep : (n + 1) / d = n / d := by
              have hdiv_add : n + 1 = d * (n / d) + (n % d + 1) := by omega
              rw [hdiv_add, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hmod_le, add_zero]
            rw [hstep]
          exact Nat.eq_of_mul_eq_mul_right hd_pos h5
        refine ⟨q * (1 - Polynomial.X ^ (n + 1)), ?_, ?_⟩
        · rw [hdiv]; simp only [one_mul]; ring
        · intro hdvd
          have hprime := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
          rcases hprime.dvd_or_dvd hdvd with h1 | h2
          · exact hnq h1
          · have h2' : Polynomial.cyclotomic d ℤ ∣ Polynomial.X ^ (n + 1) - 1 := by
              simpa [neg_sub] using dvd_neg.mpr h2
            exact hdn ((hdvd_Xpow (n + 1) (Nat.succ_pos n)).mp h2')
  rcases hexact m with ⟨qm, hqm, _⟩
  rcases hexact k with ⟨qk, hqk, hnqk⟩
  rcases hexact (m - k) with ⟨qmk, hqmk, hnqmk⟩
  have hdiv_sum : k / d + (m - k) / d + 1 = m / d := by
    rcases hd with ⟨t, ht⟩
    have hk_mod : 0 < k % d := Nat.pos_of_ne_zero (fun h => hdk (Nat.dvd_of_mod_eq_zero h))
    have hk_lt : k % d < d := Nat.mod_lt k hd_pos
    have h1 := Nat.div_add_mod k d
    have hkt : k / d < t := by
      have : d * (k / d) < d * t := by rw [← ht]; omega
      exact lt_of_mul_lt_mul_left this (Nat.zero_le d)
    have h2 : m - k = d * (t - k / d - 1) + (d - k % d) := by
      have hmul : d * (t - k / d - 1) = d * t - d * (k / d) - d := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one]
      have hlt1 : d ≤ d * t - d * (k / d) := by
        have := Nat.mul_le_mul_left d (show k / d + 1 ≤ t by omega)
        rw [Nat.mul_add, mul_one] at this; omega
      omega
    have h3 : (m - k) / d = t - k / d - 1 := by
      rw [h2, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega : d - k % d < d), add_zero]
    rw [h3, ht, Nat.mul_div_cancel_left _ hd_pos]
    omega
  rw [hqm, hqk, hqmk, ← hdiv_sum] at hprod
  have hcne : (Polynomial.cyclotomic d ℤ) ^ (k / d + (m - k) / d) ≠ 0 :=
    pow_ne_zero _ (Polynomial.cyclotomic_ne_zero d ℤ)
  have hcancel : qBinom m k * (qk * qmk) = Polynomial.cyclotomic d ℤ * qm := by
    apply mul_left_cancel₀ hcne
    calc (Polynomial.cyclotomic d ℤ) ^ (k / d + (m - k) / d) * (qBinom m k * (qk * qmk))
        = qBinom m k * ((Polynomial.cyclotomic d ℤ) ^ (k / d) * qk) *
          ((Polynomial.cyclotomic d ℤ) ^ ((m - k) / d) * qmk) := by rw [pow_add]; ring
      _ = (Polynomial.cyclotomic d ℤ) ^ (k / d + (m - k) / d + 1) * qm := hprod
      _ = (Polynomial.cyclotomic d ℤ) ^ (k / d + (m - k) / d) *
          (Polynomial.cyclotomic d ℤ * qm) := by rw [pow_succ]; ring
  have hdvd_lhs : Polynomial.cyclotomic d ℤ ∣ qBinom m k * (qk * qmk) := ⟨qm, hcancel⟩
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  rcases hprime.dvd_or_dvd hdvd_lhs with h1 | h2
  · exact h1
  · rcases hprime.dvd_or_dvd h2 with h2a | h2b
    · exact absurd h2a hnqk
    · exact absurd h2b hnqmk
lemma qFC_mul_eq (j : ℕ) :
    (1 - Polynomial.X ^ (3 * j + 1)) * qFC j = (1 - Polynomial.X) * qBinom (3 * j + 1) j := by
  set m := 3 * j + 1
  have hm : 0 < m := Nat.succ_pos _
  have hdvd : (1 - Polynomial.X ^ m : Polynomial ℤ) ∣
      (1 - Polynomial.X) * qBinom m j := by
    have hfact : Polynomial.X ^ m - 1 =
        (Polynomial.X - 1) * ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm ℤ]
      rw [← Finset.mul_prod_erase _ _ (Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩)]
      simp [Polynomial.cyclotomic_one]
    have hfact' : (1 - Polynomial.X ^ m : Polynomial ℤ) =
        (1 - Polynomial.X) * ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ := by
      calc (1 - Polynomial.X ^ m : Polynomial ℤ)
          = -(Polynomial.X ^ m - 1) := by ring
        _ = -((Polynomial.X - 1) * ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ) := by
              rw [hfact]
        _ = (1 - Polynomial.X) * ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ := by ring
    rw [hfact']
    refine mul_dvd_mul_left (1 - Polynomial.X) ?_
    have hndvd_cyc : ∀ d₁ d₂ : ℕ, 0 < d₁ → 0 < d₂ → d₁ ≠ d₂ →
        ¬ Polynomial.cyclotomic d₁ ℤ ∣ Polynomial.cyclotomic d₂ ℤ := by
      intro d₁ d₂ hd₁ hd₂ hne hdvd12
      have hprim1 := Complex.isPrimitiveRoot_exp d₁ hd₁.ne'
      have hprim2 := Complex.isPrimitiveRoot_exp d₂ hd₂.ne'
      have hirr1 := Polynomial.cyclotomic.irreducible hd₁
      have hirr2 := Polynomial.cyclotomic.irreducible hd₂
      rcases hdvd12 with ⟨q, hq⟩
      have hu : IsUnit q := (hirr2.isUnit_or_isUnit hq).resolve_left hirr1.not_isUnit
      have h21 : Polynomial.cyclotomic d₂ ℤ ∣ Polynomial.cyclotomic d₁ ℤ := by
        rcases hu with ⟨u, rfl⟩
        exact ⟨(u⁻¹ : (Polynomial ℤ)ˣ), by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
      have hpow1 : (Complex.exp (2 * Real.pi * Complex.I / d₁)) ^ d₂ = 1 := by
        have h0 : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d₁))
            (Polynomial.cyclotomic d₂ ℤ) = 0 := by
          rw [hq, map_mul, aeval_cyclotomic_eq_zero_int hd₁, zero_mul]
        rcases Polynomial.cyclotomic.dvd_X_pow_sub_one d₂ ℤ with ⟨r, hr⟩
        have : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d₁))
            (Polynomial.X ^ d₂ - 1 : Polynomial ℤ) = 0 := by rw [hr, map_mul, h0, zero_mul]
        simpa [sub_eq_zero] using this
      have hpow2 : (Complex.exp (2 * Real.pi * Complex.I / d₂)) ^ d₁ = 1 := by
        rcases h21 with ⟨q', hq'⟩
        have h0 : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d₂))
            (Polynomial.cyclotomic d₁ ℤ) = 0 := by
          rw [hq', map_mul, aeval_cyclotomic_eq_zero_int hd₂, zero_mul]
        rcases Polynomial.cyclotomic.dvd_X_pow_sub_one d₁ ℤ with ⟨r, hr⟩
        have : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / d₂))
            (Polynomial.X ^ d₁ - 1 : Polynomial ℤ) = 0 := by rw [hr, map_mul, h0, zero_mul]
        simpa [sub_eq_zero] using this
      exact hne (Nat.dvd_antisymm (hprim1.dvd_of_pow_eq_one d₂ hpow1)
        (hprim2.dvd_of_pow_eq_one d₁ hpow2))
    have hprod_dvd : ∀ (s : Finset ℕ), (∀ d ∈ s, d ∈ m.divisors.erase 1) →
        ∏ d ∈ s, Polynomial.cyclotomic d ℤ ∣ qBinom m j := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert e s he ih =>
        intro hmem
        rcases ih (fun d hd => hmem d (Finset.mem_insert_of_mem hd)) with ⟨q, hq⟩
        have hem := Finset.mem_erase.mp (hmem e (Finset.mem_insert_self e s))
        have hed : e ∣ m := (Nat.mem_divisors.mp hem.2).1
        have he_gt1 : 1 < e := lt_of_le_of_ne (Nat.pos_of_dvd_of_pos hed hm) (Ne.symm hem.1)
        have hnd : ¬ e ∣ j := fun h => by
          have : e ∣ 1 := by
            have := Nat.dvd_sub hed (dvd_mul_of_dvd_right h 3)
            simpa [m] using this
          exact not_lt_of_ge (Nat.le_of_dvd one_pos this) he_gt1
        have he_dvd : Polynomial.cyclotomic e ℤ ∣ qBinom m j :=
          cyclotomic_dvd_qBinom_coprime hm (by omega) hed hnd
        rw [hq] at he_dvd
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (Polynomial.cyclotomic.irreducible (by omega : 0 < e))
        have he_q : Polynomial.cyclotomic e ℤ ∣ q := by
          rcases hprime.dvd_or_dvd he_dvd with hprod_e | hqe
          · exfalso
            rcases hprime.dvd_finset_prod_iff (fun d => Polynomial.cyclotomic d ℤ) |>.mp hprod_e
              with ⟨d, hds, hdiv⟩
            have hdm := Finset.mem_erase.mp (hmem d (Finset.mem_insert_of_mem hds))
            exact hndvd_cyc e d (by omega) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdm.2).1 hm)
              (fun h => he (h ▸ hds)) hdiv
          · exact hqe
        rcases he_q with ⟨q', hq'⟩
        rw [Finset.prod_insert he]
        exact ⟨q', by rw [hq, hq']; ring⟩
    exact hprod_dvd _ (fun _ h => h)
  rcases hdvd with ⟨q, hq⟩
  have hmon : (Polynomial.X ^ m - 1 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 hm.ne'
  have hq' : (Polynomial.X - 1) * qBinom m j = (Polynomial.X ^ m - 1) * q := by
    calc (Polynomial.X - 1) * qBinom m j = -((1 - Polynomial.X) * qBinom m j) := by ring
      _ = -((1 - Polynomial.X ^ m) * q) := by rw [hq]
      _ = (Polynomial.X ^ m - 1) * q := by ring
  have hfc : qFC j = q := by
    dsimp only [qFC]
    rw [hq', Polynomial.mul_divByMonic_cancel_left q hmon]
  rw [hfc, hq]
section

noncomputable def qCyc (j : ℕ) : Polynomial ℤ :=
  (∑ i ∈ Finset.range (j + 1), (Polynomial.X : Polynomial ℤ) ^ (3 * i)) -
  (∑ i ∈ Finset.range j, Polynomial.X ^ (3 * i + 1)) +
  (∑ i ∈ Finset.range j, Polynomial.X ^ (3 * j + 3 + 3 * i)) -
  (∑ i ∈ Finset.range j, Polynomial.X ^ (3 * j + 2 + 3 * i))
lemma geom3_mul (m : ℕ) :
    (1 - (Polynomial.X : Polynomial ℤ) ^ 3) * (∑ i ∈ Finset.range m, Polynomial.X ^ (3 * i)) =
    1 - Polynomial.X ^ (3 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, show 3 * (m + 1) = 3 * m + 3 by ring, pow_add]; ring
lemma qCyc_mul (j : ℕ) :
    (1 + (Polynomial.X : Polynomial ℤ) + Polynomial.X ^ 2) * qCyc j =
    1 + Polynomial.X ^ (3 * j + 1) + Polynomial.X ^ (6 * j + 2) := by
  have hne : (1 - (Polynomial.X : Polynomial ℤ)) ≠ 0 := by
    intro h; have := congr_arg (fun p => p.coeff 0) h; simp at this
  apply mul_left_cancel₀ hne
  have h13 : (1 - (Polynomial.X : Polynomial ℤ)) * (1 + Polynomial.X + Polynomial.X ^ 2) = 1 - Polynomial.X ^ 3 := by ring
  rw [← mul_assoc, h13, qCyc]
  have hf : ∀ a m, (1 - (Polynomial.X : Polynomial ℤ) ^ 3) *
      (∑ i ∈ Finset.range m, Polynomial.X ^ (a + 3 * i)) =
      Polynomial.X ^ a * (1 - Polynomial.X ^ (3 * m)) := fun a m => by
    rw [show (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ (a + 3 * i)) =
      Polynomial.X ^ a * ∑ i ∈ Finset.range m, Polynomial.X ^ (3 * i) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [pow_add],
      mul_left_comm, geom3_mul]
  rw [mul_sub, mul_add, mul_sub, geom3_mul (j + 1)]
  have h1 := hf 1 j
  have h2 := hf (3 * j + 3) j
  have h3 := hf (3 * j + 2) j
  rw [show (∑ i ∈ Finset.range j, (Polynomial.X : Polynomial ℤ) ^ (3 * i + 1)) =
    ∑ i ∈ Finset.range j, Polynomial.X ^ (1 + 3 * i) from Finset.sum_congr rfl fun i _ => by congr 1; omega,
    h1, h2, h3, pow_one, mul_sub, mul_sub, mul_sub, mul_one, mul_one, mul_one,
    show 3 * (j + 1) = 3 * j + 3 by ring,
    show (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (3 * j) = Polynomial.X ^ (3 * j + 1) by rw [pow_succ'],
    show (Polynomial.X : Polynomial ℤ) ^ (3 * j + 3) * Polynomial.X ^ (3 * j) = Polynomial.X ^ (6 * j + 3) by
      rw [← pow_add]; congr 1; ring,
    show (Polynomial.X : Polynomial ℤ) ^ (3 * j + 2) * Polynomial.X ^ (3 * j) = Polynomial.X ^ (6 * j + 2) by
      rw [← pow_add]; congr 1; ring]
  simp only [show 6 * j + 3 = (3 * j) + (3 * j) + 3 by ring,
    show 6 * j + 2 = (3 * j) + (3 * j) + 2 by ring,
    show 3 * j + 3 = (3 * j) + 3 by ring, pow_add]
  ring
noncomputable def polyD_P (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      Polynomial.X ^ (3 * j * j + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
        (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k)))
    else
      let K := (n - 1) / 3
      Polynomial.X ^ (3 * j * j + 3 * j) *
        (qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) *
        (∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j + 1)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k))
  else 0
noncomputable def polyE_P (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 < n then
    if 6 * j + 2 ≤ n then
      Polynomial.X ^ (3 * j * j + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
        (qFC j).comp (Polynomial.X ^ 3) * qCyc j *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k)))
    else
      let K := (n - 1) / 3
      Polynomial.X ^ (3 * j * j + 3 * j) *
        (qBinom (K + j + 1) (2 * j + 1)).comp (Polynomial.X ^ 3) * (1 - Polynomial.X) *
        (∏ k ∈ Finset.Icc (K + j + 2) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) *
        (∏ k ∈ (Finset.Icc (n - 3 * j) (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k))
  else if n = 3 * j + 1 then
    Polynomial.X ^ (3 * j * j + 3 * j) *
      ∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k)
  else 0
noncomputable def polyF_P (n j : ℕ) : Polynomial ℤ :=
  if 3 * j + 1 < n then
    Polynomial.X ^ (3 * j) * polyE_P n j
  else if n = 3 * j + 1 ∧ 2 ≤ 3 * j * j then
    Polynomial.X ^ (3 * j * j - 2) *
      ∏ k ∈ (Finset.Icc 1 (3 * j)).filter (fun k => ¬ 3 ∣ k), (1 - Polynomial.X ^ k)
  else 0
lemma polyD_P_zero (n : ℕ) (hn : 2 ≤ n) :
    polyD_P n 0 = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ k + Polynomial.X ^ (2 * k)) := by
  rw [polyD_P, if_pos (by omega), if_pos (by omega)]
  simp [Finset.Icc_eq_empty (by omega : ¬ n ≤ n - 1)]
lemma polyE_P_zero (n : ℕ) (hn : 2 ≤ n) :
    polyE_P n 0 = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ k + Polynomial.X ^ (2 * k)) := by
  rw [polyE_P, if_pos (by omega), if_pos (by omega)]
  have hfc0 : qFC 0 = 1 := by
    have h := qFC_mul_eq 0
    simp only [Nat.mul_zero, zero_add, pow_one, qBinom_zero_right, mul_one] at h
    exact mul_left_cancel₀ (a := 1 - (Polynomial.X : Polynomial ℤ))
      (by intro hz; have := congr_arg (fun p => p.coeff 0) hz; simp at this) (by simpa [mul_one] using h)
  simp [hfc0, qCyc, Finset.Icc_eq_empty (by omega : ¬ n ≤ n - 1)]
lemma polyF_P_zero (n : ℕ) (hn : 2 ≤ n) :
    polyF_P n 0 = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ k + Polynomial.X ^ (2 * k)) := by
  rw [polyF_P, if_pos (by omega), polyE_P_zero n hn]; simp
end

section
open Complex (I normSq normSq_eq_norm_sq normSq_mk normSq_apply norm_conj norm_exp_ofReal_mul_I norm_I norm_real exp_mul_I slitPlane mem_slitPlane_iff mem_slitPlane_iff_arg continuousAt_arg arg_conj arg_real_mul abs_arg_le_pi neg_pi_lt_arg arg_exp_mul_I norm_mul_exp_arg_mul_I exp_neg_pi_mul_I conjCLE ofReal_one div_ofReal_re div_ofReal_im mul_re mul_im add_re add_im sub_re sub_im ofReal_re ofReal_im I_re I_im I_sq norm_eq_sqrt_sq_add_sq)
private lemma mono_Ici {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0)
    (hpos : ∀ t, 0 < t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t).deriv]; exact hpos t (by simpa [interior_Ici] using ht))
  simpa [hf0] using h (by simp) hx hx
private lemma anti_Ici {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0)
    (hneg : ∀ t, 0 < t → f' t ≤ 0) {x : ℝ} (hx : 0 ≤ x) : f x ≤ 0 := by
  have h := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t).deriv]; exact hneg t (by simpa [interior_Ici] using ht))
  simpa [hf0] using h (by simp) hx hx
private lemma sin_le_t1 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  have := anti_Ici (f := fun s => sin s - s) (f' := fun t => cos t - 1)
    (fun t => (hasDerivAt_sin t).sub (hasDerivAt_id t)) (by simp) (fun t _ => by linarith [cos_le_one t]) hx
  linarith
private lemma cos_ge_t2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ cos x := by
  have := mono_Ici (f := fun s => cos s - (1 - s ^ 2 / 2)) (f' := fun t => t - sin t)
    (fun t => ((hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by simp; ring))
    (by norm_num) (fun t ht => by linarith [sin_le_t1 ht.le]) hx
  linarith
private lemma sin_ge_t3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have := mono_Ici (f := fun s => sin s - (s - s ^ 3 / 6)) (f' := fun t => cos t - (1 - t ^ 2 / 2))
    (fun t => ((hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by simp; ring))
    (by norm_num) (fun t ht => by linarith [cos_ge_t2 ht.le]) hx
  linarith
private lemma cos_le_t4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have := anti_Ici (f := fun s => cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)) (f' := fun t => t - t ^ 3 / 6 - sin t)
    (fun t => ((hasDerivAt_cos t).sub (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24))).congr_deriv (by simp; ring))
    (by norm_num) (fun t ht => by linarith [sin_ge_t3 ht.le]) hx
  linarith
private lemma sin_le_t5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have := anti_Ici (f := fun s => sin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) (f' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24))
    (fun t => ((hasDerivAt_sin t).sub (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120))).congr_deriv (by simp; ring))
    (by norm_num) (fun t ht => by linarith [cos_le_t4 ht.le]) hx
  linarith
private lemma cos_ge_t6 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have := mono_Ici (f := fun s => cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) (f' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t)
    (fun t => ((hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by simp; ring))
    (by norm_num) (fun t ht => by linarith [sin_le_t5 ht.le]) hx
  linarith
private lemma sin_ge_t7 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have := mono_Ici (f := fun s => sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) (f' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => ((hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by simp; ring))
    (by norm_num) (fun t ht => by linarith [cos_ge_t6 ht.le]) hx
  linarith
private lemma cos_le_t8 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have := anti_Ici (f := fun s => cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)) (f' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 - sin t)
    (fun t => ((hasDerivAt_cos t).sub (((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add ((hasDerivAt_pow 8 t).div_const 40320))).congr_deriv (by simp; ring))
    (by norm_num) (fun t ht => by linarith [sin_ge_t7 ht.le]) hx
  linarith
private lemma sin_le_t9 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have := anti_Ici (f := fun s => sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040 + s ^ 9 / 362880)) (f' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320))
    (fun t => ((hasDerivAt_sin t).sub (((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add ((hasDerivAt_pow 9 t).div_const 362880))).congr_deriv (by simp; ring))
    (by norm_num) (fun t ht => by linarith [cos_le_t8 ht.le]) hx
  linarith
def Qs : ℕ := 1000000000
private def bsAux (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | f + 1 => let m := (lo + hi + 1) / 2; if m * m ≤ n then bsAux n m hi f else bsAux n lo (m - 1) f
private def bsqrt (n : ℕ) : ℕ := bsAux n 0 (10 ^ 27) 90
private lemma bsAux_le (n lo hi f : ℕ) (h : lo * lo ≤ n) : bsAux n lo hi f * bsAux n lo hi f ≤ n := by
  induction f generalizing lo hi with
  | zero => exact h
  | succ f ih =>
    dsimp [bsAux]; split_ifs with hm
    · exact ih _ _ hm
    · exact ih _ _ h
private lemma bsAux_ub (n lo hi f : ℕ) (hle : lo ≤ hi) (hl : lo * lo ≤ n) (h : n < (hi + 1) * (hi + 1)) (hf : hi - lo < 2 ^ f) :
    n < (bsAux n lo hi f + 1) * (bsAux n lo hi f + 1) := by
  induction f generalizing lo hi with
  | zero =>
    have : lo = hi := by rw [pow_zero] at hf; omega
    subst this; exact h
  | succ f ih =>
    dsimp [bsAux]; split_ifs with hm
    · refine ih _ _ (by omega) hm h ?_
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    · have hlt : lo < (lo + hi + 1) / 2 := by
        by_contra hc; push Not at hc
        have : (lo + hi + 1) / 2 = lo := by omega
        rw [this] at hm; exact hm hl
      refine ih _ _ (by omega) hl ?_ ?_
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ (lo + hi + 1) / 2)]; exact Nat.lt_of_not_ge hm
      · have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
private lemma bsqrt_spec (n : ℕ) (hn : n < 10 ^ 54) :
    bsqrt n * bsqrt n ≤ n ∧ n < (bsqrt n + 1) * (bsqrt n + 1) :=
  ⟨bsAux_le _ _ _ _ (by simp), bsAux_ub _ _ _ _ (by norm_num) (by simp) (by nlinarith : n < (10 ^ 27 + 1) * (10 ^ 27 + 1)) (by norm_num)⟩
private def eLoStep (yn xd : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | k + 1, t, s => let m := 8 - (k + 1); let t' := (t * yn) / (m * xd); eLoStep yn xd k t' (s + t')
def eLoInt (yn yd : ℕ) : ℕ :=
  let s := eLoStep yn (8 * yd) 7 Qs Qs
  let p1 := (s * s) / Qs; let p2 := (p1 * p1) / Qs; (p2 * p2) / Qs
private def eUbStep (yn xd : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | k + 1, t, s => let m := 8 - (k + 1); let t' := (t * yn + m * xd - 1) / (m * xd); eUbStep yn xd k t' (s + t')
def eUbInt (yn yd : ℕ) : ℕ :=
  let xd := 8 * yd
  let s := eUbStep yn xd 7 Qs Qs + (9 * yn ^ 8 * Qs + 322560 * xd ^ 8 - 1) / (322560 * xd ^ 8)
  let p1 := (s * s + Qs - 1) / Qs; let p2 := (p1 * p1 + Qs - 1) / Qs; (p2 * p2 + Qs - 1) / Qs
private lemma ndiv_le (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]; exact_mod_cast Nat.div_mul_le_self a b
private lemma le_ncdiv (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  have h1 := Nat.div_add_mod (a + b - 1) b; have h2 := Nat.mod_lt (a + b - 1) hb
  have h3 : (a + b - 1) / b * b = b * ((a + b - 1) / b) := Nat.mul_comm _ _
  exact_mod_cast (by omega : a ≤ (a + b - 1) / b * b)
lemma eLoInt_le_exp (yn yd : ℕ) (hyd : 0 < yd) :
    (eLoInt yn yd : ℝ) / Qs ≤ exp ((yn : ℝ) / yd) := by
  set xd := 8 * yd
  have hxd : 0 < xd := by omega
  have hQ : (0 : ℝ) < Qs := by norm_num [Qs]
  have hstep : ∀ k m t s : ℕ, m + k = 8 → 1 ≤ m →
      (t : ℝ) / Qs ≤ ((yn : ℝ) / xd) ^ (m - 1) / ((m - 1).factorial : ℝ) →
      (s : ℝ) / Qs ≤ ∑ j ∈ Finset.range m, ((yn : ℝ) / xd) ^ j / (j.factorial : ℝ) →
      (eLoStep yn xd k t s : ℝ) / Qs ≤ ∑ j ∈ Finset.range 8, ((yn : ℝ) / xd) ^ j / (j.factorial : ℝ) := by
    intro k; induction k with
    | zero =>
      intro m _ s hmk _ _ hs
      have : m = 8 := by omega
      subst this; exact hs
    | succ k ih =>
      intro m t s hmk hm ht hs
      dsimp only [eLoStep]
      rw [show 8 - (k + 1) = m by omega]
      have ht' : (((t * yn) / (m * xd) : ℕ) : ℝ) / Qs ≤ ((yn : ℝ) / xd) ^ m / (m.factorial : ℝ) := by
        calc _ ≤ ((t * yn : ℕ) : ℝ) / ((m * xd : ℕ) : ℝ) / Qs := div_le_div_of_nonneg_right (ndiv_le _ _ (Nat.mul_pos (by omega) hxd)) hQ.le
          _ = ((t : ℝ) / Qs) * ((yn : ℝ) / xd) / m := by push_cast; ring
          _ ≤ (((yn : ℝ) / xd) ^ (m - 1) / ((m - 1).factorial : ℝ)) * ((yn : ℝ) / xd) / m := by gcongr
          _ = ((yn : ℝ) / xd) ^ m / (m.factorial : ℝ) := by
              cases m with
              | zero => omega
              | succ m' => rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]; push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m'), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m')]
      refine ih (m + 1) _ _ (by omega) (by omega) (by simpa using ht') ?_
      rw [Finset.sum_range_succ, Nat.cast_add, add_div]; linarith
  have hs : (eLoStep yn xd 7 Qs Qs : ℝ) / Qs ≤ exp ((yn : ℝ) / xd) :=
    le_trans (hstep 7 1 Qs Qs (by omega) le_rfl (by simp [div_self hQ.ne']) (by simp [div_self hQ.ne']))
      (Real.sum_le_exp_of_nonneg (by positivity) 8)
  have hsq : ∀ (a : ℕ) (y : ℝ), (a : ℝ) / Qs ≤ y → (((a * a) / Qs : ℕ) : ℝ) / Qs ≤ y ^ 2 := fun a y ha => by
    calc _ ≤ ((a * a : ℕ) : ℝ) / Qs / Qs := div_le_div_of_nonneg_right (ndiv_le _ _ (by norm_num [Qs])) hQ.le
      _ = ((a : ℝ) / Qs) ^ 2 := by push_cast; ring
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  have h1 := hsq _ _ hs; have h2 := hsq _ _ h1; have h3 := hsq _ _ h2
  refine le_trans h3 (le_of_eq ?_)
  rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul]; congr 1; dsimp [xd]; push_cast; ring
lemma exp_le_eUbInt (yn yd : ℕ) (hyd : 0 < yd) (hle : yn ≤ 8 * yd) :
    exp ((yn : ℝ) / yd) ≤ (eUbInt yn yd : ℝ) / Qs := by
  set xd := 8 * yd
  have hxd : 0 < xd := by omega
  have hQ : (0 : ℝ) < Qs := by norm_num [Qs]
  have hstep : ∀ k m t s : ℕ, m + k = 8 → 1 ≤ m →
      ((yn : ℝ) / xd) ^ (m - 1) / ((m - 1).factorial : ℝ) ≤ (t : ℝ) / Qs →
      ∑ j ∈ Finset.range m, ((yn : ℝ) / xd) ^ j / (j.factorial : ℝ) ≤ (s : ℝ) / Qs →
      ∑ j ∈ Finset.range 8, ((yn : ℝ) / xd) ^ j / (j.factorial : ℝ) ≤ (eUbStep yn xd k t s : ℝ) / Qs := by
    intro k; induction k with
    | zero =>
      intro m _ s hmk _ _ hs
      have : m = 8 := by omega
      subst this; exact hs
    | succ k ih =>
      intro m t s hmk hm ht hs
      dsimp only [eUbStep]
      rw [show 8 - (k + 1) = m by omega]
      have ht' : ((yn : ℝ) / xd) ^ m / (m.factorial : ℝ) ≤ (((t * yn + m * xd - 1) / (m * xd) : ℕ) : ℝ) / Qs := by
        calc _ = (((yn : ℝ) / xd) ^ (m - 1) / ((m - 1).factorial : ℝ)) * ((yn : ℝ) / xd) / m := by
              cases m with
              | zero => omega
              | succ m' => rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]; push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m'), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m')]
          _ ≤ ((t : ℝ) / Qs) * ((yn : ℝ) / xd) / m := by gcongr
          _ = ((t * yn : ℕ) : ℝ) / ((m * xd : ℕ) : ℝ) / Qs := by push_cast; ring
          _ ≤ _ := div_le_div_of_nonneg_right (le_ncdiv _ _ (Nat.mul_pos (by omega) hxd)) hQ.le
      refine ih (m + 1) _ _ (by omega) (by omega) (by simpa using ht') ?_
      rw [Finset.sum_range_succ, Nat.cast_add, add_div]; linarith
  have hs0 := hstep 7 1 Qs Qs (by omega) le_rfl (by simp [div_self hQ.ne']) (by simp [div_self hQ.ne'])
  set x : ℝ := (yn : ℝ) / xd
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one (by exact_mod_cast hxd)).mpr (by exact_mod_cast hle)
  have hbd := Real.exp_bound (x := x) (n := 8) (by rw [abs_of_nonneg hx0]; exact hx1) (by omega)
  have hrem : x ^ 8 * (9 / ((Nat.factorial 8 : ℝ) * 8)) ≤ (((9 * yn ^ 8 * Qs + 322560 * xd ^ 8 - 1) / (322560 * xd ^ 8) : ℕ) : ℝ) / Qs := by
    have heq : x ^ 8 * (9 / ((Nat.factorial 8 : ℝ) * 8)) = ((9 * yn ^ 8 * Qs : ℕ) : ℝ) / ((322560 * xd ^ 8 : ℕ) : ℝ) / Qs := by
      dsimp [x]; norm_num [Nat.factorial]; field_simp [hQ.ne', (by exact_mod_cast hxd.ne' : (xd : ℝ) ≠ 0)]; ring
    rw [heq]; exact div_le_div_of_nonneg_right (le_ncdiv _ _ (by positivity)) hQ.le
  set s := eUbStep yn xd 7 Qs Qs + (9 * yn ^ 8 * Qs + 322560 * xd ^ 8 - 1) / (322560 * xd ^ 8)
  have hs : exp x ≤ (s : ℝ) / Qs := by
    rw [abs_le, abs_of_nonneg hx0] at hbd; dsimp only [s]; rw [Nat.cast_add, add_div]; norm_num at hbd; linarith
  have hsq : ∀ (a : ℕ) (y : ℝ), 0 ≤ y → y ≤ (a : ℝ) / Qs → y ^ 2 ≤ (((a * a + Qs - 1) / Qs : ℕ) : ℝ) / Qs := fun a y hy ha => by
    calc y ^ 2 ≤ ((a : ℝ) / Qs) ^ 2 := pow_le_pow_left₀ hy ha 2
      _ = ((a * a : ℕ) : ℝ) / Qs / Qs := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_ncdiv _ _ (by norm_num [Qs])) hQ.le
  have h1 := hsq _ _ (exp_pos _).le hs; have h2 := hsq _ _ (by positivity) h1; have h3 := hsq _ _ (by positivity) h2
  refine le_trans (le_of_eq ?_) h3
  rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul]; congr 1; dsimp [x, xd]; push_cast; ring
private def gmul (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def gadd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)
private def gsc (k : ℤ) (a : ℤ × ℤ) : ℤ × ℤ := (k * a.1, k * a.2)
private def gnsq (a : ℤ × ℤ) : ℕ := (a.1 * a.1 + a.2 * a.2).toNat
private def glb (a : ℤ × ℤ) : ℕ := bsqrt (gnsq a)
private def gub (a : ℤ × ℤ) : ℕ := let n := gnsq a; let s := bsqrt n; if s * s = n then s else s + 1
private def checkDisk (cr ci : ℤ) (rad S : ℕ) (f34 : Bool) : Bool :=
  let c : ℤ × ℤ := (cr, ci)
  if gnsq c > S * S then false else
  let S1 : ℤ := S; let S2 := S1 * S1; let S3 := S2 * S1; let S4 := S2 * S2; let S5 := S4 * S1; let S6 := S4 * S2
  let c2 := gmul c c; let c3 := gmul c2 c; let c4 := gmul c3 c; let c5 := gmul c4 c; let c6 := gmul c5 c
  let D := gadd (gadd (S2, 0) (gsc S1 c)) c2; let Dp := gadd (S1, 0) (gsc 2 c)
  let dl := glb D; let dr := gub Dp * rad + rad * rad
  if dl ≤ dr || gnsq D ≥ 10 ^ 54 || gnsq Dp ≥ 10 ^ 54 then false else
  let dc := dl - dr
  let P2 := gadd (gadd (S2, 0) (gsc (-2 * S1) c)) c2; let P2p := gadd (-2 * S1, 0) (gsc 2 c)
  if gnsq P2 ≥ 10 ^ 54 || gnsq P2p ≥ 10 ^ 54 then false else
  let p2 := gub P2 + gub P2p * rad + rad * rad
  if 1000 * S * S ≥ 1002 * dc || 1000 * p2 ≥ 1005 * dc then false else
  if !f34 then true else
  let P3 := gadd (gadd (S4, 0) (gsc (7 * S3) c)) (gadd (gsc (-7 * S1) c3) (gsc (-1) c4))
  let P3p := gadd (gadd (7 * S3, 0) (gsc (-21 * S1) c2)) (gsc (-4) c3)
  let P4 := gadd (gadd (gadd (S6, 0) (gsc (12 * S5) c)) (gadd (gsc (-12 * S4) c2) (gsc (-56 * S3) c3)))
                 (gadd (gsc (-12 * S2) c4) (gadd (gsc (12 * S1) c5) c6))
  let P4p := gadd (gadd (12 * S5, 0) (gsc (-24 * S4) c))
                  (gadd (gadd (gsc (-168 * S3) c2) (gsc (-48 * S2) c3)) (gadd (gsc (60 * S1) c4) (gsc 6 c5)))
  if gnsq P3 ≥ 10 ^ 54 || gnsq P3p ≥ 10 ^ 54 || gnsq P4 ≥ 10 ^ 54 || gnsq P4p ≥ 10 ^ 54 then false else
  let p3 := gub P3 + gub P3p * rad + 27 * rad * rad * S * S
  let p4 := gub P4 + gub P4p * rad + 387 * rad * rad * S * S * S * S
  100 * p3 * S * S < 142 * dc ^ 3 && 100 * p4 * S * S < 170 * dc ^ 4
private def zfdiv (a : ℤ) (b : ℕ) : ℤ := a / (b : ℤ)
private def zcdiv (a : ℤ) (b : ℕ) : ℤ := -((-a) / (b : ℤ))
private def checkBoxExp (a b ta tb S : ℕ) : Bool :=
  a < b && b ≤ S && tb ≤ ta && ta ≤ 24000 &&
  eLoInt (3 * (S - a) * ta) (S * 10000) * a ≥ Qs * S &&
  (if b < S then eUbInt (3 * (S - b) * tb) (S * 10000) * b ≤ Qs * S else tb ≤ 3333)
private def checkBoxTrig (ta tb : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let pn := ta + tb; let pd := 40000
  let xl := (pn * Qs) / pd; let xh := (pn * Qs + pd - 1) / pd
  let x2l := (xl * xl) / Qs; let x2h := (xh * xh + Qs - 1) / Qs
  let x3l := (x2l * xl) / Qs; let x3h := (x2h * xh + Qs - 1) / Qs
  let x4l := (x2l * x2l) / Qs; let x4h := (x2h * x2h + Qs - 1) / Qs
  let x5l := (x4l * xl) / Qs; let x5h := (x4h * xh + Qs - 1) / Qs
  let x6l := (x4l * x2l) / Qs; let x6h := (x4h * x2h + Qs - 1) / Qs
  let x7l := (x6l * xl) / Qs; let x7h := (x6h * xh + Qs - 1) / Qs
  let cp_sub := (x2h + 1) / 2 + (x6h + 719) / 720
  let sp_sub := (x3h + 5) / 6 + (x7h + 5039) / 5040
  if Qs + x4l / 24 ≤ cp_sub || xl + x5l / 120 ≤ sp_sub then none else
  let cl := Qs + x4l / 24 - cp_sub
  let ch := Qs + (x4h + 23) / 24 - x2l / 2 - x6l / 720 + 110000
  let sl := xl + x5l / 120 - sp_sub
  let sh := xh + (x5h + 119) / 120 - x3l / 6 - x7l / 5040 + 15000
  some (cl, ch, sl, sh)
private def checkBoxDist (a b ta tb : ℕ) (cr ci : ℤ) (rad S : ℕ) (f34 : Bool) (cl ch sl sh : ℕ) : Bool :=
  let cml : ℤ := zfdiv ((cl : ℤ) * cl - (sh : ℤ) * sh) Qs
  let cmh : ℤ := zcdiv ((ch : ℤ) * ch - (sl : ℤ) * sl) Qs
  let sml : ℕ := (2 * cl * sl) / Qs
  let smh : ℕ := (2 * ch * sh + Qs - 1) / Qs
  let rm2 : ℤ := a + b; let Qi : ℤ := Qs
  let dx := max (rm2 * cml - 2 * Qi * cr).natAbs (rm2 * cmh - 2 * Qi * cr).natAbs
  let dy := max (rm2 * (sml : ℤ) - 2 * Qi * ci).natAbs (rm2 * (smh : ℤ) - 2 * Qi * ci).natAbs
  if dx * dx + dy * dy ≥ 10 ^ 54 then false else
  let dist := bsqrt (dx * dx + dy * dy) + 1
  20000 * (dist + Qs * (b - a)) + (a + b) * Qs * (ta - tb) ≤ 20000 * 2 * Qs * rad &&
  checkDisk cr ci rad S f34
private def checkBox (a b ta tb : ℕ) (cr ci : ℤ) (rad S : ℕ) (f34 : Bool) : Bool :=
  if !checkBoxExp a b ta tb S then false else
  match checkBoxTrig ta tb with
  | none => false
  | some (cl, ch, sl, sh) => checkBoxDist a b ta tb cr ci rad S f34 cl ch sl sh
private lemma gtoC (a : ℤ × ℤ) : (a.1 : ℂ) + (a.2 : ℂ) * I = ⟨a.1, a.2⟩ := by apply Complex.ext <;> simp
private lemma gmul_C (a b : ℤ × ℤ) : (((gmul a b).1 : ℂ) + ((gmul a b).2 : ℂ) * I) = ((a.1 : ℂ) + (a.2 : ℂ) * I) * ((b.1 : ℂ) + (b.2 : ℂ) * I) := by dsimp [gmul]; push_cast; ring_nf; simp [I_sq]; ring
private lemma gadd_C (a b : ℤ × ℤ) : (((gadd a b).1 : ℂ) + ((gadd a b).2 : ℂ) * I) = ((a.1 : ℂ) + (a.2 : ℂ) * I) + ((b.1 : ℂ) + (b.2 : ℂ) * I) := by dsimp [gadd]; push_cast; ring
private lemma gsc_C (k : ℤ) (a : ℤ × ℤ) : (((gsc k a).1 : ℂ) + ((gsc k a).2 : ℂ) * I) = (k : ℂ) * ((a.1 : ℂ) + (a.2 : ℂ) * I) := by dsimp [gsc]; push_cast; ring
private lemma glb_le (a : ℤ × ℤ) (h : gnsq a < 10 ^ 54) : (glb a : ℝ) ≤ ‖(a.1 : ℂ) + (a.2 : ℂ) * I‖ := by
  have hsq : (gnsq a : ℝ) = ‖(a.1 : ℂ) + (a.2 : ℂ) * I‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, gtoC, normSq_mk]; dsimp [gnsq]
    have hnn : (0 : ℤ) ≤ a.1 * a.1 + a.2 * a.2 := by nlinarith
    have := Int.toNat_of_nonneg hnn; exact_mod_cast (by exact_mod_cast this : ((a.1 * a.1 + a.2 * a.2).toNat : ℤ) = a.1 * a.1 + a.2 * a.2)
  have h1 : glb a * glb a ≤ gnsq a := (bsqrt_spec (gnsq a) h).1
  have h2 : (glb a : ℝ) ^ 2 ≤ (gnsq a : ℝ) := by rw [sq]; exact_mod_cast h1
  nlinarith [norm_nonneg ((a.1 : ℂ) + (a.2 : ℂ) * I), Nat.cast_nonneg (α := ℝ) (glb a)]
private lemma le_gub (a : ℤ × ℤ) (h : gnsq a < 10 ^ 54) : ‖(a.1 : ℂ) + (a.2 : ℂ) * I‖ ≤ (gub a : ℝ) := by
  have hsq : ‖(a.1 : ℂ) + (a.2 : ℂ) * I‖ ^ 2 = (gnsq a : ℝ) := by
    rw [← normSq_eq_norm_sq, gtoC, normSq_mk]; dsimp [gnsq]
    exact_mod_cast (Int.toNat_of_nonneg (by nlinarith : (0 : ℤ) ≤ a.1 * a.1 + a.2 * a.2)).symm
  have hs := bsqrt_spec (gnsq a) h
  have h1 : gnsq a ≤ gub a * gub a := by
    dsimp [gub]; split_ifs with heq
    · exact heq.symm.le
    · exact hs.2.le
  have h2 : (gnsq a : ℝ) ≤ (gub a : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h1
  nlinarith [norm_nonneg ((a.1 : ℂ) + (a.2 : ℂ) * I), Nat.cast_nonneg (α := ℝ) (gub a)]
private lemma taylor_pow (k : ℕ) {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖z ^ k - c ^ k - (k : ℂ) * c ^ (k - 1) * (z - c)‖ ≤ (k * (k - 1) / 2 : ℝ) * ‖z - c‖ ^ 2 := by
  cases k with
  | zero => simp
  | succ k => cases k with
    | zero => simp
    | succ k =>
      have hi : ∀ m : ℕ, ‖z ^ (m + 2) - c ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * (z - c)‖ ≤
          ((m + 2 : ℝ) * (m + 1) / 2) * ‖z - c‖ ^ 2 := by
        intro m; induction m with
        | zero =>
          have : z ^ 2 - c ^ 2 - ((0 + 2 : ℕ) : ℂ) * c ^ 1 * (z - c) = (z - c) ^ 2 := by push_cast; ring
          rw [this, norm_pow]; norm_num
        | succ m ih =>
          have hs : z ^ (m + 3) - c ^ (m + 3) - ((m + 3 : ℕ) : ℂ) * c ^ (m + 2) * (z - c) =
              z * (z ^ (m + 2) - c ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * (z - c)) +
              ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * (z - c) ^ 2 := by push_cast; ring
          rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega, hs]
          have h1 := norm_add_le (z * (z ^ (m + 2) - c ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * (z - c))) (((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * (z - c) ^ 2)
          simp only [norm_mul, norm_pow, Complex.norm_natCast] at h1
          have h2 : ‖z‖ * ‖z ^ (m + 2) - c ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * c ^ (m + 1) * (z - c)‖ ≤
              1 * (((m + 2 : ℝ) * (m + 1) / 2) * ‖z - c‖ ^ 2) := mul_le_mul hz ih (norm_nonneg _) (by norm_num)
          have h3 : (m + 2 : ℝ) * ‖c‖ ^ (m + 1) * ‖z - c‖ ^ 2 ≤ (m + 2 : ℝ) * 1 * ‖z - c‖ ^ 2 := by
            have := pow_le_one₀ (norm_nonneg c) hc (n := m + 1); gcongr
          have hsum := add_le_add h2 h3
          rw [one_mul, mul_one] at hsum
          have hrhs : ((m + 1 : ℕ) + 2 : ℝ) * ((m + 1 : ℕ) + 1 : ℝ) / 2 * ‖z - c‖ ^ 2 =
              (m + 2) * (m + 1) / 2 * ‖z - c‖ ^ 2 + (m + 2) * ‖z - c‖ ^ 2 := by push_cast; ring
          rw [hrhs]; push_cast at h1 hsum ⊢; exact le_trans h1 hsum
      rw [show k + 1 + 1 - 1 = k + 1 by omega]
      refine le_trans (hi k) (le_of_eq ?_); push_cast; ring
set_option maxHeartbeats 400000 in
lemma checkDisk_sound (cr ci : ℤ) (rad S : ℕ) (hS : 0 < S) (f34 : Bool)
    (hok : checkDisk cr ci rad S f34 = true) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hd : ‖z - ((cr : ℂ) + (ci : ℂ) * I) / (S : ℂ)‖ ≤ (rad : ℝ) / S) :
    1 + z + z ^ 2 ≠ 0 ∧ ‖(1 : ℂ) / (1 + z + z ^ 2)‖ < 1.002 ∧ ‖(1 - z) ^ 2 / (1 + z + z ^ 2)‖ < 1.005 ∧
    (f34 = true → ‖(1 - z ^ 2) * (1 + 7 * z + z ^ 2) / (1 + z + z ^ 2) ^ 3‖ < 1.42 ∧
      ‖(1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6) / (1 + z + z ^ 2) ^ 4‖ < 1.70) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hS_C : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
  set c : ℂ := ((cr : ℂ) + (ci : ℂ) * I) / (S : ℂ); set ρ : ℝ := (rad : ℝ) / S
  dsimp only [checkDisk] at hok
  by_cases hcb : gnsq (cr, ci) > S * S
  · rw [if_pos hcb] at hok; exact absurd hok (by decide)
  rw [if_neg hcb] at hok
  by_cases hdb : (glb (gadd (gadd ((S : ℤ) * S, 0) (gsc (S : ℤ) (cr, ci))) (gmul (cr, ci) (cr, ci))) ≤
      gub (gadd ((S : ℤ), 0) (gsc 2 (cr, ci))) * rad + rad * rad ||
      gnsq (gadd (gadd ((S : ℤ) * S, 0) (gsc (S : ℤ) (cr, ci))) (gmul (cr, ci) (cr, ci))) ≥ 10 ^ 54 ||
      gnsq (gadd ((S : ℤ), 0) (gsc 2 (cr, ci))) ≥ 10 ^ 54) = true
  · rw [if_pos hdb] at hok; exact absurd hok (by decide)
  rw [if_neg hdb] at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdb
  by_cases hb1 : (gnsq (gadd (gadd ((S : ℤ) * S, 0) (gsc (-2 * (S : ℤ)) (cr, ci))) (gmul (cr, ci) (cr, ci))) ≥ 10 ^ 54 ||
      gnsq (gadd (-2 * (S : ℤ), 0) (gsc 2 (cr, ci))) ≥ 10 ^ 54) = true
  · rw [if_pos hb1] at hok; exact absurd hok (by decide)
  rw [if_neg hb1] at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hb1
  by_cases h12b : (1000 * S * S ≥ 1002 * (glb (gadd (gadd ((S : ℤ) * S, 0) (gsc (S : ℤ) (cr, ci))) (gmul (cr, ci) (cr, ci))) -
        (gub (gadd ((S : ℤ), 0) (gsc 2 (cr, ci))) * rad + rad * rad)) ||
      1000 * (gub (gadd (gadd ((S : ℤ) * S, 0) (gsc (-2 * (S : ℤ)) (cr, ci))) (gmul (cr, ci) (cr, ci))) +
        gub (gadd (-2 * (S : ℤ), 0) (gsc 2 (cr, ci))) * rad + rad * rad) ≥
        1005 * (glb (gadd (gadd ((S : ℤ) * S, 0) (gsc (S : ℤ) (cr, ci))) (gmul (cr, ci) (cr, ci))) -
          (gub (gadd ((S : ℤ), 0) (gsc 2 (cr, ci))) * rad + rad * rad))) = true
  · rw [if_pos h12b] at hok; exact absurd hok (by decide)
  rw [if_neg h12b] at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at h12b
  have hc_le : ‖c‖ ≤ 1 := by
    have hns : gnsq (cr, ci) ≤ S * S := Nat.le_of_not_lt hcb
    have hsq : ‖c‖ ^ 2 ≤ 1 := by
      rw [show ‖c‖ = ‖(cr : ℂ) + (ci : ℂ) * I‖ / S by simp [c],
        div_pow, div_le_one (sq_pos_of_pos hSr), ← normSq_eq_norm_sq, normSq_apply]
      have hre : ((cr : ℂ) + (ci : ℂ) * I).re = cr := by simp
      have him : ((cr : ℂ) + (ci : ℂ) * I).im = ci := by simp
      rw [hre, him]
      have : (cr * cr + ci * ci : ℝ) = (gnsq (cr, ci) : ℝ) := by dsimp [gnsq]; exact_mod_cast (Int.toNat_of_nonneg (by nlinarith : (0 : ℤ) ≤ cr * cr + ci * ci)).symm
      rw [this, sq]; exact_mod_cast hns
    nlinarith [norm_nonneg c]
  set gC : ℤ × ℤ := (cr, ci); set S1 : ℤ := (S : ℤ); set S2 := S1 * S1; set S3 := S2 * S1; set S4 := S2 * S2; set S5 := S4 * S1; set S6 := S4 * S2
  set c2 := gmul gC gC; set c3 := gmul c2 gC; set c4 := gmul c3 gC; set c5 := gmul c4 gC; set c6 := gmul c5 gC
  have hc1C : (gC.1 : ℂ) + (gC.2 : ℂ) * I = (S : ℂ) * c := by dsimp [gC, c]; field_simp [hS_C]
  have hc2C : (c2.1 : ℂ) + (c2.2 : ℂ) * I = (S : ℂ) ^ 2 * c ^ 2 := by rw [gmul_C, hc1C]; ring
  have hc3C : (c3.1 : ℂ) + (c3.2 : ℂ) * I = (S : ℂ) ^ 3 * c ^ 3 := by rw [gmul_C, hc2C, hc1C]; ring
  have hc4C : (c4.1 : ℂ) + (c4.2 : ℂ) * I = (S : ℂ) ^ 4 * c ^ 4 := by rw [gmul_C, hc3C, hc1C]; ring
  have hc5C : (c5.1 : ℂ) + (c5.2 : ℂ) * I = (S : ℂ) ^ 5 * c ^ 5 := by rw [gmul_C, hc4C, hc1C]; ring
  have hc6C : (c6.1 : ℂ) + (c6.2 : ℂ) * I = (S : ℂ) ^ 6 * c ^ 6 := by rw [gmul_C, hc5C, hc1C]; ring
  set D := gadd (gadd (S2, 0) (gsc S1 gC)) c2; set Dp := gadd (S1, 0) (gsc 2 gC)
  set dc : ℕ := glb D - (gub Dp * rad + rad * rad)
  have hdc_pos : 0 < dc := Nat.sub_pos_of_lt hdb.1.1
  have hD_lb : (dc : ℝ) / S ^ 2 ≤ ‖1 + z + z ^ 2‖ := by
    have hD_eq : ‖1 + c + c ^ 2‖ = ‖(D.1 : ℂ) + (D.2 : ℂ) * I‖ / S ^ 2 := by
      have : (D.1 : ℂ) + (D.2 : ℂ) * I = (S : ℂ) ^ 2 * (1 + c + c ^ 2) := by dsimp [D]; simp only [gadd_C, gsc_C, hc1C, hc2C]; dsimp [S1, S2]; push_cast; ring
      rw [this, norm_mul, norm_pow, Complex.norm_natCast, mul_div_cancel_left₀ _ (sq_pos_of_pos hSr).ne']
    have hDp_eq : ‖1 + 2 * c‖ = ‖(Dp.1 : ℂ) + (Dp.2 : ℂ) * I‖ / S := by
      have : (Dp.1 : ℂ) + (Dp.2 : ℂ) * I = (S : ℂ) * (1 + 2 * c) := by dsimp [Dp]; simp only [gadd_C, gsc_C, hc1C]; dsimp [S1]; push_cast; ring
      rw [this, norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ hSr.ne']
    have htri : ‖1 + c + c ^ 2‖ ≤ ‖1 + z + z ^ 2‖ + ‖1 + 2 * c‖ * ‖z - c‖ + ‖z - c‖ ^ 2 := by
      have h1 := norm_sub_le (1 + z + z ^ 2) ((1 + 2 * c) * (z - c) + (z - c) ^ 2)
      have h2 := norm_add_le ((1 + 2 * c) * (z - c)) ((z - c) ^ 2)
      rw [show (1 + z + z ^ 2) - ((1 + 2 * c) * (z - c) + (z - c) ^ 2) = 1 + c + c ^ 2 by ring] at h1
      simp only [norm_mul, norm_pow] at h2; linarith
    have hlb : (glb D : ℝ) / S ^ 2 ≤ ‖1 + c + c ^ 2‖ := by rw [hD_eq]; exact div_le_div_of_nonneg_right (glb_le D hdb.1.2) (by positivity)
    have hub : ‖1 + 2 * c‖ * ‖z - c‖ + ‖z - c‖ ^ 2 ≤ ((gub Dp * rad + rad * rad : ℕ) : ℝ) / S ^ 2 := by
      have hg := le_gub Dp hdb.2
      calc _ ≤ ((gub Dp : ℝ) / S) * ρ + ρ ^ 2 := by gcongr; rw [hDp_eq]; exact div_le_div_of_nonneg_right hg hSr.le
        _ = _ := by dsimp [ρ]; push_cast; ring
    have hcast : (dc : ℝ) = (glb D : ℝ) - (gub Dp * rad + rad * rad : ℕ) := Nat.cast_sub hdb.1.1.le
    rw [hcast, sub_div]; linarith
  have hD_pos : 0 < ‖1 + z + z ^ 2‖ := lt_of_lt_of_le (by positivity) hD_lb
  have hf1 : ‖(1 : ℂ) / (1 + z + z ^ 2)‖ < 1.002 := by
    rw [norm_div, norm_one, div_lt_iff₀ hD_pos]
    have hq : (1000 : ℝ) * S * S < 1002 * dc := by exact_mod_cast h12b.1
    calc (1 : ℝ) < 1.002 * ((dc : ℝ) / S ^ 2) := by rw [← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hSr)]; linarith
      _ ≤ 1.002 * ‖1 + z + z ^ 2‖ := mul_le_mul_of_nonneg_left hD_lb (by norm_num)
  have hf2 : ‖(1 - z) ^ 2 / (1 + z + z ^ 2)‖ < 1.005 := by
    set P2 := gadd (gadd (S2, 0) (gsc (-2 * S1) gC)) c2; set P2p := gadd (-2 * S1, 0) (gsc 2 gC)
    have hP2_eq : ‖(1 - c) ^ 2‖ = ‖(P2.1 : ℂ) + (P2.2 : ℂ) * I‖ / S ^ 2 := by
      have : (P2.1 : ℂ) + (P2.2 : ℂ) * I = (S : ℂ) ^ 2 * (1 - c) ^ 2 := by dsimp [P2]; simp only [gadd_C, gsc_C, hc1C, hc2C]; dsimp [S1, S2]; push_cast; ring
      rw [this, norm_mul, show ‖(S : ℂ) ^ 2‖ = (S : ℝ) ^ 2 by rw [norm_pow, Complex.norm_natCast], mul_div_cancel_left₀ _ (sq_pos_of_pos hSr).ne']
    have hP2p_eq : ‖-2 + 2 * c‖ = ‖(P2p.1 : ℂ) + (P2p.2 : ℂ) * I‖ / S := by
      have : (P2p.1 : ℂ) + (P2p.2 : ℂ) * I = (S : ℂ) * (-2 + 2 * c) := by dsimp [P2p]; simp only [gadd_C, gsc_C, hc1C]; dsimp [S1]; push_cast; ring
      rw [this, norm_mul, Complex.norm_natCast, mul_div_cancel_left₀ _ hSr.ne']
    have hP2_ub : ‖(1 - z) ^ 2‖ ≤ ((gub P2 + gub P2p * rad + rad * rad : ℕ) : ℝ) / S ^ 2 := by
      have h1 := norm_add_le ((1 - c) ^ 2 + (-2 + 2 * c) * (z - c)) ((z - c) ^ 2)
      have h2 := norm_add_le ((1 - c) ^ 2) ((-2 + 2 * c) * (z - c))
      rw [show (1 - c) ^ 2 + (-2 + 2 * c) * (z - c) + (z - c) ^ 2 = (1 - z) ^ 2 by ring] at h1
      simp only [norm_mul, norm_pow] at h1 h2
      have hpa : ‖1 - c‖ ^ 2 ≤ (gub P2 : ℝ) / S ^ 2 := by rw [← norm_pow, hP2_eq]; exact div_le_div_of_nonneg_right (le_gub P2 hb1.1) (by positivity)
      have hpb : ‖-2 + 2 * c‖ ≤ (gub P2p : ℝ) / S := by rw [hP2p_eq]; exact div_le_div_of_nonneg_right (le_gub P2p hb1.2) hSr.le
      have hr2 : ‖z - c‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
      have hmid : ‖-2 + 2 * c‖ * ‖z - c‖ ≤ ((gub P2p : ℝ) / S) * ρ := mul_le_mul hpb hd (norm_nonneg _) (by positivity)
      rw [norm_pow]
      calc _ ≤ (gub P2 : ℝ) / S ^ 2 + ((gub P2p : ℝ) / S) * ρ + ρ ^ 2 := by linarith only [h1, h2, hpa, hmid, hr2]
        _ = _ := by dsimp [ρ]; push_cast; field_simp [hSr.ne']
    rw [norm_div, div_lt_iff₀ hD_pos]
    have hq : (1000 : ℝ) * (gub P2 + gub P2p * rad + rad * rad : ℕ) < 1005 * dc := by exact_mod_cast h12b.2
    calc _ ≤ ((gub P2 + gub P2p * rad + rad * rad : ℕ) : ℝ) / S ^ 2 := hP2_ub
      _ < 1.005 * ((dc : ℝ) / S ^ 2) := by rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (sq_pos_of_pos hSr)]; linarith
      _ ≤ 1.005 * ‖1 + z + z ^ 2‖ := mul_le_mul_of_nonneg_left hD_lb (by norm_num)
  refine ⟨norm_pos_iff.mp hD_pos, hf1, hf2, fun hf => ?_⟩
  subst hf
  set P3 := gadd (gadd (S4, 0) (gsc (7 * S3) gC)) (gadd (gsc (-7 * S1) c3) (gsc (-1) c4))
  set P3p := gadd (gadd (7 * S3, 0) (gsc (-21 * S1) c2)) (gsc (-4) c3)
  set P4 := gadd (gadd (gadd (S6, 0) (gsc (12 * S5) gC)) (gadd (gsc (-12 * S4) c2) (gsc (-56 * S3) c3)))
                 (gadd (gsc (-12 * S2) c4) (gadd (gsc (12 * S1) c5) c6))
  set P4p := gadd (gadd (12 * S5, 0) (gsc (-24 * S4) gC))
                  (gadd (gadd (gsc (-168 * S3) c2) (gsc (-48 * S2) c3)) (gadd (gsc (60 * S1) c4) (gsc 6 c5)))
  have hok' : (if gnsq P3 ≥ 10 ^ 54 || gnsq P3p ≥ 10 ^ 54 || gnsq P4 ≥ 10 ^ 54 || gnsq P4p ≥ 10 ^ 54 then false
      else decide (100 * (gub P3 + gub P3p * rad + 27 * rad * rad * S * S) * S * S < 142 * dc ^ 3) &&
           decide (100 * (gub P4 + gub P4p * rad + 387 * rad * rad * S * S * S * S) * S * S < 170 * dc ^ 4)) = true := by
    exact hok
  have hcond : ¬(gnsq P3 ≥ 10 ^ 54 || gnsq P3p ≥ 10 ^ 54 || gnsq P4 ≥ 10 ^ 54 || gnsq P4p ≥ 10 ^ 54) = true := by
    intro hc; rw [if_pos hc] at hok'; exact absurd hok' (by decide)
  rw [if_neg hcond] at hok'
  have h34b : ((gnsq P3 < 10 ^ 54 ∧ gnsq P3p < 10 ^ 54) ∧ gnsq P4 < 10 ^ 54) ∧ gnsq P4p < 10 ^ 54 := by
    simpa only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] using hcond
  have hok34 : 100 * (gub P3 + gub P3p * rad + 27 * rad * rad * S * S) * S * S < 142 * dc ^ 3 ∧
      100 * (gub P4 + gub P4p * rad + 387 * rad * rad * S * S * S * S) * S * S < 170 * dc ^ 4 := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hok'
  have hP3_c : ‖1 + 7 * c - 7 * c ^ 3 - c ^ 4‖ = ‖(P3.1 : ℂ) + (P3.2 : ℂ) * I‖ / S ^ 4 := by
    have : (P3.1 : ℂ) + (P3.2 : ℂ) * I = (S : ℂ) ^ 4 * (1 + 7 * c - 7 * c ^ 3 - c ^ 4) := by dsimp [P3]; simp only [gadd_C, gsc_C, hc1C, hc3C, hc4C]; dsimp [S1, S2, S3, S4]; push_cast; ring
    rw [this, norm_mul, norm_pow, Complex.norm_natCast, mul_div_cancel_left₀ _ (by positivity)]
  have hP3p_c : ‖7 - 21 * c ^ 2 - 4 * c ^ 3‖ = ‖(P3p.1 : ℂ) + (P3p.2 : ℂ) * I‖ / S ^ 3 := by
    have : (P3p.1 : ℂ) + (P3p.2 : ℂ) * I = (S : ℂ) ^ 3 * (7 - 21 * c ^ 2 - 4 * c ^ 3) := by dsimp [P3p]; simp only [gadd_C, gsc_C, hc2C, hc3C]; dsimp [S1, S2, S3]; push_cast; ring
    rw [this, norm_mul, norm_pow, Complex.norm_natCast, mul_div_cancel_left₀ _ (by positivity)]
  have hP4_c : ‖1 + 12 * c - 12 * c ^ 2 - 56 * c ^ 3 - 12 * c ^ 4 + 12 * c ^ 5 + c ^ 6‖ = ‖(P4.1 : ℂ) + (P4.2 : ℂ) * I‖ / S ^ 6 := by
    have : (P4.1 : ℂ) + (P4.2 : ℂ) * I = (S : ℂ) ^ 6 * (1 + 12 * c - 12 * c ^ 2 - 56 * c ^ 3 - 12 * c ^ 4 + 12 * c ^ 5 + c ^ 6) := by
      dsimp [P4]; simp only [gadd_C, gsc_C, hc1C, hc2C, hc3C, hc4C, hc5C, hc6C]; dsimp [S1, S2, S3, S4, S5, S6]; push_cast; ring
    rw [this, norm_mul, norm_pow, Complex.norm_natCast, mul_div_cancel_left₀ _ (by positivity)]
  have hP4p_c : ‖12 - 24 * c - 168 * c ^ 2 - 48 * c ^ 3 + 60 * c ^ 4 + 6 * c ^ 5‖ = ‖(P4p.1 : ℂ) + (P4p.2 : ℂ) * I‖ / S ^ 5 := by
    have : (P4p.1 : ℂ) + (P4p.2 : ℂ) * I = (S : ℂ) ^ 5 * (12 - 24 * c - 168 * c ^ 2 - 48 * c ^ 3 + 60 * c ^ 4 + 6 * c ^ 5) := by
      dsimp [P4p]; simp only [gadd_C, gsc_C, hc1C, hc2C, hc3C, hc4C, hc5C]; dsimp [S1, S2, S3, S4, S5]; push_cast; ring
    rw [this, norm_mul, norm_pow, Complex.norm_natCast, mul_div_cancel_left₀ _ (by positivity)]
  constructor
  · rw [norm_div, norm_pow, div_lt_iff₀ (pow_pos hD_pos 3)]
    have t3 := taylor_pow 3 hc_le hz; have t4 := taylor_pow 4 hc_le hz; norm_num at t3 t4
    have hrem : ‖(1 - z ^ 2) * (1 + 7 * z + z ^ 2) - (1 + 7 * c - 7 * c ^ 3 - c ^ 4) - (7 - 21 * c ^ 2 - 4 * c ^ 3) * (z - c)‖ ≤ 27 * ‖z - c‖ ^ 2 := by
      rw [show (1 - z ^ 2) * (1 + 7 * z + z ^ 2) - (1 + 7 * c - 7 * c ^ 3 - c ^ 4) - (7 - 21 * c ^ 2 - 4 * c ^ 3) * (z - c) =
        -7 * (z ^ 3 - c ^ 3 - 3 * c ^ 2 * (z - c)) - (z ^ 4 - c ^ 4 - 4 * c ^ 3 * (z - c)) by ring]
      have := norm_sub_le (-7 * (z ^ 3 - c ^ 3 - 3 * c ^ 2 * (z - c))) (z ^ 4 - c ^ 4 - 4 * c ^ 3 * (z - c))
      simp only [norm_mul, norm_neg, show ‖(7 : ℂ)‖ = 7 by norm_num] at this; linarith
    have hub : ‖(1 - z ^ 2) * (1 + 7 * z + z ^ 2)‖ ≤ ((gub P3 + gub P3p * rad + 27 * rad * rad * S * S : ℕ) : ℝ) / S ^ 4 := by
      have n1 := norm_add_le (1 + 7 * c - 7 * c ^ 3 - c ^ 4 + (7 - 21 * c ^ 2 - 4 * c ^ 3) * (z - c))
        ((1 - z ^ 2) * (1 + 7 * z + z ^ 2) - (1 + 7 * c - 7 * c ^ 3 - c ^ 4) - (7 - 21 * c ^ 2 - 4 * c ^ 3) * (z - c))
      have n2 := norm_add_le (1 + 7 * c - 7 * c ^ 3 - c ^ 4) ((7 - 21 * c ^ 2 - 4 * c ^ 3) * (z - c))
      rw [show (1 + 7 * c - 7 * c ^ 3 - c ^ 4 + (7 - 21 * c ^ 2 - 4 * c ^ 3) * (z - c)) +
        ((1 - z ^ 2) * (1 + 7 * z + z ^ 2) - (1 + 7 * c - 7 * c ^ 3 - c ^ 4) - (7 - 21 * c ^ 2 - 4 * c ^ 3) * (z - c)) =
        (1 - z ^ 2) * (1 + 7 * z + z ^ 2) by ring] at n1
      rw [norm_mul] at n2
      calc _ ≤ (gub P3 : ℝ) / S ^ 4 + ((gub P3p : ℝ) / S ^ 3) * ρ + 27 * ρ ^ 2 := by
            have h3a : ‖1 + 7 * c - 7 * c ^ 3 - c ^ 4‖ ≤ (gub P3 : ℝ) / S ^ 4 := by rw [hP3_c]; exact div_le_div_of_nonneg_right (le_gub P3 h34b.1.1.1) (by positivity)
            have h3b : ‖7 - 21 * c ^ 2 - 4 * c ^ 3‖ ≤ (gub P3p : ℝ) / S ^ 3 := by rw [hP3p_c]; exact div_le_div_of_nonneg_right (le_gub P3p h34b.1.1.2) (by positivity)
            have h3r : ‖z - c‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
            have h3m : ‖7 - 21 * c ^ 2 - 4 * c ^ 3‖ * ‖z - c‖ ≤ ((gub P3p : ℝ) / S ^ 3) * ρ := mul_le_mul h3b hd (norm_nonneg _) (by positivity)
            linarith only [n1, n2, hrem, h3a, h3m, h3r]
        _ = _ := by dsimp [ρ]; push_cast; field_simp [hSr.ne']
    have hq : (100 : ℝ) * (gub P3 + gub P3p * rad + 27 * rad * rad * S * S : ℕ) * S * S < 142 * dc ^ 3 := by exact_mod_cast hok34.1
    calc _ ≤ _ := hub
      _ < 1.42 * ((dc : ℝ) / S ^ 2) ^ 3 := by
          rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
          have hs6 : ((S : ℝ) ^ 2) ^ 3 = (S : ℝ) ^ 4 * (S * S) := by ring
          rw [hs6]; nlinarith [pow_pos hSr 4]
      _ ≤ 1.42 * ‖1 + z + z ^ 2‖ ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD_lb 3) (by norm_num)
  · rw [norm_div, norm_pow, div_lt_iff₀ (pow_pos hD_pos 4)]
    have t2 := taylor_pow 2 hc_le hz; have t3 := taylor_pow 3 hc_le hz; have t4 := taylor_pow 4 hc_le hz
    have t5 := taylor_pow 5 hc_le hz; have t6 := taylor_pow 6 hc_le hz; norm_num at t2 t3 t4 t5 t6
    set A := 1 + 12 * c - 12 * c ^ 2 - 56 * c ^ 3 - 12 * c ^ 4 + 12 * c ^ 5 + c ^ 6
    set B := 12 - 24 * c - 168 * c ^ 2 - 48 * c ^ 3 + 60 * c ^ 4 + 6 * c ^ 5
    set Z := 1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6
    have hrem : ‖Z - A - B * (z - c)‖ ≤ 387 * ‖z - c‖ ^ 2 := by
      set d2 := z ^ 2 - c ^ 2 - 2 * c * (z - c)
      set d3 := z ^ 3 - c ^ 3 - 3 * c ^ 2 * (z - c)
      set d4 := z ^ 4 - c ^ 4 - 4 * c ^ 3 * (z - c)
      set d5 := z ^ 5 - c ^ 5 - 5 * c ^ 4 * (z - c)
      set d6 := z ^ 6 - c ^ 6 - 6 * c ^ 5 * (z - c)
      have hid : Z - A - B * (z - c) = -12 * d2 - 56 * d3 - 12 * d4 + 12 * d5 + d6 := by
        dsimp only [Z, A, B, d2, d3, d4, d5, d6]; ring
      rw [hid]
      have n1 := norm_add_le (-12 * d2 - 56 * d3 - 12 * d4 + 12 * d5) d6
      have n2 := norm_add_le (-12 * d2 - 56 * d3 - 12 * d4) (12 * d5)
      have n3 := norm_sub_le (-12 * d2 - 56 * d3) (12 * d4)
      have n4 := norm_sub_le (-12 * d2) (56 * d3)
      simp only [norm_mul, norm_neg, show ‖(12 : ℂ)‖ = 12 by norm_num, show ‖(56 : ℂ)‖ = 56 by norm_num] at n1 n2 n3 n4
      linarith only [n1, n2, n3, n4, t2, t3, t4, t5, t6]
    have hub : ‖Z‖ ≤ ((gub P4 + gub P4p * rad + 387 * rad * rad * S * S * S * S : ℕ) : ℝ) / S ^ 6 := by
      have n1 := norm_add_le (A + B * (z - c)) (Z - A - B * (z - c))
      have n2 := norm_add_le A (B * (z - c))
      rw [show (A + B * (z - c)) + (Z - A - B * (z - c)) = Z by ring] at n1; rw [norm_mul] at n2
      calc _ ≤ (gub P4 : ℝ) / S ^ 6 + ((gub P4p : ℝ) / S ^ 5) * ρ + 387 * ρ ^ 2 := by
            have h4a : ‖A‖ ≤ (gub P4 : ℝ) / S ^ 6 := by dsimp [A]; rw [hP4_c]; exact div_le_div_of_nonneg_right (le_gub P4 h34b.1.2) (by positivity)
            have h4b : ‖B‖ ≤ (gub P4p : ℝ) / S ^ 5 := by dsimp [B]; rw [hP4p_c]; exact div_le_div_of_nonneg_right (le_gub P4p h34b.2) (by positivity)
            have h4r : ‖z - c‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
            have h4m : ‖B‖ * ‖z - c‖ ≤ ((gub P4p : ℝ) / S ^ 5) * ρ := mul_le_mul h4b hd (norm_nonneg _) (by positivity)
            linarith only [n1, n2, hrem, h4a, h4m, h4r]
        _ = _ := by dsimp [ρ]; push_cast; field_simp [hSr.ne']
    have hq : (100 : ℝ) * (gub P4 + gub P4p * rad + 387 * rad * rad * S * S * S * S : ℕ) * S * S < 170 * dc ^ 4 := by exact_mod_cast hok34.2
    calc _ ≤ _ := hub
      _ < 1.70 * ((dc : ℝ) / S ^ 2) ^ 4 := by
          rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
          have hs8 : ((S : ℝ) ^ 2) ^ 4 = (S : ℝ) ^ 6 * (S * S) := by ring
          have hq' : ((gub P4 + gub P4p * rad + 387 * rad * rad * S * S * S * S : ℕ) : ℝ) * S * S < 1.70 * dc ^ 4 := by linarith only [hq]
          rw [hs8]
          have hmul := mul_lt_mul_of_pos_right hq' (pow_pos hSr 6)
          linarith only [hmul]
      _ ≤ 1.70 * ‖1 + z + z ^ 2‖ ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD_lb 4) (by norm_num)
noncomputable def tmax (r : ℝ) : ℝ := if r < 1 then -log r / (3 * (1 - r)) else 1 / 3
lemma tmax_ge_third {r : ℝ} (hr0 : 0 < r) (_hr1 : r ≤ 1) : 1 / 3 ≤ tmax r := by
  dsimp [tmax]; split_ifs with h
  · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith [log_le_sub_one_of_pos hr0]
  · exact le_rfl
lemma tmax_le_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : tmax r ≤ 1 / (3 * r) := by
  dsimp [tmax]; split_ifs with h
  · rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have := log_le_sub_one_of_pos (inv_pos.mpr hr0); rw [log_inv] at this; field_simp [hr0.ne'] at this; linarith
  · rw [le_antisymm hr1 (not_lt.mp h)]; norm_num
lemma tmax_cont : ContinuousOn tmax (Set.Ioc 0 1) := by
  intro r hr
  by_cases h1 : r < 1
  · refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun t => -log t / (3 * (1 - t)))
      (((continuousAt_log hr.1.ne').neg.div (by fun_prop) (by linarith)).continuousWithinAt)
      (by filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1)] with t ht; simp [tmax, Set.mem_Iio.mp ht])
      (by simp [tmax, h1])
  · rw [le_antisymm hr.2 (not_lt.mp h1), Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨min (1 / 2) (3 * ε / 2), by positivity, fun t ht hd => ?_⟩
    rw [Real.dist_eq, abs_lt] at hd
    have hlo := tmax_ge_third ht.1 ht.2; have hhi := tmax_le_inv ht.1 ht.2
    rw [show tmax 1 = 1 / 3 by simp [tmax], Real.dist_eq, abs_of_nonneg (by linarith)]
    have hth : 1 / 2 < t := by linarith [min_le_left (1 / 2 : ℝ) (3 * ε / 2)]
    have : 1 / (3 * t) - 1 / 3 = (1 - t) / (3 * t) := by field_simp [ht.1.ne']
    calc tmax t - 1 / 3 ≤ (1 - t) / (3 * t) := by linarith
      _ ≤ (1 - t) / (3 * (1 / 2)) := div_le_div_of_nonneg_left (by linarith [ht.2]) (by norm_num) (by linarith)
      _ < (3 * ε / 2) / (3 * (1 / 2)) := div_lt_div_of_pos_right (by linarith [min_le_right (1 / 2 : ℝ) (3 * ε / 2)]) (by norm_num)
      _ = ε := by ring
lemma tmax_antitoneOn : AntitoneOn tmax (Set.Ioc 0 1) := by
  have hd : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt tmax ((-r⁻¹ * (3 * (1 - r)) - (-log r) * (-3)) / (3 * (1 - r)) ^ 2) r := fun r hr => by
    have h1 := ((hasDerivAt_log hr.1.ne').neg).div
      (show HasDerivAt (fun t : ℝ => 3 * (1 - t)) (-3) r by
        simpa [Pi.mul_def, Pi.sub_def] using (hasDerivAt_const r (3 : ℝ)).mul ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)))
      (by linarith [hr.2])
    exact h1.congr_of_eventuallyEq (by filter_upwards [isOpen_Iio.mem_nhds hr.2] with t ht; simp [tmax, Set.mem_Iio.mp ht])
  have hanti : AntitoneOn tmax (Set.Ioo 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) (tmax_cont.mono Set.Ioo_subset_Ioc_self)
      (fun r hr => (hd r (by simpa [interior_Ioo] using hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        have hr' : r ∈ Set.Ioo 0 1 := by simpa [interior_Ioo] using hr
        rw [(hd r hr').deriv]; apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
        have hlog := log_le_sub_one_of_pos (inv_pos.mpr hr'.1); rw [log_inv] at hlog
        have : -r⁻¹ * (3 * (1 - r)) = 3 * (1 - r⁻¹) := by field_simp [hr'.1.ne']; ring
        linarith)
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · exact le_trans (by simp [tmax]) (tmax_ge_third hx.1 hx.2)
  · exact hanti ⟨hx.1, lt_of_le_of_lt hxy hy1⟩ ⟨hy.1, hy1⟩ hxy
private lemma cexp_lip (u v : ℝ) : ‖Complex.exp (u * I) - Complex.exp (v * I)‖ ≤ |u - v| := by
  have h1 : Complex.exp (u * I) - Complex.exp (v * I) = Complex.exp (v * I) * (Complex.exp ((u - v) * I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
  have h2 : Complex.exp ((u - v) * I) - 1 = 2 * I * Complex.exp (((u - v) / 2) * I) * sin ((u - v) / 2) := by
    set w : ℝ := (u - v) / 2
    rw [show ((u : ℂ) - v) * I = ((2 * w : ℝ) : ℂ) * I by dsimp [w]; push_cast; ring,
      show ((u : ℂ) - v) / 2 * I = (w : ℂ) * I by dsimp [w]; push_cast; ring,
      exp_mul_I, exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [cos_two_mul', sin_two_mul]
    have hsc := sin_sq_add_cos_sq w
    have h2re : (2 : ℂ).re = 2 := by norm_num
    have h2im : (2 : ℂ).im = 0 := by norm_num
    apply Complex.ext <;> simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, Complex.one_re, Complex.one_im, I_re, I_im, h2re, h2im, mul_zero, mul_one, sub_zero, add_zero, zero_add] <;> nlinarith [hsc]
  rw [h1, h2]; simp only [norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_ofNat, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have hs := abs_sin_le_abs (x := (u - v) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  rw [show ‖Complex.exp (((u : ℂ) - v) / 2 * I)‖ = 1 by
    rw [show ((u : ℂ) - v) / 2 * I = (((u - v) / 2 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]]
  linarith
private lemma dist_sq_le (dx dy : ℕ) (h : dx * dx + dy * dy < 10 ^ 54) :
    (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 ≤ ((bsqrt (dx * dx + dy * dy) + 1 : ℕ) : ℝ) ^ 2 := by
  have hcast : ((dx * dx + dy * dy : ℕ) : ℝ) ≤ (((bsqrt (dx * dx + dy * dy) + 1) * (bsqrt (dx * dx + dy * dy) + 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (bsqrt_spec _ h).2.le
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  simpa only [sq, Nat.cast_add, Nat.cast_one] using hcast
private lemma natAbs_cast_eq_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
private lemma mul_exp_re_im (rm tm : ℝ) :
    ((rm : ℂ) * Complex.exp ((tm : ℂ) * I)).re = rm * cos tm ∧
    ((rm : ℂ) * Complex.exp ((tm : ℂ) * I)).im = rm * sin tm := by
  have he : (rm : ℂ) * Complex.exp ((tm : ℂ) * I) = ((rm * cos tm : ℝ) : ℂ) + ((rm * sin tm : ℝ) : ℂ) * I := by
    rw [exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  constructor <;> (rw [he]; simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add])
private lemma checkBoxExp_sound (a b ta tb S : ℕ) (hS : 0 < S) (ha0 : 0 < a)
    (hok : checkBoxExp a b ta tb S = true) {r θ : ℝ}
    (hra : (a : ℝ) / S ≤ r) (hrb : r ≤ (b : ℝ) / S) (hθ : θ = tmax r) :
    a < b ∧ b ≤ S ∧ tb ≤ ta ∧ ta ≤ 24000 ∧
    (tb : ℝ) / 10000 ≤ θ ∧ θ ≤ (ta : ℝ) / 10000 ∧ 0 < r ∧ r ≤ 1 := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hQ : (0 : ℝ) < Qs := by norm_num [Qs]
  dsimp only [checkBoxExp] at hok
  have hexp : (((((a < b ∧ b ≤ S) ∧ tb ≤ ta) ∧ ta ≤ 24000) ∧ eLoInt (3 * (S - a) * ta) (S * 10000) * a ≥ Qs * S) ∧
      (if b < S then eUbInt (3 * (S - b) * tb) (S * 10000) * b ≤ Qs * S else tb ≤ 3333)) := by
    by_cases hlt : b < S
    · simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢; exact hok
    · simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢; exact hok
  obtain ⟨⟨⟨⟨⟨hab, hbS⟩, htbta⟩, hta24⟩, helo⟩, heub⟩ := hexp
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hra
  have hr1 : r ≤ 1 := le_trans hrb ((div_le_one hSr).mpr (by exact_mod_cast hbS))
  have haS : a < S := lt_of_lt_of_le hab hbS
  have hθ_ub : θ ≤ (ta : ℝ) / 10000 := by
    rw [hθ]; refine le_trans (tmax_antitoneOn ⟨by positivity, (div_le_one hSr).mpr (by exact_mod_cast haS.le)⟩ ⟨hr0, hr1⟩ hra) ?_
    have hal : (a : ℝ) / S < 1 := (div_lt_one hSr).mpr (by exact_mod_cast haS : (a : ℝ) < S)
    dsimp [tmax]; rw [if_pos hal, div_le_iff₀ (by linarith only [hal])]
    have hge1 : 1 ≤ ((a : ℝ) / S) * exp (((3 * (S - a) * ta : ℕ) : ℝ) / ((S * 10000 : ℕ) : ℝ)) := by
      calc (1 : ℝ) ≤ (eLoInt (3 * (S - a) * ta) (S * 10000) * a : ℝ) / (Qs * S) := by rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast helo
        _ = ((a : ℝ) / S) * ((eLoInt (3 * (S - a) * ta) (S * 10000) : ℝ) / Qs) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (eLoInt_le_exp _ _ (by positivity)) (by positivity)
    have hlog := log_le_log (by norm_num) hge1
    rw [log_one, log_mul (by positivity) (exp_pos _).ne', log_exp] at hlog
    rw [show ((3 * (S - a) * ta : ℕ) : ℝ) / ((S * 10000 : ℕ) : ℝ) = (ta : ℝ) / 10000 * (3 * (1 - (a : ℝ) / S)) by push_cast [Nat.cast_sub haS.le]; field_simp [hSr.ne']] at hlog
    linarith only [hlog]
  have hθ_lb : (tb : ℝ) / 10000 ≤ θ := by
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab.le
    rw [hθ]; refine le_trans ?_ (tmax_antitoneOn ⟨hr0, hr1⟩ ⟨by positivity, (div_le_one hSr).mpr (by exact_mod_cast hbS)⟩ hrb)
    by_cases hlt1 : b < S
    · rw [if_pos hlt1] at heub
      have hbl : (b : ℝ) / S < 1 := (div_lt_one hSr).mpr (by exact_mod_cast hlt1 : (b : ℝ) < S)
      dsimp [tmax]; rw [if_pos hbl, le_div_iff₀ (by linarith only [hbl])]
      have hyn : 3 * (S - b) * tb ≤ 8 * (S * 10000) := by
        have h1 : 3 * (S - b) * tb ≤ 3 * S * 24000 := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.sub_le S b)) (le_trans htbta hta24)
        omega
      have hle1 : ((b : ℝ) / S) * exp (((3 * (S - b) * tb : ℕ) : ℝ) / ((S * 10000 : ℕ) : ℝ)) ≤ 1 := by
        calc _ ≤ ((b : ℝ) / S) * ((eUbInt (3 * (S - b) * tb) (S * 10000) : ℝ) / Qs) := mul_le_mul_of_nonneg_left (exp_le_eUbInt _ _ (by positivity) hyn) (by positivity)
          _ = (eUbInt (3 * (S - b) * tb) (S * 10000) * b : ℝ) / (Qs * S) := by ring
          _ ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast heub
      have hlog := log_le_log (by positivity) hle1
      rw [log_one, log_mul (by positivity) (exp_pos _).ne', log_exp] at hlog
      rw [show ((3 * (S - b) * tb : ℕ) : ℝ) / ((S * 10000 : ℕ) : ℝ) = (tb : ℝ) / 10000 * (3 * (1 - (b : ℝ) / S)) by push_cast [Nat.cast_sub hbS]; field_simp [hSr.ne']] at hlog
      linarith only [hlog]
    · rw [if_neg hlt1] at heub; rw [le_antisymm hbS (not_lt.mp hlt1), div_self hSr.ne']; dsimp [tmax]; simp
      have ht : (tb : ℝ) ≤ 3333 := by exact_mod_cast heub
      linarith only [ht]
  exact ⟨hab, hbS, htbta, hta24, hθ_lb, hθ_ub, hr0, hr1⟩
private lemma trig_bounds (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 6 / 5)
    (xl xh x2l x2h x3l x3h x4l x4h x5l x5h x6l x6h x7l x7h : ℕ)
    (hxl : (xl : ℝ) / Qs ≤ φ) (hxh : φ ≤ (xh : ℝ) / Qs)
    (hx2l : (x2l : ℝ) / Qs ≤ φ ^ 2) (hx2h : φ ^ 2 ≤ (x2h : ℝ) / Qs)
    (hx3l : (x3l : ℝ) / Qs ≤ φ ^ 3) (hx3h : φ ^ 3 ≤ (x3h : ℝ) / Qs)
    (hx4l : (x4l : ℝ) / Qs ≤ φ ^ 4) (hx4h : φ ^ 4 ≤ (x4h : ℝ) / Qs)
    (hx5l : (x5l : ℝ) / Qs ≤ φ ^ 5) (hx5h : φ ^ 5 ≤ (x5h : ℝ) / Qs)
    (hx6l : (x6l : ℝ) / Qs ≤ φ ^ 6) (hx6h : φ ^ 6 ≤ (x6h : ℝ) / Qs)
    (hx7l : (x7l : ℝ) / Qs ≤ φ ^ 7) (hx7h : φ ^ 7 ≤ (x7h : ℝ) / Qs)
    (hcle : (x2h + 1) / 2 + (x6h + 719) / 720 ≤ Qs + x4l / 24)
    (hsle : (x3h + 5) / 6 + (x7h + 5039) / 5040 ≤ xl + x5l / 120) :
    ((Qs + x4l / 24 - ((x2h + 1) / 2 + (x6h + 719) / 720) : ℕ) : ℝ) / Qs ≤ cos φ ∧
    cos φ ≤ ((Qs + (x4h + 23) / 24 - x2l / 2 - x6l / 720 + 110000 : ℕ) : ℝ) / Qs ∧
    ((xl + x5l / 120 - ((x3h + 5) / 6 + (x7h + 5039) / 5040) : ℕ) : ℝ) / Qs ≤ sin φ ∧
    sin φ ≤ ((xh + (x5h + 119) / 120 - x3l / 6 - x7l / 5040 + 15000 : ℕ) : ℝ) / Qs := by
  have hQ : (0 : ℝ) < Qs := by norm_num [Qs]
  have hdl : ∀ u d : ℕ, 0 < d → ((u / d : ℕ) : ℝ) / Qs ≤ ((u : ℝ) / Qs) / d := fun u d hd => by
    rw [div_div, mul_comm (Qs : ℝ), ← div_div]; exact div_le_div_of_nonneg_right (ndiv_le u d hd) hQ.le
  have hdc : ∀ u d : ℕ, 0 < d → ((u : ℝ) / Qs) / d ≤ (((u + d - 1) / d : ℕ) : ℝ) / Qs := fun u d hd => by
    rw [div_div, mul_comm (Qs : ℝ), ← div_div]; exact div_le_div_of_nonneg_right (le_ncdiv u d hd) hQ.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h6 := cos_ge_t6 hφ0
    have hsub : ((Qs + x4l / 24 - ((x2h + 1) / 2 + (x6h + 719) / 720) : ℕ) : ℝ) = Qs + (x4l / 24 : ℕ) - ((x2h + 1) / 2 : ℕ) - ((x6h + 719) / 720 : ℕ) := by
      rw [Nat.cast_sub hcle]; push_cast; ring
    have d1 : φ ^ 2 / 2 ≤ (((x2h + 1) / 2 : ℕ) : ℝ) / Qs := by
      have hc := hdc x2h 2 (by norm_num); rw [show x2h + 2 - 1 = x2h + 1 from rfl] at hc
      exact le_trans (by linarith only [hx2h]) hc
    have d2 : ((x4l / 24 : ℕ) : ℝ) / Qs ≤ φ ^ 4 / 24 :=
      le_trans (hdl x4l 24 (by norm_num)) (by linarith only [hx4l])
    have d3 : φ ^ 6 / 720 ≤ (((x6h + 719) / 720 : ℕ) : ℝ) / Qs := by
      have hc := hdc x6h 720 (by norm_num); rw [show x6h + 720 - 1 = x6h + 719 from rfl] at hc
      exact le_trans (by linarith only [hx6h]) hc
    have hcl_div : ((Qs + x4l / 24 - ((x2h + 1) / 2 + (x6h + 719) / 720) : ℕ) : ℝ) / Qs = 1 + ((x4l / 24 : ℕ) : ℝ) / Qs - (((x2h + 1) / 2 : ℕ) : ℝ) / Qs - (((x6h + 719) / 720 : ℕ) : ℝ) / Qs := by
      rw [hsub]; field_simp [hQ.ne']
    linarith only [h6, d1, d2, d3, hcl_div]
  · have h8 := cos_le_t8 hφ0
    have herr : φ ^ 8 / 40320 ≤ (110000 : ℝ) / Qs := by
      have hp8 : φ ^ 8 ≤ (6 / 5 : ℝ) ^ 8 := pow_le_pow_left₀ hφ0 hφ1 8
      have hnum : (6 / 5 : ℝ) ^ 8 / 40320 ≤ 110000 / (1000000000 : ℝ) := by norm_num
      dsimp [Qs]; linarith only [hp8, hnum]
    have d1 : ((x2l / 2 : ℕ) : ℝ) / Qs ≤ φ ^ 2 / 2 := le_trans (hdl x2l 2 (by norm_num)) (by linarith only [hx2l])
    have d2 : φ ^ 4 / 24 ≤ (((x4h + 23) / 24 : ℕ) : ℝ) / Qs := by
      have hc := hdc x4h 24 (by norm_num); rw [show x4h + 24 - 1 = x4h + 23 from rfl] at hc
      exact le_trans (by linarith only [hx4h]) hc
    have d3 : ((x6l / 720 : ℕ) : ℝ) / Qs ≤ φ ^ 6 / 720 := le_trans (hdl x6l 720 (by norm_num)) (by linarith only [hx6l])
    have h2b : ((x2l / 2 : ℕ) : ℝ) ≤ 0.72 * Qs := by
      have hp2 : φ ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hφ0 hφ1 2
      exact (div_le_iff₀ hQ).mp (le_trans d1 (by linarith only [hp2, (by norm_num : (6 / 5 : ℝ) ^ 2 / 2 = 0.72)] : φ ^ 2 / 2 ≤ 0.72))
    have h6b : ((x6l / 720 : ℕ) : ℝ) ≤ 0.01 * Qs := by
      have hp6 : φ ^ 6 ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ hφ0 hφ1 6
      exact (div_le_iff₀ hQ).mp (le_trans d3 (by linarith only [hp6, (by norm_num : (6 / 5 : ℝ) ^ 6 / 720 ≤ 0.01)] : φ ^ 6 / 720 ≤ 0.01))
    have h1 : x2l / 2 ≤ Qs + (x4h + 23) / 24 := by
      exact_mod_cast (by linarith only [h2b, hQ, Nat.cast_nonneg (α := ℝ) ((x4h + 23) / 24)] : ((x2l / 2 : ℕ) : ℝ) ≤ Qs + ((x4h + 23) / 24 : ℕ))
    have h2 : x6l / 720 ≤ Qs + (x4h + 23) / 24 - x2l / 2 := by
      have hsum : x2l / 2 + x6l / 720 ≤ Qs := by exact_mod_cast (by linarith only [h2b, h6b, hQ] : ((x2l / 2 : ℕ) : ℝ) + ((x6l / 720 : ℕ) : ℝ) ≤ Qs)
      exact Nat.le_sub_of_add_le (by rw [add_comm]; exact le_trans hsum (Nat.le_add_right _ _))
    have hsub : ((Qs + (x4h + 23) / 24 - x2l / 2 - x6l / 720 + 110000 : ℕ) : ℝ) = Qs + ((x4h + 23) / 24 : ℕ) - ((x2l / 2 : ℕ) : ℝ) - ((x6l / 720 : ℕ) : ℝ) + 110000 := by
      rw [Nat.cast_add, Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
    have hch_div : ((Qs + (x4h + 23) / 24 - x2l / 2 - x6l / 720 + 110000 : ℕ) : ℝ) / Qs = 1 + (((x4h + 23) / 24 : ℕ) : ℝ) / Qs - ((x2l / 2 : ℕ) : ℝ) / Qs - ((x6l / 720 : ℕ) : ℝ) / Qs + 110000 / Qs := by
      rw [hsub]; field_simp [hQ.ne']
    linarith only [h8, herr, d1, d2, d3, hch_div]
  · have h7 := sin_ge_t7 hφ0
    have hsub : ((xl + x5l / 120 - ((x3h + 5) / 6 + (x7h + 5039) / 5040) : ℕ) : ℝ) = xl + (x5l / 120 : ℕ) - ((x3h + 5) / 6 : ℕ) - ((x7h + 5039) / 5040 : ℕ) := by
      rw [Nat.cast_sub hsle]; push_cast; ring
    have d1 : φ ^ 3 / 6 ≤ (((x3h + 5) / 6 : ℕ) : ℝ) / Qs := by
      have hc := hdc x3h 6 (by norm_num); rw [show x3h + 6 - 1 = x3h + 5 from rfl] at hc
      exact le_trans (by linarith only [hx3h]) hc
    have d2 : ((x5l / 120 : ℕ) : ℝ) / Qs ≤ φ ^ 5 / 120 := le_trans (hdl x5l 120 (by norm_num)) (by linarith only [hx5l])
    have d3 : φ ^ 7 / 5040 ≤ (((x7h + 5039) / 5040 : ℕ) : ℝ) / Qs := by
      have hc := hdc x7h 5040 (by norm_num); rw [show x7h + 5040 - 1 = x7h + 5039 from rfl] at hc
      exact le_trans (by linarith only [hx7h]) hc
    have hsl_div : ((xl + x5l / 120 - ((x3h + 5) / 6 + (x7h + 5039) / 5040) : ℕ) : ℝ) / Qs = (xl : ℝ) / Qs + ((x5l / 120 : ℕ) : ℝ) / Qs - (((x3h + 5) / 6 : ℕ) : ℝ) / Qs - (((x7h + 5039) / 5040 : ℕ) : ℝ) / Qs := by
      rw [hsub]; field_simp [hQ.ne']
    linarith only [h7, hxl, d1, d2, d3, hsl_div]
  · have h9 := sin_le_t9 hφ0
    have herr : φ ^ 9 / 362880 ≤ (15000 : ℝ) / Qs := by
      have hp9 : φ ^ 9 ≤ (6 / 5 : ℝ) ^ 9 := pow_le_pow_left₀ hφ0 hφ1 9
      have hnum : (6 / 5 : ℝ) ^ 9 / 362880 ≤ 15000 / (1000000000 : ℝ) := by norm_num
      dsimp [Qs]; linarith only [hp9, hnum]
    have d1 : ((x3l / 6 : ℕ) : ℝ) / Qs ≤ φ ^ 3 / 6 := le_trans (hdl x3l 6 (by norm_num)) (by linarith only [hx3l])
    have d2 : φ ^ 5 / 120 ≤ (((x5h + 119) / 120 : ℕ) : ℝ) / Qs := by
      have hc := hdc x5h 120 (by norm_num); rw [show x5h + 120 - 1 = x5h + 119 from rfl] at hc
      exact le_trans (by linarith only [hx5h]) hc
    have d3 : ((x7l / 5040 : ℕ) : ℝ) / Qs ≤ φ ^ 7 / 5040 := le_trans (hdl x7l 5040 (by norm_num)) (by linarith only [hx7l])
    have hcomp : φ ^ 3 / 6 + φ ^ 7 / 5040 ≤ φ := by
      have h2p : φ ^ 2 ≤ 1.44 := le_trans (pow_le_pow_left₀ hφ0 hφ1 2) (by norm_num)
      have h6p : φ ^ 6 ≤ 3 := le_trans (pow_le_pow_left₀ hφ0 hφ1 6) (by norm_num)
      have m1 : φ * (φ ^ 2 / 6 + φ ^ 6 / 5040) ≤ φ * 1 := mul_le_mul_of_nonneg_left (by linarith only [h2p, h6p]) hφ0
      have meq : φ * (φ ^ 2 / 6 + φ ^ 6 / 5040) = φ ^ 3 / 6 + φ ^ 7 / 5040 := by ring
      linarith only [m1, meq]
    have hxsum : x3l / 6 + x7l / 5040 ≤ xh := by
      have h : ((x3l / 6 + x7l / 5040 : ℕ) : ℝ) / Qs ≤ (xh : ℝ) / Qs := by
        rw [Nat.cast_add, add_div]; linarith only [d1, d3, hcomp, hxh]
      exact_mod_cast (div_le_div_iff_of_pos_right hQ).mp h
    have hsub1 : x3l / 6 ≤ xh + (x5h + 119) / 120 := le_trans (Nat.le_add_right _ _) (le_trans hxsum (Nat.le_add_right _ _))
    have hsub2 : x7l / 5040 ≤ xh + (x5h + 119) / 120 - x3l / 6 :=
      Nat.le_sub_of_add_le (by rw [add_comm]; exact le_trans hxsum (Nat.le_add_right _ _))
    have hsub : ((xh + (x5h + 119) / 120 - x3l / 6 - x7l / 5040 + 15000 : ℕ) : ℝ) = xh + ((x5h + 119) / 120 : ℕ) - ((x3l / 6 : ℕ) : ℝ) - ((x7l / 5040 : ℕ) : ℝ) + 15000 := by
      rw [Nat.cast_add, Nat.cast_sub hsub2, Nat.cast_sub hsub1]; push_cast; ring
    have hsh_div : ((xh + (x5h + 119) / 120 - x3l / 6 - x7l / 5040 + 15000 : ℕ) : ℝ) / Qs = (xh : ℝ) / Qs + (((x5h + 119) / 120 : ℕ) : ℝ) / Qs - ((x3l / 6 : ℕ) : ℝ) / Qs - ((x7l / 5040 : ℕ) : ℝ) / Qs + 15000 / Qs := by
      rw [hsub]; field_simp [hQ.ne']
    linarith only [h9, herr, hxh, d1, d2, d3, hsh_div]
private lemma checkBoxTrig_sound (ta tb cl ch sl sh : ℕ) (htbta : tb ≤ ta) (hta24 : ta ≤ 24000)
    (ht : checkBoxTrig ta tb = some (cl, ch, sl, sh)) :
    (cl : ℝ) / Qs ≤ cos ((ta + tb : ℝ) / 40000) ∧ cos ((ta + tb : ℝ) / 40000) ≤ (ch : ℝ) / Qs ∧
    (sl : ℝ) / Qs ≤ sin ((ta + tb : ℝ) / 40000) ∧ sin ((ta + tb : ℝ) / 40000) ≤ (sh : ℝ) / Qs := by
  have hQ : (0 : ℝ) < Qs := by norm_num [Qs]
  set φ : ℝ := (ta + tb : ℝ) / 40000
  have hφ0 : 0 ≤ φ := div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
  have hφ1 : φ ≤ 6 / 5 := by
    have ht' : (ta + tb : ℝ) ≤ 48000 := by exact_mod_cast (by omega : ta + tb ≤ 48000)
    dsimp [φ]; linarith only [ht']
  have hpn : φ = ((ta + tb : ℕ) : ℝ) / 40000 := by dsimp [φ]; push_cast; ring
  have hqm : ∀ u v : ℕ, (((u * v) / Qs : ℕ) : ℝ) / Qs ≤ ((u : ℝ) / Qs) * ((v : ℝ) / Qs) := fun u v =>
    le_trans (div_le_div_of_nonneg_right (ndiv_le _ _ (by norm_num [Qs])) hQ.le) (by push_cast; ring_nf; exact le_rfl)
  have hqc : ∀ u v : ℕ, ((u : ℝ) / Qs) * ((v : ℝ) / Qs) ≤ (((u * v + Qs - 1) / Qs : ℕ) : ℝ) / Qs := fun u v =>
    le_trans (by push_cast; ring_nf; exact le_rfl) (div_le_div_of_nonneg_right (le_ncdiv _ _ (by norm_num [Qs])) hQ.le)
  have hn0 : ∀ u : ℕ, (0 : ℝ) ≤ (u : ℝ) / Qs := fun u => div_nonneg (Nat.cast_nonneg u) hQ.le
  unfold checkBoxTrig at ht; dsimp only at ht
  generalize hxl_eq : ((ta + tb) * Qs) / 40000 = xl at ht
  generalize hxh_eq : ((ta + tb) * Qs + 40000 - 1) / 40000 = xh at ht
  have hxl : (xl : ℝ) / Qs ≤ φ := by
    rw [← hxl_eq, hpn]; exact le_trans (div_le_div_of_nonneg_right (ndiv_le ((ta + tb) * Qs) 40000 (by norm_num)) hQ.le) (by push_cast; field_simp [hQ.ne']; exact le_rfl)
  have hxh : φ ≤ (xh : ℝ) / Qs := by
    rw [← hxh_eq, hpn]; exact le_trans (by push_cast; field_simp [hQ.ne']; exact le_rfl) (div_le_div_of_nonneg_right (le_ncdiv ((ta + tb) * Qs) 40000 (by norm_num)) hQ.le)
  generalize hx2l_eq : (xl * xl) / Qs = x2l at ht
  generalize hx2h_eq : (xh * xh + Qs - 1) / Qs = x2h at ht
  have hx2l : (x2l : ℝ) / Qs ≤ φ ^ 2 := by rw [← hx2l_eq, sq]; exact le_trans (hqm _ _) (mul_le_mul hxl hxl (hn0 _) hφ0)
  have hx2h : φ ^ 2 ≤ (x2h : ℝ) / Qs := by rw [← hx2h_eq, sq]; exact le_trans (mul_le_mul hxh hxh hφ0 (hn0 _)) (hqc _ _)
  generalize hx3l_eq : (x2l * xl) / Qs = x3l at ht
  generalize hx3h_eq : (x2h * xh + Qs - 1) / Qs = x3h at ht
  generalize hx4l_eq : (x2l * x2l) / Qs = x4l at ht
  generalize hx4h_eq : (x2h * x2h + Qs - 1) / Qs = x4h at ht
  have hx3l : (x3l : ℝ) / Qs ≤ φ ^ 3 := by rw [← hx3l_eq, pow_succ]; exact le_trans (hqm _ _) (mul_le_mul hx2l hxl (hn0 _) (pow_nonneg hφ0 2))
  have hx3h : φ ^ 3 ≤ (x3h : ℝ) / Qs := by rw [← hx3h_eq, pow_succ]; exact le_trans (mul_le_mul hx2h hxh hφ0 (hn0 _)) (hqc _ _)
  have hx4l : (x4l : ℝ) / Qs ≤ φ ^ 4 := by rw [← hx4l_eq, show φ ^ 4 = φ ^ 2 * φ ^ 2 by ring]; exact le_trans (hqm _ _) (mul_le_mul hx2l hx2l (hn0 _) (pow_nonneg hφ0 2))
  have hx4h : φ ^ 4 ≤ (x4h : ℝ) / Qs := by rw [← hx4h_eq, show φ ^ 4 = φ ^ 2 * φ ^ 2 by ring]; exact le_trans (mul_le_mul hx2h hx2h (pow_nonneg hφ0 2) (hn0 _)) (hqc _ _)
  generalize hx5l_eq : (x4l * xl) / Qs = x5l at ht
  generalize hx5h_eq : (x4h * xh + Qs - 1) / Qs = x5h at ht
  generalize hx6l_eq : (x4l * x2l) / Qs = x6l at ht
  generalize hx6h_eq : (x4h * x2h + Qs - 1) / Qs = x6h at ht
  have hx5l : (x5l : ℝ) / Qs ≤ φ ^ 5 := by rw [← hx5l_eq, pow_succ]; exact le_trans (hqm _ _) (mul_le_mul hx4l hxl (hn0 _) (pow_nonneg hφ0 4))
  have hx5h : φ ^ 5 ≤ (x5h : ℝ) / Qs := by rw [← hx5h_eq, pow_succ]; exact le_trans (mul_le_mul hx4h hxh hφ0 (hn0 _)) (hqc _ _)
  have hx6l : (x6l : ℝ) / Qs ≤ φ ^ 6 := by rw [← hx6l_eq, show φ ^ 6 = φ ^ 4 * φ ^ 2 by ring]; exact le_trans (hqm _ _) (mul_le_mul hx4l hx2l (hn0 _) (pow_nonneg hφ0 4))
  have hx6h : φ ^ 6 ≤ (x6h : ℝ) / Qs := by rw [← hx6h_eq, show φ ^ 6 = φ ^ 4 * φ ^ 2 by ring]; exact le_trans (mul_le_mul hx4h hx2h (pow_nonneg hφ0 2) (hn0 _)) (hqc _ _)
  generalize hx7l_eq : (x6l * xl) / Qs = x7l at ht
  generalize hx7h_eq : (x6h * xh + Qs - 1) / Qs = x7h at ht
  have hx7l : (x7l : ℝ) / Qs ≤ φ ^ 7 := by rw [← hx7l_eq, pow_succ]; exact le_trans (hqm _ _) (mul_le_mul hx6l hxl (hn0 _) (pow_nonneg hφ0 6))
  have hx7h : φ ^ 7 ≤ (x7h : ℝ) / Qs := by rw [← hx7h_eq, pow_succ]; exact le_trans (mul_le_mul hx6h hxh hφ0 (hn0 _)) (hqc _ _)
  clear hxl_eq hxh_eq hx2l_eq hx2h_eq hx3l_eq hx3h_eq hx4l_eq hx4h_eq hx5l_eq hx5h_eq hx6l_eq hx6h_eq hx7l_eq hx7h_eq
  split_ifs at ht with hpos
  all_goals try exact Option.noConfusion ht
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hpos
  simp only [Option.some.injEq, Prod.mk.injEq] at ht
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
  exact trig_bounds φ hφ0 hφ1 xl xh x2l x2h x3l x3h x4l x4h x5l x5h x6l x6h x7l x7h
    hxl hxh hx2l hx2h hx3l hx3h hx4l hx4h hx5l hx5h hx6l hx6h hx7l hx7h hpos.1.le hpos.2.le
private lemma checkBoxDist_sound (a b ta tb : ℕ) (cr ci : ℤ) (rad S : ℕ) (hS : 0 < S) (f34 : Bool)
    (cl ch sl sh : ℕ)
    (hab : a < b) (htbta : tb ≤ ta)
    (hcp_lo : (cl : ℝ) / Qs ≤ cos ((ta + tb : ℝ) / 40000))
    (hcp_hi : cos ((ta + tb : ℝ) / 40000) ≤ (ch : ℝ) / Qs)
    (hsp_lo : (sl : ℝ) / Qs ≤ sin ((ta + tb : ℝ) / 40000))
    (hsp_hi : sin ((ta + tb : ℝ) / 40000) ≤ (sh : ℝ) / Qs)
    (hok : checkBoxDist a b ta tb cr ci rad S f34 cl ch sl sh = true)
    {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hra : (a : ℝ) / S ≤ r) (hrb : r ≤ (b : ℝ) / S)
    (hθ_lb : (tb : ℝ) / 10000 ≤ θ) (hθ_ub : θ ≤ (ta : ℝ) / 10000) :
    1 + (r : ℂ) * Complex.exp (θ * I) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2 ≠ 0 ∧
    ‖(1 : ℂ) / (1 + (r : ℂ) * Complex.exp (θ * I) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2)‖ < 1.002 ∧
    ‖(1 - (r : ℂ) * Complex.exp (θ * I)) ^ 2 / (1 + (r : ℂ) * Complex.exp (θ * I) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2)‖ < 1.005 ∧
    (f34 = true →
      ‖(1 - ((r : ℂ) * Complex.exp (θ * I)) ^ 2) * (1 + 7 * ((r : ℂ) * Complex.exp (θ * I)) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2) / (1 + (r : ℂ) * Complex.exp (θ * I) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2) ^ 3‖ < 1.42 ∧
      ‖(1 + 12 * ((r : ℂ) * Complex.exp (θ * I)) - 12 * ((r : ℂ) * Complex.exp (θ * I)) ^ 2 - 56 * ((r : ℂ) * Complex.exp (θ * I)) ^ 3 - 12 * ((r : ℂ) * Complex.exp (θ * I)) ^ 4 + 12 * ((r : ℂ) * Complex.exp (θ * I)) ^ 5 + ((r : ℂ) * Complex.exp (θ * I)) ^ 6) / (1 + (r : ℂ) * Complex.exp (θ * I) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2) ^ 4‖ < 1.70) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hQ : (0 : ℝ) < Qs := by norm_num [Qs]
  have hn0 : ∀ u : ℕ, (0 : ℝ) ≤ (u : ℝ) / Qs := fun u => div_nonneg (Nat.cast_nonneg u) hQ.le
  dsimp only [checkBoxDist] at hok
  split_ifs at hok with hdx
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_le] at hdx hok
  set rm : ℝ := (a + b : ℝ) / (2 * S); set tm : ℝ := (ta + tb : ℝ) / 20000; set φ : ℝ := (ta + tb : ℝ) / 40000
  have hzf : ∀ (u : ℤ), (zfdiv u Qs : ℝ) / Qs ≤ (u : ℝ) / Qs / Qs := fun u => by
    dsimp [zfdiv]; rw [div_le_div_iff_of_pos_right hQ]
    have : (u / (Qs : ℤ) : ℤ) * (Qs : ℤ) ≤ u := Int.ediv_mul_le u (by norm_num [Qs])
    have : ((u / (Qs : ℤ) : ℤ) : ℝ) * Qs ≤ u := by exact_mod_cast this
    rw [le_div_iff₀ hQ]; exact this
  have hzc : ∀ (u : ℤ), (u : ℝ) / Qs / Qs ≤ (zcdiv u Qs : ℝ) / Qs := fun u => by
    dsimp [zcdiv]; rw [div_le_div_iff_of_pos_right hQ]
    have : ((-u) / (Qs : ℤ) : ℤ) * (Qs : ℤ) ≤ -u := Int.ediv_mul_le (-u) (by norm_num [Qs])
    have : (((-u) / (Qs : ℤ) : ℤ) : ℝ) * Qs ≤ -u := by exact_mod_cast this
    rw [div_le_iff₀ hQ]; push_cast; linarith only [this]
  set cml : ℤ := zfdiv ((cl : ℤ) * cl - (sh : ℤ) * sh) Qs; set cmh : ℤ := zcdiv ((ch : ℤ) * ch - (sl : ℤ) * sl) Qs
  set sml : ℕ := (2 * cl * sl) / Qs; set smh : ℕ := (2 * ch * sh + Qs - 1) / Qs
  have hcos_nn : 0 ≤ cos φ := le_trans (hn0 cl) hcp_lo
  have hsin_nn : 0 ≤ sin φ := le_trans (hn0 sl) hsp_lo
  have hcm_lo : (cml : ℝ) / Qs ≤ cos tm := by
    rw [show tm = 2 * φ by dsimp [tm, φ]; ring, cos_two_mul']
    have h1 := mul_le_mul hcp_lo hcp_lo (hn0 cl) hcos_nn
    have h2 := mul_le_mul hsp_hi hsp_hi hsin_nn (le_trans hsin_nn hsp_hi)
    refine le_trans (hzf _) ?_; push_cast; rw [sub_div, sub_div]
    have hm1 : ((cl : ℝ) * cl) / Qs / Qs = ((cl : ℝ) / Qs) * ((cl : ℝ) / Qs) := by ring
    have hm2 : ((sh : ℝ) * sh) / Qs / Qs = ((sh : ℝ) / Qs) * ((sh : ℝ) / Qs) := by ring
    linarith only [h1, h2, hm1, hm2]
  have hcm_hi : cos tm ≤ (cmh : ℝ) / Qs := by
    rw [show tm = 2 * φ by dsimp [tm, φ]; ring, cos_two_mul']
    have h1 := mul_le_mul hcp_hi hcp_hi hcos_nn (le_trans hcos_nn hcp_hi)
    have h2 := mul_le_mul hsp_lo hsp_lo (hn0 sl) hsin_nn
    refine le_trans ?_ (hzc _); push_cast; rw [sub_div, sub_div]
    have hm1 : ((ch : ℝ) * ch) / Qs / Qs = ((ch : ℝ) / Qs) * ((ch : ℝ) / Qs) := by ring
    have hm2 : ((sl : ℝ) * sl) / Qs / Qs = ((sl : ℝ) / Qs) * ((sl : ℝ) / Qs) := by ring
    linarith only [h1, h2, hm1, hm2]
  have hsm_lo : (sml : ℝ) / Qs ≤ sin tm := by
    rw [show tm = 2 * φ by dsimp [tm, φ]; ring, sin_two_mul]
    calc _ ≤ ((2 * cl * sl : ℕ) : ℝ) / Qs / Qs := div_le_div_of_nonneg_right (ndiv_le _ _ (by norm_num [Qs])) hQ.le
      _ = 2 * ((sl : ℝ) / Qs) * ((cl : ℝ) / Qs) := by push_cast; ring
      _ ≤ 2 * sin φ * cos φ := mul_le_mul (mul_le_mul_of_nonneg_left hsp_lo (by norm_num)) hcp_lo (hn0 cl) (by linarith only [hsin_nn])
  have hsm_hi : sin tm ≤ (smh : ℝ) / Qs := by
    rw [show tm = 2 * φ by dsimp [tm, φ]; ring, sin_two_mul]
    calc 2 * sin φ * cos φ ≤ 2 * ((sh : ℝ) / Qs) * ((ch : ℝ) / Qs) := mul_le_mul (mul_le_mul_of_nonneg_left hsp_hi (by norm_num)) hcp_hi hcos_nn (by linarith only [hsin_nn, hsp_hi])
      _ = ((2 * ch * sh : ℕ) : ℝ) / Qs / Qs := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_ncdiv _ _ (by norm_num [Qs])) hQ.le
  set c : ℂ := ((cr : ℂ) + (ci : ℂ) * I) / (S : ℂ)
  set rm2 : ℤ := a + b; set Qi : ℤ := (Qs : ℤ)
  set dx := max (rm2 * cml - 2 * Qi * cr).natAbs (rm2 * cmh - 2 * Qi * cr).natAbs
  set dy := max (rm2 * (sml : ℤ) - 2 * Qi * ci).natAbs (rm2 * (smh : ℤ) - 2 * Qi * ci).natAbs
  set dist := bsqrt (dx * dx + dy * dy) + 1
  have hab_box : ∀ (x : ℝ) (xl xh : ℤ) (d : ℕ) (k : ℤ),
      (xl : ℝ) / Qs ≤ x → x ≤ (xh : ℝ) / Qs →
      max (rm2 * xl - 2 * Qi * k).natAbs (rm2 * xh - 2 * Qi * k).natAbs ≤ d →
      |rm * x - (k : ℝ) / S| ≤ (d : ℝ) / (2 * S * Qs) := fun x xl xh d k h1 h2 hd => by
    have hm : rm * x - (k : ℝ) / S = ((a + b : ℝ) * x - 2 * k) / (2 * S) := by dsimp [rm]; field_simp [hSr.ne']
    rw [hm, abs_div, abs_of_pos (by linarith only [hSr] : 0 < 2 * (S : ℝ)), show (d : ℝ) / (2 * S * Qs) = ((d : ℝ) / Qs) / (2 * S) by ring]
    refine div_le_div_of_nonneg_right ?_ (by linarith only [hSr])
    have ha1 : |((a + b : ℝ) * xl - 2 * Qs * k)| ≤ d := by
      have h : ((rm2 * xl - 2 * Qi * k).natAbs : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hd)
      rw [natAbs_cast_eq_abs] at h; dsimp [rm2, Qi] at h; push_cast at h; exact h
    have ha2 : |((a + b : ℝ) * xh - 2 * Qs * k)| ≤ d := by
      have h : ((rm2 * xh - 2 * Qi * k).natAbs : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hd)
      rw [natAbs_cast_eq_abs] at h; dsimp [rm2, Qi] at h; push_cast at h; exact h
    rw [abs_le] at ha1 ha2 ⊢
    have hab_nn : (0 : ℝ) ≤ a + b := add_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
    constructor
    · have g1 : -((d : ℝ) / Qs) ≤ (a + b : ℝ) * ((xl : ℝ) / Qs) - 2 * k := by
        have := div_le_div_of_nonneg_right ha1.1 hQ.le; field_simp [hQ.ne'] at this ⊢; linarith only [this]
      have g2 := mul_le_mul_of_nonneg_left h1 hab_nn; linarith only [g1, g2]
    · have g1 : (a + b : ℝ) * ((xh : ℝ) / Qs) - 2 * k ≤ (d : ℝ) / Qs := by
        have := div_le_div_of_nonneg_right ha2.2 hQ.le; field_simp [hQ.ne'] at this ⊢; linarith only [this]
      have g2 := mul_le_mul_of_nonneg_left h2 hab_nn; linarith only [g1, g2]
  have hre := hab_box (cos tm) cml cmh dx cr hcm_lo hcm_hi le_rfl
  have him := hab_box (sin tm) (sml : ℤ) (smh : ℤ) dy ci (by push_cast; exact hsm_lo) (by push_cast; exact hsm_hi) le_rfl
  have hrm_nn : 0 ≤ rm := div_nonneg (add_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)) (by linarith only [hSr])
  have hcre : c.re = (cr : ℝ) / S := by
    have : c = ((((cr : ℝ) / S : ℝ) : ℂ) + (((ci : ℝ) / S : ℝ) : ℂ) * I) := by dsimp [c]; push_cast; ring
    rw [this]; simp
  have hcim : c.im = (ci : ℝ) / S := by
    have : c = ((((cr : ℝ) / S : ℝ) : ℂ) + (((ci : ℝ) / S : ℝ) : ℂ) * I) := by dsimp [c]; push_cast; ring
    rw [this]; simp
  have hdist_m : ‖(rm : ℂ) * Complex.exp (tm * I) - c‖ ≤ (dist : ℝ) / (2 * S * Qs) := by
    have hden_pos : 0 < 2 * (S : ℝ) * Qs := mul_pos (mul_pos (by norm_num) hSr) hQ
    have hsq : ‖(rm : ℂ) * Complex.exp (tm * I) - c‖ ^ 2 ≤ ((dist : ℝ) / (2 * S * Qs)) ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, hcre, hcim, (mul_exp_re_im rm tm).1, (mul_exp_re_im rm tm).2, ← sq, ← sq]
      have hr2 : (rm * cos tm - (cr : ℝ) / S) ^ 2 ≤ ((dx : ℝ) / (2 * S * Qs)) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre 2
      have hi2 : (rm * sin tm - (ci : ℝ) / S) ^ 2 ≤ ((dy : ℝ) / (2 * S * Qs)) ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) him 2
      have hd2 : (dx : ℝ) ^ 2 + dy ^ 2 ≤ (dist : ℝ) ^ 2 := dist_sq_le dx dy hdx
      have hdiv : ((dx : ℝ) ^ 2 + dy ^ 2) / (2 * S * Qs) ^ 2 ≤ ((dist : ℝ) / (2 * S * Qs)) ^ 2 := by
        rw [div_pow]; exact div_le_div_of_nonneg_right hd2 (sq_nonneg _)
      rw [div_pow] at hr2 hi2; rw [add_div] at hdiv
      exact le_trans (add_le_add hr2 hi2) hdiv
    exact le_of_sq_le_sq hsq (div_nonneg (Nat.cast_nonneg dist) hden_pos.le)
  have hrad : ‖(r : ℂ) * Complex.exp (θ * I) - c‖ ≤ (rad : ℝ) / S := by
    have h1 : ‖(r : ℂ) * Complex.exp (θ * I) - (rm : ℂ) * Complex.exp (tm * I)‖ ≤ (b - a : ℝ) / (2 * S) + rm * ((ta - tb : ℝ) / 20000) := by
      rw [show (r : ℂ) * Complex.exp (θ * I) - (rm : ℂ) * Complex.exp (tm * I) = ((r - rm : ℝ) : ℂ) * Complex.exp (θ * I) + (rm : ℂ) * (Complex.exp (θ * I) - Complex.exp (tm * I)) by push_cast; ring]
      have ht := norm_add_le (((r - rm : ℝ) : ℂ) * Complex.exp (θ * I)) ((rm : ℂ) * (Complex.exp (θ * I) - Complex.exp (tm * I)))
      simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one, abs_of_nonneg hrm_nn] at ht
      have hrl : |r - rm| ≤ (b - a : ℝ) / (2 * S) := by rw [abs_le]; dsimp only [rm]; constructor <;> linarith only [hra, hrb, show ((b : ℝ) - a) / (2 * S) = (b : ℝ) / S - (a + b) / (2 * S) by ring, show ((b : ℝ) - a) / (2 * S) = (a + b) / (2 * S) - (a : ℝ) / S by ring]
      have htl : |θ - tm| ≤ (ta - tb : ℝ) / 20000 := by rw [abs_le]; dsimp only [tm]; constructor <;> linarith only [hθ_lb, hθ_ub, show ((ta : ℝ) - tb) / 20000 = (ta : ℝ) / 10000 - (ta + tb) / 20000 by ring, show ((ta : ℝ) - tb) / 20000 = (ta + tb) / 20000 - (tb : ℝ) / 10000 by ring]
      have hlip := mul_le_mul_of_nonneg_left (le_trans (cexp_lip θ tm) htl) hrm_nn
      linarith only [ht, hrl, hlip]
    have hq : (20000 : ℝ) * (dist + Qs * (b - a)) + (a + b) * Qs * (ta - tb) ≤ 20000 * 2 * Qs * rad := by
      have : (20000 * (dist + Qs * (b - a)) + (a + b) * Qs * (ta - tb) : ℕ) ≤ 20000 * 2 * Qs * rad := hok.1
      have hcast : ((20000 * (dist + Qs * (b - a)) + (a + b) * Qs * (ta - tb) : ℕ) : ℝ) ≤ ((20000 * 2 * Qs * rad : ℕ) : ℝ) := by exact_mod_cast this
      push_cast [Nat.cast_sub hab.le, Nat.cast_sub htbta] at hcast; linarith only [hcast]
    have h2 : (dist : ℝ) / (2 * S * Qs) + (b - a : ℝ) / (2 * S) + rm * ((ta - tb : ℝ) / 20000) ≤ (rad : ℝ) / S := by
      dsimp only [rm]; field_simp [hSr.ne', hQ.ne']; linarith only [hq]
    linarith only [hdist_m, h1, h2, norm_sub_le_norm_sub_add_norm_sub ((r : ℂ) * Complex.exp (θ * I)) ((rm : ℂ) * Complex.exp (tm * I)) c]
  have hzn : ‖(r : ℂ) * Complex.exp (θ * I)‖ ≤ 1 := by rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_exp_ofReal_mul_I, mul_one]; exact hr1
  exact checkDisk_sound cr ci rad S hS f34 hok.2 hzn hrad
private lemma checkBox_sound (a b ta tb : ℕ) (cr ci : ℤ) (rad S : ℕ) (hS : 0 < S) (f34 : Bool)
    (hok : checkBox a b ta tb cr ci rad S f34 = true)
    {r θ : ℝ} (hra : (a : ℝ) / S ≤ r) (hrb : r ≤ (b : ℝ) / S) (ha0 : 0 < a) (hθ : θ = tmax r) :
    1 + (r : ℂ) * Complex.exp (θ * I) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2 ≠ 0 ∧
    ‖(1 : ℂ) / (1 + (r : ℂ) * Complex.exp (θ * I) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2)‖ < 1.002 ∧
    ‖(1 - (r : ℂ) * Complex.exp (θ * I)) ^ 2 / (1 + (r : ℂ) * Complex.exp (θ * I) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2)‖ < 1.005 ∧
    (f34 = true →
      ‖(1 - ((r : ℂ) * Complex.exp (θ * I)) ^ 2) * (1 + 7 * ((r : ℂ) * Complex.exp (θ * I)) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2) / (1 + (r : ℂ) * Complex.exp (θ * I) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2) ^ 3‖ < 1.42 ∧
      ‖(1 + 12 * ((r : ℂ) * Complex.exp (θ * I)) - 12 * ((r : ℂ) * Complex.exp (θ * I)) ^ 2 - 56 * ((r : ℂ) * Complex.exp (θ * I)) ^ 3 - 12 * ((r : ℂ) * Complex.exp (θ * I)) ^ 4 + 12 * ((r : ℂ) * Complex.exp (θ * I)) ^ 5 + ((r : ℂ) * Complex.exp (θ * I)) ^ 6) / (1 + (r : ℂ) * Complex.exp (θ * I) + ((r : ℂ) * Complex.exp (θ * I)) ^ 2) ^ 4‖ < 1.70) := by
  unfold checkBox at hok
  cases he : checkBoxExp a b ta tb S with
  | false => simp [he] at hok
  | true =>
    simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨hab, _, htbta, hta24, hθ_lb, hθ_ub, hr0, hr1⟩ := checkBoxExp_sound a b ta tb S hS ha0 he hra hrb hθ
    cases ht : checkBoxTrig ta tb with
    | none => simp [ht] at hok
    | some v =>
      rcases v with ⟨cl, ch, sl, sh⟩
      simp only [ht] at hok
      obtain ⟨hc_lo, hc_hi, hs_lo, hs_hi⟩ := checkBoxTrig_sound ta tb cl ch sl sh htbta hta24 ht
      exact checkBoxDist_sound a b ta tb cr ci rad S hS f34 cl ch sl sh hab htbta hc_lo hc_hi hs_lo hs_hi hok hr0 hr1 hra hrb hθ_lb hθ_ub
private def d12List : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℤ × ℕ) :=
  [(100,212,23050,20563,-89,128,76),(212,300,20566,19421,-106,233,60),(300,380,19424,18645,-111,321,54),
   (380,463,18648,17999,-109,407,56),(463,558,18002,17391,-101,500,64),(558,677,17394,16763,-84,612,80),
   (677,839,16766,16069,-54,756,109),(839,1088,16072,15234,5,963,166),(1088,1521,15237,14167,131,1298,288),
   (1521,2000,14170,13305,345,1726,318)]
private def d34List : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℤ × ℕ) :=
  [(200,350,13308,11578,88,260,100),(350,623,11581,9866,233,427,179),(623,827,9869,9056,424,588,132),
   (827,982,9059,8577,575,698,100),(982,1106,8580,8251,696,778,81),(1106,1208,8254,8012,795,841,66),
   (1208,1297,8015,7822,880,891,58),(1297,1375,7825,7667,955,934,51),(1375,1448,7670,7530,1023,972,48),
   (1448,1518,7533,7407,1088,1008,46),(1518,1588,7410,7290,1152,1041,46),(1588,1652,7293,7188,1214,1073,42),
   (1652,1708,7191,7103,1269,1101,37),(1708,1759,7106,7028,1318,1126,34),(1759,1807,7031,6959,1364,1148,32),
   (1807,1852,6962,6897,1408,1169,30),(1852,1895,6900,6839,1449,1188,29),(1895,1937,6842,6784,1488,1207,28),
   (1937,1977,6787,6733,1527,1224,27),(1977,2019,6736,6681,1565,1242,28),(2019,2061,6684,6630,1604,1260,28),
   (2061,2105,6633,6578,1645,1278,29),(2105,2150,6581,6526,1687,1297,30),(2150,2198,6529,6471,1731,1316,32),
   (2198,2251,6474,6413,1778,1336,35),(2251,2309,6416,6351,1831,1359,38),(2309,2375,6354,6283,1890,1383,43),
   (2375,2450,6286,6208,1957,1411,49),(2450,2540,6211,6122,2035,1443,58),(2540,2650,6125,6021,2131,1481,70),
   (2650,2790,6024,5900,2251,1527,89),(2790,2976,5903,5750,2407,1586,117),(2976,3239,5753,5556,2624,1665,164),
   (3239,3638,5559,5296,2944,1776,247),(3638,4198,5299,4985,3411,1927,344),(4198,4831,4988,4690,3996,2100,387),
   (4831,5509,4693,4424,4642,2276,412),(5509,6220,4427,4186,5329,2448,430),(6220,6983,4189,3966,6060,2618,459),
   (6983,7846,3969,3752,6869,2792,516),(7846,8901,3755,3530,7824,2983,627),(8901,10000,3533,3332,8899,3181,650)]
private lemma d12_ok : d12List.all (fun t => checkBox t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 100000 false) = true := by decide
private lemma d34_ok : d34List.all (fun t => checkBox t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 10000 true) = true := by decide
private lemma arc1_ok : checkDisk 9965 832 835 10000 true = true := by decide
private lemma arc2_ok : checkDisk 9689 2474 835 10000 true = true := by decide
private def isCov : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℤ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => false
  | [t], a, b => decide (t.1 = a ∧ t.2.1 = b ∧ 0 < a)
  | t :: q :: rest, a, b => decide (t.1 = a ∧ t.2.1 = q.1 ∧ t.1 < t.2.1 ∧ 0 < a) && isCov (q :: rest) q.1 b
private lemma cov_of_isCov (l : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℤ × ℕ)) (a b S : ℕ) (_hS : 0 < S)
    (hc : isCov l a b = true) {x : ℝ} (hxa : (a : ℝ) / S ≤ x) (hxb : x ≤ (b : ℝ) / S) :
    ∃ t ∈ l, (t.1 : ℝ) / S ≤ x ∧ x ≤ (t.2.1 : ℝ) / S ∧ 0 < t.1 := by
  induction l generalizing a with
  | nil => simp [isCov] at hc
  | cons t rest ih =>
    cases rest with
    | nil =>
      simp only [isCov, decide_eq_true_eq] at hc
      exact ⟨t, List.mem_cons_self, by rw [hc.1]; exact hxa, by rw [hc.2.1]; exact hxb, by omega⟩
    | cons q rest' =>
      simp only [isCov, Bool.and_eq_true, decide_eq_true_eq] at hc
      by_cases hxt : x ≤ (t.2.1 : ℝ) / S
      · exact ⟨t, List.mem_cons_self, by rw [hc.1.1]; exact hxa, hxt, by omega⟩
      · obtain ⟨u, hu, h1, h2, h3⟩ := ih q.1 hc.2 (by rw [← hc.1.2.1]; linarith)
        exact ⟨u, List.mem_cons_of_mem _ hu, h1, h2, h3⟩
private lemma conj_symm {z : ℂ} (hf : 1 + starRingEnd ℂ z + (starRingEnd ℂ z) ^ 2 ≠ 0 ∧
    ‖(1 : ℂ) / (1 + starRingEnd ℂ z + (starRingEnd ℂ z) ^ 2)‖ < 1.002 ∧
    ‖(1 - starRingEnd ℂ z) ^ 2 / (1 + starRingEnd ℂ z + (starRingEnd ℂ z) ^ 2)‖ < 1.005 ∧
    ‖(1 - (starRingEnd ℂ z) ^ 2) * (1 + 7 * starRingEnd ℂ z + (starRingEnd ℂ z) ^ 2) / (1 + starRingEnd ℂ z + (starRingEnd ℂ z) ^ 2) ^ 3‖ < 1.42 ∧
    ‖(1 + 12 * starRingEnd ℂ z - 12 * (starRingEnd ℂ z) ^ 2 - 56 * (starRingEnd ℂ z) ^ 3 - 12 * (starRingEnd ℂ z) ^ 4 + 12 * (starRingEnd ℂ z) ^ 5 + (starRingEnd ℂ z) ^ 6) / (1 + starRingEnd ℂ z + (starRingEnd ℂ z) ^ 2) ^ 4‖ < 1.70) :
    1 + z + z ^ 2 ≠ 0 ∧ ‖(1 : ℂ) / (1 + z + z ^ 2)‖ < 1.002 ∧ ‖(1 - z) ^ 2 / (1 + z + z ^ 2)‖ < 1.005 ∧
    ‖(1 - z ^ 2) * (1 + 7 * z + z ^ 2) / (1 + z + z ^ 2) ^ 3‖ < 1.42 ∧
    ‖(1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6) / (1 + z + z ^ 2) ^ 4‖ < 1.70 := by
  have hD : starRingEnd ℂ (1 + z + z ^ 2) = 1 + starRingEnd ℂ z + (starRingEnd ℂ z) ^ 2 := by simp
  refine ⟨fun h => hf.1 (by rw [← hD, h, map_zero]),
    by rw [← norm_conj]; convert hf.2.1 using 2; simp only [map_div₀, map_one, hD],
    by rw [← norm_conj]; convert hf.2.2.1 using 2; simp only [map_div₀, map_pow, map_sub, map_one, hD],
    by rw [← norm_conj]; convert hf.2.2.2.1 using 2; simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hD],
    by rw [← norm_conj]; convert hf.2.2.2.2 using 2; simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hD]⟩
private lemma trivial_small {z : ℂ} (hz : ‖z‖ ≤ 0.02) :
    1 + z + z ^ 2 ≠ 0 ∧
    (‖z‖ ≤ 0.001 → ‖(1 : ℂ) / (1 + z + z ^ 2)‖ < 1.002 ∧ ‖(1 - z) ^ 2 / (1 + z + z ^ 2)‖ < 1.005) ∧
    ‖(1 - z ^ 2) * (1 + 7 * z + z ^ 2) / (1 + z + z ^ 2) ^ 3‖ < 1.42 ∧
    ‖(1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6) / (1 + z + z ^ 2) ^ 4‖ < 1.70 := by
  have hD : 1 - ‖z‖ - ‖z‖ ^ 2 ≤ ‖1 + z + z ^ 2‖ := by
    have h1 := norm_sub_le (1 + z + z ^ 2) (z + z ^ 2); rw [show 1 + z + z ^ 2 - (z + z ^ 2) = 1 by ring, norm_one] at h1
    have h2 := norm_add_le z (z ^ 2); rw [norm_pow] at h2; linarith
  have hDp : 0.979 < ‖1 + z + z ^ 2‖ := by nlinarith [norm_nonneg z]
  refine ⟨norm_pos_iff.mp (by linarith), fun h0 => ?_, ?_, ?_⟩
  · have hD0 : 0.99899 < ‖1 + z + z ^ 2‖ := by nlinarith [norm_nonneg z]
    refine ⟨by rw [norm_div, norm_one, div_lt_iff₀ (by linarith)]; linarith, ?_⟩
    rw [norm_div, norm_pow, div_lt_iff₀ (by linarith)]
    have := norm_sub_le (1 : ℂ) z; rw [norm_one] at this; nlinarith [norm_nonneg (1 - z), norm_nonneg z]
  · rw [norm_div, norm_pow, div_lt_iff₀ (by positivity)]
    have h1 := norm_sub_le (1 : ℂ) (z ^ 2); rw [norm_one, norm_pow] at h1
    have h2 := norm_add_le (1 + 7 * z) (z ^ 2); have h3 := norm_add_le (1 : ℂ) (7 * z)
    simp only [norm_one, norm_mul, norm_pow, show ‖(7 : ℂ)‖ = 7 by norm_num] at h2 h3
    rw [norm_mul]; have hmul := mul_le_mul h1 (by linarith : ‖1 + 7 * z + z ^ 2‖ ≤ 1 + 7 * ‖z‖ + ‖z‖ ^ 2) (norm_nonneg _) (by positivity)
    have hz2 : ‖z‖ ^ 2 ≤ 0.0004 := by nlinarith [norm_nonneg z]
    have hnum : (1 + ‖z‖ ^ 2) * (1 + 7 * ‖z‖ + ‖z‖ ^ 2) ≤ 1.15 := by nlinarith [norm_nonneg z]
    have hd3 : (0.979 : ℝ) ^ 3 ≤ ‖1 + z + z ^ 2‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hDp.le 3
    norm_num at hd3; linarith
  · rw [norm_div, norm_pow, div_lt_iff₀ (by positivity)]
    have hr0 := norm_nonneg z
    have a1 := norm_add_le (1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5) (z ^ 6)
    have a2 := norm_add_le (1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4) (12 * z ^ 5)
    have a3 := norm_sub_le (1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3) (12 * z ^ 4)
    have a4 := norm_sub_le (1 + 12 * z - 12 * z ^ 2) (56 * z ^ 3)
    have a5 := norm_sub_le (1 + 12 * z) (12 * z ^ 2); have a6 := norm_add_le (1 : ℂ) (12 * z)
    simp only [norm_one, norm_mul, norm_pow, show ‖(12 : ℂ)‖ = 12 by norm_num, show ‖(56 : ℂ)‖ = 56 by norm_num] at a1 a2 a3 a4 a5 a6
    have p2 := pow_le_pow_left₀ hr0 hz 2; have p3 := pow_le_pow_left₀ hr0 hz 3
    have p4 := pow_le_pow_left₀ hr0 hz 4; have p5 := pow_le_pow_left₀ hr0 hz 5; have p6 := pow_le_pow_left₀ hr0 hz 6
    have hd4 := pow_le_pow_left₀ (by norm_num) hDp.le 4
    norm_num at p2 p3 p4 p5 p6 hd4; linarith
lemma leComplexIneq {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hθ : |θ| ≤ tmax r) :
    let z := (r : ℂ) * Complex.exp (θ * I)
    1 + z + z ^ 2 ≠ 0 ∧ ‖(1 : ℂ) / (1 + z + z ^ 2)‖ < 1.002 ∧ ‖(1 - z) ^ 2 / (1 + z + z ^ 2)‖ < 1.005 ∧
    ‖(1 - z ^ 2) * (1 + 7 * z + z ^ 2) / (1 + z + z ^ 2) ^ 3‖ < 1.42 ∧
    ‖(1 + 12 * z - 12 * z ^ 2 - 56 * z ^ 3 - 12 * z ^ 4 + 12 * z ^ 5 + z ^ 6) / (1 + z + z ^ 2) ^ 4‖ < 1.70 := by
  intro z
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [z]; norm_num
  have h0_ub : tmax (1 / 1000 : ℝ) < 2.4 := by
    dsimp [tmax]; rw [if_pos (by norm_num), div_lt_iff₀ (by norm_num)]
    have h8 : (2.39 : ℝ) < exp (7 / 8 : ℝ) := by
      have := Real.sum_le_exp_of_nonneg (x := 7 / 8) (by norm_num) 6
      have hb : (2.39 : ℝ) < ∑ m ∈ Finset.range 6, (7 / 8 : ℝ) ^ m / (m.factorial : ℝ) := by norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have h1000 : (1000 : ℝ) < exp (2.4 * 3 * (1 - 1 / 1000)) :=
      calc (1000 : ℝ) < 2.39 ^ 8 := by norm_num
        _ < (exp (7 / 8 : ℝ)) ^ 8 := pow_lt_pow_left₀ h8 (by norm_num) (by omega)
        _ = exp 7 := by rw [← exp_nat_mul]; norm_num
        _ ≤ _ := exp_le_exp.mpr (by norm_num)
    have hlog := log_lt_log (by norm_num) h1000; rw [log_exp] at hlog
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, log_inv]; linarith
  let S' : Set ℂ := {w : ℂ | ‖w‖ ≤ 1 ∧ (‖w‖ ≤ 0.001 ∨ |w.arg| ≤ tmax ‖w‖)}
  have hS'_bdd : Bornology.IsBounded S' := (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun w hw => by simpa [Metric.mem_closedBall, dist_zero_right] using hw.1
  have htmax_cont_at : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ 1 → ContinuousAt (fun u : ℂ => tmax ‖u‖) w := fun w hw0 hw1 => by
    rcases eq_or_lt_of_le hw1 with heq | hlt
    · rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨min (1 / 2) (3 * ε / 2), by positivity, fun u hu => ?_⟩
      rw [dist_eq_norm] at hu
      have hnd : |‖u‖ - 1| < min (1 / 2) (3 * ε / 2) := by
        calc |‖u‖ - 1| = |‖u‖ - ‖w‖| := by rw [heq]
          _ ≤ ‖u - w‖ := abs_norm_sub_norm_le u w
          _ < min (1 / 2) (3 * ε / 2) := hu
      rw [abs_lt] at hnd; rw [heq, show tmax 1 = 1 / 3 by simp [tmax], Real.dist_eq]
      by_cases hu1 : ‖u‖ ≤ 1
      · have hposu : 0 < ‖u‖ := by linarith [min_le_left (1 / 2 : ℝ) (3 * ε / 2)]
        have hlo := tmax_ge_third hposu hu1; have hhi := tmax_le_inv hposu hu1
        rw [abs_of_nonneg (by linarith)]
        have h1 : 1 - ‖u‖ < 3 * ε / 2 := by linarith [min_le_right (1 / 2 : ℝ) (3 * ε / 2)]
        have h2 : 1 / 2 < ‖u‖ := by linarith [min_le_left (1 / 2 : ℝ) (3 * ε / 2)]
        have : 1 / (3 * ‖u‖) - 1 / 3 = (1 - ‖u‖) / (3 * ‖u‖) := by field_simp [hposu.ne']
        calc tmax ‖u‖ - 1 / 3 ≤ (1 - ‖u‖) / (3 * ‖u‖) := by linarith
          _ ≤ (1 - ‖u‖) / (3 * (1 / 2)) := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
          _ < (3 * ε / 2) / (3 * (1 / 2)) := div_lt_div_of_pos_right h1 (by norm_num)
          _ = ε := by ring
      · rw [show tmax ‖u‖ = 1 / 3 by simp [tmax, not_lt.mpr (le_of_not_ge hu1)], sub_self, abs_zero]; exact hε
    · exact (tmax_cont.continuousAt (Ioc_mem_nhds hw0 hlt)).comp continuous_norm.continuousAt
  have hS'_closed : IsClosed S' := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro w hw
    simp only [Set.mem_compl_iff, S', Set.mem_ofPred_eq, not_and, not_or, not_le] at hw
    by_cases h1 : 1 < ‖w‖
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with u hu h; exact not_lt.mpr h.1 hu
    · push Not at h1; obtain ⟨h001, harg⟩ := hw h1; have hw0 : 0 < ‖w‖ := lt_trans (by norm_num) h001
      by_cases hnslit : w ∈ slitPlane
      · have hopen := (continuousAt_arg hnslit).abs.sub (htmax_cont_at w hw0 h1) |>.eventually (Ioi_mem_nhds (sub_pos.mpr harg))
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h001, hopen] with u hu1 hu2 huS
        rcases huS.2 with hl | hr
        · linarith
        · have hu2' : 0 < |u.arg| - tmax ‖u‖ := hu2; linarith
      · rw [mem_slitPlane_iff] at hnslit; push Not at hnslit
        have hre : w.re < 0 := lt_of_le_of_ne hnslit.1 fun h0 => by
          have hz0 : ‖w‖ = 0 := by simp [Complex.norm_def, normSq_apply, h0, hnslit.2]
          linarith
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h001,
          (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre,
          (isOpen_lt Complex.continuous_im.abs (Complex.continuous_re.neg.div_const 2)).mem_nhds (by simp [hnslit.2]; linarith)] with u hu1 hure huim huS
        rcases huS.2 with hl | hr; · linarith
        have ht_le : tmax ‖u‖ < 2.4 := lt_of_le_of_lt (tmax_antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, huS.1⟩ (by norm_num at hu1 ⊢; linarith)) h0_ub
        have h24 : -0.8 < cos 2.4 := by have h := cos_ge_t6 (by norm_num : (0 : ℝ) ≤ 2.4); norm_num at h; linarith
        have hcos_ge : cos 2.4 ≤ cos |u.arg| := (strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [pi_gt_three]⟩ ⟨by norm_num, by linarith [pi_gt_three]⟩ (by linarith : |u.arg| ≤ 2.4))
        rw [cos_abs, Complex.cos_arg (by intro h; simp [h] at hu1; linarith)] at hcos_ge
        have hsq : ‖u‖ ^ 2 < (1.2 * (-u.re)) ^ 2 := by
          rw [← normSq_eq_norm_sq, normSq_apply]
          have : u.im ^ 2 < ((-u.re) / 2) ^ 2 := by simpa [sq_abs] using pow_lt_pow_left₀ huim (abs_nonneg _) (by norm_num : 2 ≠ 0)
          nlinarith
        have : ‖u‖ < 1.2 * (-u.re) := by nlinarith [norm_nonneg u]
        have : u.re / ‖u‖ < -0.8 := by rw [div_lt_iff₀ (by linarith : 0 < ‖u‖)]; linarith
        linarith
  have hfront : ∀ w ∈ frontier S',
      1 + w + w ^ 2 ≠ 0 ∧ ‖(1 : ℂ) / (1 + w + w ^ 2)‖ < 1.002 ∧ ‖(1 - w) ^ 2 / (1 + w + w ^ 2)‖ < 1.005 ∧
      ‖(1 - w ^ 2) * (1 + 7 * w + w ^ 2) / (1 + w + w ^ 2) ^ 3‖ < 1.42 ∧
      ‖(1 + 12 * w - 12 * w ^ 2 - 56 * w ^ 3 - 12 * w ^ 4 + 12 * w ^ 5 + w ^ 6) / (1 + w + w ^ 2) ^ 4‖ < 1.70 := by
    suffices hp : ∀ u ∈ frontier S', 0 ≤ u.arg →
        1 + u + u ^ 2 ≠ 0 ∧ ‖(1 : ℂ) / (1 + u + u ^ 2)‖ < 1.002 ∧ ‖(1 - u) ^ 2 / (1 + u + u ^ 2)‖ < 1.005 ∧
        ‖(1 - u ^ 2) * (1 + 7 * u + u ^ 2) / (1 + u + u ^ 2) ^ 3‖ < 1.42 ∧
        ‖(1 + 12 * u - 12 * u ^ 2 - 56 * u ^ 3 - 12 * u ^ 4 + 12 * u ^ 5 + u ^ 6) / (1 + u + u ^ 2) ^ 4‖ < 1.70 by
      intro w hw; by_cases ha : 0 ≤ w.arg; · exact hp w hw ha
      have hpre : conjCLE ⁻¹' S' = S' := by
        ext u; simp only [Set.mem_preimage, S', Set.mem_ofPred_eq, show conjCLE u = starRingEnd ℂ u from rfl, norm_conj]
        have : |(starRingEnd ℂ u).arg| = |u.arg| := by by_cases hu : u.arg = π <;> simp [arg_conj, hu]
        rw [this]
      have hcm : starRingEnd ℂ w ∈ frontier S' := by
        have hmem : w ∈ conjCLE.toHomeomorph ⁻¹' frontier S' := by
          rw [conjCLE.toHomeomorph.preimage_frontier S', show (conjCLE.toHomeomorph : ℂ → ℂ) = conjCLE from rfl, hpre]; exact hw
        exact hmem
      have hne : w.arg ≠ π := by linarith [pi_pos]
      exact conj_symm (hp _ hcm (by rw [arg_conj, if_neg hne]; linarith))
    intro u hu hua; have huS : u ∈ S' := hS'_closed.closure_eq ▸ hu.1
    by_cases h001 : ‖u‖ ≤ 0.001
    · have ht := trivial_small (by linarith : ‖u‖ ≤ 0.02); exact ⟨ht.1, (ht.2.1 h001).1, (ht.2.1 h001).2, ht.2.2.1, ht.2.2.2⟩
    push Not at h001
    have harg_le : u.arg ≤ tmax ‖u‖ := by have := huS.2.resolve_left (not_le.mpr h001); rwa [abs_of_nonneg hua] at this
    have hu_eq : u = (‖u‖ : ℂ) * Complex.exp (u.arg * I) := (norm_mul_exp_arg_mul_I u).symm
    by_cases h1 : ‖u‖ = 1
    · have hθ_le : u.arg ≤ 1 / 3 := by rwa [h1, show tmax 1 = 1 / 3 by simp [tmax]] at harg_le
      rw [hu_eq, h1, ofReal_one, one_mul]
      have harc : ∀ (t0 : ℝ) (cr ci : ℤ), |u.arg - t0| ≤ 1 / 12 → 0 ≤ t0 →
          ‖Complex.exp (t0 * I) - ((cr : ℂ) + (ci : ℂ) * I) / 10000‖ ≤ 1 / 10000 →
          ‖Complex.exp (u.arg * I) - ((cr : ℂ) + (ci : ℂ) * I) / 10000‖ ≤ 835 / 10000 := fun t0 cr ci hd0 _ hc0 => by
        have hl1 := cexp_lip u.arg t0
        have hl2 := norm_sub_le_norm_sub_add_norm_sub (Complex.exp (u.arg * I)) (Complex.exp (t0 * I)) (((cr : ℂ) + (ci : ℂ) * I) / 10000)
        linarith
      have hdisk_pt : ∀ (t0 : ℝ) (cr ci : ℤ), 0 ≤ t0 →
          ((cos t0 - (cr : ℝ) / 10000) ^ 2 + (sin t0 - (ci : ℝ) / 10000) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2) →
          ‖Complex.exp (t0 * I) - ((cr : ℂ) + (ci : ℂ) * I) / 10000‖ ≤ 1 / 10000 := fun t0 cr ci _ hsq => by
        have h : ‖Complex.exp (t0 * I) - ((cr : ℂ) + (ci : ℂ) * I) / 10000‖ ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := by
          rw [← normSq_eq_norm_sq, normSq_apply]; simp [exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; nlinarith [hsq]
        nlinarith [norm_nonneg (Complex.exp (t0 * I) - ((cr : ℂ) + (ci : ℂ) * I) / 10000)]
      by_cases hhalf : u.arg ≤ 1 / 6
      · have hres := checkDisk_sound 9965 832 835 10000 (by norm_num) true arc1_ok (by rw [norm_exp_ofReal_mul_I])
          (harc (1 / 12) 9965 832 (by rw [abs_le]; constructor <;> linarith) (by norm_num) (hdisk_pt (1 / 12) 9965 832 (by norm_num) (by
            have := cos_ge_t6 (by norm_num : (0 : ℝ) ≤ 1 / 12); have := cos_le_t4 (by norm_num : (0 : ℝ) ≤ 1 / 12)
            have := sin_ge_t3 (by norm_num : (0 : ℝ) ≤ 1 / 12); have := sin_le_t5 (by norm_num : (0 : ℝ) ≤ 1 / 12); norm_num at *; nlinarith)))
        exact ⟨hres.1, hres.2.1, hres.2.2.1, (hres.2.2.2 rfl).1, (hres.2.2.2 rfl).2⟩
      · have hres := checkDisk_sound 9689 2474 835 10000 (by norm_num) true arc2_ok (by rw [norm_exp_ofReal_mul_I])
          (harc (1 / 4) 9689 2474 (by rw [abs_le]; constructor <;> linarith) (by norm_num) (hdisk_pt (1 / 4) 9689 2474 (by norm_num) (by
            have := cos_ge_t6 (by norm_num : (0 : ℝ) ≤ 1 / 4); have := cos_le_t4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            have := sin_ge_t3 (by norm_num : (0 : ℝ) ≤ 1 / 4); have := sin_le_t5 (by norm_num : (0 : ℝ) ≤ 1 / 4); norm_num at *; nlinarith)))
        exact ⟨hres.1, hres.2.1, hres.2.2.1, (hres.2.2.2 rfl).1, (hres.2.2.2 rfl).2⟩
    have hlt1 : ‖u‖ < 1 := lt_of_le_of_ne huS.1 h1
    have harg_eq : u.arg = tmax ‖u‖ := by
      by_contra hne; have hlt_a := lt_of_le_of_ne harg_le hne
      have hnslit : u ∈ slitPlane := mem_slitPlane_iff_arg.mpr ⟨by
        have ht_le : tmax ‖u‖ < 2.4 := lt_of_le_of_lt (tmax_antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, huS.1⟩ (by norm_num at h001 ⊢; linarith)) h0_ub
        linarith [pi_gt_three], fun h0 => by simp [h0] at h001; linarith⟩
      have hsub := ((htmax_cont_at u (by linarith) huS.1).sub (continuousAt_arg hnslit).abs).eventually (Ioi_mem_nhds (show 0 < tmax ‖u‖ - |u.arg| by rw [abs_of_nonneg hua]; linarith))
      exact hu.2 (mem_interior_iff_mem_nhds.mpr (by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt1, hsub] with v hv1 hv2
        have hv2' : 0 < tmax ‖v‖ - |v.arg| := hv2
        exact ⟨hv1.le, Or.inr (by linarith)⟩))
    by_cases h02 : ‖u‖ ≤ 0.02
    · have ht := trivial_small h02
      obtain ⟨t, htm, hta, htb, htp⟩ := cov_of_isCov d12List 100 2000 100000 (by norm_num) (by decide) (x := ‖u‖) (by norm_num at h001 ⊢; linarith) (by norm_num at h02 ⊢; linarith)
      have hres := checkBox_sound t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 100000 (by norm_num) false (List.all_eq_true.mp d12_ok t htm) hta htb htp harg_eq
      rw [← hu_eq] at hres; exact ⟨hres.1, hres.2.1, hres.2.2.1, ht.2.2.1, ht.2.2.2⟩
    · push Not at h02
      obtain ⟨t, htm, hta, htb, htp⟩ := cov_of_isCov d34List 200 10000 10000 (by norm_num) (by decide) (x := ‖u‖) (by norm_num at h02 ⊢; linarith) (by norm_num; exact huS.1)
      have hres := checkBox_sound t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2 10000 (by norm_num) true (List.all_eq_true.mp d34_ok t htm) hta htb htp harg_eq
      rw [← hu_eq] at hres; exact ⟨hres.1, hres.2.1, hres.2.2.1, (hres.2.2.2 rfl).1, (hres.2.2.2 rfl).2⟩
  have hD_ne_S' : ∀ w ∈ S', 1 + w + w ^ 2 ≠ 0 := fun w hw h0 => by
    have hmul : w ^ 3 = 1 := by linear_combination (w - 1) * h0
    have hwn : ‖w‖ = 1 := by
      have hp : ‖w‖ ^ 3 = 1 := by rw [← norm_pow, hmul, norm_one]
      have hnn := norm_nonneg w
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖w‖ ^ 3 < 1 := by nlinarith [sq_nonneg ‖w‖]
        linarith
      · have : 1 < ‖w‖ ^ 3 := by nlinarith [sq_nonneg ‖w‖]
        linarith
    have harg : |w.arg| ≤ 1 / 3 := by have := hw.2.resolve_left (by rw [hwn]; norm_num); rwa [hwn, show tmax 1 = 1 / 3 by simp [tmax]] at this
    have h1 : w = Complex.exp (w.arg * I) := by simpa [hwn] using (norm_mul_exp_arg_mul_I w).symm
    have h2 : (1 + w + w ^ 2).re = 0 := by rw [h0]; simp
    rw [h1, exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h2
    have hre : 1 + cos w.arg + (cos w.arg ^ 2 - sin w.arg ^ 2) = 0 := by
      simp only [sq, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, Complex.one_re, mul_zero, mul_one, sub_zero, add_zero, zero_add] at h2
      linarith only [h2]
    have hcos_or : cos w.arg = 0 ∨ cos w.arg = -1 / 2 := by
      have hm : cos w.arg * (2 * cos w.arg + 1) = 0 := by nlinarith [sin_sq_add_cos_sq w.arg]
      rcases mul_eq_zero.mp hm with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hcos_lb : 1 / 2 ≤ cos w.arg := by
      rw [← cos_abs]; have h2t := cos_ge_t2 (abs_nonneg w.arg)
      have hsq : |w.arg| ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by nlinarith [abs_nonneg w.arg, harg]
      linarith
    rcases hcos_or with h | h <;> linarith
  have hzS' : z ∈ S' := by
    have hzn : ‖z‖ = r := by simp [z, abs_of_pos hr_pos]
    refine ⟨by rw [hzn]; exact hr1, Or.inr ?_⟩; rw [hzn]
    have harg_le : |z.arg| ≤ |θ| := by
      rw [show z = (r : ℂ) * Complex.exp (θ * I) from rfl, arg_real_mul _ hr_pos]
      by_cases hpi : |θ| ≤ π
      · rw [abs_le] at hpi; by_cases hlt : θ = -π
        · rw [hlt, show ((-π : ℝ) : ℂ) * I = -(I * (π : ℂ)) by push_cast; ring, Complex.exp_neg, show I * (π : ℂ) = (π : ℂ) * I by ring, Complex.exp_pi_mul_I]; simp [abs_of_pos pi_pos]
        · rw [exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [lt_of_le_of_ne hpi.1 (Ne.symm hlt)], hpi.2⟩]
      · exact le_trans (abs_arg_le_pi _) (le_of_lt (not_le.mp hpi))
    exact le_trans harg_le hθ
  have hmax : ∀ (f : ℂ → ℂ) (B : ℝ), (∀ w ∈ S', DifferentiableAt ℂ f w) → (∀ w ∈ frontier S', ‖f w‖ < B) → ‖f z‖ < B := fun f B hdiff hb => by
    have hfc : IsCompact (frontier S') := hS'_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hne : (frontier S').Nonempty := ⟨1, hS'_closed.closure_eq.symm ▸ ⟨by simp, Or.inr (by simp [tmax])⟩, fun hi => by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
      have hle : ‖(1 + ε / 2 : ℂ)‖ ≤ 1 := (hball (by simp [Metric.mem_ball, dist_eq_norm]; linarith [abs_of_pos hε])).1
      rw [show (1 + ε / 2 : ℂ) = ((1 + ε / 2 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle; linarith⟩
    obtain ⟨w0, hw0, hmaxw⟩ := hfc.exists_isMaxOn hne (fun w hw => (hdiff w (hS'_closed.closure_eq ▸ hw.1)).continuousAt.norm.continuousWithinAt)
    exact lt_of_le_of_lt (Complex.norm_le_of_forall_mem_frontier_norm_le hS'_bdd
      ⟨fun w hw => (hdiff w hw).differentiableWithinAt, fun w hw => (hdiff w (hS'_closed.closure_eq ▸ hw)).continuousAt.continuousWithinAt⟩
      (fun w hw => hmaxw hw) (hS'_closed.closure_eq.symm ▸ hzS')) (hb w0 hw0)
  exact ⟨hD_ne_S' z hzS',
    hmax _ 1.002 (fun w hw => (differentiableAt_const _).div (by fun_prop) (hD_ne_S' w hw)) (fun w hw => (hfront w hw).2.1),
    hmax _ 1.005 (fun w hw => (by fun_prop : DifferentiableAt ℂ (fun w => (1 - w) ^ 2) w).div (by fun_prop) (hD_ne_S' w hw)) (fun w hw => (hfront w hw).2.2.1),
    hmax _ 1.42 (fun w hw => (by fun_prop : DifferentiableAt ℂ (fun w => (1 - w ^ 2) * (1 + 7 * w + w ^ 2)) w).div (by fun_prop) (pow_ne_zero 3 (hD_ne_S' w hw))) (fun w hw => (hfront w hw).2.2.2.1),
    hmax _ 1.70 (fun w hw => (by fun_prop : DifferentiableAt ℂ (fun w => 1 + 12 * w - 12 * w ^ 2 - 56 * w ^ 3 - 12 * w ^ 4 + 12 * w ^ 5 + w ^ 6) w).div (by fun_prop) (pow_ne_zero 4 (hD_ne_S' w hw))) (fun w hw => (hfront w hw).2.2.2.2)⟩
end

section
open MeasureTheory Filter Topology
private lemma u_term_le_stirling {c : ℝ} (hc : 0 < c) {k p : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq : 0 < q)
    (hp : (p : ℝ) = 2 * q + 2 * k + 1) {w : ℝ} (hw : 0 < w) :
    (w ^ (-q) / (k.factorial : ℝ)) * (∫ y in (0 : ℝ)..(c * √w), y ^ p * exp (-y ^ 2)) ≤
    (c ^ (2 * q) / (2 * q)) * (√((k : ℝ) + 1) / √(2 * π)) := by
  let I : ℝ → ℝ := fun t => ∫ y in (0 : ℝ)..(c * √t), y ^ p * exp (-y ^ 2)
  let f : ℝ → ℝ := fun t => t ^ (-q) * I t
  have hI_nn : ∀ t, 0 ≤ t → 0 ≤ I t := fun t ht =>
    intervalIntegral.integral_nonneg (by positivity) fun y hy => mul_nonneg (pow_nonneg hy.1 p) (exp_pos _).le
  have hI_ub_small : ∀ t, 0 ≤ t → I t ≤ (c * √t) ^ (p + 1) := fun t ht => by
    calc I t ≤ ∫ y in (0 : ℝ)..(c * √t), (c * √t) ^ p :=
          intervalIntegral.integral_mono_on (by positivity)
            ((by fun_prop : Continuous fun y : ℝ => y ^ p * exp (-y ^ 2)).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun y hy => by
              calc y ^ p * exp (-y ^ 2) ≤ y ^ p * 1 := mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by nlinarith)) (pow_nonneg hy.1 _)
                _ = y ^ p := mul_one _
                _ ≤ (c * √t) ^ p := pow_le_pow_left₀ hy.1 hy.2 p
      _ = (c * √t) ^ (p + 1) := by simp [pow_succ]; ring
  have hI_int_inf : IntegrableOn (fun y : ℝ => y ^ p * exp (-y ^ 2)) (Set.Ioi 0) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have : (p : ℝ) = 2 * q + 2 * k + 1 := hp; linarith
    have h1 := integrableOn_rpow_mul_exp_neg_rpow (s := (p : ℝ)) (p := 2) (by linarith) (by norm_num)
    simpa [Real.rpow_natCast, Real.rpow_two] using h1
  let M_inf : ℝ := ∫ y in Set.Ioi (0 : ℝ), y ^ p * exp (-y ^ 2)
  have hI_ub_inf : ∀ t, 0 ≤ t → I t ≤ M_inf := fun t ht => by
    rw [show I t = ∫ y in Set.Ioc (0 : ℝ) (c * √t), y ^ p * exp (-y ^ 2) from
      intervalIntegral.integral_of_le (by positivity)]
    exact setIntegral_mono_set hI_int_inf
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => mul_nonneg (pow_nonneg hy.out.le p) (exp_pos _).le)
      (Eventually.of_forall fun y hy => hy.1)
  have hf_pos : 0 < f w := by
    have hIw : 0 < I w := by
      refine intervalIntegral.integral_pos (by positivity)
        (by fun_prop : Continuous fun y : ℝ => y ^ p * exp (-y ^ 2)).continuousOn
        (fun y hy => mul_nonneg (pow_nonneg hy.1.le p) (exp_pos _).le)
        ⟨c * √w, ⟨by positivity, le_rfl⟩, mul_pos (pow_pos (by positivity) p) (exp_pos _)⟩
    exact mul_pos (rpow_pos_of_pos hw _) hIw
  have hf_cont : ContinuousOn f (Set.Ioi 0) := by
    have hI_cont : Continuous I := by
      have hF : Continuous fun u : ℝ => ∫ y in (0 : ℝ)..u, y ^ p * exp (-y ^ 2) :=
        intervalIntegral.continuous_primitive (fun a b => (by fun_prop : Continuous fun y : ℝ => y ^ p * exp (-y ^ 2)).intervalIntegrable a b) 0
      exact hF.comp (continuous_const.mul continuous_sqrt)
    exact (continuousOn_id.rpow_const fun t ht => Or.inl (Set.mem_Ioi.mp ht).ne').mul hI_cont.continuousOn
  have hpow_eq : ∀ t : ℝ, 0 < t → t ^ (-q) * (√t) ^ (p + 1) = t ^ ((k : ℝ) + 1) := fun t ht => by
    rw [sqrt_eq_rpow, ← rpow_natCast (t ^ _), ← rpow_mul ht.le, ← rpow_add ht]; congr 1; push_cast; linarith
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < w ∧ f δ < f w := by
    have hlim : Tendsto (fun t : ℝ => c ^ (p + 1) * t ^ ((k : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ContinuousAt (fun t : ℝ => t ^ ((k : ℝ) + 1)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1))
      have ht : Tendsto (fun t : ℝ => t ^ ((k : ℝ) + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [zero_rpow (by positivity : (k : ℝ) + 1 ≠ 0)] using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using ht.const_mul (c ^ (p + 1))
    obtain ⟨δ, hδ0, hδw, hδlt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < w ∧ c ^ (p + 1) * δ ^ ((k : ℝ) + 1) < f w := by
      have hev := (hlim.eventually (gt_mem_nhds hf_pos)).and (Ioo_mem_nhdsGT hw)
      obtain ⟨δ, h1, h2⟩ := hev.exists; exact ⟨δ, h2.1, h2.2, h1⟩
    refine ⟨δ, hδ0, hδw, lt_of_le_of_lt ?_ hδlt⟩
    calc f δ ≤ δ ^ (-q) * (c * √δ) ^ (p + 1) := mul_le_mul_of_nonneg_left (hI_ub_small δ hδ0.le) (rpow_nonneg hδ0.le _)
      _ = c ^ (p + 1) * (δ ^ (-q) * (√δ) ^ (p + 1)) := by rw [mul_pow]; ring
      _ = c ^ (p + 1) * δ ^ ((k : ℝ) + 1) := by rw [hpow_eq δ hδ0]
  have hR_ex : ∃ R : ℝ, w < R ∧ f R < f w := by
    have hlim : Tendsto (fun t : ℝ => t ^ (-q) * M_inf) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hq).mul_const M_inf
    obtain ⟨R, hRlt, hRw⟩ := ((hlim.eventually (gt_mem_nhds hf_pos)).and (eventually_gt_atTop w)).exists
    exact ⟨R, hRw, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hI_ub_inf R (lt_trans hw hRw).le) (rpow_nonneg (lt_trans hw hRw).le _)) hRlt⟩
  obtain ⟨δ, hδ0, hδw, hfδ⟩ := hδ_ex
  obtain ⟨R, hwR, hfR⟩ := hR_ex
  obtain ⟨w0, hw0_mem, hw0_max⟩ := isCompact_Icc.exists_isMaxOn ⟨w, hδw.le, hwR.le⟩
    (hf_cont.mono fun t ht => lt_of_lt_of_le hδ0 ht.1)
  have hw0_pos : 0 < w0 := lt_of_lt_of_le hδ0 hw0_mem.1
  have hw0_oo : w0 ∈ Set.Ioo δ R := by
    refine ⟨lt_of_le_of_ne hw0_mem.1 ?_, lt_of_le_of_ne hw0_mem.2 ?_⟩
    · rintro rfl; exact absurd (hw0_max ⟨hδw.le, hwR.le⟩) (not_le.mpr hfδ)
    · rintro rfl; exact absurd (hw0_max ⟨hδw.le, hwR.le⟩) (not_le.mpr hfR)
  have hdI : HasDerivAt I ((c * √w0) ^ p * exp (-(c * √w0) ^ 2) * (c / (2 * √w0))) w0 := by
    have h1 : HasDerivAt (fun u : ℝ => ∫ y in (0 : ℝ)..u, y ^ p * exp (-y ^ 2))
        ((c * √w0) ^ p * exp (-(c * √w0) ^ 2)) (c * √w0) :=
      intervalIntegral.integral_hasDerivAt_right
        ((by fun_prop : Continuous fun y : ℝ => y ^ p * exp (-y ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun y : ℝ => y ^ p * exp (-y ^ 2)).stronglyMeasurableAtFilter _ _)
        (by fun_prop : Continuous fun y : ℝ => y ^ p * exp (-y ^ 2)).continuousAt
    have h2 : HasDerivAt (fun t : ℝ => c * √t) (c / (2 * √w0)) w0 := by
      simpa [div_eq_mul_inv, mul_div_assoc, mul_comm, mul_left_comm] using (hasDerivAt_sqrt hw0_pos.ne').const_mul c
    exact h1.comp w0 h2
  have hdf : HasDerivAt f ((-q) * w0 ^ (-q - 1) * I w0 + w0 ^ (-q) * ((c * √w0) ^ p * exp (-(c * √w0) ^ 2) * (c / (2 * √w0)))) w0 :=
    (hasDerivAt_rpow_const (Or.inl hw0_pos.ne')).mul hdI
  have hloc : IsLocalMax f w0 := hw0_max.isLocalMax (Icc_mem_nhds hw0_oo.1 hw0_oo.2)
  have hd0 := hloc.deriv_eq_zero; rw [hdf.deriv] at hd0
  have hI0 : I w0 = (c ^ (p + 1) / (2 * q)) * (√w0) ^ (p + 1) * exp (-(c ^ 2 * w0)) := by
    have hsq : (c * √w0) ^ 2 = c ^ 2 * w0 := by rw [mul_pow, sq_sqrt hw0_pos.le]
    have hne : w0 ^ (-q - 1) ≠ 0 := (rpow_pos_of_pos hw0_pos _).ne'
    have h1 : q * w0 ^ (-q - 1) * I w0 = w0 ^ (-q) * ((c * √w0) ^ p * exp (-(c ^ 2 * w0)) * (c / (2 * √w0))) := by
      rw [hsq] at hd0; linarith
    have hw_rel : w0 ^ (-q) / √w0 = w0 ^ (-q - 1) * √w0 := by
      rw [rpow_sub hw0_pos, rpow_one]
      field_simp [(sqrt_pos.mpr hw0_pos).ne', hw0_pos.ne']; exact (sq_sqrt hw0_pos.le).symm
    have h2 : q * w0 ^ (-q - 1) * I w0 = w0 ^ (-q - 1) * ((c ^ (p + 1) / 2) * (√w0) ^ (p + 1) * exp (-(c ^ 2 * w0))) := by
      rw [h1, mul_pow]
      have : (√w0) ^ p * √w0 = (√w0) ^ (p + 1) := by rw [pow_succ]
      calc _ = (w0 ^ (-q) / √w0) * ((c ^ (p + 1) / 2) * (√w0) ^ p * exp (-(c ^ 2 * w0))) := by rw [pow_succ]; ring
        _ = w0 ^ (-q - 1) * ((c ^ (p + 1) / 2) * ((√w0) ^ p * √w0) * exp (-(c ^ 2 * w0))) := by rw [hw_rel]; ring
        _ = _ := by rw [this]
    have h3 : q * I w0 = (c ^ (p + 1) / 2) * (√w0) ^ (p + 1) * exp (-(c ^ 2 * w0)) := mul_left_cancel₀ hne (by linarith)
    field_simp [hq.ne'] at h3 ⊢; linarith
  have hmax_pow : w0 ^ ((k : ℝ) + 1) * exp (-(c ^ 2 * w0)) ≤ (((k : ℝ) + 1) / c ^ 2) ^ (k + 1) * exp (-((k : ℝ) + 1)) := by
    let u := c ^ 2 * w0 / ((k : ℝ) + 1)
    have hu : 0 < u := by positivity
    have hlog := log_le_sub_one_of_pos hu
    have hmul : u * exp (-u) ≤ exp (-1) := by
      have := exp_le_exp.mpr hlog; rw [exp_log hu, exp_sub] at this
      rw [exp_neg, exp_neg, mul_inv_le_iff₀ (exp_pos u), inv_mul_eq_div, le_div_iff₀ (exp_pos 1)]
      rw [le_div_iff₀ (exp_pos 1)] at this; linarith
    have hp := pow_le_pow_left₀ (by positivity) hmul (k + 1)
    rw [mul_pow, ← exp_nat_mul, ← exp_nat_mul] at hp
    have hu_eq : u ^ (k + 1) * exp ((k + 1 : ℕ) * (-u)) = (c ^ 2 / ((k : ℝ) + 1)) ^ (k + 1) * (w0 ^ ((k : ℝ) + 1) * exp (-(c ^ 2 * w0))) := by
      dsimp only [u]; rw [show (k + 1 : ℕ) * (-(c ^ 2 * w0 / ((k : ℝ) + 1))) = -(c ^ 2 * w0) by push_cast; field_simp,
        show w0 ^ ((k : ℝ) + 1) = w0 ^ (k + 1) by rw [← rpow_natCast]; push_cast; rfl]
      rw [div_pow, div_pow, mul_pow]; field_simp
    rw [hu_eq] at hp
    have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (((k : ℝ) + 1) / c ^ 2) ^ (k + 1))
    rw [← mul_assoc, ← mul_pow, show ((k : ℝ) + 1) / c ^ 2 * (c ^ 2 / ((k : ℝ) + 1)) = 1 by field_simp, one_pow, one_mul] at this
    refine le_trans this (le_of_eq ?_); congr 2; push_cast; ring
  have hstirl : ((k : ℝ) + 1) ^ (k + 1) / ((k.factorial : ℝ) * exp ((k : ℝ) + 1)) ≤ √((k : ℝ) + 1) / √(2 * π) := by
    have hs := Stirling.sqrt_pi_le_stirlingSeq (Nat.succ_ne_zero k)
    rw [Stirling.stirlingSeq] at hs
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
    have hpos_d : 0 < √(2 * ((k + 1 : ℕ) : ℝ)) * ((((k + 1 : ℕ) : ℝ) / exp 1) ^ (k + 1)) := by positivity
    rw [le_div_iff₀ hpos_d] at hs
    have heq_p : (((k + 1 : ℕ) : ℝ) / exp 1) ^ (k + 1) = ((k : ℝ) + 1) ^ (k + 1) / exp ((k : ℝ) + 1) := by
      rw [div_pow, ← exp_nat_mul]; push_cast; simp
    rw [heq_p, hfac] at hs
    have hsq : √(2 * π) * √((k : ℝ) + 1) = √(2 * ((k + 1 : ℕ) : ℝ)) * √π := by
      rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]; congr 1; push_cast; ring
    have hmul : √π * (√(2 * ((k + 1 : ℕ) : ℝ)) * (((k : ℝ) + 1) ^ (k + 1) / exp ((k : ℝ) + 1))) ≤
        ((k : ℝ) + 1) * (k.factorial : ℝ) := hs
    have hpos_e : 0 < exp ((k : ℝ) + 1) := exp_pos _
    have hpos_s : 0 < √((k : ℝ) + 1) := sqrt_pos.mpr (by positivity)
    have h1 : √(2 * π) * √((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (k + 1) ≤
        ((k : ℝ) + 1) * (k.factorial : ℝ) * exp ((k : ℝ) + 1) := by
      rw [hsq]; have := mul_le_mul_of_nonneg_right hmul hpos_e.le
      calc _ = √π * (√(2 * ((k + 1 : ℕ) : ℝ)) * (((k : ℝ) + 1) ^ (k + 1) / exp ((k : ℝ) + 1))) * exp ((k : ℝ) + 1) := by
              field_simp [hpos_e.ne']
        _ ≤ _ := this
    have h2 : √(2 * π) * ((k : ℝ) + 1) ^ (k + 1) ≤ √((k : ℝ) + 1) * ((k.factorial : ℝ) * exp ((k : ℝ) + 1)) := by
      have heqk : (k : ℝ) + 1 = √((k : ℝ) + 1) * √((k : ℝ) + 1) := (mul_self_sqrt (by positivity)).symm
      exact le_of_mul_le_mul_left (by calc
        √((k : ℝ) + 1) * (√(2 * π) * ((k : ℝ) + 1) ^ (k + 1))
            = √(2 * π) * √((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (k + 1) := by ring
        _ ≤ ((k : ℝ) + 1) * (k.factorial : ℝ) * exp ((k : ℝ) + 1) := h1
        _ = √((k : ℝ) + 1) * (√((k : ℝ) + 1) * ((k.factorial : ℝ) * exp ((k : ℝ) + 1))) := by
            rw [← mul_assoc, ← heqk]; ring) hpos_s
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h2]
  calc (w ^ (-q) / (k.factorial : ℝ)) * I w = f w / (k.factorial : ℝ) := by dsimp [f]; ring
    _ ≤ f w0 / (k.factorial : ℝ) := div_le_div_of_nonneg_right (hw0_max ⟨hδw.le, hwR.le⟩) (by positivity)
    _ = (c ^ (p + 1) / (2 * q * k.factorial)) * (w0 ^ ((k : ℝ) + 1) * exp (-(c ^ 2 * w0))) := by
        dsimp only [f]; rw [hI0, ← hpow_eq w0 hw0_pos]; ring
    _ ≤ (c ^ (p + 1) / (2 * q * k.factorial)) * ((((k : ℝ) + 1) / c ^ 2) ^ (k + 1) * exp (-((k : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hmax_pow (by positivity)
    _ = (c ^ (2 * q) / (2 * q)) * (((k : ℝ) + 1) ^ (k + 1) / ((k.factorial : ℝ) * exp ((k : ℝ) + 1))) := by
        rw [exp_neg, div_pow, ← pow_mul]
        have hcp : c ^ (p + 1) / c ^ (2 * (k + 1)) = c ^ (2 * q) := by
          rw [← rpow_natCast c (p + 1), ← rpow_natCast c (2 * (k + 1)), ← rpow_sub hc]; congr 1; push_cast; linarith
        calc _ = (c ^ (p + 1) / c ^ (2 * (k + 1))) / (2 * q) * (((k : ℝ) + 1) ^ (k + 1) / ((k.factorial : ℝ) * exp ((k : ℝ) + 1))) := by ring
          _ = _ := by rw [hcp]
    _ ≤ (c ^ (2 * q) / (2 * q)) * (√((k : ℝ) + 1) / √(2 * π)) :=
        mul_le_mul_of_nonneg_left hstirl (by positivity)
private lemma ibp_gauss_zero {b : ℝ} (hb : 0 ≤ b) :
    ∫ y in (0 : ℝ)..b, exp (-y ^ 2) ≤ √π / 2 := by
  have heq : ∫ y in (0 : ℝ)..b, exp (-y ^ 2) = ∫ y in Set.Ioc (0 : ℝ) b, exp (-y ^ 2) :=
    intervalIntegral.integral_of_le hb
  have hint : IntegrableOn (fun y : ℝ => exp (-y ^ 2)) (Set.Ioi 0) := by
    simpa [one_mul] using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).integrableOn (s := Set.Ioi 0)
  have h1 : ∫ y in Set.Ioc (0 : ℝ) b, exp (-y ^ 2) ≤ ∫ y in Set.Ioi (0 : ℝ), exp (-y ^ 2) :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => (exp_pos _).le)
      (Eventually.of_forall fun _ hy => hy.1)
  have hhalf : ∫ y in Set.Ioi (0 : ℝ), exp (-y ^ 2) = √π / 2 := by
    have hg : ∫ y : ℝ, exp (-y ^ 2) = √π := by simpa using integral_gaussian (1 : ℝ)
    have hint_l : IntegrableOn (fun y : ℝ => exp (-y ^ 2)) (Set.Iic 0) := by
      simpa [one_mul] using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).integrableOn (s := Set.Iic 0)
    have hsplit : (∫ y : ℝ, exp (-y ^ 2)) = (∫ y in Set.Iic (0 : ℝ), exp (-y ^ 2)) + ∫ y in Set.Ioi (0 : ℝ), exp (-y ^ 2) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_l hint, Set.Iic_union_Ioi, setIntegral_univ]
    have hsym : ∫ y in Set.Iic (0 : ℝ), exp (-y ^ 2) = ∫ y in Set.Ioi (0 : ℝ), exp (-y ^ 2) := by
      rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
      have hneg := MeasureTheory.integral_neg_eq_self (f := (Set.Iio (0 : ℝ)).indicator fun y : ℝ => exp (-y ^ 2)) volume
      rw [← hneg]; congr 1; ext y; by_cases hy : 0 < y
      · simp [Set.indicator, hy, show -y < 0 by linarith]
      · simp [Set.indicator, hy, show ¬ (-y < 0) by linarith]
    linarith
  linarith
private lemma ibp_gauss_one (b : ℝ) :
    ∫ y in (0 : ℝ)..b, y * exp (-y ^ 2) = (1 - exp (-b ^ 2)) / 2 := by
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) b, HasDerivAt (fun t : ℝ => -exp (-t ^ 2) / 2) (y * exp (-y ^ 2)) y := fun y _ => by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
      have := hasDerivAt_pow (𝕜 := ℝ) 2 y; exact this.congr_deriv (by ring)
    have h2 := hsq.neg.exp.neg.div_const 2
    exact h2.congr_deriv (by simp only [Pi.neg_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun y : ℝ => y * exp (-y ^ 2)).intervalIntegrable _ _)]
  simp; ring
private lemma ibp_gauss_step (n : ℕ) (b : ℝ) :
    ∫ y in (0 : ℝ)..b, y ^ (n + 2) * exp (-y ^ 2) =
    ((n + 1 : ℝ) / 2) * (∫ y in (0 : ℝ)..b, y ^ n * exp (-y ^ 2)) - (1 / 2) * b ^ (n + 1) * exp (-b ^ 2) := by
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun t : ℝ => -(1 / 2) * t ^ (n + 1) * exp (-t ^ 2))
        (y ^ (n + 2) * exp (-y ^ 2) - ((n + 1 : ℝ) / 2) * (y ^ n * exp (-y ^ 2))) y := fun y _ => by
    have hp := (hasDerivAt_pow (𝕜 := ℝ) (n + 1) y).const_mul (-(1 / 2 : ℝ))
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y :=
      (hasDerivAt_pow (𝕜 := ℝ) 2 y).congr_deriv (by ring)
    have hprod := hp.mul hsq.neg.exp
    exact hprod.congr_deriv (by simp only [Nat.add_sub_cancel, Pi.neg_apply]; push_cast; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y : ℝ => y ^ (n + 2) * exp (-y ^ 2) - ((n + 1 : ℝ) / 2) * (y ^ n * exp (-y ^ 2))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun y : ℝ => y ^ (n + 2) * exp (-y ^ 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun y : ℝ => ((n + 1 : ℝ) / 2) * (y ^ n * exp (-y ^ 2))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hint
  simp only [zero_pow (Nat.succ_ne_zero n), mul_zero, zero_mul, sub_zero] at hint
  linarith
private def ibpG : ℕ → ℕ × ℕ
  | 0 => (17725, 20000)
  | 1 => (1, 2)
  | n + 2 => let p := ibpG n; ((n + 1) * p.1, 2 * p.2)
private def npowLo (bl : ℕ) : ℕ → ℕ
  | 0 => Qs
  | m + 1 => (npowLo bl m * bl) / Qs
private def ibpP (bl : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => Qs / 2
  | n + 2 => ((n + 1) * ibpP bl n) / 2 + npowLo bl (n + 1) / 2
private lemma sqrt_pi_lt : √π < 1.7725 := by
  have h1 : π < 1.7725 ^ 2 := by linarith [Real.pi_lt_d4]
  nlinarith [sq_sqrt pi_pos.le, sqrt_nonneg π]
private lemma ibp_gauss_le (n : ℕ) {b : ℝ} (hb : 0 ≤ b) {bl : ℕ} (hbl : (bl : ℝ) / Qs ≤ b) :
    ∫ y in (0 : ℝ)..b, y ^ n * exp (-y ^ 2) ≤
    ((ibpG n).1 : ℝ) / (ibpG n).2 - ((ibpP bl n : ℝ) / Qs) * exp (-b ^ 2) := by
  have hQ : (0 : ℝ) < Qs := by norm_num [Qs]
  have hnp : ∀ m, (npowLo bl m : ℝ) / Qs ≤ b ^ m := fun m => by
    induction m with
    | zero => simp [npowLo, div_self hQ.ne']
    | succ m ih =>
      dsimp only [npowLo]; rw [pow_succ]
      calc (((npowLo bl m * bl) / Qs : ℕ) : ℝ) / Qs
          ≤ ((npowLo bl m * bl : ℕ) : ℝ) / Qs / Qs :=
            div_le_div_of_nonneg_right (by rw [le_div_iff₀ hQ]; exact_mod_cast Nat.div_mul_le_self _ Qs) hQ.le
        _ = ((npowLo bl m : ℝ) / Qs) * ((bl : ℝ) / Qs) := by push_cast; ring
        _ ≤ b ^ m * b := mul_le_mul ih hbl (by positivity) (pow_nonneg hb m)
  have h2d : ∀ u : ℕ, ((u / 2 : ℕ) : ℝ) ≤ (u : ℝ) / 2 := fun u => by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; exact_mod_cast Nat.div_mul_le_self u 2
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simpa [ibpG, ibpP] using le_trans (ibp_gauss_zero hb) (by linarith [sqrt_pi_lt])
    | 1 =>
      rw [show (fun y : ℝ => y ^ 1 * exp (-y ^ 2)) = fun y => y * exp (-y ^ 2) by ext; ring, ibp_gauss_one]
      have hhalf : ((Qs / 2 : ℕ) : ℝ) / Qs ≤ 1 / 2 := by
        calc _ ≤ ((Qs : ℝ) / 2) / Qs := div_le_div_of_nonneg_right (h2d Qs) hQ.le
          _ = 1 / 2 := by field_simp [hQ.ne']
      dsimp only [ibpG, ibpP]; push_cast
      have := mul_le_mul_of_nonneg_right hhalf (exp_pos (-b ^ 2)).le; linarith
    | n + 2 =>
      rw [ibp_gauss_step]
      have hih := ih n (by omega)
      have hpl : (ibpP bl (n + 2) : ℝ) / Qs ≤ ((n + 1 : ℝ) / 2) * ((ibpP bl n : ℝ) / Qs) + (1 / 2) * b ^ (n + 1) := by
        dsimp only [ibpP]; rw [Nat.cast_add, add_div]
        have a1 := div_le_div_of_nonneg_right (h2d ((n + 1) * ibpP bl n)) hQ.le
        have a2 := div_le_div_of_nonneg_right (h2d (npowLo bl (n + 1))) hQ.le
        have a3 := hnp (n + 1)
        push_cast at a1
        have a1' : ((n : ℝ) + 1) * (ibpP bl n : ℝ) / 2 / Qs = ((n : ℝ) + 1) / 2 * ((ibpP bl n : ℝ) / Qs) := by ring
        have a2' : (npowLo bl (n + 1) : ℝ) / 2 / Qs = 1 / 2 * ((npowLo bl (n + 1) : ℝ) / Qs) := by ring
        rw [a1'] at a1; rw [a2'] at a2; linarith
      have hgeq : ((ibpG (n + 2)).1 : ℝ) / (ibpG (n + 2)).2 = ((n + 1 : ℝ) / 2) * (((ibpG n).1 : ℝ) / (ibpG n).2) := by
        dsimp only [ibpG]; push_cast; ring
      have hexp := mul_le_mul_of_nonneg_right hpl (exp_pos (-b ^ 2)).le
      have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) / 2)
      rw [hgeq]; linarith
private lemma ibp_gauss_inf_le (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∫ y in (0 : ℝ)..b, y ^ n * exp (-y ^ 2) ≤ ((ibpG n).1 : ℝ) / (ibpG n).2 := by
  have h := ibp_gauss_le n hb (bl := 0) (by simp; exact hb)
  have hnn : 0 ≤ ((ibpP 0 n : ℝ) / Qs) * exp (-b ^ 2) := by positivity
  linarith
private def betaStep (sa eub bl k : ℕ) : ℕ :=
  let g := ibpG (3 * k); let p := ibpP bl (3 * k)
  let den := k.factorial * sa ^ (k - 1)
  let hi := (g.1 * Qs * 1000 ^ (k - 1) + g.2 * den - 1) / (g.2 * den)
  let lo := (p * 1000 ^ (k - 1)) / (eub * den)
  hi - lo
private def checkBetaBox (sa sb eub : ℕ) : Bool :=
  let e1 := eUbInt (9 * sb * sb) 32000000
  if e1 * e1 > eub * Qs * Qs then false else
  let bl := (3 * sb * Qs) / 4000
  decide (betaStep sa eub bl 2 + betaStep sa eub bl 3 + betaStep sa eub bl 4 + betaStep sa eub bl 5 +
    betaStep sa eub bl 6 + betaStep sa eub bl 7 + betaStep sa eub bl 8 + betaStep sa eub bl 9 +
    betaStep sa eub bl 10 < 618870000)
private def betaList : List (ℕ × ℕ × ℕ) :=
  [(3346,3474,888),(3474,3587,1391),(3587,3698,2192),(3698,3816,3609),
   (3816,3953,6567),(3953,4136,15100),(4136,4430,62256),(4430,5000,1280167)]
private lemma beta_ok : betaList.all (fun t => checkBetaBox t.1 t.2.1 t.2.2) = true := by decide
private lemma betaStep_sound {sa sb eub bl k : ℕ} (hsa : 0 < sa) (heub : 0 < eub) (hk : 2 ≤ k)
    {w : ℝ} (hlo : (sa : ℝ) / 1000 ≤ √w) (hhi : √w ≤ (sb : ℝ) / 1000)
    (hbl : (bl : ℝ) / Qs ≤ (3 / 4 : ℝ) * (sb : ℝ) / 1000)
    (hexp_lb : 1 / (eub : ℝ) ≤ exp (-((3 / 4 : ℝ) * (sb : ℝ) / 1000) ^ 2)) :
    (1 / ((k.factorial : ℝ) * (√w) ^ (k - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2)) ≤
    (betaStep sa eub bl k : ℝ) / Qs := by
  have hQ : (0 : ℝ) < Qs := by norm_num [Qs]
  have hsw_pos : 0 < √w := lt_of_lt_of_le (by positivity) hlo
  set b : ℝ := (3 / 4 : ℝ) * (sb : ℝ) / 1000
  have hb0 : 0 ≤ b := by positivity
  have hmono' : ∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2) ≤ ∫ y in (0 : ℝ)..b, y ^ (3 * k) * exp (-y ^ 2) := by
    rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le hb0]
    exact setIntegral_mono_set
      ((by fun_prop : Continuous fun y : ℝ => y ^ (3 * k) * exp (-y ^ 2)).integrableOn_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy => mul_nonneg (pow_nonneg hy.1.le _) (exp_pos _).le)
      (Eventually.of_forall fun y hy => ⟨hy.1, le_trans hy.2 (by dsimp [b]; linarith)⟩)
  have hibp : ∫ y in (0 : ℝ)..b, y ^ (3 * k) * exp (-y ^ 2) ≤
      ((ibpG (3 * k)).1 : ℝ) / (ibpG (3 * k)).2 - ((ibpP bl (3 * k) : ℝ) / Qs) * (1 / (eub : ℝ)) :=
    le_trans (ibp_gauss_le (3 * k) hb0 hbl)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hexp_lb (by positivity)) _)
  have hpos_int : 0 ≤ ∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2) :=
    intervalIntegral.integral_nonneg (by positivity) fun y hy => mul_nonneg (pow_nonneg hy.1 _) (exp_pos _).le
  have hden_le : (k.factorial : ℝ) * ((sa : ℝ) / 1000) ^ (k - 1) ≤ (k.factorial : ℝ) * (√w) ^ (k - 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo _) (by positivity)
  unfold betaStep; dsimp only
  generalize hg_eq : ibpG (3 * k) = g
  generalize hp_eq : ibpP bl (3 * k) = p
  rw [hg_eq, hp_eq] at hibp
  have hgd_pos : 0 < g.2 := by
    rw [← hg_eq]
    have aux : ∀ m, 0 < (ibpG m).2 := fun m => by
      induction m using Nat.strongRecOn with
      | ind m ih => match m with | 0 => norm_num [ibpG] | 1 => norm_num [ibpG] | m + 2 => dsimp [ibpG]; have := ih m (by omega); omega
    exact aux (3 * k)
  set den := k.factorial * sa ^ (k - 1)
  have hden_pos : 0 < den := Nat.mul_pos (Nat.factorial_pos k) (pow_pos hsa _)
  set hi := (g.1 * Qs * 1000 ^ (k - 1) + g.2 * den - 1) / (g.2 * den)
  set lo := (p * 1000 ^ (k - 1)) / (eub * den)
  have hhi_lb : (g.1 : ℝ) / g.2 / ((k.factorial : ℝ) * ((sa : ℝ) / 1000) ^ (k - 1)) ≤ (hi : ℝ) / Qs := by
    have hc : (((g.1 * Qs * 1000 ^ (k - 1) : ℕ) : ℝ) / ((g.2 * den : ℕ) : ℝ)) ≤ (hi : ℝ) := by
      have hpos : 0 < g.2 * den := Nat.mul_pos hgd_pos hden_pos
      have h1 := Nat.div_add_mod (g.1 * Qs * 1000 ^ (k - 1) + g.2 * den - 1) (g.2 * den)
      have h2 := Nat.mod_lt (g.1 * Qs * 1000 ^ (k - 1) + g.2 * den - 1) hpos
      have h3 : g.1 * Qs * 1000 ^ (k - 1) ≤ (g.2 * den) * hi := by dsimp only [hi] at h1 ⊢; omega
      have h4 : g.1 * Qs * 1000 ^ (k - 1) ≤ hi * (g.2 * den) := by
        calc g.1 * Qs * 1000 ^ (k - 1) ≤ g.2 * den * hi := h3
          _ = hi * (g.2 * den) := Nat.mul_comm _ _
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast h4
    calc _ = ((g.1 * Qs * 1000 ^ (k - 1) : ℕ) : ℝ) / ((g.2 * den : ℕ) : ℝ) / Qs := by
          dsimp [den]; rw [div_pow]; push_cast; field_simp [hQ.ne']
      _ ≤ (hi : ℝ) / Qs := div_le_div_of_nonneg_right hc hQ.le
  have hlo_ub : (lo : ℝ) / Qs ≤ ((p : ℝ) / Qs) * (1 / (eub : ℝ)) / ((k.factorial : ℝ) * ((sa : ℝ) / 1000) ^ (k - 1)) := by
    have hf : (lo : ℝ) ≤ ((p * 1000 ^ (k - 1) : ℕ) : ℝ) / ((eub * den : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self _ (eub * den)
    calc (lo : ℝ) / Qs ≤ ((p * 1000 ^ (k - 1) : ℕ) : ℝ) / ((eub * den : ℕ) : ℝ) / Qs := div_le_div_of_nonneg_right hf hQ.le
      _ = _ := by dsimp [den]; rw [div_pow]; push_cast; field_simp [hQ.ne']
  have hnonneg_rhs : 0 ≤ ((g.1 : ℝ) / g.2 - ((p : ℝ) / Qs) * (1 / (eub : ℝ))) / ((k.factorial : ℝ) * ((sa : ℝ) / 1000) ^ (k - 1)) :=
    div_nonneg (le_trans hpos_int (le_trans hmono' hibp)) (by positivity)
  have hloh : lo ≤ hi := by
    have : (lo : ℝ) / Qs ≤ (hi : ℝ) / Qs := by rw [sub_div] at hnonneg_rhs; linarith
    exact_mod_cast (div_le_div_iff_of_pos_right hQ).mp this
  calc _ ≤ (1 / ((k.factorial : ℝ) * ((sa : ℝ) / 1000) ^ (k - 1))) * ((g.1 : ℝ) / g.2 - ((p : ℝ) / Qs) * (1 / (eub : ℝ))) :=
        mul_le_mul (one_div_le_one_div_of_le (by positivity) hden_le) (le_trans hmono' hibp) hpos_int (by positivity)
    _ = ((g.1 : ℝ) / g.2 / ((k.factorial : ℝ) * ((sa : ℝ) / 1000) ^ (k - 1))) - (((p : ℝ) / Qs) * (1 / (eub : ℝ)) / ((k.factorial : ℝ) * ((sa : ℝ) / 1000) ^ (k - 1))) := by ring
    _ ≤ (hi : ℝ) / Qs - (lo : ℝ) / Qs := by linarith
    _ = ((hi - lo : ℕ) : ℝ) / Qs := by rw [Nat.cast_sub hloh, sub_div]
private lemma checkBetaBox_sound {sa sb eub : ℕ} (hsa : 0 < sa) (hsb : sb ≤ 5000) (heub : 0 < eub)
    (hok : checkBetaBox sa sb eub = true) {w : ℝ} (hlo : (sa : ℝ) / 1000 ≤ √w) (hhi : √w ≤ (sb : ℝ) / 1000) :
    ∑ k ∈ Finset.Icc 2 10, (1 / ((k.factorial : ℝ) * (√w) ^ (k - 1))) *
      (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2)) < 0.61887 := by
  have hQ : (0 : ℝ) < Qs := by norm_num [Qs]
  unfold checkBetaBox at hok; dsimp only at hok
  generalize he1_eq : eUbInt (9 * sb * sb) 32000000 = e1 at hok
  generalize hbl_eq : (3 * sb * Qs) / 4000 = bl at hok
  by_cases he : e1 * e1 > eub * Qs * Qs
  · rw [if_pos he] at hok; exact absurd hok (by decide)
  rw [if_neg he] at hok; simp only [decide_eq_true_eq] at hok
  set b : ℝ := (3 / 4 : ℝ) * (sb : ℝ) / 1000
  have hbl : (bl : ℝ) / Qs ≤ b := by
    rw [← hbl_eq]
    calc _ ≤ ((3 * sb * Qs : ℕ) : ℝ) / 4000 / Qs :=
          div_le_div_of_nonneg_right (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4000)]; exact_mod_cast Nat.div_mul_le_self _ 4000) hQ.le
      _ = b := by dsimp [b]; push_cast; field_simp [hQ.ne']; ring
  have hexp_lb : 1 / (eub : ℝ) ≤ exp (-b ^ 2) := by
    have hyn : 9 * sb * sb ≤ 8 * 32000000 := by nlinarith
    have he1 := exp_le_eUbInt (9 * sb * sb) 32000000 (by norm_num) hyn
    rw [he1_eq] at he1
    have hsq : exp (b ^ 2) ≤ (eub : ℝ) := by
      have hb2 : b ^ 2 = ((2 : ℕ) : ℝ) * (((9 * sb * sb : ℕ) : ℝ) / (32000000 : ℝ)) := by dsimp [b]; push_cast; ring
      have he2 : exp (b ^ 2) ≤ ((e1 : ℝ) / Qs) ^ 2 := by
        rw [hb2, exp_nat_mul]
        exact pow_le_pow_left₀ (exp_pos _).le (by push_cast at he1 ⊢; exact he1) 2
      have hle : ((e1 : ℝ) / Qs) ^ 2 ≤ eub := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos hQ)]
        have hnat : e1 ^ 2 ≤ eub * Qs ^ 2 := by rw [sq, sq, ← mul_assoc]; exact Nat.le_of_not_lt he
        exact_mod_cast hnat
      exact le_trans he2 hle
    rw [exp_neg, one_div]; exact inv_anti₀ (exp_pos _) hsq
  have hsum : ∑ k ∈ Finset.Icc 2 10, (1 / ((k.factorial : ℝ) * (√w) ^ (k - 1))) *
      (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2)) ≤
      ((betaStep sa eub bl 2 + betaStep sa eub bl 3 + betaStep sa eub bl 4 + betaStep sa eub bl 5 +
        betaStep sa eub bl 6 + betaStep sa eub bl 7 + betaStep sa eub bl 8 + betaStep sa eub bl 9 +
        betaStep sa eub bl 10 : ℕ) : ℝ) / Qs := by
    rw [show Finset.Icc 2 10 = {2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
    have hsum_eq : ∑ k ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ),
        (1 / ((k.factorial : ℝ) * (√w) ^ (k - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2)) =
        (1 / ((Nat.factorial 2 : ℝ) * (√w) ^ (2 - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * 2) * exp (-y ^ 2)) +
        (1 / ((Nat.factorial 3 : ℝ) * (√w) ^ (3 - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * 3) * exp (-y ^ 2)) +
        (1 / ((Nat.factorial 4 : ℝ) * (√w) ^ (4 - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * 4) * exp (-y ^ 2)) +
        (1 / ((Nat.factorial 5 : ℝ) * (√w) ^ (5 - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * 5) * exp (-y ^ 2)) +
        (1 / ((Nat.factorial 6 : ℝ) * (√w) ^ (6 - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * 6) * exp (-y ^ 2)) +
        (1 / ((Nat.factorial 7 : ℝ) * (√w) ^ (7 - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * 7) * exp (-y ^ 2)) +
        (1 / ((Nat.factorial 8 : ℝ) * (√w) ^ (8 - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * 8) * exp (-y ^ 2)) +
        (1 / ((Nat.factorial 9 : ℝ) * (√w) ^ (9 - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * 9) * exp (-y ^ 2)) +
        (1 / ((Nat.factorial 10 : ℝ) * (√w) ^ (10 - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * 10) * exp (-y ^ 2)) := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, or_self, not_false_eq_true, Nat.reduceEqDiff]
      ring
    rw [hsum_eq]
    have h2 := betaStep_sound (k := 2) hsa heub (by norm_num) hlo hhi hbl hexp_lb
    have h3 := betaStep_sound (k := 3) hsa heub (by norm_num) hlo hhi hbl hexp_lb
    have h4 := betaStep_sound (k := 4) hsa heub (by norm_num) hlo hhi hbl hexp_lb
    have h5 := betaStep_sound (k := 5) hsa heub (by norm_num) hlo hhi hbl hexp_lb
    have h6 := betaStep_sound (k := 6) hsa heub (by norm_num) hlo hhi hbl hexp_lb
    have h7 := betaStep_sound (k := 7) hsa heub (by norm_num) hlo hhi hbl hexp_lb
    have h8 := betaStep_sound (k := 8) hsa heub (by norm_num) hlo hhi hbl hexp_lb
    have h9 := betaStep_sound (k := 9) hsa heub (by norm_num) hlo hhi hbl hexp_lb
    have h10 := betaStep_sound (k := 10) hsa heub (by norm_num) hlo hhi hbl hexp_lb
    push_cast; simp only [add_div]; linarith
  refine lt_of_le_of_lt hsum ?_
  have : ((betaStep sa eub bl 2 + betaStep sa eub bl 3 + betaStep sa eub bl 4 + betaStep sa eub bl 5 +
      betaStep sa eub bl 6 + betaStep sa eub bl 7 + betaStep sa eub bl 8 + betaStep sa eub bl 9 +
      betaStep sa eub bl 10 : ℕ) : ℝ) < 618870000 := by exact_mod_cast hok
  rw [div_lt_iff₀ hQ]; norm_num [Qs] at this ⊢; linarith
private lemma integral_exp_series {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (p : ℕ) :
    ∫ y in (0 : ℝ)..b, exp (-y ^ 2) * (exp (c * y ^ p) - 1) =
    ∑' k : ℕ, (c ^ (k + 1) / ((k + 1).factorial : ℝ)) * (∫ y in (0 : ℝ)..b, y ^ (p * (k + 1)) * exp (-y ^ 2)) := by
  have hsum : ∀ y : ℝ, HasSum (fun k : ℕ => exp (-y ^ 2) * ((c * y ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ)))
      (exp (-y ^ 2) * (exp (c * y ^ p) - 1)) := fun y => by
    have he : HasSum (fun n : ℕ => (c * y ^ p) ^ n / (n.factorial : ℝ)) (exp (c * y ^ p)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (c * y ^ p)
    have h1 := (hasSum_nat_add_iff' 1).mpr he
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
    exact h1.mul_left (exp (-y ^ 2))
  have hbd : Summable fun k : ℕ => ∫ y in (0 : ℝ)..b, ‖exp (-y ^ 2) * ((c * y ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ))‖ := by
    have heb : HasSum (fun n : ℕ => (c * b ^ p) ^ n / (n.factorial : ℝ)) (exp (c * b ^ p)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (c * b ^ p)
    have hsb : Summable fun k : ℕ => (c * b ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      ((hasSum_nat_add_iff' 1).mpr heb).summable
    refine Summable.of_nonneg_of_le
      (fun k => intervalIntegral.integral_nonneg hb fun _ _ => norm_nonneg _)
      (fun k => by
        calc _ ≤ ∫ _ in (0 : ℝ)..b, ((c * b ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
              intervalIntegral.integral_mono_on hb
                ((by fun_prop : Continuous fun y : ℝ => ‖exp (-y ^ 2) * ((c * y ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ))‖).intervalIntegrable _ _)
                (continuous_const.intervalIntegrable _ _) fun y hy => by
                  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hc (pow_nonneg hy.1 p)) _) (Nat.cast_nonneg _)))]
                  calc _ ≤ 1 * ((c * b ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
                        mul_le_mul (exp_le_one_iff.mpr (by nlinarith))
                          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hc (pow_nonneg hy.1 p)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 p) hc) _) (Nat.cast_nonneg _))
                          (div_nonneg (pow_nonneg (mul_nonneg hc (pow_nonneg hy.1 p)) _) (Nat.cast_nonneg _)) (by norm_num)
                    _ = _ := one_mul _
          _ = b * ((c * b ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by simp [mul_div_assoc])
      (hsb.mul_left b)
  have htsum : HasSum (fun k : ℕ => ∫ y in (0 : ℝ)..b, exp (-y ^ 2) * ((c * y ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ)))
      (∫ y in (0 : ℝ)..b, exp (-y ^ 2) * (exp (c * y ^ p) - 1)) := by
    have hbd' : Summable fun k : ℕ => ∫ y in Set.Ioc (0 : ℝ) b, ‖exp (-y ^ 2) * ((c * y ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ))‖ := by
      simpa only [← intervalIntegral.integral_of_le hb] using hbd
    have h := MeasureTheory.hasSum_integral_of_summable_integral_norm
      (fun k => (by fun_prop : Continuous fun y : ℝ => exp (-y ^ 2) * ((c * y ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ))).integrableOn_Ioc)
      hbd'
    have heq_int : (∫ y in Set.Ioc (0 : ℝ) b, ∑' k : ℕ, exp (-y ^ 2) * ((c * y ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ))) =
        ∫ y in Set.Ioc (0 : ℝ) b, exp (-y ^ 2) * (exp (c * y ^ p) - 1) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun y _ => (hsum y).tsum_eq
    rw [heq_int] at h
    simpa only [← intervalIntegral.integral_of_le hb] using h
  rw [← htsum.tsum_eq]; congr 1; ext k
  rw [show (fun y : ℝ => exp (-y ^ 2) * ((c * y ^ p) ^ (k + 1) / ((k + 1).factorial : ℝ))) =
    fun y => (c ^ (k + 1) / ((k + 1).factorial : ℝ)) * (y ^ (p * (k + 1)) * exp (-y ^ 2)) by
      ext y; rw [mul_pow, ← pow_mul]; ring,
    intervalIntegral.integral_const_mul]
private lemma sqrt_two_pi_gt : 2.50662 < √(2 * π) := by
  have hpi : (2.50662 : ℝ) ^ 2 < 2 * π := by nlinarith [Real.pi_gt_d6]
  nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_nonneg (2 * π)]
lemma leIneqBeta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 11.2 ≤ u ^ 3 / v ^ 2) :
    ∫ x in (0 : ℝ)..(3 * u / (4 * v)), exp (-u * x ^ 2) * (exp (v * x ^ 3) - 1) < 1.15 * v / u ^ 2 := by
  set w : ℝ := u ^ 3 / v ^ 2
  have hw_pos : 0 < w := by positivity
  have hsw_pos : 0 < √w := sqrt_pos.mpr hw_pos
  have hsub : ∫ x in (0 : ℝ)..(3 * u / (4 * v)), exp (-u * x ^ 2) * (exp (v * x ^ 3) - 1) =
      (v / u ^ 2) * (√w * ∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), exp (-y ^ 2) * (exp (y ^ 3 / √w) - 1)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun y : ℝ => exp (-y ^ 2) * (exp (y ^ 3 / √w) - 1)) (a := 0) (b := 3 * u / (4 * v)) (sqrt_pos.mpr hu).ne'
    have hb_eq : √u * (3 * u / (4 * v)) = (3 / 4 : ℝ) * √w := by
      have : √w = u * √u / v := by
        dsimp [w]; rw [sqrt_div (by positivity), sqrt_sq hv.le, show u ^ 3 = u ^ 2 * u by ring, sqrt_mul (by positivity), sqrt_sq hu.le]
      rw [this]; ring
    simp only [mul_zero, hb_eq, smul_eq_mul] at hcomp
    have hf_eq : ∀ x : ℝ, exp (-(√u * x) ^ 2) * (exp ((√u * x) ^ 3 / √w) - 1) = exp (-u * x ^ 2) * (exp (v * x ^ 3) - 1) := fun x => by
      have h1 : (√u * x) ^ 2 = u * x ^ 2 := by rw [mul_pow, sq_sqrt hu.le]
      have h2 : (√u * x) ^ 3 / √w = v * x ^ 3 := by
        have hw1 : √w = u * √u / v := by
          dsimp [w]; rw [sqrt_div (by positivity), sqrt_sq hv.le, show u ^ 3 = u ^ 2 * u by ring, sqrt_mul (by positivity), sqrt_sq hu.le]
        rw [hw1, mul_pow, pow_succ, sq_sqrt hu.le]; field_simp [hv.ne', hu.ne', (sqrt_pos.mpr hu).ne']
      rw [h1, h2]; ring
    simp_rw [hf_eq] at hcomp
    have hw_fac : (v / u ^ 2) * √w = (√u)⁻¹ := by
      have hw1 : √w = u * √u / v := by
        dsimp [w]; rw [sqrt_div (by positivity), sqrt_sq hv.le, show u ^ 3 = u ^ 2 * u by ring, sqrt_mul (by positivity), sqrt_sq hu.le]
      rw [hw1]; field_simp [hv.ne', hu.ne', (sqrt_pos.mpr hu).ne']; nlinarith [sq_sqrt hu.le]
    rw [← mul_assoc, hw_fac, ← hcomp]
  rw [hsub]
  suffices hmain : √w * ∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), exp (-y ^ 2) * (exp (y ^ 3 / √w) - 1) < 1.15 by
    calc _ < (v / u ^ 2) * 1.15 := mul_lt_mul_of_pos_left hmain (by positivity)
      _ = _ := by ring
  rw [show (fun y : ℝ => exp (-y ^ 2) * (exp (y ^ 3 / √w) - 1)) = fun y => exp (-y ^ 2) * (exp ((√w)⁻¹ * y ^ 3) - 1) by ext; ring,
    integral_exp_series (by positivity) (by positivity) 3, ← tsum_mul_left]
  let term : ℕ → ℝ := fun k => (1 / (((k + 1).factorial : ℝ) * (√w) ^ k)) *
    (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * (k + 1)) * exp (-y ^ 2))
  have hterm_eq : ∀ k : ℕ, √w * (((√w)⁻¹ ^ (k + 1) / ((k + 1).factorial : ℝ)) *
      (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * (k + 1)) * exp (-y ^ 2))) = term k := fun k => by
    dsimp [term]; rw [inv_pow, pow_succ]; field_simp [hsw_pos.ne']
  simp_rw [hterm_eq]
  have hterm_nn : ∀ k, 0 ≤ term k := fun k =>
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun y hy => mul_nonneg (pow_nonneg hy.1 _) (exp_pos _).le)
  have hterm_stirl : ∀ k : ℕ, 1 ≤ k → term k ≤ ((3 / 4 : ℝ) ^ k / (k : ℝ)) * (√((k : ℝ) + 2) / √(2 * π)) := fun k hk => by
    have hs := u_term_le_stirling (c := 3 / 4) (by norm_num) (k := k + 1) (p := 3 * (k + 1)) (q := (k : ℝ) / 2)
      (by omega) (div_pos (Nat.cast_pos.mpr hk) (by norm_num)) (by push_cast; ring) hw_pos
    have hpow : w ^ (-((k : ℝ) / 2)) = ((√w) ^ k)⁻¹ := by
      rw [rpow_neg hw_pos.le, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hw_pos.le]; congr 2; ring
    have heq : term k = (w ^ (-((k : ℝ) / 2)) / ((k + 1).factorial : ℝ)) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * (k + 1)) * exp (-y ^ 2)) := by
      dsimp [term]; rw [hpow]; ring
    rw [heq]; refine le_trans hs (le_of_eq ?_)
    have h2q : 2 * ((k : ℝ) / 2) = (k : ℝ) := by ring
    rw [h2q, rpow_natCast]; push_cast; ring
  have htail_bd : ∑' j : ℕ, term (j + 10) ≤ 0.03113 := by
    have hmaj : ∀ j : ℕ, term (j + 10) ≤ (√12 / (10 * √(2 * π))) * (3 / 4 : ℝ) ^ (j + 10) := fun j => by
      have hs := hterm_stirl (j + 10) (by omega)
      have hrat : √(((j + 10 : ℕ) : ℝ) + 2) / ((j + 10 : ℕ) : ℝ) ≤ √12 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hsq : 100 * (((j + 10 : ℕ) : ℝ) + 2) ≤ 12 * ((j + 10 : ℕ) : ℝ) ^ 2 := by
          have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; push_cast; nlinarith
        exact le_of_sq_le_sq (by rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by norm_num)]; linarith) (by positivity)
      calc term (j + 10) ≤ ((3 / 4 : ℝ) ^ (j + 10) / ((j + 10 : ℕ) : ℝ)) * (√(((j + 10 : ℕ) : ℝ) + 2) / √(2 * π)) := hs
        _ = (√(((j + 10 : ℕ) : ℝ) + 2) / ((j + 10 : ℕ) : ℝ)) / √(2 * π) * (3 / 4 : ℝ) ^ (j + 10) := by ring
        _ ≤ (√12 / 10) / √(2 * π) * (3 / 4 : ℝ) ^ (j + 10) := by gcongr
        _ = _ := by ring
    have hgeom : HasSum (fun j : ℕ => (√12 / (10 * √(2 * π))) * (3 / 4 : ℝ) ^ (j + 10))
        ((√12 / (10 * √(2 * π))) * ((3 / 4 : ℝ) ^ 10 * 4)) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left ((3 / 4 : ℝ) ^ 10)
      rw [show (1 - (3 / 4 : ℝ))⁻¹ = 4 by norm_num] at hg
      have h2 := hg.mul_left (√12 / (10 * √(2 * π)))
      exact h2.congr_fun fun j => by rw [pow_add]; ring
    have htsum_le := Summable.tsum_le_tsum hmaj
      (Summable.of_nonneg_of_le (fun j => hterm_nn _) hmaj hgeom.summable) hgeom.summable
    rw [hgeom.tsum_eq] at htsum_le
    refine le_trans htsum_le ?_
    have h12 : √12 < 3.46411 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 12), sqrt_nonneg 12]
    have h2p := sqrt_two_pi_gt
    rw [show (√12 / (10 * √(2 * π))) * ((3 / 4 : ℝ) ^ 10 * 4) = (√12 * (4 * (3 / 4 : ℝ) ^ 10)) / (10 * √(2 * π)) by ring,
      div_le_iff₀ (by positivity)]
    have hpow10 : (4 : ℝ) * (3 / 4) ^ 10 < 0.225255 := by norm_num
    nlinarith [sqrt_nonneg 12]
  have hsum_term : Summable term := by
    have htail_sum : Summable (fun j : ℕ => term (j + 10)) := by
      refine Summable.of_nonneg_of_le (fun j => hterm_nn _) (fun j => ?_)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left (√12 / (10 * √(2 * π)) * (3 / 4 : ℝ) ^ 10))
      have hs := hterm_stirl (j + 10) (by omega)
      have hrat : √(((j + 10 : ℕ) : ℝ) + 2) / ((j + 10 : ℕ) : ℝ) ≤ √12 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hsq : 100 * (((j + 10 : ℕ) : ℝ) + 2) ≤ 12 * ((j + 10 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
        exact le_of_sq_le_sq (by rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by norm_num)]; linarith) (by positivity)
      calc term (j + 10) ≤ (√12 / (10 * √(2 * π))) * (3 / 4 : ℝ) ^ (j + 10) := by
            calc _ ≤ ((3 / 4 : ℝ) ^ (j + 10) / ((j + 10 : ℕ) : ℝ)) * (√(((j + 10 : ℕ) : ℝ) + 2) / √(2 * π)) := hs
              _ = (√(((j + 10 : ℕ) : ℝ) + 2) / ((j + 10 : ℕ) : ℝ)) / √(2 * π) * (3 / 4 : ℝ) ^ (j + 10) := by ring
              _ ≤ (√12 / 10) / √(2 * π) * (3 / 4 : ℝ) ^ (j + 10) := by gcongr
              _ = _ := by ring
        _ = (√12 / (10 * √(2 * π)) * (3 / 4 : ℝ) ^ 10) * (3 / 4 : ℝ) ^ j := by rw [pow_add]; ring
    exact (summable_nat_add_iff 10).mp htail_sum
  have hsplit : ∑' k : ℕ, term k = term 0 + (∑ k ∈ Finset.Icc 2 10, (1 / ((k.factorial : ℝ) * (√w) ^ (k - 1))) *
      (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2))) + ∑' j : ℕ, term (j + 10) := by
    rw [← hsum_term.sum_add_tsum_nat_add 10, show Finset.range 10 = insert 0 (Finset.Icc 1 9) by decide,
      Finset.sum_insert (by decide)]
    have hmid : ∑ k ∈ Finset.Icc 1 9, term k = ∑ k ∈ Finset.Icc 2 10, (1 / ((k.factorial : ℝ) * (√w) ^ (k - 1))) *
        (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2)) :=
      Finset.sum_nbij (· + 1)
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h => by dsimp at h; omega)
        (fun k hk => by simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc] at hk ⊢; exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩)
        (fun k _ => rfl)
    rw [hmid]
  have h0_bd : term 0 ≤ 1 / 2 := by
    have h := ibp_gauss_inf_le 3 (by positivity : (0 : ℝ) ≤ (3 / 4) * √w)
    dsimp [term, ibpG] at h ⊢; norm_num at h ⊢; linarith
  have hmid_bd : ∑ k ∈ Finset.Icc 2 10, (1 / ((k.factorial : ℝ) * (√w) ^ (k - 1))) *
      (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2)) < 0.61887 := by
    by_cases h25 : 25 ≤ w
    · have hsw5 : 5 ≤ √w := by nlinarith [sq_sqrt hw_pos.le, hsw_pos]
      have hsum_inf : ∑ k ∈ Finset.Icc 2 10, (1 / ((k.factorial : ℝ) * (√w) ^ (k - 1))) *
          (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2)) ≤
          ∑ k ∈ Finset.Icc 2 10, ((ibpG (3 * k)).1 : ℝ) / ((ibpG (3 * k)).2 * k.factorial * 5 ^ (k - 1)) :=
        Finset.sum_le_sum fun k _ => by
          have h1 := ibp_gauss_inf_le (3 * k) (by positivity : (0 : ℝ) ≤ (3 / 4) * √w)
          have h2 : (5 : ℝ) ^ (k - 1) ≤ (√w) ^ (k - 1) := pow_le_pow_left₀ (by norm_num) hsw5 _
          have hnn : 0 ≤ ∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2) :=
            intervalIntegral.integral_nonneg (by positivity) fun y hy => mul_nonneg (pow_nonneg hy.1 _) (exp_pos _).le
          calc (1 / ((k.factorial : ℝ) * (√w) ^ (k - 1))) * (∫ y in (0 : ℝ)..((3 / 4 : ℝ) * √w), y ^ (3 * k) * exp (-y ^ 2))
                ≤ (1 / ((k.factorial : ℝ) * 5 ^ (k - 1))) * (((ibpG (3 * k)).1 : ℝ) / (ibpG (3 * k)).2) :=
                  mul_le_mul (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h2 (by positivity)))
                    h1 hnn (by positivity)
            _ = ((ibpG (3 * k)).1 : ℝ) / ((ibpG (3 * k)).2 * k.factorial * 5 ^ (k - 1)) := by
                have hd : (ibpG (3 * k)).2 ≠ 0 := by
                  have aux : ∀ m, 0 < (ibpG m).2 := fun m => by
                    induction m using Nat.strongRecOn with
                    | ind m ih => match m with | 0 => norm_num [ibpG] | 1 => norm_num [ibpG] | m + 2 => dsimp [ibpG]; have := ih m (by omega); omega
                  exact (aux (3 * k)).ne'
                field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), Nat.cast_ne_zero.mpr hd]
      refine lt_of_le_of_lt hsum_inf ?_
      have hval : ∑ k ∈ Finset.Icc 2 10, ((ibpG (3 * k)).1 : ℝ) / ((ibpG (3 * k)).2 * k.factorial * 5 ^ (k - 1)) < 0.45 := by
        rw [show Finset.Icc 2 10 = {2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
        norm_num [ibpG, Nat.factorial]
      linarith
    · push Not at h25
      have hsw_lo : 3.346 ≤ √w := by nlinarith [sq_sqrt hw_pos.le, hsw_pos, hw]
      have hsw_hi : √w ≤ 5 := by nlinarith [sq_sqrt hw_pos.le, hsw_pos, h25]
      have hmem : ∃ t ∈ betaList, (t.1 : ℝ) / 1000 ≤ √w ∧ √w ≤ (t.2.1 : ℝ) / 1000 ∧ 0 < t.1 ∧ t.2.1 ≤ 5000 ∧ 0 < t.2.2 := by
        dsimp [betaList]
        by_cases h1 : √w ≤ 3.474; · exact ⟨(3346,3474,888), by simp, by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num, by norm_num⟩
        by_cases h2 : √w ≤ 3.587; · exact ⟨(3474,3587,1391), by simp, by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num, by norm_num⟩
        by_cases h3 : √w ≤ 3.698; · exact ⟨(3587,3698,2192), by simp, by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num, by norm_num⟩
        by_cases h4 : √w ≤ 3.816; · exact ⟨(3698,3816,3609), by simp, by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num, by norm_num⟩
        by_cases h5 : √w ≤ 3.953; · exact ⟨(3816,3953,6567), by simp, by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num, by norm_num⟩
        by_cases h6 : √w ≤ 4.136; · exact ⟨(3953,4136,15100), by simp, by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num, by norm_num⟩
        by_cases h7 : √w ≤ 4.430; · exact ⟨(4136,4430,62256), by simp, by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num, by norm_num⟩
        exact ⟨(4430,5000,1280167), by simp, by norm_num; linarith, by norm_num; linarith, by norm_num, by norm_num, by norm_num⟩
      obtain ⟨t, htm, hta, htb, htp, hts, hte⟩ := hmem
      exact checkBetaBox_sound htp hts hte (List.all_eq_true.mp beta_ok t htm) hta htb
  linarith [hsplit, h0_bd, hmid_bd, htail_bd]
lemma leIneqBeta2 {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 20.05 ≤ u ^ 2 / v) :
    ∫ x in (0 : ℝ)..(√(29 / 100 : ℝ) * √(u / v)), exp (-u * x ^ 2) * (exp (v * x ^ 4) - 1) <
    0.195 * √v / u ^ (3 / 2 : ℝ) := by
  set w : ℝ := u ^ 2 / v
  set c : ℝ := √(29 / 100 : ℝ)
  have hw_pos : 0 < w := by positivity
  have hsw_pos : 0 < √w := sqrt_pos.mpr hw_pos
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_sq : c ^ 2 = 29 / 100 := sq_sqrt (by norm_num)
  have hsub : ∫ x in (0 : ℝ)..(c * √(u / v)), exp (-u * x ^ 2) * (exp (v * x ^ 4) - 1) =
      (√v / u ^ (3 / 2 : ℝ)) * (√w * ∫ y in (0 : ℝ)..(c * √w), exp (-y ^ 2) * (exp (y ^ 4 / w) - 1)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun y : ℝ => exp (-y ^ 2) * (exp (y ^ 4 / w) - 1)) (a := 0) (b := c * √(u / v)) (sqrt_pos.mpr hu).ne'
    have hb_eq : √u * (c * √(u / v)) = c * √w := by
      have : √u * √(u / v) = √w := by rw [← sqrt_mul hu.le]; congr 1; dsimp [w]; ring
      rw [← mul_assoc, mul_comm (√u), mul_assoc, this]
    simp only [mul_zero, hb_eq, smul_eq_mul] at hcomp
    have hf_eq : ∀ x : ℝ, exp (-(√u * x) ^ 2) * (exp ((√u * x) ^ 4 / w) - 1) = exp (-u * x ^ 2) * (exp (v * x ^ 4) - 1) := fun x => by
      have h1 : (√u * x) ^ 2 = u * x ^ 2 := by rw [mul_pow, sq_sqrt hu.le]
      have h2 : (√u * x) ^ 4 / w = v * x ^ 4 := by
        rw [mul_pow, show (√u) ^ 4 = u ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt hu.le]]
        dsimp [w]; field_simp [hu.ne', hv.ne']
      rw [h1, h2]; ring
    simp_rw [hf_eq] at hcomp
    have hw_fac : (√v / u ^ (3 / 2 : ℝ)) * √w = (√u)⁻¹ := by
      have hu32 : u ^ (3 / 2 : ℝ) = u * √u := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hu, rpow_one, sqrt_eq_rpow]
      rw [hu32, show √w = u / √v by dsimp [w]; rw [sqrt_div (by positivity), sqrt_sq hu.le]]
      field_simp [hu.ne', (sqrt_pos.mpr hu).ne', (sqrt_pos.mpr hv).ne']
    rw [← mul_assoc, hw_fac, ← hcomp]
  rw [hsub]
  suffices hmain : √w * ∫ y in (0 : ℝ)..(c * √w), exp (-y ^ 2) * (exp (y ^ 4 / w) - 1) < 0.195 by
    calc _ < (√v / u ^ (3 / 2 : ℝ)) * 0.195 := mul_lt_mul_of_pos_left hmain (by positivity)
      _ = _ := by ring
  rw [show (fun y : ℝ => exp (-y ^ 2) * (exp (y ^ 4 / w) - 1)) = fun y => exp (-y ^ 2) * (exp (w⁻¹ * y ^ 4) - 1) by ext; ring,
    integral_exp_series (by positivity) (by positivity) 4, ← tsum_mul_left]
  let term : ℕ → ℝ := fun k => (1 / (((k + 1).factorial : ℝ) * w ^ k * √w)) *
    (∫ y in (0 : ℝ)..(c * √w), y ^ (4 * (k + 1)) * exp (-y ^ 2))
  have hterm_eq : ∀ k : ℕ, √w * ((w⁻¹ ^ (k + 1) / ((k + 1).factorial : ℝ)) *
      (∫ y in (0 : ℝ)..(c * √w), y ^ (4 * (k + 1)) * exp (-y ^ 2))) = term k := fun k => by
    dsimp [term]; rw [inv_pow, pow_succ]
    field_simp [hw_pos.ne', hsw_pos.ne']; rw [sq_sqrt hw_pos.le]
  simp_rw [hterm_eq]
  have hterm_nn : ∀ k, 0 ≤ term k := fun k =>
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun y hy => mul_nonneg (pow_nonneg hy.1 _) (exp_pos _).le)
  have hterm_stirl : ∀ k : ℕ, 1 ≤ k →
      term k ≤ c * (29 / 100 : ℝ) ^ k / (2 * k + 1) * (√((k : ℝ) + 2) / √(2 * π)) := fun k hk => by
    have hs := u_term_le_stirling hc_pos (k := k + 1) (p := 4 * (k + 1)) (q := (k : ℝ) + 1 / 2)
      (by omega) (by positivity) (by push_cast; ring) hw_pos
    have hpow : w ^ (-((k : ℝ) + 1 / 2)) = (w ^ k * √w)⁻¹ := by
      rw [rpow_neg hw_pos.le, rpow_add hw_pos, rpow_natCast, sqrt_eq_rpow]
    have heq : term k = (w ^ (-((k : ℝ) + 1 / 2)) / ((k + 1).factorial : ℝ)) *
        (∫ y in (0 : ℝ)..(c * √w), y ^ (4 * (k + 1)) * exp (-y ^ 2)) := by
      dsimp [term]; rw [hpow]; ring
    rw [heq]; refine le_trans hs (le_of_eq ?_)
    have hcp : c ^ (2 * ((k : ℝ) + 1 / 2)) = c * (29 / 100 : ℝ) ^ k := by
      rw [show 2 * ((k : ℝ) + 1 / 2) = 1 + 2 * (k : ℝ) by ring, rpow_add hc_pos, rpow_one,
        show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, rpow_natCast, pow_mul, hc_sq]
    rw [hcp]; push_cast; ring
  have htail_bd : ∑' j : ℕ, term (j + 4) ≤ 0.0006 := by
    have hmaj : ∀ j : ℕ, term (j + 4) ≤ (c * (√6 / (9 * √(2 * π)))) * (29 / 100 : ℝ) ^ (j + 4) := fun j => by
      have hs := hterm_stirl (j + 4) (by omega)
      have hrat : √(((j + 4 : ℕ) : ℝ) + 2) / (2 * ((j + 4 : ℕ) : ℝ) + 1) ≤ √6 / 9 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        have hsq : 81 * (((j + 4 : ℕ) : ℝ) + 2) ≤ 6 * (2 * ((j + 4 : ℕ) : ℝ) + 1) ^ 2 := by push_cast; nlinarith
        exact le_of_sq_le_sq (by rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by norm_num)]; linarith) (by positivity)
      calc term (j + 4) ≤ c * (29 / 100 : ℝ) ^ (j + 4) / (2 * ((j + 4 : ℕ) : ℝ) + 1) * (√(((j + 4 : ℕ) : ℝ) + 2) / √(2 * π)) := hs
        _ = c * (√(((j + 4 : ℕ) : ℝ) + 2) / (2 * ((j + 4 : ℕ) : ℝ) + 1)) / √(2 * π) * (29 / 100 : ℝ) ^ (j + 4) := by ring
        _ ≤ c * (√6 / 9) / √(2 * π) * (29 / 100 : ℝ) ^ (j + 4) := by gcongr
        _ = _ := by ring
    have hgeom : HasSum (fun j : ℕ => (c * (√6 / (9 * √(2 * π)))) * (29 / 100 : ℝ) ^ (j + 4))
        ((c * (√6 / (9 * √(2 * π)))) * ((29 / 100 : ℝ) ^ 4 * (100 / 71))) := by
      have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 29 / 100) (by norm_num)).mul_left ((29 / 100 : ℝ) ^ 4)
      rw [show (1 - (29 / 100 : ℝ))⁻¹ = 100 / 71 by norm_num] at hg
      exact (hg.mul_left _).congr_fun fun j => by rw [pow_add]; ring
    have htsum_le := Summable.tsum_le_tsum hmaj
      (Summable.of_nonneg_of_le (fun j => hterm_nn _) hmaj hgeom.summable) hgeom.summable
    rw [hgeom.tsum_eq] at htsum_le
    refine le_trans htsum_le ?_
    have hc_ub : c < 0.5386 := by nlinarith [hc_sq, hc_pos]
    have h6 : √6 < 2.45 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), sqrt_nonneg 6]
    have h2p := sqrt_two_pi_gt
    rw [show c * (√6 / (9 * √(2 * π))) * ((29 / 100 : ℝ) ^ 4 * (100 / 71)) =
      (c * √6 * ((29 / 100 : ℝ) ^ 4 * (100 / 71))) / (9 * √(2 * π)) by ring, div_le_iff₀ (by positivity)]
    nlinarith
  have hsum_term : Summable term := by
    have htail_sum : Summable (fun j : ℕ => term (j + 4)) :=
      Summable.of_nonneg_of_le (fun j => hterm_nn _) (fun j => by
        have hs := hterm_stirl (j + 4) (by omega)
        have hrat : √(((j + 4 : ℕ) : ℝ) + 2) / (2 * ((j + 4 : ℕ) : ℝ) + 1) ≤ √6 / 9 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          have hsq : 81 * (((j + 4 : ℕ) : ℝ) + 2) ≤ 6 * (2 * ((j + 4 : ℕ) : ℝ) + 1) ^ 2 := by push_cast; nlinarith
          exact le_of_sq_le_sq (by rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by norm_num)]; linarith) (by positivity)
        calc term (j + 4) ≤ (c * (√6 / (9 * √(2 * π)))) * (29 / 100 : ℝ) ^ (j + 4) := by
              calc _ ≤ c * (29 / 100 : ℝ) ^ (j + 4) / (2 * ((j + 4 : ℕ) : ℝ) + 1) * (√(((j + 4 : ℕ) : ℝ) + 2) / √(2 * π)) := hs
                _ = c * (√(((j + 4 : ℕ) : ℝ) + 2) / (2 * ((j + 4 : ℕ) : ℝ) + 1)) / √(2 * π) * (29 / 100 : ℝ) ^ (j + 4) := by ring
                _ ≤ c * (√6 / 9) / √(2 * π) * (29 / 100 : ℝ) ^ (j + 4) := by gcongr
                _ = _ := by ring
          _ = ((c * (√6 / (9 * √(2 * π)))) * (29 / 100 : ℝ) ^ 4) * (29 / 100 : ℝ) ^ j := by rw [pow_add]; ring)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 29 / 100) (by norm_num)).mul_left _)
    exact (summable_nat_add_iff 4).mp htail_sum
  have hsplit : ∑' k : ℕ, term k = term 0 + term 1 + term 2 + term 3 + ∑' j : ℕ, term (j + 4) := by
    rw [← hsum_term.sum_add_tsum_nat_add 4, show Finset.sum (Finset.range 4) term = term 0 + term 1 + term 2 + term 3 by
      simp [Finset.sum_range_succ]]
  have h0_bd : term 0 < 0.1485 := by
    have h := ibp_gauss_inf_le 4 (by positivity : (0 : ℝ) ≤ c * √w)
    have hsw : 4.4777 < √w := by nlinarith [sq_sqrt hw_pos.le, hsw_pos, hw]
    dsimp [term, ibpG] at h ⊢; norm_num at h ⊢
    have hdiv : ((2127 : ℝ) / 3200) / √w < 0.1485 := by rw [div_lt_iff₀ hsw_pos]; linarith
    calc (√w)⁻¹ * ∫ y in (0 : ℝ)..(c * √w), y ^ 4 * exp (-y ^ 2)
        ≤ (√w)⁻¹ * (2127 / 3200) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hsw_pos.le)
      _ = ((2127 : ℝ) / 3200) / √w := by ring
      _ < 297 / 2000 := by linarith [hdiv]
  have hc_ub : c < 0.5386 := by nlinarith [hc_sq, hc_pos]
  have h2p := sqrt_two_pi_gt
  have h1_bd : term 1 < 0.0361 := by
    have hs := hterm_stirl 1 (by omega); norm_num at hs
    have h3 : √3 < 1.7321 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg 3]
    have h2ps : √2 * √π = √(2 * π) := (sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π).symm
    rw [h2ps] at hs
    refine lt_of_le_of_lt hs ?_
    rw [show c * (29 / 100) / 3 * (√3 / √(2 * π)) = (c * 29 * √3) / (300 * √(2 * π)) by ring, div_lt_iff₀ (by positivity)]; nlinarith
  have h2_bd : term 2 < 0.0073 := by
    have hs := hterm_stirl 2 (by omega); norm_num at hs
    have h2ps : √2 * √π = √(2 * π) := (sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π).symm
    rw [h2ps] at hs
    refine lt_of_le_of_lt hs ?_
    rw [show c * (841 / 10000) / 5 * (2 / √(2 * π)) = (c * 2 * (841 / 10000)) / (5 * √(2 * π)) by ring, div_lt_iff₀ (by positivity)]; nlinarith
  have h3_bd : term 3 < 0.0018 := by
    have hs := hterm_stirl 3 (by omega); norm_num at hs
    have h5 : √5 < 2.2361 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), sqrt_nonneg 5]
    have h2ps : √2 * √π = √(2 * π) := (sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) π).symm
    rw [h2ps] at hs
    refine lt_of_le_of_lt hs ?_
    rw [show c * (24389 / 1000000) / 7 * (√5 / √(2 * π)) = (c * √5 * (24389 / 1000000)) / (7 * √(2 * π)) by ring, div_lt_iff₀ (by positivity)]; nlinarith
  linarith [hsplit, h0_bd, h1_bd, h2_bd, h3_bd, htail_bd]
end

section

def powSum (m n : ℕ) (r : ℝ) : ℝ := ∑ k ∈ Icc 1 n, (k : ℝ) ^ m * r ^ k
lemma powSum_zero_n (m : ℕ) (r : ℝ) : powSum m 0 r = 0 := by simp [powSum]
lemma powSum_succ_n (m n : ℕ) (r : ℝ) :
    powSum m (n + 1) r = powSum m n r + ((n + 1 : ℕ) : ℝ) ^ m * r ^ (n + 1) := by
  simp only [powSum]; exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) _
lemma powSum_nonneg (m n : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ powSum m n r :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hr _)
lemma powSum_pos (m n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) : 0 < powSum m n r :=
  sum_pos (fun _ hk => mul_pos (pow_pos (by exact_mod_cast (mem_Icc.mp hk).1) _) (pow_pos hr _))
    ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
lemma powSum_zero_eq (n : ℕ) (r : ℝ) : (1 - r) * powSum 0 n r = r - r ^ (n + 1) := by
  induction n with
  | zero => simp [powSum]
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_one_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 2 * powSum 1 n r = r - ((n : ℝ) + 1) * r ^ (n + 1) + (n : ℝ) * r ^ (n + 2) := by
  induction n with
  | zero => simp [powSum]
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_two_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 3 * powSum 2 n r =
      r + r ^ 2 - ((n : ℝ) + 1) ^ 2 * r ^ (n + 1) +
      (2 * (n : ℝ) ^ 2 + 2 * n - 1) * r ^ (n + 2) - (n : ℝ) ^ 2 * r ^ (n + 3) := by
  induction n with
  | zero => simp [powSum]
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_three_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 4 * powSum 3 n r =
      r + 4 * r ^ 2 + r ^ 3 - ((n : ℝ) + 1) ^ 3 * r ^ (n + 1) +
      (3 * (n : ℝ) ^ 3 + 6 * n ^ 2 - 4) * r ^ (n + 2) -
      (3 * (n : ℝ) ^ 3 + 3 * n ^ 2 - 3 * n + 1) * r ^ (n + 3) + (n : ℝ) ^ 3 * r ^ (n + 4) := by
  induction n with
  | zero => simp [powSum]; ring
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_four_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 5 * powSum 4 n r =
      r + 11 * r ^ 2 + 11 * r ^ 3 + r ^ 4 +
      (-(n : ℝ) ^ 4 - 4 * n ^ 3 - 6 * n ^ 2 - 4 * n - 1) * r ^ (n + 1) +
      (4 * (n : ℝ) ^ 4 + 12 * n ^ 3 + 6 * n ^ 2 - 12 * n - 11) * r ^ (n + 2) +
      (-6 * (n : ℝ) ^ 4 - 12 * n ^ 3 + 6 * n ^ 2 + 12 * n - 11) * r ^ (n + 3) +
      (4 * (n : ℝ) ^ 4 + 4 * n ^ 3 - 6 * n ^ 2 + 4 * n - 1) * r ^ (n + 4) -
      (n : ℝ) ^ 4 * r ^ (n + 5) := by
  induction n with
  | zero => simp [powSum]; ring
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_five_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 6 * powSum 5 n r =
      r + 26 * r ^ 2 + 66 * r ^ 3 + 26 * r ^ 4 + r ^ 5 +
      (-(n : ℝ) ^ 5 - 5 * n ^ 4 - 10 * n ^ 3 - 10 * n ^ 2 - 5 * n - 1) * r ^ (n + 1) +
      (5 * (n : ℝ) ^ 5 + 20 * n ^ 4 + 20 * n ^ 3 - 20 * n ^ 2 - 50 * n - 26) * r ^ (n + 2) +
      (-10 * (n : ℝ) ^ 5 - 30 * n ^ 4 + 60 * n ^ 2 - 66) * r ^ (n + 3) +
      (10 * (n : ℝ) ^ 5 + 20 * n ^ 4 - 20 * n ^ 3 - 20 * n ^ 2 + 50 * n - 26) * r ^ (n + 4) +
      (-5 * (n : ℝ) ^ 5 - 5 * n ^ 4 + 10 * n ^ 3 - 10 * n ^ 2 + 5 * n - 1) * r ^ (n + 5) +
      (n : ℝ) ^ 5 * r ^ (n + 6) := by
  induction n with
  | zero => simp [powSum]; ring
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_six_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 7 * powSum 6 n r =
      r + 57 * r ^ 2 + 302 * r ^ 3 + 302 * r ^ 4 + 57 * r ^ 5 + r ^ 6 +
      (-(n : ℝ) ^ 6 - 6 * n ^ 5 - 15 * n ^ 4 - 20 * n ^ 3 - 15 * n ^ 2 - 6 * n - 1) * r ^ (n + 1) +
      (6 * (n : ℝ) ^ 6 + 30 * n ^ 5 + 45 * n ^ 4 - 20 * n ^ 3 - 135 * n ^ 2 - 150 * n - 57) * r ^ (n + 2) +
      (-15 * (n : ℝ) ^ 6 - 60 * n ^ 5 - 30 * n ^ 4 + 160 * n ^ 3 + 150 * n ^ 2 - 240 * n - 302) * r ^ (n + 3) +
      (20 * (n : ℝ) ^ 6 + 60 * n ^ 5 - 30 * n ^ 4 - 160 * n ^ 3 + 150 * n ^ 2 + 240 * n - 302) * r ^ (n + 4) +
      (-15 * (n : ℝ) ^ 6 - 30 * n ^ 5 + 45 * n ^ 4 + 20 * n ^ 3 - 135 * n ^ 2 + 150 * n - 57) * r ^ (n + 5) +
      (6 * (n : ℝ) ^ 6 + 6 * n ^ 5 - 15 * n ^ 4 + 20 * n ^ 3 - 15 * n ^ 2 + 6 * n - 1) * r ^ (n + 6) -
      (n : ℝ) ^ 6 * r ^ (n + 7) := by
  induction n with
  | zero => simp [powSum]; ring
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
lemma powSum_seven_eq (n : ℕ) (r : ℝ) :
    (1 - r) ^ 8 * powSum 7 n r =
      r + 120 * r ^ 2 + 1191 * r ^ 3 + 2416 * r ^ 4 + 1191 * r ^ 5 + 120 * r ^ 6 + r ^ 7 +
      (-(n : ℝ) ^ 7 - 7 * n ^ 6 - 21 * n ^ 5 - 35 * n ^ 4 - 35 * n ^ 3 - 21 * n ^ 2 - 7 * n - 1) * r ^ (n + 1) +
      (7 * (n : ℝ) ^ 7 + 42 * n ^ 6 + 84 * n ^ 5 - 280 * n ^ 3 - 504 * n ^ 2 - 392 * n - 120) * r ^ (n + 2) +
      (-21 * (n : ℝ) ^ 7 - 105 * n ^ 6 - 105 * n ^ 5 + 315 * n ^ 4 + 665 * n ^ 3 - 315 * n ^ 2 - 1715 * n - 1191) * r ^ (n + 3) +
      (35 * (n : ℝ) ^ 7 + 140 * n ^ 6 - 560 * n ^ 4 + 1680 * n ^ 2 - 2416) * r ^ (n + 4) +
      (-35 * (n : ℝ) ^ 7 - 105 * n ^ 6 + 105 * n ^ 5 + 315 * n ^ 4 - 665 * n ^ 3 - 315 * n ^ 2 + 1715 * n - 1191) * r ^ (n + 5) +
      (21 * (n : ℝ) ^ 7 + 42 * n ^ 6 - 84 * n ^ 5 + 280 * n ^ 3 - 504 * n ^ 2 + 392 * n - 120) * r ^ (n + 6) +
      (-7 * (n : ℝ) ^ 7 - 7 * n ^ 6 + 21 * n ^ 5 - 35 * n ^ 4 + 35 * n ^ 3 - 21 * n ^ 2 + 7 * n - 1) * r ^ (n + 7) +
      (n : ℝ) ^ 7 * r ^ (n + 8) := by
  induction n with
  | zero => simp [powSum]; ring
  | succ n ih => rw [powSum_succ_n, mul_add, ih]; push_cast; simp only [pow_add, pow_one]; ring
private lemma sum_range_eq_powSum (m N : ℕ) (r : ℝ) :
    ∑ k ∈ range (N + 1), (k : ℝ) ^ m * r ^ k = (if m = 0 then 1 else 0) + powSum m N r := by
  have hsp : range (N + 1) = insert 0 (Icc 1 N) := by ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsp, sum_insert (by simp), pow_zero, mul_one]
  cases m <;> simp [powSum]
private lemma sum_range_succ_powSum (m n : ℕ) (r : ℝ) :
    r * ∑ k ∈ range n, ((k : ℝ) + 1) ^ m * r ^ k = powSum m n r := by
  rw [mul_sum, powSum]
  refine sum_bij (fun k _ => k + 1) (fun _ h => by simp only [mem_range, mem_Icc] at h ⊢; omega)
    (fun _ _ _ _ h => by omega) (fun b hb => ⟨b - 1, by simp only [mem_range, mem_Icc] at hb ⊢; omega, by simp only [mem_Icc] at hb; omega⟩)
    (fun k _ => by push_cast; rw [pow_succ]; ring)
lemma powSum_at_one (n : ℕ) :
    powSum 0 n 1 = n ∧
    6 * powSum 2 n 1 = n * (n + 1) * (2 * n + 1) ∧
    4 * powSum 3 n 1 = n ^ 2 * (n + 1) ^ 2 ∧
    30 * powSum 4 n 1 = n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> induction n with
    | zero => simp [powSum]
    | succ n ih => rw [powSum_succ_n]; push_cast; simp only [one_pow, mul_one]; linarith
lemma le_R2_000 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (powSum 0 n r) ^ 3 ≤ 3 * r ^ 2 * powSum 2 n r := by
  let S := Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n
  let cnt : ℕ → ℕ := fun k => (S.filter fun t => t.1 + t.2.1 + t.2.2 = k).card
  let c : ℕ → ℝ := fun k => (if 3 ≤ k ∧ k ≤ n + 2 then 3 * ((k : ℝ) - 2) ^ 2 else 0) - cnt k
  have hX03 : (powSum 0 n r) ^ 3 = ∑ k ∈ Icc 3 (3 * n), (cnt k : ℝ) * r ^ k := by
    have hpow : (powSum 0 n r) ^ 3 = ∑ t ∈ S, r ^ (t.1 + t.2.1 + t.2.2) := by
      simp only [powSum, pow_zero, one_mul, S, sum_product]
      rw [show (∑ k ∈ Icc 1 n, r ^ k) ^ 3 = (∑ i ∈ Icc 1 n, r ^ i) * (∑ j ∈ Icc 1 n, r ^ j) * (∑ l ∈ Icc 1 n, r ^ l) by ring]
      simp_rw [sum_mul, mul_sum, ← pow_add]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [sum_mul]; exact sum_congr rfl fun l _ => by rw [← pow_add]; congr 1; omega
    rw [hpow, ← sum_fiberwise_of_maps_to (t := Icc 3 (3 * n)) (g := fun t => t.1 + t.2.1 + t.2.2)
      (fun _ ht => by simp only [S, mem_product, mem_Icc] at ht ⊢; omega)]
    exact sum_congr rfl fun k _ => by
      rw [sum_congr rfl fun _ ht => by rw [(mem_filter.mp ht).2], sum_const, nsmul_eq_mul]
  have hsub : Icc 3 (n + 2) ⊆ Icc 3 (3 * n) := fun _ hk => by simp only [mem_Icc] at hk ⊢; omega
  have hX2 : 3 * r ^ 2 * powSum 2 n r = ∑ k ∈ Icc 3 (3 * n),
      (if 3 ≤ k ∧ k ≤ n + 2 then 3 * ((k : ℝ) - 2) ^ 2 else 0) * r ^ k := by
    rw [powSum, mul_sum, ← sum_subset hsub (fun _ _ hnk => by rw [if_neg (fun h => hnk (mem_Icc.mpr h)), zero_mul])]
    refine sum_bij (fun j _ => j + 2) (fun _ h => by simp only [mem_Icc] at h ⊢; omega) (fun _ _ _ _ h => by omega)
      (fun b hb => ⟨b - 2, by simp only [mem_Icc] at hb ⊢; omega, by simp only [mem_Icc] at hb; omega⟩)
      (fun j hj => by rw [if_pos (by simp only [mem_Icc] at hj; omega)]; push_cast; rw [pow_add]; ring)
  have hdiff : 3 * r ^ 2 * powSum 2 n r - (powSum 0 n r) ^ 3 = ∑ k ∈ Icc 3 (3 * n), c k * r ^ k := by
    rw [hX2, hX03, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [c]; ring
  have htri : ∀ m : ℕ, ((Icc 1 m ×ˢ Icc 1 m).filter fun p => p.1 + p.2 ≤ m + 1).card = m * (m + 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hu : (Icc 1 (m + 1) ×ˢ Icc 1 (m + 1)).filter (fun p => p.1 + p.2 ≤ m + 2) =
          (Icc 1 m ×ˢ Icc 1 m).filter (fun p => p.1 + p.2 ≤ m + 1) ∪ (Icc 1 (m + 1)).image (fun i => (i, m + 2 - i)) := by
        ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_Icc, mem_union, mem_image]
        constructor
        · intro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hs⟩
          exact if h : a + b ≤ m + 1 then Or.inl ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, h⟩
          else Or.inr ⟨a, ⟨ha1, ha2⟩, by ext <;> omega⟩
        · rintro (⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, h⟩ | ⟨i, ⟨hi1, hi2⟩, he⟩)
          · exact ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, by omega⟩
          · cases he; exact ⟨⟨⟨hi1, hi2⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      rw [hu, card_union_of_disjoint (disjoint_left.mpr fun _ h1 h2 => by
          simp only [mem_filter, mem_image, mem_Icc] at h1 h2; rcases h2 with ⟨_, ⟨_, _⟩, rfl⟩; omega),
        ih, card_image_of_injOn (fun _ _ _ _ h => congr_arg Prod.fst h), Nat.card_Icc]
      have e1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
      have e2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
      have e3 : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
  have hclo : ∀ k ∈ Icc 3 (n + 2), 0 ≤ c k := fun k hk => by
    have ⟨hk1, hk2⟩ := mem_Icc.mp hk
    dsimp only [c]; rw [if_pos ⟨hk1, hk2⟩]
    have hle1 : cnt k ≤ ((Icc 1 (k - 2) ×ˢ Icc 1 (k - 2)).filter fun p => p.1 + p.2 ≤ k - 1).card :=
      card_le_card_of_injOn (fun t => (t.1, t.2.1))
        (fun t ht => by
          rcases mem_filter.mp ht with ⟨htp, hts⟩
          rcases mem_product.mp htp with ⟨ht1, ht23⟩
          rcases mem_product.mp ht23 with ⟨ht2, ht3⟩
          rcases mem_Icc.mp ht1 with ⟨ha1, ha2⟩
          rcases mem_Icc.mp ht2 with ⟨hb1, hb2⟩
          rcases mem_Icc.mp ht3 with ⟨hc1, hc2⟩
          dsimp only at hts ⊢
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha1, by omega⟩, mem_Icc.mpr ⟨hb1, by omega⟩⟩, by omega⟩)
        (fun a ha b hb h => by
          dsimp only at h
          have ha' : a.1 + a.2.1 + a.2.2 = k := (mem_filter.mp ha).2
          have hb' : b.1 + b.2.1 + b.2.2 = k := (mem_filter.mp hb).2
          have h1 : a.1 = b.1 := (Prod.mk.inj h).1; have h2 : a.2.1 = b.2.1 := (Prod.mk.inj h).2
          exact Prod.ext h1 (Prod.ext h2 (by omega)))
    have heq := htri (k - 2); rw [show k - 2 + 1 = k - 1 by omega] at heq
    have h2 : 2 * cnt k ≤ (k - 1) * (k - 2) := by
      have hm := Nat.mul_div_le ((k - 2) * (k - 1)) 2
      have hcomm : (k - 2) * (k - 1) = (k - 1) * (k - 2) := Nat.mul_comm _ _
      omega
    have h3 : (2 : ℝ) * cnt k ≤ ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)] at h3
    simp only [Nat.cast_one, Nat.cast_ofNat] at h3
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith [show 0 ≤ 6 * ((k : ℝ) - 2) ^ 2 - ((k : ℝ) - 1) * ((k : ℝ) - 2) by nlinarith]
  have hchi : ∀ k ∈ Icc (n + 3) (3 * n), c k ≤ 0 := fun k hk => by
    dsimp only [c]; rw [if_neg (by have := (mem_Icc.mp hk).1; omega)]; linarith [Nat.cast_nonneg (α := ℝ) (cnt k)]
  have hsum_c : 0 ≤ ∑ k ∈ Icc 3 (3 * n), c k := by
    have hA : ∑ k ∈ Icc 3 (3 * n), (if 3 ≤ k ∧ k ≤ n + 2 then 3 * ((k : ℝ) - 2) ^ 2 else 0) = 3 * powSum 2 n 1 := by
      rw [← sum_subset hsub (fun _ _ hnk => if_neg (fun h => hnk (mem_Icc.mpr h))), powSum, mul_sum]
      refine sum_bij (fun j _ => j - 2) (fun _ h => by simp only [mem_Icc] at h ⊢; omega)
        (fun _ ha _ hb h => by simp only [mem_Icc] at ha hb; omega)
        (fun b hb => ⟨b + 2, by simp only [mem_Icc] at hb ⊢; omega, by omega⟩)
        (fun j hj => by rw [if_pos (mem_Icc.mp hj), Nat.cast_sub (by have := (mem_Icc.mp hj).1; omega)]; simp)
    have hB : ∑ k ∈ Icc 3 (3 * n), (cnt k : ℝ) = (n : ℝ) ^ 3 := by
      have hf := card_eq_sum_card_fiberwise (s := S) (t := Icc 3 (3 * n)) (f := fun t => t.1 + t.2.1 + t.2.2)
        (fun t ht => by
          rcases mem_product.mp ht with ⟨ht1, ht23⟩
          rcases mem_product.mp ht23 with ⟨ht2, ht3⟩
          rcases mem_Icc.mp ht1 with ⟨ha1, ha2⟩
          rcases mem_Icc.mp ht2 with ⟨hb1, hb2⟩
          rcases mem_Icc.mp ht3 with ⟨hc1, hc2⟩
          dsimp only
          exact mem_Icc.mpr ⟨by omega, by omega⟩)
      have ht : S.card = n ^ 3 := by simp [S, pow_succ]; ring
      rw [← Nat.cast_sum, ← hf, ht]; push_cast; rfl
    simp only [c, sum_sub_distrib]; rw [hA, hB]
    have ⟨_, hf2, _, _⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2eq : 6 * powSum 2 n 1 = (n : ℝ) * (n + 1) * (2 * n + 1) := hf2
    nlinarith
  have hsp : Icc 3 (3 * n) = Icc 3 (n + 2) ∪ Icc (n + 3) (3 * n) := by ext k; simp only [mem_Icc, mem_union]; omega
  have hd : Disjoint (Icc 3 (n + 2)) (Icc (n + 3) (3 * n)) :=
    disjoint_left.mpr fun _ h1 h2 => by simp only [mem_Icc] at h1 h2; omega
  rw [← sub_nonneg, hdiff, hsp, sum_union hd]
  have hlo : (∑ k ∈ Icc 3 (n + 2), c k) * r ^ (n + 2) ≤ ∑ k ∈ Icc 3 (n + 2), c k * r ^ k := by
    rw [sum_mul]; exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (mem_Icc.mp hk).2) (hclo k hk)
  have hhi : (∑ k ∈ Icc (n + 3) (3 * n), c k) * r ^ (n + 3) ≤ ∑ k ∈ Icc (n + 3) (3 * n), c k * r ^ k := by
    rw [sum_mul]; exact sum_le_sum fun k hk => by nlinarith [pow_le_pow_of_le_one hr0.le hr1 (mem_Icc.mp hk).1, hchi k hk]
  have hss : ∑ k ∈ Icc 3 (n + 2), c k + ∑ k ∈ Icc (n + 3) (3 * n), c k = ∑ k ∈ Icc 3 (3 * n), c k := by
    rw [← sum_union hd, ← hsp]
  nlinarith [sum_nonneg hclo, pow_le_pow_of_le_one hr0.le hr1 (by omega : n + 2 ≤ n + 3), pow_nonneg hr0.le (n + 3)]
lemma le_R000_2 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r ^ 2 * powSum 2 n r ≤ (r + 1) * (powSum 0 n r) ^ 3 := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · have ⟨h0, h2, _, _⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [h0]; nlinarith
  have h1r : 0 < 1 - r := sub_pos.mpr hlt
  cases n with
  | zero => omega
  | succ N =>
    have hsplit : ∑ k ∈ range (2 * (N + 1)), (if k < N + 1 then (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2)
        else (2 * (N + 1 : ℝ) - k - 1) ^ 2) * r ^ k ≥ 0 := sum_nonneg fun k _ => by
      refine mul_nonneg ?_ (pow_nonneg hr0.le k)
      split_ifs with h
      · have hk : (k : ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith
      · exact sq_nonneg _
    suffices hid : (r + 1) * (powSum 0 (N + 1) r) ^ 3 - r ^ 2 * powSum 2 (N + 1) r =
        r ^ (N + 4) * ∑ k ∈ range (2 * (N + 1)),
          (if k < N + 1 then (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2)
          else (2 * (N + 1 : ℝ) - k - 1) ^ 2) * r ^ k by
      linarith [mul_nonneg (pow_nonneg hr0.le (N + 4)) hsplit]
    have hne : (1 - r) ^ 3 ≠ 0 := pow_ne_zero 3 h1r.ne'
    apply mul_left_cancel₀ hne
    have hsum1 : r * ∑ k ∈ range (N + 1), (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2) * r ^ k =
        (N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r + 2 * (N + 1 : ℝ) * powSum 1 (N + 1) r - 2 * powSum 2 (N + 1) r := by
      have := sum_range_succ_powSum 0 (N + 1) r
      have := sum_range_succ_powSum 1 (N + 1) r
      have := sum_range_succ_powSum 2 (N + 1) r
      calc _ = (N + 1 : ℝ) ^ 2 * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 0 * r ^ k) +
              2 * (N + 1 : ℝ) * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 1 * r ^ k) -
              2 * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 2 * r ^ k) := by
            simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_range_succ_powSum, sum_range_succ_powSum, sum_range_succ_powSum]
    have hsum2 : ∑ k ∈ range (N + 1), (2 * (N + 1 : ℝ) - ((N + 1 + k : ℕ) : ℝ) - 1) ^ 2 * r ^ k =
        (N : ℝ) ^ 2 * (1 + powSum 0 N r) - 2 * (N : ℝ) * powSum 1 N r + powSum 2 N r := by
      have e0 := sum_range_eq_powSum 0 N r
      have e1 := sum_range_eq_powSum 1 N r
      have e2 := sum_range_eq_powSum 2 N r
      simp only [↓reduceIte, one_ne_zero, zero_add, OfNat.ofNat_ne_zero] at e0 e1 e2
      calc _ = (N : ℝ) ^ 2 * (∑ k ∈ range (N + 1), (k : ℝ) ^ 0 * r ^ k) -
              2 * (N : ℝ) * (∑ k ∈ range (N + 1), (k : ℝ) ^ 1 * r ^ k) +
              (∑ k ∈ range (N + 1), (k : ℝ) ^ 2 * r ^ k) := by
            simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
            exact sum_congr rfl fun _ _ => by push_cast; ring
        _ = _ := by rw [e0, e1, e2]
    have hsp : ∑ k ∈ range (2 * (N + 1)), (if k < N + 1 then (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2)
        else (2 * (N + 1 : ℝ) - k - 1) ^ 2) * r ^ k =
        (∑ k ∈ range (N + 1), (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2) * r ^ k) +
        r ^ (N + 1) * ∑ k ∈ range (N + 1), (2 * (N + 1 : ℝ) - ((N + 1 + k : ℕ) : ℝ) - 1) ^ 2 * r ^ k := by
      rw [show 2 * (N + 1) = (N + 1) + (N + 1) by omega, sum_range_add, mul_sum]
      congr 1
      · exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.mp hk)]
      · exact sum_congr rfl fun k _ => by rw [if_neg (by omega), pow_add]; ring
    rw [hsp, show r ^ (N + 4) = r ^ (N + 3) * r by rw [← pow_succ], mul_add, mul_add]
    rw [show r ^ (N + 3) * r * ∑ k ∈ range (N + 1), (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2) * r ^ k =
        r ^ (N + 3) * (r * ∑ k ∈ range (N + 1), (((N + 1 : ℝ) + k + 1) ^ 2 - 3 * ((k : ℝ) + 1) ^ 2) * r ^ k) by ring,
      hsum1, hsum2]
    have p0 := powSum_zero_eq (N + 1) r; have p1 := powSum_one_eq (N + 1) r; have p2 := powSum_two_eq (N + 1) r
    have q0 := powSum_zero_eq N r; have q1 := powSum_one_eq N r; have q2 := powSum_two_eq N r
    have hX03 : (1 - r) ^ 3 * (powSum 0 (N + 1) r) ^ 3 = (r - r ^ (N + 2)) ^ 3 := by
      calc _ = ((1 - r) * powSum 0 (N + 1) r) ^ 3 := by ring
        _ = _ := by rw [p0]
    have hrhs : (1 - r) ^ 3 * (r ^ (N + 3) * ((N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r + 2 * (N + 1 : ℝ) * powSum 1 (N + 1) r -
          2 * powSum 2 (N + 1) r) + r ^ (N + 3) * r * r ^ (N + 1) * ((N : ℝ) ^ 2 * (1 + powSum 0 N r) - 2 * (N : ℝ) * powSum 1 N r + powSum 2 N r)) =
        r ^ (N + 3) * ((N + 1 : ℝ) ^ 2 * (1 - r) ^ 2 * ((1 - r) * powSum 0 (N + 1) r) +
          2 * (N + 1 : ℝ) * (1 - r) * ((1 - r) ^ 2 * powSum 1 (N + 1) r) -
          2 * ((1 - r) ^ 3 * powSum 2 (N + 1) r) +
          r * r ^ (N + 1) * ((N : ℝ) ^ 2 * (1 - r) ^ 3 + (N : ℝ) ^ 2 * (1 - r) ^ 2 * ((1 - r) * powSum 0 N r) -
            2 * (N : ℝ) * (1 - r) * ((1 - r) ^ 2 * powSum 1 N r) + (1 - r) ^ 3 * powSum 2 N r)) := by ring
    have hlhs : (1 - r) ^ 3 * ((r + 1) * powSum 0 (N + 1) r ^ 3 - r ^ 2 * powSum 2 (N + 1) r) =
        (r + 1) * ((1 - r) ^ 3 * powSum 0 (N + 1) r ^ 3) - r ^ 2 * ((1 - r) ^ 3 * powSum 2 (N + 1) r) := by ring
    rw [hlhs, hX03, p2, ← mul_add ((1 - r) ^ 3),
      show r ^ (N + 3) * ((N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r + 2 * (N + 1 : ℝ) * powSum 1 (N + 1) r - 2 * powSum 2 (N + 1) r) +
        r ^ (N + 3) * r * (r ^ (N + 1) * ((N : ℝ) ^ 2 * (1 + powSum 0 N r) - 2 * (N : ℝ) * powSum 1 N r + powSum 2 N r)) =
        r ^ (N + 3) * ((N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r + 2 * (N + 1 : ℝ) * powSum 1 (N + 1) r - 2 * powSum 2 (N + 1) r) +
          r ^ (N + 3) * r * r ^ (N + 1) * ((N : ℝ) ^ 2 * (1 + powSum 0 N r) - 2 * (N : ℝ) * powSum 1 N r + powSum 2 N r) by ring,
      hrhs, p0, p1, p2, q0, q1, q2]
    simp only [pow_add, pow_one]; push_cast; ring
lemma le_R02_3 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * (r + 1) * powSum 3 n r ≤ (r ^ 2 + 4 * r + 1) * powSum 0 n r * powSum 2 n r := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · have ⟨h0, h2, h3, _⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [h0]; nlinarith
  have h1r : 0 < 1 - r := sub_pos.mpr hlt
  cases n with
  | zero => omega
  | succ N =>
    have hnn : 0 ≤ ((N + 1 : ℝ) * (N + 2) ^ 2 - 1) + (N + 1 : ℝ) ^ 2 * r ^ (N + 1) +
        ∑ k ∈ Icc 1 N, ((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - (2 * k + 1) * ((k : ℝ) ^ 2 + k + 1)) * r ^ k := by
      have hn1 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      refine add_nonneg (add_nonneg (by nlinarith) (by positivity)) (sum_nonneg fun k hk => ?_)
      have hk1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk2 : (k : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hk).2
      have hm1 : (2 * (k : ℝ) + 1) ≤ 2 * N + 3 := by linarith
      have hm2 : (k : ℝ) ^ 2 + k + 1 ≤ (N + 1) * (N + 2) := by nlinarith
      exact mul_nonneg (by linarith [mul_le_mul hm1 hm2 (by positivity) (by positivity)]) (pow_nonneg hr0.le k)
    suffices hid : (r ^ 2 + 4 * r + 1) * powSum 0 (N + 1) r * powSum 2 (N + 1) r - r * (r + 1) * powSum 3 (N + 1) r =
        r ^ (N + 3) * (((N + 1 : ℝ) * (N + 2) ^ 2 - 1) + (N + 1 : ℝ) ^ 2 * r ^ (N + 1) +
          ∑ k ∈ Icc 1 N, ((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - (2 * k + 1) * ((k : ℝ) ^ 2 + k + 1)) * r ^ k) by
      linarith [mul_nonneg (pow_nonneg hr0.le (N + 3)) hnn]
    apply mul_left_cancel₀ (pow_ne_zero 4 h1r.ne')
    have hsum : ∑ k ∈ Icc 1 N, ((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - (2 * k + 1) * ((k : ℝ) ^ 2 + k + 1)) * r ^ k =
        ((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - 1) * powSum 0 N r - 3 * powSum 1 N r - 3 * powSum 2 N r - 2 * powSum 3 N r := by
      simp only [powSum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [hsum]
    have p0 := powSum_zero_eq (N + 1) r; have p2 := powSum_two_eq (N + 1) r; have p3 := powSum_three_eq (N + 1) r
    have q0 := powSum_zero_eq N r; have q1 := powSum_one_eq N r; have q2 := powSum_two_eq N r; have q3 := powSum_three_eq N r
    rw [show (1 - r) ^ 4 * ((r ^ 2 + 4 * r + 1) * powSum 0 (N + 1) r * powSum 2 (N + 1) r - r * (r + 1) * powSum 3 (N + 1) r) =
        (r ^ 2 + 4 * r + 1) * ((1 - r) * powSum 0 (N + 1) r) * ((1 - r) ^ 3 * powSum 2 (N + 1) r) -
        r * (r + 1) * ((1 - r) ^ 4 * powSum 3 (N + 1) r) by ring,
      p0, p2, p3,
      show (1 - r) ^ 4 * (r ^ (N + 3) * (((N + 1 : ℝ) * (N + 2) ^ 2 - 1) + (N + 1 : ℝ) ^ 2 * r ^ (N + 1) +
          (((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - 1) * powSum 0 N r - 3 * powSum 1 N r - 3 * powSum 2 N r - 2 * powSum 3 N r))) =
        r ^ (N + 3) * (((N + 1 : ℝ) * (N + 2) ^ 2 - 1) * (1 - r) ^ 4 + (N + 1 : ℝ) ^ 2 * r ^ (N + 1) * (1 - r) ^ 4 +
          ((N + 1 : ℝ) * (N + 2) * (2 * N + 3) - 1) * (1 - r) ^ 3 * ((1 - r) * powSum 0 N r) -
          3 * (1 - r) ^ 2 * ((1 - r) ^ 2 * powSum 1 N r) -
          3 * (1 - r) * ((1 - r) ^ 3 * powSum 2 N r) -
          2 * ((1 - r) ^ 4 * powSum 3 N r)) by ring,
      q0, q1, q2, q3]
    simp only [pow_add, pow_one]; push_cast; ring
lemma le_R002_4 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r ^ 2 * powSum 4 n r ≤ (r ^ 2 + 10 * r + 1) * (powSum 0 n r) ^ 2 * powSum 2 n r := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · have ⟨h0, h2, _, h4⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [h0]
    have h2' : powSum 2 n 1 = n * (n + 1) * (2 * n + 1) / 6 := by linarith
    have h4' : powSum 4 n 1 = n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30 := by linarith
    rw [h2', h4']
    have hdiff : (1 ^ 2 + 10 * 1 + 1) * (n : ℝ) ^ 2 * (n * (n + 1) * (2 * n + 1) / 6) -
        1 ^ 2 * (n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30) =
        n * (n + 1) * (2 * n + 1) * (57 * n ^ 2 - 3 * n + 1) / 30 := by ring
    linarith [show 0 ≤ (n : ℝ) * (n + 1) * (2 * n + 1) * (57 * n ^ 2 - 3 * n + 1) / 30 by
      have : 0 ≤ 57 * (n : ℝ) ^ 2 - 3 * n + 1 := by nlinarith
      positivity]
  have h1r : 0 < 1 - r := sub_pos.mpr hlt
  cases n with
  | zero => omega
  | succ N =>
    let dlo : ℕ → ℝ := fun k => (N + 1 : ℝ) ^ 4 + 4 * (k + 1) * (N + 1) ^ 3 - 2 * ((k : ℝ) + 1) ^ 4 +
      (6 * k + 5) * (N + 1) ^ 2 + 2 * (k + 1) * (N + 1)
    let dhi : ℕ → ℝ := fun k => (2 * (N + 1 : ℝ) - 1 - k) ^ 2 * (2 * (N + 1 : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2) +
      2 * (N + 1 : ℝ) * (3 * (N + 1) + 1) * (2 * (N + 1) - 1 - k) + (N + 1 : ℝ) ^ 2
    have hnn : 0 ≤ (∑ k ∈ range (N + 1), dlo k * r ^ k) + r ^ (N + 1) * ∑ k ∈ range (N + 1), dhi (N + 1 + k) * r ^ k := by
      refine add_nonneg (sum_nonneg fun k hk => mul_nonneg ?_ (pow_nonneg hr0.le k))
        (mul_nonneg (pow_nonneg hr0.le _) (sum_nonneg fun k hk => mul_nonneg ?_ (pow_nonneg hr0.le k)))
      · have hk1 : (k : ℝ) + 1 ≤ N + 1 := by exact_mod_cast (mem_range.mp hk)
        have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        dsimp only [dlo]
        have h4 : ((k : ℝ) + 1) ^ 4 ≤ (N + 1 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hk1 4
        have h3 : ((k : ℝ) + 1) ^ 4 ≤ ((k : ℝ) + 1) * (N + 1 : ℝ) ^ 3 := by
          calc ((k : ℝ) + 1) ^ 4 = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 3 := by ring
            _ ≤ ((k : ℝ) + 1) * (N + 1 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hk1 3) (by linarith)
        have hpos1 : 0 ≤ (6 * (k : ℝ) + 5) * (N + 1 : ℝ) ^ 2 + 2 * (k + 1) * (N + 1) := by positivity
        have hpos2 : 0 ≤ ((k : ℝ) + 1) * (N + 1 : ℝ) ^ 3 := by positivity
        linarith
      · have hk1 : (k : ℝ) ≤ N := by exact_mod_cast (by have := mem_range.mp hk; omega : k ≤ N)
        have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        dsimp only [dhi]; push_cast
        have hsub : 0 ≤ 2 * ((N : ℝ) + 1) - 1 - ((N : ℝ) + 1 + k) := by linarith
        nlinarith [sq_nonneg (2 * ((N : ℝ) + 1) - 1 - ((N : ℝ) + 1 + k))]
    suffices hid : (r ^ 2 + 10 * r + 1) * (powSum 0 (N + 1) r) ^ 2 * powSum 2 (N + 1) r - r ^ 2 * powSum 4 (N + 1) r =
        r ^ (N + 4) * ((∑ k ∈ range (N + 1), dlo k * r ^ k) + r ^ (N + 1) * ∑ k ∈ range (N + 1), dhi (N + 1 + k) * r ^ k) by
      linarith [mul_nonneg (pow_nonneg hr0.le (N + 4)) hnn]
    apply mul_left_cancel₀ (pow_ne_zero 5 h1r.ne')
    have hs1 : r * ∑ k ∈ range (N + 1), dlo k * r ^ k =
        ((N + 1 : ℝ) ^ 4 + 5 * (N + 1) ^ 2) * powSum 0 (N + 1) r +
        (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * powSum 1 (N + 1) r -
        6 * (N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r - 2 * powSum 4 (N + 1) r := by
      calc _ = ((N + 1 : ℝ) ^ 4 - (N + 1) ^ 2) * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 0 * r ^ k) +
              (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 1 * r ^ k) -
              2 * (r * ∑ k ∈ range (N + 1), ((k : ℝ) + 1) ^ 4 * r ^ k) := by
            simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [dlo]; ring
        _ = _ := by rw [sum_range_succ_powSum, sum_range_succ_powSum, sum_range_succ_powSum]; ring
    have hs2 : ∑ k ∈ range (N + 1), dhi (N + 1 + k) * r ^ k =
        (3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 + powSum 0 N r) +
        (-4 * (N : ℝ) ^ 3 - 18 * N ^ 2 - 26 * N - 8) * powSum 1 N r +
        6 * powSum 2 N r + 4 * powSum 3 N r + powSum 4 N r := by
      have e0 := sum_range_eq_powSum 0 N r; have e1 := sum_range_eq_powSum 1 N r
      have e2 := sum_range_eq_powSum 2 N r; have e3 := sum_range_eq_powSum 3 N r; have e4 := sum_range_eq_powSum 4 N r
      simp only [↓reduceIte, one_ne_zero, zero_add, OfNat.ofNat_ne_zero] at e0 e1 e2 e3 e4
      rw [← e0, ← e1, ← e2, ← e3, ← e4]
      simp_rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [dhi]; push_cast; simp only [pow_zero, pow_one, one_mul]; ring
    rw [show r ^ (N + 4) = r ^ (N + 3) * r by rw [← pow_succ], mul_add,
      show r ^ (N + 3) * r * ∑ k ∈ range (N + 1), dlo k * r ^ k = r ^ (N + 3) * (r * ∑ k ∈ range (N + 1), dlo k * r ^ k) by ring,
      hs1, hs2]
    have p0 := powSum_zero_eq (N + 1) r; have p1 := powSum_one_eq (N + 1) r; have p2 := powSum_two_eq (N + 1) r
    have p4 := powSum_four_eq (N + 1) r
    have q0 := powSum_zero_eq N r; have q1 := powSum_one_eq N r; have q2 := powSum_two_eq N r
    have q3 := powSum_three_eq N r; have q4 := powSum_four_eq N r
    have hX02 : (1 - r) ^ 2 * (powSum 0 (N + 1) r) ^ 2 = (r - r ^ (N + 2)) ^ 2 := by
      calc _ = ((1 - r) * powSum 0 (N + 1) r) ^ 2 := by ring
        _ = _ := by rw [p0]
    have hlhs : (1 - r) ^ 5 * ((r ^ 2 + 10 * r + 1) * (powSum 0 (N + 1) r) ^ 2 * powSum 2 (N + 1) r - r ^ 2 * powSum 4 (N + 1) r) =
        (r ^ 2 + 10 * r + 1) * ((1 - r) ^ 2 * (powSum 0 (N + 1) r) ^ 2) * ((1 - r) ^ 3 * powSum 2 (N + 1) r) -
        r ^ 2 * ((1 - r) ^ 5 * powSum 4 (N + 1) r) := by ring
    have hrhs : (1 - r) ^ 5 * (r ^ (N + 3) * (((N + 1 : ℝ) ^ 4 + 5 * (N + 1) ^ 2) * powSum 0 (N + 1) r +
          (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * powSum 1 (N + 1) r -
          6 * (N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r - 2 * powSum 4 (N + 1) r) +
          r ^ (N + 3) * r * r ^ (N + 1) * ((3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 + powSum 0 N r) +
            (-4 * (N : ℝ) ^ 3 - 18 * N ^ 2 - 26 * N - 8) * powSum 1 N r +
            6 * powSum 2 N r + 4 * powSum 3 N r + powSum 4 N r)) =
        r ^ (N + 3) * (((N + 1 : ℝ) ^ 4 - (N + 1) ^ 2) * (1 - r) ^ 4 * ((1 - r) * powSum 0 (N + 1) r) +
          (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * (1 - r) ^ 3 * ((1 - r) ^ 2 * powSum 1 (N + 1) r) -
          2 * ((1 - r) ^ 5 * powSum 4 (N + 1) r) +
          r * r ^ (N + 1) * ((3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 - r) ^ 5 +
            (3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 - r) ^ 4 * ((1 - r) * powSum 0 N r) +
            (-4 * (N : ℝ) ^ 3 - 18 * N ^ 2 - 26 * N - 8) * (1 - r) ^ 3 * ((1 - r) ^ 2 * powSum 1 N r) +
            6 * (1 - r) ^ 2 * ((1 - r) ^ 3 * powSum 2 N r) +
            4 * (1 - r) * ((1 - r) ^ 4 * powSum 3 N r) +
            ((1 - r) ^ 5 * powSum 4 N r))) := by ring
    rw [hlhs, hX02, p2, p4,
      show r ^ (N + 3) * (((N + 1 : ℝ) ^ 4 + 5 * (N + 1) ^ 2) * powSum 0 (N + 1) r +
          (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * powSum 1 (N + 1) r -
          6 * (N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r - 2 * powSum 4 (N + 1) r) +
        r ^ (N + 3) * r * (r ^ (N + 1) * ((3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 + powSum 0 N r) +
          (-4 * (N : ℝ) ^ 3 - 18 * N ^ 2 - 26 * N - 8) * powSum 1 N r +
          6 * powSum 2 N r + 4 * powSum 3 N r + powSum 4 N r)) =
        r ^ (N + 3) * (((N + 1 : ℝ) ^ 4 + 5 * (N + 1) ^ 2) * powSum 0 (N + 1) r +
          (4 * (N + 1 : ℝ) ^ 3 + 6 * (N + 1) ^ 2 + 2 * (N + 1)) * powSum 1 (N + 1) r -
          6 * (N + 1 : ℝ) ^ 2 * powSum 0 (N + 1) r - 2 * powSum 4 (N + 1) r) +
          r ^ (N + 3) * r * r ^ (N + 1) * ((3 * (N : ℝ) ^ 4 + 14 * N ^ 3 + 21 * N ^ 2 + 10 * N + 1) * (1 + powSum 0 N r) +
            (-4 * (N : ℝ) ^ 3 - 18 * N ^ 2 - 26 * N - 8) * powSum 1 N r +
            6 * powSum 2 N r + 4 * powSum 3 N r + powSum 4 N r) by ring,
      hrhs, p0, p1, p4, q0, q1, q2, q3, q4]
    simp only [pow_add, pow_one]; push_cast; ring
lemma le_R22_04 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (r + 1) * powSum 0 n r * powSum 4 n r ≤ (r ^ 2 + 10 * r + 1) * (powSum 2 n r) ^ 2 := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · have ⟨h0, h2, _, h4⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [h0]
    have h2' : powSum 2 n 1 = n * (n + 1) * (2 * n + 1) / 6 := by linarith
    have h4' : powSum 4 n 1 = n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30 := by linarith
    rw [h2', h4']
    have hdiff : (1 ^ 2 + 10 * 1 + 1) * (n * (n + 1) * (2 * n + 1) / 6) ^ 2 -
        (1 + 1) * n * (n * (n + 1) * (2 * n + 1) * (3 * n ^ 2 + 3 * n - 1) / 30) =
        (n : ℝ) ^ 2 * (n + 1) * (2 * n + 1) * (7 * n ^ 2 + 12 * n + 6) / 15 := by ring
    linarith [show 0 ≤ (n : ℝ) ^ 2 * (n + 1) * (2 * n + 1) * (7 * n ^ 2 + 12 * n + 6) / 15 by positivity]
  have h1r : 0 < 1 - r := sub_pos.mpr hlt
  cases n with
  | zero => omega
  | succ N =>
    let e : ℕ → ℝ := fun k => (N + 1 : ℝ) ^ 3 + 2 * ((N + 1 : ℝ) - k) *
      ((k : ℝ) * (N + 1) ^ 2 + (3 * (k : ℝ) ^ 2 + 4 * k + 2) * (N + 1) + ((k : ℝ) + 1) ^ 2 * (k + 2))
    have hnn : 0 ≤ ∑ k ∈ range (N + 2), e k * r ^ k := sum_nonneg fun k hk => by
      have hk1 : (k : ℝ) ≤ N + 1 := by exact_mod_cast (by have := mem_range.mp hk; omega : k ≤ N + 1)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; have hn0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      exact mul_nonneg (by
        dsimp only [e]
        have hp : 0 ≤ (k : ℝ) * (N + 1) ^ 2 + (3 * (k : ℝ) ^ 2 + 4 * k + 2) * (N + 1) + ((k : ℝ) + 1) ^ 2 * (k + 2) := by positivity
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ N + 1) 3]) (pow_nonneg hr0.le k)
    suffices hid : (r ^ 2 + 10 * r + 1) * (powSum 2 (N + 1) r) ^ 2 - (r + 1) * powSum 0 (N + 1) r * powSum 4 (N + 1) r =
        (N + 1 : ℝ) * r ^ (N + 3) * ∑ k ∈ range (N + 2), e k * r ^ k by
      linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ N + 1) (pow_nonneg hr0.le (N + 3))) hnn]
    apply mul_left_cancel₀ (pow_ne_zero 6 h1r.ne')
    have hs : ∑ k ∈ range (N + 2), e k * r ^ k =
        ((N + 1 : ℝ) ^ 3 + 4 * (N + 1) ^ 2 + 4 * (N + 1)) * (1 + powSum 0 (N + 1) r) +
        (2 * (N + 1 : ℝ) ^ 3 + 8 * (N + 1) ^ 2 + 6 * (N + 1) - 4) * powSum 1 (N + 1) r +
        (4 * (N + 1 : ℝ) ^ 2 - 10) * powSum 2 (N + 1) r +
        (-4 * (N + 1 : ℝ) - 8) * powSum 3 (N + 1) r - 2 * powSum 4 (N + 1) r := by
      have e0 := sum_range_eq_powSum 0 (N + 1) r; have e1 := sum_range_eq_powSum 1 (N + 1) r
      have e2 := sum_range_eq_powSum 2 (N + 1) r; have e3 := sum_range_eq_powSum 3 (N + 1) r
      have e4 := sum_range_eq_powSum 4 (N + 1) r
      simp only [↓reduceIte, one_ne_zero, zero_add, OfNat.ofNat_ne_zero] at e0 e1 e2 e3 e4
      rw [← e0, ← e1, ← e2, ← e3, ← e4]
      simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [e]; simp only [pow_zero, pow_one, one_mul]; ring
    rw [hs]
    have p0 := powSum_zero_eq (N + 1) r; have p1 := powSum_one_eq (N + 1) r; have p2 := powSum_two_eq (N + 1) r
    have p3 := powSum_three_eq (N + 1) r; have p4 := powSum_four_eq (N + 1) r
    have hX2_2 : (1 - r) ^ 6 * (powSum 2 (N + 1) r) ^ 2 = ((1 - r) ^ 3 * powSum 2 (N + 1) r) ^ 2 := by ring
    rw [show (1 - r) ^ 6 * ((r ^ 2 + 10 * r + 1) * (powSum 2 (N + 1) r) ^ 2 - (r + 1) * powSum 0 (N + 1) r * powSum 4 (N + 1) r) =
        (r ^ 2 + 10 * r + 1) * ((1 - r) ^ 6 * (powSum 2 (N + 1) r) ^ 2) -
        (r + 1) * ((1 - r) * powSum 0 (N + 1) r) * ((1 - r) ^ 5 * powSum 4 (N + 1) r) by ring,
      hX2_2, p0, p2, p4,
      show (1 - r) ^ 6 * ((N + 1 : ℝ) * r ^ (N + 3) * (((N + 1 : ℝ) ^ 3 + 4 * (N + 1) ^ 2 + 4 * (N + 1)) * (1 + powSum 0 (N + 1) r) +
          (2 * (N + 1 : ℝ) ^ 3 + 8 * (N + 1) ^ 2 + 6 * (N + 1) - 4) * powSum 1 (N + 1) r +
          (4 * (N + 1 : ℝ) ^ 2 - 10) * powSum 2 (N + 1) r +
          (-4 * (N + 1 : ℝ) - 8) * powSum 3 (N + 1) r - 2 * powSum 4 (N + 1) r)) =
        (N + 1 : ℝ) * r ^ (N + 3) * (((N + 1 : ℝ) ^ 3 + 4 * (N + 1) ^ 2 + 4 * (N + 1)) * (1 - r) ^ 6 +
          ((N + 1 : ℝ) ^ 3 + 4 * (N + 1) ^ 2 + 4 * (N + 1)) * (1 - r) ^ 5 * ((1 - r) * powSum 0 (N + 1) r) +
          (2 * (N + 1 : ℝ) ^ 3 + 8 * (N + 1) ^ 2 + 6 * (N + 1) - 4) * (1 - r) ^ 4 * ((1 - r) ^ 2 * powSum 1 (N + 1) r) +
          (4 * (N + 1 : ℝ) ^ 2 - 10) * (1 - r) ^ 3 * ((1 - r) ^ 3 * powSum 2 (N + 1) r) +
          (-4 * (N + 1 : ℝ) - 8) * (1 - r) ^ 2 * ((1 - r) ^ 4 * powSum 3 (N + 1) r) -
          2 * (1 - r) * ((1 - r) ^ 5 * powSum 4 (N + 1) r)) by ring,
      p0, p1, p2, p3, p4]
    simp only [pow_add, pow_one]; push_cast; ring
private lemma c_lo_nonneg (n k : ℕ) (hn : 1 ≤ n) (hk : k < n) :
    0 ≤ -12 * (k : ℝ) ^ 7 - 42 * k ^ 6 * n - 84 * k ^ 6 + 168 * k ^ 5 * n ^ 2 + 126 * k ^ 5 * n - 294 * k ^ 5 +
      420 * k ^ 4 * n ^ 2 + 315 * k ^ 4 * n - 630 * k ^ 4 + 1400 * k ^ 3 * n ^ 2 + 1680 * k ^ 3 * n - 798 * k ^ 3 +
      1680 * k ^ 2 * n ^ 2 + 2247 * k ^ 2 * n - 546 * k ^ 2 + 1372 * k * n ^ 2 + 1974 * k * n - 156 * k +
      420 * n ^ 2 + 630 * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 ≤ (k : ℝ) / n := by positivity
  have hL1 : (k : ℝ) / n ≤ 1 := (div_le_one hn0).mpr (by exact_mod_cast hk.le)
  set L : ℝ := k / n
  have hkL : (k : ℝ) = L * n := by dsimp [L]; field_simp
  rw [hkL]
  have h7 : 0 ≤ -12 * L ^ 7 - 42 * L ^ 6 + 168 * L ^ 5 := by nlinarith [pow_nonneg hL0 5, pow_le_one₀ hL0 hL1 (n := 2)]
  have h6 : 0 ≤ -84 * L ^ 6 + 126 * L ^ 5 + 420 * L ^ 4 := by nlinarith [pow_nonneg hL0 4, pow_le_one₀ hL0 hL1 (n := 2)]
  have h5 : 0 ≤ -294 * L ^ 5 + 315 * L ^ 4 + 1400 * L ^ 3 := by nlinarith [pow_nonneg hL0 3, pow_le_one₀ hL0 hL1 (n := 2)]
  have h4 : 0 ≤ -630 * L ^ 4 + 1680 * L ^ 3 + 1680 * L ^ 2 := by nlinarith [pow_nonneg hL0 2, pow_le_one₀ hL0 hL1 (n := 2)]
  have h3 : 0 ≤ -798 * L ^ 3 + 2247 * L ^ 2 + 1372 * L := by nlinarith [hL0, pow_le_one₀ hL0 hL1 (n := 2)]
  have h2 : 0 ≤ -546 * L ^ 2 + 1974 * L + 420 := by nlinarith [hL0, hL1]
  have h1 : 0 ≤ 630 - 156 * L := by linarith
  have heq : -12 * (L * n) ^ 7 - 42 * (L * n) ^ 6 * n - 84 * (L * n) ^ 6 + 168 * (L * n) ^ 5 * n ^ 2 +
      126 * (L * n) ^ 5 * n - 294 * (L * n) ^ 5 + 420 * (L * n) ^ 4 * n ^ 2 + 315 * (L * n) ^ 4 * n -
      630 * (L * n) ^ 4 + 1400 * (L * n) ^ 3 * n ^ 2 + 1680 * (L * n) ^ 3 * n - 798 * (L * n) ^ 3 +
      1680 * (L * n) ^ 2 * n ^ 2 + 2247 * (L * n) ^ 2 * n - 546 * (L * n) ^ 2 + 1372 * (L * n) * n ^ 2 +
      1974 * (L * n) * n - 156 * (L * n) + 420 * n ^ 2 + 630 * n =
      (-12 * L ^ 7 - 42 * L ^ 6 + 168 * L ^ 5) * n ^ 7 + (-84 * L ^ 6 + 126 * L ^ 5 + 420 * L ^ 4) * n ^ 6 +
      (-294 * L ^ 5 + 315 * L ^ 4 + 1400 * L ^ 3) * n ^ 5 + (-630 * L ^ 4 + 1680 * L ^ 3 + 1680 * L ^ 2) * n ^ 4 +
      (-798 * L ^ 3 + 2247 * L ^ 2 + 1372 * L) * n ^ 3 + (-546 * L ^ 2 + 1974 * L + 420) * n ^ 2 +
      (630 - 156 * L) * n := by ring
  rw [heq]; positivity
private lemma c_hi_nonneg (n j : ℕ) (hn : 1 ≤ n) (hj : j < n) :
    0 ≤ (114 * (n : ℝ) ^ 7 + 966 * n ^ 6 + 2765 * n ^ 5 + 840 * n ^ 4 - 4739 * n ^ 3 - 3486 * n ^ 2 + 2490 * n + 2520) +
      (504 * (n : ℝ) ^ 6 + 1722 * n ^ 5 - 3150 * n ^ 4 - 11340 * n ^ 3 - 4060 * n ^ 2 + 10374 * n + 8220) * j +
      (-42 * (n : ℝ) ^ 5 - 3780 * n ^ 4 - 7980 * n ^ 3 + 1260 * n ^ 2 + 15561 * n + 11172) * j ^ 2 +
      (-1260 * (n : ℝ) ^ 4 - 2100 * n ^ 3 + 3640 * n ^ 2 + 11760 * n + 8358) * j ^ 3 +
      (210 * (n : ℝ) ^ 3 + 1890 * n ^ 2 + 4935 * n + 3780) * j ^ 4 +
      (336 * (n : ℝ) ^ 2 + 1134 * n + 1050) * j ^ 5 +
      (126 * (n : ℝ) + 168) * j ^ 6 + 12 * (j : ℝ) ^ 7 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set v : ℝ := (n : ℝ) - 1 - j
  have hv0 : 0 ≤ v := by
    dsimp [v]
    have hjR : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    linarith
  have hvn : v ≤ n := by dsimp [v]; linarith [Nat.cast_nonneg (α := ℝ) j]
  set L : ℝ := v / n; set u : ℝ := 1 - L
  have hL0 : 0 ≤ L := by positivity
  have hL1 : L ≤ 1 := (div_le_one hn0).mpr hvn
  have hu0 : 0 ≤ u := sub_nonneg.mpr hL1
  have hu1 : u ≤ 1 := by linarith
  have hjL : (j : ℝ) = n - 1 - L * n := by
    have : L * n = v := by dsimp [L]; field_simp
    dsimp [v] at this; linarith
  set p7 := -12 * L ^ 7 + 210 * L ^ 6 - 1344 * L ^ 5 + 4200 * L ^ 4 - 5880 * L ^ 3 + 2940 * L ^ 2
  set p6 := 84 * L ^ 6 - 882 * L ^ 5 + 3360 * L ^ 4 - 3360 * L ^ 3 - 2520 * L ^ 2 + 3780 * L
  set p5 := -294 * L ^ 5 + 2625 * L ^ 4 - 7000 * L ^ 3 + 7770 * L ^ 2 - 4200 * L + 2100
  set p4 := 630 * L ^ 4 - 3360 * L ^ 3 + 4620 * L ^ 2 + 840 * L - 1260
  set p3 := -798 * L ^ 3 + 2835 * L ^ 2 - 1736 * L + 630
  set p2 := 546 * L ^ 2 - 798 * L
  set p1 := -156 * L
  have hp7 : 0 ≤ p7 := by
    have : p7 = L ^ 2 * (114 + 732 * u + 1308 * u ^ 2 + 624 * u ^ 3 + 150 * u ^ 4 + 12 * u ^ 5) := by dsimp [p7, u]; ring
    rw [this]; positivity
  have hp6 : 0 ≤ p6 := by
    have : p6 = L * (462 + 2268 * u + u ^ 2 * (2268 - 672 * u - 462 * u ^ 2 - 84 * u ^ 3)) := by dsimp [p6, u]; ring
    rw [this]
    have hq : 0 ≤ 2268 - 672 * u - 462 * u ^ 2 - 84 * u ^ 3 := by
      have := pow_le_one₀ hu0 hu1 (n := 2); have := pow_le_one₀ hu0 hu1 (n := 3); nlinarith
    positivity
  have hp5 : 0 ≤ p5 := by
    have : p5 = (1001 - 420 * u ^ 2 - 560 * u ^ 3) + 630 * u + 1155 * u ^ 4 + 294 * u ^ 5 := by dsimp [p5, u]; ring
    rw [this]
    have := pow_le_one₀ hu0 hu1 (n := 2); have := pow_le_one₀ hu0 hu1 (n := 3); nlinarith [pow_nonneg hu0 4, pow_nonneg hu0 5]
  have hp54 : 0 ≤ p5 + p4 := by
    have : p5 + p4 = 840 * (1 - 2 * L + 2 * L ^ 2) ^ 2 + 7 * L ^ 2 * (810 - 520 * L - 15 * L ^ 2 - 42 * L ^ 3) := by dsimp [p5, p4]; ring
    rw [this]
    have := pow_le_one₀ hL0 hL1 (n := 2); have := pow_le_one₀ hL0 hL1 (n := 3); nlinarith [sq_nonneg (1 - 2 * L + 2 * L ^ 2), sq_nonneg L]
  have hp3 : 0 ≤ p3 := by
    have hsq : 0 ≤ 630 - 1736 * L + 2037 * L ^ 2 := by nlinarith [sq_nonneg (2037 * L - 868)]
    have : p3 ≥ 630 - 1736 * L + 2037 * L ^ 2 := by dsimp [p3]; nlinarith [mul_nonneg (pow_nonneg hL0 2) (sub_nonneg.mpr hL1)]
    linarith
  have hp321 : 0 ≤ p3 + p2 + p1 := by
    have hq : 0 ≤ 798 * L ^ 2 - 491 * L + 107 := by nlinarith [sq_nonneg (1596 * L - 491)]
    have : p3 + p2 + p1 = 523 * (1 - 2 * L) ^ 2 + (1 - L) * (798 * L ^ 2 - 491 * L + 107) := by dsimp [p3, p2, p1]; ring
    rw [this]; exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hL1) hq)
  have hrew : (114 * (n : ℝ) ^ 7 + 966 * n ^ 6 + 2765 * n ^ 5 + 840 * n ^ 4 - 4739 * n ^ 3 - 3486 * n ^ 2 + 2490 * n + 2520) +
      (504 * (n : ℝ) ^ 6 + 1722 * n ^ 5 - 3150 * n ^ 4 - 11340 * n ^ 3 - 4060 * n ^ 2 + 10374 * n + 8220) * j +
      (-42 * (n : ℝ) ^ 5 - 3780 * n ^ 4 - 7980 * n ^ 3 + 1260 * n ^ 2 + 15561 * n + 11172) * j ^ 2 +
      (-1260 * (n : ℝ) ^ 4 - 2100 * n ^ 3 + 3640 * n ^ 2 + 11760 * n + 8358) * j ^ 3 +
      (210 * (n : ℝ) ^ 3 + 1890 * n ^ 2 + 4935 * n + 3780) * j ^ 4 +
      (336 * (n : ℝ) ^ 2 + 1134 * n + 1050) * j ^ 5 +
      (126 * (n : ℝ) + 168) * j ^ 6 + 12 * (j : ℝ) ^ 7 =
      p7 * n ^ 7 + p6 * n ^ 6 + n ^ 4 * (p5 * (n - 1) + (p5 + p4)) +
      n ^ 2 * (p3 + p2 + p1) + p3 * n ^ 2 * (n - 1) + (156 * L) * n * (n - 1) := by
    rw [hjL]; dsimp [p7, p6, p5, p4, p3, p2, p1]; ring
  rw [hrew]
  have hn_sub : 0 ≤ (n : ℝ) - 1 := by linarith
  have t1 : 0 ≤ p7 * (n : ℝ) ^ 7 := mul_nonneg hp7 (pow_nonneg hn0.le 7)
  have t2 : 0 ≤ p6 * (n : ℝ) ^ 6 := mul_nonneg hp6 (pow_nonneg hn0.le 6)
  have t3 : 0 ≤ (n : ℝ) ^ 4 * (p5 * (n - 1) + (p5 + p4)) := mul_nonneg (pow_nonneg hn0.le 4) (add_nonneg (mul_nonneg hp5 hn_sub) hp54)
  have t4 : 0 ≤ (n : ℝ) ^ 2 * (p3 + p2 + p1) := mul_nonneg (sq_nonneg _) hp321
  have t5 : 0 ≤ p3 * (n : ℝ) ^ 2 * (n - 1) := mul_nonneg (mul_nonneg hp3 (sq_nonneg _)) hn_sub
  have t6 : 0 ≤ (156 * L) * (n : ℝ) * (n - 1) := mul_nonneg (mul_nonneg (by positivity) hn0.le) hn_sub
  linarith
lemma le_R222_033 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (r + 1) ^ 3 * powSum 0 n r * (powSum 3 n r) ^ 2 ≤ (r ^ 2 + 4 * r + 1) ^ 2 * (powSum 2 n r) ^ 3 := by
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · have ⟨h0, h2, h3, _⟩ := powSum_at_one n; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2' : powSum 2 n 1 = n * (n + 1) * (2 * n + 1) / 6 := by linarith
    have h3' : powSum 3 n 1 = n ^ 2 * (n + 1) ^ 2 / 4 := by linarith
    rw [h0, h2', h3']; nlinarith [sq_nonneg ((n : ℝ) * (n + 1)), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
  have h1r : 0 < 1 - r := sub_pos.mpr hlt
  cases n with
  | zero => omega
  | succ N =>
    set nR : ℝ := N + 1
    let clo : ℕ → ℝ := fun k => -12 * (k : ℝ) ^ 7 - 42 * k ^ 6 * nR - 84 * k ^ 6 + 168 * k ^ 5 * nR ^ 2 +
      126 * k ^ 5 * nR - 294 * k ^ 5 + 420 * k ^ 4 * nR ^ 2 + 315 * k ^ 4 * nR - 630 * k ^ 4 +
      1400 * k ^ 3 * nR ^ 2 + 1680 * k ^ 3 * nR - 798 * k ^ 3 + 1680 * k ^ 2 * nR ^ 2 + 2247 * k ^ 2 * nR -
      546 * k ^ 2 + 1372 * k * nR ^ 2 + 1974 * k * nR - 156 * k + 420 * nR ^ 2 + 630 * nR
    let cmid : ℝ := 114 * nR ^ 7 + 462 * nR ^ 6 + 1211 * nR ^ 5 + 1470 * nR ^ 4 + 301 * nR ^ 3 - 252 * nR ^ 2 - 156 * nR
    let chi : ℕ → ℝ := fun j =>
      (114 * nR ^ 7 + 966 * nR ^ 6 + 2765 * nR ^ 5 + 840 * nR ^ 4 - 4739 * nR ^ 3 - 3486 * nR ^ 2 + 2490 * nR + 2520) +
      (504 * nR ^ 6 + 1722 * nR ^ 5 - 3150 * nR ^ 4 - 11340 * nR ^ 3 - 4060 * nR ^ 2 + 10374 * nR + 8220) * j +
      (-42 * nR ^ 5 - 3780 * nR ^ 4 - 7980 * nR ^ 3 + 1260 * nR ^ 2 + 15561 * nR + 11172) * j ^ 2 +
      (-1260 * nR ^ 4 - 2100 * nR ^ 3 + 3640 * nR ^ 2 + 11760 * nR + 8358) * j ^ 3 +
      (210 * nR ^ 3 + 1890 * nR ^ 2 + 4935 * nR + 3780) * j ^ 4 +
      (336 * nR ^ 2 + 1134 * nR + 1050) * j ^ 5 +
      (126 * nR + 168) * j ^ 6 + 12 * (j : ℝ) ^ 7
    have hnn : 0 ≤ (∑ k ∈ range (N + 1), clo k * r ^ k) + cmid * r ^ (N + 1) +
        r ^ (N + 2) * (∑ j ∈ range (N + 1), chi j * r ^ j) + 210 * nR ^ 5 * r ^ (2 * N + 3) := by
      have hn1 : 1 ≤ nR := by dsimp [nR]; linarith [Nat.cast_nonneg (α := ℝ) N]
      have hmid : 0 ≤ cmid := by dsimp [cmid]; nlinarith [pow_nonneg (by linarith : 0 ≤ nR) 2, pow_nonneg (by linarith : 0 ≤ nR) 3, pow_nonneg (by linarith : 0 ≤ nR) 5]
      refine add_nonneg (add_nonneg (add_nonneg
        (sum_nonneg fun k hk => mul_nonneg (by simpa [clo, nR] using c_lo_nonneg (N + 1) k (by omega) (mem_range.mp hk)) (pow_nonneg hr0.le k))
        (mul_nonneg hmid (pow_nonneg hr0.le _)))
        (mul_nonneg (pow_nonneg hr0.le _) (sum_nonneg fun j hj => mul_nonneg (by simpa [chi, nR] using c_hi_nonneg (N + 1) j (by omega) (mem_range.mp hj)) (pow_nonneg hr0.le j))))
        (by positivity)
    suffices hid : 210 * ((r ^ 2 + 4 * r + 1) ^ 2 * (powSum 2 (N + 1) r) ^ 3 - (r + 1) ^ 3 * powSum 0 (N + 1) r * (powSum 3 (N + 1) r) ^ 2) =
        nR * r ^ (N + 4) * ((∑ k ∈ range (N + 1), clo k * r ^ k) + cmid * r ^ (N + 1) +
          r ^ (N + 2) * (∑ j ∈ range (N + 1), chi j * r ^ j) + 210 * nR ^ 5 * r ^ (2 * N + 3)) by
      have hpos : 0 ≤ nR * r ^ (N + 4) := by positivity
      linarith [mul_nonneg hpos hnn]
    apply mul_left_cancel₀ (pow_ne_zero 9 h1r.ne')
    have e0 := sum_range_eq_powSum 0 N r; have e1 := sum_range_eq_powSum 1 N r
    have e2 := sum_range_eq_powSum 2 N r; have e3 := sum_range_eq_powSum 3 N r
    have e4 := sum_range_eq_powSum 4 N r; have e5 := sum_range_eq_powSum 5 N r
    have e6 := sum_range_eq_powSum 6 N r; have e7 := sum_range_eq_powSum 7 N r
    simp only [↓reduceIte, one_ne_zero, zero_add, OfNat.ofNat_ne_zero] at e0 e1 e2 e3 e4 e5 e6 e7
    have hslo : ∑ k ∈ range (N + 1), clo k * r ^ k =
        (420 * nR ^ 2 + 630 * nR) * (1 + powSum 0 N r) +
        (1372 * nR ^ 2 + 1974 * nR - 156) * powSum 1 N r +
        (1680 * nR ^ 2 + 2247 * nR - 546) * powSum 2 N r +
        (1400 * nR ^ 2 + 1680 * nR - 798) * powSum 3 N r +
        (420 * nR ^ 2 + 315 * nR - 630) * powSum 4 N r +
        (168 * nR ^ 2 + 126 * nR - 294) * powSum 5 N r +
        (-42 * nR - 84) * powSum 6 N r - 12 * powSum 7 N r := by
      rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
      simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [clo]; ring
    have hshi : ∑ j ∈ range (N + 1), chi j * r ^ j =
        (114 * nR ^ 7 + 966 * nR ^ 6 + 2765 * nR ^ 5 + 840 * nR ^ 4 - 4739 * nR ^ 3 - 3486 * nR ^ 2 + 2490 * nR + 2520) * (1 + powSum 0 N r) +
        (504 * nR ^ 6 + 1722 * nR ^ 5 - 3150 * nR ^ 4 - 11340 * nR ^ 3 - 4060 * nR ^ 2 + 10374 * nR + 8220) * powSum 1 N r +
        (-42 * nR ^ 5 - 3780 * nR ^ 4 - 7980 * nR ^ 3 + 1260 * nR ^ 2 + 15561 * nR + 11172) * powSum 2 N r +
        (-1260 * nR ^ 4 - 2100 * nR ^ 3 + 3640 * nR ^ 2 + 11760 * nR + 8358) * powSum 3 N r +
        (210 * nR ^ 3 + 1890 * nR ^ 2 + 4935 * nR + 3780) * powSum 4 N r +
        (336 * nR ^ 2 + 1134 * nR + 1050) * powSum 5 N r +
        (126 * nR + 168) * powSum 6 N r + 12 * powSum 7 N r := by
      rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
      simp_rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by dsimp only [chi]; ring
    rw [hslo, hshi]
    have p0 := powSum_zero_eq (N + 1) r; have p2 := powSum_two_eq (N + 1) r; have p3 := powSum_three_eq (N + 1) r
    have q0 := powSum_zero_eq N r; have q1 := powSum_one_eq N r; have q2 := powSum_two_eq N r; have q3 := powSum_three_eq N r
    have q4 := powSum_four_eq N r; have q5 := powSum_five_eq N r; have q6 := powSum_six_eq N r; have q7 := powSum_seven_eq N r
    set c0 := 420 * nR ^ 2 + 630 * nR; set c1 := 1372 * nR ^ 2 + 1974 * nR - 156
    set c2 := 1680 * nR ^ 2 + 2247 * nR - 546; set c3 := 1400 * nR ^ 2 + 1680 * nR - 798
    set c4 := 420 * nR ^ 2 + 315 * nR - 630; set c5 := 168 * nR ^ 2 + 126 * nR - 294
    set c6 := -42 * nR - 84
    set h0 := 114 * nR ^ 7 + 966 * nR ^ 6 + 2765 * nR ^ 5 + 840 * nR ^ 4 - 4739 * nR ^ 3 - 3486 * nR ^ 2 + 2490 * nR + 2520
    set h1 := 504 * nR ^ 6 + 1722 * nR ^ 5 - 3150 * nR ^ 4 - 11340 * nR ^ 3 - 4060 * nR ^ 2 + 10374 * nR + 8220
    set h2 := -42 * nR ^ 5 - 3780 * nR ^ 4 - 7980 * nR ^ 3 + 1260 * nR ^ 2 + 15561 * nR + 11172
    set h3 := -1260 * nR ^ 4 - 2100 * nR ^ 3 + 3640 * nR ^ 2 + 11760 * nR + 8358
    set h4 := 210 * nR ^ 3 + 1890 * nR ^ 2 + 4935 * nR + 3780
    set h5 := 336 * nR ^ 2 + 1134 * nR + 1050; set h6 := 126 * nR + 168
    set A2 := r + r ^ 2 - (nR + 1) ^ 2 * r ^ (N + 2) + (2 * nR ^ 2 + 2 * nR - 1) * r ^ (N + 3) - nR ^ 2 * r ^ (N + 4)
    set A3 := r + 4 * r ^ 2 + r ^ 3 - (nR + 1) ^ 3 * r ^ (N + 2) + (3 * nR ^ 3 + 6 * nR ^ 2 - 4) * r ^ (N + 3) -
      (3 * nR ^ 3 + 3 * nR ^ 2 - 3 * nR + 1) * r ^ (N + 4) + nR ^ 3 * r ^ (N + 5)
    have hX2_3 : (1 - r) ^ 9 * (powSum 2 (N + 1) r) ^ 3 = A2 ^ 3 := by
      have hp2' : (1 - r) ^ 3 * powSum 2 (N + 1) r = A2 := by simpa [nR, A2] using p2
      calc _ = ((1 - r) ^ 3 * powSum 2 (N + 1) r) ^ 3 := by ring
        _ = _ := by rw [hp2']
    have hX3_2 : (1 - r) ^ 8 * (powSum 3 (N + 1) r) ^ 2 = A3 ^ 2 := by
      have hp3' : (1 - r) ^ 4 * powSum 3 (N + 1) r = A3 := by simpa [nR, A3] using p3
      calc _ = ((1 - r) ^ 4 * powSum 3 (N + 1) r) ^ 2 := by ring
        _ = _ := by rw [hp3']
    have hlhs : (1 - r) ^ 9 * (210 * ((r ^ 2 + 4 * r + 1) ^ 2 * (powSum 2 (N + 1) r) ^ 3 - (r + 1) ^ 3 * powSum 0 (N + 1) r * (powSum 3 (N + 1) r) ^ 2)) =
        210 * ((r ^ 2 + 4 * r + 1) ^ 2 * A2 ^ 3 - (r + 1) ^ 3 * (r - r ^ (N + 2)) * A3 ^ 2) := by
      calc _ = 210 * ((r ^ 2 + 4 * r + 1) ^ 2 * ((1 - r) ^ 9 * (powSum 2 (N + 1) r) ^ 3) -
              (r + 1) ^ 3 * ((1 - r) * powSum 0 (N + 1) r) * ((1 - r) ^ 8 * (powSum 3 (N + 1) r) ^ 2)) := by ring
        _ = _ := by rw [hX2_3, p0, hX3_2]
    rw [hlhs]
    have hfac : (1 - r) ^ 9 * (nR * r ^ (N + 4) * (c0 * (1 + powSum 0 N r) + c1 * powSum 1 N r + c2 * powSum 2 N r + c3 * powSum 3 N r +
        c4 * powSum 4 N r + c5 * powSum 5 N r + c6 * powSum 6 N r - 12 * powSum 7 N r + cmid * r ^ (N + 1) +
        r ^ (N + 2) * (h0 * (1 + powSum 0 N r) + h1 * powSum 1 N r + h2 * powSum 2 N r + h3 * powSum 3 N r +
          h4 * powSum 4 N r + h5 * powSum 5 N r + h6 * powSum 6 N r + 12 * powSum 7 N r) + 210 * nR ^ 5 * r ^ (2 * N + 3))) =
        nR * r ^ (N + 4) * ((1 - r) ^ 9 * (c0 + cmid * r ^ (N + 1) + h0 * r ^ (N + 2) + 210 * nR ^ 5 * r ^ (2 * N + 3)) +
          (c0 + h0 * r ^ (N + 2)) * (1 - r) ^ 8 * ((1 - r) * powSum 0 N r) +
          (c1 + h1 * r ^ (N + 2)) * (1 - r) ^ 7 * ((1 - r) ^ 2 * powSum 1 N r) +
          (c2 + h2 * r ^ (N + 2)) * (1 - r) ^ 6 * ((1 - r) ^ 3 * powSum 2 N r) +
          (c3 + h3 * r ^ (N + 2)) * (1 - r) ^ 5 * ((1 - r) ^ 4 * powSum 3 N r) +
          (c4 + h4 * r ^ (N + 2)) * (1 - r) ^ 4 * ((1 - r) ^ 5 * powSum 4 N r) +
          (c5 + h5 * r ^ (N + 2)) * (1 - r) ^ 3 * ((1 - r) ^ 6 * powSum 5 N r) +
          (c6 + h6 * r ^ (N + 2)) * (1 - r) ^ 2 * ((1 - r) ^ 7 * powSum 6 N r) +
          (-12 + 12 * r ^ (N + 2)) * (1 - r) * ((1 - r) ^ 8 * powSum 7 N r)) := by ring
    rw [hfac, q0, q1, q2, q3, q4, q5, q6, q7]
    simp only [show ∀ a : ℕ, r ^ (N + a) = r ^ N * r ^ a from fun a => pow_add r N a,
      show r ^ (2 * N + 3) = r ^ N * r ^ N * r ^ 3 by rw [← pow_add, ← pow_add]; congr 1; omega]
    have hN : (N : ℝ) = nR - 1 := by dsimp [nR]; ring
    rw [hN]
    dsimp only [A2, A3, c0, c1, c2, c3, c4, c5, c6, cmid, h0, h1, h2, h3, h4, h5, h6]
    ring
lemma leRDerivative1 (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - r ^ n) * (1 - r ^ (((n : ℝ) - 1) / 2)) / (1 - r) ^ 2 ≤
      ((1 - r ^ n) - n * r ^ (n - 1) * (1 - r)) / (1 - r) ^ 2 ∧
    ((1 - r ^ n) - n * r ^ (n - 1) * (1 - r)) / (1 - r) ^ 2 ≤
      (1 - r ^ n) ^ 2 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hden : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1r
  have hsq : r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) = r := by rw [← Real.rpow_add hr0]; norm_num
  constructor
  · rw [div_le_div_iff_of_pos_right hden]
    set a := r ^ (-(1 / 2 : ℝ)); set b := r ^ (1 / 2 : ℝ)
    have ha : 0 < a := Real.rpow_pos_of_pos hr0 _
    have hb : 0 < b := Real.rpow_pos_of_pos hr0 _
    have hab : a * b = 1 := by dsimp [a, b]; rw [← Real.rpow_add hr0]; norm_num
    have hdiff : 0 < a - b := by
      have : b < 1 := Real.rpow_lt_one hr0.le hr1 (by norm_num)
      have : 1 < a := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr0 hr1 (by norm_num)
      linarith
    have htel : ∑ k ∈ range n, r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2) * (a - b) =
        r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) / 2) := by
      calc ∑ k ∈ range n, r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2) * (a - b)
          = ∑ k ∈ range n, (r ^ ((n : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) - r ^ ((n : ℝ) / 2 - (k : ℝ))) :=
            sum_congr rfl fun k _ => by
              dsimp [a, b]; rw [mul_sub, ← Real.rpow_add hr0, ← Real.rpow_add hr0]; push_cast
              congr 1 <;> congr 1 <;> ring
        _ = r ^ ((n : ℝ) / 2 - (n : ℝ)) - r ^ ((n : ℝ) / 2 - (0 : ℕ)) := by
            simpa using Finset.sum_range_sub (fun k : ℕ => r ^ ((n : ℝ) / 2 - (k : ℝ))) n
        _ = r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) / 2) := by congr 1 <;> congr 1 <;> ring
    have hge : (n : ℝ) ≤ ∑ k ∈ range n, r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2) := by
      have hrev : ∑ k ∈ range n, r ^ ((n : ℝ) / 2 - ((n - 1 - k : ℕ) : ℝ) - 1 / 2) =
          ∑ k ∈ range n, r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2) :=
        Finset.sum_range_reflect (fun k => r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2)) n
      have h2 : 2 * (n : ℝ) ≤ ∑ k ∈ range n,
          (r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2) + r ^ ((n : ℝ) / 2 - ((n - 1 - k : ℕ) : ℝ) - 1 / 2)) := by
        calc 2 * (n : ℝ) = ∑ _k ∈ range n, (2 : ℝ) := by simp [mul_comm]
          _ ≤ _ := sum_le_sum fun k hk => by
              have hlt : k ≤ n - 1 := by have := mem_range.mp hk; omega
              set x := r ^ ((n : ℝ) / 2 - (k : ℝ) - 1 / 2)
              have hx : 0 < x := Real.rpow_pos_of_pos hr0 _
              have hy : r ^ ((n : ℝ) / 2 - ((n - 1 - k : ℕ) : ℝ) - 1 / 2) = x⁻¹ := by
                dsimp [x]; rw [← Real.rpow_neg hr0.le]; congr 1
                rw [Nat.cast_sub hlt, Nat.cast_sub hn]; push_cast; ring
              rw [hy]; have : 0 ≤ (x - 1) ^ 2 := sq_nonneg _; field_simp [hx.ne']; linarith
      rw [sum_add_distrib, hrev] at h2; linarith
    have hmain : (n : ℝ) * (a - b) ≤ r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) / 2) := by
      rw [← htel, ← sum_mul]; exact mul_le_mul_of_nonneg_right hge hdiff.le
    have hfac : (1 - r ^ n) - n * r ^ (n - 1) * (1 - r) - (1 - r ^ n) * (1 - r ^ (((n : ℝ) - 1) / 2)) =
        r ^ ((n : ℝ) - 1 / 2) * (r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) / 2) - (n : ℝ) * (a - b)) := by
      have h1r_eq : 1 - r = b * (a - b) := by
        dsimp [a, b]; rw [mul_sub, ← Real.rpow_add hr0, ← Real.rpow_add hr0]; norm_num
      have hrn : r ^ n = r ^ (n : ℝ) := (Real.rpow_natCast r n).symm
      have hrn1 : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
        rw [← Real.rpow_natCast r (n - 1), Nat.cast_sub hn]; push_cast; rfl
      rw [h1r_eq, hrn, hrn1]
      have e1 : r ^ ((n : ℝ) - 1 / 2) * r ^ (-(n : ℝ) / 2) = r ^ (((n : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hr0]; congr 1; ring
      have e2 : r ^ ((n : ℝ) - 1 / 2) * r ^ ((n : ℝ) / 2) = r ^ (n : ℝ) * r ^ (((n : ℝ) - 1) / 2) := by
        rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 1; ring
      have e3 : r ^ ((n : ℝ) - 1 / 2) = r ^ ((n : ℝ) - 1) * b := by
        dsimp [b]; rw [← Real.rpow_add hr0]; congr 1; ring
      symm
      calc r ^ ((n : ℝ) - 1 / 2) * (r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) / 2) - n * (a - b))
          = r ^ ((n : ℝ) - 1 / 2) * r ^ (-(n : ℝ) / 2) - r ^ ((n : ℝ) - 1 / 2) * r ^ ((n : ℝ) / 2) - n * (r ^ ((n : ℝ) - 1 / 2) * (a - b)) := by ring
        _ = r ^ (((n : ℝ) - 1) / 2) - r ^ (n : ℝ) * r ^ (((n : ℝ) - 1) / 2) - n * (r ^ ((n : ℝ) - 1) * b * (a - b)) := by rw [e1, e2, e3]
        _ = (1 - r ^ (n : ℝ)) - n * r ^ ((n : ℝ) - 1) * (b * (a - b)) - (1 - r ^ (n : ℝ)) * (1 - r ^ (((n : ℝ) - 1) / 2)) := by ring
    linarith [mul_nonneg (Real.rpow_nonneg hr0.le ((n : ℝ) - 1 / 2)) (sub_nonneg.mpr hmain)]
  · rw [div_le_div_iff_of_pos_right hden]
    have hsum : (1 - r ^ n) = (1 - r) * ∑ k ∈ range n, r ^ k := by rw [mul_comm]; exact (geom_sum_mul_neg r n).symm
    have hle : ∑ k ∈ range n, r ^ k ≤ n := by
      calc ∑ k ∈ range n, r ^ k ≤ ∑ _k ∈ range n, (1 : ℝ) := sum_le_sum fun k _ => pow_le_one₀ hr0.le hr1.le
        _ = n := by simp
    have hmul : 1 - r ^ n ≤ (n : ℝ) * (1 - r) := by rw [hsum]; nlinarith
    have hrn1 : r ^ n = r ^ (n - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have : r ^ n * (1 - r ^ n) ≤ (n : ℝ) * r ^ (n - 1) * (1 - r) := by
      calc r ^ n * (1 - r ^ n) ≤ r ^ n * ((n : ℝ) * (1 - r)) := mul_le_mul_of_nonneg_left hmul (pow_nonneg hr0.le n)
        _ = r * ((n : ℝ) * r ^ (n - 1) * (1 - r)) := by rw [hrn1]; ring
        _ ≤ 1 * ((n : ℝ) * r ^ (n - 1) * (1 - r)) := mul_le_mul_of_nonneg_right hr1.le (by positivity)
        _ = _ := one_mul _
    nlinarith
lemma leRRational1 (n : ℕ) (hn : 6924 ≤ n) {r : ℝ} (hr0 : Real.exp (-Real.sqrt (2 / Real.sqrt 3 / n)) < r) (hr1 : r < 1) :
    24 ≤ (1 - r ^ ((n : ℝ) / 12)) * (1 - r ^ (((n : ℝ) - 12) / 24)) / ((1 - r) * (1 - r ^ n)) := by
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr0
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hnr : 0 < 1 - r ^ n := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (by omega))
  have hr_lb : Real.exp (-1 / 72 : ℝ) < r := by
    refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hr0
    rw [show (-1 / 72 : ℝ) = -(1 / 72) by norm_num, neg_le_neg_iff]
    have hsq3 : (1.7 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hval : 2 / Real.sqrt 3 / (n : ℝ) ≤ (1 / 72 : ℝ) ^ 2 := by
      have hnR : (6924 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : 2 / Real.sqrt 3 ≤ 2 / 1.7 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq3.le
      calc 2 / Real.sqrt 3 / (n : ℝ) ≤ (2 / 1.7) / 6924 := div_le_div₀ (by positivity) h1 (by norm_num) hnR
        _ ≤ (1 / 72 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, hval⟩)
  have h1 : 1 - r ^ (288 : ℕ) ≤ 1 - r ^ (((n : ℝ) - 12) / 24) := by
    have hexp1 : ((288 : ℕ) : ℝ) ≤ ((n : ℝ) - 12) / 24 := by
      have : (6924 : ℝ) ≤ n := by exact_mod_cast hn
      norm_num; linarith
    have : r ^ (((n : ℝ) - 12) / 24) ≤ r ^ ((288 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr_pos hr1.le hexp1
    rw [Real.rpow_natCast] at this; linarith
  have h2 : (1 - r ^ (48 : ℕ)) / (1 - r ^ (576 : ℕ)) ≤ (1 - r ^ ((n : ℝ) / 12)) / (1 - r ^ n) := by
    set x := r ^ ((n : ℝ) / 12); set y := r ^ (48 : ℕ)
    have hx0 : 0 < x := Real.rpow_pos_of_pos hr_pos _
    have hy0 : 0 < y := pow_pos hr_pos _
    have hxy : x ≤ y := by
      rw [show y = r ^ ((48 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
      have hexp2 : ((48 : ℕ) : ℝ) ≤ (n : ℝ) / 12 := by
        have : (6924 : ℝ) ≤ n := by exact_mod_cast hn
        norm_num; linarith
      exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr1.le hexp2
    have hy1 : y < 1 := pow_lt_one₀ hr_pos.le hr1 (by omega)
    have hx1 : x < 1 := lt_of_le_of_lt hxy hy1
    have h12x : x ^ 12 = r ^ n := by
      rw [← Real.rpow_natCast x 12, ← Real.rpow_mul hr_pos.le]; norm_num [show (n : ℝ) / 12 * 12 = n by ring]
    have h12y : y ^ 12 = r ^ (576 : ℕ) := by dsimp [y]; rw [← pow_mul]
    rw [← h12x, ← h12y]
    have hg : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) / (1 - t ^ 12) = (∑ k ∈ range 12, t ^ k)⁻¹ := fun t ht0 ht1 => by
      have hs : 0 < ∑ k ∈ range 12, t ^ k := sum_pos (fun _ _ => pow_pos ht0 _) ⟨0, by simp⟩
      have hm : (1 - t) * ∑ k ∈ range 12, t ^ k = 1 - t ^ 12 := by rw [mul_comm]; exact geom_sum_mul_neg t 12
      field_simp [hs.ne', (sub_pos.mpr (pow_lt_one₀ ht0.le ht1 (by omega : 12 ≠ 0))).ne']; linarith
    rw [hg y hy0 hy1, hg x hx0 hx1]
    exact inv_anti₀ (sum_pos (fun _ _ => pow_pos hx0 _) ⟨0, by simp⟩) (sum_le_sum fun k _ => pow_le_pow_left₀ hx0.le hxy k)
  have h576 : 1 - r ^ (576 : ℕ) = (1 - r ^ (288 : ℕ)) * (1 + r ^ (288 : ℕ)) := by
    rw [show (576 : ℕ) = 288 * 2 by norm_num, pow_mul]; ring
  have h288_pos : 0 < 1 - r ^ (288 : ℕ) := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr1 (by omega))
  have hstep : (1 - r ^ (48 : ℕ)) / ((1 - r) * (1 + r ^ (288 : ℕ))) ≤
      (1 - r ^ ((n : ℝ) / 12)) * (1 - r ^ (((n : ℝ) - 12) / 24)) / ((1 - r) * (1 - r ^ n)) := by
    have hmul := mul_le_mul h2 h1 h288_pos.le (div_nonneg (sub_pos.mpr (Real.rpow_lt_one hr_pos.le hr1 (by positivity))).le hnr.le)
    have hmul2 := div_le_div_of_nonneg_right hmul h1r.le
    rw [h576] at hmul2
    calc (1 - r ^ (48 : ℕ)) / ((1 - r) * (1 + r ^ (288 : ℕ)))
        = (1 - r ^ (48 : ℕ)) / ((1 - r ^ (288 : ℕ)) * (1 + r ^ (288 : ℕ))) * (1 - r ^ (288 : ℕ)) / (1 - r) := by
          field_simp [h288_pos.ne', h1r.ne', (by positivity : 0 < 1 + r ^ (288 : ℕ)).ne']
      _ ≤ (1 - r ^ ((n : ℝ) / 12)) / (1 - r ^ n) * (1 - r ^ (((n : ℝ) - 12) / 24)) / (1 - r) := hmul2
      _ = _ := by field_simp [hnr.ne', h1r.ne']
  refine le_trans ?_ hstep
  rw [le_div_iff₀ (mul_pos h1r (by positivity))]
  let f : ℝ → ℝ := fun t => (1 - t ^ 48) - 24 * (1 - t) * (1 + t ^ 288)
  suffices hanti : AntitoneOn f (Set.Icc (Real.exp (-1 / 72 : ℝ)) 1) by
    have hge := hanti ⟨hr_lb.le, hr1.le⟩ ⟨by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 / 72 : ℝ) ≤ 0)], le_rfl⟩ hr1.le
    dsimp [f] at hge; norm_num at hge; linarith
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) (by fun_prop) fun t ht => ?_
  rw [interior_Icc] at ht
  have ht0 : 0 < t := lt_trans (Real.exp_pos _) ht.1
  have ht1 : t < 1 := ht.2
  have hd : HasDerivAt f (24 * (1 - 2 * t ^ 48 + t ^ 288) - 48 * (1 - t) * (t ^ 47 + 144 * t ^ 287)) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 48 t))
    have h2 := ((hasDerivAt_const t (24 : ℝ)).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)))
    have h3 := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 288 t))
    have h4 := h1.sub (h2.mul h3)
    have heq : (0 - (48 : ℝ) * t ^ 47 - ((0 * (1 - t) + 24 * (0 - 1)) * (1 + t ^ 288) + 24 * (1 - t) * (0 + (288 : ℝ) * t ^ 287))) =
        24 * (1 - 2 * t ^ 48 + t ^ 288) - 48 * (1 - t) * (t ^ 47 + 144 * t ^ 287) := by ring
    exact heq ▸ h4
  rw [hd.deriv]
  have h1 : 24 * (1 - 2 * t ^ 48 + t ^ 288) - 48 * (1 - t) * (t ^ 47 + 144 * t ^ 287) ≤ 24 * t ^ 48 * (t ^ (-48 : ℤ) + t ^ 240 - 2) := by
    have hnn : 0 ≤ 48 * (1 - t) * (t ^ 47 + 144 * t ^ 287) := by positivity
    have heq : t ^ 48 * (t ^ (-48 : ℤ) + t ^ 240 - 2) = 1 - 2 * t ^ 48 + t ^ 288 := by
      have hz : t ^ (48 : ℕ) * t ^ (-48 : ℤ) = 1 := by rw [← zpow_natCast t 48, ← zpow_add₀ ht0.ne']; norm_num
      have hp : t ^ (48 : ℕ) * t ^ (240 : ℕ) = t ^ (288 : ℕ) := by rw [← pow_add]
      linarith
    linarith
  refine le_trans h1 (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
  have hlog : -1 / 72 ≤ Real.log t ∧ Real.log t ≤ 0 :=
    ⟨by rw [← Real.log_exp (-1 / 72 : ℝ)]; exact Real.log_le_log (Real.exp_pos _) ht.1.le, Real.log_nonpos ht0.le ht1.le⟩
  set s := -Real.log t
  have hs0 : 0 ≤ s := by linarith
  have hs1 : s ≤ 1 / 72 := by linarith
  have hconv : Real.exp (48 * s) + Real.exp (-240 * s) - 2 ≤ 0 := by
    have hexp_c : ConvexOn ℝ Set.univ Real.exp := convexOn_exp
    have := hexp_c.2 (Set.mem_univ (48 * (1 / 72 : ℝ))) (Set.mem_univ 0) (by linarith : 0 ≤ 72 * s) (by linarith : 0 ≤ 1 - 72 * s) (by ring)
    have h1s : (72 * s) • (48 * (1 / 72 : ℝ)) + (1 - 72 * s) • (0 : ℝ) = 48 * s := by simp [smul_eq_mul]; ring
    rw [h1s] at this; simp only [smul_eq_mul, Real.exp_zero] at this
    have h2 := hexp_c.2 (Set.mem_univ (-240 * (1 / 72 : ℝ))) (Set.mem_univ 0) (by linarith : 0 ≤ 72 * s) (by linarith : 0 ≤ 1 - 72 * s) (by ring)
    have h2s : (72 * s) • (-240 * (1 / 72 : ℝ)) + (1 - 72 * s) • (0 : ℝ) = -240 * s := by simp [smul_eq_mul]; ring
    rw [h2s] at h2; simp only [smul_eq_mul, Real.exp_zero] at h2
    have he1 : Real.exp (2 / 3 : ℝ) < 1.95 := by
      have := Real.exp_bound (x := 2 / 3) (n := 6) (by norm_num) (by norm_num)
      have hb : ∑ m ∈ range 6, (2 / 3 : ℝ) ^ m / (m.factorial : ℝ) + |2 / 3| ^ 6 * (7 / ((Nat.factorial 6 : ℝ) * 6)) ≤ 1.949 := by norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [abs_le] at this; linarith
    have he2 : Real.exp (-10 / 3 : ℝ) < 0.05 := by
      have : Real.exp (10 / 3 : ℝ) > 20 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := 10 / 3) (by norm_num) 6
        have hb : (20 : ℝ) < ∑ m ∈ range 6, (10 / 3 : ℝ) ^ m / (m.factorial : ℝ) := by norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      rw [show (-10 / 3 : ℝ) = -(10 / 3) by norm_num, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    have hnorm : Real.exp (48 * (1 / 72 : ℝ)) + Real.exp (-240 * (1 / 72 : ℝ)) - 2 ≤ 0 := by norm_num at he1 he2 ⊢; linarith
    nlinarith
  have htz1 : t ^ (-48 : ℤ) = Real.exp (48 * s) := by
    rw [show t = Real.exp (-s) by dsimp [s]; rw [neg_neg, Real.exp_log ht0], ← Real.rpow_intCast, ← Real.exp_mul]; congr 1; push_cast; ring
  have htz2 : t ^ (240 : ℕ) = Real.exp (-240 * s) := by
    rw [show t = Real.exp (-s) by dsimp [s]; rw [neg_neg, Real.exp_log ht0], ← Real.exp_nat_mul]; congr 1; ring
  rw [htz1, htz2]; exact hconv
end

section

noncomputable def alpha : ℝ := 2 / √3
lemma alpha_pos : 0 < alpha := by dsimp [alpha]; positivity
lemma alpha_lt : alpha < 1.15471 := by
  dsimp [alpha]; rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg 3]
lemma alpha_gt : 1.1547 < alpha := by
  dsimp [alpha]; rw [lt_div_iff₀ (by positivity)]
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg 3]
noncomputable def r0 (n : ℕ) : ℝ := exp (-√(alpha / n))
noncomputable def theta0 (n : ℕ) (r : ℝ) : ℝ :=
  if r < 1 then (1 - r) / (3 * (1 - r ^ n)) else 1 / (3 * n)
def j0 (n : ℕ) : ℕ := Nat.log 2 n
noncomputable def lam (n : ℕ) (r : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 n, r ^ k
lemma lam_eq_div {n : ℕ} {r : ℝ} (hr1 : r ≠ 1) : lam n r = (r - r ^ (n + 1)) / (1 - r) := by
  dsimp [lam]
  have h : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [h, Finset.sum_image (fun _ _ _ _ h => by omega)]
  have : ∑ j ∈ Finset.range n, r ^ (j + 1) = r * ∑ j ∈ Finset.range n, r ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
  rw [this, geom_sum_eq hr1]; field_simp [sub_ne_zero.mpr hr1]; ring
lemma lam_one (n : ℕ) : lam n 1 = n := by simp [lam]
lemma lam_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) : 0 < lam n r :=
  Finset.sum_pos (fun k _ => pow_pos hr k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
lemma lam_mono {n : ℕ} {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : lam n r ≤ lam n s :=
  Finset.sum_le_sum fun k _ => pow_le_pow_left₀ hr hrs k
lemma r0_pos (n : ℕ) : 0 < r0 n := exp_pos _
lemma r0_lt_one {n : ℕ} (hn : 1 ≤ n) : r0 n < 1 := by
  dsimp [r0]; rw [exp_lt_one_iff]; have := alpha_pos; have : 0 < √(alpha / n) := sqrt_pos.mpr (by positivity); linarith
lemma r0_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : r0 m ≤ r0 n := by
  dsimp [r0]; apply exp_le_exp.mpr; apply neg_le_neg; apply sqrt_le_sqrt
  exact div_le_div_of_nonneg_left alpha_pos.le (by positivity) (by exact_mod_cast hmn)
lemma r0_7000_bounds : 0.9872384 < r0 7000 ∧ r0 7000 < 0.987239 := by
  have hs_lo : 0.0128435 < √(alpha / 7000) := by
    have h1 : (0.0128435 : ℝ) ^ 2 < alpha / 7000 := by
      rw [lt_div_iff₀ (by norm_num)]; linarith [alpha_gt]
    nlinarith [sq_sqrt (by have := alpha_pos; positivity : (0 : ℝ) ≤ alpha / 7000), sqrt_nonneg (alpha / 7000)]
  have hs_hi : √(alpha / 7000) < 0.01284363 := by
    have h1 : alpha / 7000 < (0.01284363 : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by norm_num)]; linarith [alpha_lt]
    nlinarith [sq_sqrt (by have := alpha_pos; positivity : (0 : ℝ) ≤ alpha / 7000), sqrt_nonneg (alpha / 7000)]
  have he_lo : (1.0129263 : ℝ) < exp 0.0128435 := by
    have h := Real.sum_le_exp_of_nonneg (x := 0.0128435) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have he_hi : exp 0.01284363 < 1.0129265 := by
    have h := Real.exp_bound (x := 0.01284363) (n := 5) (by norm_num) (by norm_num)
    rw [abs_le] at h; norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  dsimp [r0]; rw [exp_neg]
  constructor
  · have h1 : exp √(alpha / 7000) < exp 0.01284363 := exp_lt_exp.mpr hs_hi
    have h2 : (exp 0.01284363)⁻¹ < (exp √(alpha / 7000))⁻¹ := inv_strictAnti₀ (exp_pos _) h1
    have h3 : (0.9872384 : ℝ) < (1.0129265 : ℝ)⁻¹ := by norm_num
    have h4 : (1.0129265 : ℝ)⁻¹ < (exp 0.01284363)⁻¹ := inv_strictAnti₀ (exp_pos _) he_hi
    linarith
  · have h1 : exp 0.0128435 < exp √(alpha / 7000) := exp_lt_exp.mpr hs_lo
    have h2 : (exp √(alpha / 7000))⁻¹ < (exp 0.0128435)⁻¹ := inv_strictAnti₀ (exp_pos _) h1
    have h3 : (1.0129263 : ℝ)⁻¹ < (0.987239 : ℝ) := by norm_num
    have h4 : (exp 0.0128435)⁻¹ < (1.0129263 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he_lo
    linarith
lemma lam_gt_77 {n : ℕ} (hn : 7000 < n) {r : ℝ} (hr0 : r0 n < r) : 77.36 < lam n r := by
  have hrm : r0 7000 ≤ r := le_trans (r0_mono (by norm_num) hn.le) hr0.le
  have hsub : lam 7000 (r0 7000) ≤ lam n r := by
    calc lam 7000 (r0 7000) ≤ lam 7000 r := lam_mono (r0_pos 7000).le hrm
      _ ≤ lam n r := Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, le_trans (Finset.mem_Icc.mp hk).2 hn.le⟩)
          (fun k _ _ => pow_nonneg (le_trans (r0_pos 7000).le hrm) k)
  refine lt_of_lt_of_le ?_ hsub
  have hb := r0_7000_bounds
  rw [lam_eq_div (r0_lt_one (by norm_num)).ne]
  have hp : r0 7000 ^ 7001 < 0.000001 := by
    calc r0 7000 ^ 7001 ≤ (0.987239 : ℝ) ^ 7001 := pow_le_pow_left₀ (r0_pos 7000).le hb.2.le _
      _ ≤ exp (-0.0127 * 7001) := by
          have : (0.987239 : ℝ) ≤ exp (-0.0127) := by
            have := add_one_le_exp (-0.0127 : ℝ); linarith
          calc _ ≤ (exp (-0.0127)) ^ 7001 := pow_le_pow_left₀ (by norm_num) this _
            _ = _ := by rw [← exp_nat_mul]; congr 1; norm_num
      _ ≤ exp (-15) := exp_le_exp.mpr (by norm_num)
      _ < 0.000001 := by
          rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
          have h := Real.sum_le_exp_of_nonneg (x := (15 : ℝ)) (by norm_num) 15
          norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  rw [lt_div_iff₀ (by linarith [hb.2])]
  nlinarith [hb.1, hb.2, hp]
lemma theta0_eq_div_lam {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    theta0 n r = r / (3 * lam n r) := by
  dsimp [theta0]
  split_ifs with h
  · rw [lam_eq_div h.ne]
    have h1 : 1 - r ≠ 0 := by linarith
    have h2 : 1 - r ^ n ≠ 0 := by linarith [pow_lt_one₀ hr0.le h (by omega : n ≠ 0)]
    have h3 : r - r ^ (n + 1) = r * (1 - r ^ n) := by rw [pow_succ']; ring
    rw [h3]; field_simp [hr0.ne', h1, h2]
  · rw [le_antisymm hr1 (not_lt.mp h), lam_one]
noncomputable def f_P (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (2 * r ^ (2 * k) + r ^ k) / (1 + r ^ k + r ^ (2 * k))
noncomputable def g_P (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
lemma polyDEF_P_zero_eval {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
    (polyD_P n 0).eval₂ (Int.castRingHom ℂ) z = ∏ k ∈ Finset.Icc 2 (n - 1), (1 + z ^ k + z ^ (2 * k)) := by
  rw [polyD_P_zero n hn]
  simp only [Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
lemma f_P_zero (n : ℕ) : f_P n 0 = 0 := by
  dsimp [f_P]; refine Finset.sum_eq_zero fun k hk => ?_
  have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  have h2k0 : 2 * k ≠ 0 := by omega
  simp [zero_pow hk0, zero_pow h2k0]
lemma f_P_one {n : ℕ} (hn : 2 ≤ n) : f_P n 1 = ((n ^ 2 - n - 2 : ℕ) : ℝ) / 2 := by
  dsimp [f_P]
  have h1 : ∀ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * (2 * (1 : ℝ) ^ (2 * k) + (1 : ℝ) ^ k) / (1 + (1 : ℝ) ^ k + (1 : ℝ) ^ (2 * k)) = (k : ℝ) := fun k _ => by norm_num
  rw [Finset.sum_congr rfl h1]
  have hsum : 2 * ∑ k ∈ Finset.Icc 2 (n - 1), k = n ^ 2 - n - 2 := by
    have ha : ∑ k ∈ Finset.range n, k = ∑ k ∈ Finset.Icc 2 (n - 1), k + 1 := by
      have : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [this, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have hg := Finset.sum_range_id n
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have : n * (n - 1) = n ^ 2 - n := by rw [Nat.mul_sub_left_distrib, mul_one, sq]
    omega
  have hcast : ((2 * ∑ k ∈ Finset.Icc 2 (n - 1), k : ℕ) : ℝ) = ((n ^ 2 - n - 2 : ℕ) : ℝ) := congr_arg Nat.cast hsum
  push_cast at hcast; linarith
lemma f_P_hasDerivAt (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (f_P n) (g_P n r / r) r := by
  dsimp only [f_P, g_P]; rw [Finset.sum_div]
  refine HasDerivAt.fun_sum fun k hk => ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  have hden : 0 < 1 + r ^ k + r ^ (2 * k) := by positivity
  have hn := ((hasDerivAt_pow (𝕜 := ℝ) (2 * k) r).const_mul 2 |>.add (hasDerivAt_pow (𝕜 := ℝ) k r)).const_mul (k : ℝ)
  have hd := ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow (𝕜 := ℝ) k r)).add (hasDerivAt_pow (𝕜 := ℝ) (2 * k) r)
  refine (hn.div hd hden.ne').congr_deriv ?_
  have hp2 : r ^ (2 * k) = r ^ k * r ^ k := by rw [← pow_add, two_mul]
  have hp1 : r ^ (k - 1) * r = r ^ k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hp21 : r ^ (2 * k - 1) * r = r ^ (2 * k) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hnum : (2 * (2 * (k : ℝ)) * r ^ (2 * k - 1) + (k : ℝ) * r ^ (k - 1)) * (1 + r ^ k + r ^ (2 * k)) -
      (2 * r ^ (2 * k) + r ^ k) * ((k : ℝ) * r ^ (k - 1) + 2 * (k : ℝ) * r ^ (2 * k - 1)) =
      (k : ℝ) * (r ^ (k - 1) + 4 * r ^ (2 * k - 1) + r ^ (k - 1) * r ^ (2 * k)) := by
    have h2k1 : r ^ (2 * k - 1) = r ^ (k - 1) * r ^ k := by rw [← pow_add]; congr 1; omega
    rw [h2k1, hp2]; ring
  have hmul : (k : ℝ) * (r ^ (k - 1) + 4 * r ^ (2 * k - 1) + r ^ (k - 1) * r ^ (2 * k)) * r =
      (k : ℝ) * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) := by
    have h2k1 : r ^ (2 * k - 1) * r = r ^ k * r ^ k := by rw [hp21, hp2]
    have h3 : r ^ (k - 1) * r ^ (2 * k) * r = r ^ k * r ^ (2 * k) := by rw [mul_right_comm, hp1]
    calc _ = (k : ℝ) * ((r ^ (k - 1) * r) + 4 * (r ^ (2 * k - 1) * r) + r ^ (k - 1) * r ^ (2 * k) * r) := by ring
      _ = (k : ℝ) * (r ^ k + 4 * (r ^ k * r ^ k) + r ^ k * r ^ (2 * k)) := by rw [hp1, h2k1, h3]
      _ = (k : ℝ) * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) := by rw [← hp2]; ring
  dsimp only [Pi.add_apply]; push_cast
  rw [div_div, div_eq_div_iff (pow_ne_zero 2 hden.ne') (mul_ne_zero (pow_ne_zero 2 hden.ne') hr.ne')]
  calc ((k : ℝ) * (2 * (2 * (k : ℝ) * r ^ (2 * k - 1)) + (k : ℝ) * r ^ (k - 1)) * (1 + r ^ k + r ^ (2 * k)) -
          (k : ℝ) * (2 * r ^ (2 * k) + r ^ k) * (0 + (k : ℝ) * r ^ (k - 1) + 2 * (k : ℝ) * r ^ (2 * k - 1))) *
          ((1 + r ^ k + r ^ (2 * k)) ^ 2 * r)
      = (k : ℝ) * (((2 * (2 * (k : ℝ)) * r ^ (2 * k - 1) + (k : ℝ) * r ^ (k - 1)) * (1 + r ^ k + r ^ (2 * k)) -
          (2 * r ^ (2 * k) + r ^ k) * ((k : ℝ) * r ^ (k - 1) + 2 * (k : ℝ) * r ^ (2 * k - 1))) * r) *
          (1 + r ^ k + r ^ (2 * k)) ^ 2 := by ring
    _ = (k : ℝ) * ((k : ℝ) * (r ^ (k - 1) + 4 * r ^ (2 * k - 1) + r ^ (k - 1) * r ^ (2 * k)) * r) *
          (1 + r ^ k + r ^ (2 * k)) ^ 2 := by rw [hnum]
    _ = (k : ℝ) * ((k : ℝ) * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k))) * (1 + r ^ k + r ^ (2 * k)) ^ 2 := by rw [hmul]
    _ = (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) * (1 + r ^ k + r ^ (2 * k)) ^ 2 := by ring
lemma g_P_pos {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) : 0 < g_P n r :=
  Finset.sum_pos (fun k hk => by
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)
    have hden : 0 < 1 + r ^ k + r ^ (2 * k) := by positivity
    exact div_pos (mul_pos (mul_pos (pow_pos hk_pos 2) (pow_pos hr k)) (by positivity)) (pow_pos hden 2))
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
lemma f_P_strictMonoOn {n : ℕ} (hn : 3 ≤ n) : StrictMonoOn (f_P n) (Set.Ici 0) := by
  have hcont : ContinuousOn (f_P n) (Set.Ici 0) :=
    continuousOn_finsetSum _ fun k _ => ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => by have : 0 ≤ x := hx; positivity
  exact strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun r hr => by
    have hr0 : 0 < r := by simpa [interior_Ici] using hr
    rw [(f_P_hasDerivAt n hr0).deriv]; exact div_pos (g_P_pos hn hr0) hr0
lemma f_P_r0_lt {n : ℕ} (hn : 3 ≤ n) : f_P n (r0 n) < n := by
  have hr0 := r0_pos n; have hr1 := r0_lt_one (by omega : 1 ≤ n)
  have hfrac : ∀ x : ℝ, 0 ≤ x → (2 * x ^ 2 + x) / (1 + x + x ^ 2) ≤ alpha * x := fun x hx => by
    rw [div_le_iff₀ (by positivity)]
    by_cases hx0 : x = 0; · simp [hx0]
    have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hsq : (1 + 2 * x) ^ 2 ≤ (alpha * (1 + x + x ^ 2)) ^ 2 := by
      have ha : alpha ^ 2 = 4 / 3 := by dsimp [alpha]; rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      rw [mul_pow, ha]; nlinarith [sq_nonneg (2 * x ^ 2 + 2 * x - 1)]
    have h1 : 1 + 2 * x ≤ alpha * (1 + x + x ^ 2) :=
      le_of_sq_le_sq hsq (mul_nonneg alpha_pos.le (by positivity))
    calc 2 * x ^ 2 + x = x * (1 + 2 * x) := by ring
      _ ≤ x * (alpha * (1 + x + x ^ 2)) := mul_le_mul_of_nonneg_left h1 hx
      _ = _ := by ring
  have h1 : f_P n (r0 n) ≤ alpha * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r0 n ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
    rw [show r0 n ^ (2 * k) = (r0 n ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
    calc (k : ℝ) * (2 * (r0 n ^ k) ^ 2 + r0 n ^ k) / (1 + r0 n ^ k + (r0 n ^ k) ^ 2)
        = (k : ℝ) * ((2 * (r0 n ^ k) ^ 2 + r0 n ^ k) / (1 + r0 n ^ k + (r0 n ^ k) ^ 2)) := by ring
      _ ≤ (k : ℝ) * (alpha * r0 n ^ k) := mul_le_mul_of_nonneg_left (hfrac _ (pow_nonneg hr0.le k)) (Nat.cast_nonneg k)
      _ = _ := by ring
  have hsum_lt : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r0 n ^ k < r0 n / (1 - r0 n) ^ 2 := by
    have hs : HasSum (fun k : ℕ => (k : ℝ) * r0 n ^ k) (r0 n / (1 - r0 n) ^ 2) := by
      have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := r0 n) (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
      exact h
    have hlt_sub : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r0 n ^ k < ∑ k ∈ insert 1 (Finset.Icc 2 (n - 1)), (k : ℝ) * r0 n ^ k := by
      rw [Finset.sum_insert (by simp)]; norm_num; linarith
    exact lt_of_lt_of_le hlt_sub ((hs.summable.sum_le_tsum _ fun k _ => by positivity).trans_eq hs.tsum_eq)
  have hlog_ineq : r0 n / (1 - r0 n) ^ 2 < 1 / (log (r0 n)) ^ 2 := by
    have hpos_l : 0 < -log (r0 n) := by rw [neg_pos]; exact log_neg hr0 hr1
    have h1r : 0 < 1 - r0 n := by linarith
    have hsh : -log (r0 n) < (1 - r0 n) / √(r0 n) := by
      set t : ℝ := -log (r0 n) / 2
      have ht : 0 < t := by positivity
      have hs : t < sinh t := by
        have hmono : StrictMonoOn (fun s : ℝ => sinh s - s) (Set.Ici 0) :=
          strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun s hs => by
            have hs0 : 0 < s := by simpa [interior_Ici] using hs
            have hd : HasDerivAt (fun u : ℝ => sinh u - u) (cosh s - 1) s := (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
            rw [hd.deriv, Real.cosh_eq]
            have hne : exp (s / 2) - exp (-s / 2) ≠ 0 := sub_ne_zero.mpr (exp_lt_exp.mpr (by linarith)).ne'
            have hpos : 0 < (exp (s / 2) - exp (-s / 2)) ^ 2 := sq_pos_of_ne_zero hne
            have heq : exp s + exp (-s) - 2 = (exp (s / 2) - exp (-s / 2)) ^ 2 := by
              have h1 : exp (s / 2) ^ 2 = exp s := by rw [← exp_nat_mul]; congr 1; ring
              have h2 : exp (-s / 2) ^ 2 = exp (-s) := by rw [← exp_nat_mul]; congr 1; ring
              have h3 : exp (s / 2) * exp (-s / 2) = 1 := by rw [← exp_add]; simp [show s / 2 + -s / 2 = 0 by ring]
              linarith [sub_sq (exp (s / 2)) (exp (-s / 2))]
            linarith
        have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht; simpa using this
      rw [Real.sinh_eq] at hs
      have he : exp (-t) = √(r0 n) := by
        dsimp [t]; rw [neg_div, neg_neg, show log (r0 n) / 2 = log (r0 n) * (1 / 2) by ring, exp_mul, exp_log hr0, ← sqrt_eq_rpow]
      have he2 : exp t = (√(r0 n))⁻¹ := by rw [show t = -(-t) by ring, exp_neg, he]
      rw [he, he2] at hs
      have : (√(r0 n))⁻¹ - √(r0 n) = (1 - r0 n) / √(r0 n) := by
        field_simp [(sqrt_pos.mpr hr0).ne']; linarith [sq_sqrt hr0.le]
      dsimp only [t] at hs; linarith
    have hsq := pow_lt_pow_left₀ hsh hpos_l.le (by norm_num : 2 ≠ 0)
    rw [div_pow, sq_sqrt hr0.le, neg_sq] at hsq
    have hlog2_pos : 0 < (log (r0 n)) ^ 2 := sq_pos_of_ne_zero (log_neg hr0 hr1).ne
    rw [div_lt_div_iff₀ (sq_pos_of_pos h1r) hlog2_pos]
    rw [lt_div_iff₀ hr0] at hsq; linarith
  have hlog_eq : alpha * (1 / (log (r0 n)) ^ 2) = n := by
    dsimp [r0]; rw [log_exp, neg_sq, sq_sqrt (by have := alpha_pos; positivity)]
    field_simp [alpha_pos.ne']
  calc f_P n (r0 n) ≤ alpha * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r0 n ^ k := h1
    _ < alpha * (r0 n / (1 - r0 n) ^ 2) := mul_lt_mul_of_pos_left hsum_lt alpha_pos
    _ < alpha * (1 / (log (r0 n)) ^ 2) := mul_lt_mul_of_pos_left hlog_ineq alpha_pos
    _ = n := hlog_eq
lemma exists_saddle {n m : ℕ} (hn : 3 ≤ n) (hm1 : n ≤ m) (hm2 : 2 * m ≤ n ^ 2 - n - 2) :
    ∃ r : ℝ, r0 n < r ∧ r ≤ 1 ∧ f_P n r = m := by
  have hcont : ContinuousOn (f_P n) (Set.Icc (r0 n) 1) :=
    continuousOn_finsetSum _ fun k _ => ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x hx => by have : 0 < x := lt_of_lt_of_le (r0_pos n) hx.1; positivity
  have hlo : f_P n (r0 n) < (m : ℝ) := lt_of_lt_of_le (f_P_r0_lt hn) (by exact_mod_cast hm1)
  have hhi : (m : ℝ) ≤ f_P n 1 := by
    rw [f_P_one (by omega)]; linarith [show (2 : ℝ) * m ≤ (n ^ 2 - n - 2 : ℕ) by exact_mod_cast hm2]
  have hmem : (m : ℝ) ∈ Set.Icc (f_P n (r0 n)) (f_P n 1) := ⟨hlo.le, hhi⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc (r0_lt_one (by omega)).le hcont hmem
  refine ⟨r, lt_of_le_of_ne hr_mem.1 ?_, hr_mem.2, hr_eq⟩
  rintro rfl; linarith
lemma g_P_bounds {n : ℕ} (hn : 7000 < n) {r : ℝ} (hr0 : r0 n < r) (hr1 : r ≤ 1) :
    (2 / 3 - 1 / 360 : ℝ) * powSum 2 n r < g_P n r ∧ g_P n r < (6 / 5 : ℝ) * powSum 2 n r := by
  have hrp : 0 < r := lt_trans (r0_pos n) hr0
  have hfrac_hi : ∀ x : ℝ, 0 ≤ x → (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2 < 6 / 5 := fun x hx => by
    rw [div_lt_iff₀ (by positivity)]
    have hid : 6 * (1 + x + x ^ 2) ^ 2 - 5 * (1 + 4 * x + x ^ 2) =
        6 * (x - 1 / 4) ^ 4 + 18 * x * (x - 1 / 4) ^ 2 + (79 / 4) * (x - 1 / 4 + 9 / 316) ^ 2 + 75 / 10112 := by ring
    have hnn1 : 0 ≤ 6 * (x - 1 / 4) ^ 4 := by positivity
    have hnn2 : 0 ≤ 18 * x * (x - 1 / 4) ^ 2 := by positivity
    have hnn3 : 0 ≤ (79 / 4) * (x - 1 / 4 + 9 / 316) ^ 2 := by positivity
    linarith
  have hfrac_lo : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (2 / 3 : ℝ) ≤ (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2 := fun x hx hx1 => by
    rw [le_div_iff₀ (by positivity)]
    have hid : 3 * (1 + 4 * x + x ^ 2) - 2 * (1 + x + x ^ 2) ^ 2 = (1 - x) * (1 + 9 * x + 6 * x ^ 2 + 2 * x ^ 3) := by ring
    have hnn : 0 ≤ (1 - x) * (1 + 9 * x + 6 * x ^ 2 + 2 * x ^ 3) := mul_nonneg (by linarith) (by positivity)
    linarith
  constructor
  · have h1 : (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k ≤ g_P n r := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
      rw [show r ^ (2 * k) = (r ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
      have hf := hfrac_lo (r ^ k) (pow_nonneg hrp.le k) (pow_le_one₀ hrp.le hr1)
      calc (2 / 3 : ℝ) * ((k : ℝ) ^ 2 * r ^ k) ≤ (1 + 4 * r ^ k + (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2) ^ 2 * ((k : ℝ) ^ 2 * r ^ k) :=
            mul_le_mul_of_nonneg_right hf (by positivity)
        _ = _ := by ring
    have hsplit : powSum 2 n r = r + (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k) + (n : ℝ) ^ 2 * r ^ n := by
      dsimp [powSum]
      have hset : Finset.Icc 1 n = insert 1 (insert n (Finset.Icc 2 (n - 1))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]; norm_num; ring
    have h2 : (r + (n : ℝ) ^ 2 * r ^ n) < (1 / 360 : ℝ) * powSum 2 n r := by
      have hp_rn : (n : ℝ) ^ 2 * r ^ n ≤ (1 / 720 : ℝ) * powSum 2 n r := by
        have hsum2 : (n : ℝ) ^ 3 / 3 ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 := by
          have hnat : 6 * ∑ k ∈ Finset.Icc 1 n, k ^ 2 = n * (n + 1) * (2 * n + 1) := by
            clear * -; induction n with | zero => simp | succ m ih =>
              rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext k; simp; omega,
                Finset.sum_insert (by simp)]; linarith [show 6 * (m + 1) ^ 2 + m * (m + 1) * (2 * m + 1) = (m + 1) * (m + 2) * (2 * m + 3) by ring]
          have hcast : ((6 * ∑ k ∈ Finset.Icc 1 n, k ^ 2 : ℕ) : ℝ) = ((n * (n + 1) * (2 * n + 1) : ℕ) : ℝ) := congr_arg Nat.cast hnat
          push_cast at hcast; nlinarith
        have hlb : r ^ n * ((n : ℝ) ^ 3 / 3) ≤ powSum 2 n r :=
          calc r ^ n * ((n : ℝ) ^ 3 / 3) ≤ r ^ n * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hsum2 (pow_nonneg hrp.le n)
            _ = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ n := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            _ ≤ powSum 2 n r := Finset.sum_le_sum fun k hk =>
                mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hrp.le hr1 (Finset.mem_Icc.mp hk).2) (sq_nonneg _)
        have hn7 : (7000 : ℝ) < n := by exact_mod_cast hn
        have hnc : (n : ℝ) ^ 2 ≤ (1 / 720 : ℝ) * ((n : ℝ) ^ 3 / 3) := by nlinarith
        calc (n : ℝ) ^ 2 * r ^ n ≤ ((1 / 720 : ℝ) * ((n : ℝ) ^ 3 / 3)) * r ^ n := mul_le_mul_of_nonneg_right hnc (pow_nonneg hrp.le n)
          _ = (1 / 720 : ℝ) * (r ^ n * ((n : ℝ) ^ 3 / 3)) := by ring
          _ ≤ (1 / 720 : ℝ) * powSum 2 n r := mul_le_mul_of_nonneg_left hlb (by norm_num)
      have hp_r : r < (1 / 720 : ℝ) * powSum 2 n r := by
        have hlam := lam_gt_77 hn hr0
        have h2_000 := le_R2_000 n (by omega) hrp hr1
        have h0_eq : powSum 0 n r = lam n r := by dsimp [powSum, lam]; simp
        rw [h0_eq] at h2_000
        have hl3 : (77.36 : ℝ) ^ 3 ≤ lam n r ^ 3 := pow_le_pow_left₀ (by norm_num) hlam.le 3
        have hr2_le : r ^ 2 ≤ 1 := by nlinarith
        have hps_lb : (77.36 : ℝ) ^ 3 ≤ 3 * powSum 2 n r := by nlinarith [powSum_nonneg 2 n hrp.le]
        nlinarith
      linarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k := Finset.sum_nonneg fun _ _ => by positivity
    have hr_pos : 0 < r + (n : ℝ) ^ 2 * r ^ n := by positivity
    have hps_pos : 0 < powSum 2 n r := by linarith
    linarith
  · dsimp only [g_P, powSum]; rw [Finset.mul_sum]
    have hsub : Finset.Icc 2 (n - 1) ⊆ Finset.Icc 1 n := fun k hk =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, by have := (Finset.mem_Icc.mp hk).2; omega⟩
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * (1 + 4 * r ^ k + r ^ (2 * k)) / (1 + r ^ k + r ^ (2 * k)) ^ 2
        < ∑ k ∈ Finset.Icc 2 (n - 1), (6 / 5 : ℝ) * ((k : ℝ) ^ 2 * r ^ k) :=
          Finset.sum_lt_sum_of_nonempty ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ fun k hk => by
            rw [show r ^ (2 * k) = (r ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
            have hf := hfrac_hi (r ^ k) (pow_nonneg hrp.le k)
            have hkpos : 0 < (k : ℝ) ^ 2 * r ^ k := by
              have : 0 < (k : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0 < k)
              positivity
            calc _ = ((1 + 4 * r ^ k + (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2) ^ 2) * ((k : ℝ) ^ 2 * r ^ k) := by ring
              _ < (6 / 5 : ℝ) * ((k : ℝ) ^ 2 * r ^ k) := mul_lt_mul_of_pos_right hf hkpos
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (6 / 5 : ℝ) * ((k : ℝ) ^ 2 * r ^ k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
private lemma hasSum_sinh_eq (t : ℝ) :
    HasSum (fun m : ℕ => t ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) (sinh t) := by
  have ha := NormedSpace.expSeries_div_hasSum_exp t
  have hb := NormedSpace.expSeries_div_hasSum_exp (-t)
  rw [← Real.exp_eq_exp_ℝ] at ha hb
  have hsub : HasSum (fun k : ℕ => (t ^ k - (-t) ^ k) / (2 * (k.factorial : ℝ))) (sinh t) := by
    rw [Real.sinh_eq]
    have h := (ha.sub hb).div_const 2
    exact h.congr_fun fun k => by ring
  have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := fun _ _ h => by dsimp at h; omega
  have hiff := hinj.hasSum_iff (a := sinh t) (f := fun k : ℕ => (t ^ k - (-t) ^ k) / (2 * (k.factorial : ℝ)))
    (fun k hk => by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have : (-t) ^ (m + m) = t ^ (m + m) := by rw [← two_mul, pow_mul, pow_mul, neg_sq]
        simp [this]
      · exact absurd ⟨m, rfl⟩ hk)
  exact (hiff.mpr hsub).congr_fun fun m => by
    change t ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) = (t ^ (2 * m + 1) - (-t) ^ (2 * m + 1)) / (2 * ((2 * m + 1).factorial : ℝ))
    rw [pow_succ, pow_succ, show (-t) ^ (2 * m) = t ^ (2 * m) by rw [pow_mul, pow_mul, neg_sq]]; ring
private lemma hasSum_cosh_eq (t : ℝ) :
    HasSum (fun m : ℕ => t ^ (2 * m) / ((2 * m).factorial : ℝ)) (cosh t) := by
  have ha := NormedSpace.expSeries_div_hasSum_exp t
  have hb := NormedSpace.expSeries_div_hasSum_exp (-t)
  rw [← Real.exp_eq_exp_ℝ] at ha hb
  have hadd : HasSum (fun k : ℕ => (t ^ k + (-t) ^ k) / (2 * (k.factorial : ℝ))) (cosh t) := by
    rw [Real.cosh_eq]
    have h := (ha.add hb).div_const 2
    exact h.congr_fun fun k => by ring
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun _ _ h => by dsimp at h; omega
  have hiff := hinj.hasSum_iff (a := cosh t) (f := fun k : ℕ => (t ^ k + (-t) ^ k) / (2 * (k.factorial : ℝ)))
    (fun k hk => by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact absurd ⟨m, by dsimp; omega⟩ hk
      · have : (-t) ^ (2 * m + 1) = -(t ^ (2 * m + 1)) := by
          rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]; ring
        simp [this])
  exact (hiff.mpr hadd).congr_fun fun m => by
    change t ^ (2 * m) / ((2 * m).factorial : ℝ) = (t ^ (2 * m) + (-t) ^ (2 * m)) / (2 * ((2 * m).factorial : ℝ))
    rw [show (-t) ^ (2 * m) = t ^ (2 * m) by rw [pow_mul, pow_mul, neg_sq]]; ring
private lemma x_cube_cosh_le_sinh_cube {x : ℝ} (hx : 0 ≤ x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  have hs_id : sinh x ^ 3 = (sinh (3 * x) - 3 * sinh x) / 4 := by
    simp only [Real.sinh_eq]
    have e3 : exp (3 * x) = exp x ^ 3 := by rw [← exp_nat_mul]; norm_num
    have em3 : exp (-(3 * x)) = exp (-x) ^ 3 := by rw [← exp_nat_mul]; congr 1; ring
    rw [e3, em3]; have h1 : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    have : (exp x - exp (-x)) ^ 3 = exp x ^ 3 - exp (-x) ^ 3 - 3 * (exp x * exp (-x)) * (exp x - exp (-x)) := by ring
    rw [h1] at this; linarith
  rw [hs_id, ← sub_nonneg]
  have hs3 : HasSum (fun m : ℕ => (((3 : ℝ) ^ (2 * m + 1) - 3) / (4 * ((2 * m + 1).factorial : ℝ))) * x ^ (2 * m + 1))
      ((sinh (3 * x) - 3 * sinh x) / 4) := by
    have h := ((hasSum_sinh_eq (3 * x)).sub ((hasSum_sinh_eq x).mul_left 3)).div_const 4
    exact h.congr_fun fun m => by rw [mul_pow]; ring
  have hs3_sh : HasSum (fun m : ℕ => (((3 : ℝ) ^ (2 * (m + 1) + 1) - 3) / (4 * ((2 * (m + 1) + 1).factorial : ℝ))) * x ^ (2 * (m + 1) + 1))
      ((sinh (3 * x) - 3 * sinh x) / 4) := by
    have h := (hasSum_nat_add_iff' 1).mpr hs3
    simpa [Finset.sum_range_one] using h
  have hc_sh : HasSum (fun m : ℕ => (1 / ((2 * m).factorial : ℝ)) * x ^ (2 * (m + 1) + 1)) (x ^ 3 * cosh x) :=
    ((hasSum_cosh_eq x).mul_left (x ^ 3)).congr_fun fun m => by
      have : x ^ 3 * x ^ (2 * m) = x ^ (2 * (m + 1) + 1) := by rw [← pow_add]; congr 1; omega
      calc _ = (x ^ 3 * x ^ (2 * m)) / ((2 * m).factorial : ℝ) := by rw [this]; ring
        _ = _ := by ring
  have hcoef : ∀ m : ℕ, 1 ≤ m → 4 * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) ≤ 3 ^ (2 * m + 3) - 3 := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hp : 3 ^ (2 * (k + 1) + 3) = 9 * 3 ^ (2 * k + 3) := by
        rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by omega, pow_add]; ring
      have hge3 : 3 ≤ 3 ^ (2 * k + 3) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 2 * k + 3))
      have ih' : 4 * (2 * k + 3) * (2 * k + 2) * (2 * k + 1) + 3 ≤ 3 ^ (2 * k + 3) := by omega
      have hq : (2 * k + 5) * (2 * k + 4) ≤ 9 * (2 * k + 2) * (2 * k + 1) := by nlinarith
      have hstep1 : 4 * (2 * (k + 1) + 3) * (2 * (k + 1) + 2) * (2 * (k + 1) + 1) ≤
          9 * (4 * (2 * k + 3) * (2 * k + 2) * (2 * k + 1)) := by
        calc 4 * (2 * (k + 1) + 3) * (2 * (k + 1) + 2) * (2 * (k + 1) + 1)
            = 4 * (2 * k + 3) * ((2 * k + 5) * (2 * k + 4)) := by ring
          _ ≤ 4 * (2 * k + 3) * (9 * (2 * k + 2) * (2 * k + 1)) := Nat.mul_le_mul_left _ hq
          _ = 9 * (4 * (2 * k + 3) * (2 * k + 2) * (2 * k + 1)) := by ring
      omega
  have hdiff := hs3_sh.sub hc_sh
  refine hdiff.nonneg fun m => ?_
  cases m with
  | zero => norm_num
  | succ k =>
    have hfac : ((2 * (k + 2) + 1).factorial : ℝ) =
        ((2 * (k + 1) + 3 : ℕ) : ℝ) * ((2 * (k + 1) + 2 : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ) * ((2 * (k + 1)).factorial : ℝ) := by
      have h1 : 2 * (k + 2) + 1 = (2 * (k + 1) + 2) + 1 := by omega
      have h2 : 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 := by omega
      have h3 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, h3, Nat.factorial_succ]; push_cast; ring
    have hc_r : (4 : ℝ) * (2 * (k + 1) + 3) * (2 * (k + 1) + 2) * (2 * (k + 1) + 1) ≤ (3 : ℝ) ^ (2 * (k + 1) + 3) - 3 := by
      have := hcoef (k + 1) (by omega)
      have hge3 : 3 ≤ 3 ^ (2 * (k + 1) + 3) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ 2 * (k + 1) + 3))
      have hcast : ((4 * (2 * (k + 1) + 3) * (2 * (k + 1) + 2) * (2 * (k + 1) + 1) : ℕ) : ℝ) ≤ ((3 ^ (2 * (k + 1) + 3) - 3 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hge3] at hcast; push_cast at hcast; linarith
    have hcoeff_nn : 1 / ((2 * (k + 1)).factorial : ℝ) ≤
        ((3 : ℝ) ^ (2 * (k + 2) + 1) - 3) / (4 * ((2 * (k + 2) + 1).factorial : ℝ)) := by
      rw [hfac, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [show 2 * (k + 2) + 1 = 2 * (k + 1) + 3 by omega]
      push_cast at hc_r ⊢
      nlinarith [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos (2 * (k + 1)))]
    have := mul_le_mul_of_nonneg_right hcoeff_nn (pow_nonneg hx (2 * (k + 2) + 1))
    linarith
lemma leIneqRB1 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {b : ℕ} (hb : 2 ≤ b) :
    (1 + r ^ ((b : ℝ) / 3)) * (1 + r ^ b) / (2 * (r ^ ((b : ℝ) / 3) + r ^ b)) ≤
    (1 - r ^ (b + 1)) * (1 - r ^ (b - 1)) / (r ^ (b - 1) * ((b : ℝ) ^ 2 - 1) * (1 - r) ^ 2) := by
  set z : ℝ := -((b : ℝ) / 2) * log r
  have hz : 0 < z := by
    have hl : 0 < -log r := neg_pos.mpr (log_neg hr0 hr1)
    have hbp : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    dsimp only [z]; nlinarith
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hbm1 : (b : ℝ) ^ 2 - 1 ≠ 0 := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  have hsinh_eq : ∀ a : ℝ, (1 - r ^ a) / r ^ (a / 2) = 2 * sinh (-(a / 2) * log r) := fun a => by
    rw [Real.sinh_eq, rpow_def_of_pos hr0, rpow_def_of_pos hr0, show -(a / 2) * log r = -(log r * (a / 2)) by ring,
      neg_neg, exp_neg]; field_simp [(exp_pos _).ne']
    rw [← exp_nat_mul]; congr 1; ring
  have hcosh_eq : ∀ a : ℝ, (1 + r ^ a) / r ^ (a / 2) = 2 * cosh (-(a / 2) * log r) := fun a => by
    rw [Real.cosh_eq, rpow_def_of_pos hr0, rpow_def_of_pos hr0, show -(a / 2) * log r = -(log r * (a / 2)) by ring,
      neg_neg, exp_neg]; field_simp [(exp_pos _).ne']
    rw [← exp_nat_mul]; congr 1; ring
  have hL : (1 + r ^ ((b : ℝ) / 3)) * (1 + r ^ b) / (2 * (r ^ ((b : ℝ) / 3) + r ^ b)) =
      cosh (z / 3) * cosh z / cosh (2 * z / 3) := by
    have h1 := hcosh_eq ((b : ℝ) / 3)
    have h2 := hcosh_eq (b : ℝ)
    have h3 := hcosh_eq (2 * (b : ℝ) / 3)
    rw [show -((b : ℝ) / 3 / 2) * log r = z / 3 by dsimp [z]; ring] at h1
    rw [show -((b : ℝ) / 2) * log r = z by dsimp [z]] at h2
    rw [show -(2 * (b : ℝ) / 3 / 2) * log r = 2 * z / 3 by dsimp [z]; ring] at h3
    rw [rpow_natCast] at h2
    have hden3 : r ^ ((b : ℝ) / 3) + r ^ b = r ^ ((b : ℝ) / 3) * (1 + r ^ (2 * (b : ℝ) / 3)) := by
      rw [mul_add, mul_one, ← rpow_natCast r b, ← rpow_add hr0, show (b : ℝ) / 3 + 2 * b / 3 = b by ring]
    rw [hden3]
    have hpow : r ^ ((b : ℝ) / 3) * r ^ (2 * (b : ℝ) / 3 / 2) = r ^ ((b : ℝ) / 3 / 2) * r ^ ((b : ℝ) / 2) := by
      rw [← rpow_add hr0, ← rpow_add hr0]; congr 1; ring
    have hcpos : 0 < cosh (2 * z / 3) := cosh_pos _
    have h1' : 1 + r ^ ((b : ℝ) / 3) = 2 * cosh (z / 3) * r ^ ((b : ℝ) / 3 / 2) :=
      (div_eq_iff (rpow_pos_of_pos hr0 _).ne').mp h1
    have h2' : 1 + r ^ b = 2 * cosh z * r ^ ((b : ℝ) / 2) :=
      (div_eq_iff (rpow_pos_of_pos hr0 _).ne').mp h2
    have h3' : 1 + r ^ (2 * (b : ℝ) / 3) = 2 * cosh (2 * z / 3) * r ^ (2 * (b : ℝ) / 3 / 2) :=
      (div_eq_iff (rpow_pos_of_pos hr0 _).ne').mp h3
    rw [h1', h2', h3']
    have hne1 : r ^ ((b : ℝ) / 3) ≠ 0 := (rpow_pos_of_pos hr0 _).ne'
    have hne2 : r ^ (2 * (b : ℝ) / 3 / 2) ≠ 0 := (rpow_pos_of_pos hr0 _).ne'
    calc (2 * cosh (z / 3) * r ^ ((b : ℝ) / 3 / 2)) * (2 * cosh z * r ^ ((b : ℝ) / 2)) /
          (2 * (r ^ ((b : ℝ) / 3) * (2 * cosh (2 * z / 3) * r ^ (2 * (b : ℝ) / 3 / 2))))
        = (cosh (z / 3) * cosh z / cosh (2 * z / 3)) *
          ((r ^ ((b : ℝ) / 3 / 2) * r ^ ((b : ℝ) / 2)) / (r ^ ((b : ℝ) / 3) * r ^ (2 * (b : ℝ) / 3 / 2))) := by
            field_simp [hcpos.ne', hne1, hne2]
      _ = cosh (z / 3) * cosh z / cosh (2 * z / 3) := by
          rw [← hpow, div_self (mul_ne_zero hne1 hne2), mul_one]
  have hR : (1 - r ^ (b + 1)) * (1 - r ^ (b - 1)) / (r ^ (b - 1) * ((b : ℝ) ^ 2 - 1) * (1 - r) ^ 2) =
      sinh (z + z / b) * sinh (z - z / b) / (((b : ℝ) ^ 2 - 1) * sinh (z / b) ^ 2) := by
    have hs1 := hsinh_eq ((b : ℝ) + 1)
    have hs2 := hsinh_eq ((b : ℝ) - 1)
    have hs0 := hsinh_eq 1
    rw [show -(((b : ℝ) + 1) / 2) * log r = z + z / b by dsimp [z]; field_simp [hbr]; ring,
      show r ^ ((b : ℝ) + 1) = r ^ (b + 1) by rw [← Nat.cast_add_one, rpow_natCast]] at hs1
    rw [show -(((b : ℝ) - 1) / 2) * log r = z - z / b by dsimp [z]; field_simp [hbr]; ring,
      show r ^ ((b : ℝ) - 1) = r ^ (b - 1) by rw [show ((b : ℝ) - 1) = ((b - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num, rpow_natCast]] at hs2
    rw [show -(1 / 2 : ℝ) * log r = z / b by dsimp [z]; field_simp [hbr], rpow_one] at hs0
    have ha1 : 1 - r ^ (b + 1) = 2 * sinh (z + z / b) * r ^ (((b : ℝ) + 1) / 2) := by
      have := (div_eq_iff (rpow_pos_of_pos hr0 _).ne').mp hs1; exact this
    have ha2 : 1 - r ^ (b - 1) = 2 * sinh (z - z / b) * r ^ (((b : ℝ) - 1) / 2) := by
      have := (div_eq_iff (rpow_pos_of_pos hr0 _).ne').mp hs2; exact this
    have ha0 : 1 - r = 2 * sinh (z / b) * r ^ (1 / 2 : ℝ) := by field_simp [(rpow_pos_of_pos hr0 _).ne'] at hs0; linarith
    have hpow : r ^ (((b : ℝ) + 1) / 2) * r ^ (((b : ℝ) - 1) / 2) = r ^ (b - 1) * (r ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← rpow_add hr0, sq, ← rpow_add hr0, show (b - 1 : ℝ) = ((b - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
      rw [← rpow_natCast r (b - 1), ← rpow_add hr0]; congr 1; rw [Nat.cast_sub (by omega)]; norm_num; ring
    have hspos : 0 < sinh (z / b) := Real.sinh_pos_iff.mpr (by positivity)
    rw [ha1, ha2, ha0, mul_pow, mul_pow]
    have hmul : (2 * sinh (z + z / b) * r ^ (((b : ℝ) + 1) / 2)) * (2 * sinh (z - z / b) * r ^ (((b : ℝ) - 1) / 2)) =
        4 * sinh (z + z / b) * sinh (z - z / b) * (r ^ (b - 1) * (r ^ (1 / 2 : ℝ)) ^ 2) := by rw [← hpow]; ring
    rw [hmul]; field_simp [hbm1, hspos.ne', hr0.ne', (rpow_pos_of_pos hr0 _).ne']; ring
  rw [hL, hR]
  have hb2 : cosh (z / 3) * cosh z / cosh (2 * z / 3) ≤ sinh (z + z / 2) * sinh (z - z / 2) / (3 * sinh (z / 2) ^ 2) := by
    have hshpos : 0 < sinh (z / 2) := Real.sinh_pos_iff.mpr (by positivity)
    have hchpos : 0 < cosh (2 * z / 3) := cosh_pos _
    set u : ℝ := cosh (z / 3)
    have hu1 : 1 ≤ u := one_le_cosh _
    have hch2 : cosh (2 * z / 3) = 2 * u ^ 2 - 1 := by
      dsimp [u]; rw [show 2 * z / 3 = 2 * (z / 3) by ring, Real.cosh_two_mul]
      have := cosh_sq_sub_sinh_sq (z / 3); linarith
    have hch3 : cosh z = 4 * u ^ 3 - 3 * u := by
      have hz3 : cosh z = cosh (3 * (z / 3)) := by congr 1; ring
      rw [hz3]; dsimp [u]; rw [Real.cosh_eq, Real.cosh_eq]
      have e3 : exp (3 * (z / 3)) = exp (z / 3) ^ 3 := by rw [← exp_nat_mul]; norm_num
      have em3 : exp (-(3 * (z / 3))) = exp (-(z / 3)) ^ 3 := by rw [← exp_nat_mul]; congr 1; ring
      rw [e3, em3]; have h1 : exp (z / 3) * exp (-(z / 3)) = 1 := by rw [← exp_add]; simp
      have : (exp (z / 3) + exp (-(z / 3))) ^ 3 = exp (z / 3) ^ 3 + exp (-(z / 3)) ^ 3 + 3 * (exp (z / 3) * exp (-(z / 3))) * (exp (z / 3) + exp (-(z / 3))) := by ring
      rw [h1] at this
      calc (exp (z / 3) ^ 3 + exp (-(z / 3)) ^ 3) / 2
          = ((exp (z / 3) + exp (-(z / 3))) ^ 3 - 3 * (exp (z / 3) + exp (-(z / 3)))) / 2 := by linarith
        _ = 4 * ((exp (z / 3) + exp (-(z / 3))) / 2) ^ 3 - 3 * ((exp (z / 3) + exp (-(z / 3))) / 2) := by ring
    have hsh_rat : sinh (z + z / 2) * sinh (z - z / 2) / (3 * sinh (z / 2) ^ 2) = (1 + 2 * cosh z) / 3 := by
      rw [show z + z / 2 = 3 * (z / 2) by ring, show z - z / 2 = z / 2 by ring]
      have hs3 : sinh (3 * (z / 2)) = sinh (z / 2) * (2 * cosh z + 1) := by
        rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
        have e3 : exp (3 * (z / 2)) = exp (z / 2) ^ 3 := by rw [← exp_nat_mul]; norm_num
        have em3 : exp (-(3 * (z / 2))) = exp (-(z / 2)) ^ 3 := by rw [← exp_nat_mul]; congr 1; ring
        have e2 : exp z = exp (z / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; ring
        have em2 : exp (-z) = exp (-(z / 2)) ^ 2 := by rw [← exp_nat_mul]; congr 1; ring
        rw [e3, em3, e2, em2]; have h1 : exp (z / 2) * exp (-(z / 2)) = 1 := by rw [← exp_add]; simp
        have : (exp (z / 2) - exp (-(z / 2))) * (exp (z / 2) ^ 2 + exp (-(z / 2)) ^ 2 + exp (z / 2) * exp (-(z / 2))) = exp (z / 2) ^ 3 - exp (-(z / 2)) ^ 3 := by ring
        rw [h1] at this
        calc (exp (z / 2) ^ 3 - exp (-(z / 2)) ^ 3) / 2
            = (exp (z / 2) - exp (-(z / 2))) / 2 * (exp (z / 2) ^ 2 + exp (-(z / 2)) ^ 2 + 1) := by rw [← this]; ring
          _ = (exp (z / 2) - exp (-(z / 2))) / 2 * (2 * ((exp (z / 2) ^ 2 + exp (-(z / 2)) ^ 2) / 2) + 1) := by ring
      rw [hs3]; field_simp [hshpos.ne']; ring
    rw [hsh_rat, div_le_div_iff₀ hchpos (by norm_num), hch2, hch3]
    have hid : (2 * u ^ 2 - 1) * (1 + 2 * (4 * u ^ 3 - 3 * u)) - 3 * (u * (4 * u ^ 3 - 3 * u)) =
        (u - 1) ^ 2 * (2 * u + 1) * (8 * u ^ 2 + 6 * u - 1) := by ring
    have hnn : 0 ≤ (u - 1) ^ 2 * (2 * u + 1) * (8 * u ^ 2 + 6 * u - 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by nlinarith [hu1])
    linarith
  set F : ℝ → ℝ := fun x => if x = 0 then 0 else log (sinh x / x)
  have hsinh_div_pos : ∀ x : ℝ, 0 < x → 0 < sinh x / x := fun x hx => div_pos (Real.sinh_pos_iff.mpr hx) hx
  have hF_d1 : ∀ x : ℝ, 0 < x → HasDerivAt F (cosh x / sinh x - 1 / x) x := fun x hx => by
    have h1 : HasDerivAt (fun t : ℝ => log (sinh t / t)) ((cosh x * x - sinh x) / x ^ 2 / (sinh x / x)) x :=
      ((Real.hasDerivAt_sinh x).div (hasDerivAt_id x) hx.ne').log (hsinh_div_pos x hx).ne' |>.congr_deriv (by simp [mul_comm])
    have h2 : HasDerivAt F ((cosh x * x - sinh x) / x ^ 2 / (sinh x / x)) x :=
      h1.congr_of_eventuallyEq (by filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; simp [F, (Set.mem_Ioi.mp ht).ne'])
    exact h2.congr_deriv (by field_simp [(Real.sinh_pos_iff.mpr hx).ne', hx.ne'])
  have hF_d2 : ∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ => cosh t / sinh t - 1 / t) (1 / x ^ 2 - 1 / sinh x ^ 2) x := fun x hx => by
    have hsh := (Real.sinh_pos_iff.mpr hx).ne'
    have h1 := ((Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hsh).sub ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id x) hx.ne')
    exact h1.congr_deriv (by have := cosh_sq_sub_sinh_sq x; dsimp only [id_eq]; field_simp [hsh, hx.ne']; linear_combination -this * x ^ 2)
  have hF_d3 : ∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ => 1 / t ^ 2 - 1 / sinh t ^ 2) (2 * (cosh x / sinh x ^ 3 - 1 / x ^ 3)) x := fun x hx => by
    have hsh := (Real.sinh_pos_iff.mpr hx).ne'
    have h1 := ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_pow (𝕜 := ℝ) 2 x) (pow_ne_zero 2 hx.ne')).sub
      ((hasDerivAt_const x (1 : ℝ)).div ((Real.hasDerivAt_sinh x).pow 2) (pow_ne_zero 2 hsh))
    exact h1.congr_deriv (by dsimp only [Pi.pow_apply]; field_simp [hsh, hx.ne']; push_cast; ring)
  have hF_d2_anti : AntitoneOn (fun t : ℝ => 1 / t ^ 2 - 1 / sinh t ^ 2) (Set.Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hF_d3 x (Set.mem_Ioi.mp hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hF_d3 x (by simpa [interior_Ioi] using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx0 : 0 < x := by simpa [interior_Ioi] using hx
        rw [(hF_d3 x hx0).deriv]
        have hsh := Real.sinh_pos_iff.mpr hx0
        have := x_cube_cosh_le_sinh_cube hx0.le
        have : cosh x / sinh x ^ 3 ≤ 1 / x ^ 3 := by rw [div_le_div_iff₀ (pow_pos hsh 3) (pow_pos hx0 3)]; linarith
        linarith)
  have hF1_zero : Filter.Tendsto (fun x : ℝ => cosh x / sinh x - 1 / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hbd : ∀ x : ℝ, 0 < x → x ≤ 1 → 0 ≤ cosh x / sinh x - 1 / x ∧ cosh x / sinh x - 1 / x ≤ x := fun x hx hx1 => by
      have hsh : 0 < sinh x := Real.sinh_pos_iff.mpr hx
      constructor
      · rw [sub_nonneg, div_le_div_iff₀ hx hsh]
        have hm : StrictMonoOn (fun u : ℝ => u * cosh u - sinh u) (Set.Ici 0) :=
          strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun u hu => by
            have hu0 : 0 < u := by simpa [interior_Ici] using hu
            have hd : HasDerivAt (fun s : ℝ => s * cosh s - sinh s) (u * sinh u) u :=
              (((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)).congr_deriv (by dsimp only [id_eq]; ring)
            rw [hd.deriv]; exact mul_pos hu0 (Real.sinh_pos_iff.mpr hu0)
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx; simp at this; linarith
      · rw [sub_le_iff_le_add, show x + 1 / x = (1 + x ^ 2) / x by field_simp [hx.ne']; ring, div_le_div_iff₀ hsh hx]
        have hm : StrictMonoOn (fun u : ℝ => (1 + u ^ 2) * sinh u - u * cosh u) (Set.Ici 0) :=
          strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun u hu => by
            have hu0 : 0 < u := by simpa [interior_Ici] using hu
            have hd : HasDerivAt (fun s : ℝ => (1 + s ^ 2) * sinh s - s * cosh s) (u * (sinh u + u * cosh u)) u :=
              ((((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow (𝕜 := ℝ) 2 u)).mul (Real.hasDerivAt_sinh u)).sub
                ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u))).congr_deriv (by dsimp only [id_eq, Pi.add_apply, Pi.pow_apply]; push_cast; ring)
            rw [hd.deriv]; exact mul_pos hu0 (add_pos (Real.sinh_pos_iff.mpr hu0) (mul_pos hu0 (cosh_pos u)))
        have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx; simp at this; linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (continuousAt_id (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx; exact (hbd x hx.1 hx.2.le).1
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx; exact (hbd x hx.1 hx.2.le).2
  have hF1_sub_anti : ∀ d : ℝ, 0 < d → AntitoneOn (fun s : ℝ => (cosh (s + d) / sinh (s + d) - 1 / (s + d)) - (cosh s / sinh s - 1 / s)) (Set.Ioi 0) := fun d hd =>
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun s hs => by
        have hs0 : 0 < s := Set.mem_Ioi.mp hs
        have d1 := (hF_d2 (s + d) (by linarith)).comp s ((hasDerivAt_id s).add_const d)
        exact (d1.sub (hF_d2 s hs0)).continuousAt.continuousWithinAt)
      (fun s hs => by
        have hs0 : 0 < s := by simpa [interior_Ioi] using hs
        exact (((hF_d2 (s + d) (by linarith)).comp s ((hasDerivAt_id s).add_const d)).sub (hF_d2 s hs0)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs0 : 0 < s := by simpa [interior_Ioi] using hs
        have hdv : HasDerivAt (fun s : ℝ => (cosh (s + d) / sinh (s + d) - 1 / (s + d)) - (cosh s / sinh s - 1 / s))
            ((1 / (s + d) ^ 2 - 1 / sinh (s + d) ^ 2) - (1 / s ^ 2 - 1 / sinh s ^ 2)) s := by
          have d1 : HasDerivAt (fun t : ℝ => cosh (t + d) / sinh (t + d) - 1 / (t + d))
              (1 / (s + d) ^ 2 - 1 / sinh (s + d) ^ 2) s := by
            have hcomp := (hF_d2 (s + d) (by linarith)).comp s ((hasDerivAt_id s).add_const d)
            exact hcomp.congr_deriv (by ring)
          exact d1.sub (hF_d2 s hs0)
        rw [hdv.deriv]
        linarith [hF_d2_anti hs0 (by linarith : 0 < s + d) (by linarith)])
  have hF1_sub_le : ∀ s d : ℝ, 0 < s → 0 < d →
      (cosh (s + d) / sinh (s + d) - 1 / (s + d)) - (cosh s / sinh s - 1 / s) ≤ cosh d / sinh d - 1 / d := fun s d hs hd => by
    have htend : Filter.Tendsto (fun u : ℝ => (cosh (u + d) / sinh (u + d) - 1 / (u + d)) - (cosh u / sinh u - 1 / u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (cosh d / sinh d - 1 / d)) := by
      have h1 : Filter.Tendsto (fun u : ℝ => cosh (u + d) / sinh (u + d) - 1 / (u + d))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (cosh d / sinh d - 1 / d)) := by
        have hc : ContinuousAt (fun u : ℝ => cosh (u + d) / sinh (u + d) - 1 / (u + d)) 0 :=
          ((hF_d2 d hd).continuousAt).comp_of_eq (continuousAt_id.add continuousAt_const) (by ring)
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h1.sub hF1_zero
    exact ge_of_tendsto htend (by filter_upwards [Ioo_mem_nhdsGT hs] with u hu; exact hF1_sub_anti d hd hu.1 hs hu.2.le)
  let logL : ℝ → ℝ := fun t => F (z + t) + F (z - t) - 2 * F t
  have hlogL_anti : AntitoneOn logL (Set.Ioc 0 (z / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 (z / 2))
      (fun t ht => by
        have ht0 : 0 < t := ht.1; have htz : t ≤ z / 2 := ht.2
        have d1 := (hF_d1 (z + t) (by linarith)).comp t ((hasDerivAt_id t).const_add z)
        have d2 := (hF_d1 (z - t) (by linarith)).comp t ((hasDerivAt_id t).const_sub z)
        have d3 := (hF_d1 t ht0).const_mul 2
        exact ((d1.add d2).sub d3).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := (by simpa [interior_Ioc] using ht : t ∈ Set.Ioo 0 (z / 2)).1
        have htz : t < z / 2 := (by simpa [interior_Ioc] using ht : t ∈ Set.Ioo 0 (z / 2)).2
        have d1 := (hF_d1 (z + t) (by linarith)).comp t ((hasDerivAt_id t).const_add z)
        have d2 := (hF_d1 (z - t) (by linarith)).comp t ((hasDerivAt_id t).const_sub z)
        have d3 := (hF_d1 t ht0).const_mul 2
        exact ((d1.add d2).sub d3).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 < t := (by simpa [interior_Ioc] using ht : t ∈ Set.Ioo 0 (z / 2)).1
        have htz : t < z / 2 := (by simpa [interior_Ioc] using ht : t ∈ Set.Ioo 0 (z / 2)).2
        have d1 := (hF_d1 (z + t) (by linarith)).comp t ((hasDerivAt_id t).const_add z)
        have d2 := (hF_d1 (z - t) (by linarith)).comp t ((hasDerivAt_id t).const_sub z)
        have d3 := (hF_d1 t ht0).const_mul 2
        have hd : HasDerivAt logL
            ((cosh (z + t) / sinh (z + t) - 1 / (z + t)) - (cosh (z - t) / sinh (z - t) - 1 / (z - t)) - 2 * (cosh t / sinh t - 1 / t)) t :=
          ((d1.add d2).sub d3).congr_deriv (by ring)
        rw [hd.deriv]
        have s1 := hF1_sub_le (z - t) (2 * t) (by linarith) (by linarith)
        rw [show z - t + 2 * t = z + t by ring] at s1
        have s2 := hF1_sub_le t t ht0 ht0
        rw [show t + t = 2 * t by ring] at s2
        linarith)
  have hzb_mem : z / b ∈ Set.Ioc 0 (z / 2) := ⟨by positivity, div_le_div_of_nonneg_left hz.le (by norm_num) (by exact_mod_cast hb)⟩
  have hz2_mem : z / 2 ∈ Set.Ioc 0 (z / 2) := ⟨by positivity, le_rfl⟩
  have hmono_log := hlogL_anti hzb_mem hz2_mem hzb_mem.2
  have hexp_L : ∀ t : ℝ, 0 < t → t ≤ z / 2 →
      exp (logL t) = sinh (z + t) * sinh (z - t) / (((z / t) ^ 2 - 1) * sinh t ^ 2) := fun t ht htz => by
    dsimp only [logL, F]
    rw [if_neg (by linarith : z + t ≠ 0), if_neg (by linarith : z - t ≠ 0), if_neg ht.ne',
      show log (sinh (z + t) / (z + t)) + log (sinh (z - t) / (z - t)) - 2 * log (sinh t / t) =
        log ((sinh (z + t) / (z + t)) * (sinh (z - t) / (z - t)) / (sinh t / t) ^ 2) by
          rw [log_div (mul_pos (hsinh_div_pos _ (by linarith)) (hsinh_div_pos _ (by linarith))).ne' (pow_pos (hsinh_div_pos _ ht) 2).ne',
            log_mul (hsinh_div_pos _ (by linarith)).ne' (hsinh_div_pos _ (by linarith)).ne', log_pow]; ring,
      exp_log (div_pos (mul_pos (hsinh_div_pos _ (by linarith)) (hsinh_div_pos _ (by linarith))) (pow_pos (hsinh_div_pos _ ht) 2))]
    have hsh := (Real.sinh_pos_iff.mpr ht).ne'
    have hzpt : z + t ≠ 0 := by linarith
    have hzmt : z - t ≠ 0 := by linarith
    have hbm : (z / t) ^ 2 - 1 ≠ 0 := by have : 1 < z / t := (one_lt_div ht).mpr (by linarith); nlinarith
    have hz2t2 : z ^ 2 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [ht.ne', hsh, hzpt, hzmt, hbm, hz2t2]; ring
  have hmono := exp_le_exp.mpr hmono_log
  rw [hexp_L (z / 2) hz2_mem.1 hz2_mem.2, hexp_L (z / b) hzb_mem.1 hzb_mem.2,
    show z / (z / (b : ℝ)) = (b : ℝ) by field_simp [hz.ne', hbr],
    show z / (z / 2) = 2 by field_simp [hz.ne']] at hmono
  norm_num at hmono
  exact le_trans hb2 hmono
private lemma smono_Ici {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0)
    (hpos : ∀ t, 0 < t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t).deriv]; exact hpos t (by simpa [interior_Ici] using ht))
  simpa [hf0] using h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
private lemma santi_Ici {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0)
    (hneg : ∀ t, 0 < t → f' t ≤ 0) {x : ℝ} (hx : 0 ≤ x) : f x ≤ 0 := by
  have h := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t).deriv]; exact hneg t (by simpa [interior_Ici] using ht))
  simpa [hf0] using h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
private lemma s_sin_le_t1 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  linarith [santi_Ici (f := fun s => sin s - s) (f' := fun t => cos t - 1)
    (fun t => (hasDerivAt_sin t).sub (hasDerivAt_id t)) (by simp) (fun t _ => by linarith [cos_le_one t]) hx]
private lemma s_cos_ge_t2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ cos x := by
  linarith [smono_Ici (f := fun s => cos s - (1 - s ^ 2 / 2)) (f' := fun t => t - sin t)
    (fun t => ((hasDerivAt_cos t).sub ((hasDerivAt_const t 1).sub ((hasDerivAt_pow (𝕜 := ℝ) 2 t).div_const 2))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_sin_le_t1 ht.le]) hx]
private lemma s_sin_ge_t3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  linarith [smono_Ici (f := fun s => sin s - (s - s ^ 3 / 6)) (f' := fun t => cos t - (1 - t ^ 2 / 2))
    (fun t => ((hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow (𝕜 := ℝ) 3 t).div_const 6))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_cos_ge_t2 ht.le]) hx]
private lemma s_cos_le_t4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  linarith [santi_Ici (f := fun s => cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)) (f' := fun t => (t - t ^ 3 / 6) - sin t)
    (fun t => ((hasDerivAt_cos t).sub (((hasDerivAt_const t 1).sub ((hasDerivAt_pow (𝕜 := ℝ) 2 t).div_const 2)).add ((hasDerivAt_pow (𝕜 := ℝ) 4 t).div_const 24))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_sin_ge_t3 ht.le]) hx]
private lemma s_sin_le_t5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  linarith [santi_Ici (f := fun s => sin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) (f' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24))
    (fun t => ((hasDerivAt_sin t).sub (((hasDerivAt_id t).sub ((hasDerivAt_pow (𝕜 := ℝ) 3 t).div_const 6)).add ((hasDerivAt_pow (𝕜 := ℝ) 5 t).div_const 120))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_cos_le_t4 ht.le]) hx]
private lemma s_cos_ge_t6 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  linarith [smono_Ici (f := fun s => cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t)
    (fun t => ((hasDerivAt_cos t).sub ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow (𝕜 := ℝ) 2 t).div_const 2)).add ((hasDerivAt_pow (𝕜 := ℝ) 4 t).div_const 24)).sub ((hasDerivAt_pow (𝕜 := ℝ) 6 t).div_const 720))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_sin_le_t5 ht.le]) hx]
private lemma s_sin_ge_t7 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  linarith [smono_Ici (f := fun s => sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) (f' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t => ((hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub ((hasDerivAt_pow (𝕜 := ℝ) 3 t).div_const 6)).add ((hasDerivAt_pow (𝕜 := ℝ) 5 t).div_const 120)).sub ((hasDerivAt_pow (𝕜 := ℝ) 7 t).div_const 5040))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_cos_ge_t6 ht.le]) hx]
private lemma s_cos_le_t8 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  linarith [santi_Ici (f := fun s => cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320)) (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) - sin t)
    (fun t => ((hasDerivAt_cos t).sub (((((hasDerivAt_const t 1).sub ((hasDerivAt_pow (𝕜 := ℝ) 2 t).div_const 2)).add ((hasDerivAt_pow (𝕜 := ℝ) 4 t).div_const 24)).sub ((hasDerivAt_pow (𝕜 := ℝ) 6 t).div_const 720)).add ((hasDerivAt_pow (𝕜 := ℝ) 8 t).div_const 40320))).congr_deriv (by ring))
    (by simp) (fun t ht => by linarith [s_sin_ge_t7 ht.le]) hx]
private lemma chebyshev_trig_bound {nr t y : ℝ} (hn2 : 2 ≤ nr) (ht_pos : 0 < t)
    (ht_le_max : t ≤ √(15 / 8)) (hy_def : y = t / nr) :
    sin t ^ 2 * (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2) ≤ 3 - 2 * sin y ^ 2 := by
  have hy_pos : 0 < y := by rw [hy_def]; exact div_pos ht_pos (by linarith)
  have hy_lt : y < 0.7 := by
    have : √(15 / 8) < 1.37 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8), sqrt_nonneg (15 / 8)]
    rw [hy_def, div_lt_iff₀ (by linarith)]; linarith
  have hsiny_pos : 0 < sin y := sin_pos_of_pos_of_lt_pi hy_pos (by linarith [pi_gt_three])
  have hsin2_ub : ∀ u : ℝ, 0 ≤ u → sin u ^ 2 ≤ u ^ 2 - u ^ 4 / 3 + 2 * u ^ 6 / 45 := fun u hu => by
    have h6 := s_cos_ge_t6 (by linarith : 0 ≤ 2 * u)
    rw [cos_two_mul'] at h6; linarith [sin_sq_add_cos_sq u]
  have hcot_ub : cos y / sin y ≤ 1 / y - y / 3 - y ^ 3 / 45 := by
    rw [div_le_iff₀ hsiny_pos]
    have hs7 := s_sin_ge_t7 hy_pos.le
    have hc8 := s_cos_le_t8 hy_pos.le
    have hp_pos : 0 < 1 - y ^ 2 / 3 - y ^ 4 / 45 := by nlinarith [pow_le_pow_left₀ hy_pos.le hy_lt.le 2, pow_le_pow_left₀ hy_pos.le hy_lt.le 4]
    have hmul : (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) * (1 - y ^ 2 / 3 - y ^ 4 / 45) ≥
        y * (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) := by
      have hy2 : y ^ 2 ≤ 0.49 := by nlinarith [hy_pos, hy_lt]
      have hdiff : (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) * (1 - y ^ 2 / 3 - y ^ 4 / 45) -
          y * (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) =
          y ^ 7 * (2 / 945 - y ^ 2 * (29 / 201600) + y ^ 4 / 226800) := by ring
      have hpos_f : 0 ≤ 2 / 945 - y ^ 2 * (29 / 201600) + y ^ 4 / 226800 := by
        have : 0 ≤ y ^ 4 := by positivity
        linarith only [hy2, this]
      rw [ge_iff_le, ← sub_nonneg, hdiff]; exact mul_nonneg (pow_nonneg hy_pos.le 7) hpos_f
    have h1 := mul_le_mul_of_nonneg_right hs7 hp_pos.le
    have h2 := mul_le_mul_of_nonneg_left hc8 hy_pos.le
    have hdiv : y * cos y ≤ (1 - y ^ 2 / 3 - y ^ 4 / 45) * sin y := by linarith
    have heq : (1 / y - y / 3 - y ^ 3 / 45) * sin y = ((1 - y ^ 2 / 3 - y ^ 4 / 45) * sin y) / y := by field_simp [hy_pos.ne']
    rw [heq, le_div_iff₀ hy_pos]; linarith
  have hcot_nn : 0 ≤ cos y / sin y := div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩) hsiny_pos.le
  have hcsq : (cos y / sin y) ^ 2 ≤ (1 / y - y / 3 - y ^ 3 / 45) ^ 2 := pow_le_pow_left₀ hcot_nn hcot_ub 2
  have hs2t := hsin2_ub t ht_pos.le
  have hs2y := hsin2_ub y hy_pos.le
  have hpoly : 3 - 2 * (y ^ 2 - y ^ 4 / 3 + 2 * y ^ 6 / 45) -
      (t ^ 2 - t ^ 4 / 3 + 2 * t ^ 6 / 45) * (1 + 3 / nr ^ 2 * (1 / y - y / 3 - y ^ 3 / 45) ^ 2) ≥ 0 := by
    rw [hy_def]
    have hfac : 3 - 2 * ((t / nr) ^ 2 - (t / nr) ^ 4 / 3 + 2 * (t / nr) ^ 6 / 45) -
        (t ^ 2 - t ^ 4 / 3 + 2 * t ^ 6 / 45) * (1 + 3 / nr ^ 2 * (1 / (t / nr) - (t / nr) / 3 - (t / nr) ^ 3 / 45) ^ 2) =
        t ^ 4 * ((nr ^ 2 - 1) * (3 * nr ^ 2 - 7) / (15 * nr ^ 4) -
          (nr ^ 2 - 2) * (2 * nr ^ 4 - 3) / (45 * nr ^ 6) * t ^ 2 -
          (6 * nr ^ 4 - 10 * nr ^ 2 + 1) / (675 * nr ^ 8) * t ^ 4 -
          (4 * nr ^ 2 - 1) / (2025 * nr ^ 8) * t ^ 6 -
          2 / (30375 * nr ^ 8) * t ^ 8) := by field_simp [ht_pos.ne', (by linarith : nr ≠ 0)]; ring
    rw [hfac]
    have ht2 : t ^ 2 ≤ 15 / 8 := by
      have := pow_le_pow_left₀ ht_pos.le ht_le_max 2; rwa [sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8)] at this
    have ht4 : t ^ 4 ≤ (15 / 8 : ℝ) ^ 2 := by simpa [show (t ^ 2) ^ 2 = t ^ 4 by ring] using pow_le_pow_left₀ (sq_nonneg t) ht2 2
    have ht6 : t ^ 6 ≤ (15 / 8 : ℝ) ^ 3 := by simpa [show (t ^ 2) ^ 3 = t ^ 6 by ring] using pow_le_pow_left₀ (sq_nonneg t) ht2 3
    have ht8 : t ^ 8 ≤ (15 / 8 : ℝ) ^ 4 := by simpa [show (t ^ 2) ^ 4 = t ^ 8 by ring] using pow_le_pow_left₀ (sq_nonneg t) ht2 4
    have hn4 : (4 : ℝ) ≤ nr ^ 2 := by nlinarith
    have hc1 : 0 ≤ (nr ^ 2 - 2) * (2 * nr ^ 4 - 3) / (45 * nr ^ 6) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    have hc2 : 0 ≤ (6 * nr ^ 4 - 10 * nr ^ 2 + 1) / (675 * nr ^ 8) :=
      div_nonneg (by nlinarith) (by positivity)
    have hc3 : 0 ≤ (4 * nr ^ 2 - 1) / (2025 * nr ^ 8) :=
      div_nonneg (by linarith) (by positivity)
    set u : ℝ := nr ^ 2 - 4
    have hu0 : 0 ≤ u := by linarith
    have hlow : (nr ^ 2 - 1) * (3 * nr ^ 2 - 7) / (15 * nr ^ 4) -
        (nr ^ 2 - 2) * (2 * nr ^ 4 - 3) / (45 * nr ^ 6) * (15 / 8) -
        (6 * nr ^ 4 - 10 * nr ^ 2 + 1) / (675 * nr ^ 8) * (15 / 8) ^ 2 -
        (4 * nr ^ 2 - 1) / (2025 * nr ^ 8) * (15 / 8) ^ 3 -
        2 / (30375 * nr ^ 8) * (15 / 8) ^ 4 =
        (11770560 + 19934208 * u + 11325440 * u ^ 2 + 2686976 * u ^ 3 + 229376 * u ^ 4) / (1966080 * nr ^ 8) := by
      dsimp only [u]; field_simp [(by linarith : nr ≠ 0)]; ring
    have hpos_br : 0 ≤ (11770560 + 19934208 * u + 11325440 * u ^ 2 + 2686976 * u ^ 3 + 229376 * u ^ 4) / (1966080 * nr ^ 8) :=
      div_nonneg (by positivity) (by positivity)
    have hbr_ge : 0 ≤ (nr ^ 2 - 1) * (3 * nr ^ 2 - 7) / (15 * nr ^ 4) -
        (nr ^ 2 - 2) * (2 * nr ^ 4 - 3) / (45 * nr ^ 6) * t ^ 2 -
        (6 * nr ^ 4 - 10 * nr ^ 2 + 1) / (675 * nr ^ 8) * t ^ 4 -
        (4 * nr ^ 2 - 1) / (2025 * nr ^ 8) * t ^ 6 -
        2 / (30375 * nr ^ 8) * t ^ 8 := by
      have m1 := mul_le_mul_of_nonneg_left ht2 hc1
      have m2 := mul_le_mul_of_nonneg_left ht4 hc2
      have m3 := mul_le_mul_of_nonneg_left ht6 hc3
      have m4 := mul_le_mul_of_nonneg_left ht8 (by positivity : 0 ≤ 2 / (30375 * nr ^ 8))
      linarith only [hlow, hpos_br, m1, m2, m3, m4]
    exact mul_nonneg (pow_nonneg ht_pos.le 4) hbr_ge
  have hmul_ub : sin t ^ 2 * (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2) ≤
      (t ^ 2 - t ^ 4 / 3 + 2 * t ^ 6 / 45) * (1 + 3 / nr ^ 2 * (1 / y - y / 3 - y ^ 3 / 45) ^ 2) :=
    mul_le_mul hs2t (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcsq (by positivity))) (by positivity) (le_trans (sq_nonneg _) hs2t)
  linarith only [hpoly, hmul_ub, hs2y]
private lemma chebyshev_rat_eq {nr x y : ℝ} (hn : nr ≠ 0) (hsiny : sin y ≠ 0)
    (hx_sin : 1 - x = 2 * sin y ^ 2) (hx_cos : 1 + x = 2 * cos y ^ 2)
    (hden_pos : 0 < nr ^ 2 * (1 - x) + 3 * (1 + x)) :
    (-nr ^ 2 * (1 - x) * (2 * x + 3) + 3 * (1 + x)) / (nr ^ 2 * (1 - x) + 3 * (1 + x)) =
      1 - (6 - 4 * sin y ^ 2) / (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2) := by
  have hden_eq : nr ^ 2 * (1 - x) + 3 * (1 + x) =
      (2 * nr ^ 2 * sin y ^ 2) * (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2) := by
    rw [hx_sin, hx_cos]; field_simp [hsiny, hn]
  have hnum_lhs : -nr ^ 2 * (1 - x) * (2 * x + 3) + 3 * (1 + x) =
      (nr ^ 2 * (1 - x) + 3 * (1 + x)) - 2 * nr ^ 2 * (1 - x) * (x + 2) := by ring
  rw [hnum_lhs, sub_div, div_self hden_pos.ne', hden_eq, hx_sin,
    show x + 2 = 3 - 2 * sin y ^ 2 by linarith only [hx_sin]]
  congr 1
  have hpos_f : 2 * nr ^ 2 * sin y ^ 2 ≠ 0 := by positivity
  calc 2 * nr ^ 2 * (2 * sin y ^ 2) * (3 - 2 * sin y ^ 2) /
        ((2 * nr ^ 2 * sin y ^ 2) * (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2))
      = (2 * nr ^ 2 * sin y ^ 2) * (6 - 4 * sin y ^ 2) /
        ((2 * nr ^ 2 * sin y ^ 2) * (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2)) := by ring
    _ = (6 - 4 * sin y ^ 2) / (1 + 3 / nr ^ 2 * (cos y / sin y) ^ 2) :=
        mul_div_mul_left _ _ hpos_f
private lemma n_mul_arcsin_antitone :
    AntitoneOn (fun u : ℝ => u * arcsin √(3 / (2 * u ^ 2))) (Set.Ici 2) :=
  antitoneOn_of_deriv_nonpos (convex_Ici 2)
    (fun u hu => by
      have hu2 : (2 : ℝ) ≤ u := hu
      exact (continuousAt_id.mul (continuous_arcsin.continuousAt.comp (continuous_sqrt.continuousAt.comp
        (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) (by dsimp; nlinarith))))).continuousWithinAt)
    (fun u hu => by
      have hu2 : (2 : ℝ) < u := by simpa [interior_Ici] using hu
      have harg_pos : 0 < 3 / (2 * u ^ 2) := by positivity
      have harg_lt : 3 / (2 * u ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      have hs_lt : √(3 / (2 * u ^ 2)) < 1 := by nlinarith [sq_sqrt harg_pos.le, sqrt_nonneg (3 / (2 * u ^ 2))]
      have hds := (hasDerivAt_const u (3 : ℝ)).div ((hasDerivAt_pow (𝕜 := ℝ) 2 u).const_mul 2) (by nlinarith)
      have hdr := hds.sqrt harg_pos.ne'
      exact ((hasDerivAt_id u).mul ((Real.hasDerivAt_arcsin (by linarith [sqrt_nonneg (3 / (2 * u ^ 2))]) hs_lt.ne).comp u hdr)).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hu2 : (2 : ℝ) < u := by simpa [interior_Ici] using hu
      have harg_pos : 0 < 3 / (2 * u ^ 2) := by positivity
      have harg_lt : 3 / (2 * u ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      have hs_pos : 0 < √(3 / (2 * u ^ 2)) := sqrt_pos.mpr harg_pos
      have hs_lt : √(3 / (2 * u ^ 2)) < 1 := by nlinarith [sq_sqrt harg_pos.le, hs_pos]
      have hds := (hasDerivAt_const u (3 : ℝ)).div ((hasDerivAt_pow (𝕜 := ℝ) 2 u).const_mul 2) (by nlinarith)
      have hdr : HasDerivAt (fun v : ℝ => √(3 / (2 * v ^ 2)))
          ((0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 / (2 * √(3 / (2 * u ^ 2)))) u :=
        (hds.sqrt harg_pos.ne').congr_deriv (by dsimp only [Pi.div_apply]; push_cast; ring)
      have hd_as : HasDerivAt (fun v : ℝ => arcsin √(3 / (2 * v ^ 2)))
          ((√(1 - (√(3 / (2 * u ^ 2))) ^ 2))⁻¹ *
            ((0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 / (2 * √(3 / (2 * u ^ 2))))) u := by
        have hcomp := (Real.hasDerivAt_arcsin (by linarith [hs_pos]) hs_lt.ne).comp u hdr
        exact hcomp.congr_deriv (by simp only [one_div])
      have hd : HasDerivAt (fun v : ℝ => v * arcsin √(3 / (2 * v ^ 2)))
          (1 * arcsin √(3 / (2 * u ^ 2)) + u * ((√(1 - (√(3 / (2 * u ^ 2))) ^ 2))⁻¹ *
            ((0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 / (2 * √(3 / (2 * u ^ 2)))))) u :=
        (hasDerivAt_id u).mul hd_as
      rw [hd.deriv]
      set φ := arcsin √(3 / (2 * u ^ 2))
      have hφ0 : 0 < φ := arcsin_pos.mpr hs_pos
      have hφpi2 : φ < π / 2 := arcsin_lt_pi_div_two.mpr hs_lt
      have hsinφ : sin φ = √(3 / (2 * u ^ 2)) := sin_arcsin (by linarith) hs_lt.le
      have hcosφ : cos φ = √(1 - 3 / (2 * u ^ 2)) := by
        have := sin_sq_add_cos_sq φ; rw [hsinφ, sq_sqrt harg_pos.le] at this
        have hc0 : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith, hφpi2.le⟩
        have hcsq : cos φ ^ 2 = 1 - 3 / (2 * u ^ 2) := by linarith
        rw [← hcsq, sqrt_sq hc0]
      have htan_eq : tan φ = √(3 / (2 * u ^ 2)) / √(1 - 3 / (2 * u ^ 2)) := by rw [tan_eq_sin_div_cos, hsinφ, hcosφ]
      have hderiv_eq : 1 * φ + u * ((√(1 - (√(3 / (2 * u ^ 2))) ^ 2))⁻¹ *
          ((0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 / (2 * √(3 / (2 * u ^ 2))))) = φ - tan φ := by
        rw [sq_sqrt harg_pos.le, htan_eq]
        have h1_pos : 0 < 1 - 3 / (2 * u ^ 2) := by linarith
        have hs1_ne : √(1 - 3 / (2 * u ^ 2)) ≠ 0 := (sqrt_pos.mpr h1_pos).ne'
        have hsq3 : √(3 / (2 * u ^ 2)) ^ 2 = 3 / (2 * u ^ 2) := sq_sqrt harg_pos.le
        have hu_ne : u ≠ 0 := by linarith
        have hterm : u * ((√(1 - 3 / (2 * u ^ 2)))⁻¹ *
            ((0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 / (2 * √(3 / (2 * u ^ 2))))) =
            -(√(3 / (2 * u ^ 2)) / √(1 - 3 / (2 * u ^ 2))) := by
          have hs_ne : √(3 / (2 * u ^ 2)) ≠ 0 := hs_pos.ne'
          have hnum_s : (0 * (2 * u ^ 2) - 3 * (2 * (2 * u))) / (2 * u ^ 2) ^ 2 = -3 / u ^ 3 := by
            field_simp [hu_ne]; ring
          rw [hnum_s]
          calc u * ((√(1 - 3 / (2 * u ^ 2)))⁻¹ * (-3 / u ^ 3 / (2 * √(3 / (2 * u ^ 2)))))
              = -(3 / (2 * u ^ 2)) / (√(3 / (2 * u ^ 2)) * √(1 - 3 / (2 * u ^ 2))) := by
                field_simp [hs1_ne, hs_ne, hu_ne]
            _ = -(√(3 / (2 * u ^ 2)) ^ 2) / (√(3 / (2 * u ^ 2)) * √(1 - 3 / (2 * u ^ 2))) := by rw [hsq3]
            _ = -(√(3 / (2 * u ^ 2)) / √(1 - 3 / (2 * u ^ 2))) := by field_simp [hs1_ne, hs_ne]
        linarith
      rw [hderiv_eq]; linarith [Real.lt_tan hφ0 hφpi2])
lemma leIneqChebyshev {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    (-(n : ℝ) ^ 2 * (1 - cos θ) * (2 * cos θ + 3) + 3 * (1 + cos θ)) /
      ((n : ℝ) ^ 2 * (1 - cos θ) + 3 * (1 + cos θ)) ≤ cos (n * θ) := by
  by_cases hn1 : n = 1
  · subst hn1; simp
    have hden : 0 < (1 - cos θ) + 3 * (1 + cos θ) := by linarith [neg_one_le_cos θ, cos_le_one θ]
    rw [div_le_iff₀ hden]; nlinarith [neg_one_le_cos θ, cos_le_one θ]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  set x : ℝ := cos θ
  have hx_lo : -1 ≤ x := neg_one_le_cos θ
  have hx_hi : x ≤ 1 := cos_le_one θ
  have hden_pos : 0 < (n : ℝ) ^ 2 * (1 - x) + 3 * (1 + x) := by
    by_cases hx1 : x = 1
    · rw [hx1]; norm_num
    · have : 0 < 1 - x := by linarith [lt_of_le_of_ne hx_hi hx1]
      have : 0 ≤ 3 * (1 + x) := by linarith
      positivity
  by_cases hx_cut : x ≤ 1 - 3 / (n : ℝ) ^ 2
  · have hle : (-(n : ℝ) ^ 2 * (1 - x) * (2 * x + 3) + 3 * (1 + x)) /
        ((n : ℝ) ^ 2 * (1 - x) + 3 * (1 + x)) ≤ -1 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 3 ≤ (n : ℝ) ^ 2 * (1 - x) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mp (by linarith : 3 / (n : ℝ) ^ 2 ≤ 1 - x); linarith
      nlinarith
    exact le_trans hle (neg_one_le_cos _)
  push Not at hx_cut
  set α : ℝ := arccos x
  have hcos_α : cos α = x := cos_arccos hx_lo hx_hi
  have hα0 : 0 ≤ α := arccos_nonneg x
  have hαpi : α ≤ π := arccos_le_pi x
  have hcos_nα : cos (n * α) = cos (n * θ) := by
    have := Real.cos_eq_cos_iff.mp hcos_α
    rcases this with ⟨k, hk | hk⟩
    · have : (n : ℝ) * α = n * θ + (n * (-k) : ℤ) * (2 * π) := by
        have hk' : α = θ - 2 * π * k := by linarith [hk]
        rw [hk']; push_cast; ring
      rw [this, cos_add_int_mul_two_pi]
    · have : (n : ℝ) * α = -(n * θ) + (n * k : ℤ) * (2 * π) := by
        have hk' : α = -θ + 2 * π * k := by linarith [hk]
        rw [hk']; push_cast; ring
      rw [this, cos_add_int_mul_two_pi, cos_neg]
  rw [← hcos_nα]
  set t : ℝ := (n : ℝ) * α / 2
  have ht0 : 0 ≤ t := by positivity
  by_cases ht_zero : t = 0
  · have hα_zero : α = 0 := by
      have : (n : ℝ) * α = 0 := by dsimp only [t] at ht_zero; linarith
      exact (mul_eq_zero.mp this).resolve_left (by linarith)
    rw [hα_zero, show x = 1 by rw [← hcos_α, hα_zero, cos_zero]]; norm_num
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
  have hsin_α2 : sin (α / 2) = √((1 - x) / 2) := by
    have h1 : 0 ≤ sin (α / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsq : sin (α / 2) ^ 2 = (1 - x) / 2 := by
      have := cos_two_mul' (α / 2); rw [show 2 * (α / 2) = α by ring, hcos_α] at this
      linarith [sin_sq_add_cos_sq (α / 2)]
    rw [← hsq, sqrt_sq h1]
  have hsin_ub : sin (α / 2) ≤ √(3 / (2 * (n : ℝ) ^ 2)) := by
    rw [hsin_α2]; apply sqrt_le_sqrt; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mp (by linarith : 1 - x < 3 / (n : ℝ) ^ 2); linarith
  have hα2_le_asin : α / 2 ≤ arcsin √(3 / (2 * (n : ℝ) ^ 2)) := by
    rw [← arcsin_sin (x := α / 2) (by linarith [pi_pos]) (by linarith [pi_pos])]; exact arcsin_le_arcsin hsin_ub
  have ht_le_max : t ≤ √(15 / 8) := by
    have h1 : t ≤ 2 * arcsin √(3 / 8) := by
      have hm := n_mul_arcsin_antitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn2) hn2
      calc t = (n : ℝ) * (α / 2) := by dsimp [t]; ring
        _ ≤ (n : ℝ) * arcsin √(3 / (2 * (n : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hα2_le_asin (by linarith)
        _ ≤ 2 * arcsin √(3 / (2 * (2 : ℝ) ^ 2)) := hm
        _ = _ := by norm_num
    have h2 : 2 * arcsin √(3 / 8) ≤ √(15 / 8) := by
      rw [show 2 * arcsin √(3 / 8) ≤ √(15 / 8) ↔ arcsin √(3 / 8) ≤ √(15 / 8) / 2 by constructor <;> intro h <;> linarith]
      have harg_le : √(15 / 8) / 2 ≤ π / 2 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8), sqrt_nonneg (15 / 8), pi_gt_three]
      have harg_nn : 0 ≤ √(15 / 8) / 2 := div_nonneg (sqrt_nonneg _) (by norm_num)
      rw [← arcsin_sin (by linarith [pi_pos]) harg_le]
      apply arcsin_le_arcsin
      have hs := s_sin_ge_t3 harg_nn
      have hsq : (√(15 / 8) / 2) ^ 2 = 15 / 32 := by rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8)]; norm_num
      have hlb : (√(15 / 8) / 2 - (√(15 / 8) / 2) ^ 3 / 6) ^ 2 ≥ 3 / 8 := by
        rw [show (√(15 / 8) / 2 - (√(15 / 8) / 2) ^ 3 / 6) ^ 2 = (√(15 / 8) / 2) ^ 2 * (1 - (√(15 / 8) / 2) ^ 2 / 6) ^ 2 by ring, hsq]; norm_num
      have hnn : 0 ≤ √(15 / 8) / 2 - (√(15 / 8) / 2) ^ 3 / 6 := by
        rw [show √(15 / 8) / 2 - (√(15 / 8) / 2) ^ 3 / 6 = (√(15 / 8) / 2) * (1 - (√(15 / 8) / 2) ^ 2 / 6) by ring, hsq]
        exact mul_nonneg harg_nn (by norm_num)
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 8), sqrt_nonneg (3 / 8), hs, hlb, hnn]
    exact le_trans h1 h2
  set y : ℝ := t / n
  have hy_pos : 0 < y := div_pos ht_pos (by linarith)
  have hy_eq : y = α / 2 := by dsimp [y, t]; field_simp [(by linarith : (n : ℝ) ≠ 0)]
  have hy_lt : y < 0.7 := by
    have : √(15 / 8) < 1.37 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 15 / 8), sqrt_nonneg (15 / 8)]
    dsimp [y]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hsiny_pos : 0 < sin y := sin_pos_of_pos_of_lt_pi hy_pos (by linarith [pi_gt_three])
  have hx_sin : 1 - x = 2 * sin y ^ 2 := by
    rw [hy_eq, hsin_α2, sq_sqrt (by linarith)]; ring
  have hx_cos : 1 + x = 2 * cos y ^ 2 := by linarith only [sin_sq_add_cos_sq y, hx_sin]
  have hna : (n : ℝ) * α = 2 * t := by change (n : ℝ) * α = 2 * ((n : ℝ) * α / 2); ring
  have hcos2t : cos (2 * t) = 1 - 2 * sin t ^ 2 := by rw [cos_two_mul']; linarith only [sin_sq_add_cos_sq t]
  rw [hna, hcos2t]
  have htrig := chebyshev_trig_bound hn2 ht_pos ht_le_max rfl
  rw [chebyshev_rat_eq (by linarith only [hn2]) hsiny_pos.ne' hx_sin hx_cos hden_pos]
  have hd2 : 0 < 1 + 3 / (n : ℝ) ^ 2 * (cos y / sin y) ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  have hstep : 2 * sin t ^ 2 ≤ (6 - 4 * sin y ^ 2) / (1 + 3 / (n : ℝ) ^ 2 * (cos y / sin y) ^ 2) := by
    rw [le_div_iff₀ hd2]; linarith only [htrig]
  linarith only [hstep]
end

section
open MeasureTheory Filter Topology
open Complex (I normSq)
private lemma taylor_rem_three {f f1 f2 f3 : ℝ → ℂ} {x0 h : ℝ} (hx0 : 0 ≤ x0)
    (h1 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f (f1 t) t)
    (h2 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f1 (f2 t) t)
    (h3 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f2 (f3 t) t)
    (hc3 : ContinuousOn f3 (Set.Icc (-x0) x0))
    (hb : ∀ t ∈ Set.Icc (-x0) x0, ‖f3 t‖ ≤ h)
    {x : ℝ} (hx : x ∈ Set.Icc (-x0) x0) :
    ‖f x - f 0 - f1 0 * x - f2 0 * (x ^ 2 / 2)‖ ≤ h * |x| ^ 3 / 6 := by
  have hbound : ∀ u : ℝ, 0 ≤ u → u ≤ x0 → ‖f u - f 0 - f1 0 * u - f2 0 * (u ^ 2 / 2)‖ ≤ h * u ^ 3 / 6 := fun u hu hux => by
    have hb2 : ∀ t ∈ Set.Icc 0 u, ‖f2 t - f2 0‖ ≤ h * t := fun t ht => by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f2) (f' := f3)
        (fun s hs => (h3 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, ht.2, hux]⟩).hasDerivWithinAt)
        (fun s hs => hb s ⟨by linarith [hs.1, hx0], by linarith [hs.2, ht.2, hux]⟩)
        (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
      simpa [Real.norm_of_nonneg ht.1] using hm
    let g : ℝ → ℂ := fun t => f t - f 0 - f1 0 * t - f2 0 * (t ^ 2 / 2)
    let g1 : ℝ → ℂ := fun t => f1 t - f1 0 - f2 0 * t
    have hg1_bd : ∀ t ∈ Set.Icc 0 u, ‖g1 t‖ ≤ h * t ^ 2 / 2 := fun t ht => by
      have hi : g1 t = ∫ s in (0 : ℝ)..t, (f2 s - f2 0) := by
        have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt g1 (f2 s - f2 0) s := fun s hs => by
          rw [Set.uIcc_of_le ht.1] at hs
          have hsub := ((h2 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, ht.2, hux]⟩).sub_const (f1 0)).sub
            ((hasDerivAt_id s).ofReal_comp.const_mul (f2 0))
          exact hsub.congr_deriv (by simp)
        have hcont : ContinuousOn (fun s => f2 s - f2 0) (Set.uIcc 0 t) := by
          rw [Set.uIcc_of_le ht.1]; intro s hs
          exact ((h3 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, ht.2, hux]⟩).continuousAt.sub continuousAt_const).continuousWithinAt
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
        simpa [g1] using this.symm
      rw [hi]
      have hcont_n : ContinuousOn (fun s => ‖f2 s - f2 0‖) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1]; intro s hs
        exact ((h3 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, ht.2, hux]⟩).continuousAt.sub continuousAt_const).norm.continuousWithinAt
      calc ‖∫ s in (0 : ℝ)..t, (f2 s - f2 0)‖
          ≤ ∫ s in (0 : ℝ)..t, ‖f2 s - f2 0‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, (h * s) := intervalIntegral.integral_mono_on ht.1
            hcont_n.intervalIntegrable
            ((continuous_const.mul continuous_id).intervalIntegrable _ _)
            fun s hs => hb2 s ⟨hs.1, le_trans hs.2 ht.2⟩
        _ = h * t ^ 2 / 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have hi : g u = ∫ s in (0 : ℝ)..u, g1 s := by
      have hd : ∀ s ∈ Set.uIcc 0 u, HasDerivAt g (g1 s) s := fun s hs => by
        rw [Set.uIcc_of_le hu] at hs
        have hp2 : HasDerivAt (fun y : ℝ => f2 0 * ((y : ℂ) ^ 2 / 2)) (f2 0 * (2 * (s : ℂ) / 2)) s := by
          have hd := ((hasDerivAt_id s).ofReal_comp.pow 2).div_const 2 |>.const_mul (f2 0)
          exact hd.congr_deriv (by simp [id_eq])
        have hsub := (((h1 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, hux]⟩).sub_const (f 0)).sub
          ((hasDerivAt_id s).ofReal_comp.const_mul (f1 0))).sub hp2
        exact hsub.congr_deriv (by dsimp only [g1]; simp)
      have hcont : ContinuousOn g1 (Set.uIcc 0 u) := by
        rw [Set.uIcc_of_le hu]; intro s hs
        exact ((((h2 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, hux]⟩).continuousAt.sub continuousAt_const).sub
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))).continuousWithinAt
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
      simpa [g] using this.symm
    have hcont_gn : ContinuousOn (fun s => ‖g1 s‖) (Set.uIcc 0 u) := by
      rw [Set.uIcc_of_le hu]; intro s hs
      exact ((((h2 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, hux]⟩).continuousAt.sub continuousAt_const).sub
        (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).norm).continuousWithinAt
    change ‖g u‖ ≤ h * u ^ 3 / 6
    rw [hi]
    calc ‖∫ s in (0 : ℝ)..u, g1 s‖
        ≤ ∫ s in (0 : ℝ)..u, ‖g1 s‖ := intervalIntegral.norm_integral_le_integral_norm hu
      _ ≤ ∫ s in (0 : ℝ)..u, (h * s ^ 2 / 2) := intervalIntegral.integral_mono_on hu
          hcont_gn.intervalIntegrable
          ((by fun_prop : Continuous fun s : ℝ => h * s ^ 2 / 2).intervalIntegrable _ _) hg1_bd
      _ = h * u ^ 3 / 6 := by
          rw [show (fun s : ℝ => h * s ^ 2 / 2) = fun s => (h / 2) * s ^ 2 by ext; ring,
            intervalIntegral.integral_const_mul, integral_pow]; ring
  by_cases hxp : 0 ≤ x
  · simpa [abs_of_nonneg hxp] using hbound x hxp hx.2
  · push Not at hxp
    let f' : ℝ → ℂ := fun t => f (-t)
    let f1' : ℝ → ℂ := fun t => -f1 (-t)
    let f2' : ℝ → ℂ := fun t => f2 (-t)
    let f3' : ℝ → ℂ := fun t => -f3 (-t)
    have hr : ‖f' (-x) - f' 0 - f1' 0 * ((-x : ℝ) : ℂ) - f2' 0 * (((-x : ℝ) : ℂ) ^ 2 / 2)‖ ≤ h * (-x) ^ 3 / 6 := by
      have hm1 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f' (f1' t) t := fun t ht => by
        have hcomp := (h1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_id t).neg
        exact hcomp.congr_deriv (by simp [f1'])
      have hm2 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f1' (f2' t) t := fun t ht => by
        have hcomp := ((h2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_id t).neg).neg
        exact hcomp.congr_deriv (by simp [f2'])
      have hm3 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f2' (f3' t) t := fun t ht => by
        have hcomp := (h3 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_id t).neg
        exact hcomp.congr_deriv (by simp [f3'])
      have hb2 : ∀ t ∈ Set.Icc 0 (-x), ‖f2' t - f2' 0‖ ≤ h * t := fun t ht => by
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f2') (f' := f3')
          (fun s hs => (hm3 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, ht.2, hx.1]⟩).hasDerivWithinAt)
          (fun s hs => by simpa [f3'] using hb (-s) ⟨by linarith [hs.2, ht.2, hx.1], by linarith [hs.1, hx0]⟩)
          (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
        simpa [Real.norm_of_nonneg ht.1] using hm
      let g : ℝ → ℂ := fun t => f' t - f' 0 - f1' 0 * t - f2' 0 * (t ^ 2 / 2)
      let g1 : ℝ → ℂ := fun t => f1' t - f1' 0 - f2' 0 * t
      have hg1_bd : ∀ t ∈ Set.Icc 0 (-x), ‖g1 t‖ ≤ h * t ^ 2 / 2 := fun t ht => by
        have hi : g1 t = ∫ s in (0 : ℝ)..t, (f2' s - f2' 0) := by
          have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt g1 (f2' s - f2' 0) s := fun s hs => by
            rw [Set.uIcc_of_le ht.1] at hs
            have hsub := ((hm2 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, ht.2, hx.1]⟩).sub_const (f1' 0)).sub
              ((hasDerivAt_id s).ofReal_comp.const_mul (f2' 0))
            exact hsub.congr_deriv (by simp)
          have hcont : ContinuousOn (fun s => f2' s - f2' 0) (Set.uIcc 0 t) := by
            rw [Set.uIcc_of_le ht.1]; intro s hs
            exact ((hm3 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, ht.2, hx.1]⟩).continuousAt.sub continuousAt_const).continuousWithinAt
          simpa [g1] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable).symm
        have hcont_n : ContinuousOn (fun s => ‖f2' s - f2' 0‖) (Set.uIcc 0 t) := by
          rw [Set.uIcc_of_le ht.1]; intro s hs
          exact ((hm3 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, ht.2, hx.1]⟩).continuousAt.sub continuousAt_const).norm.continuousWithinAt
        rw [hi]
        calc ‖∫ s in (0 : ℝ)..t, (f2' s - f2' 0)‖
            ≤ ∫ s in (0 : ℝ)..t, ‖f2' s - f2' 0‖ := intervalIntegral.norm_integral_le_integral_norm ht.1
          _ ≤ ∫ s in (0 : ℝ)..t, (h * s) := intervalIntegral.integral_mono_on ht.1
              hcont_n.intervalIntegrable
              ((continuous_const.mul continuous_id).intervalIntegrable _ _) fun s hs => hb2 s ⟨hs.1, le_trans hs.2 ht.2⟩
          _ = h * t ^ 2 / 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
      have hi : g (-x) = ∫ s in (0 : ℝ)..(-x), g1 s := by
        have hd : ∀ s ∈ Set.uIcc 0 (-x), HasDerivAt g (g1 s) s := fun s hs => by
          rw [Set.uIcc_of_le (by linarith)] at hs
          have hp2 : HasDerivAt (fun y : ℝ => f2' 0 * ((y : ℂ) ^ 2 / 2)) (f2' 0 * (2 * (s : ℂ) / 2)) s := by
            have hd := ((hasDerivAt_id s).ofReal_comp.pow 2).div_const 2 |>.const_mul (f2' 0)
            exact hd.congr_deriv (by simp [id_eq])
          have hsub := (((hm1 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, hx.1]⟩).sub_const (f' 0)).sub
            ((hasDerivAt_id s).ofReal_comp.const_mul (f1' 0))).sub hp2
          exact hsub.congr_deriv (by dsimp only [g1]; simp)
        have hcont : ContinuousOn g1 (Set.uIcc 0 (-x)) := by
          rw [Set.uIcc_of_le (by linarith)]; intro s hs
          exact (((hm2 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, hx.1]⟩).continuousAt.sub continuousAt_const).sub
            (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).continuousWithinAt
        simpa [g] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable).symm
      have hcont_gn : ContinuousOn (fun s => ‖g1 s‖) (Set.uIcc 0 (-x)) := by
        rw [Set.uIcc_of_le (by linarith)]; intro s hs
        exact ((((hm2 s ⟨by linarith [hs.1, hx0], by linarith [hs.2, hx.1]⟩).continuousAt.sub continuousAt_const).sub
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).norm).continuousWithinAt
      change ‖g (-x)‖ ≤ h * (-x) ^ 3 / 6
      rw [hi]
      calc ‖∫ s in (0 : ℝ)..(-x), g1 s‖
          ≤ ∫ s in (0 : ℝ)..(-x), ‖g1 s‖ := intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ s in (0 : ℝ)..(-x), (h * s ^ 2 / 2) := intervalIntegral.integral_mono_on (by linarith)
            hcont_gn.intervalIntegrable
            ((by fun_prop : Continuous fun s : ℝ => h * s ^ 2 / 2).intervalIntegrable _ _) hg1_bd
        _ = h * (-x) ^ 3 / 6 := by
            rw [show (fun s : ℝ => h * s ^ 2 / 2) = fun s => (h / 2) * s ^ 2 by ext; ring,
              intervalIntegral.integral_const_mul, integral_pow]; ring
    rw [abs_of_neg hxp]
    convert hr using 2; dsimp only [f', f1', f2']; push_cast; ring
private lemma taylor_rem_four_even {f f1 f2 f3 f4 : ℝ → ℝ} {x0 h : ℝ} (hx0 : 0 ≤ x0)
    (h1 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f (f1 t) t)
    (h2 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f1 (f2 t) t)
    (h3 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f2 (f3 t) t)
    (h4 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f3 (f4 t) t)
    (hf10 : f1 0 = 0) (hf30 : f3 0 = 0)
    (hb : ∀ t ∈ Set.Icc 0 x0, |f4 t| ≤ h)
    {x : ℝ} (hx : x ∈ Set.Icc 0 x0) :
    |f x - f 0 - f2 0 * (x ^ 2 / 2)| ≤ h * x ^ 4 / 24 := by
  have hb3 : ∀ t ∈ Set.Icc 0 x0, |f3 t| ≤ h * t := fun t ht => by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f3) (f' := f4)
      (fun s hs => (h4 s ⟨hs.1, le_trans hs.2 ht.2⟩).hasDerivWithinAt)
      (fun s hs => by simpa [Real.norm_eq_abs] using hb s ⟨hs.1, le_trans hs.2 ht.2⟩)
      (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    simpa [hf30, Real.norm_eq_abs, abs_of_nonneg ht.1] using hm
  have hb2 : ∀ t ∈ Set.Icc 0 x0, |f2 t - f2 0| ≤ h * t ^ 2 / 2 := fun t ht => by
    have hc3 : ContinuousOn f3 (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]; intro s hs; exact (h4 s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt
    have hi : f2 t - f2 0 = ∫ s in (0 : ℝ)..t, f3 s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => by rw [Set.uIcc_of_le ht.1] at hs; exact h3 s ⟨hs.1, le_trans hs.2 ht.2⟩) hc3.intervalIntegrable).symm
    rw [hi]
    calc |∫ s in (0 : ℝ)..t, f3 s| ≤ ∫ s in (0 : ℝ)..t, |f3 s| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (h * s) := intervalIntegral.integral_mono_on ht.1
          (hc3.norm.intervalIntegrable)
          ((continuous_const.mul continuous_id).intervalIntegrable _ _) fun s hs => hb3 s ⟨hs.1, le_trans hs.2 ht.2⟩
      _ = h * t ^ 2 / 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hb1 : ∀ t ∈ Set.Icc 0 x0, |f1 t - f2 0 * t| ≤ h * t ^ 3 / 6 := fun t ht => by
    have hc2 : ContinuousOn (fun s => f2 s - f2 0) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht.1]; intro s hs; exact ((h3 s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.sub continuousAt_const).continuousWithinAt
    have hi : f1 t - f2 0 * t = ∫ s in (0 : ℝ)..t, (f2 s - f2 0) := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => by rw [Set.uIcc_of_le ht.1] at hs; simpa using (h2 s ⟨hs.1, le_trans hs.2 ht.2⟩).sub ((hasDerivAt_id s).const_mul (f2 0)))
        hc2.intervalIntegrable
      simpa [hf10] using this.symm
    rw [hi]
    calc |∫ s in (0 : ℝ)..t, (f2 s - f2 0)| ≤ ∫ s in (0 : ℝ)..t, |f2 s - f2 0| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (h * s ^ 2 / 2) := intervalIntegral.integral_mono_on ht.1
          (hc2.norm.intervalIntegrable)
          ((by fun_prop : Continuous fun s : ℝ => h * s ^ 2 / 2).intervalIntegrable _ _) fun s hs => hb2 s ⟨hs.1, le_trans hs.2 ht.2⟩
      _ = h * t ^ 3 / 6 := by
          rw [show (fun s : ℝ => h * s ^ 2 / 2) = fun s => (h / 2) * s ^ 2 by ext; ring,
            intervalIntegral.integral_const_mul, integral_pow]; ring
  have hc1 : ContinuousOn (fun s => f1 s - f2 0 * s) (Set.uIcc 0 x) := by
    rw [Set.uIcc_of_le hx.1]; intro s hs; exact ((h2 s ⟨hs.1, le_trans hs.2 hx.2⟩).continuousAt.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hi : f x - f 0 - f2 0 * (x ^ 2 / 2) = ∫ s in (0 : ℝ)..x, (f1 s - f2 0 * s) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => by
        rw [Set.uIcc_of_le hx.1] at hs
        have hd := (h1 s ⟨hs.1, le_trans hs.2 hx.2⟩).sub (((hasDerivAt_pow 2 s).div_const 2).const_mul (f2 0))
        exact hd.congr_deriv (by push_cast; ring))
      hc1.intervalIntegrable
    simpa [sub_sub, add_comm] using this.symm
  rw [hi]
  calc |∫ s in (0 : ℝ)..x, (f1 s - f2 0 * s)| ≤ ∫ s in (0 : ℝ)..x, |f1 s - f2 0 * s| := intervalIntegral.abs_integral_le_integral_abs hx.1
    _ ≤ ∫ s in (0 : ℝ)..x, (h * s ^ 3 / 6) := intervalIntegral.integral_mono_on hx.1
        (hc1.norm.intervalIntegrable)
        ((by fun_prop : Continuous fun s : ℝ => h * s ^ 3 / 6).intervalIntegrable _ _) fun s hs => hb1 s ⟨hs.1, le_trans hs.2 hx.2⟩
    _ = h * x ^ 4 / 24 := by
        rw [show (fun s : ℝ => h * s ^ 3 / 6) = fun s => (h / 6) * s ^ 3 by ext; ring,
          intervalIntegral.integral_const_mul, integral_pow]; ring
private lemma norm_cexp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ exp ‖z‖ - 1 := by
  have he := NormedSpace.expSeries_div_hasSum_exp z
  have h1 := (hasSum_nat_add_iff' 1).mpr he
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  have hr := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp ‖z‖)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hr
  rw [← Complex.exp_eq_exp_ℂ] at h1; rw [← Real.exp_eq_exp_ℝ] at hr
  rw [← h1.tsum_eq, ← hr.tsum_eq]
  have hs_n : Summable (fun n : ℕ => ‖z ^ (n + 1) / ((n + 1).factorial : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by simp [norm_pow]) hr.summable
  exact (norm_tsum_le_tsum_norm hs_n).trans
    (Summable.tsum_le_tsum (fun k => by simp [norm_pow]) hs_n hr.summable)
noncomputable def erfcReal (x : ℝ) : ℝ := (2 / √π) * ∫ t in Set.Ioi x, exp (-t ^ 2)
lemma erfcReal_eq_one_sub {x : ℝ} (hx : 0 ≤ x) :
    erfcReal x = 1 - (2 / √π) * ∫ t in (0 : ℝ)..x, exp (-t ^ 2) := by
  have hint_all : Integrable (fun t : ℝ => exp (-t ^ 2)) := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
  have hint : IntegrableOn (fun t : ℝ => exp (-t ^ 2)) (Set.Ioi 0) := hint_all.integrableOn
  have hhalf : ∫ t in Set.Ioi (0 : ℝ), exp (-t ^ 2) = √π / 2 := by
    have hg : ∫ t : ℝ, exp (-t ^ 2) = √π := by simpa using integral_gaussian (1 : ℝ)
    have hsp : (∫ t : ℝ, exp (-t ^ 2)) = (∫ t in Set.Iic (0 : ℝ), exp (-t ^ 2)) + ∫ t in Set.Ioi (0 : ℝ), exp (-t ^ 2) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint, Set.Iic_union_Ioi, setIntegral_univ]
    have hsym : ∫ t in Set.Iic (0 : ℝ), exp (-t ^ 2) = ∫ t in Set.Ioi (0 : ℝ), exp (-t ^ 2) := by
      have heq := MeasureTheory.integral_neg_eq_self (fun t : ℝ => (Set.Iio (0 : ℝ)).indicator (fun y => exp (-y ^ 2)) t) volume
      simp only [Set.indicator_apply, Set.mem_Iio, neg_lt_zero] at heq
      rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
      calc ∫ t : ℝ, (Set.Iio (0 : ℝ)).indicator (fun y => exp (-y ^ 2)) t
          = ∫ t : ℝ, (if 0 < t then exp (-(-t) ^ 2) else 0) := by simpa [Set.indicator_apply, Set.mem_Iio, neg_lt_zero] using heq.symm
        _ = ∫ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun y => exp (-y ^ 2)) t := by
            congr 1; ext t; by_cases ht : 0 < t <;> simp [Set.indicator_apply, Set.mem_Ioi, ht]
        _ = ∫ t in Set.Ioi (0 : ℝ), exp (-t ^ 2) := integral_indicator measurableSet_Ioi
    linarith
  have hsp : ∫ t in Set.Ioi (0 : ℝ), exp (-t ^ 2) =
      (∫ t in Set.Ioc (0 : ℝ) x, exp (-t ^ 2)) + ∫ t in Set.Ioi x, exp (-t ^ 2) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set fun _ hy => hy.1) (hint.mono_set fun _ hy => lt_of_le_of_lt hx hy),
      Set.Ioc_union_Ioi_eq_Ioi hx]
  dsimp [erfcReal]; rw [intervalIntegral.integral_of_le hx]
  field_simp [(sqrt_pos.mpr pi_pos).ne']; linarith
lemma erfcReal_antitoneOn : AntitoneOn erfcReal (Set.Ici 0) := fun x hx y hy hxy => by
  rw [erfcReal_eq_one_sub hx, erfcReal_eq_one_sub hy]
  have hm : ∫ t in (0 : ℝ)..x, exp (-t ^ 2) ≤ ∫ t in (0 : ℝ)..y, exp (-t ^ 2) :=
    intervalIntegral.integral_mono_interval le_rfl hx hxy (Eventually.of_forall fun _ => (exp_pos _).le)
      ((by fun_prop : Continuous fun t : ℝ => exp (-t ^ 2)).intervalIntegrable _ _)
  have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 2 / √π)
  linarith
lemma erfcReal_sqrt_lt : erfcReal √(77.36 / 84) < 0.17475 := by
  set x : ℝ := √(77.36 / 84)
  have hx0 : 0 ≤ x := sqrt_nonneg _
  have hx_lo : 0.95966 < x := by
    have h1 : (0.95966 : ℝ) ^ 2 < 77.36 / 84 := by norm_num
    have h2 : x ^ 2 = 77.36 / 84 := sq_sqrt (by norm_num)
    nlinarith [h1, h2, hx0]
  have hmono : erfcReal x ≤ erfcReal 0.95966 := erfcReal_antitoneOn (by norm_num) hx0 hx_lo.le
  refine lt_of_le_of_lt hmono ?_
  rw [erfcReal_eq_one_sub (by norm_num : (0 : ℝ) ≤ 0.95966)]
  have hlb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 + t ^ 12 / 720 - t ^ 14 / 5040 ≤ exp (-t ^ 2) := fun t _ _ => by
    have hodd : ∀ m : ℕ, (∀ u : ℝ, 0 ≤ u → ∑ k ∈ Finset.range (2 * m + 1), (-u) ^ k / (k.factorial : ℝ) ≥ exp (-u)) ∧
        (∀ u : ℝ, 0 ≤ u → ∑ k ∈ Finset.range (2 * m + 2), (-u) ^ k / (k.factorial : ℝ) ≤ exp (-u)) := fun m => by
      induction m with
      | zero =>
        refine ⟨fun u hu => by simp [Finset.sum_range_one]; exact hu,
          fun u _ => by simp [Finset.sum_range_succ]; linarith [add_one_le_exp (-u)]⟩
      | succ m ih =>
        have hsum_deriv : ∀ (N : ℕ) (s : ℝ),
            HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range (N + 1), (-x) ^ k / (k.factorial : ℝ))
              (-∑ k ∈ Finset.range N, (-s) ^ k / (k.factorial : ℝ)) s := fun N s => by
          have h1 := HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun k _ =>
            (((hasDerivAt_id s).neg).pow k).div_const (k.factorial : ℝ)
          refine h1.congr_deriv ?_
          rw [Finset.sum_range_succ']
          simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_mul, div_one, add_zero, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [id_eq, Pi.neg_apply, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have hfn : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hfn, hk1]
        have hstep_ge : ∀ u : ℝ, 0 ≤ u → exp (-u) ≤ ∑ k ∈ Finset.range (2 * (m + 1) + 1), (-u) ^ k / (k.factorial : ℝ) := fun u hu => by
          let f : ℝ → ℝ := fun s => ∑ k ∈ Finset.range (2 * m + 3), (-s) ^ k / (k.factorial : ℝ) - exp (-s)
          have hmono : MonotoneOn f (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs => by
              have hs0 : 0 ≤ s := (by simpa [interior_Ici] using hs : 0 < s).le
              have he_d : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-s)) s := (hasDerivAt_neg s).exp.congr_deriv (by ring)
              have hd : HasDerivAt f (-∑ k ∈ Finset.range (2 * m + 2), (-s) ^ k / (k.factorial : ℝ) + exp (-s)) s :=
                ((hsum_deriv (2 * m + 2) s).sub he_d).congr_deriv (by ring)
              rw [hd.deriv]; linarith [ih.2 s hs0]
          have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
          have hf0 : f 0 = 0 := by simp [f, Finset.sum_range_succ']
          rw [hf0] at this; dsimp only [f] at this; rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]; linarith
        have hstep_le : ∀ u : ℝ, 0 ≤ u → ∑ k ∈ Finset.range (2 * (m + 1) + 2), (-u) ^ k / (k.factorial : ℝ) ≤ exp (-u) := fun u hu => by
          let f : ℝ → ℝ := fun s => exp (-s) - ∑ k ∈ Finset.range (2 * m + 4), (-s) ^ k / (k.factorial : ℝ)
          have hmono : MonotoneOn f (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs => by
              have hs0 : 0 ≤ s := (by simpa [interior_Ici] using hs : 0 < s).le
              have he_d : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-s)) s := (hasDerivAt_neg s).exp.congr_deriv (by ring)
              have hd : HasDerivAt f (-exp (-s) + ∑ k ∈ Finset.range (2 * m + 3), (-s) ^ k / (k.factorial : ℝ)) s :=
                (he_d.sub (hsum_deriv (2 * m + 3) s)).congr_deriv (by ring)
              rw [hd.deriv]; have hge := hstep_ge s hs0; rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at hge; linarith
          have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
          have hf0 : f 0 = 0 := by simp [f, Finset.sum_range_succ']
          rw [hf0] at this; dsimp only [f] at this; rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega]; linarith
        exact ⟨hstep_ge, hstep_le⟩
    have h := (hodd 3).2 (t ^ 2) (sq_nonneg t)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have hc_poly : Continuous (fun t : ℝ => 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 + t ^ 12 / 720 - t ^ 14 / 5040) := by fun_prop
  have hc_exp : Continuous (fun t : ℝ => exp (-t ^ 2)) := by fun_prop
  have hint_lb : ∫ t in (0 : ℝ)..0.95966, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 + t ^ 12 / 720 - t ^ 14 / 5040) ≤
      ∫ t in (0 : ℝ)..0.95966, exp (-t ^ 2) :=
    intervalIntegral.integral_mono_on (by norm_num) (hc_poly.intervalIntegrable _ _)
      (hc_exp.intervalIntegrable _ _) fun t ht => hlb t ht.1 (by linarith [ht.2])
  have hval : ∫ t in (0 : ℝ)..0.95966, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 + t ^ 12 / 720 - t ^ 14 / 5040) =
      0.95966 - 0.95966 ^ 3 / 3 + 0.95966 ^ 5 / 10 - 0.95966 ^ 7 / 42 + 0.95966 ^ 9 / 216 -
      0.95966 ^ 11 / 1320 + 0.95966 ^ 13 / 9360 - 0.95966 ^ 15 / 75600 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 0.95966,
        HasDerivAt (fun s : ℝ => s - s ^ 3 / 3 + s ^ 5 / 10 - s ^ 7 / 42 + s ^ 9 / 216 - s ^ 11 / 1320 + s ^ 13 / 9360 - s ^ 15 / 75600)
          (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 + t ^ 12 / 720 - t ^ 14 / 5040) t := fun t _ => by
      have := (((((((hasDerivAt_id t).sub ((hasDerivAt_pow (𝕜 := ℝ) 3 t).div_const 3)).add
        ((hasDerivAt_pow (𝕜 := ℝ) 5 t).div_const 10)).sub ((hasDerivAt_pow (𝕜 := ℝ) 7 t).div_const 42)).add
        ((hasDerivAt_pow (𝕜 := ℝ) 9 t).div_const 216)).sub ((hasDerivAt_pow (𝕜 := ℝ) 11 t).div_const 1320)).add
        ((hasDerivAt_pow (𝕜 := ℝ) 13 t).div_const 9360)).sub ((hasDerivAt_pow (𝕜 := ℝ) 15 t).div_const 75600)
      exact this.congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_poly.intervalIntegrable _ _)]; norm_num
  have hpi : √π < 1.77246 := by nlinarith [sq_sqrt pi_pos.le, sqrt_nonneg π, Real.pi_lt_d4]
  rw [hval] at hint_lb
  have hnum : (0.73137 : ℝ) < 0.95966 - 0.95966 ^ 3 / 3 + 0.95966 ^ 5 / 10 - 0.95966 ^ 7 / 42 + 0.95966 ^ 9 / 216 -
      0.95966 ^ 11 / 1320 + 0.95966 ^ 13 / 9360 - 0.95966 ^ 15 / 75600 := by norm_num
  have h0825 : 0.82525 < (2 / √π) * 0.73137 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (sqrt_pos.mpr pi_pos)]
    nlinarith [hpi]
  have hmul := mul_le_mul_of_nonneg_left (le_trans hnum.le hint_lb) (by positivity : (0 : ℝ) ≤ 2 / √π)
  linarith [h0825, hmul]
private lemma gauss_int_eq_erfc {g x0 : ℝ} (hg : 0 < g) (hx0 : 0 ≤ x0) :
    √(g / (2 * π)) * ∫ x in (-x0)..x0, exp (-g * x ^ 2 / 2) = 1 - erfcReal (x0 * √(g / 2)) := by
  have heven : ∫ x in (-x0)..x0, exp (-g * x ^ 2 / 2) = 2 * ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) := by
    have hc : Continuous fun x : ℝ => exp (-g * x ^ 2 / 2) := by fun_prop
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable (-x0) 0) (hc.intervalIntegrable 0 x0)).symm
    have hneg : ∫ x in (-x0)..0, exp (-g * x ^ 2 / 2) = ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) := by
      have hc := intervalIntegral.integral_comp_neg (f := fun x : ℝ => exp (-g * x ^ 2 / 2)) (a := -x0) (b := 0)
      simpa [neg_zero, neg_neg] using hc
    linarith
  have hcomp : √(g / 2) * ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) = ∫ t in (0 : ℝ)..(x0 * √(g / 2)), exp (-t ^ 2) := by
    have hc := intervalIntegral.integral_comp_mul_left (f := fun t : ℝ => exp (-t ^ 2)) (a := 0) (b := x0) (sqrt_pos.mpr (by positivity : 0 < g / 2)).ne'
    simp only [mul_zero, smul_eq_mul] at hc
    rw [show √(g / 2) * x0 = x0 * √(g / 2) by ring] at hc
    have hfe : ∀ x : ℝ, exp (-(√(g / 2) * x) ^ 2) = exp (-g * x ^ 2 / 2) := fun x => by
      congr 1; rw [mul_pow, sq_sqrt (by positivity)]; ring
    simp_rw [hfe] at hc
    rw [hc, ← mul_assoc, mul_inv_cancel₀ (sqrt_pos.mpr (by positivity)).ne', one_mul]
  rw [heven, erfcReal_eq_one_sub (by positivity)]
  have hfac : √(g / (2 * π)) * 2 = (2 / √π) * √(g / 2) := by
    rw [show g / (2 * π) = (g / 2) / π by ring, sqrt_div (by positivity)]; ring
  calc √(g / (2 * π)) * (2 * ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2))
      = (2 / √π) * (√(g / 2) * ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2)) := by rw [← mul_assoc, hfac, mul_assoc]
    _ = _ := by rw [hcomp]; ring
lemma leGaussian {x0 g h : ℝ} (hx0 : 0 < x0) (hg : 0 < g) (hh : 0 < h)
    (hcond : x0 ≤ 9 * g / (4 * h)) (hw : 11.2 ≤ 9 * g ^ 3 / (2 * h ^ 2))
    {f f1 f2 f3 : ℝ → ℂ}
    (h1 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f (f1 t) t)
    (h2 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f1 (f2 t) t)
    (h3 : ∀ t ∈ Set.Icc (-x0) x0, HasDerivAt f2 (f3 t) t)
    (hc3 : ContinuousOn f3 (Set.Icc (-x0) x0))
    (hf0 : f 0 = 0) (hf10 : f1 0 = 0) (hf20 : f2 0 = -(g : ℂ))
    (hb : ∀ t ∈ Set.Icc (-x0) x0, ‖f3 t‖ ≤ h) :
    ‖√(g / (2 * π)) * (∫ x in (-x0)..x0, Complex.exp (f x)) - 1‖ ≤
    erfcReal (x0 * √(g / 2)) + 1.15 * (2 * √2 / (3 * √π)) * h / g ^ (3 / 2 : ℝ) := by
  have hcf : ContinuousOn f (Set.Icc (-x0) x0) := fun t ht => (h1 t ht).continuousAt.continuousWithinAt
  have hsp : ∫ x in (-x0)..x0, Complex.exp (f x) =
      (∫ x in (-x0)..x0, Complex.exp (-(g : ℂ) * (x ^ 2 / 2))) +
      ∫ x in (-x0)..x0, Complex.exp (-(g : ℂ) * (x ^ 2 / 2)) * (Complex.exp (f x + (g : ℂ) * (x ^ 2 / 2)) - 1) := by
    have hcont1 : Continuous fun x : ℝ => Complex.exp (-(g : ℂ) * (x ^ 2 / 2)) := by fun_prop
    have hcont2 : ContinuousOn (fun x : ℝ => Complex.exp (-(g : ℂ) * (x ^ 2 / 2)) * (Complex.exp (f x + (g : ℂ) * (x ^ 2 / 2)) - 1)) (Set.uIcc (-x0) x0) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact hcont1.continuousOn.mul ((Complex.continuous_exp.comp_continuousOn (hcf.add (by fun_prop))).sub continuousOn_const)
    rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) hcont2.intervalIntegrable]
    congr 1; ext x; rw [mul_sub, mul_one, ← Complex.exp_add]; ring_nf
  have hmain : (√(g / (2 * π)) : ℂ) * (∫ x in (-x0)..x0, Complex.exp (-(g : ℂ) * (x ^ 2 / 2))) - 1 =
      -((erfcReal (x0 * √(g / 2)) : ℝ) : ℂ) := by
    have heq : (fun x : ℝ => Complex.exp (-(g : ℂ) * (x ^ 2 / 2))) = fun x => ((exp (-g * x ^ 2 / 2) : ℝ) : ℂ) := by
      ext x; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [heq, intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, gauss_int_eq_erfc hg hx0.le]; push_cast; ring
  have hrem : ‖(√(g / (2 * π)) : ℂ) * ∫ x in (-x0)..x0, Complex.exp (-(g : ℂ) * (x ^ 2 / 2)) * (Complex.exp (f x + (g : ℂ) * (x ^ 2 / 2)) - 1)‖ ≤
      1.15 * (2 * √2 / (3 * √π)) * h / g ^ (3 / 2 : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
    have hbd_in : ∀ x ∈ Set.Icc (-x0) x0,
        ‖Complex.exp (-(g : ℂ) * (x ^ 2 / 2)) * (Complex.exp (f x + (g : ℂ) * (x ^ 2 / 2)) - 1)‖ ≤
        exp (-g * x ^ 2 / 2) * (exp (h * |x| ^ 3 / 6) - 1) := fun x hx => by
      have ht := taylor_rem_three hx0.le h1 h2 h3 hc3 hb hx
      rw [hf0, hf10, hf20] at ht
      have hre : ‖Complex.exp (-(g : ℂ) * (x ^ 2 / 2))‖ = exp (-g * x ^ 2 / 2) := by
        rw [show -(g : ℂ) * (x ^ 2 / 2) = ((-g * x ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
      rw [norm_mul, hre]
      refine mul_le_mul_of_nonneg_left (le_trans (norm_cexp_sub_one_le _) ?_) (exp_pos _).le
      have hteq : f x + (g : ℂ) * (x ^ 2 / 2) = f x - 0 - 0 * x - -(g : ℂ) * (x ^ 2 / 2) := by ring
      rw [hteq]; linarith [exp_le_exp.mpr ht]
    have hcont_l : ContinuousOn (fun x : ℝ => ‖Complex.exp (-(g : ℂ) * (x ^ 2 / 2)) * (Complex.exp (f x + (g : ℂ) * (x ^ 2 / 2)) - 1)‖) (Set.uIcc (-x0) x0) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact ((by fun_prop : Continuous fun x : ℝ => Complex.exp (-(g : ℂ) * (x ^ 2 / 2))).continuousOn.mul
        ((Complex.continuous_exp.comp_continuousOn (hcf.add (by fun_prop))).sub continuousOn_const)).norm
    have hc_ub : Continuous (fun x : ℝ => exp (-g * x ^ 2 / 2) * (exp (h * |x| ^ 3 / 6) - 1)) := by fun_prop
    have hi1 : ‖∫ x in (-x0)..x0, Complex.exp (-(g : ℂ) * (x ^ 2 / 2)) * (Complex.exp (f x + (g : ℂ) * (x ^ 2 / 2)) - 1)‖ ≤
        2 * ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) * (exp (h * x ^ 3 / 6) - 1) := by
      calc _ ≤ ∫ x in (-x0)..x0, ‖Complex.exp (-(g : ℂ) * (x ^ 2 / 2)) * (Complex.exp (f x + (g : ℂ) * (x ^ 2 / 2)) - 1)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ x in (-x0)..x0, exp (-g * x ^ 2 / 2) * (exp (h * |x| ^ 3 / 6) - 1) :=
            intervalIntegral.integral_mono_on (by linarith) hcont_l.intervalIntegrable (hc_ub.intervalIntegrable _ _) hbd_in
        _ = 2 * ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) * (exp (h * x ^ 3 / 6) - 1) := by
            have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc_ub.intervalIntegrable (-x0) 0) (hc_ub.intervalIntegrable 0 x0)).symm
            have hneg : ∫ x in (-x0)..0, exp (-g * x ^ 2 / 2) * (exp (h * |x| ^ 3 / 6) - 1) =
                ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) * (exp (h * |x| ^ 3 / 6) - 1) := by
              have hc := intervalIntegral.integral_comp_neg (f := fun x : ℝ => exp (-g * x ^ 2 / 2) * (exp (h * |x| ^ 3 / 6) - 1)) (a := -x0) (b := 0)
              have heq_l : ∫ x in (-x0)..0, exp (-g * (-x) ^ 2 / 2) * (exp (h * |-x| ^ 3 / 6) - 1) =
                  ∫ x in (-x0)..0, exp (-g * x ^ 2 / 2) * (exp (h * |x| ^ 3 / 6) - 1) :=
                intervalIntegral.integral_congr fun x _ => by simp [neg_sq, abs_neg]
              rw [← heq_l]; simpa [neg_zero, neg_neg] using hc
            have hpos_eq : ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) * (exp (h * |x| ^ 3 / 6) - 1) =
                ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) * (exp (h * x ^ 3 / 6) - 1) :=
              intervalIntegral.integral_congr fun x hx => by rw [Set.uIcc_of_le hx0.le] at hx; rw [abs_of_nonneg hx.1]
            linarith
    have hbeta := leIneqBeta (u := g / 2) (v := h / 6) (by positivity) (by positivity)
      (by have : (g / 2) ^ 3 / (h / 6) ^ 2 = 9 * g ^ 3 / (2 * h ^ 2) := by ring
          linarith only [hw, this])
    have hlim : x0 ≤ 3 * (g / 2) / (4 * (h / 6)) := by
      rw [show 3 * (g / 2) / (4 * (h / 6)) = 9 * g / (4 * h) by field_simp [hh.ne']; ring]
      exact hcond
    have hc_b : Continuous (fun x : ℝ => exp (-(g / 2) * x ^ 2) * (exp ((h / 6) * x ^ 3) - 1)) := by fun_prop
    have hmono : ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) * (exp (h * x ^ 3 / 6) - 1) ≤
        ∫ x in (0 : ℝ)..(3 * (g / 2) / (4 * (h / 6))), exp (-(g / 2) * x ^ 2) * (exp ((h / 6) * x ^ 3) - 1) := by
      have heq_fn : (fun x : ℝ => exp (-g * x ^ 2 / 2) * (exp (h * x ^ 3 / 6) - 1)) =
          fun x => exp (-(g / 2) * x ^ 2) * (exp ((h / 6) * x ^ 3) - 1) := by ext; ring_nf
      rw [heq_fn]
      exact intervalIntegral.integral_mono_interval le_rfl hx0.le hlim
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (one_le_exp (by have := hx.1.le; positivity))))
        (hc_b.intervalIntegrable _ _)
    calc √(g / (2 * π)) * ‖∫ x in (-x0)..x0, Complex.exp (-(g : ℂ) * (x ^ 2 / 2)) * (Complex.exp (f x + (g : ℂ) * (x ^ 2 / 2)) - 1)‖
        ≤ √(g / (2 * π)) * (2 * (1.15 * (h / 6) / (g / 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left (le_trans hi1 (mul_le_mul_of_nonneg_left (le_trans hmono hbeta.le) (by norm_num))) (sqrt_nonneg _)
      _ = 1.15 * (2 * √2 / (3 * √π)) * h / g ^ (3 / 2 : ℝ) := by
          have hg32 : g ^ (3 / 2 : ℝ) = g * √g := by rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hg, rpow_one, sqrt_eq_rpow]
          rw [hg32, sqrt_div hg.le, sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [hg.ne', (sqrt_pos.mpr hg).ne', (sqrt_pos.mpr pi_pos).ne', (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
          have hs2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
          have hsg : √g ^ 2 = g := sq_sqrt hg.le
          rw [hsg, hs2]; ring
  rw [hsp, mul_add, add_sub_right_comm]
  refine le_trans (norm_add_le _ _) ?_
  rw [hmain, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [erfcReal]; exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le))]
  linarith
lemma leGaussian2 {x0 g h : ℝ} (hx0 : 0 < x0) (hg : 0 < g) (hh : 0 < h)
    (hcond : x0 ≤ √(29 / 100 : ℝ) * √(12 * g / h)) (hw : 20.05 ≤ 6 * g ^ 2 / h)
    {f f1 f2 f3 f4 : ℝ → ℝ}
    (heven : ∀ t ∈ Set.Icc (-x0) x0, f (-t) = f t)
    (h1 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f (f1 t) t)
    (h2 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f1 (f2 t) t)
    (h3 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f2 (f3 t) t)
    (h4 : ∀ t ∈ Set.Icc 0 x0, HasDerivAt f3 (f4 t) t)
    (hf0 : f 0 = 0) (hf10 : f1 0 = 0) (hf20 : f2 0 = -g) (hf30 : f3 0 = 0)
    (hb : ∀ t ∈ Set.Icc 0 x0, |f4 t| ≤ h) :
    √(g / (2 * π)) * (∫ x in (-x0)..x0, exp (f x)) ≤
    1 + 0.39 * √(1 / (6 * π)) * √h / g := by
  have hcf : ContinuousOn f (Set.Icc (-x0) x0) := by
    intro t ht
    by_cases h0 : 0 ≤ t
    · exact (h1 t ⟨h0, ht.2⟩).continuousAt.continuousWithinAt
    · push Not at h0
      have hc := (h1 (-t) ⟨by linarith, by linarith [ht.1]⟩).continuousAt.comp continuousAt_neg
      exact hc.continuousWithinAt.congr (fun s hs => (heven s hs).symm) (heven t ht).symm
  have hev_int : ∫ x in (-x0)..x0, exp (f x) = 2 * ∫ x in (0 : ℝ)..x0, exp (f x) := by
    have hsub1 : Set.uIcc (-x0) 0 ⊆ Set.Icc (-x0) x0 := by
      rw [Set.uIcc_of_le (by linarith)]; intro t ht; exact ⟨ht.1, by linarith [ht.2]⟩
    have hsub2 : Set.uIcc 0 x0 ⊆ Set.Icc (-x0) x0 := by
      rw [Set.uIcc_of_le hx0.le]; intro t ht; exact ⟨by linarith [ht.1], ht.2⟩
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((Real.continuous_exp.comp_continuousOn (hcf.mono hsub1)).intervalIntegrable)
      ((Real.continuous_exp.comp_continuousOn (hcf.mono hsub2)).intervalIntegrable)).symm
    have hneg : ∫ x in (-x0)..0, exp (f x) = ∫ x in (0 : ℝ)..x0, exp (f x) := by
      have hc := intervalIntegral.integral_comp_neg (f := fun x : ℝ => exp (f (-x))) (a := -x0) (b := 0)
      calc ∫ x in (-x0)..0, exp (f x) = ∫ x in (-x0)..0, exp (f (-(-x))) := by simp
        _ = ∫ x in (0 : ℝ)..x0, exp (f (-x)) := by simpa [neg_zero, neg_neg] using hc
        _ = ∫ x in (0 : ℝ)..x0, exp (f x) := intervalIntegral.integral_congr fun x hx => by
            rw [Set.uIcc_of_le hx0.le] at hx; rw [heven x ⟨by linarith [hx.1], hx.2⟩]
    change ∫ x in (-x0)..x0, exp (f x) = (∫ x in (-x0)..0, exp (f x)) + ∫ x in (0 : ℝ)..x0, exp (f x) at hsp
    linarith [hsp, hneg]
  have hsp : ∫ x in (0 : ℝ)..x0, exp (f x) =
      (∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2)) +
      ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) * (exp (f x + g * x ^ 2 / 2) - 1) := by
    have hc1 : Continuous fun x : ℝ => exp (-g * x ^ 2 / 2) := by fun_prop
    have hc2 : ContinuousOn (fun x : ℝ => exp (-g * x ^ 2 / 2) * (exp (f x + g * x ^ 2 / 2) - 1)) (Set.uIcc 0 x0) := by
      rw [Set.uIcc_of_le hx0.le]
      exact hc1.continuousOn.mul ((Real.continuous_exp.comp_continuousOn ((hcf.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩).add (by fun_prop))).sub continuousOn_const)
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) hc2.intervalIntegrable]
    congr 1; ext x; rw [mul_sub, mul_one, ← exp_add]; ring_nf
  have hgauss_le : √(g / (2 * π)) * (2 * ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2)) ≤ 1 := by
    have hge := gauss_int_eq_erfc hg hx0.le
    have hev : ∫ x in (-x0)..x0, exp (-g * x ^ 2 / 2) = 2 * ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) := by
      have hs := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((by fun_prop : Continuous fun x : ℝ => exp (-g * x ^ 2 / 2)).intervalIntegrable (-x0) 0)
        ((by fun_prop : Continuous fun x : ℝ => exp (-g * x ^ 2 / 2)).intervalIntegrable 0 x0)).symm
      have hn : ∫ x in (-x0)..0, exp (-g * x ^ 2 / 2) = ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) := by
        calc ∫ x in (-x0)..0, exp (-g * x ^ 2 / 2)
            = ∫ x in (-x0)..0, exp (-g * (-x) ^ 2 / 2) :=
                intervalIntegral.integral_congr fun x _ => by rw [neg_sq]
          _ = ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) := by
                simpa only [neg_zero, neg_neg] using
                  (intervalIntegral.integral_comp_neg (f := fun x : ℝ => exp (-g * x ^ 2 / 2)) (a := -x0) (b := 0))
      linarith
    have herfc_nn : 0 ≤ erfcReal (x0 * √(g / 2)) := mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le)
    rw [hev] at hge; linarith only [hge, herfc_nn]
  have hbeta := leIneqBeta2 (u := g / 2) (v := h / 24) (by positivity) (by positivity)
    (by rw [show (g / 2) ^ 2 / (h / 24) = 6 * g ^ 2 / h by ring]; exact hw)
  have hlim : x0 ≤ √(29 / 100 : ℝ) * √((g / 2) / (h / 24)) := by
    rwa [show (g / 2) / (h / 24) = 12 * g / h by ring]
  have hrem_int : ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) * (exp (f x + g * x ^ 2 / 2) - 1) ≤
      0.195 * √(h / 24) / (g / 2) ^ (3 / 2 : ℝ) := by
    have hc2 : ContinuousOn (fun x : ℝ => exp (-g * x ^ 2 / 2) * (exp (f x + g * x ^ 2 / 2) - 1)) (Set.uIcc 0 x0) := by
      rw [Set.uIcc_of_le hx0.le]
      exact (by fun_prop : Continuous fun x : ℝ => exp (-g * x ^ 2 / 2)).continuousOn.mul
        ((Real.continuous_exp.comp_continuousOn ((hcf.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩).add (by fun_prop))).sub continuousOn_const)
    have h1' : ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) * (exp (f x + g * x ^ 2 / 2) - 1) ≤
        ∫ x in (0 : ℝ)..x0, exp (-(g / 2) * x ^ 2) * (exp ((h / 24) * x ^ 4) - 1) :=
      intervalIntegral.integral_mono_on hx0.le hc2.intervalIntegrable ((by fun_prop : Continuous fun x : ℝ => exp (-(g / 2) * x ^ 2) * (exp ((h / 24) * x ^ 4) - 1)).intervalIntegrable _ _) fun x hx => by
        have ht := taylor_rem_four_even hx0.le h1 h2 h3 h4 hf10 hf30 hb hx
        rw [hf0, hf20] at ht
        have hr : f x + g * x ^ 2 / 2 ≤ h * x ^ 4 / 24 := by
          have := (abs_le.mp ht).2; linarith
        rw [show h * x ^ 4 / 24 = (h / 24) * x ^ 4 by ring] at hr
        rw [show -g * x ^ 2 / 2 = -(g / 2) * x ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [exp_le_exp.mpr hr]) (exp_pos _).le
    have h2' : ∫ x in (0 : ℝ)..x0, exp (-(g / 2) * x ^ 2) * (exp ((h / 24) * x ^ 4) - 1) ≤
        ∫ x in (0 : ℝ)..(√(29 / 100 : ℝ) * √((g / 2) / (h / 24))), exp (-(g / 2) * x ^ 2) * (exp ((h / 24) * x ^ 4) - 1) :=
      intervalIntegral.integral_mono_interval le_rfl hx0.le hlim
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
            exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (one_le_exp (by positivity))))
        ((by fun_prop : Continuous fun x : ℝ => exp (-(g / 2) * x ^ 2) * (exp ((h / 24) * x ^ 4) - 1)).intervalIntegrable _ _)
    exact le_trans h1' (le_trans h2' hbeta.le)
  have hfac_eq : √(g / (2 * π)) * (2 * (0.195 * √(h / 24) / (g / 2) ^ (3 / 2 : ℝ))) = 0.39 * √(1 / (6 * π)) * √h / g := by
    have hg32 : (g / 2) ^ (3 / 2 : ℝ) = (g / 2) * √(g / 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by positivity), rpow_one, sqrt_eq_rpow]
    have h1' : √(g / (2 * π)) / √(g / 2) = 1 / √π := by
      rw [← sqrt_div (by positivity), show g / (2 * π) / (g / 2) = 1 / π by field_simp [hg.ne', pi_pos.ne'], sqrt_div (by norm_num), sqrt_one]
    have h2' : √(h / 24) / √π = √(1 / (6 * π)) * √h / 2 := by
      rw [sqrt_div hh.le, show (24 : ℝ) = 4 * 6 by norm_num, sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √4 = 2 by norm_num, sqrt_div (by norm_num : (0 : ℝ) ≤ 1), sqrt_one, sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      field_simp [(sqrt_pos.mpr pi_pos).ne', (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']
    rw [hg32]
    calc _ = 0.39 * (√(g / (2 * π)) / √(g / 2)) * (2 * √(h / 24) / g) := by
          field_simp [hg.ne', (sqrt_pos.mpr (by positivity : 0 < g / 2)).ne']; ring
      _ = 0.39 * (1 / √π) * (2 * √(h / 24) / g) := by rw [h1']
      _ = 0.39 * (2 * (√(h / 24) / √π)) / g := by ring
      _ = _ := by rw [h2']; ring
  rw [hev_int, hsp, mul_add, mul_add]
  have hrm : √(g / (2 * π)) * (2 * ∫ x in (0 : ℝ)..x0, exp (-g * x ^ 2 / 2) * (exp (f x + g * x ^ 2 / 2) - 1)) ≤
      √(g / (2 * π)) * (2 * (0.195 * √(h / 24) / (g / 2) ^ (3 / 2 : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrem_int (by norm_num)) (sqrt_nonneg _)
  linarith [hgauss_le, hrm, hfac_eq]
private lemma q_region_le_tmax {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {r θ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hθ : |θ| ≤ theta0 n r) : |(k : ℝ) * θ| ≤ tmax (r ^ k) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hrk_pos : 0 < r ^ k := pow_pos hr0 k
  have hrk_le1 : r ^ k ≤ 1 := pow_le_one₀ hr0.le hr1
  rw [abs_mul, abs_of_pos hk_pos]
  calc (k : ℝ) * |θ| ≤ (k : ℝ) * theta0 n r := mul_le_mul_of_nonneg_left hθ hk_pos.le
    _ ≤ tmax (r ^ k) := by
        dsimp only [theta0, tmax]
        by_cases h1 : r < 1
        · have h2 : r ^ k < 1 := pow_lt_one₀ hr0.le h1 (by omega : k ≠ 0)
          rw [if_pos h1, if_pos h2]
          have hstep1 : (k : ℝ) * (1 - r) ≤ -log (r ^ k) := by
            rw [log_pow]; have := log_le_sub_one_of_pos hr0; nlinarith
          have hstep2 : 1 - r ^ k ≤ 1 - r ^ n := by linarith [pow_le_pow_of_le_one hr0.le hr1 hkn]
          calc (k : ℝ) * ((1 - r) / (3 * (1 - r ^ n)))
              = ((k : ℝ) * (1 - r)) / (3 * (1 - r ^ n)) := by ring
            _ ≤ (-log (r ^ k)) / (3 * (1 - r ^ k)) :=
                div_le_div₀ (by rw [neg_nonneg]; exact log_nonpos hrk_pos.le hrk_le1) hstep1
                  (by linarith) (by linarith)
        · have hr_eq : r = 1 := le_antisymm hr1 (not_lt.mp h1)
          subst hr_eq
          simp only [lt_self_iff_false, ↓reduceIte, one_pow]
          have hkn_r : (k : ℝ) ≤ n := by exact_mod_cast hkn
          have hn_pos : (0 : ℝ) < n := by linarith
          calc (k : ℝ) * (1 / (3 * (n : ℝ))) = (k : ℝ) / (3 * (n : ℝ)) := by ring
            _ ≤ (n : ℝ) / (3 * (n : ℝ)) := div_le_div_of_nonneg_right hkn_r (by linarith)
            _ = 1 / 3 := by field_simp [hn_pos.ne']
private lemma log_factor_derivs {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) (hk : 1 ≤ k) {θ0 : ℝ} (hθ0_nn : 0 ≤ θ0)
    (hθ_le : ∀ t ∈ Set.Icc (-θ0) θ0, |(k : ℝ) * t| ≤ tmax (r ^ k)) :
    let q : ℝ → ℂ := fun t => (r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)
    let D : ℝ → ℂ := fun t => 1 + q t + q t ^ 2
    let ψ1 : ℝ → ℂ := fun t => I * k * q t * (1 + 2 * q t) / D t
    let ψ2 : ℝ → ℂ := fun t => -((k : ℂ) ^ 2) * q t * (1 + 4 * q t + q t ^ 2) / D t ^ 2
    let ψ3 : ℝ → ℂ := fun t => -I * (k : ℂ) ^ 3 * q t * (1 - q t ^ 2) * (1 + 7 * q t + q t ^ 2) / D t ^ 3
    let ψ4 : ℝ → ℂ := fun t => (k : ℂ) ^ 4 * q t * (1 + 12 * q t - 12 * q t ^ 2 - 56 * q t ^ 3 - 12 * q t ^ 4 + 12 * q t ^ 5 + q t ^ 6) / D t ^ 4
    let φ : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, ψ1 s
    (∀ t ∈ Set.Icc (-θ0) θ0, D t ≠ 0) ∧
    (∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt φ (ψ1 t) t) ∧
    (∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt ψ1 (ψ2 t) t) ∧
    (∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt ψ2 (ψ3 t) t) ∧
    (∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt ψ3 (ψ4 t) t) ∧
    (∀ t ∈ Set.Icc (-θ0) θ0, D t = D 0 * Complex.exp (φ t)) ∧
    (∀ t ∈ Set.Icc (-θ0) θ0, ‖ψ3 t‖ ≤ 1.42 * (k : ℝ) ^ 3 * r ^ k) ∧
    (∀ t ∈ Set.Icc (-θ0) θ0, ‖ψ4 t‖ ≤ 1.70 * (k : ℝ) ^ 4 * r ^ k) := by
  intro q D ψ1 ψ2 ψ3 ψ4 φ
  have hci : ∀ t ∈ Set.Icc (-θ0) θ0,
      D t ≠ 0 ∧ ‖(1 - q t ^ 2) * (1 + 7 * q t + q t ^ 2) / D t ^ 3‖ < 1.42 ∧
      ‖(1 + 12 * q t - 12 * q t ^ 2 - 56 * q t ^ 3 - 12 * q t ^ 4 + 12 * q t ^ 5 + q t ^ 6) / D t ^ 4‖ < 1.70 := fun t ht => by
    have h := leComplexIneq (pow_nonneg hr0.le k) (pow_le_one₀ hr0.le hr1) (hθ_le t ht)
    have hqt : q t = ((r ^ k : ℝ) : ℂ) * Complex.exp (((k : ℝ) * t : ℝ) * I) := by dsimp [q]; push_cast; rfl
    rw [← hqt] at h; exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩
  have hDne : ∀ t ∈ Set.Icc (-θ0) θ0, D t ≠ 0 := fun t ht => (hci t ht).1
  have hdq : ∀ t : ℝ, HasDerivAt q (I * k * q t) t := fun t => by
    dsimp [q]
    have h1 : HasDerivAt (fun s : ℝ => ((k : ℂ) * (s : ℂ)) * I) (I * k) t :=
      (((hasDerivAt_id t).ofReal_comp.const_mul (k : ℂ)).mul_const I).congr_deriv (by simp [mul_comm])
    simpa [mul_comm, mul_left_comm] using (h1.cexp.const_mul ((r : ℂ) ^ k))
  have hdD : ∀ t : ℝ, HasDerivAt D (I * k * q t * (1 + 2 * q t)) t := fun t => by
    have hq_d := hdq t
    have hsq_d : HasDerivAt (fun s => q s ^ 2) (2 * q t * (I * k * q t)) t :=
      (hq_d.pow 2).congr_deriv (by ring)
    exact (((hasDerivAt_const t (1 : ℂ)).add hq_d).add hsq_d).congr_deriv (by ring)
  have hd1 : ∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt ψ1 (ψ2 t) t := fun t ht => by
    have hn := ((((hdq t).const_mul (I * k)).mul ((hasDerivAt_const t (1 : ℂ)).add ((hdq t).const_mul 2))))
    have h := hn.div (hdD t) (hDne t ht)
    refine h.congr_deriv ?_
    have hDt : D t ≠ 0 := hDne t ht
    simp only [Pi.add_apply, Pi.mul_apply]
    dsimp only [ψ2, D] at hDt ⊢
    field_simp [hDt]; ring_nf; rw [Complex.I_sq]; ring
  have hd2 : ∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt ψ2 (ψ3 t) t := fun t ht => by
    have hn := (((hdq t).const_mul (-((k : ℂ) ^ 2))).mul
      (((hasDerivAt_const t (1 : ℂ)).add ((hdq t).const_mul 4)).add ((hdq t).pow 2)))
    have h := hn.div ((hdD t).pow 2) (pow_ne_zero 2 (hDne t ht))
    refine h.congr_deriv ?_
    have hDt : D t ≠ 0 := hDne t ht
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    dsimp only [ψ3, D] at hDt ⊢
    field_simp [hDt]; push_cast; ring
  have hd3 : ∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt ψ3 (ψ4 t) t := fun t ht => by
    have hn := ((((hdq t).const_mul (-I * (k : ℂ) ^ 3)).mul ((hasDerivAt_const t (1 : ℂ)).sub ((hdq t).pow 2))).mul
      (((hasDerivAt_const t (1 : ℂ)).add ((hdq t).const_mul 7)).add ((hdq t).pow 2)))
    have h := hn.div ((hdD t).pow 3) (pow_ne_zero 3 (hDne t ht))
    refine h.congr_deriv ?_
    have hDt : D t ≠ 0 := hDne t ht
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    dsimp only [ψ4, D] at hDt ⊢
    field_simp [hDt]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hcψ1 : ContinuousOn ψ1 (Set.Icc (-θ0) θ0) := fun t ht =>
    (hd1 t ht).continuousAt.continuousWithinAt
  have hdφ : ∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt φ (ψ1 t) t := fun t ht => by
    have hcont_at : ContinuousAt ψ1 t := (hd1 t ht).continuousAt
    have hint : IntervalIntegrable ψ1 volume 0 t := by
      refine (hcψ1.mono ?_).intervalIntegrable
      intro s hs; rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hD_cont : Continuous D := by fun_prop
    have hU_open : IsOpen {s : ℝ | D s ≠ 0} := isOpen_compl_singleton.preimage hD_cont
    have hψ1_contOn : ContinuousOn ψ1 {s : ℝ | D s ≠ 0} :=
      ((continuous_const.mul (by dsimp [q]; fun_prop : Continuous q)).mul
        (continuous_const.add (continuous_const.mul (by dsimp [q]; fun_prop : Continuous q)))).continuousOn.div
        hD_cont.continuousOn fun _ hs => hs
    have hsmaf : StronglyMeasurableAtFilter ψ1 (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter hU_open (fun s hs => hψ1_contOn.continuousAt (hU_open.mem_nhds hs)) t (hDne t ht)
    exact intervalIntegral.integral_hasDerivAt_right hint hsmaf hcont_at
  have hDexp : ∀ t ∈ Set.Icc (-θ0) θ0, D t = D 0 * Complex.exp (φ t) := fun t ht => by
    let g : ℝ → ℂ := fun s => D s * Complex.exp (-φ s)
    have hdg : ∀ s ∈ Set.Icc (-θ0) θ0, HasDerivAt g 0 s := fun s hs => by
      have := (hdD s).mul ((hdφ s hs).neg.cexp)
      refine this.congr_deriv ?_; dsimp only [ψ1]; field_simp [hDne s hs]; ring
    have heq : g t = g 0 := by
      have h0 : (0 : ℝ) ∈ Set.Icc (-θ0) θ0 := ⟨by linarith, hθ0_nn⟩
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun _ => (0 : ℂ)) (C := (0 : ℝ))
        (fun s hs => (hdg s hs).hasDerivWithinAt) (fun _ _ => by simp) (convex_Icc (-θ0) θ0) h0 ht
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hm; exact hm
    dsimp [g, φ] at heq; simp only [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at heq
    calc D t = (D t * Complex.exp (-φ t)) * Complex.exp (φ t) := by rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = D 0 * Complex.exp (φ t) := by rw [heq]
  have hnq : ∀ t : ℝ, ‖q t‖ = r ^ k := fun t => by
    dsimp [q]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      show ((k : ℂ) * (t : ℂ)) * I = (((k : ℝ) * t : ℝ) : ℂ) * I by push_cast; rfl,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨hDne, hdφ, hd1, hd2, hd3, hDexp, fun t ht => ?_, fun t ht => ?_⟩
  · have h := (hci t ht).2.1.le
    calc ‖ψ3 t‖ = (k : ℝ) ^ 3 * r ^ k * ‖(1 - q t ^ 2) * (1 + 7 * q t + q t ^ 2) / D t ^ 3‖ := by
          dsimp [ψ3]
          rw [show -I * (k : ℂ) ^ 3 * q t * (1 - q t ^ 2) * (1 + 7 * q t + q t ^ 2) / D t ^ 3 =
            (-I * (k : ℂ) ^ 3 * q t) * ((1 - q t ^ 2) * (1 + 7 * q t + q t ^ 2) / D t ^ 3) by ring,
            norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, Complex.norm_natCast, hnq t]
      _ ≤ (k : ℝ) ^ 3 * r ^ k * 1.42 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  · have h := (hci t ht).2.2.le
    calc ‖ψ4 t‖ = (k : ℝ) ^ 4 * r ^ k * ‖(1 + 12 * q t - 12 * q t ^ 2 - 56 * q t ^ 3 - 12 * q t ^ 4 + 12 * q t ^ 5 + q t ^ 6) / D t ^ 4‖ := by
          dsimp [ψ4]
          rw [show (k : ℂ) ^ 4 * q t * (1 + 12 * q t - 12 * q t ^ 2 - 56 * q t ^ 3 - 12 * q t ^ 4 + 12 * q t ^ 5 + q t ^ 6) / D t ^ 4 =
            ((k : ℂ) ^ 4 * q t) * ((1 + 12 * q t - 12 * q t ^ 2 - 56 * q t ^ 3 - 12 * q t ^ 4 + 12 * q t ^ 5 + q t ^ 6) / D t ^ 4) by ring,
            norm_mul, norm_mul, norm_pow, Complex.norm_natCast, hnq t]
      _ ≤ (k : ℝ) ^ 4 * r ^ k * 1.70 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
private lemma poly_zero_eq_exp_sum {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {θ0 : ℝ} (hθ0_nn : 0 ≤ θ0) (hθ0_le : θ0 ≤ theta0 n r) :
    let q : ℕ → ℝ → ℂ := fun k t => (r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)
    let D : ℕ → ℝ → ℂ := fun k t => 1 + q k t + q k t ^ 2
    let ψ1 : ℕ → ℝ → ℂ := fun k t => I * k * q k t * (1 + 2 * q k t) / D k t
    let ψ2 : ℕ → ℝ → ℂ := fun k t => -((k : ℂ) ^ 2) * q k t * (1 + 4 * q k t + q k t ^ 2) / D k t ^ 2
    let ψ3 : ℕ → ℝ → ℂ := fun k t => -I * (k : ℂ) ^ 3 * q k t * (1 - q k t ^ 2) * (1 + 7 * q k t + q k t ^ 2) / D k t ^ 3
    let ψ4 : ℕ → ℝ → ℂ := fun k t => (k : ℂ) ^ 4 * q k t * (1 + 12 * q k t - 12 * q k t ^ 2 - 56 * q k t ^ 3 - 12 * q k t ^ 4 + 12 * q k t ^ 5 + q k t ^ 6) / D k t ^ 4
    let φ : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 2 (n - 1), ∫ s in (0 : ℝ)..t, ψ1 k s
    let f1 : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 2 (n - 1), ψ1 k t
    let f2 : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 2 (n - 1), ψ2 k t
    let f3 : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 2 (n - 1), ψ3 k t
    let f4 : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 2 (n - 1), ψ4 k t
    (∀ t ∈ Set.Icc (-θ0) θ0, (polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (t * I)) =
      ((polyD_P n 0).eval₂ (Int.castRingHom ℝ) r : ℝ) * Complex.exp (φ t)) ∧
    φ 0 = 0 ∧ f1 0 = I * f_P n r ∧ f2 0 = -(g_P n r : ℂ) ∧ (f3 0).re = 0 ∧
    (∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt φ (f1 t) t ∧ HasDerivAt f1 (f2 t) t ∧ HasDerivAt f2 (f3 t) t ∧ HasDerivAt f3 (f4 t) t) ∧
    (∀ t ∈ Set.Icc (-θ0) θ0, φ (-t) = starRingEnd ℂ (φ t)) ∧
    (∀ t ∈ Set.Icc (-θ0) θ0, ‖f3 t‖ ≤ 1.42 * powSum 3 n r) ∧
    (∀ t ∈ Set.Icc (-θ0) θ0, ‖f4 t‖ ≤ 1.70 * powSum 4 n r) := by
  intro q D ψ1 ψ2 ψ3 ψ4 φ f1 f2 f3 f4
  have hfac : ∀ k ∈ Finset.Icc 2 (n - 1),
      (∀ t ∈ Set.Icc (-θ0) θ0, D k t ≠ 0) ∧
      (∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, ψ1 k s) (ψ1 k t) t) ∧
      (∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt (ψ1 k) (ψ2 k t) t) ∧
      (∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt (ψ2 k) (ψ3 k t) t) ∧
      (∀ t ∈ Set.Icc (-θ0) θ0, HasDerivAt (ψ3 k) (ψ4 k t) t) ∧
      (∀ t ∈ Set.Icc (-θ0) θ0, D k t = D k 0 * Complex.exp (∫ s in (0 : ℝ)..t, ψ1 k s)) ∧
      (∀ t ∈ Set.Icc (-θ0) θ0, ‖ψ3 k t‖ ≤ 1.42 * (k : ℝ) ^ 3 * r ^ k) ∧
      (∀ t ∈ Set.Icc (-θ0) θ0, ‖ψ4 k t‖ ≤ 1.70 * (k : ℝ) ^ 4 * r ^ k) := fun k hk => by
    have hk' := Finset.mem_Icc.mp hk
    exact log_factor_derivs hr0 hr1 k (by omega) hθ0_nn fun t ht =>
      q_region_le_tmax (by omega) (by omega) hr0 hr1 (le_trans (abs_le.mpr ht) hθ0_le)
  have hsub : Finset.Icc 2 (n - 1) ⊆ Finset.Icc 1 n := fun k hk =>
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, by have := (Finset.mem_Icc.mp hk).2; omega⟩
  refine ⟨fun t ht => ?_, by simp [φ], ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [polyDEF_P_zero_eval hn, polyD_P_zero n hn]
    simp only [Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    push_cast; dsimp [φ]; rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hq_eq : ((r : ℂ) * Complex.exp (t * I)) ^ k = q k t := by
      dsimp [q]; rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring
    have hq2_eq : ((r : ℂ) * Complex.exp (t * I)) ^ (2 * k) = q k t ^ 2 := by
      rw [show 2 * k = k * 2 by ring, pow_mul, hq_eq]
    have hmul_eq : (1 + q k t + q k t ^ 2) = D k 0 * Complex.exp (∫ s in (0 : ℝ)..t, ψ1 k s) := (hfac k hk).2.2.2.2.2.1 t ht
    rw [hq_eq, hq2_eq, hmul_eq]; dsimp only [D, q]
    have he0 : Complex.exp ((k : ℝ) * (0 : ℝ) * I) = 1 := by simp
    rw [he0, mul_one, ← pow_mul, mul_comm k 2]
  · dsimp only [f1, ψ1, D, q, f_P]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he0 : Complex.exp ((k : ℂ) * (0 : ℂ) * I) = 1 := by simp
    rw [he0, mul_one, ← pow_mul, mul_comm k 2]; ring
  · dsimp only [f2, ψ2, D, q, g_P]; push_cast; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he0 : Complex.exp ((k : ℂ) * (0 : ℂ) * I) = 1 := by simp
    rw [he0, mul_one, ← pow_mul, mul_comm k 2]; ring
  · dsimp only [f3, ψ3, D, q]; rw [Complex.re_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have he0 : Complex.exp ((k : ℝ) * (0 : ℝ) * I) = 1 := by simp
    rw [he0, mul_one, show -I * (k : ℂ) ^ 3 * (r : ℂ) ^ k * (1 - ((r : ℂ) ^ k) ^ 2) * (1 + 7 * (r : ℂ) ^ k + ((r : ℂ) ^ k) ^ 2) / (1 + (r : ℂ) ^ k + ((r : ℂ) ^ k) ^ 2) ^ 3 =
      -I * (((k : ℝ) ^ 3 * r ^ k * (1 - (r ^ k) ^ 2) * (1 + 7 * r ^ k + (r ^ k) ^ 2) / (1 + r ^ k + (r ^ k) ^ 2) ^ 3 : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · exact ⟨by simpa [φ] using HasDerivAt.fun_sum (u := Finset.Icc 2 (n - 1)) fun k hk => (hfac k hk).2.1 t ht,
      by simpa [f1] using HasDerivAt.fun_sum (u := Finset.Icc 2 (n - 1)) fun k hk => (hfac k hk).2.2.1 t ht,
      by simpa [f2] using HasDerivAt.fun_sum (u := Finset.Icc 2 (n - 1)) fun k hk => (hfac k hk).2.2.2.1 t ht,
      by simpa [f3] using HasDerivAt.fun_sum (u := Finset.Icc 2 (n - 1)) fun k hk => (hfac k hk).2.2.2.2.1 t ht⟩
  · dsimp [φ]; rw [map_sum]; refine Finset.sum_congr rfl fun k hk => ?_
    have hconj : ∀ s : ℝ, ψ1 k (-s) = -starRingEnd ℂ (ψ1 k s) := fun s => by
      have hqc : q k (-s) = starRingEnd ℂ (q k s) := by
        dsimp [q]; simp only [map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_natCast]; congr 2; push_cast; ring
      dsimp only [ψ1, D]; rw [hqc]
      simp only [map_div₀, map_mul, map_add, map_one, map_ofNat, map_pow, map_natCast, Complex.conj_I]; ring
    have hneg_eq : ∫ s in (0 : ℝ)..(-t), ψ1 k s = -∫ s in (0 : ℝ)..t, ψ1 k (-s) := by
      have h1 := intervalIntegral.integral_comp_neg (f := fun x => ψ1 k (-x)) (a := -t) (b := 0)
      have hl : ∫ s in (-t)..0, ψ1 k (-(-s)) = ∫ s in (-t)..0, ψ1 k s := by simp
      rw [neg_neg, neg_zero, hl] at h1
      rw [intervalIntegral.integral_symm (-t) 0]; exact congr_arg Neg.neg h1
    have hcont_k : ContinuousOn (ψ1 k) (Set.uIcc 0 t) := fun s hs => by
      rw [Set.mem_uIcc] at hs
      have hm : s ∈ Set.Icc (-θ0) θ0 := by rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ((hfac k hk).2.2.1 s hm).continuousAt.continuousWithinAt
    rw [hneg_eq]; simp_rw [hconj, intervalIntegral.integral_neg, neg_neg]
    exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume) hcont_k.intervalIntegrable
  · calc ‖f3 t‖ ≤ ∑ k ∈ Finset.Icc 2 (n - 1), ‖ψ3 k t‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1), 1.42 * (k : ℝ) ^ 3 * r ^ k := Finset.sum_le_sum fun k hk => (hfac k hk).2.2.2.2.2.2.1 t ht
      _ ≤ ∑ k ∈ Finset.Icc 1 n, 1.42 * (k : ℝ) ^ 3 * r ^ k := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1.42 * powSum 3 n r := by dsimp [powSum]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  · calc ‖f4 t‖ ≤ ∑ k ∈ Finset.Icc 2 (n - 1), ‖ψ4 k t‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1), 1.70 * (k : ℝ) ^ 4 * r ^ k := Finset.sum_le_sum fun k hk => (hfac k hk).2.2.2.2.2.2.2 t ht
      _ ≤ ∑ k ∈ Finset.Icc 1 n, 1.70 * (k : ℝ) ^ 4 * r ^ k := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1.70 * powSum 4 n r := by dsimp [powSum]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
private lemma leIneqMainTerm_h2_bd {n : ℕ} (hn : 7000 < n) {r : ℝ} (hrp : 0 < r) (hr1 : r ≤ 1)
    (hgb : (2 / 3 - 1 / 360) * powSum 2 n r < g_P n r) (hlam : 77.36 < lam n r) :
    1.15 * (2 * √2 / (3 * √π)) * (1.42 * powSum 3 n r) / (g_P n r) ^ (3 / 2 : ℝ) < 0.38732 := by
  have h0_eq : powSum 0 n r = lam n r := by dsimp [powSum, lam]; simp
  have hlam_p : 0 < lam n r := lam_pos (by omega) hrp
  have hp2_nn : 0 ≤ powSum 2 n r := powSum_nonneg 2 n hrp.le
  have hp2_p : 0 < powSum 2 n r := powSum_pos 2 n (by omega) hrp
  have hp3_nn : 0 ≤ powSum 3 n r := powSum_nonneg 3 n hrp.le
  have hr_inv : powSum 3 n r / powSum 2 n r ^ (3 / 2 : ℝ) ≤ √(9 / (2 * lam n r)) := by
    have hsq : (powSum 3 n r / powSum 2 n r ^ (3 / 2 : ℝ)) ^ 2 ≤ 9 / (2 * lam n r) := by
      rw [div_pow, ← rpow_natCast (powSum 2 n r ^ _), ← rpow_mul hp2_nn]
      norm_num
      have h222 := le_R222_033 n (by omega) hrp hr1; rw [h0_eq] at h222
      have h92 : (r ^ 2 + 4 * r + 1) ^ 2 / (r + 1) ^ 3 ≤ 9 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hid : 9 * (r + 1) ^ 3 - 2 * (r ^ 2 + 4 * r + 1) ^ 2 = (1 - r) * (7 + 18 * r + 9 * r ^ 2 + 2 * r ^ 3) := by ring
        linarith [mul_nonneg (show 0 ≤ 1 - r by linarith) (show 0 ≤ 7 + 18 * r + 9 * r ^ 2 + 2 * r ^ 3 by positivity)]
      rw [div_le_div_iff₀ (pow_pos hp2_p 3) (by positivity)]
      have h92' : (r ^ 2 + 4 * r + 1) ^ 2 ≤ (9 / 2 : ℝ) * (r + 1) ^ 3 := (div_le_iff₀ (by positivity)).mp h92
      have h3 : (r + 1) ^ 3 * (2 * lam n r * powSum 3 n r ^ 2) ≤ (r + 1) ^ 3 * (9 * powSum 2 n r ^ 3) := by
        have hm := mul_le_mul_of_nonneg_right h92' (pow_nonneg hp2_nn 3)
        nlinarith [h222]
      have := le_of_mul_le_mul_left h3 (by positivity : 0 < (r + 1) ^ 3)
      linarith
    nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ 9 / (2 * lam n r)), sqrt_nonneg (9 / (2 * lam n r)),
      div_nonneg hp3_nn (rpow_nonneg hp2_nn (3 / 2 : ℝ))]
  have hg_lb : (2 / 3 - 1 / 360 : ℝ) ^ (3 / 2 : ℝ) * powSum 2 n r ^ (3 / 2 : ℝ) ≤ g_P n r ^ (3 / 2 : ℝ) := by
    rw [← mul_rpow (by norm_num) hp2_nn]
    exact rpow_le_rpow (mul_nonneg (by norm_num) hp2_nn) hgb.le (by norm_num)
  have hpi : 1.77242 < √π := by nlinarith [sq_sqrt pi_pos.le, sqrt_nonneg π, Real.pi_gt_d4]
  have h2 : √2 < 1.41422 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sqrt_nonneg 2]
  have hc32 : (0.54093 : ℝ) < (2 / 3 - 1 / 360 : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : (0.54093 : ℝ) ^ 2 < (2 / 3 - 1 / 360 : ℝ) ^ 3 := by norm_num
    have hsq : ((2 / 3 - 1 / 360 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (2 / 3 - 1 / 360 : ℝ) ^ 3 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    nlinarith [rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3 - 1 / 360) (3 / 2 : ℝ)]
  have hlam_s : √(9 / (2 * lam n r)) < 0.24119 := by
    have h1 : 9 / (2 * lam n r) < (0.24119 : ℝ) ^ 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    nlinarith [sq_sqrt (by positivity : (0 : ℝ) ≤ 9 / (2 * lam n r)), sqrt_nonneg (9 / (2 * lam n r))]
  calc _ ≤ 1.15 * (2 * √2 / (3 * √π)) * 1.42 / (2 / 3 - 1 / 360 : ℝ) ^ (3 / 2 : ℝ) * (powSum 3 n r / powSum 2 n r ^ (3 / 2 : ℝ)) := by
          rw [show 1.15 * (2 * √2 / (3 * √π)) * (1.42 * powSum 3 n r) / g_P n r ^ (3 / 2 : ℝ) =
            1.15 * (2 * √2 / (3 * √π)) * 1.42 * (powSum 3 n r / g_P n r ^ (3 / 2 : ℝ)) by ring,
            show 1.15 * (2 * √2 / (3 * √π)) * 1.42 / (2 / 3 - 1 / 360 : ℝ) ^ (3 / 2 : ℝ) * (powSum 3 n r / powSum 2 n r ^ (3 / 2 : ℝ)) =
            1.15 * (2 * √2 / (3 * √π)) * 1.42 * (powSum 3 n r / ((2 / 3 - 1 / 360 : ℝ) ^ (3 / 2 : ℝ) * powSum 2 n r ^ (3 / 2 : ℝ))) by ring]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hp3_nn (by positivity) hg_lb) (by positivity)
    _ ≤ 1.15 * (2 * 1.41422 / (3 * 1.77242)) * 1.42 / 0.54093 * 0.24119 := by
          have a1 : 2 * √2 / (3 * √π) ≤ 2 * 1.41422 / (3 * 1.77242) := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          have a2 : powSum 3 n r / powSum 2 n r ^ (3 / 2 : ℝ) ≤ 0.24119 := le_trans hr_inv hlam_s.le
          have a3 : 1.15 * (2 * √2 / (3 * √π)) * 1.42 / (2 / 3 - 1 / 360 : ℝ) ^ (3 / 2 : ℝ) ≤
              1.15 * (2 * 1.41422 / (3 * 1.77242)) * 1.42 / 0.54093 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
          exact mul_le_mul a3 a2 (div_nonneg hp3_nn (rpow_nonneg hp2_nn _)) (by norm_num)
    _ < 0.38732 := by norm_num
lemma leIneqMainTerm {n : ℕ} {μ : ℝ} (hn : 7000 < n) {r : ℝ} (hr0 : r0 n < r) (hr1 : r ≤ 1)
    (hsaddle : f_P n r = μ) :
    ‖(√(g_P n r / (2 * π)) : ℂ) *
      (∫ θ in (-theta0 n r)..(theta0 n r),
        ((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) /
          ((polyD_P n 0).eval₂ (Int.castRingHom ℝ) r : ℝ)) * Complex.exp (-(μ : ℂ) * θ * I)) - 1‖ < 0.5621 := by
  have hrp : 0 < r := lt_trans (r0_pos n) hr0
  have hθ0_pos : 0 < theta0 n r := by rw [theta0_eq_div_lam (by omega) hrp hr1]; exact div_pos hrp (mul_pos (by norm_num) (lam_pos (by omega) hrp))
  have hgb := g_P_bounds hn hr0 hr1
  have hg_pos : 0 < g_P n r := g_P_pos (by omega) hrp
  have hlam : 77.36 < lam n r := lam_gt_77 hn hr0
  have hp := poly_zero_eq_exp_sum (by omega : 2 ≤ n) hrp hr1 hθ0_pos.le le_rfl
  set P0 : ℝ := (polyD_P n 0).eval₂ (Int.castRingHom ℝ) r
  have hP0_pos : 0 < P0 := by
    dsimp [P0]; rw [polyD_P_zero n (by omega)]
    simp only [Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    exact Finset.prod_pos fun k _ => by positivity
  set g : ℝ := g_P n r; set h : ℝ := 1.42 * powSum 3 n r; set θ0 : ℝ := theta0 n r
  have hh_pos : 0 < h := mul_pos (by norm_num) (powSum_pos 3 n (by omega) hrp)
  have h0_eq : powSum 0 n r = lam n r := by dsimp [powSum, lam]; simp
  have h0p : 0 < powSum 0 n r := powSum_pos 0 n (by omega) hrp
  have h2p : 0 < powSum 2 n r := powSum_pos 2 n (by omega) hrp
  have h3p : 0 < powSum 3 n r := powSum_pos 3 n (by omega) hrp
  have hcond : θ0 ≤ 9 * g / (4 * h) := by
    dsimp only [θ0]; rw [theta0_eq_div_lam (by omega) hrp hr1, ← h0_eq]
    have h023 := le_R02_3 n (by omega) hrp hr1
    have hx : r / (3 * powSum 0 n r) ≤ powSum 2 n r / powSum 3 n r := by
      have h1 : r * (r + 1) * powSum 3 n r ≤ (r ^ 2 + 4 * r + 1) * (powSum 0 n r * powSum 2 n r) := by linarith [h023]
      rw [div_le_div_iff₀ (by positivity) h3p]
      have h2 := mul_le_mul_of_nonneg_left (show r ^ 2 + 4 * r + 1 ≤ 3 * (r + 1) by nlinarith)
        (mul_nonneg h0p.le h2p.le)
      nlinarith
    calc r / (3 * powSum 0 n r) ≤ powSum 2 n r / powSum 3 n r := hx
      _ ≤ (g / (2 / 3 - 1 / 360)) / (h / 1.42) := by
          apply div_le_div₀ (by positivity)
          · rw [le_div_iff₀ (by norm_num)]; linarith [hgb.1]
          · dsimp [h]; positivity
          · dsimp [h]; rw [mul_div_cancel_left₀ _ (by norm_num)]
      _ = (1.42 / (2 / 3 - 1 / 360)) * (g / h) := by ring
      _ ≤ (9 / 4) * (g / h) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have hw_rat : (2 / 9 : ℝ) * lam n r ≤ powSum 2 n r ^ 3 / powSum 3 n r ^ 2 := by
    have h222 := le_R222_033 n (by omega) hrp hr1
    rw [h0_eq] at h222
    have h92 : (r ^ 2 + 4 * r + 1) ^ 2 / (r + 1) ^ 3 ≤ 9 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hid : 9 * (r + 1) ^ 3 - 2 * (r ^ 2 + 4 * r + 1) ^ 2 = (1 - r) * (7 + 18 * r + 9 * r ^ 2 + 2 * r ^ 3) := by ring
      linarith [mul_nonneg (show 0 ≤ 1 - r by linarith) (show 0 ≤ 7 + 18 * r + 9 * r ^ 2 + 2 * r ^ 3 by positivity)]
    have hlam_p : 0 < lam n r := lam_pos (by omega) hrp
    rw [le_div_iff₀ (pow_pos h3p 2)]
    have h92' : (r ^ 2 + 4 * r + 1) ^ 2 ≤ (9 / 2 : ℝ) * (r + 1) ^ 3 := (div_le_iff₀ (by positivity)).mp h92
    have h3 : (r + 1) ^ 3 * (2 * lam n r * powSum 3 n r ^ 2) ≤ (r + 1) ^ 3 * (9 * powSum 2 n r ^ 3) := by
      have hm := mul_le_mul_of_nonneg_right h92' (pow_nonneg h2p.le 3)
      nlinarith [h222]
    have := le_of_mul_le_mul_left h3 (by positivity : 0 < (r + 1) ^ 3)
    linarith
  have hw : 11.2 ≤ 9 * g ^ 3 / (2 * h ^ 2) := by
    have hgb3 : (2 / 3 - 1 / 360 : ℝ) ^ 3 * powSum 2 n r ^ 3 ≤ g ^ 3 := by
      have := pow_le_pow_left₀ (mul_nonneg (by norm_num) h2p.le) hgb.1.le 3; rwa [mul_pow] at this
    calc (11.2 : ℝ) ≤ (9 * (2 / 3 - 1 / 360) ^ 3 / (2 * 1.42 ^ 2)) * ((2 / 9) * lam n r) := by nlinarith
      _ ≤ (9 * (2 / 3 - 1 / 360) ^ 3 / (2 * 1.42 ^ 2)) * (powSum 2 n r ^ 3 / powSum 3 n r ^ 2) :=
          mul_le_mul_of_nonneg_left hw_rat (by norm_num)
      _ = 9 * ((2 / 3 - 1 / 360) ^ 3 * powSum 2 n r ^ 3) / (2 * h ^ 2) := by dsimp [h]; ring
      _ ≤ 9 * g ^ 3 / (2 * h ^ 2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgb3 (by norm_num)) (by positivity)
  have hgauss := leGaussian hθ0_pos hg_pos hh_pos hcond hw
    (f := fun t => (∑ k ∈ Finset.Icc 2 (n - 1), ∫ s in (0 : ℝ)..t, I * k * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I)) * (1 + 2 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I))) / (1 + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I)) ^ 2)) - (μ : ℂ) * t * I)
    (f1 := fun t => (∑ k ∈ Finset.Icc 2 (n - 1), I * k * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) * (1 + 2 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I))) / (1 + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2)) - (μ : ℂ) * I)
    (f2 := fun t => ∑ k ∈ Finset.Icc 2 (n - 1), -((k : ℂ) ^ 2) * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) * (1 + 4 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2) / (1 + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2) ^ 2)
    (f3 := fun t => ∑ k ∈ Finset.Icc 2 (n - 1), -I * (k : ℂ) ^ 3 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) * (1 - ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2) * (1 + 7 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2) / (1 + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2) ^ 3)
    (fun t ht => by
      have hd := (hp.2.2.2.2.2.1 t ht).1
      have hdm : HasDerivAt (fun s : ℝ => (μ : ℂ) * (s : ℂ) * I) ((μ : ℂ) * I) t := by
        simpa [mul_assoc] using ((hasDerivAt_id t).ofReal_comp.const_mul (μ : ℂ)).mul_const I
      exact hd.sub hdm)
    (fun t ht => by simpa using (hp.2.2.2.2.2.1 t ht).2.1.sub_const ((μ : ℂ) * I))
    (fun t ht => (hp.2.2.2.2.2.1 t ht).2.2.1)
    (fun t ht => (hp.2.2.2.2.2.1 t ht).2.2.2.continuousAt.continuousWithinAt)
    (by simp)
    (by have hf10 := hp.2.2.1; dsimp only at hf10; rw [hf10, hsaddle]; ring)
    hp.2.2.2.1
    hp.2.2.2.2.2.2.2.1
  have hint_eq : ∫ θ in (-θ0)..θ0, ((polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (P0 : ℂ)) * Complex.exp (-(μ : ℂ) * θ * I) =
      ∫ θ in (-θ0)..θ0, Complex.exp ((∑ k ∈ Finset.Icc 2 (n - 1), ∫ s in (0 : ℝ)..θ, I * k * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I)) * (1 + 2 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I))) / (1 + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I)) ^ 2)) - (μ : ℂ) * θ * I) :=
    intervalIntegral.integral_congr fun θ hθ => by
      rw [Set.uIcc_of_le (by linarith)] at hθ
      rw [hp.1 θ hθ, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hP0_pos.ne'), ← Complex.exp_add]; congr 1; ring
  rw [hint_eq]
  have h1_bd : erfcReal (θ0 * √(g / 2)) < 0.17475 := by
    have hgt2 : lam n r / 42 < g * θ0 ^ 2 := by
      dsimp only [θ0]; rw [theta0_eq_div_lam (by omega) hrp hr1, ← h0_eq]
      have h20 := le_R2_000 n (by omega) hrp hr1
      have hr_lb : 0.987 < r := by linarith [r0_7000_bounds.1, r0_mono (by norm_num) hn.le, hr0]
      have h1' : powSum 0 n r ^ 3 / (3 * r ^ 2) ≤ powSum 2 n r := by rw [div_le_iff₀ (by positivity)]; linarith [h20]
      calc powSum 0 n r / 42 < (2 / 3 - 1 / 360) * (powSum 0 n r ^ 3 / (3 * r ^ 2)) * (r / (3 * powSum 0 n r)) ^ 2 := by
            rw [show (2 / 3 - 1 / 360) * (powSum 0 n r ^ 3 / (3 * r ^ 2)) * (r / (3 * powSum 0 n r)) ^ 2 =
              (2 / 3 - 1 / 360) / 27 * powSum 0 n r by field_simp [hrp.ne', h0p.ne']; ring]
            nlinarith [h0p]
        _ ≤ g * (r / (3 * powSum 0 n r)) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left h1' (by norm_num)) hgb.1.le) (sq_nonneg _)
    have hx_ge : √(77.36 / 84) ≤ θ0 * √(g / 2) := by
      have hsq : 77.36 / 84 ≤ (θ0 * √(g / 2)) ^ 2 := by
        rw [mul_pow, sq_sqrt (by linarith [hg_pos] : 0 ≤ g / 2)]; linarith
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 77.36 / 84), sqrt_nonneg (77.36 / 84), mul_nonneg hθ0_pos.le (sqrt_nonneg (g / 2))]
    exact lt_of_le_of_lt (erfcReal_antitoneOn (sqrt_nonneg _) (mul_nonneg hθ0_pos.le (sqrt_nonneg _)) hx_ge) erfcReal_sqrt_lt
  have h2_bd : 1.15 * (2 * √2 / (3 * √π)) * h / g ^ (3 / 2 : ℝ) < 0.38732 := leIneqMainTerm_h2_bd hn hrp hr1 hgb.1 hlam
  exact lt_of_le_of_lt hgauss (by linarith [h1_bd, h2_bd])
set_option maxHeartbeats 400000 in
lemma leIneqSinh {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc0 : 0 < c) (hcb : c < π / b)
    {z : ℂ} (hz : z ≠ 0) (hdom : z.im ^ 2 ≤ z.re ^ 2 + c ^ 2) :
    ‖Complex.sinh (a * z) / Complex.sinh (b * z)‖ ≤ sin (a * c) / sin (b * c) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbc_lt : b * c < π := by linarith [(lt_div_iff₀ hb).mp hcb]
  have hac_lt : a * c < π := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab hc0.le) hbc_lt
  have hsin_b_pos : 0 < sin (b * c) := sin_pos_of_pos_of_lt_pi (mul_pos hb hc0) hbc_lt
  have hsin_a_pos : 0 < sin (a * c) := sin_pos_of_pos_of_lt_pi (mul_pos ha hc0) hac_lt
  set x : ℝ := (z ^ 2).re; set y : ℝ := (z ^ 2).im
  have hx_ge : -c ^ 2 ≤ x := by
    have : x = z.re ^ 2 - z.im ^ 2 := by dsimp [x]; simp [sq, Complex.mul_re]
    linarith
  have hterm : ∀ i : ℕ,
      ‖(1 + ((a : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2) /
       (1 + ((b : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2)‖ ≤
      (1 - a ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2) /
      (1 - b ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2) := fun i => by
    set u : ℝ := ((i : ℝ) + 1) * π
    have hu_pos : 0 < u := by positivity
    have hbc_lt_u : b * c < u := lt_of_lt_of_le hbc_lt (le_mul_of_one_le_left pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) i]))
    have hac_lt_u : a * c < u := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab hc0.le) hbc_lt_u
    have hda_pos : 0 < u ^ 2 - a ^ 2 * c ^ 2 := by nlinarith [mul_pos ha hc0]
    have hdb_pos : 0 < u ^ 2 - b ^ 2 * c ^ 2 := by nlinarith [mul_pos hb hc0]
    have huc_ne : (u : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hu_pos.ne')
    have hu_ne : u ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
    have hs_eq : ∀ s : ℝ, 1 + ((s : ℂ) ^ 2 * z ^ 2) / (u : ℂ) ^ 2 = ((u : ℂ) ^ 2 + (s : ℂ) ^ 2 * z ^ 2) / (u : ℂ) ^ 2 :=
      fun s => by rw [add_div, div_self huc_ne]
    have hr_eq : ∀ s : ℝ, 1 - s ^ 2 * c ^ 2 / u ^ 2 = (u ^ 2 - s ^ 2 * c ^ 2) / u ^ 2 :=
      fun s => by rw [sub_div, div_self hu_ne]
    rw [hs_eq a, hs_eq b, div_div_div_cancel_right₀ huc_ne,
      hr_eq a, hr_eq b, div_div_div_cancel_right₀ hu_ne, norm_div]
    have hnb : ‖(u : ℂ) ^ 2 + (b : ℂ) ^ 2 * z ^ 2‖ ^ 2 = (u ^ 2 + b ^ 2 * x) ^ 2 + b ^ 4 * y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hr : ((u : ℂ) ^ 2 + (b : ℂ) ^ 2 * z ^ 2).re = u ^ 2 + b ^ 2 * x := by dsimp [x]; simp [sq, Complex.mul_re]
      have hi : ((u : ℂ) ^ 2 + (b : ℂ) ^ 2 * z ^ 2).im = b ^ 2 * y := by dsimp [y]; simp [sq, Complex.mul_im]
      rw [hr, hi]; ring
    have hna : ‖(u : ℂ) ^ 2 + (a : ℂ) ^ 2 * z ^ 2‖ ^ 2 = (u ^ 2 + a ^ 2 * x) ^ 2 + a ^ 4 * y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hr : ((u : ℂ) ^ 2 + (a : ℂ) ^ 2 * z ^ 2).re = u ^ 2 + a ^ 2 * x := by dsimp [x]; simp [sq, Complex.mul_re]
      have hi : ((u : ℂ) ^ 2 + (a : ℂ) ^ 2 * z ^ 2).im = a ^ 2 * y := by dsimp [y]; simp [sq, Complex.mul_im]
      rw [hr, hi]; ring
    have hdb_c_pos : 0 < ‖(u : ℂ) ^ 2 + (b : ℂ) ^ 2 * z ^ 2‖ := by
      have hub : 0 < u ^ 2 + b ^ 2 * x := by nlinarith [hdb_pos, hx_ge, sq_nonneg b]
      have hsq_pos : 0 < ‖(u : ℂ) ^ 2 + (b : ℂ) ^ 2 * z ^ 2‖ ^ 2 := by rw [hnb]; positivity
      nlinarith [norm_nonneg ((u : ℂ) ^ 2 + (b : ℂ) ^ 2 * z ^ 2), hsq_pos]
    rw [div_le_div_iff₀ hdb_c_pos hdb_pos]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, hna]
    rw [show (((i : ℝ) + 1) ^ 2 * π ^ 2 - a ^ 2 * c ^ 2) = u ^ 2 - a ^ 2 * c ^ 2 by dsimp [u]; ring,
      show (((i : ℝ) + 1) ^ 2 * π ^ 2 - b ^ 2 * c ^ 2) = u ^ 2 - b ^ 2 * c ^ 2 by dsimp [u]; ring,
      mul_pow (u ^ 2 - a ^ 2 * c ^ 2) _, hnb]
    change ((u ^ 2 + a ^ 2 * x) ^ 2 + a ^ 4 * y ^ 2) * (u ^ 2 - b ^ 2 * c ^ 2) ^ 2 ≤
      (u ^ 2 - a ^ 2 * c ^ 2) ^ 2 * ((u ^ 2 + b ^ 2 * x) ^ 2 + b ^ 4 * y ^ 2)
    have hid : ((u ^ 2 + b ^ 2 * x) ^ 2 + b ^ 4 * y ^ 2) * (u ^ 2 - a ^ 2 * c ^ 2) ^ 2 -
        ((u ^ 2 + a ^ 2 * x) ^ 2 + a ^ 4 * y ^ 2) * (u ^ 2 - b ^ 2 * c ^ 2) ^ 2 =
        u ^ 2 * (b ^ 2 - a ^ 2) * ((u ^ 2 - a ^ 2 * c ^ 2) * ((x + c ^ 2) * (u ^ 2 + b ^ 2 * x) + b ^ 2 * y ^ 2) +
          (u ^ 2 - b ^ 2 * c ^ 2) * ((x + c ^ 2) * (u ^ 2 + a ^ 2 * x) + a ^ 2 * y ^ 2)) := by ring
    have hnn : 0 ≤ u ^ 2 * (b ^ 2 - a ^ 2) * ((u ^ 2 - a ^ 2 * c ^ 2) * ((x + c ^ 2) * (u ^ 2 + b ^ 2 * x) + b ^ 2 * y ^ 2) +
        (u ^ 2 - b ^ 2 * c ^ 2) * ((x + c ^ 2) * (u ^ 2 + a ^ 2 * x) + a ^ 2 * y ^ 2)) := by
      have hab2 : 0 ≤ b ^ 2 - a ^ 2 := by nlinarith
      have hx_c : 0 ≤ x + c ^ 2 := by linarith
      have hub : 0 ≤ u ^ 2 + b ^ 2 * x := by
        have hbx : -(b ^ 2 * c ^ 2) ≤ b ^ 2 * x := by
          have := mul_le_mul_of_nonneg_left hx_ge (sq_nonneg b); linarith
        linarith [hdb_pos]
      have hua : 0 ≤ u ^ 2 + a ^ 2 * x := by
        have hax : -(a ^ 2 * c ^ 2) ≤ a ^ 2 * x := by
          have := mul_le_mul_of_nonneg_left hx_ge (sq_nonneg a); linarith
        linarith [hda_pos]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) hab2)
        (add_nonneg (mul_nonneg hda_pos.le (add_nonneg (mul_nonneg hx_c hub) (by positivity)))
          (mul_nonneg hdb_pos.le (add_nonneg (mul_nonneg hx_c hua) (by positivity))))
    linarith
  have hpi_c : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hsinh_t : ∀ s : ℝ, Tendsto (fun N : ℕ => (s : ℂ) * z * ∏ i ∈ Finset.range N,
      (1 + ((s : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2)) atTop (𝓝 (Complex.sinh (s * z))) := fun s => by
    have ht := Complex.tendsto_euler_sin_prod (I * (s : ℂ) * z / π)
    have hlim : Complex.sin ((π : ℂ) * (I * (s : ℂ) * z / π)) = I * Complex.sinh ((s : ℂ) * z) := by
      rw [mul_div_cancel₀ _ hpi_c, show I * (s : ℂ) * z = ((s : ℂ) * z) * I by ring, Complex.sin_mul_I, mul_comm]
    rw [hlim] at ht
    have hdiv := ht.const_mul (-I)
    rw [show -I * (I * Complex.sinh ((s : ℂ) * z)) = Complex.sinh ((s : ℂ) * z) by rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]] at hdiv
    refine hdiv.congr fun N => ?_
    have hpre : -I * ((π : ℂ) * (I * (s : ℂ) * z / π)) = (s : ℂ) * z := by
      rw [mul_div_cancel₀ _ hpi_c]; linear_combination -((s : ℂ) * z) * Complex.I_sq
    calc -I * ((π : ℂ) * (I * (s : ℂ) * z / π) * ∏ i ∈ Finset.range N, (1 - (I * (s : ℂ) * z / π) ^ 2 / ((i : ℂ) + 1) ^ 2))
        = (-I * ((π : ℂ) * (I * (s : ℂ) * z / π))) * ∏ i ∈ Finset.range N, (1 - (I * (s : ℂ) * z / π) ^ 2 / ((i : ℂ) + 1) ^ 2) := by ring
      _ = (s : ℂ) * z * ∏ i ∈ Finset.range N, (1 + ((s : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2) := by
          rw [hpre]; congr 1; refine Finset.prod_congr rfl fun i _ => ?_
          have hi1 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
          push_cast; field_simp [hpi_c, hi1]; rw [Complex.I_sq]; ring
  have hsin_t : ∀ s : ℝ, Tendsto (fun N : ℕ => s * c * ∏ i ∈ Finset.range N,
      (1 - s ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2)) atTop (𝓝 (sin (s * c))) := fun s => by
    have ht := Complex.tendsto_euler_sin_prod (((s * c / π : ℝ) : ℂ))
    have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
    rw [show (π : ℂ) * ((s * c / π : ℝ) : ℂ) = ((s * c : ℝ) : ℂ) by push_cast; field_simp [hpi_c], ← Complex.ofReal_sin, Complex.ofReal_re] at hre
    refine hre.congr fun N => ?_
    have h1 : (π : ℂ) * ((s * c / π : ℝ) : ℂ) = ((s * c : ℝ) : ℂ) := by push_cast; field_simp [hpi_c]
    have hprod_eq : ((s * c : ℝ) : ℂ) * ∏ i ∈ Finset.range N, (1 - ((s * c / π : ℝ) : ℂ) ^ 2 / ((i : ℂ) + 1) ^ 2) =
        ((s * c * ∏ i ∈ Finset.range N, (1 - s ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2) : ℝ) : ℂ) := by
      rw [show ((s * c * ∏ i ∈ Finset.range N, (1 - s ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2) : ℝ) : ℂ) =
        ((s * c : ℝ) : ℂ) * ((∏ i ∈ Finset.range N, (1 - s ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2) : ℝ) : ℂ) from Complex.ofReal_mul _ _,
        Complex.ofReal_prod]
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_
      have hi1 : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      push_cast; field_simp [hpi_c, hi1]
    dsimp only [Function.comp_apply]
    rw [hprod_eq, Complex.ofReal_re]
  have hsinh_b_ne : Complex.sinh ((b : ℂ) * z) ≠ 0 := by
    intro h0
    have hsin0 : Complex.sin ((b : ℂ) * z * I) = 0 := by rw [Complex.sin_mul_I, h0, zero_mul]
    rcases Complex.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
    have hre0 : b * z.re = 0 := by
      have h := congr_arg Complex.im hk
      simp [Complex.mul_im, Complex.mul_re] at h
      exact h.resolve_left hb.ne' |> fun hz0 => by rw [hz0, mul_zero]
    have him : -(b * z.im) = k * π := by
      have h := congr_arg Complex.re hk
      simp [Complex.mul_re, Complex.mul_im] at h
      exact h
    have hzre0 : z.re = 0 := (mul_eq_zero.mp hre0).resolve_left hb.ne'
    have hlt_pi : |b * z.im| < π := by
      have h1 : z.im ^ 2 ≤ c ^ 2 := by rw [hzre0] at hdom; linarith
      have h2 : |z.im| ≤ c := by nlinarith [sq_abs z.im]
      have h3 : |b * z.im| = b * |z.im| := by rw [abs_mul, abs_of_pos hb]
      rw [h3]; nlinarith [mul_le_mul_of_nonneg_left h2 hb.le]
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ)| * π < 1 * π := by
        calc |(k : ℝ)| * π = |-(b * z.im)| := by rw [him, abs_mul, abs_of_pos pi_pos]
          _ = |b * z.im| := abs_neg _
          _ < 1 * π := by linarith
      have h2 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right h1 pi_pos.le
      have h3 : |k| < 1 := by exact_mod_cast h2
      have h4 := abs_lt.mp h3; omega
    subst hk0; simp at him
    exact hz (Complex.ext hzre0 (him.resolve_left hb.ne'))
  have hLHS : Tendsto (fun N : ℕ => ‖(a : ℂ) * z * ∏ i ∈ Finset.range N,
      (1 + ((a : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2)‖ /
      ‖(b : ℂ) * z * ∏ i ∈ Finset.range N,
      (1 + ((b : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2)‖)
      atTop (𝓝 ‖Complex.sinh (a * z) / Complex.sinh (b * z)‖) := by
    rw [norm_div]; exact ((hsinh_t a).norm).div ((hsinh_t b).norm) (norm_ne_zero_iff.mpr hsinh_b_ne)
  have hRHS : Tendsto (fun N : ℕ => (a * c * ∏ i ∈ Finset.range N, (1 - a ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2)) /
      (b * c * ∏ i ∈ Finset.range N, (1 - b ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2)))
      atTop (𝓝 (sin (a * c) / sin (b * c))) :=
    (hsin_t a).div (hsin_t b) hsin_b_pos.ne'
  refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun N => ?_)
  have hprod_le : (∏ i ∈ Finset.range N, ‖1 + ((a : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2‖) /
      (∏ i ∈ Finset.range N, ‖1 + ((b : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2‖) ≤
      (∏ i ∈ Finset.range N, (1 - a ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2)) /
      (∏ i ∈ Finset.range N, (1 - b ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2)) := by
    rw [← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_le_prod (fun _ _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) fun i _ => ?_
    simpa [norm_div] using hterm i
  calc ‖(a : ℂ) * z * ∏ i ∈ Finset.range N, (1 + ((a : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2)‖ /
        ‖(b : ℂ) * z * ∏ i ∈ Finset.range N, (1 + ((b : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2)‖
      = (a / b) * ((∏ i ∈ Finset.range N, ‖1 + ((a : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2‖) /
          (∏ i ∈ Finset.range N, ‖1 + ((b : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2‖)) := by
        simp only [norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
        have hz_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        have hbnz : ∏ i ∈ Finset.range N, ‖1 + ((b : ℂ) ^ 2 * z ^ 2) / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2‖ ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
          rw [norm_ne_zero_iff]; intro h0
          have := congr_arg Complex.re (show ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2 + (b : ℂ) ^ 2 * z ^ 2 = 0 by
            have hu_ne : ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (by positivity))
            have hmul := congr_arg (· * ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2) h0
            rw [zero_mul, add_mul, one_mul, div_mul_cancel₀ _ hu_ne] at hmul; exact hmul)
          have hbc_lt_u : b * c < ((i : ℝ) + 1) * π := lt_of_lt_of_le hbc_lt (le_mul_of_one_le_left pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) i]))
          have hre := this
          rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hre
          have hbx : -(b ^ 2 * c ^ 2) ≤ b ^ 2 * x := by
            have := mul_le_mul_of_nonneg_left hx_ge (sq_nonneg b); linarith
          have hpos : 0 < (((i : ℝ) + 1) * π) ^ 2 + b ^ 2 * x := by
            have hbc2 : (b * c) ^ 2 < (((i : ℝ) + 1) * π) ^ 2 :=
              pow_lt_pow_left₀ hbc_lt_u (mul_pos hb hc0).le (by norm_num)
            rw [mul_pow] at hbc2
            linarith
          change (((i : ℝ) + 1) * π) ^ 2 + b ^ 2 * x = 0 at hre
          exact hpos.ne' hre
        rw [div_mul_div_comm]
        have heq_n : (a : ℝ) * ‖z‖ * (∏ i ∈ Finset.range N, ‖1 + (a : ℂ) ^ 2 * z ^ 2 / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2‖) /
            ((b : ℝ) * ‖z‖ * (∏ i ∈ Finset.range N, ‖1 + (b : ℂ) ^ 2 * z ^ 2 / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2‖)) =
            (a / b) * ((∏ i ∈ Finset.range N, ‖1 + (a : ℂ) ^ 2 * z ^ 2 / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2‖) /
              (∏ i ∈ Finset.range N, ‖1 + (b : ℂ) ^ 2 * z ^ 2 / ((((i : ℝ) + 1) * π : ℝ) : ℂ) ^ 2‖)) := by
          rw [mul_div_mul_comm, mul_div_mul_right _ _ hz_ne]
        simpa [div_mul_div_comm] using heq_n
    _ ≤ (a / b) * ((∏ i ∈ Finset.range N, (1 - a ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2)) /
          (∏ i ∈ Finset.range N, (1 - b ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2))) :=
        mul_le_mul_of_nonneg_left hprod_le (div_nonneg ha.le hb.le)
    _ = (a * c * ∏ i ∈ Finset.range N, (1 - a ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2)) /
          (b * c * ∏ i ∈ Finset.range N, (1 - b ^ 2 * c ^ 2 / (((i : ℝ) + 1) * π) ^ 2)) := by
        rw [mul_div_mul_comm (a * c) _ (b * c) _, mul_div_mul_right a b hc0.ne']
private lemma one_sub_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) : 1 - q ^ m ≠ 0 := by
  intro h
  have h1 : ‖q ^ m‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [norm_pow] at h1
  exact (pow_lt_one₀ (norm_nonneg q) hq (by omega : m ≠ 0)).ne h1
private lemma q_tri_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : 1 + q + q ^ 2 ≠ 0 := by
  intro h; apply one_sub_pow_ne_zero hq (m := 3) (by norm_num)
  calc 1 - q ^ 3 = (1 - q) * (1 + q + q ^ 2) := by ring
    _ = 0 := by rw [h, mul_zero]
private lemma polyE_mul_eq_polyD (n j : ℕ) (h2 : 6 * j + 2 ≤ n) :
    (1 - Polynomial.X ^ (3 * j + 1) : Polynomial ℤ) * polyE_P n j =
    (1 - Polynomial.X) * polyD_P n j := by
  have hne : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ≠ 0 := by
    intro h; have := congr_arg (fun p => p.coeff 0) h; simp at this
  have hkey : (1 - Polynomial.X ^ (3 * j + 1) : Polynomial ℤ) * ((qFC j).comp (Polynomial.X ^ 3) * qCyc j) =
      (1 - Polynomial.X) * (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) := by
    apply mul_left_cancel₀ hne
    have hf := congr_arg (fun p => p.comp ((Polynomial.X : Polynomial ℤ) ^ 3)) (qFC_mul_eq j)
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
      show ((Polynomial.X : Polynomial ℤ) ^ 3) ^ (3 * j + 1) = Polynomial.X ^ (3 * (3 * j + 1)) by rw [← pow_mul]] at hf
    have hc := qCyc_mul j
    calc (1 + Polynomial.X + Polynomial.X ^ 2) * ((1 - Polynomial.X ^ (3 * j + 1)) * ((qFC j).comp (Polynomial.X ^ 3) * qCyc j))
        = (1 - Polynomial.X ^ (3 * j + 1)) * ((1 + Polynomial.X + Polynomial.X ^ 2) * qCyc j) * (qFC j).comp (Polynomial.X ^ 3) := by ring
      _ = (1 - Polynomial.X ^ (3 * (3 * j + 1))) * (qFC j).comp (Polynomial.X ^ 3) := by
          rw [hc]; congr 1; simp only [show 3 * (3 * j + 1) = (3 * j + 1) * 3 by ring, show 6 * j + 2 = (3 * j + 1) * 2 by ring, pow_mul]; ring
      _ = (1 - Polynomial.X ^ 3) * (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) := hf
      _ = (1 + Polynomial.X + Polynomial.X ^ 2) * ((1 - Polynomial.X) * (qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)) := by ring
  have h1 : 3 * j + 1 < n := by omega
  rw [polyE_P, polyD_P, if_pos h1, if_pos h2, if_pos h1, if_pos h2]
  calc _ = Polynomial.X ^ (3 * j * j + 3 * j) *
        (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ k + Polynomial.X ^ (2 * k))) *
        ((1 - Polynomial.X ^ (3 * j + 1)) * ((qFC j).comp (Polynomial.X ^ 3) * qCyc j)) *
        (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * k))) := by ring
    _ = _ := by rw [hkey]; ring
private lemma polyD_eval_ne_zero (n j : ℕ) (h2 : 6 * j + 2 ≤ n) (q : ℂ) (hq_ne : q ≠ 0) (hq : ‖q‖ < 1) :
    (polyD_P n j).eval₂ (Int.castRingHom ℂ) q ≠ 0 := by
  have h1 : 3 * j + 1 < n := by omega
  rw [polyD_P, if_pos h1, if_pos h2]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finsetProd,
    Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one]
  have hP_ev : ∀ a : ℕ, ((qPoch 1 a).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) q =
      ∏ k ∈ Finset.Icc 1 a, (1 - q ^ (3 * k)) := fun a => by
    induction a with
    | zero => simp [qPoch]
    | succ m ih =>
      rw [qPoch_succ, Polynomial.mul_comp, Polynomial.eval₂_mul, ih, Finset.prod_Icc_succ_top (by omega)]
      simp [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, ← pow_mul, mul_comm]
  have hqb_ne : ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) q ≠ 0 := by
    intro h0
    have hmul := congr_arg (fun p => (p.comp ((Polynomial.X : Polynomial ℤ) ^ 3)).eval₂ (Int.castRingHom ℂ) q)
      (qBinom_mul_qPoch (3 * j + 1) j (by omega))
    simp only [Polynomial.mul_comp, Polynomial.eval₂_mul, hP_ev, h0, zero_mul] at hmul
    exact (Finset.prod_ne_zero_iff.mpr fun k hk => one_sub_pow_ne_zero hq (by have := (Finset.mem_Icc.mp hk).1; omega)) hmul.symm
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq_ne) ?_) hqb_ne) ?_
  · refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
    have := q_tri_ne_zero (q := q ^ k) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by have := (Finset.mem_Icc.mp hk).1; omega))
    simpa [← pow_mul, mul_comm] using this
  · exact Finset.prod_ne_zero_iff.mpr fun k hk => one_sub_pow_ne_zero hq (by have := (Finset.mem_Icc.mp hk).1; omega)
private lemma choose_3j1_step_p (k : ℕ) :
    (Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) / (Nat.choose (3 * k + 1) k : ℝ) =
    (3 * k + 4 : ℝ) * (3 * k + 2) * 3 / (2 * (k + 1) * (2 * k + 3)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 3 * (k + 1) + 1 by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k + 1 by omega)
  have hc_pos : 0 < (Nat.choose (3 * k + 1) k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ 3 * k + 1)
  have hrec : ((k + 1) * (2 * k + 3) * (2 * k + 2) : ℕ) * Nat.choose (3 * (k + 1) + 1) (k + 1) =
      ((3 * k + 4) * (3 * k + 3) * (3 * k + 2) : ℕ) * Nat.choose (3 * k + 1) k := by
    have hf1 : (3 * (k + 1) + 1).factorial = (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1).factorial := by
      rw [show 3 * (k + 1) + 1 = (3 * k + 3) + 1 by omega, Nat.factorial_succ,
        show 3 * k + 3 = (3 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 3 * k + 2 = (3 * k + 1) + 1 by omega, Nat.factorial_succ]; ring
    have hf2 : (3 * (k + 1) + 1 - (k + 1)).factorial = (2 * k + 3) * (2 * k + 2) * (3 * k + 1 - k).factorial := by
      rw [show 3 * (k + 1) + 1 - (k + 1) = (2 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
        show 3 * k + 1 - k = 2 * k + 1 by omega]; ring
    rw [hf1, hf2, Nat.factorial_succ k] at h1
    have hmul : ((3 * (k + 1) + 1).choose (k + 1)) * ((k + 1) * (2 * k + 3) * (2 * k + 2)) * (k.factorial * (3 * k + 1 - k).factorial) =
        ((3 * k + 4) * (3 * k + 3) * (3 * k + 2)) * (3 * k + 1).choose k * (k.factorial * (3 * k + 1 - k).factorial) := by
      have h1' : (3 * (k + 1) + 1).choose (k + 1) * ((k + 1) * k.factorial) * ((2 * k + 3) * (2 * k + 2) * (3 * k + 1 - k).factorial) =
          (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1).factorial := h1
      calc _ = (3 * (k + 1) + 1).choose (k + 1) * ((k + 1) * k.factorial) * ((2 * k + 3) * (2 * k + 2) * (3 * k + 1 - k).factorial) := by ring
        _ = (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1).factorial := h1'
        _ = _ := by rw [← h2]; ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (3 * k + 1 - k)))
      (calc ((k + 1) * (2 * k + 3) * (2 * k + 2)) * (3 * (k + 1) + 1).choose (k + 1) * (k.factorial * (3 * k + 1 - k).factorial)
          = (3 * (k + 1) + 1).choose (k + 1) * ((k + 1) * (2 * k + 3) * (2 * k + 2)) * (k.factorial * (3 * k + 1 - k).factorial) := by ring
        _ = (3 * k + 4) * (3 * k + 3) * (3 * k + 2) * (3 * k + 1).choose k * (k.factorial * (3 * k + 1 - k).factorial) := hmul)
  have hrecR : ((k + 1 : ℝ) * (2 * k + 3) * (2 * k + 2)) * (Nat.choose (3 * (k + 1) + 1) (k + 1) : ℝ) =
      ((3 * k + 4 : ℝ) * (3 * k + 3) * (3 * k + 2)) * (Nat.choose (3 * k + 1) k : ℝ) := by exact_mod_cast hrec
  rw [div_eq_div_iff hc_pos.ne' (by positivity)]
  have : (2 * k + 2 : ℝ) = 2 * (k + 1) := by ring
  have : (3 * k + 3 : ℝ) = 3 * (k + 1) := by ring
  nlinarith
private lemma qB_step_mul (j : ℕ) (hj : 1 ≤ j) (q : ℂ) (hq : ‖q‖ < 1) :
    ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) q *
      ((1 - q ^ (3 * j)) * (1 - q ^ (6 * j)) * (1 - q ^ (6 * j + 3))) =
    ((qBinom (3 * (j - 1) + 1) (j - 1)).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) q *
      ((1 - q ^ (9 * j - 3)) * (1 - q ^ (9 * j)) * (1 - q ^ (9 * j + 3))) := by
  have h1 := congr_arg (fun p => (p.comp ((Polynomial.X : Polynomial ℤ) ^ 3)).eval₂ (Int.castRingHom ℂ) q)
    (qBinom_mul_qPoch (3 * j + 1) j (by omega))
  have h2' := congr_arg (fun p => (p.comp ((Polynomial.X : Polynomial ℤ) ^ 3)).eval₂ (Int.castRingHom ℂ) q)
    (qBinom_mul_qPoch (3 * (j - 1) + 1) (j - 1) (by omega))
  have hP_ev : ∀ a : ℕ, ((qPoch 1 a).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) q =
      ∏ k ∈ Finset.Icc 1 a, (1 - q ^ (3 * k)) := fun a => by
    induction a with
    | zero => simp [qPoch]
    | succ m ih =>
      rw [qPoch_succ, Polynomial.mul_comp, Polynomial.eval₂_mul, ih, Finset.prod_Icc_succ_top (by omega)]
      simp [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, ← pow_mul, mul_comm]
  simp only [Polynomial.mul_comp, Polynomial.eval₂_mul, hP_ev] at h1 h2'
  have hneP : ∀ a : ℕ, ∏ k ∈ Finset.Icc 1 a, (1 - q ^ (3 * k)) ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.mpr fun k hk => one_sub_pow_ne_zero hq (by have := (Finset.mem_Icc.mp hk).1; omega)
  have hstep1 : ∀ a : ℕ, 1 ≤ a → ∏ k ∈ Finset.Icc 1 a, (1 - q ^ (3 * k)) =
      (∏ k ∈ Finset.Icc 1 (a - 1), (1 - q ^ (3 * k))) * (1 - q ^ (3 * a)) := fun a ha => by
    have := Finset.prod_Icc_succ_top (f := fun k => 1 - q ^ (3 * k)) (a := 1) (b := a - 1) (by omega)
    rwa [show a - 1 + 1 = a by omega] at this
  have hp_j : ∏ k ∈ Finset.Icc 1 j, (1 - q ^ (3 * k)) =
      (∏ k ∈ Finset.Icc 1 (j - 1), (1 - q ^ (3 * k))) * (1 - q ^ (3 * j)) := hstep1 j hj
  have hp_2j : ∏ k ∈ Finset.Icc 1 (3 * j + 1 - j), (1 - q ^ (3 * k)) =
      (∏ k ∈ Finset.Icc 1 (3 * (j - 1) + 1 - (j - 1)), (1 - q ^ (3 * k))) * ((1 - q ^ (6 * j)) * (1 - q ^ (6 * j + 3))) := by
    have ha : 3 * j + 1 - j = 2 * j + 1 := by omega
    have hb : 3 * (j - 1) + 1 - (j - 1) = 2 * j - 1 := by omega
    rw [ha, hb, hstep1 (2 * j + 1) (by omega), show 2 * j + 1 - 1 = 2 * j by omega,
      hstep1 (2 * j) (by omega), show 3 * (2 * j) = 6 * j by omega, show 3 * (2 * j + 1) = 6 * j + 3 by omega]
    ring
  have hp_3j : ∏ k ∈ Finset.Icc 1 (3 * j + 1), (1 - q ^ (3 * k)) =
      (∏ k ∈ Finset.Icc 1 (3 * (j - 1) + 1), (1 - q ^ (3 * k))) * ((1 - q ^ (9 * j - 3)) * (1 - q ^ (9 * j)) * (1 - q ^ (9 * j + 3))) := by
    have hb : 3 * (j - 1) + 1 = 3 * j - 2 := by omega
    rw [hb, hstep1 (3 * j + 1) (by omega), show 3 * j + 1 - 1 = 3 * j by omega,
      hstep1 (3 * j) (by omega), hstep1 (3 * j - 1) (by omega), show 3 * j - 1 - 1 = 3 * j - 2 by omega,
      show 3 * (3 * j - 1) = 9 * j - 3 by omega, show 3 * (3 * j) = 9 * j by omega, show 3 * (3 * j + 1) = 9 * j + 3 by omega]
    ring
  rw [hp_j, hp_2j, hp_3j] at h1
  apply mul_left_cancel₀ (mul_ne_zero (hneP (j - 1)) (hneP (3 * (j - 1) + 1 - (j - 1))))
  calc _ = ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) q *
        ((∏ k ∈ Finset.Icc 1 (j - 1), (1 - q ^ (3 * k))) * (1 - q ^ (3 * j))) *
        ((∏ k ∈ Finset.Icc 1 (3 * (j - 1) + 1 - (j - 1)), (1 - q ^ (3 * k))) * ((1 - q ^ (6 * j)) * (1 - q ^ (6 * j + 3)))) := by ring
    _ = (∏ k ∈ Finset.Icc 1 (3 * (j - 1) + 1), (1 - q ^ (3 * k))) * ((1 - q ^ (9 * j - 3)) * (1 - q ^ (9 * j)) * (1 - q ^ (9 * j + 3))) := h1
    _ = _ := by rw [← h2']; ring
private lemma polyD_step_eq (n j : ℕ) (hj : 1 ≤ j) (h2 : 6 * j + 2 ≤ n) (q : ℂ) (hq_ne : q ≠ 0) (hq : ‖q‖ < 1) :
    (polyD_P n j).eval₂ (Int.castRingHom ℂ) q / (polyD_P n (j - 1)).eval₂ (Int.castRingHom ℂ) q =
    q ^ (6 * j) * (1 - q ^ (n - 3 * j)) * (1 - q ^ (n - 3 * j + 1)) * (1 - q ^ (n - 3 * j + 2)) *
      (1 - q ^ (3 * j - 1)) * (1 - q ^ (3 * j + 1)) /
    ((1 - q ^ (3 * n - 3 * j)) * (1 - q ^ (6 * j + 3)) * (1 - q ^ (6 * j))) := by
  have hqB_step := qB_step_mul j hj q hq
  have h1j : 3 * j + 1 < n := by omega
  have h1p : 3 * (j - 1) + 1 < n := by omega
  have h2p : 6 * (j - 1) + 2 ≤ n := by omega
  rw [polyD_P, polyD_P, if_pos h1j, if_pos h2, if_pos h1p, if_pos h2p]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_finsetProd,
    Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one]
  set T : ℕ → ℂ := fun k => 1 + q ^ k + q ^ (2 * k)
  have hT_ne : ∀ k : ℕ, 1 ≤ k → T k ≠ 0 := fun k hk => by
    have := q_tri_ne_zero (q := q ^ k) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega))
    simpa [T, ← pow_mul, mul_comm] using this
  have hT_fac : ∀ k : ℕ, 1 - q ^ (3 * k) = (1 - q ^ k) * T k := fun k => by dsimp [T]; rw [show 3 * k = k * 3 by ring, show 2 * k = k * 2 by ring, pow_mul, pow_mul]; ring
  have hP_mid : ∏ k ∈ Finset.Icc (3 * (j - 1) + 2) (n - 3 * (j - 1) - 1), T k =
      (T (3 * j - 1) * T (3 * j) * T (3 * j + 1)) *
      (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), T k) *
      (T (n - 3 * j) * T (n - 3 * j + 1) * T (n - 3 * j + 2)) := by
    have hsp1 : Finset.Icc (3 * (j - 1) + 2) (n - 3 * (j - 1) - 1) =
        {3 * j - 1, 3 * j, 3 * j + 1} ∪ Finset.Icc (3 * j + 2) (n - 3 * j - 1) ∪ {n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hsp1, Finset.prod_union (Finset.disjoint_left.mpr fun k h1 h2 => by simp at h1 h2; omega),
      Finset.prod_union (Finset.disjoint_left.mpr fun k h1 h2 => by simp at h1 h2; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton]
    ring
  have hP_up : (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - q ^ (3 * k))) * (1 - q ^ (3 * n - 3 * j)) =
      ((1 - q ^ (n - 3 * j)) * T (n - 3 * j) * ((1 - q ^ (n - 3 * j + 1)) * T (n - 3 * j + 1)) * ((1 - q ^ (n - 3 * j + 2)) * T (n - 3 * j + 2))) *
      ∏ k ∈ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1), (1 - q ^ (3 * k)) := by
    have hjoin : (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - q ^ (3 * k))) * (1 - q ^ (3 * n - 3 * j)) =
        ∏ k ∈ Finset.Icc (n - 3 * j) (n - j), (1 - q ^ (3 * k)) := by
      have hhi : n - j = (n - j - 1) + 1 := by omega
      have h1 := Finset.prod_Icc_succ_top (f := fun k => 1 - q ^ (3 * k)) (a := n - 3 * j) (b := n - j - 1) (by omega)
      rw [hhi, h1, Nat.add_sub_cancel, show 3 * (n - j - 1 + 1) = 3 * n - 3 * j by omega]
    rw [hjoin]
    have hsp : Finset.Icc (n - 3 * j) (n - j) =
        {n - 3 * j, n - 3 * j + 1, n - 3 * j + 2} ∪ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1) := by
      have hlo : n - 3 * (j - 1) = n - 3 * j + 3 := by omega
      have hhi : n - (j - 1) - 1 = n - j := by omega
      rw [hlo, hhi]; ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hsp, Finset.prod_union (Finset.disjoint_left.mpr fun k h1 h2 => by simp at h1 h2; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton,
      hT_fac (n - 3 * j), hT_fac (n - 3 * j + 1), hT_fac (n - 3 * j + 2)]
    ring
  have hden_ne : (polyD_P n (j - 1)).eval₂ (Int.castRingHom ℂ) q ≠ 0 :=
    polyD_eval_ne_zero n (j - 1) h2p q hq_ne hq
  have hden_d : (1 - q ^ (3 * n - 3 * j)) * (1 - q ^ (6 * j + 3)) * (1 - q ^ (6 * j)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (one_sub_pow_ne_zero hq (by omega)) (one_sub_pow_ne_zero hq (by omega))) (one_sub_pow_ne_zero hq (by omega))
  have hqP_eq : q ^ (3 * j * j + 3 * j) = q ^ (3 * (j - 1) * (j - 1) + 3 * (j - 1)) * q ^ (6 * j) := by
    rw [← pow_add]; congr 1; zify [hj]; ring
  have h9_fac : (1 - q ^ (9 * j - 3)) * (1 - q ^ (9 * j)) * (1 - q ^ (9 * j + 3)) =
      (1 - q ^ (3 * j - 1)) * (1 - q ^ (3 * j)) * (1 - q ^ (3 * j + 1)) * (T (3 * j - 1) * T (3 * j) * T (3 * j + 1)) := by
    have ha : 9 * j - 3 = 3 * (3 * j - 1) := by omega
    have hb : 9 * j = 3 * (3 * j) := by omega
    have hc : 9 * j + 3 = 3 * (3 * j + 1) := by omega
    rw [ha, hc, hb, hT_fac (3 * j - 1), hT_fac (3 * j), hT_fac (3 * j + 1)]; ring
  rw [div_eq_div_iff _ hden_d]
  · have h3j_ne := one_sub_pow_ne_zero hq (by omega : 1 ≤ 3 * j)
    apply mul_left_cancel₀ h3j_ne
    calc (1 - q ^ (3 * j)) * (q ^ (3 * j * j + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), T k) *
            ((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) q *
            (∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - q ^ (3 * k))) *
            ((1 - q ^ (3 * n - 3 * j)) * (1 - q ^ (6 * j + 3)) * (1 - q ^ (6 * j))))
        = q ^ (3 * j * j + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), T k) *
            (((qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) q * ((1 - q ^ (3 * j)) * (1 - q ^ (6 * j)) * (1 - q ^ (6 * j + 3)))) *
            ((∏ k ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - q ^ (3 * k))) * (1 - q ^ (3 * n - 3 * j))) := by ring
      _ = q ^ (3 * j * j + 3 * j) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), T k) *
            (((qBinom (3 * (j - 1) + 1) (j - 1)).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) q *
              ((1 - q ^ (3 * j - 1)) * (1 - q ^ (3 * j)) * (1 - q ^ (3 * j + 1)) * (T (3 * j - 1) * T (3 * j) * T (3 * j + 1)))) *
            (((1 - q ^ (n - 3 * j)) * T (n - 3 * j) * ((1 - q ^ (n - 3 * j + 1)) * T (n - 3 * j + 1)) * ((1 - q ^ (n - 3 * j + 2)) * T (n - 3 * j + 2))) *
              ∏ k ∈ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1), (1 - q ^ (3 * k))) := by
            rw [hqB_step, h9_fac, hP_up]
      _ = (1 - q ^ (3 * j)) * ((q ^ (3 * (j - 1) * (j - 1) + 3 * (j - 1)) *
            ((T (3 * j - 1) * T (3 * j) * T (3 * j + 1)) * (∏ k ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), T k) *
              (T (n - 3 * j) * T (n - 3 * j + 1) * T (n - 3 * j + 2))) *
            ((qBinom (3 * (j - 1) + 1) (j - 1)).comp (Polynomial.X ^ 3)).eval₂ (Int.castRingHom ℂ) q *
            (∏ k ∈ Finset.Icc (n - 3 * (j - 1)) (n - (j - 1) - 1), (1 - q ^ (3 * k)))) *
            (q ^ (6 * j) * (1 - q ^ (n - 3 * j)) * (1 - q ^ (n - 3 * j + 1)) * (1 - q ^ (n - 3 * j + 2)) *
              (1 - q ^ (3 * j - 1)) * (1 - q ^ (3 * j + 1)))) := by rw [hqP_eq]; ring
      _ = _ := by rw [← hP_mid]; ring
  · rw [show q ^ (3 * (j - 1) * (j - 1) + 3 * (j - 1)) * _ * _ * _ = (polyD_P n (j - 1)).eval₂ (Int.castRingHom ℂ) q by
      rw [polyD_P, if_pos h1p, if_pos h2p]; simp [T, Polynomial.eval₂_finsetProd]]
    exact hden_ne
private lemma p_mono_Ici {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0)
    (hpos : ∀ t, 0 < t → 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have h := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd t).deriv]; exact hpos t (by simpa [interior_Ici] using ht))
  simpa [hf0] using h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
private lemma p_anti_Ici {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0)
    (hneg : ∀ t, 0 < t → f' t ≤ 0) {x : ℝ} (hx : 0 ≤ x) : f x ≤ 0 := by
  have h := antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by rw [(hd t).deriv]; exact hneg t (by simpa [interior_Ici] using ht))
  simpa [hf0] using h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
private lemma p_sin_le_t1 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  linarith [p_anti_Ici (f := fun s => sin s - s) (f' := fun t => cos t - 1) (fun t => (hasDerivAt_sin t).sub (hasDerivAt_id t)) (by simp) (fun t _ => by linarith [cos_le_one t]) hx]
private lemma p_cos_ge_t2 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ cos x := by
  linarith [p_mono_Ici (f := fun s => cos s - (1 - s ^ 2 / 2)) (f' := fun t => t - sin t) (fun t => ((hasDerivAt_cos t).sub ((hasDerivAt_const t 1).sub ((hasDerivAt_pow (𝕜 := ℝ) 2 t).div_const 2))).congr_deriv (by ring)) (by simp) (fun t ht => by linarith [p_sin_le_t1 ht.le]) hx]
private lemma p_sin_ge_t3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  linarith [p_mono_Ici (f := fun s => sin s - (s - s ^ 3 / 6)) (f' := fun t => cos t - (1 - t ^ 2 / 2)) (fun t => ((hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow (𝕜 := ℝ) 3 t).div_const 6))).congr_deriv (by ring)) (by simp) (fun t ht => by linarith [p_cos_ge_t2 ht.le]) hx]
private lemma p_cos_le_t4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  linarith [p_anti_Ici (f := fun s => cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24)) (f' := fun t => (t - t ^ 3 / 6) - sin t) (fun t => ((hasDerivAt_cos t).sub (((hasDerivAt_const t 1).sub ((hasDerivAt_pow (𝕜 := ℝ) 2 t).div_const 2)).add ((hasDerivAt_pow (𝕜 := ℝ) 4 t).div_const 24))).congr_deriv (by ring)) (by simp) (fun t ht => by linarith [p_sin_ge_t3 ht.le]) hx]
private lemma p_sin_le_t5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  linarith [p_anti_Ici (f := fun s => sin s - (s - s ^ 3 / 6 + s ^ 5 / 120)) (f' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)) (fun t => ((hasDerivAt_sin t).sub (((hasDerivAt_id t).sub ((hasDerivAt_pow (𝕜 := ℝ) 3 t).div_const 6)).add ((hasDerivAt_pow (𝕜 := ℝ) 5 t).div_const 120))).congr_deriv (by ring)) (by simp) (fun t ht => by linarith [p_cos_le_t4 ht.le]) hx]
private lemma p_cos_ge_t6 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  linarith [p_mono_Ici (f := fun s => cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - sin t) (fun t => ((hasDerivAt_cos t).sub ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow (𝕜 := ℝ) 2 t).div_const 2)).add ((hasDerivAt_pow (𝕜 := ℝ) 4 t).div_const 24)).sub ((hasDerivAt_pow (𝕜 := ℝ) 6 t).div_const 720))).congr_deriv (by ring)) (by simp) (fun t ht => by linarith [p_sin_le_t5 ht.le]) hx]
private lemma p_sin_ge_t7 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  linarith [p_mono_Ici (f := fun s => sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) (f' := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (fun t => ((hasDerivAt_sin t).sub ((((hasDerivAt_id t).sub ((hasDerivAt_pow (𝕜 := ℝ) 3 t).div_const 6)).add ((hasDerivAt_pow (𝕜 := ℝ) 5 t).div_const 120)).sub ((hasDerivAt_pow (𝕜 := ℝ) 7 t).div_const 5040))).congr_deriv (by ring)) (by simp) (fun t ht => by linarith [p_cos_ge_t6 ht.le]) hx]
private lemma leIneqSmallJPeak_hK_bd {n k : ℕ} (hn : 7000 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {r θ : ℝ} (hr0 : r0 n < r) (hr1 : r < 1) (hθ : |θ| < theta0 n r)
    (hθ0_ub : theta0 n r / 2 ≤ max (-log r / 2) (1 / (3 * (n : ℝ)))) :
    let q : ℂ := (r : ℂ) * Complex.exp (θ * I)
    ‖(1 - q ^ (k - 1)) * (1 - q ^ (k + 1)) / (1 + q ^ k + q ^ (2 * k))‖ ≤ 1.0055 := by
  intro q
  have hrp : 0 < r := lt_trans (r0_pos n) hr0
  have hq_norm : ‖q‖ = r := by simp [q, abs_of_pos hrp]
  have hci := leComplexIneq (pow_nonneg hrp.le k) (pow_le_one₀ hrp.le hr1.le) (q_region_le_tmax hk1 hkn hrp hr1.le hθ.le)
  have hqk : q ^ k = ((r ^ k : ℝ) : ℂ) * Complex.exp (((k : ℝ) * θ : ℝ) * I) := by
    dsimp [q]; rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
  rw [← hqk] at hci
  have hsq_eq : (1 - q ^ (k - 1)) * (1 - q ^ (k + 1)) = (1 - q ^ k) ^ 2 - q ^ (k - 1) * (1 - q) ^ 2 := by
    have h1 : q ^ k = q ^ (k - 1) * q := by rw [← pow_succ, show k - 1 + 1 = k by omega]
    have h2 : q ^ (k + 1) = q ^ (k - 1) * q ^ 2 := by rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
    rw [h1, h2]; ring
  rw [hsq_eq, sub_div]
  have hmax : 2 * max (-log r / 2) (1 / (3 * (n : ℝ))) = max (-log r) (2 / (3 * (n : ℝ))) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; congr 1 <;> ring
  have hth1 : |θ| ≤ max (-log r) (2 / (3 * (n : ℝ))) := by linarith [hθ.le, hθ0_ub, hmax]
  have hn7 : (7000 : ℝ) < n := by exact_mod_cast hn
  have h1q : ‖1 - q‖ ^ 2 ≤ 2 * alpha / n := by
    have hns : ‖1 - q‖ ^ 2 ≤ (1 - r) ^ 2 + θ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hr_re : (1 - q).re = 1 - r * cos θ := by simp [q, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hi_im : (1 - q).im = -(r * sin θ) := by simp [q, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hr_re, hi_im]
      have hsc := sin_sq_add_cos_sq θ
      have hcos : 1 - cos θ ≤ θ ^ 2 / 2 := by
        have ht6 := p_cos_ge_t6 (abs_nonneg θ); rw [cos_abs] at ht6
        have hlr : -log r ≤ 0.02 := by
          have := lt_of_le_of_lt (r0_mono (by norm_num) hn.le) hr0
          have h1 := log_le_log (by norm_num) (by linarith [r0_7000_bounds.1] : (0.987 : ℝ) ≤ r)
          have h2 := log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 0.987))
          rw [log_inv] at h2; linarith
        have hth02 : |θ| ≤ 0.02 := le_trans hth1 (max_le hlr (by rw [div_le_iff₀ (by positivity)]; linarith))
        have hsq1 : θ ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg θ) hth02 2; rw [sq_abs] at this; linarith
        have hth4 : θ ^ 4 ≤ θ ^ 2 := by nlinarith [sq_nonneg θ]
        have hth6 : 0 ≤ θ ^ 6 := by positivity
        rw [show |θ| ^ 2 = θ ^ 2 from sq_abs θ, show |θ| ^ 4 = θ ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
          show |θ| ^ 6 = θ ^ 6 by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]] at ht6
        have h46 : θ ^ 6 / 720 ≤ θ ^ 4 / 24 := by
          have : θ ^ 6 = θ ^ 4 * θ ^ 2 := by ring
          nlinarith [pow_nonneg (sq_nonneg θ) 2]
        linarith
      have : (1 - r * cos θ) ^ 2 + (-(r * sin θ)) ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - cos θ) := by nlinarith
      nlinarith
    have hlr_ub : -log r ≤ √(alpha / n) := by
      have : log (r0 n) < log r := log_lt_log (r0_pos n) hr0
      dsimp [r0] at this; rw [log_exp] at this; linarith
    have h1r_ub : 1 - r ≤ √(alpha / n) := by linarith [log_le_sub_one_of_pos hrp]
    have hth_ub : θ ^ 2 ≤ alpha / n := by
      have h2n : 2 / (3 * (n : ℝ)) ≤ √(alpha / n) := by
        have hsq : (2 / (3 * (n : ℝ))) ^ 2 ≤ alpha / n := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [alpha_gt]
        nlinarith [sq_sqrt (div_nonneg alpha_pos.le (Nat.cast_nonneg n)), sqrt_nonneg (alpha / n)]
      have hsq := pow_le_pow_left₀ (abs_nonneg θ) (le_trans hth1 (max_le hlr_ub h2n)) 2
      rwa [sq_abs, sq_sqrt (div_nonneg alpha_pos.le (Nat.cast_nonneg n))] at hsq
    have h1r_sq : (1 - r) ^ 2 ≤ alpha / n := by
      have hsq := pow_le_pow_left₀ (by linarith) h1r_ub 2
      rwa [sq_sqrt (div_nonneg alpha_pos.le (Nat.cast_nonneg n))] at hsq
    rw [show 2 * alpha / n = alpha / n + alpha / n by ring]; linarith
  have h1q_num : ‖1 - q‖ ^ 2 < 0.0004 := by
    have : 2 * alpha / n < 2 * 1.15471 / 7000 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [alpha_lt]
    linarith
  calc ‖(1 - q ^ k) ^ 2 / (1 + q ^ k + q ^ (2 * k)) - q ^ (k - 1) * (1 - q) ^ 2 / (1 + q ^ k + q ^ (2 * k))‖
      ≤ ‖(1 - q ^ k) ^ 2 / (1 + q ^ k + q ^ (2 * k))‖ + ‖q ^ (k - 1) * (1 - q) ^ 2 / (1 + q ^ k + q ^ (2 * k))‖ := norm_sub_le _ _
    _ = ‖(1 - q ^ k) ^ 2 / (1 + q ^ k + q ^ (2 * k))‖ + ‖q ^ (k - 1)‖ * ‖1 - q‖ ^ 2 * ‖(1 : ℂ) / (1 + q ^ k + q ^ (2 * k))‖ := by
        simp only [norm_div, norm_mul, norm_pow, norm_one]; ring
    _ ≤ 1.005 + 1 * 0.0004 * 1.002 := by
        have hqkm : ‖q ^ (k - 1)‖ ≤ 1 := by rw [norm_pow, hq_norm]; exact pow_le_one₀ hrp.le hr1.le
        have h21 : ‖(1 : ℂ) / (1 + q ^ k + q ^ (2 * k))‖ ≤ 1.002 := by
          simpa [← pow_mul, mul_comm] using hci.2.1.le
        have h221 : ‖(1 - q ^ k) ^ 2 / (1 + q ^ k + q ^ (2 * k))‖ ≤ 1.005 := by
          simpa [← pow_mul, mul_comm] using hci.2.2.1.le
        have hm1 := mul_le_mul hqkm h1q_num.le (sq_nonneg _) (by norm_num)
        have hm2 := mul_le_mul hm1 h21 (norm_nonneg _) (by norm_num)
        linarith
    _ ≤ 1.0055 := by norm_num
private lemma sum_tail_le (α : ℝ) (w : ℕ → ℝ) (B : ℝ) (hα0 : 0 ≤ α) (hα4 : α < 4)
    (hB0 : 0 ≤ B) (hw0 : ∀ j, 0 ≤ w j) (hwB : ∀ j, 5 ≤ j → w j ≤ B) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, (α / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * w j ≤
    (∑ j ∈ Finset.Icc 1 4, (α / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * w j) +
    α ^ 5 * B * ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (4 / (4 - α)) := by
  have hrat_c : ∀ j : ℕ, (Nat.choose (3 * (j + 1) + 1) (j + 1) : ℝ) / 27 ^ (j + 1) ≤
      (1 / 4 : ℝ) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) := fun j => by
    have hc_pos : 0 < (Nat.choose (3 * j + 1) j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j ≤ 3 * j + 1)
    have hq : (Nat.choose (3 * (j + 1) + 1) (j + 1) : ℝ) =
        ((3 * j + 4 : ℝ) * (3 * j + 2) * 3 / (2 * (j + 1) * (2 * j + 3))) * (Nat.choose (3 * j + 1) j : ℝ) := by
      rw [← choose_3j1_step_p j]; field_simp [hc_pos.ne']
    rw [hq, pow_succ]
    have hbd : (3 * j + 4 : ℝ) * (3 * j + 2) * 3 / (2 * (j + 1) * (2 * j + 3)) / 27 ≤ 1 / 4 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; nlinarith
    calc _ = ((3 * j + 4 : ℝ) * (3 * j + 2) * 3 / (2 * (j + 1) * (2 * j + 3)) / 27) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) := by ring
      _ ≤ (1 / 4) * ((Nat.choose (3 * j + 1) j : ℝ) / 27 ^ j) := mul_le_mul_of_nonneg_right hbd (by positivity)
  have htail_c : ∀ j : ℕ, (Nat.choose (3 * (j + 5) + 1) (j + 5) : ℝ) / 27 ^ (j + 5) ≤
      ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ j := fun j => by
    induction j with
    | zero => simp
    | succ k ih =>
      calc _ ≤ (1 / 4 : ℝ) * ((Nat.choose (3 * (k + 5) + 1) (k + 5) : ℝ) / 27 ^ (k + 5)) := by
            rw [show k + 1 + 5 = (k + 5) + 1 by omega]; exact hrat_c (k + 5)
        _ ≤ (1 / 4) * (((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 4 ∪ (Finset.range (M + 1)).image (· + 5) := fun j hj => by
    by_cases h5 : j < 5
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j - 5, Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega), by omega⟩)
  have hdisj : Disjoint (Finset.Icc 1 4) ((Finset.range (M + 1)).image (· + 5)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => by
      have hx1 := (Finset.mem_Icc.mp h1).2
      rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩; omega
  have hstep1 : ∑ j ∈ Finset.Icc 1 M, (α / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * w j ≤
      (∑ j ∈ Finset.Icc 1 4, (α / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * w j) +
      ∑ k ∈ Finset.range (M + 1), (α / 27 : ℝ) ^ (k + 5) * (Nat.choose (3 * (k + 5) + 1) (k + 5) : ℝ) * w (k + 5) := by
    calc _ ≤ ∑ j ∈ Finset.Icc 1 4 ∪ (Finset.range (M + 1)).image (· + 5), (α / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * w j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (by positivity) (hw0 _)
      _ = _ := by rw [Finset.sum_union hdisj, Finset.sum_image fun _ _ _ _ h => by omega]
  have hstep2 : ∑ k ∈ Finset.range (M + 1), (α / 27 : ℝ) ^ (k + 5) * (Nat.choose (3 * (k + 5) + 1) (k + 5) : ℝ) * w (k + 5) ≤
      ∑ k ∈ Finset.range (M + 1), (α ^ 5 * B * ((Nat.choose 16 5 : ℝ) / 27 ^ 5)) * (α / 4 : ℝ) ^ k :=
    Finset.sum_le_sum fun k _ => by
      have hc := htail_c k; have hwk := hwB (k + 5) (by omega)
      calc _ = α ^ (k + 5) * ((Nat.choose (3 * (k + 5) + 1) (k + 5) : ℝ) / 27 ^ (k + 5)) * w (k + 5) := by rw [div_pow]; ring
        _ ≤ α ^ (k + 5) * (((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (1 / 4 : ℝ) ^ k) * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hwk (hw0 _) (by positivity)
        _ = _ := by rw [pow_add, div_pow, div_pow, one_pow]; ring
  have hstep3 : ∑ k ∈ Finset.range (M + 1), (α ^ 5 * B * ((Nat.choose 16 5 : ℝ) / 27 ^ 5)) * (α / 4 : ℝ) ^ k ≤
      α ^ 5 * B * ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (4 / (4 - α)) := by
    rw [← Finset.mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [geom_sum_eq (by linarith : α / 4 ≠ 1),
      show ((α / 4) ^ (M + 1) - 1) / (α / 4 - 1) = (1 - (α / 4) ^ (M + 1)) / (1 - α / 4) by
        rw [← neg_div_neg_eq]; congr 1 <;> ring]
    have h1 : 0 ≤ (α / 4 : ℝ) ^ (M + 1) := by positivity
    have h2 : (1 - (α / 4 : ℝ) ^ (M + 1)) / (1 - α / 4) ≤ 1 / (1 - α / 4) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith [show (1 : ℝ) / (1 - α / 4) = 4 / (4 - α) by field_simp [(by linarith : 4 - α ≠ 0)]]
  linarith
set_option maxHeartbeats 400000 in
private lemma leIneqSmallJPeak_sums {n : ℕ} (hn : 7000 < n) {r θ : ℝ} (hr0 : r0 n < r) (hr1 : r < 1)
    (hθ : |θ| < theta0 n r) :
    let q : ℂ := (r : ℂ) * Complex.exp (θ * I)
    (∑ j ∈ Finset.Icc 1 (j0 n), ‖(polyD_P n j).eval₂ (Int.castRingHom ℂ) q / (polyD_P n 0).eval₂ (Int.castRingHom ℂ) q‖ < 0.18611) ∧
    (∑ j ∈ Finset.Icc 1 (j0 n), ‖(polyE_P n j).eval₂ (Int.castRingHom ℂ) q / (polyE_P n 0).eval₂ (Int.castRingHom ℂ) q‖ < 0.0432) ∧
    (∑ j ∈ Finset.Icc 1 (j0 n), ‖(polyF_P n j).eval₂ (Int.castRingHom ℂ) q / (polyF_P n 0).eval₂ (Int.castRingHom ℂ) q‖ < 0.0422) := by
  intro q
  have hrp : 0 < r := lt_trans (r0_pos n) hr0
  have hq_norm : ‖q‖ = r := by simp [q, abs_of_pos hrp]
  have hq_lt1 : ‖q‖ < 1 := by linarith
  have hq_ne : q ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hrp.ne') (Complex.exp_ne_zero _)
  have hj0_ub : 6 * j0 n + 2 ≤ n := by
    have hpow : 2 ^ j0 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have h1 : ∀ k : ℕ, 12 ≤ k → 6 * k + 2 ≤ 2 ^ k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => have hpw : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
                        omega
    by_cases h12 : 12 ≤ j0 n
    · exact le_trans (h1 _ h12) hpow
    · omega
  have hj0_rat : ((j0 n : ℝ) + 1) / n < 1 / 500 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hpow : 2 ^ j0 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hnat : 500 * (j0 n + 1) < n := by
      have h1 : ∀ k : ℕ, 13 ≤ k → 500 * (k + 1) < 2 ^ k := fun k hk => by
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih => have hpw : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
                          omega
      by_cases h13 : 13 ≤ j0 n
      · exact lt_of_lt_of_le (h1 _ h13) hpow
      · omega
    have hreal : ((500 * (j0 n + 1) : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hnat
    push_cast at hreal; linarith
  have he_lb : (1 / 2 : ℝ) < 1 - exp (-1 : ℝ) := by
    have : exp (-1 : ℝ) < 1 / 2 := by
      rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]; norm_num
      linarith [Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3,
        (by norm_num [Finset.sum_range_succ, Nat.factorial] : (2 : ℝ) < ∑ m ∈ Finset.range 3, (1 : ℝ) ^ m / m.factorial)]
    linarith
  have hθ0_ub : theta0 n r / 2 ≤ max (-log r / 2) (1 / (3 * (n : ℝ))) := by
    set u : ℝ := -log r / 2
    have hu_pos : 0 < u := by dsimp [u]; linarith [log_neg hrp hr1]
    dsimp [theta0]; rw [if_pos hr1]
    have he1 : r = exp (-2 * u) := by dsimp [u]; rw [show -2 * (-log r / 2) = log r by ring, exp_log hrp]
    have h1e : 1 - exp (-2 * u) ≤ 2 * u := by linarith [add_one_le_exp (-2 * u)]
    by_cases huc : 1 / (2 * (n : ℝ)) < u
    · refine le_trans ?_ (le_max_left _ _)
      rw [he1, ← exp_nat_mul, show (n : ℝ) * (-2 * u) = -2 * n * u by ring]
      have hden : (1 - exp (-1 : ℝ)) ≤ 1 - exp (-2 * n * u) := by
        have : 2 * (n : ℝ) * u > 1 := by have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp huc; linarith
        linarith [exp_le_exp.mpr (by linarith : -2 * n * u ≤ -1)]
      have h2 := div_le_div₀ (by linarith) h1e (by norm_num : (0 : ℝ) < 3 * (1 / 2)) (by linarith : 3 * (1 / 2) ≤ 3 * (1 - exp (-2 * n * u)))
      have h3 : 2 * u / (3 * (1 / 2)) = 4 * u / 3 := by ring
      linarith [h2, h3]
    · push Not at huc
      refine le_trans ?_ (le_max_right _ _)
      have hconc : (1 - exp (-1 : ℝ)) * (2 * n * u) ≤ 1 - exp (-2 * n * u) := by
        set t : ℝ := 2 * n * u
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := by have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp huc; linarith
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ)) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, exp_zero] at hconv
        change exp (-(2 * (n : ℝ) * u)) ≤ 1 - t + t * exp (-1) at hconv
        rw [show -(2 * (n : ℝ) * u) = -2 * (n : ℝ) * u by ring] at hconv
        dsimp only [t] at hconv; linarith
      have h1 : (1 - r) / (1 - r ^ n) ≤ (2 * u) / ((1 - exp (-1 : ℝ)) * (2 * n * u)) := by
        rw [he1, ← exp_nat_mul, show (n : ℝ) * (-2 * u) = -2 * n * u by ring]
        exact div_le_div₀ (by linarith) h1e (by positivity) hconc
      have h1u : (1 - r) / (1 - r ^ n) ≤ 1 / ((n : ℝ) * (1 - exp (-1 : ℝ))) := by
        refine le_trans h1 (le_of_eq ?_); field_simp [hu_pos.ne', (by positivity : (n : ℝ) ≠ 0)]
      have h1n : (1 - r) / (1 - r ^ n) ≤ 2 / (n : ℝ) :=
        le_trans h1u (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
      rw [show (1 - r) / (3 * (1 - r ^ n)) / 2 = (1 / 6) * ((1 - r) / (1 - r ^ n)) by field_simp; ring]
      linarith [h1n, show (1 / 6 : ℝ) * (2 / (n : ℝ)) = 1 / (3 * n) by ring]
  have hsinh_q : ∀ (a b : ℕ), 1 ≤ a → a ≤ b → b ≤ 6 * n →
      r ^ (((b - a : ℕ) : ℝ) / 2) * ‖(1 - q ^ a) / (1 - q ^ b)‖ ≤ sin ((a : ℝ) / (3 * n)) / sin ((b : ℝ) / (3 * n)) := fun a b ha hab hbn => by
    have hq_exp : q = Complex.exp (2 * (((log r / 2 : ℝ) : ℂ) + I * ((θ / 2 : ℝ) : ℂ))) := by
      dsimp [q]; rw [show 2 * (((log r / 2 : ℝ) : ℂ) + I * ((θ / 2 : ℝ) : ℂ)) = ((log r : ℝ) : ℂ) + (θ : ℂ) * I by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, exp_log hrp]
    set z : ℂ := ((log r / 2 : ℝ) : ℂ) + I * ((θ / 2 : ℝ) : ℂ)
    have hz_ne : z ≠ 0 := by
      intro h0
      have hre : log r / 2 = 0 := by simpa [z] using congrArg Complex.re h0
      exact (log_neg hrp hr1).ne (by linarith)
    have hdom : z.im ^ 2 ≤ z.re ^ 2 + (1 / (3 * (n : ℝ))) ^ 2 := by
      have hre : z.re = log r / 2 := by simp [z]
      have him : z.im = θ / 2 := by simp [z]
      rw [hre, him]
      have hθ_bd : |θ / 2| ≤ max (-log r / 2) (1 / (3 * (n : ℝ))) :=
        le_trans (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) hθ0_ub
      have hsq : (θ / 2) ^ 2 ≤ (max (-log r / 2) (1 / (3 * (n : ℝ)))) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hθ_bd 2
      rcases max_choice (-log r / 2) (1 / (3 * (n : ℝ))) with hm | hm <;> rw [hm] at hsq <;> nlinarith
    have hcb : (1 / (3 * (n : ℝ))) < π / (b : ℝ) := by
      have hbp : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      rw [div_lt_div_iff₀ (by positivity) hbp]
      have : (b : ℝ) ≤ 6 * n := by exact_mod_cast hbn
      nlinarith [pi_gt_three]
    have hs := leIneqSinh (a := (a : ℝ)) (b := (b : ℝ)) (c := 1 / (3 * (n : ℝ))) (by positivity) (by exact_mod_cast hab) (by positivity) hcb hz_ne hdom
    have hnorm_eq : ‖Complex.sinh ((a : ℝ) * z) / Complex.sinh ((b : ℝ) * z)‖ =
        r ^ (((b - a : ℕ) : ℝ) / 2) * ‖(1 - q ^ a) / (1 - q ^ b)‖ := by
      have h1 : ∀ m : ℕ, 1 - q ^ m = -2 * Complex.exp ((m : ℂ) * z) * Complex.sinh ((m : ℂ) * z) := fun m => by
        rw [Complex.sinh, show q ^ m = Complex.exp (2 * ((m : ℂ) * z)) by rw [hq_exp, ← Complex.exp_nat_mul]; congr 1; ring]
        rw [mul_div_assoc', show -2 * Complex.exp ((m : ℂ) * z) * (Complex.exp ((m : ℂ) * z) - Complex.exp (-((m : ℂ) * z))) / 2 =
          -(Complex.exp ((m : ℂ) * z) * Complex.exp ((m : ℂ) * z) - Complex.exp ((m : ℂ) * z) * Complex.exp (-((m : ℂ) * z))) by ring,
          ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, two_mul]; ring
      have hn1 : ∀ m : ℕ, ‖1 - q ^ m‖ = 2 * r ^ ((m : ℝ) / 2) * ‖Complex.sinh ((m : ℝ) * z)‖ := fun m => by
        rw [h1 m, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_exp]
        have : ((m : ℂ) * z).re = log r * ((m : ℝ) / 2) := by simp [z]; ring
        rw [this, ← rpow_def_of_pos hrp]; push_cast; rfl
      rw [norm_div, norm_div, hn1 a, hn1 b]
      have hba : r ^ (((b - a : ℕ) : ℝ) / 2) * r ^ ((a : ℝ) / 2) = r ^ ((b : ℝ) / 2) := by
        rw [← rpow_add hrp, Nat.cast_sub hab]; congr 1; ring
      have hrb : 0 < r ^ ((b : ℝ) / 2) := rpow_pos_of_pos hrp _
      rw [show r ^ (((b - a : ℕ) : ℝ) / 2) * (2 * r ^ ((a : ℝ) / 2) * ‖Complex.sinh ((a : ℝ) * z)‖ /
          (2 * r ^ ((b : ℝ) / 2) * ‖Complex.sinh ((b : ℝ) * z)‖)) =
          (2 * (r ^ (((b - a : ℕ) : ℝ) / 2) * r ^ ((a : ℝ) / 2)) * ‖Complex.sinh ((a : ℝ) * z)‖) /
          (2 * r ^ ((b : ℝ) / 2) * ‖Complex.sinh ((b : ℝ) * z)‖) by ring, hba]
      by_cases hsh : ‖Complex.sinh ((b : ℝ) * z)‖ = 0
      · rw [hsh, mul_zero, div_zero, div_zero]
      · field_simp [hrb.ne', hsh]
    rw [hnorm_eq] at hs; simpa [div_eq_mul_inv] using hs
  have hx_sin : ∀ x : ℝ, 0 < x → x ≤ 1 / 200 → x / sin x ≤ 1.00001 := fun x hx0 hx1 => by
    have hsin : x - x ^ 3 / 6 ≤ sin x := by
      have := p_sin_ge_t7 hx0.le
      have : x ^ 7 / 5040 ≤ x ^ 5 / 120 := by
        have h2 : x ^ 2 ≤ 1 := by nlinarith
        have h5 : 0 ≤ x ^ 5 := by positivity
        nlinarith
      linarith
    have hsin_pos : 0 < x - x ^ 3 / 6 := by
      have hx2 : x ^ 2 < 6 := by nlinarith
      nlinarith
    rw [div_le_iff₀ (lt_of_lt_of_le hsin_pos hsin)]
    have h2 : x ^ 2 ≤ 1 / 40000 := by nlinarith
    nlinarith
  have hsin_ub : ∀ x : ℝ, 0 ≤ x → sin x ≤ x := fun x hx => sin_le hx
  have hD_step : ∀ j : ℕ, 1 ≤ j → j ≤ j0 n →
      ‖(polyD_P n j).eval₂ (Int.castRingHom ℂ) q / (polyD_P n (j - 1)).eval₂ (Int.castRingHom ℂ) q‖ ≤
      1.0056 * ((3 * j + 1 : ℝ) * (3 * j - 1) / (18 * j * (2 * j + 1))) := fun j hj1 hjj0 => by
    have h6j : 6 * j + 2 ≤ n := le_trans (by omega) hj0_ub
    rw [polyD_step_eq n j hj1 h6j q hq_ne hq_lt1]
    set k : ℕ := n - 3 * j + 1
    have hk1 : 1 ≤ k := by omega
    have hkn : k ≤ n := by omega
    have hfac_id : (1 - q ^ (n - 3 * j)) * (1 - q ^ (n - 3 * j + 1)) * (1 - q ^ (n - 3 * j + 2)) =
        ((1 - q ^ (k - 1)) * (1 - q ^ (k + 1)) / (1 + q ^ k + q ^ (2 * k))) * (1 - q ^ (3 * k)) := by
      have hTne : 1 + q ^ k + q ^ (2 * k) ≠ 0 := by
        have := q_tri_ne_zero (q := q ^ k) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_lt1 (by omega))
        simpa [← pow_mul, mul_comm] using this
      rw [show n - 3 * j + 2 = k + 1 by omega, show n - 3 * j + 1 = k by omega, show n - 3 * j = k - 1 by omega]
      rw [div_mul_eq_mul_div, eq_div_iff hTne,
        show 3 * k = k * 3 by ring, show 2 * k = k * 2 by ring, pow_mul, pow_mul]; ring
    have hK_bd := leIneqSmallJPeak_hK_bd hn hk1 hkn hr0 hr1 hθ hθ0_ub
    have hA_bd : r ^ (((3 * n - 3 * j - 3 * k : ℕ) : ℝ) / 2) * ‖(1 - q ^ (3 * k)) / (1 - q ^ (3 * n - 3 * j))‖ ≤ 1 := by
      have hs := hsinh_q (3 * k) (3 * n - 3 * j) (by omega) (by omega) (by omega)
      refine le_trans hs ?_
      have harg_le : ((3 * n - 3 * j : ℕ) : ℝ) / (3 * n) ≤ π / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ((3 * n - 3 * j : ℕ) : ℝ) ≤ (3 * n : ℝ) := by exact_mod_cast Nat.sub_le (3 * n) (3 * j)
        nlinarith [pi_gt_three]
      have hle : ((3 * k : ℕ) : ℝ) / (3 * n) ≤ ((3 * n - 3 * j : ℕ) : ℝ) / (3 * n) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 3 * k ≤ 3 * n - 3 * j)) (by positivity)
      have hsin_pos : 0 < sin (((3 * n - 3 * j : ℕ) : ℝ) / (3 * n)) :=
        sin_pos_of_pos_of_lt_pi (div_pos (by exact_mod_cast (by omega : 0 < 3 * n - 3 * j)) (by positivity)) (by linarith only [harg_le, pi_pos])
      exact (div_le_one hsin_pos).mpr (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos, hle, harg_le, show 0 ≤ ((3 * k : ℕ) : ℝ) / (3 * n) by positivity]) harg_le hle)
    have hB_bd : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ 6 * j + 3 →
        r ^ (((b - a : ℕ) : ℝ) / 2) * ‖(1 - q ^ a) / (1 - q ^ b)‖ ≤ 1.00001 * (a : ℝ) / b := fun a b ha hab hbb => by
      have h63 : b ≤ 6 * n := by omega
      have hs := hsinh_q a b ha hab h63
      have hbc : (b : ℝ) / (3 * n) ≤ 1 / 200 := by
        have h1 : (b : ℝ) ≤ 6 * (j0 n + 1) := by exact_mod_cast (by omega : b ≤ 6 * (j0 n + 1))
        calc (b : ℝ) / (3 * n) ≤ (6 * ((j0 n : ℝ) + 1)) / (3 * n) := div_le_div_of_nonneg_right h1 (by positivity)
          _ = 2 * (((j0 n : ℝ) + 1) / n) := by ring
          _ ≤ 2 * (1 / 500) := by linarith [hj0_rat]
          _ ≤ 1 / 200 := by norm_num
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have hn_pos : (0 : ℝ) < n := by positivity
      have hsinb_pos : 0 < sin ((b : ℝ) / (3 * n)) := sin_pos_of_pos_of_lt_pi (div_pos hb_pos (by positivity)) (by linarith [pi_gt_three])
      calc _ ≤ sin ((a : ℝ) / (3 * n)) / sin ((b : ℝ) / (3 * n)) := hs
        _ ≤ ((a : ℝ) / (3 * n)) / sin ((b : ℝ) / (3 * n)) := div_le_div_of_nonneg_right (hsin_ub _ (by positivity)) hsinb_pos.le
        _ = ((a : ℝ) / b) * (((b : ℝ) / (3 * n)) / sin ((b : ℝ) / (3 * n))) := by field_simp [hb_pos.ne', hn_pos.ne', hsinb_pos.ne']
        _ ≤ ((a : ℝ) / b) * 1.00001 := mul_le_mul_of_nonneg_left (hx_sin _ (div_pos hb_pos (by positivity)) hbc) (by positivity)
        _ = _ := by ring
    have hB1 := hB_bd (3 * j - 1) (6 * j) (by omega) (by omega) (by omega)
    have hB2 := hB_bd (3 * j + 1) (6 * j + 3) (by omega) (by omega) (by omega)
    have hrpow_id : r ^ (6 * j) = r ^ (((3 * n - 3 * j - 3 * k : ℕ) : ℝ) / 2) *
        r ^ (((6 * j - (3 * j - 1) : ℕ) : ℝ) / 2) * r ^ (((6 * j + 3 - (3 * j + 1) : ℕ) : ℝ) / 2) := by
      rw [← rpow_add hrp, ← rpow_add hrp, ← rpow_natCast]
      congr 1
      have hnat_eq : (3 * n - 3 * j - 3 * k) + (6 * j - (3 * j - 1)) + (6 * j + 3 - (3 * j + 1)) = 12 * j := by omega
      have hr_eq : ((3 * n - 3 * j - 3 * k : ℕ) : ℝ) + ((6 * j - (3 * j - 1) : ℕ) : ℝ) + ((6 * j + 3 - (3 * j + 1) : ℕ) : ℝ) = 12 * (j : ℝ) := by exact_mod_cast hnat_eq
      rw [show ((6 * j : ℕ) : ℝ) = 6 * (j : ℝ) by push_cast; rfl]; linarith
    have hrew : ‖q ^ (6 * j) * (1 - q ^ (n - 3 * j)) * (1 - q ^ (n - 3 * j + 1)) * (1 - q ^ (n - 3 * j + 2)) *
        (1 - q ^ (3 * j - 1)) * (1 - q ^ (3 * j + 1)) /
        ((1 - q ^ (3 * n - 3 * j)) * (1 - q ^ (6 * j + 3)) * (1 - q ^ (6 * j)))‖ =
        ‖(1 - q ^ (k - 1)) * (1 - q ^ (k + 1)) / (1 + q ^ k + q ^ (2 * k))‖ *
        (r ^ (((3 * n - 3 * j - 3 * k : ℕ) : ℝ) / 2) * ‖(1 - q ^ (3 * k)) / (1 - q ^ (3 * n - 3 * j))‖) *
        (r ^ (((6 * j - (3 * j - 1) : ℕ) : ℝ) / 2) * ‖(1 - q ^ (3 * j - 1)) / (1 - q ^ (6 * j))‖) *
        (r ^ (((6 * j + 3 - (3 * j + 1) : ℕ) : ℝ) / 2) * ‖(1 - q ^ (3 * j + 1)) / (1 - q ^ (6 * j + 3))‖) := by
      rw [show q ^ (6 * j) * (1 - q ^ (n - 3 * j)) * (1 - q ^ (n - 3 * j + 1)) * (1 - q ^ (n - 3 * j + 2)) =
        q ^ (6 * j) * ((1 - q ^ (n - 3 * j)) * (1 - q ^ (n - 3 * j + 1)) * (1 - q ^ (n - 3 * j + 2))) by ring, hfac_id]
      simp only [norm_div, norm_mul, norm_pow, hq_norm, hrpow_id]; ring
    rw [hrew]
    dsimp only [q] at hK_bd
    have hprod1 := mul_le_mul hK_bd hA_bd (by positivity) (by norm_num)
    have hprod2 := mul_le_mul hB1 hB2 (by positivity) (by positivity)
    have hprod3 := mul_le_mul hprod1 hprod2 (by positivity) (by norm_num)
    calc _ ≤ (1.0055 * 1) * ((1.00001 * ((3 * j - 1 : ℕ) : ℝ) / (6 * j : ℕ)) * (1.00001 * ((3 * j + 1 : ℕ) : ℝ) / (6 * j + 3 : ℕ))) := by
            simpa only [mul_assoc] using hprod3
      _ = (1.0055 * 1.00001 ^ 2) * (((3 * j + 1 : ℝ) * (3 * j - 1)) / (18 * j * (2 * j + 1))) := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ 3 * j)]
          have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
          field_simp [hj_ne, (by positivity : 2 * (j : ℝ) + 1 ≠ 0)]; ring
      _ ≤ 1.0056 * ((3 * j + 1 : ℝ) * (3 * j - 1) / (18 * j * (2 * j + 1))) := by
          have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          apply mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
  have hD_prod : ∀ j : ℕ, j ≤ j0 n →
      ‖(polyD_P n j).eval₂ (Int.castRingHom ℂ) q / (polyD_P n 0).eval₂ (Int.castRingHom ℂ) q‖ ≤
      (1.0056 / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) := fun j hj => by
    induction j with
    | zero =>
      have h0ne : (polyD_P n 0).eval₂ (Int.castRingHom ℂ) q ≠ 0 := by
        rw [polyD_P_zero n (by omega)]; simp only [Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
        exact Finset.prod_ne_zero_iff.mpr fun k hk => by
          have := q_tri_ne_zero (q := q ^ k) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_lt1 (by have := (Finset.mem_Icc.mp hk).1; omega))
          simpa [← pow_mul, mul_comm] using this
      simp [div_self h0ne]
    | succ m ih =>
      have hstep : ‖(polyD_P n (m + 1)).eval₂ (Int.castRingHom ℂ) q / (polyD_P n m).eval₂ (Int.castRingHom ℂ) q‖ ≤
          1.0056 * ((3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2) / (18 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3))) := by
        have h := hD_step (m + 1) (by omega) hj
        simp only [Nat.add_sub_cancel] at h
        push_cast at h
        convert h using 2; ring
      have hrat_eq : ((3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2) / (18 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3))) *
          ((Nat.choose (3 * m + 1) m : ℝ) / 27 ^ m) = (Nat.choose (3 * (m + 1) + 1) (m + 1) : ℝ) / 27 ^ (m + 1) := by
        have hch := choose_3j1_step_p m
        have hc_pos : 0 < (Nat.choose (3 * m + 1) m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ 3 * m + 1)
        rw [pow_succ]; field_simp [hc_pos.ne']
        have : (Nat.choose (3 * (m + 1) + 1) (m + 1) : ℝ) =
            (3 * m + 4 : ℝ) * (3 * m + 2) * 3 / (2 * (m + 1) * (2 * m + 3)) * (Nat.choose (3 * m + 1) m : ℝ) := by
          rw [← hch]; field_simp [hc_pos.ne']
        rw [this]; field_simp [(by positivity : (0 : ℝ) < (m + 1) * (2 * m + 3)).ne']; ring
      have hne : (polyD_P n m).eval₂ (Int.castRingHom ℂ) q ≠ 0 :=
        polyD_eval_ne_zero n m (le_trans (by omega) hj0_ub) q hq_ne hq_lt1
      have hsplit : (polyD_P n (m + 1)).eval₂ (Int.castRingHom ℂ) q / (polyD_P n 0).eval₂ (Int.castRingHom ℂ) q =
          ((polyD_P n (m + 1)).eval₂ (Int.castRingHom ℂ) q / (polyD_P n m).eval₂ (Int.castRingHom ℂ) q) *
          ((polyD_P n m).eval₂ (Int.castRingHom ℂ) q / (polyD_P n 0).eval₂ (Int.castRingHom ℂ) q) := by
        field_simp [hne]
      rw [hsplit, norm_mul]
      calc _ ≤ (1.0056 * ((3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2) / (18 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3)))) *
              ((1.0056 / 27 : ℝ) ^ m * (Nat.choose (3 * m + 1) m : ℝ)) := mul_le_mul hstep (ih (by omega)) (norm_nonneg _) (by positivity)
        _ = 1.0056 ^ (m + 1) * (((3 * (m : ℝ) + 4) * (3 * (m : ℝ) + 2) / (18 * ((m : ℝ) + 1) * (2 * (m : ℝ) + 3))) *
              ((Nat.choose (3 * m + 1) m : ℝ) / 27 ^ m)) := by rw [div_pow, pow_succ]; ring
        _ = _ := by rw [hrat_eq, div_pow]; ring
  have hEF_fac : ∀ j : ℕ, 1 ≤ j → j ≤ j0 n →
      ‖(1 - q) / (1 - q ^ (3 * j + 1))‖ ≤ 1.00001 * r ^ (-(3 : ℝ) * j / 2) / (3 * j + 1) := fun j hj1 hjj0 => by
    have hs := hsinh_q 1 (3 * j + 1) le_rfl (by omega) (by omega)
    have hbc : ((3 * j + 1 : ℕ) : ℝ) / (3 * n) ≤ 1 / 200 := by
      have h1 : ((3 * j + 1 : ℕ) : ℝ) ≤ 3 * (j0 n + 1) := by exact_mod_cast (by omega : 3 * j + 1 ≤ 3 * (j0 n + 1))
      calc _ ≤ (3 * ((j0 n : ℝ) + 1)) / (3 * n) := div_le_div_of_nonneg_right h1 (by positivity)
        _ = ((j0 n : ℝ) + 1) / n := by ring
        _ ≤ 1 / 500 := hj0_rat.le
        _ ≤ 1 / 200 := by norm_num
    have hsinb_pos : 0 < sin (((3 * j + 1 : ℕ) : ℝ) / (3 * n)) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_gt_three])
    have h1 : r ^ (((3 * j : ℕ) : ℝ) / 2) * ‖(1 - q) / (1 - q ^ (3 * j + 1))‖ ≤ 1.00001 / (3 * j + 1) := by
      set B : ℝ := ((3 * j + 1 : ℕ) : ℝ)
      have hBeq : B = 3 * (j : ℝ) + 1 := by dsimp [B]; push_cast; ring
      have hB_pos : 0 < B := by positivity
      have hs' : r ^ (((3 * j : ℕ) : ℝ) / 2) * ‖(1 - q) / (1 - q ^ (3 * j + 1))‖ ≤
          sin (1 / (3 * n)) / sin (B / (3 * n)) := by
        simpa [show 3 * j + 1 - 1 = 3 * j by omega, B] using hs
      have hsinb_pos' : 0 < sin (B / (3 * n)) := hsinb_pos
      have hbc' : B / (3 * n) ≤ 1 / 200 := hbc
      have hstep : (1 / (3 * (n : ℝ))) / sin (B / (3 * (n : ℝ))) = (1 / B) * ((B / (3 * (n : ℝ))) / sin (B / (3 * (n : ℝ)))) := by
        rw [← mul_div_assoc]; congr 1
        rw [div_eq_mul_inv B, ← mul_assoc, one_div_mul_cancel hB_pos.ne', one_mul, one_div]
      calc r ^ (((3 * j : ℕ) : ℝ) / 2) * ‖(1 - q) / (1 - q ^ (3 * j + 1))‖
          ≤ (1 / (3 * (n : ℝ))) / sin (B / (3 * (n : ℝ))) :=
              le_trans hs' (div_le_div_of_nonneg_right (hsin_ub _ (by positivity)) hsinb_pos'.le)
        _ = (1 / B) * ((B / (3 * (n : ℝ))) / sin (B / (3 * (n : ℝ)))) := hstep
        _ ≤ (1 / B) * 1.00001 := mul_le_mul_of_nonneg_left (hx_sin _ (by positivity) hbc') (by positivity)
        _ = 1.00001 / (3 * j + 1) := by rw [hBeq]; ring
    have hrp_eq : r ^ (-(3 : ℝ) * j / 2) = (r ^ (((3 * j : ℕ) : ℝ) / 2))⁻¹ := by
      rw [show -(3 : ℝ) * j / 2 = -(((3 * j : ℕ) : ℝ) / 2) by push_cast; ring, rpow_neg hrp.le]
    rw [hrp_eq]
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (rpow_nonneg hrp.le (((3 * j : ℕ) : ℝ) / 2)))
    rw [← mul_assoc, inv_mul_cancel₀ (rpow_pos_of_pos hrp _).ne', one_mul] at hmul
    exact le_trans hmul (le_of_eq (by ring))
  have hr32 : r ^ (-(3 : ℝ) / 2) ≤ 1.02 := by
    have hrm : (0.987238 : ℝ) ≤ r := by linarith [r0_7000_bounds.1, r0_mono (by norm_num) hn.le, hr0]
    calc r ^ (-(3 : ℝ) / 2) ≤ (0.987238 : ℝ) ^ (-(3 : ℝ) / 2) :=
          rpow_le_rpow_of_nonpos (by norm_num) hrm (by norm_num)
      _ ≤ 1.02 := by
          have hsq : ((0.987238 : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 = ((0.987238 : ℝ) ^ 3)⁻¹ := by
            rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
          have hlt : ((0.987238 : ℝ) ^ 3)⁻¹ ≤ (1.02 : ℝ) ^ 2 := by norm_num
          nlinarith [rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0.987238) (-(3 : ℝ) / 2)]
  have hEF_rel : ∀ j : ℕ, j ≤ j0 n →
      (polyE_P n j).eval₂ (Int.castRingHom ℂ) q / (polyE_P n 0).eval₂ (Int.castRingHom ℂ) q =
      ((1 - q) / (1 - q ^ (3 * j + 1))) *
      ((polyD_P n j).eval₂ (Int.castRingHom ℂ) q / (polyD_P n 0).eval₂ (Int.castRingHom ℂ) q) := fun j hj => by
    have h6j : 6 * j + 2 ≤ n := le_trans (by omega) hj0_ub
    have h := congr_arg (fun p => p.eval₂ (Int.castRingHom ℂ) q) (polyE_mul_eq_polyD n j h6j)
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X] at h
    have hE0 : (polyE_P n 0).eval₂ (Int.castRingHom ℂ) q = (polyD_P n 0).eval₂ (Int.castRingHom ℂ) q := by
      rw [polyE_P_zero n (by omega), polyD_P_zero n (by omega)]
    rw [hE0]
    have h3j_ne := one_sub_pow_ne_zero hq_lt1 (by omega : 1 ≤ 3 * j + 1)
    have hD0_ne := polyD_eval_ne_zero n 0 (by omega) q hq_ne hq_lt1
    field_simp [h3j_ne, hD0_ne]; linear_combination h
  have h10056_le : (1.0056 / 27 : ℝ) ≤ 1.006 / 27 := by norm_num
  have hw_le16 : ∀ j : ℕ, 5 ≤ j → (1.00001 : ℝ) / (3 * (j : ℝ) + 1) ≤ 1.00001 / 16 := fun j hj => by
    have hjr : (5 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hc41 : (Nat.choose 4 1 : ℕ) = 4 := by decide
  have hc72 : (Nat.choose 7 2 : ℕ) = 21 := by decide
  have hc103 : (Nat.choose 10 3 : ℕ) = 120 := by decide
  have hc134 : (Nat.choose 13 4 : ℕ) = 715 := by decide
  have hc165 : (Nat.choose 16 5 : ℕ) = 4368 := by decide
  have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ j ∈ Finset.Icc 1 (j0 n), ‖(polyD_P n j).eval₂ (Int.castRingHom ℂ) q / (polyD_P n 0).eval₂ (Int.castRingHom ℂ) q‖
        ≤ ∑ j ∈ Finset.Icc 1 (j0 n), (1.0056 / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * 1 :=
            Finset.sum_le_sum fun j hj => by simpa using hD_prod j (Finset.mem_Icc.mp hj).2
      _ ≤ (∑ j ∈ Finset.Icc 1 4, (1.0056 / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * 1) +
          1.0056 ^ 5 * 1 * ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (4 / (4 - 1.0056)) :=
            sum_tail_le 1.0056 (fun _ => 1) 1 (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ _ => le_rfl) (j0 n)
      _ < 0.18611 := by
          rw [hIcc4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [hc41, hc72, hc103, hc134, hc165]; norm_num
  · calc ∑ j ∈ Finset.Icc 1 (j0 n), ‖(polyE_P n j).eval₂ (Int.castRingHom ℂ) q / (polyE_P n 0).eval₂ (Int.castRingHom ℂ) q‖
        ≤ ∑ j ∈ Finset.Icc 1 (j0 n), (1.006 * 1.02 / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * (1.00001 / (3 * j + 1)) :=
            Finset.sum_le_sum fun j hj => by
              have hj' := Finset.mem_Icc.mp hj
              rw [hEF_rel j hj'.2, norm_mul]
              have hrj : r ^ (-(3 : ℝ) * j / 2) ≤ (1.02 : ℝ) ^ j := by
                rw [show -(3 : ℝ) * j / 2 = (-(3 : ℝ) / 2) * (j : ℝ) by ring, rpow_mul hrp.le, rpow_natCast]
                exact pow_le_pow_left₀ (rpow_nonneg hrp.le _) hr32 j
              have hf := le_trans (hEF_fac j hj'.1 hj'.2) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrj (by norm_num)) (by positivity))
              have hd := le_trans (hD_prod j hj'.2) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h10056_le j) (by positivity))
              calc _ ≤ (1.00001 * (1.02 : ℝ) ^ j / (3 * j + 1)) * ((1.006 / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ)) :=
                      mul_le_mul hf hd (norm_nonneg _) (by positivity)
                _ = _ := by rw [div_pow, div_pow, mul_pow]; ring
      _ ≤ (∑ j ∈ Finset.Icc 1 4, (1.006 * 1.02 / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * (1.00001 / (3 * j + 1))) +
          (1.006 * 1.02) ^ 5 * (1.00001 / 16) * ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (4 / (4 - 1.006 * 1.02)) :=
            sum_tail_le (1.006 * 1.02) (fun j => 1.00001 / (3 * j + 1)) (1.00001 / 16) (by norm_num) (by norm_num) (by norm_num) (fun _ => by positivity) hw_le16 (j0 n)
      _ < 0.0432 := by
          rw [hIcc4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [hc41, hc72, hc103, hc134, hc165]; norm_num
  · calc ∑ j ∈ Finset.Icc 1 (j0 n), ‖(polyF_P n j).eval₂ (Int.castRingHom ℂ) q / (polyF_P n 0).eval₂ (Int.castRingHom ℂ) q‖
        ≤ ∑ j ∈ Finset.Icc 1 (j0 n), (1.006 / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * (1.00001 / (3 * j + 1)) :=
            Finset.sum_le_sum fun j hj => by
              have hj' := Finset.mem_Icc.mp hj
              have hF_eq : (polyF_P n j).eval₂ (Int.castRingHom ℂ) q = q ^ (3 * j) * (polyE_P n j).eval₂ (Int.castRingHom ℂ) q := by
                rw [polyF_P, if_pos (by have := hj'.2; omega)]; simp
              have hF0 : (polyF_P n 0).eval₂ (Int.castRingHom ℂ) q = (polyE_P n 0).eval₂ (Int.castRingHom ℂ) q := by
                rw [polyF_P_zero n (by omega), polyE_P_zero n (by omega)]
              rw [hF_eq, hF0, mul_div_assoc, norm_mul, hEF_rel j hj'.2, norm_mul, norm_pow, hq_norm]
              have hr_pos_le : r ^ (3 * j) * r ^ (-(3 : ℝ) * j / 2) ≤ 1 := by
                rw [← rpow_natCast r (3 * j), ← rpow_add hrp]
                exact rpow_le_one hrp.le hr1.le (by push_cast; linarith)
              have hd := le_trans (hD_prod j hj'.2) (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h10056_le j) (by positivity))
              calc _ ≤ (r ^ (3 * j) * (1.00001 * r ^ (-(3 : ℝ) * j / 2) / (3 * j + 1))) *
                        ((1.006 / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ)) := by
                        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul (hEF_fac j hj'.1 hj'.2) hd (norm_nonneg _) (by positivity)) (by positivity)
                _ = (r ^ (3 * j) * r ^ (-(3 : ℝ) * j / 2)) * ((1.006 / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * (1.00001 / (3 * j + 1))) := by ring
                _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hr_pos_le (by positivity)
                _ = _ := one_mul _
      _ ≤ (∑ j ∈ Finset.Icc 1 4, (1.006 / 27 : ℝ) ^ j * (Nat.choose (3 * j + 1) j : ℝ) * (1.00001 / (3 * j + 1))) +
          1.006 ^ 5 * (1.00001 / 16) * ((Nat.choose 16 5 : ℝ) / 27 ^ 5) * (4 / (4 - 1.006)) :=
            sum_tail_le 1.006 (fun j => 1.00001 / (3 * j + 1)) (1.00001 / 16) (by norm_num) (by norm_num) (by norm_num) (fun _ => by positivity) hw_le16 (j0 n)
      _ < 0.0422 := by
          rw [hIcc4, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          simp only [hc41, hc72, hc103, hc134, hc165]; norm_num
private lemma leIneqSmallJPeak2_num {p2 p4 g lamv : ℝ} (hp2 : 0 < p2) (hp4 : 0 < p4) (hg : 0 < g)
    (hlam : 77.36 < lamv) (hgb : (2 / 3 - 1 / 360) * p2 < g) (hX4 : p4 * lamv ≤ 6 * p2 ^ 2) :
    0.39 * √(1 / (6 * π)) * √(1.70 * p4) / g < 0.0492 := by
  have hpi : 1.7724 < √π := by nlinarith [sq_sqrt pi_pos.le, sqrt_nonneg π, Real.pi_gt_d4]
  have h6 : 2.4494 < √6 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), sqrt_nonneg 6]
  have h170 : √1.70 < 1.304 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.70), sqrt_nonneg 1.70]
  have hrat_s : √p4 / p2 ≤ √(6 / 77.36) := by
    have hsq : (√p4 / p2) ^ 2 ≤ 6 / 77.36 := by
      rw [div_pow, sq_sqrt hp4.le, div_le_div_iff₀ (pow_pos hp2 2) (by norm_num)]
      have h1 : p4 * 77.36 ≤ p4 * lamv := mul_le_mul_of_nonneg_left hlam.le hp4.le
      linarith [hX4]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 6 / 77.36), sqrt_nonneg (6 / 77.36), div_nonneg (sqrt_nonneg p4) hp2.le]
  have h677 : √(6 / 77.36) < 0.2786 := by
    have : 6 / 77.36 < (0.2786 : ℝ) ^ 2 := by norm_num
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 6 / 77.36), sqrt_nonneg (6 / 77.36)]
  have ha : √(1 / (6 * π)) < 1 / (2.4494 * 1.7724) := by
    rw [sqrt_div (by norm_num), sqrt_one, sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hb : √(1.70 * p4) / g ≤ (1.304 / (2 / 3 - 1 / 360)) * 0.2786 := by
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 1.70)]
    calc _ ≤ (√1.70 * √p4) / ((2 / 3 - 1 / 360) * p2) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos (by norm_num) hp2) hgb.le
      _ = (√1.70 / (2 / 3 - 1 / 360)) * (√p4 / p2) := by ring
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right h170.le (by norm_num)) (le_trans hrat_s h677.le) (div_nonneg (sqrt_nonneg _) hp2.le) (by norm_num)
  calc _ = 0.39 * √(1 / (6 * π)) * (√(1.70 * p4) / g) := by ring
    _ ≤ 0.39 * (1 / (2.4494 * 1.7724)) * ((1.304 / (2 / 3 - 1 / 360)) * 0.2786) := by
        have := mul_le_mul ha.le hb (div_nonneg (sqrt_nonneg _) hg.le) (by norm_num); linarith
    _ < 0.0492 := by norm_num
lemma leIneqSmallJPeak2 {n : ℕ} (hn : 7000 < n) {r : ℝ} (hr0 : r0 n < r) (hr1 : r ≤ 1) :
    √(g_P n r / (2 * π)) *
      (∫ θ in (-theta0 n r)..(theta0 n r),
        ‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ /
          (polyD_P n 0).eval₂ (Int.castRingHom ℝ) r) < 1.0492 := by
  have hrp : 0 < r := lt_trans (r0_pos n) hr0
  have hθ0_pos : 0 < theta0 n r := by rw [theta0_eq_div_lam (by omega) hrp hr1]; exact div_pos hrp (mul_pos (by norm_num) (lam_pos (by omega) hrp))
  have hgb := g_P_bounds hn hr0 hr1
  have hg_pos : 0 < g_P n r := g_P_pos (by omega) hrp
  have hlam : 77.36 < lam n r := lam_gt_77 hn hr0
  have hlam_p : 0 < lam n r := lam_pos (by omega) hrp
  have hp := poly_zero_eq_exp_sum (by omega : 2 ≤ n) hrp hr1 hθ0_pos.le le_rfl
  set P0 : ℝ := (polyD_P n 0).eval₂ (Int.castRingHom ℝ) r
  have hP0_pos : 0 < P0 := by
    dsimp [P0]; rw [polyD_P_zero n (by omega)]
    simp only [Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    exact Finset.prod_pos fun k _ => by positivity
  set g : ℝ := g_P n r; set h : ℝ := 1.70 * powSum 4 n r; set θ0 : ℝ := theta0 n r
  have h0p : 0 < powSum 0 n r := powSum_pos 0 n (by omega) hrp
  have h2p : 0 < powSum 2 n r := powSum_pos 2 n (by omega) hrp
  have h4p : 0 < powSum 4 n r := powSum_pos 4 n (by omega) hrp
  have hh_pos : 0 < h := mul_pos (by norm_num) h4p
  have h0_eq : powSum 0 n r = lam n r := by dsimp [powSum, lam]; simp
  have hX4_bd : powSum 4 n r * lam n r ≤ 6 * powSum 2 n r ^ 2 := by
    have h22 := le_R22_04 n (by omega) hrp hr1; rw [h0_eq] at h22
    have hr6 : (r ^ 2 + 10 * r + 1) / (r + 1) ≤ 6 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h1 := mul_le_mul_of_nonneg_right hr6 (mul_nonneg h4p.le hlam_p.le)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h1; nlinarith [h22]
  have hcond : θ0 ≤ √(29 / 100 : ℝ) * √(12 * g / h) := by
    have hsq : θ0 ^ 2 ≤ (29 / 100 : ℝ) * (12 * g / h) := by
      dsimp only [θ0]; rw [theta0_eq_div_lam (by omega) hrp hr1, ← h0_eq, div_pow]
      have h0024 := le_R002_4 n (by omega) hrp hr1
      have h1351 : (r ^ 2 + 10 * r + 1) / (9 * r ^ 2) ≤ 1.351 := by
        have hr_lb : 0.987238 < r := by linarith [r0_7000_bounds.1, r0_mono (by norm_num) hn.le, hr0]
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h1 : r ^ 2 / (3 * powSum 0 n r) ^ 2 ≤ 1.351 * (powSum 2 n r / powSum 4 n r) := by
        calc r ^ 2 / (3 * powSum 0 n r) ^ 2 = r ^ 2 / (9 * powSum 0 n r ^ 2) := by ring
          _ ≤ (r ^ 2 + 10 * r + 1) / (9 * r ^ 2) * (powSum 2 n r / powSum 4 n r) := by
              rw [show (r ^ 2 + 10 * r + 1) / (9 * r ^ 2) * (powSum 2 n r / powSum 4 n r) =
                ((r ^ 2 + 10 * r + 1) * powSum 2 n r) / (9 * r ^ 2 * powSum 4 n r) by ring,
                div_le_div_iff₀ (by positivity) (by positivity)]
              have hr2_le : r ^ 2 ≤ 1 := by nlinarith
              have hm := mul_le_mul_of_nonneg_right h0024 (by positivity : (0 : ℝ) ≤ 9)
              have hr4 : r ^ 2 * (9 * r ^ 2 * powSum 4 n r) ≤ 9 * r ^ 2 * powSum 4 n r := by
                have := mul_le_mul_of_nonneg_right hr2_le (by positivity : 0 ≤ 9 * r ^ 2 * powSum 4 n r)
                linarith
              linarith
          _ ≤ 1.351 * (powSum 2 n r / powSum 4 n r) := mul_le_mul_of_nonneg_right h1351 (div_nonneg h2p.le h4p.le)
      calc _ ≤ 1.351 * (powSum 2 n r / powSum 4 n r) := h1
        _ ≤ 1.351 * ((g / (2 / 3 - 1 / 360)) / (h / 1.70)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (by rw [le_div_iff₀ (by norm_num)]; linarith [hgb.1])
              (by dsimp [h]; positivity) (by dsimp [h]; rw [mul_div_cancel_left₀ _ (by norm_num)])) (by norm_num)
        _ = (1.351 * 1.70 / (2 / 3 - 1 / 360)) * (g / h) := by ring
        _ ≤ (29 / 100 * 12) * (g / h) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by ring
    have hr_sq : (√(29 / 100 : ℝ) * √(12 * g / h)) ^ 2 = (29 / 100 : ℝ) * (12 * g / h) := by
      rw [mul_pow, sq_sqrt (by norm_num), sq_sqrt (by positivity)]
    have hnn : 0 ≤ √(29 / 100 : ℝ) * √(12 * g / h) := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    nlinarith [hsq, hr_sq, hnn, hθ0_pos]
  have hw : 20.05 ≤ 6 * g ^ 2 / h := by
    have hgb2 : (2 / 3 - 1 / 360 : ℝ) ^ 2 * powSum 2 n r ^ 2 ≤ g ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg (by norm_num) h2p.le) hgb.1.le 2; rwa [mul_pow] at this
    calc (20.05 : ℝ) ≤ (6 * (2 / 3 - 1 / 360) ^ 2 / (6 * 1.70)) * lam n r := by nlinarith
      _ = ((2 / 3 - 1 / 360) ^ 2 / 1.70) * lam n r := by ring
      _ ≤ ((2 / 3 - 1 / 360) ^ 2 / 1.70) * (6 * powSum 2 n r ^ 2 / powSum 4 n r) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [le_div_iff₀ h4p]; linarith [hX4_bd]
      _ = 6 * ((2 / 3 - 1 / 360) ^ 2 * powSum 2 n r ^ 2) / h := by dsimp [h]; ring
      _ ≤ 6 * g ^ 2 / h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgb2 (by norm_num)) hh_pos.le
  set φ := fun t : ℝ => ∑ k ∈ Finset.Icc 2 (n - 1), ∫ s in (0 : ℝ)..t,
    I * k * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I)) * (1 + 2 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I))) /
      (1 + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * s * I)) ^ 2)
  set ψ1 := fun t : ℝ => ∑ k ∈ Finset.Icc 2 (n - 1),
    I * k * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) * (1 + 2 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I))) /
      (1 + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2)
  set ψ2 := fun t : ℝ => ∑ k ∈ Finset.Icc 2 (n - 1),
    -((k : ℂ) ^ 2) * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) *
      (1 + 4 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2) /
      (1 + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2) ^ 2
  set ψ3 := fun t : ℝ => ∑ k ∈ Finset.Icc 2 (n - 1),
    -I * (k : ℂ) ^ 3 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) *
      (1 - ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2) *
      (1 + 7 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2) /
      (1 + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2) ^ 3
  set ψ4 := fun t : ℝ => ∑ k ∈ Finset.Icc 2 (n - 1),
    (k : ℂ) ^ 4 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) *
      (1 + 12 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) - 12 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2 -
        56 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 3 - 12 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 4 +
        12 * ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 5 + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 6) /
      (1 + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) + ((r : ℂ) ^ k * Complex.exp ((k : ℝ) * t * I)) ^ 2) ^ 4
  have hre_d : ∀ (F F' : ℝ → ℂ) (t : ℝ), HasDerivAt F (F' t) t → HasDerivAt (fun s => (F s).re) (F' t).re t :=
    fun F F' t hd => by simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hgauss := leGaussian2 hθ0_pos hg_pos hh_pos hcond hw
    (f := fun t => (φ t).re) (f1 := fun t => (ψ1 t).re) (f2 := fun t => (ψ2 t).re)
    (f3 := fun t => (ψ3 t).re) (f4 := fun t => (ψ4 t).re)
    (fun t ht => by
      have hc : φ (-t) = starRingEnd ℂ (φ t) := hp.2.2.2.2.2.2.1 t ht
      have := congrArg Complex.re hc; simpa using this)
    (fun t ht => hre_d φ ψ1 t (hp.2.2.2.2.2.1 t ⟨by linarith [ht.1], ht.2⟩).1)
    (fun t ht => hre_d ψ1 ψ2 t (hp.2.2.2.2.2.1 t ⟨by linarith [ht.1], ht.2⟩).2.1)
    (fun t ht => hre_d ψ2 ψ3 t (hp.2.2.2.2.2.1 t ⟨by linarith [ht.1], ht.2⟩).2.2.1)
    (fun t ht => hre_d ψ3 ψ4 t (hp.2.2.2.2.2.1 t ⟨by linarith [ht.1], ht.2⟩).2.2.2)
    (by have h0 := hp.2.1; change φ 0 = 0 at h0; rw [h0]; simp)
    (by have h0 := hp.2.2.1; change ψ1 0 = I * ↑(f_P n r) at h0; rw [h0]; simp)
    (by have h0 := hp.2.2.2.1; change ψ2 0 = -↑g at h0; rw [h0]; simp)
    hp.2.2.2.2.1
    (fun t ht => le_trans (Complex.abs_re_le_norm _) (hp.2.2.2.2.2.2.2.2 t ⟨by linarith [ht.1], ht.2⟩))
  have hint_eq : ∫ θ in (-θ0)..θ0, ‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0 =
      ∫ θ in (-θ0)..θ0, exp ((φ θ).re) :=
    intervalIntegral.integral_congr fun θ hθ => by
      rw [Set.uIcc_of_le (by linarith)] at hθ
      have hpe : (polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) = (P0 : ℂ) * Complex.exp (φ θ) := hp.1 θ hθ
      rw [hpe, norm_mul, Complex.norm_real, Real.norm_of_nonneg hP0_pos.le, mul_div_cancel_left₀ _ hP0_pos.ne', Complex.norm_exp]
  rw [hint_eq]
  have hnum : 0.39 * √(1 / (6 * π)) * √h / g < 0.0492 := leIneqSmallJPeak2_num h2p h4p hg_pos hlam hgb.1 hX4_bd
  exact lt_of_le_of_lt hgauss (by linarith [hnum])
lemma leIneqSmallJPeak {n : ℕ} (hn : 7000 < n) {r : ℝ} (hr0 : r0 n < r) (hr1 : r < 1) :
    let P0 : ℝ := (polyD_P n 0).eval₂ (Int.castRingHom ℝ) r
    (∑ j ∈ Finset.Icc 1 (j0 n), √(g_P n r / (2 * π)) *
      ∫ θ in (-theta0 n r)..(theta0 n r), ‖(polyD_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0) < 0.1953 ∧
    (∑ j ∈ Finset.Icc 1 (j0 n), √(g_P n r / (2 * π)) *
      ∫ θ in (-theta0 n r)..(theta0 n r), ‖(polyE_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0) < 0.0454 ∧
    (∑ j ∈ Finset.Icc 1 (j0 n), √(g_P n r / (2 * π)) *
      ∫ θ in (-theta0 n r)..(theta0 n r), ‖(polyF_P n j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0) < 0.0443 := by
  intro P0
  have hrp : 0 < r := lt_trans (r0_pos n) hr0
  have hθ0_pos : 0 < theta0 n r := by rw [theta0_eq_div_lam (by omega) hrp hr1.le]; exact div_pos hrp (mul_pos (by norm_num) (lam_pos (by omega) hrp))
  have hP0_pos : 0 < P0 := by
    dsimp [P0]; rw [polyD_P_zero n (by omega)]
    simp only [Polynomial.eval₂_finsetProd, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    exact Finset.prod_pos fun k _ => by positivity
  have hpeak2 := leIneqSmallJPeak2 hn hr0 hr1.le
  have hcont_p : ∀ p : Polynomial ℤ, Continuous fun θ : ℝ => ‖p.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ :=
    fun p => (p.continuous_eval₂ (Int.castRingHom ℂ) |>.comp (by fun_prop)).norm
  have hbound : ∀ (PF : ℕ → Polynomial ℤ) (C : ℝ),
      (∀ θ : ℝ, |θ| < theta0 n r → ∑ j ∈ Finset.Icc 1 (j0 n), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) / (polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ < C) →
      ∑ j ∈ Finset.Icc 1 (j0 n), √(g_P n r / (2 * π)) * ∫ θ in (-theta0 n r)..(theta0 n r), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0 ≤ C * 1.0492 := fun PF C hsum => by
    have hrew : ∑ j ∈ Finset.Icc 1 (j0 n), √(g_P n r / (2 * π)) * ∫ θ in (-theta0 n r)..(theta0 n r), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0 =
        √(g_P n r / (2 * π)) * ∫ θ in (-theta0 n r)..(theta0 n r), (∑ j ∈ Finset.Icc 1 (j0 n), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖) / P0 := by
      rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun j _ => ((hcont_p (PF j)).div_const P0).intervalIntegrable _ _]
      congr 1; exact intervalIntegral.integral_congr fun θ _ => (Finset.sum_div _ _ _).symm
    rw [hrew]
    have hmono : ∫ θ in (-theta0 n r)..(theta0 n r), (∑ j ∈ Finset.Icc 1 (j0 n), ‖(PF j).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖) / P0 ≤
        C * ∫ θ in (-theta0 n r)..(theta0 n r), ‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0 := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
      refine MeasureTheory.integral_mono_ae ?_ ?_ ?_
      · exact (((continuous_finsetSum _ fun j _ => hcont_p (PF j)).div_const P0).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      · exact ((((hcont_p (polyD_P n 0)).div_const P0).const_mul C).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioc, MeasureTheory.ae_restrict_of_ae (show ∀ᵐ θ : ℝ ∂volume, θ ≠ theta0 n r from MeasureTheory.ae_iff.mpr (by simpa using (show volume ({theta0 n r} : Set ℝ) = 0 by simp)))] with θ hθ hne
        have hlt : |θ| < theta0 n r := abs_lt.mpr ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
        have hs := (hsum θ hlt).le
        simp_rw [norm_div] at hs
        have h0_pos : 0 < ‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ := by
          rw [norm_pos_iff]
          exact polyD_eval_ne_zero n 0 (by omega) _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hrp.ne') (Complex.exp_ne_zero _)) (by simp [abs_of_pos hrp, hr1])
        rw [← Finset.sum_div, div_le_iff₀ h0_pos] at hs
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hs hP0_pos.le
    calc _ ≤ √(g_P n r / (2 * π)) * (C * ∫ θ in (-theta0 n r)..(theta0 n r), ‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0) :=
            mul_le_mul_of_nonneg_left hmono (sqrt_nonneg _)
      _ = C * (√(g_P n r / (2 * π)) * ∫ θ in (-theta0 n r)..(theta0 n r), ‖(polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I))‖ / P0) := by ring
      _ ≤ C * 1.0492 := mul_le_mul_of_nonneg_left hpeak2.le (le_trans (Finset.sum_nonneg fun j _ => norm_nonneg _) (hsum 0 (by simp [hθ0_pos])).le)
  refine ⟨?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (hbound (polyD_P n) 0.18611 fun θ hθ => (leIneqSmallJPeak_sums hn hr0 hr1 hθ).1) (by norm_num)
  · exact lt_of_le_of_lt (hbound (polyE_P n) 0.0432 fun θ hθ => by
      have h := (leIneqSmallJPeak_sums hn hr0 hr1 hθ).2.1
      rwa [show (polyE_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) = (polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) by
        rw [polyE_P_zero n (by omega), polyD_P_zero n (by omega)]] at h) (by norm_num)
  · exact lt_of_le_of_lt (hbound (polyF_P n) 0.0422 fun θ hθ => by
      have h := (leIneqSmallJPeak_sums hn hr0 hr1 hθ).2.2
      rwa [show (polyF_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) = (polyD_P n 0).eval₂ (Int.castRingHom ℂ) ((r : ℂ) * Complex.exp (θ * I)) by
        rw [polyF_P_zero n (by omega), polyD_P_zero n (by omega)]] at h) (by norm_num)
end

private lemma qB_eq_qBinom (n k : ℕ) :
    (Nat.rec (motive := fun _ => ℕ → Polynomial ℤ) (fun k => if k=0 then 1 else 0)
      (fun (n : ℕ) (f : ℕ → Polynomial ℤ) (k : ℕ) => match k with | 0 => 1 | k+1 => f (k+1)+(Polynomial.X : Polynomial ℤ)^(n-k)*f k) n k) = qBinom n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom]
    | succ k => dsimp only; rw [qBinom, ih (k+1), ih k]
private lemma qB_fn_eq :
    (Nat.rec (motive := fun _ => ℕ → Polynomial ℤ) (fun k => if k=0 then 1 else 0)
      (fun (n : ℕ) (f : ℕ → Polynomial ℤ) (k : ℕ) => match k with | 0 => 1 | k+1 => f (k+1)+(Polynomial.X : Polynomial ℤ)^(n-k)*f k)) = qBinom :=
  funext fun n => funext fun k => qB_eq_qBinom n k

end MO29233H2
theorem OMA.solution : OMA.R_mo_29233_R1_H2_R2.H2 := by
  have hgen : ∀ (qB : ℕ → ℕ → Polynomial ℤ), qB = MO29233H2.qBinom →
      ∀ n : ℕ, 7000<n → ∀ r : ℝ, Real.exp (-√(2/√3/n))<r → r<1 →
        let qC : ℕ → Polynomial ℤ := fun j => (∑ i ∈ range (j+1), (X:Polynomial ℤ)^(3*i))-(∑ i ∈ range j, X^(3*i+1))+(∑ i ∈ range j, X^(3*j+3+3*i))-(∑ i ∈ range j, X^(3*j+2+3*i))
        let pP : ℕ → ℕ → Polynomial ℤ := fun n j => X^(3*j*j+3*j)*(∏ k ∈ Icc (3*j+2) (n-3*j-1), (1+X^k+X^(2*k)))*(∏ k ∈ Icc (n-3*j) (n-j-1), (1-X^(3*k)))
        let pD := fun n j => pP n j*(qB (3*j+1) j).comp (X^3)
        let pE := fun n j => pP n j*(((X-1)*qB (3*j+1) j)/ₘ(X^(3*j+1)-1)).comp (X^3)*qC j
        let t0 := (1-r)/(3*(1-r^n))
        let f := ∑ k ∈ Icc 2 (n-1), (k:ℝ)*(2*r^(2*k)+r^k)/(1+r^k+r^(2*k))
        let g := ∑ k ∈ Icc 2 (n-1), (k:ℝ)^2*r^k*(1+4*r^k+r^(2*k))/(1+r^k+r^(2*k))^2
        let P0 := (pD n 0).eval₂ (Int.castRingHom ℝ) r
        let iv := fun p : Polynomial ℤ => √(g/(2*Real.pi))*∫ θ in (-t0)..t0, ‖p.eval₂ (Int.castRingHom ℂ) ((r:ℂ)*Complex.exp (θ*Complex.I))‖/P0
        ‖(√(g/(2*Real.pi)):ℂ)*(∫ θ in (-t0)..t0, ((pD n 0).eval₂ (Int.castRingHom ℂ) ((r:ℂ)*Complex.exp (θ*Complex.I))/(P0:ℂ))*Complex.exp (-(f:ℂ)*θ*Complex.I))-1‖ < 0.5621 ∧
        iv (pD n 0) < 1.0492 ∧ (∑ j ∈ Icc 1 (Nat.log 2 n), iv (pD n j)) < 0.1953 ∧
        (∑ j ∈ Icc 1 (Nat.log 2 n), iv (pE n j)) < 0.0454 ∧
        (∑ j ∈ Icc 1 (Nat.log 2 n), iv (X^(3*j)*pE n j)) < 0.0443 := by
    rintro qB rfl n hn r hr0 hr1
    have hj0_ub : 6 * MO29233H2.j0 n + 2 ≤ n := by
      have hpow : 2 ^ MO29233H2.j0 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h1 : ∀ k : ℕ, 12 ≤ k → 6 * k + 2 ≤ 2 ^ k := fun k hk => by
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
      have h12 : 12 ≤ MO29233H2.j0 n := by
        have : Nat.log 2 4096 ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
        have : Nat.log 2 4096 = 12 := by decide
        dsimp [MO29233H2.j0]; omega
      exact le_trans (h1 _ h12) hpow
    have hr0' : MO29233H2.r0 n < r := hr0
    have ht0 : MO29233H2.theta0 n r = (1 - r) / (3 * (1 - r ^ n)) := by simp [MO29233H2.theta0, hr1]
    have hpD : ∀ j ≤ Nat.log 2 n,
        (Polynomial.X ^ (3 * j * j + 3 * j) * (∏ i ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))) * (∏ i ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * i)))) * (MO29233H2.qBinom (3 * j + 1) j).comp (Polynomial.X ^ 3) = MO29233H2.polyD_P n j := fun j hj => by
      dsimp only [MO29233H2.j0] at hj0_ub; rw [MO29233H2.polyD_P, if_pos (by omega), if_pos (by omega)]; ring
    have hpE : ∀ j ≤ Nat.log 2 n,
        (Polynomial.X ^ (3 * j * j + 3 * j) * (∏ i ∈ Finset.Icc (3 * j + 2) (n - 3 * j - 1), (1 + Polynomial.X ^ i + Polynomial.X ^ (2 * i))) * (∏ i ∈ Finset.Icc (n - 3 * j) (n - j - 1), (1 - Polynomial.X ^ (3 * i)))) * (((Polynomial.X - 1) * MO29233H2.qBinom (3 * j + 1) j) /ₘ (Polynomial.X ^ (3 * j + 1) - 1)).comp (Polynomial.X ^ 3) * MO29233H2.qCyc j = MO29233H2.polyE_P n j := fun j hj => by
      dsimp only [MO29233H2.j0] at hj0_ub; rw [MO29233H2.polyE_P, if_pos (by omega), if_pos (by omega), MO29233H2.qFC]; ring
    have hpF : ∀ j ≤ Nat.log 2 n, Polynomial.X ^ (3 * j) * MO29233H2.polyE_P n j = MO29233H2.polyF_P n j := fun j hj => by
      dsimp only [MO29233H2.j0] at hj0_ub; rw [MO29233H2.polyF_P, if_pos (by omega)]
    have hm := MO29233H2.leIneqMainTerm hn hr0' hr1.le (rfl : MO29233H2.f_P n r = MO29233H2.f_P n r)
    have hp2 := MO29233H2.leIneqSmallJPeak2 hn hr0' hr1.le
    have hp := MO29233H2.leIneqSmallJPeak hn hr0' hr1
    dsimp only [MO29233H2.f_P, MO29233H2.g_P, MO29233H2.j0, MO29233H2.qCyc] at hm hp2 hp hpD hpE hpF
    rw [ht0] at hm hp2 hp
    have h0D := hpD 0 (Nat.zero_le _)
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine lt_of_eq_of_lt ?_ hm; simp only [h0D]
    · refine lt_of_eq_of_lt ?_ hp2; simp only [h0D]
    · refine lt_of_eq_of_lt ?_ hp.1; simp only [h0D]; refine Finset.sum_congr rfl fun j hj => ?_; simp only [hpD j (Finset.mem_Icc.mp hj).2]
    · refine lt_of_eq_of_lt ?_ hp.2.1; simp only [h0D]; refine Finset.sum_congr rfl fun j hj => ?_; simp only [hpE j (Finset.mem_Icc.mp hj).2]
    · refine lt_of_eq_of_lt ?_ hp.2.2; simp only [h0D]; refine Finset.sum_congr rfl fun j hj => ?_; simp only [hpF j (Finset.mem_Icc.mp hj).2, hpE j (Finset.mem_Icc.mp hj).2]
  exact hgen _ MO29233H2.qB_fn_eq
