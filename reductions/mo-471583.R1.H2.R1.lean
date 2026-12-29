import OMAReductions.R_mo_471583_R1

-- Reduction mo-471583.R1.H2.R1: reduces mo-471583.R1.H2 directly to the 4 hypotheses of ABC.abc.R1.H2.R3.H1.R2.
-- Reuses merged ABC.abc reductions/proofs from lefttosolve2/open-math-agents:
--   ABC.abc.R1 (Credit: @prophetlabs)
--   ABC.abc.R1.H1 (Credit: @Mapika)
--   ABC.abc.R1.H2.R3 (Credit: @danwahl)
--   ABC.abc.R1.H2.R3.H2 (Credit: @danwahl / main)
--   ABC.abc.R1.H2.R3.H1.R2 (Source: https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ABC, Apache-2.0)
-- Credit: @laurilehtinen (bridge wrapper adapting existing ABC.abc chain under Apache-2.0)


/-!
# Fixed prime support and a height estimate for split cubics
Credit: @prophetlabs

The roots of T³ - 3XT - Y below are a-b, a+2b, and -2a-b.
The discriminant equation is Y² + 27z² = 4X³, with z=ab(a+b).
H1 is the classical fixed-support S-unit finiteness problem. H2 is the
remaining uniform estimate at large radical for this split cubic family.
-/
namespace OMA.R_mo_471583_R1_H2_R1_Aux._ABC_R1

def H1 : Prop :=
  ∀ S : Finset ℕ, {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
    (p.1 * p.2 * (p.1 + p.2)).primeFactors ⊆ S}.Finite

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z → B < _root_.OMA.S_mo_471583.radical z →
    Y^2 + 27 * (z : ℤ)^2 = 4 * (X : ℤ)^3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r*s + s*t + t*r = -3*(X : ℤ) ∧ r*s*t = Y) →
    2 * (X : ℝ) ≤ ((_root_.OMA.S_mo_471583.radical z : ℝ)^(1 + ε))^2

theorem main : H1 → H2 → (∀ ε : ℝ, 0 < ε → Set.Finite {t : ℕ × ℕ × ℕ |
    0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
    ({t.1, t.2.1, t.2.2} : Set ℕ).Pairwise Nat.Coprime ∧
    t.1 + t.2.1 = t.2.2 ∧
    (_root_.OMA.S_mo_471583.radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + ε) < (t.2.2 : ℝ)}) := by
  intro fixed height ε he
  obtain ⟨B, bound⟩ := height ε he
  apply ((fixed (Finset.range (B+1))).image
    (fun p : ℕ × ℕ => (p.1, p.2, p.1 + p.2))).subset
  rintro ⟨a,b,c⟩ ⟨ha,hb,hc,hpair,hadd,hbad⟩
  dsimp only at ha hb hc hpair hadd hbad
  subst c
  have hac : a.Coprime (a+b) :=
    hpair (by simp : a ∈ ({a,b,a+b} : Set ℕ)) (by simp) (by omega)
  have hab : a.Coprime b := by
    rwa [add_comm, Nat.coprime_add_self_right] at hac
  let X := a^2 + a*b + b^2
  let z := a*b*(a+b)
  have hx : X.Coprime z := by
    have hxa : X.Coprime a := by
      rw [show X = (a+b)*a + b^2 by dsimp [X]; ring, Nat.coprime_mul_right_add_left]
      exact hab.symm.pow_left _
    have hxb : X.Coprime b := by
      rw [show X = (a+b)*b + a^2 by dsimp [X]; ring, Nat.coprime_mul_right_add_left]
      exact hab.pow_left _
    have hxc : X.Coprime (a+b) := by
      rw [show X = b*(a+b) + a^2 by dsimp [X]; ring, Nat.coprime_mul_right_add_left]
      exact hac.pow_left _
    exact (hxa.mul_right hxb).mul_right hxc
  have hsmall : _root_.OMA.S_mo_471583.radical z ≤ B := by
    by_contra! h
    let r : ℤ := (a:ℤ)-b
    let s : ℤ := a+2*(b:ℤ)
    let t : ℤ := -2*(a:ℤ)-b
    have hbound := bound X z (r*s*t) (by dsimp [z]; positivity) hx h
      (by dsimp [X,z,r,s,t]; push_cast; ring)
      ⟨r,s,t,by dsimp [r,s,t]; ring,by dsimp [r,s,t,X]; push_cast; ring,rfl⟩
    have hc2 : ((a+b : ℕ) : ℝ)^2 ≤ 2*(X:ℝ) := by
      dsimp [X]; push_cast; nlinarith [sq_nonneg (a:ℝ),sq_nonneg (b:ℝ)]
    have hr : 0 ≤ (_root_.OMA.S_mo_471583.radical z : ℝ)^(1+ε) := by positivity
    change (_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1+ε) < ((a+b : ℕ) : ℝ) at hbad
    nlinarith [sq_lt_sq' (by linarith : -((a+b : ℕ):ℝ) < (_root_.OMA.S_mo_471583.radical z:ℝ)^(1+ε)) hbad]
  refine ⟨(a,b), ⟨ha,hb,hab,?_⟩, rfl⟩
  intro p hp
  have hd : p ∣ _root_.OMA.S_mo_471583.radical z := Finset.dvd_prod_of_mem id hp
  have hpos : 0 < _root_.OMA.S_mo_471583.radical z := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  exact Finset.mem_range.mpr (by have := Nat.le_of_dvd hpos hd; omega)

end OMA.R_mo_471583_R1_H2_R1_Aux._ABC_R1


-- Step ABC.abc.R1.H1: hypothesis H1 of reduction ABC.abc.R1 (the S-unit equation over the rationals)
-- Credit: @Mapika

/-!
The S-unit equation over the rationals (step `ABC.abc.R1.H1`)

Target (`reductions/ABC.abc.R1.lean`):

  def H1 : Prop := ∀ S : Finset ℕ, {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      (p.1 * p.2 * (p.1 + p.2)).primeFactors ⊆ S}.Finite

This is the theorem of Siegel (1921) and Mahler (1933): `a + b = c` has only finitely many
coprime positive solutions whose prime factors all lie in a fixed finite set.

Existing formalization. A Lean 4 proof of the S-unit equation in two variables over number
fields (through the Subspace Theorem) is announced in the public GitHub repository
`Subspace-Theorems`, file `DiophantineApproximation/UnitEquation.lean`. It is not part of the
Mathlib used here. The present development is independent of it and follows a different,
elementary route; nobody on this team has read that code.

Method. The hypergeometric (Pade) method of Thue and Siegel with two solutions in one family, as
used for unit equations by Evertse (Invent. Math. 75 (1984), 561-584; not read by the leads, known
from its abstract and from citations) and by Hirata-Kohno, Kawashima, Poels, Washio
(arXiv:2211.14399; read in excerpts: Pade approximants of binomial functions, cube roots in a
number field, heights). The chain below is the leads' own elementary variant over the integers: an
auxiliary prime exponent `n ≥ 17` outside `S`, no p-adic numbers, no real `n`-th roots, no Siegel
lemma, and real logarithms only in the last selection step. It was derived on paper, re-derived by
a second lead and by a reviewer, and every lemma was tested numerically (exact-arithmetic
test scripts kept outside this file); it is not a transcription of a
published proof.

Part A (Pade approximants to `(1 - X)^(1/n)`, over `ℚ[X]` and then `ℤ[X]`).
  `F ν m = ∑_{k ≤ m} binom(m + ν, k) binom(2m - k, m) (-X)^k`, `A_m = F (1/n) m`, `B_m = F (-1/n) m`.
  * `ode`  : the hypergeometric differential equation of `F ν m`.
  * `pade` : `X^(2m+1) ∣ A_m^n - (1 - X) B_m^n` (from the ODE through a Wronskian).
  * `det`  : `A_m B_{m+1} - A_{m+1} B_m = d X^(2m+1)`, `d ≠ 0`.
  * `size` : the sum of the absolute values of the coefficients of `F ν m` is at most `16^m`.
  * `gb`   : `k! ∣ n^k ∏_{j<k} (a - j n)` for `n` prime (so `n^(2m) F (±1/n) m` is integral).
  * `pkg`  : packaging: integer polynomials `P_m = n^(2m) A_m`, `Q_m = n^(2m) B_m` form a
             `PadeSys n (16 n^2) P Q`.
Part B (one pair of solutions `a_i = A y_i^n`, `b_i = B z_i^n`, `c_i = a_i + b_i`).
  * `lin`  : an integer polynomial `R` with `R^n ≡ n^(ne) (1 - X)` and `n^e P ≡ R Q` mod `X^M`.
  * `div`  : for a prime `p ≠ n`: `p^E ∣ c₁^M` and `p^E ∣ b₁ u^n + a₁ w^n` and `u ≡ w` mod `p`
             imply `p^E ∣ w hom(P)(c₁, b₁) - u hom(Q)(c₁, b₁)`.
  * `nv`   : the linear forms for `m` and `m + 1` do not both vanish (proved here, with the
             helper `hom_cast`).
  * `pair` : for every `m` some `m' ∈ {m, m+1}` has
             `gcd(c₁^(2m'+1), c₂)^n ≤ (2 (K c₁)^m')^n c₁ c₂`.
Part C (families and selection).
  * `rep`  : every `S`-unit is `A y^n` with `A ∣ (∏ S)^(n-1)`.
  * `fam`  : an infinite solution set contains an infinite family with fixed `A`, `B` and fixed
             residues of `y`, `z` modulo every prime of `S`.
  * `cell` : pigeonhole on the shares `v_p(c) log p / log c`.
  * `ineq` : two members of a cell, the second at least the fifth power of the first, violate
             the bound of `pair`.
  * `sel` (proved here from `cell` and `ineq`), `main`, `OMA.solution` (proved here).

The file was written by a team of agents from one blueprint: each lemma named above was proved
separately against a fixed statement (helper names carry a two-letter tag) and the pieces were
assembled mechanically.

Review (one independent adversarial reviewer, with scripts of its own): all statements
re-derived and attacked numerically, no counterexample, no change of statement proposed.
Strongest objection: a single rational `u / w` cannot follow the right p-adic branch of the
`n`-th root at every prime of `c₁` at once, and the root is not unique when `p` divides
`P(0) = n^(2m) binom(2m, m)`. Disposition: `lin` is one congruence in `ℤ[X]`, valid at every
prime simultaneously; `div` fixes the branch at each `p` through `u ≡ w` modulo `p` (the
conclusion fails in every case of the negative control without it) and never takes `n`-th roots
of `P`; the primes are combined with `Nat.dvd_iff_prime_pow_dvd_dvd`. Second objection: the chain
proves too much. Disposition: only `ineq` uses `n ≥ 17`; for `n = 2` on the genuinely infinite
family `y² + z² = 5^k` the bound of `pair` holds and the conclusion of `ineq` fails, as it must;
for `n ≥ 3` the chain gives finiteness of `A y^n + B z^n ∈ S-units`, which is Thue-Mahler.
-/

namespace OMA.R_mo_471583_R1_H2_R1_Aux._ABCSUnit

open Polynomial

/-- The coefficient of `X^k` in `F ν m`:
`(-1)^k * binom(m + ν, k) * binom(2m - k, m)`, the generalized binomial coefficient written as
`(∏_{j<k} (m + ν - j)) / k!`. Only `k ≤ m` is ever used (for `k > m` and `m = 0` the natural
subtraction `2 * m - k` makes the value meaningless). -/
noncomputable def cf (ν : ℚ) (m k : ℕ) : ℚ :=
  (-1) ^ k * (∏ j ∈ Finset.range k, ((m : ℚ) + ν - (j : ℚ))) / (k.factorial : ℚ)
    * (((2 * m - k).choose m : ℕ) : ℚ)

/-- `F ν m = ∑_{k ≤ m} cf ν m k * X^k`, that is `binom(2m, m) * ₂F₁(-m, -m - ν; -2m; X)`.
`F (1/n) m` and `F (-1/n) m` are the numerator and the denominator of the diagonal Pade
approximant of `(1 - X)^(1/n)`. -/
noncomputable def F (ν : ℚ) (m : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (m + 1), C (cf ν m k) * X ^ k

/-- Homogenization in degree `m`: `hom m P c b = ∑_{k ≤ m} P_k c^k b^(m-k)`
(`= b^m P(c / b)` when `natDegree P ≤ m` and `b ≠ 0`). -/
def hom (m : ℕ) (P : ℤ[X]) (c b : ℤ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1), P.coeff k * c ^ k * b ^ (m - k)

/-- What Part B needs to know about the integer Pade approximants `P m / Q m` of
`(1 - X)^(1/n)`. -/
structure PadeSys (n K : ℕ) (P Q : ℕ → ℤ[X]) : Prop where
  one_le : 1 ≤ K
  degP : ∀ m, (P m).natDegree ≤ m
  degQ : ∀ m, (Q m).natDegree ≤ m
  coeff_zero_eq : ∀ m, (P m).coeff 0 = (Q m).coeff 0
  coeff_zero_ne : ∀ m, (P m).coeff 0 ≠ 0
  pade : ∀ m, (X : ℤ[X]) ^ (2 * m + 1) ∣ (P m) ^ n - (1 - X) * (Q m) ^ n
  det : ∀ m, ∃ d : ℤ, d ≠ 0 ∧ P m * Q (m + 1) - P (m + 1) * Q m = C d * X ^ (2 * m + 1)
  sizeP : ∀ m, ∑ k ∈ Finset.range (m + 1), |(P m).coeff k| ≤ (K : ℤ) ^ m
  sizeQ : ∀ m, ∑ k ∈ Finset.range (m + 1), |(Q m).coeff k| ≤ (K : ℤ) ^ m

-- ### Part A: the Pade approximants

-- ode
section OD

lemma OD_coeff (ν : ℚ) (m k : ℕ) :
    (F ν m).coeff k = if k ≤ m then cf ν m k else 0 := by
  simp only [F, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma OD_cf_rec (ν : ℚ) (m k : ℕ) (hk : k < m) :
    ((k : ℚ) + 1) * ((k : ℚ) - 2 * m) * cf ν m (k + 1)
      = ((k : ℚ) - m) * ((k : ℚ) - m - ν) * cf ν m k := by
  have hch : ((2 * m - (k + 1)).choose m * (2 * m - k) : ℕ)
      = (2 * m - k).choose m * (m - k) := by
    have h := Nat.choose_mul_succ_eq (2 * m - (k + 1)) m
    have e1 : 2 * m - (k + 1) + 1 = 2 * m - k := by omega
    have e2 : 2 * m - k - m = m - k := by omega
    rw [e1, e2] at h
    exact h
  have hch' : (((2 * m - (k + 1)).choose m : ℕ) : ℚ) * (2 * (m : ℚ) - k)
      = (((2 * m - k).choose m : ℕ) : ℚ) * ((m : ℚ) - k) := by
    have := congrArg (fun x : ℕ => (x : ℚ)) hch
    simp only [Nat.cast_mul] at this
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith [this]
  unfold cf
  rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
  have hf : ((k.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  push_cast
  generalize (∏ j ∈ Finset.range k, ((m : ℚ) + ν - (j : ℚ))) = P
  generalize ((-1 : ℚ) ^ k) = s
  generalize ((k.factorial : ℕ) : ℚ) = f at hf ⊢
  generalize (((2 * m - (k + 1)).choose m : ℕ) : ℚ) = c1 at hch' ⊢
  generalize (((2 * m - k).choose m : ℕ) : ℚ) = c0 at hch' ⊢
  field_simp
  linear_combination (s * P * ((m : ℚ) + ν - k)) * hch'

lemma OD_rec (ν : ℚ) (m k : ℕ) :
    ((k : ℚ) + 1) * ((k : ℚ) - 2 * m) * (F ν m).coeff (k + 1)
      = ((k : ℚ) - m) * ((k : ℚ) - m - ν) * (F ν m).coeff k := by
  rw [OD_coeff, OD_coeff]
  rcases lt_trichotomy k m with h | h | h
  · rw [if_pos (by omega), if_pos h.le]
    exact OD_cf_rec ν m k h
  · subst h
    simp
  · rw [if_neg (by omega), if_neg (by omega)]
    simp

lemma ode (ν : ℚ) (m : ℕ) :
    X * (1 - X) * derivative (derivative (F ν m))
      + (C (-(2 * (m : ℚ))) + C (2 * (m : ℚ) + ν - 1) * X) * derivative (F ν m)
      - C ((m : ℚ) * ((m : ℚ) + ν)) * F ν m = 0 := by
  have e : X * (1 - X) * derivative (derivative (F ν m))
      + (C (-(2 * (m : ℚ))) + C (2 * (m : ℚ) + ν - 1) * X) * derivative (F ν m)
      - C ((m : ℚ) * ((m : ℚ) + ν)) * F ν m
      = X * derivative (derivative (F ν m)) - X * (X * derivative (derivative (F ν m)))
        + C (-(2 * (m : ℚ))) * derivative (F ν m)
        + C (2 * (m : ℚ) + ν - 1) * (X * derivative (F ν m))
        - C ((m : ℚ) * ((m : ℚ) + ν)) * F ν m := by ring
  rw [e]
  ext n
  rcases n with _ | n
  · have h0 := OD_rec ν m 0
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul_zero, coeff_derivative,
      coeff_zero]
    push_cast at h0 ⊢
    linear_combination h0
  · have h1 := OD_rec ν m (n + 1)
    rcases n with _ | n
    · simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero,
        coeff_derivative, coeff_zero]
      push_cast at h1 ⊢
      linear_combination h1
    · simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative,
        coeff_zero]
      push_cast at h1 ⊢
      linear_combination h1

end OD

-- pade
section PD

/-- The constant coefficient of `F ν m` is `binom(2m, m)`. -/
lemma PD_coeff_zero (ν : ℚ) (m : ℕ) : (F ν m).coeff 0 = ((2 * m).choose m : ℚ) := by
  unfold F
  rw [finsetSum_coeff, Finset.sum_eq_single 0]
  · simp [cf]
  · intro k _ hk
    rw [coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hk), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos m)) h

/-- The Wronskian-type combination `W = n (1 - X) (A' B - A B') + A B` satisfies the Euler
equation `X W' = 2m W` when `n ν = 1`. -/
lemma PD_wronskian (n : ℕ) (ν : ℚ) (hν : (n : ℚ) * ν = 1) (m : ℕ) :
    X * derivative (C (n : ℚ) * (1 - X)
        * (derivative (F ν m) * F (-ν) m - F ν m * derivative (F (-ν) m))
        + F ν m * F (-ν) m)
      = C (2 * (m : ℚ)) * (C (n : ℚ) * (1 - X)
        * (derivative (F ν m) * F (-ν) m - F ν m * derivative (F (-ν) m))
        + F ν m * F (-ν) m) := by
  have hA := ode ν m
  have hB := ode (-ν) m
  have hcn : C (n : ℚ) * C ν = 1 := by rw [← C_mul, hν, C_1]
  have h2 : (C (2 : ℚ) : ℚ[X]) = 2 := by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, C_add, C_1]; norm_num
  simp only [derivative_mul, derivative_C, derivative_X,
    derivative_one, map_add, map_sub, map_mul, map_neg, map_one, h2] at hA hB ⊢
  generalize derivative (derivative (F ν m)) = A2 at *
  generalize derivative (derivative (F (-ν) m)) = B2 at *
  generalize derivative (F ν m) = A1 at *
  generalize derivative (F (-ν) m) = B1 at *
  generalize F ν m = A at *
  generalize F (-ν) m = B at *
  generalize C (n : ℚ) = cn at *
  generalize C ν = cv at *
  generalize C (m : ℚ) = cm at *
  linear_combination cn * B * hA - cn * A * hB
    + (-(X * (A1 * B + A * B1) - 2 * cm * A * B)) * hcn

/-- A solution of the Euler equation `X W' = 2m W` is divisible by `X^(2m)`. -/
lemma PD_dvd_of_euler (W : ℚ[X]) (m : ℕ)
    (h : X * derivative W = C (2 * (m : ℚ)) * W) : (X : ℚ[X]) ^ (2 * m) ∣ W := by
  rw [X_pow_dvd_iff]
  intro k hk
  have hc := congrArg (fun p : ℚ[X] => p.coeff k) h
  simp only [coeff_C_mul] at hc
  cases k with
  | zero =>
    rw [coeff_X_mul_zero] at hc
    have hm : (0 : ℚ) < 2 * (m : ℚ) := by exact_mod_cast hk
    rcases mul_eq_zero.1 hc.symm with h0 | h0
    · exact absurd h0 hm.ne'
    · exact h0
  | succ k =>
    rw [coeff_X_mul, coeff_derivative] at hc
    have hlt : ((k : ℚ) + 1) < 2 * (m : ℚ) := by exact_mod_cast hk
    have hz : W.coeff (k + 1) * (((k : ℚ) + 1) - 2 * (m : ℚ)) = 0 := by
      linear_combination hc
    rcases mul_eq_zero.1 hz with h0 | h0
    · exact h0
    · exfalso; linarith

/-- The first-order equation satisfied by `Φ = A^n - (1 - X) B^n`. -/
lemma PD_phi (A B : ℚ[X]) (n' : ℕ) :
    (1 - X) * B * derivative (A ^ (n' + 1) - (1 - X) * B ^ (n' + 1))
      - (C ((n' : ℚ) + 1) * (1 - X) * derivative B - B)
        * (A ^ (n' + 1) - (1 - X) * B ^ (n' + 1))
      = A ^ n' * (C ((n' : ℚ) + 1) * (1 - X) * (derivative A * B - A * derivative B)
        + A * B) := by
  simp only [derivative_sub, derivative_mul, derivative_pow_succ, derivative_one, derivative_X]
  ring

/-- If `(1 - X) B Φ' - Q Φ` is divisible by `X^N`, `B(0) ≠ 0` and `Φ(0) = 0`, then `Φ` is
divisible by `X^(N+1)`. -/
lemma PD_step (B Φ Q R : ℚ[X]) (N : ℕ) (hB : B.coeff 0 ≠ 0) (h0 : Φ.coeff 0 = 0)
    (hid : (1 - X) * B * derivative Φ - Q * Φ = X ^ N * R) : (X : ℚ[X]) ^ (N + 1) ∣ Φ := by
  have key : ∀ j : ℕ, j ≤ N + 1 → (X : ℚ[X]) ^ j ∣ Φ := by
    intro j
    induction j with
    | zero => intro _; exact one_dvd _
    | succ j ih =>
      intro hj
      obtain ⟨G, hG⟩ := ih (by omega)
      cases j with
      | zero => simpa using X_dvd_iff.2 h0
      | succ i =>
        obtain ⟨d, rfl⟩ : ∃ d, N = i + 1 + d := Nat.exists_eq_add_of_le (by omega)
        have hder : derivative Φ
            = C ((i : ℚ) + 1) * X ^ i * G + X ^ (i + 1) * derivative G := by
          rw [hG, derivative_mul, derivative_X_pow]
          simp
        rw [hder, hG] at hid
        have hfac : (X : ℚ[X]) ^ i * ((1 - X) * B * (C ((i : ℚ) + 1) * G)
            - X * (X ^ d * R + Q * G - (1 - X) * B * derivative G)) = 0 := by
          linear_combination hid
        have hG0 : (1 - X) * B * (C ((i : ℚ) + 1) * G)
            - X * (X ^ d * R + Q * G - (1 - X) * B * derivative G) = 0 := by
          rcases mul_eq_zero.1 hfac with h | h
          · exact absurd h (pow_ne_zero _ X_ne_zero)
          · exact h
        have hc := congrArg (fun p : ℚ[X] => p.coeff 0) hG0
        simp only [coeff_sub, mul_coeff_zero, coeff_X_zero, coeff_one_zero, coeff_C_zero,
          zero_mul, sub_zero, coeff_zero, one_mul] at hc
        have hi : ((i : ℚ) + 1) ≠ 0 := by positivity
        have hGc : G.coeff 0 = 0 := by
          rcases mul_eq_zero.1 hc with h | h
          · exact absurd h hB
          · rcases mul_eq_zero.1 h with h' | h'
            · exact absurd h' hi
            · exact h'
        obtain ⟨G', hG'⟩ := X_dvd_iff.2 hGc
        exact ⟨G', by rw [hG, hG']; ring⟩
  exact key (N + 1) le_rfl

lemma pade (n m : ℕ) (hn : 0 < n) :
    (X : ℚ[X]) ^ (2 * m + 1) ∣
      F (1 / (n : ℚ)) m ^ n - (1 - X) * F (-(1 / (n : ℚ))) m ^ n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hν : ((n' + 1 : ℕ) : ℚ) * (1 / ((n' + 1 : ℕ) : ℚ)) = 1 := by
    have : ((n' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  obtain ⟨W0, hW0⟩ := PD_dvd_of_euler _ m (PD_wronskian (n' + 1) _ hν m)
  have hch : (((2 * m).choose m : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2 * m)).ne'
  refine PD_step (F (-(1 / ((n' + 1 : ℕ) : ℚ))) m) _
    (C ((n' : ℚ) + 1) * (1 - X) * derivative (F (-(1 / ((n' + 1 : ℕ) : ℚ))) m)
      - F (-(1 / ((n' + 1 : ℕ) : ℚ))) m)
    (F (1 / ((n' + 1 : ℕ) : ℚ)) m ^ n' * W0) (2 * m) ?_ ?_ ?_
  · rw [PD_coeff_zero]; exact hch
  · have e : ∀ ν : ℚ, eval 0 (F ν m) = (((2 * m).choose m : ℕ) : ℚ) := fun ν => by
      rw [← coeff_zero_eq_eval_zero, PD_coeff_zero]
    rw [coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_pow, eval_pow, e, e]
    simp
  · rw [PD_phi]
    have hcast : (C ((n' : ℚ) + 1) : ℚ[X]) = C (((n' + 1 : ℕ) : ℚ)) := by
      congr 1; push_cast; ring
    rw [hcast, hW0]
    ring

end PD

-- det
section DT

lemma DT_coeff (ν : ℚ) (m k : ℕ) (hk : k ≤ m) : (F ν m).coeff k = cf ν m k := by
  unfold F
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range, Nat.lt_succ_of_le hk]

lemma DT_natDegree (ν : ℚ) (m : ℕ) : (F ν m).natDegree ≤ m := by
  unfold F
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact le_trans (natDegree_C_mul_X_pow_le _ _)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

lemma DT_coeff_zero (ν : ℚ) (m : ℕ) :
    (F ν m).coeff 0 = (((2 * m).choose m : ℕ) : ℚ) := by
  rw [DT_coeff ν m 0 (Nat.zero_le _)]
  simp [cf]

lemma DT_top_succ (ν : ℚ) (m : ℕ) :
    cf ν (m + 1) (m + 1) = -(((m : ℚ) + 1 + ν) / ((m : ℚ) + 1)) * cf ν m m := by
  unfold cf
  have h1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  have h2 : 2 * m - m = m := by omega
  rw [h1, h2, Nat.choose_self, Nat.choose_self, Finset.prod_range_succ', Nat.factorial_succ]
  have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
  have hprod : ∏ j ∈ Finset.range m, (((m + 1 : ℕ) : ℚ) + ν - ((j + 1 : ℕ) : ℚ))
      = ∏ j ∈ Finset.range m, ((m : ℚ) + ν - (j : ℚ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hprod]
  push_cast
  field_simp
  ring

lemma DT_top_ne (ν : ℚ) (hν : |ν| < 1) (m : ℕ) : cf ν m m ≠ 0 := by
  unfold cf
  have h2 : 2 * m - m = m := by omega
  rw [h2, Nat.choose_self]
  have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hp : ∏ j ∈ Finset.range m, ((m : ℚ) + ν - (j : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hj' : j + 1 ≤ m := Finset.mem_range.mp hj
    have hj'' : (j : ℚ) + 1 ≤ m := by exact_mod_cast hj'
    have := (abs_lt.mp hν).1
    linarith
  simp only [Nat.cast_one, mul_one]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hp) hf

lemma DT_dvd (n m : ℕ) (hn : 2 ≤ n) :
    (X : ℚ[X]) ^ (2 * m + 1) ∣
      F (1 / (n : ℚ)) m * F (-(1 / (n : ℚ))) (m + 1)
        - F (1 / (n : ℚ)) (m + 1) * F (-(1 / (n : ℚ))) m := by
  set A := F (1 / (n : ℚ)) m
  set B := F (-(1 / (n : ℚ))) m
  set A' := F (1 / (n : ℚ)) (m + 1)
  set B' := F (-(1 / (n : ℚ))) (m + 1)
  have hn0 : 0 < n := by omega
  have h1 : (X : ℚ[X]) ^ (2 * m + 1) ∣ A ^ n - (1 - X) * B ^ n := pade n m hn0
  have h2 : (X : ℚ[X]) ^ (2 * m + 1) ∣ A' ^ n - (1 - X) * B' ^ n :=
    dvd_trans (pow_dvd_pow X (by omega)) (pade n (m + 1) hn0)
  set U := A * B'
  set V := A' * B
  have h3 : (X : ℚ[X]) ^ (2 * m + 1) ∣ U ^ n - V ^ n := by
    have e : U ^ n - V ^ n
        = B' ^ n * (A ^ n - (1 - X) * B ^ n) - B ^ n * (A' ^ n - (1 - X) * B' ^ n) := by
      simp only [U, V]; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  rw [← geom_sum₂_mul] at h3
  refine (prime_X.pow_dvd_of_dvd_mul_left (2 * m + 1) ?_ h3)
  rw [X_dvd_iff]
  have hU : U.coeff 0 = (((2 * m).choose m : ℕ) : ℚ) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) := by
    simp only [U, mul_coeff_zero, A, B', DT_coeff_zero]
  have hV : V.coeff 0 = (((2 * m).choose m : ℕ) : ℚ) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ) := by
    simp only [V, mul_coeff_zero, A', B, DT_coeff_zero]; ring
  set c := (((2 * m).choose m : ℕ) : ℚ) * (((2 * (m + 1)).choose (m + 1) : ℕ) : ℚ)
  have hc : c ≠ 0 := by
    simp only [c]
    apply mul_ne_zero <;> exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hcoeff : (∑ i ∈ Finset.range n, U ^ i * V ^ (n - 1 - i)).coeff 0
      = ∑ i ∈ Finset.range n, c ^ i * c ^ (n - 1 - i) := by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_coeff_zero, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_pow, eval_pow,
      ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hU, hV]
  rw [hcoeff, geom_sum₂_self]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
  exact mul_ne_zero hn' (pow_ne_zero _ hc)

lemma det (n m : ℕ) (hn : 2 ≤ n) :
    ∃ d : ℚ, d ≠ 0 ∧
      F (1 / (n : ℚ)) m * F (-(1 / (n : ℚ))) (m + 1)
        - F (1 / (n : ℚ)) (m + 1) * F (-(1 / (n : ℚ))) m = C d * X ^ (2 * m + 1) := by
  set ν : ℚ := 1 / (n : ℚ) with hνdef
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hνpos : 0 < ν := by rw [hνdef]; positivity
  have hνlt : ν < 1 := by
    rw [hνdef, div_lt_one (by linarith)]; linarith
  have habs1 : |ν| < 1 := by rw [abs_lt]; constructor <;> linarith
  have habs2 : |-ν| < 1 := by rw [abs_neg]; exact habs1
  set D := F ν m * F (-ν) (m + 1) - F ν (m + 1) * F (-ν) m with hD
  have hdvd : (X : ℚ[X]) ^ (2 * m + 1) ∣ D := DT_dvd n m hn
  have hdeg : D.natDegree ≤ 2 * m + 1 := by
    have e1 : 2 * m + 1 = m + (m + 1) := by ring
    have e2 : 2 * m + 1 = (m + 1) + m := by ring
    have k1 : (F ν m * F (-ν) (m + 1)).natDegree ≤ 2 * m + 1 := by
      rw [e1]; exact natDegree_mul_le_of_le (DT_natDegree _ _) (DT_natDegree _ _)
    have k2 : (F ν (m + 1) * F (-ν) m).natDegree ≤ 2 * m + 1 := by
      rw [e2]; exact natDegree_mul_le_of_le (DT_natDegree _ _) (DT_natDegree _ _)
    exact (natDegree_sub_le_of_le k1 k2).trans (max_self _).le
  have htop : D.coeff (2 * m + 1)
      = cf ν m m * cf (-ν) (m + 1) (m + 1) - cf ν (m + 1) (m + 1) * cf (-ν) m m := by
    have e1 : 2 * m + 1 = m + (m + 1) := by ring
    rw [hD, coeff_sub]
    congr 1
    · rw [e1, coeff_mul_add_eq_of_natDegree_le (DT_natDegree _ _) (DT_natDegree _ _),
        DT_coeff _ _ _ le_rfl, DT_coeff _ _ _ le_rfl]
    · rw [show 2 * m + 1 = (m + 1) + m by ring,
        coeff_mul_add_eq_of_natDegree_le (DT_natDegree _ _) (DT_natDegree _ _),
        DT_coeff _ _ _ le_rfl, DT_coeff _ _ _ le_rfl]
  refine ⟨D.coeff (2 * m + 1), ?_, ?_⟩
  · rw [htop, DT_top_succ ν m, DT_top_succ (-ν) m]
    have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
    have ha := DT_top_ne ν habs1 m
    have hb := DT_top_ne (-ν) habs2 m
    have e : cf ν m m * (-(((m : ℚ) + 1 + -ν) / ((m : ℚ) + 1)) * cf (-ν) m m)
        - -(((m : ℚ) + 1 + ν) / ((m : ℚ) + 1)) * cf ν m m * cf (-ν) m m
        = (2 * ν / ((m : ℚ) + 1)) * (cf ν m m * cf (-ν) m m) := by
      field_simp; ring
    rw [e]
    exact mul_ne_zero (div_ne_zero (by positivity) hm) (mul_ne_zero ha hb)
  · ext k
    rw [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [hk]
    · rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
      · exact (X_pow_dvd_iff.mp hdvd) k hlt
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hgt)

end DT

-- size
section SZ

lemma SZ_abs_cf_le (ν : ℚ) (hν : |ν| ≤ 1) (m k : ℕ) (hk : k ≤ m) :
    |cf ν m k| ≤ ((m + 1).choose k : ℚ) * (4 : ℚ) ^ m := by
  have hprod : ∏ j ∈ Finset.range k, |(m : ℚ) + ν - (j : ℚ)|
      ≤ (((m + 1).descFactorial k : ℕ) : ℚ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro j hj
    have hjm : j + 1 ≤ m := by
      have := Finset.mem_range.mp hj
      omega
    rw [Nat.cast_sub (by omega)]
    have h1 : (j : ℚ) + 1 ≤ m := by exact_mod_cast hjm
    have h2 := abs_le.mp hν
    rw [abs_of_nonneg (by linarith)]
    push_cast
    linarith
  have hdf : (((m + 1).descFactorial k : ℕ) : ℚ)
      = (k.factorial : ℚ) * ((m + 1).choose k : ℚ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  have hch : (((2 * m - k).choose m : ℕ) : ℚ) ≤ 4 ^ m := by
    have : (2 * m - k).choose m ≤ 4 ^ m :=
      (Nat.choose_le_choose m (Nat.sub_le _ _)).trans
        ((Nat.choose_le_centralBinom m m).trans (Nat.centralBinom_le_four_pow m))
    exact_mod_cast this
  have hkf : (0 : ℚ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  unfold cf
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Finset.abs_prod, Nat.abs_cast, Nat.abs_cast]
  calc (∏ j ∈ Finset.range k, |(m : ℚ) + ν - (j : ℚ)|) / (k.factorial : ℚ)
        * (((2 * m - k).choose m : ℕ) : ℚ)
      ≤ ((k.factorial : ℚ) * ((m + 1).choose k : ℚ)) / (k.factorial : ℚ) * 4 ^ m := by
        rw [← hdf]
        gcongr
    _ = ((m + 1).choose k : ℚ) * (4 : ℚ) ^ m := by
        field_simp

lemma size (ν : ℚ) (hν : |ν| ≤ 1) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), |cf ν m k| ≤ (16 : ℚ) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cf]
  calc ∑ k ∈ Finset.range (m + 1), |cf ν m k|
      ≤ ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℚ) * (4 : ℚ) ^ m :=
        Finset.sum_le_sum (fun k hk =>
          SZ_abs_cf_le ν hν m k (by have := Finset.mem_range.mp hk; omega))
    _ ≤ ∑ k ∈ Finset.range (m + 1 + 1), ((m + 1).choose k : ℚ) * (4 : ℚ) ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => by positivity)
    _ = (2 : ℚ) ^ (m + 1) * (4 : ℚ) ^ m := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose (m + 1)
    _ ≤ (16 : ℚ) ^ m := by
        have h2 : (2 : ℚ) ≤ 2 ^ m := by
          calc (2 : ℚ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
        have h16 : (16 : ℚ) ^ m = 2 ^ m * (2 ^ m * 4 ^ m) := by
          rw [← mul_pow, ← mul_pow]; norm_num
        rw [h16, pow_succ]
        have : (0 : ℚ) ≤ 2 ^ m * 4 ^ m := by positivity
        nlinarith

end SZ

-- gb
section GB

/-- A product of `k` consecutive integers is divisible by `k!`. -/
lemma GB_fact_dvd_prod (t : ℤ) (k : ℕ) :
    ((k.factorial : ℕ) : ℤ) ∣ ∏ j ∈ Finset.range k, (t - (j : ℤ)) := by
  rw [← descPochhammer_eval_eq_prod_range, eval_eq_smeval,
    Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]
  exact Dvd.intro _ rfl

lemma gb (n : ℕ) (hn : n.Prime) (a : ℤ) (k : ℕ) :
    ((k.factorial : ℕ) : ℤ) ∣ (n : ℤ) ^ k * ∏ j ∈ Finset.range k, (a - (j : ℤ) * (n : ℤ)) := by
  obtain ⟨s, r, hnr, hk⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero k) n hn.one_lt.ne'
  have hs : s ≤ k := by
    have : Fact n.Prime := ⟨hn⟩
    have h1 : n ^ s ∣ k.factorial := hk ▸ Dvd.intro r rfl
    exact ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mp h1).trans
      (padicValNat_factorial_le (p := n) k)
  have hcop : Nat.Coprime n r := (Nat.Prime.coprime_iff_not_dvd hn).mpr hnr
  have hrk : (r : ℤ) ∣ ((k.factorial : ℕ) : ℤ) := by
    rw [hk]; exact Int.natCast_dvd_natCast.mpr (Dvd.intro_left _ rfl)
  have hr : (r : ℤ) ∣ ∏ j ∈ Finset.range k, (a - (j : ℤ) * (n : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective
      ((((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod r)ˣ) : ZMod r) * (a : ZMod r))
    have ha : (a : ZMod r) = (n : ZMod r) * (t : ZMod r) := by
      rw [ht, ← mul_assoc, ← ZMod.coe_unitOfCoprime n hcop, Units.mul_inv, one_mul]
    have h0 : ((∏ j ∈ Finset.range k, (t - (j : ℤ)) : ℤ) : ZMod r) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hrk.trans (GB_fact_dvd_prod t k))
    push_cast at h0 ⊢
    rw [ha]
    have : ∀ j ∈ Finset.range k, (n : ZMod r) * (t : ZMod r) - (j : ZMod r) * (n : ZMod r)
        = (n : ZMod r) * ((t : ZMod r) - (j : ZMod r)) := fun j _ => by ring
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, h0, mul_zero]
  have hcopz : IsCoprime ((n : ℤ) ^ s) (r : ℤ) := by
    have := Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left s hcop)
    simpa using this
  rw [hk]
  push_cast
  exact hcopz.mul_dvd (dvd_mul_of_dvd_left (pow_dvd_pow _ hs) _) (dvd_mul_of_dvd_right hr _)

end GB

-- pkg
section PK

/-- `n^(2m) * cf ν m k` is an integer when `n ν` is an integer, `n` prime, `k ≤ m`. -/
lemma PK_int (n : ℕ) (hn : n.Prime) (ν : ℚ) (s : ℤ) (hs : (n : ℚ) * ν = s) (m k : ℕ)
    (hk : k ≤ m) : ∃ z : ℤ, (z : ℚ) = (n : ℚ) ^ (2 * m) * cf ν m k := by
  obtain ⟨t, ht⟩ := gb n hn ((m : ℤ) * n + s) k
  refine ⟨(-1) ^ k * (n : ℤ) ^ (2 * m - 2 * k) * t * (((2 * m - k).choose m : ℕ) : ℤ), ?_⟩
  have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have ht' : (n : ℚ) ^ k * ∏ j ∈ Finset.range k, (((m : ℚ) * n + s) - (j : ℚ) * n)
      = (k.factorial : ℚ) * t := by
    have := congrArg (fun z : ℤ => (z : ℚ)) ht
    push_cast at this
    exact this
  have hprod : ∏ j ∈ Finset.range k, (((m : ℚ) * n + s) - (j : ℚ) * n)
      = (n : ℚ) ^ k * ∏ j ∈ Finset.range k, ((m : ℚ) + ν - (j : ℚ)) := by
    rw [← Finset.card_range k, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hs]; ring
  have htq : (t : ℚ) = (n : ℚ) ^ k * (n : ℚ) ^ k
      * (∏ j ∈ Finset.range k, ((m : ℚ) + ν - (j : ℚ))) / (k.factorial : ℚ) := by
    rw [eq_div_iff hf, mul_assoc, ← hprod, ht']; ring
  have hpow : (n : ℚ) ^ (2 * m) = (n : ℚ) ^ (2 * m - 2 * k) * (n : ℚ) ^ k * (n : ℚ) ^ k := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [cf, hpow]
  push_cast
  rw [htq]
  ring

/-- The integer polynomial `∑_{k ≤ m} n^(2m) cf ν m k X^k` (via `Int.floor`). -/
noncomputable def PK_poly (n : ℕ) (ν : ℚ) (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (m + 1), C ⌊(n : ℚ) ^ (2 * m) * cf ν m k⌋ * X ^ k

lemma PK_coeff (n : ℕ) (ν : ℚ) (m k : ℕ) :
    (PK_poly n ν m).coeff k = if k ∈ Finset.range (m + 1) then ⌊(n : ℚ) ^ (2 * m) * cf ν m k⌋
      else 0 := by
  simp only [PK_poly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

lemma PK_deg (n : ℕ) (ν : ℚ) (m : ℕ) : (PK_poly n ν m).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ fun _k hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

lemma PK_map (n : ℕ) (ν : ℚ) (m : ℕ)
    (hint : ∀ k, k ≤ m → ∃ z : ℤ, (z : ℚ) = (n : ℚ) ^ (2 * m) * cf ν m k) :
    (PK_poly n ν m).map (Int.castRingHom ℚ) = C ((n : ℚ) ^ (2 * m)) * F ν m := by
  simp only [PK_poly, F, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
    map_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨z, hz⟩ := hint k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [← mul_assoc, ← C_mul, ← hz, Int.floor_intCast, eq_intCast]

lemma PK_dvd (p : ℤ[X]) (M : ℕ) (h : (X : ℚ[X]) ^ M ∣ p.map (Int.castRingHom ℚ)) :
    (X : ℤ[X]) ^ M ∣ p := by
  rw [X_pow_dvd_iff] at h ⊢
  intro d hd
  have := h d hd
  rw [coeff_map, eq_intCast] at this
  exact_mod_cast this

lemma PK_coeff_zero (n : ℕ) (ν : ℚ) (m : ℕ) :
    (PK_poly n ν m).coeff 0 = ((n ^ (2 * m) * (2 * m).choose m : ℕ) : ℤ) := by
  rw [PK_coeff, if_pos (Finset.mem_range.mpr (Nat.succ_pos m))]
  have : (n : ℚ) ^ (2 * m) * cf ν m 0 = (((n ^ (2 * m) * (2 * m).choose m : ℕ) : ℤ) : ℚ) := by
    simp [cf]
  rw [this, Int.floor_intCast]

lemma PK_size (n : ℕ) (ν : ℚ) (hν : |ν| ≤ 1) (m : ℕ)
    (hint : ∀ k, k ≤ m → ∃ z : ℤ, (z : ℚ) = (n : ℚ) ^ (2 * m) * cf ν m k) :
    ∑ k ∈ Finset.range (m + 1), |(PK_poly n ν m).coeff k| ≤ ((16 * n ^ 2 : ℕ) : ℤ) ^ m := by
  have hsum : ((∑ k ∈ Finset.range (m + 1), |(PK_poly n ν m).coeff k| : ℤ) : ℚ)
      = (n : ℚ) ^ (2 * m) * ∑ k ∈ Finset.range (m + 1), |cf ν m k| := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [PK_coeff, if_pos hk]
    obtain ⟨z, hz⟩ := hint k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [← hz, Int.floor_intCast, hz, abs_mul, abs_of_nonneg (by positivity)]
  suffices h : ((∑ k ∈ Finset.range (m + 1), |(PK_poly n ν m).coeff k| : ℤ) : ℚ)
      ≤ (((16 * n ^ 2 : ℕ) : ℤ) ^ m : ℤ) by exact_mod_cast h
  rw [hsum]
  push_cast
  rw [mul_pow, ← pow_mul, mul_comm ((16 : ℚ) ^ m), mul_comm 2 m]
  exact mul_le_mul_of_nonneg_left (size ν hν m) (by positivity)

lemma pkg (n : ℕ) (hn : n.Prime) : ∃ (K : ℕ) (P Q : ℕ → ℤ[X]), PadeSys n K P Q := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne_zero
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn.one_lt.le
  have hsP : (n : ℚ) * (1 / (n : ℚ)) = ((1 : ℤ) : ℚ) := by field_simp; simp
  have hsQ : (n : ℚ) * (-(1 / (n : ℚ))) = ((-1 : ℤ) : ℚ) := by field_simp; simp
  have hνP : |1 / (n : ℚ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact (div_le_one (by positivity)).mpr hn1
  have hνQ : |-(1 / (n : ℚ))| ≤ 1 := by rw [abs_neg]; exact hνP
  have intP : ∀ m k, k ≤ m → ∃ z : ℤ, (z : ℚ) = (n : ℚ) ^ (2 * m) * cf (1 / (n : ℚ)) m k :=
    fun m k hk => PK_int n hn _ _ hsP m k hk
  have intQ : ∀ m k, k ≤ m → ∃ z : ℤ, (z : ℚ) = (n : ℚ) ^ (2 * m) * cf (-(1 / (n : ℚ))) m k :=
    fun m k hk => PK_int n hn _ _ hsQ m k hk
  have mapP := fun m => PK_map n _ m (intP m)
  have mapQ := fun m => PK_map n _ m (intQ m)
  refine ⟨16 * n ^ 2, PK_poly n (1 / (n : ℚ)), PK_poly n (-(1 / (n : ℚ))), ?_⟩
  refine
    { one_le := ?_
      degP := fun m => PK_deg n _ m
      degQ := fun m => PK_deg n _ m
      coeff_zero_eq := fun m => by rw [PK_coeff_zero, PK_coeff_zero]
      coeff_zero_ne := fun m => ?_
      pade := fun m => ?_
      det := fun m => ?_
      sizeP := fun m => PK_size n _ hνP m (intP m)
      sizeQ := fun m => PK_size n _ hνQ m (intQ m) }
  · have := hn.one_lt
    nlinarith
  · rw [PK_coeff_zero]
    exact_mod_cast mul_ne_zero (pow_ne_zero _ hn.ne_zero) (Nat.choose_pos (by omega)).ne'
  · apply PK_dvd
    have e : ((PK_poly n (1 / (n : ℚ)) m) ^ n - (1 - X) * (PK_poly n (-(1 / (n : ℚ))) m) ^ n).map
        (Int.castRingHom ℚ) = C ((n : ℚ) ^ (2 * m)) ^ n *
          (F (1 / (n : ℚ)) m ^ n - (1 - X) * F (-(1 / (n : ℚ))) m ^ n) := by
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one,
        map_X, mapP, mapQ]
      ring
    rw [e]
    exact Dvd.dvd.mul_left (pade n m hn.pos) _
  · obtain ⟨d, hd, hdq⟩ := det n m hn.two_le
    set a : ℚ := (n : ℚ) ^ (2 * m)
    set b : ℚ := (n : ℚ) ^ (2 * (m + 1))
    have hD : (PK_poly n (1 / (n : ℚ)) m * PK_poly n (-(1 / (n : ℚ))) (m + 1)
        - PK_poly n (1 / (n : ℚ)) (m + 1) * PK_poly n (-(1 / (n : ℚ))) m).map
          (Int.castRingHom ℚ) = C (a * b * d) * X ^ (2 * m + 1) := by
      simp only [Polynomial.map_sub, Polynomial.map_mul, mapP, mapQ]
      rw [C_mul, C_mul]
      linear_combination (C a * C b) * hdq
    have hab : a * b * d ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn0) (pow_ne_zero _ hn0)) hd
    set D := PK_poly n (1 / (n : ℚ)) m * PK_poly n (-(1 / (n : ℚ))) (m + 1)
        - PK_poly n (1 / (n : ℚ)) (m + 1) * PK_poly n (-(1 / (n : ℚ))) m with hDdef
    have hc : ((D.coeff (2 * m + 1) : ℤ) : ℚ) = a * b * d := by
      have := congrArg (fun p : ℚ[X] => p.coeff (2 * m + 1)) hD
      simp only [coeff_map, eq_intCast, coeff_C_mul_X_pow] at this
      exact this
    refine ⟨D.coeff (2 * m + 1), ?_, ?_⟩
    · intro h0
      rw [h0, Int.cast_zero] at hc
      exact hab hc.symm
    · apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [hD, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, eq_intCast, hc]

end PK

-- ### Part B: two solutions

-- lin
section LN

/-- First-order binomial expansion: `(x + y)^(n+1) = x^(n+1) + (n+1) x^n y` modulo `y^2`. -/
lemma LN_binom {A : Type*} [CommRing A] (x y : A) (n : ℕ) :
    ∃ z : A, (x + y) ^ (n + 1) = x ^ (n + 1) + ((n : A) + 1) * x ^ n * y + y ^ 2 * z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨x * z + ((n : A) + 1) * x ^ n + y * z, ?_⟩
    rw [pow_succ, hz]
    push_cast
    ring

/-- Part (a): an integer polynomial `R` with `R(0) = n^e` and `R^n ≡ n^(n e) (1 - X)` modulo
`X^(M+1)`, by Hensel-style induction on `M`. -/
lemma LN_root (n : ℕ) (hn : 0 < n) (M : ℕ) :
    ∃ (e : ℕ) (R : ℤ[X]), R.coeff 0 = (n : ℤ) ^ e ∧
      (X : ℤ[X]) ^ (M + 1) ∣ R ^ n - C ((n : ℤ) ^ (n * e)) * (1 - X) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  induction M with
  | zero => exact ⟨0, 1, by simp, by simp⟩
  | succ M ih =>
    obtain ⟨e, R, hR0, G, hG⟩ := ih
    rw [coeff_zero_eq_eval_zero] at hR0
    rw [map_pow] at hG
    obtain ⟨z, hz⟩ := LN_binom (C (((n' + 1 : ℕ) : ℤ)) ^ (1 + e * n') * R)
      (-(C (G.coeff 0) * X ^ (M + 1))) n'
    have hcast : ((n' : ℤ[X]) + 1) = C (((n' + 1 : ℕ) : ℤ)) := by
      simp
    have key : (C (((n' + 1 : ℕ) : ℤ)) ^ (1 + e * n') * R - C (G.coeff 0) * X ^ (M + 1)) ^ (n' + 1)
        - C (((n' + 1 : ℕ) : ℤ)) ^ ((n' + 1) * (e + (1 + e * n'))) * (1 - X)
        = X ^ (M + 1) * (C (((n' + 1 : ℕ) : ℤ)) ^ ((1 + e * n') * (n' + 1)) * G
            - C (((n' + 1 : ℕ) : ℤ)) * C (((n' + 1 : ℕ) : ℤ)) ^ ((1 + e * n') * n')
              * C (G.coeff 0) * R ^ n')
          + X ^ (2 * (M + 1)) * (C (G.coeff 0) ^ 2 * z) := by
      rw [sub_eq_add_neg (C (((n' + 1 : ℕ) : ℤ)) ^ (1 + e * n') * R), hz, hcast]
      linear_combination (C (((n' + 1 : ℕ) : ℤ)) ^ ((1 + e * n') * (n' + 1))) * hG
    refine ⟨e + (1 + e * n'),
      C (((n' + 1 : ℕ) : ℤ)) ^ (1 + e * n') * R - C (G.coeff 0) * X ^ (M + 1), ?_, ?_⟩
    · rw [coeff_zero_eq_eval_zero]
      simp only [eval_sub, eval_mul, eval_pow, eval_C, eval_X, hR0]
      rw [zero_pow (Nat.succ_ne_zero M)]
      ring
    · rw [map_pow, key]
      refine dvd_add ?_ (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _)
      rw [pow_succ X (M + 1)]
      refine mul_dvd_mul_left _ ?_
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      simp only [eval_sub, eval_mul, eval_pow, eval_C, hR0]
      rw [← coeff_zero_eq_eval_zero]
      ring

lemma lin (n : ℕ) (hn : 0 < n) (P Q : ℤ[X]) (M : ℕ)
    (h0 : P.coeff 0 = Q.coeff 0) (h0' : P.coeff 0 ≠ 0)
    (hpade : (X : ℤ[X]) ^ M ∣ P ^ n - (1 - X) * Q ^ n) :
    ∃ (e : ℕ) (R : ℤ[X]), R.coeff 0 = (n : ℤ) ^ e ∧
      (X : ℤ[X]) ^ M ∣ R ^ n - C ((n : ℤ) ^ (n * e)) * (1 - X) ∧
      (X : ℤ[X]) ^ M ∣ C ((n : ℤ) ^ e) * P - R * Q := by
  obtain ⟨e, R, hR0, hR⟩ := LN_root n hn M
  have hR' : (X : ℤ[X]) ^ M ∣ R ^ n - C ((n : ℤ) ^ (n * e)) * (1 - X) :=
    dvd_trans (pow_dvd_pow X (Nat.le_succ M)) hR
  refine ⟨e, R, hR0, hR', ?_⟩
  have hfac := (Commute.all (C ((n : ℤ) ^ e) * P) (R * Q)).mul_geom_sum₂ n
  have hdiff : (C ((n : ℤ) ^ e) * P) ^ n - (R * Q) ^ n
      = C ((n : ℤ) ^ (n * e)) * (P ^ n - (1 - X) * Q ^ n)
        - (R ^ n - C ((n : ℤ) ^ (n * e)) * (1 - X)) * Q ^ n := by
    simp only [map_pow]
    ring
  have hdvd : (X : ℤ[X]) ^ M ∣ (C ((n : ℤ) ^ e) * P - R * Q)
      * ∑ i ∈ Finset.range n, (C ((n : ℤ) ^ e) * P) ^ i * (R * Q) ^ (n - 1 - i) := by
    rw [hfac, hdiff]
    exact dvd_sub (dvd_mul_of_dvd_right hpade _) (dvd_mul_of_dvd_left hR' _)
  refine Prime.pow_dvd_of_dvd_mul_right prime_X M ?_ hdvd
  rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_finsetSum]
  have hQ0 : eval 0 Q = eval 0 P := by
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, h0]
  rw [coeff_zero_eq_eval_zero] at hR0 h0'
  have hterm : ∀ i ∈ Finset.range n,
      eval 0 ((C ((n : ℤ) ^ e) * P) ^ i * (R * Q) ^ (n - 1 - i))
        = ((n : ℤ) ^ e * eval 0 P) ^ (n - 1) := by
    intro i hi
    have hi' : i + (n - 1 - i) = n - 1 := by
      have := Finset.mem_range.mp hi
      omega
    simp only [eval_mul, eval_pow, eval_C, hR0, hQ0]
    rw [← pow_add, hi']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_ne_zero (by exact_mod_cast hn.ne')
    (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hn.ne')) h0'))

end LN

-- div
section DV

/-- Uniqueness of `n`-th roots near a unit: in a commutative ring where `n` is a unit, if
`s^n = t^n`, `t` is a unit and `s - t` is nilpotent, then `s = t`. -/
lemma DV_root {A : Type*} [CommRing A] (n : ℕ) (s t : A) (hst : s ^ n = t ^ n)
    (ht : IsUnit t) (hn : IsUnit (n : A)) (hd : IsNilpotent (s - t)) : s = t := by
  obtain ⟨k, hk⟩ := Polynomial.powAddExpansion t (s - t) n
  have h1 : (s - t) * ((n : A) * t ^ (n - 1) + k * (s - t)) = 0 := by
    have hs : t + (s - t) = s := by ring
    rw [hs, hst] at hk
    linear_combination -hk
  have hu : IsUnit ((n : A) * t ^ (n - 1) + k * (s - t)) := by
    have h2 : IsUnit ((n : A) * t ^ (n - 1)) := hn.mul (ht.pow _)
    have h3 : IsNilpotent (k * (s - t)) := (Commute.all k (s - t)).isNilpotent_mul_left hd
    exact IsNilpotent.isUnit_add_left_of_commute h3 h2 (Commute.all _ _)
  exact sub_eq_zero.mp ((hu.mul_left_eq_zero).mp h1)

/-- A multiple of `X^M` evaluates to `0` at a point `x` with `x^M = 0`. -/
lemma DV_eval_zero {A : Type*} [CommRing A] (x : A) (M : ℕ) (hx : x ^ M = 0) (G : ℤ[X])
    (hG : (X : ℤ[X]) ^ M ∣ G) : eval₂ (Int.castRingHom A) x G = 0 := by
  obtain ⟨H, rfl⟩ := hG
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_mul]

/-- `hom m P c b = b^m * P(c / b)` in a commutative ring where `b` has the inverse `β`. -/
lemma DV_hom {A : Type*} [CommRing A] (m : ℕ) (P : ℤ[X]) (hP : P.natDegree ≤ m) (c b : ℤ)
    (β : A) (hβ : (b : A) * β = 1) :
    ((hom m P c b : ℤ) : A)
      = (b : A) ^ m * eval₂ (Int.castRingHom A) ((c : A) * β) P := by
  rw [eval₂_eq_sum_range' (Int.castRingHom A) (Nat.lt_succ_of_le hP), hom, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (b : A) ^ m = (b : A) ^ (m - k) * (b : A) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  have h1 : (b : A) ^ k * β ^ k = 1 := by rw [← mul_pow, hβ, one_pow]
  rw [hpow, mul_pow, eq_intCast]
  linear_combination ((P.coeff k : A) * (c : A) ^ k * (b : A) ^ (m - k)) * (-h1)

/-- An integer prime to `p` is invertible modulo `p^E`. -/
lemma DV_inv (p : ℕ) (hp : p.Prime) (E : ℕ) (b : ℤ) (hb : ¬ (p : ℤ) ∣ b) :
    ∃ β : ZMod (p ^ E), ((b : ℤ) : ZMod (p ^ E)) * β = 1 := by
  have hc : IsCoprime ((p : ℤ) ^ E) b :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hb).pow_left
  obtain ⟨s, t, hst⟩ := hc
  refine ⟨(t : ZMod (p ^ E)), ?_⟩
  have h := congrArg (fun z : ℤ => (z : ZMod (p ^ E))) hst
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one] at h
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  rw [hz, mul_zero, zero_add] at h
  rw [mul_comm]; exact h

/-- LEMMA `div`. For primes `p ≠ n`: if `p^E` divides `(a + b)^M` and `b u^n + a w^n`, with
`p ∤ b`, `p ∤ w`, `u ≡ w` modulo `p`, then `p^E` divides
`w * hom m P (a + b) b - u * hom m Q (a + b) b`. Proof in `ZMod (p^E)` at `x = (a + b) / b`:
with `(e, R)` from `lin`, `R(x) w` and `n^e u` have the same `n`-th power and differ by a
nilpotent element, so they are equal (`DV_root`); then `n^e P(x) = R(x) Q(x)` gives the claim. -/
lemma div (n p : ℕ) (hn : n.Prime) (hp : p.Prime) (hpn : p ≠ n) (m M : ℕ) (P Q : ℤ[X])
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m)
    (h0 : P.coeff 0 = Q.coeff 0) (h0' : P.coeff 0 ≠ 0)
    (hpade : (X : ℤ[X]) ^ M ∣ P ^ n - (1 - X) * Q ^ n)
    (a b u w : ℤ) (E : ℕ) (hb : ¬ (p : ℤ) ∣ b) (hw : ¬ (p : ℤ) ∣ w) (huw : (p : ℤ) ∣ u - w)
    (h1 : (p : ℤ) ^ E ∣ (a + b) ^ M) (h2 : (p : ℤ) ^ E ∣ b * u ^ n + a * w ^ n) :
    (p : ℤ) ^ E ∣ w * hom m P (a + b) b - u * hom m Q (a + b) b := by
  -- the criterion for divisibility by `p^E`
  have hcrit : ∀ z : ℤ, (p : ℤ) ^ E ∣ z ↔ ((z : ℤ) : ZMod (p ^ E)) = 0 := by
    intro z
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  rw [hcrit]
  have hpz : ((p : ZMod (p ^ E))) ^ E = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  -- units
  have hu : ¬ (p : ℤ) ∣ u := fun h => hw (by simpa using dvd_sub h huw)
  have hnp : ¬ (p : ℤ) ∣ (n : ℤ) := by
    intro h
    exact hpn ((Nat.prime_dvd_prime_iff_eq hp hn).mp (Int.natCast_dvd_natCast.mp h))
  obtain ⟨β, hβ⟩ := DV_inv p hp E b hb
  obtain ⟨υ, hυ⟩ := DV_inv p hp E u hu
  obtain ⟨ν, hν⟩ := DV_inv p hp E (n : ℤ) hnp
  rw [Int.cast_natCast] at hν
  have hnU : IsUnit ((n : ℕ) : ZMod (p ^ E)) := isUnit_iff_exists_inv.mpr ⟨ν, hν⟩
  have huU : IsUnit ((u : ℤ) : ZMod (p ^ E)) := isUnit_iff_exists_inv.mpr ⟨υ, hυ⟩
  -- the point `x = (a + b) / b`
  set x : ZMod (p ^ E) := ((a + b : ℤ) : ZMod (p ^ E)) * β with hx
  have hxM : x ^ M = 0 := by
    have h := (hcrit _).mp h1
    rw [Int.cast_pow] at h
    rw [hx, mul_pow, h, zero_mul]
  have h2' : (b : ZMod (p ^ E)) * (u : ZMod (p ^ E)) ^ n
      + (a : ZMod (p ^ E)) * (w : ZMod (p ^ E)) ^ n = 0 := by
    have h := (hcrit _).mp h2
    push_cast at h
    exact h
  have hx1 : (1 - x) * (w : ZMod (p ^ E)) ^ n = (u : ZMod (p ^ E)) ^ n := by
    rw [hx]; push_cast
    linear_combination (-β) * h2' - ((w : ZMod (p ^ E)) ^ n - (u : ZMod (p ^ E)) ^ n) * hβ
  -- the linearized Pade congruence
  obtain ⟨e, R, hR0, hRn, hRP⟩ := lin n hn.pos P Q M h0 h0' hpade
  have hRn' := DV_eval_zero x M hxM _ hRn
  have hRP' := DV_eval_zero x M hxM _ hRP
  simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, eval₂_one] at hRn' hRP'
  simp only [eq_intCast, Int.cast_pow, Int.cast_natCast] at hRn' hRP'
  set ρ : ZMod (p ^ E) := eval₂ (Int.castRingHom (ZMod (p ^ E))) x R with hρ
  set Px : ZMod (p ^ E) := eval₂ (Int.castRingHom (ZMod (p ^ E))) x P with hPx
  set Qx : ZMod (p ^ E) := eval₂ (Int.castRingHom (ZMod (p ^ E))) x Q with hQx
  set N : ZMod (p ^ E) := (n : ZMod (p ^ E)) ^ e with hN
  have hNU : IsUnit N := hnU.pow e
  -- `ρ - N` is a multiple of `x`
  have hρN : ∃ g : ZMod (p ^ E), ρ - N = x * g := by
    obtain ⟨G, hG⟩ := X_dvd_sub_C (p := R)
    refine ⟨eval₂ (Int.castRingHom (ZMod (p ^ E))) x G, ?_⟩
    have h := congrArg (eval₂ (Int.castRingHom (ZMod (p ^ E))) x) hG
    rw [hR0, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eq_intCast, Int.cast_pow,
      Int.cast_natCast] at h
    exact h
  obtain ⟨g, hg⟩ := hρN
  have hxnil : IsNilpotent x := ⟨M, hxM⟩
  have hpnil : IsNilpotent ((p : ZMod (p ^ E))) := ⟨E, hpz⟩
  -- the two `n`-th roots agree
  have hkey : ρ * (w : ZMod (p ^ E)) = N * (u : ZMod (p ^ E)) := by
    apply DV_root n _ _ _ (hNU.mul huU) hnU
    · obtain ⟨d, hd⟩ := huw
      have hd' : (u : ZMod (p ^ E))
          = (w : ZMod (p ^ E)) + (p : ZMod (p ^ E)) * (d : ZMod (p ^ E)) := by
        have h := congrArg (fun z : ℤ => (z : ZMod (p ^ E))) hd
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h
        linear_combination h
      have e1 : ρ * (w : ZMod (p ^ E)) - N * (u : ZMod (p ^ E))
          = x * (g * (w : ZMod (p ^ E))) + (p : ZMod (p ^ E)) * (-(N * (d : ZMod (p ^ E)))) := by
        rw [hd']; linear_combination (w : ZMod (p ^ E)) * hg
      rw [e1]
      exact (Commute.all _ _).isNilpotent_add
        ((Commute.all _ _).isNilpotent_mul_right hxnil)
        ((Commute.all _ _).isNilpotent_mul_right hpnil)
    · rw [mul_pow, mul_pow, ← hx1, hN, ← pow_mul, mul_comm e n]
      linear_combination ((w : ZMod (p ^ E)) ^ n) * hRn'
  -- conclusion at `x`
  have hfin : (w : ZMod (p ^ E)) * Px - (u : ZMod (p ^ E)) * Qx = 0 := by
    have h : N * ((w : ZMod (p ^ E)) * Px - (u : ZMod (p ^ E)) * Qx) = 0 := by
      linear_combination (w : ZMod (p ^ E)) * hRP' + Qx * hkey
    exact (hNU.mul_right_eq_zero).mp h
  push_cast
  rw [DV_hom m P hP (a + b) b β hβ, DV_hom m Q hQ (a + b) b β hβ]
  rw [← hx, ← hPx, ← hQx]
  linear_combination ((b : ZMod (p ^ E)) ^ m) * hfin

end DV

/-- PROVED (kept by the lead). For `b ≠ 0` and `natDegree P ≤ m`, over `ℚ`:
`hom m P c b = b^m * P(c / b)`. Free to use in `div` and `pair` (in `ZMod (p^E)` the same
computation works with `b` a unit). -/
lemma hom_cast (m : ℕ) (P : ℤ[X]) (hP : P.natDegree ≤ m) (c b : ℤ) (hb : b ≠ 0) :
    ((hom m P c b : ℤ) : ℚ) = (b : ℚ) ^ m * eval ((c : ℚ) / b) (P.map (Int.castRingHom ℚ)) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hdeg : (P.map (Int.castRingHom ℚ)).natDegree < m + 1 :=
    lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_of_le hP)
  rw [eval_eq_sum_range' hdeg, hom, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (b : ℚ) ^ m = (b : ℚ) ^ (m - k) * (b : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [coeff_map, div_pow, hpow]
  simp only [eq_intCast]
  field_simp

/-- PROVED (kept by the lead): `nv`. Non-vanishing: if `P Q' - P' Q = d X^(2m+1)` with `d ≠ 0`
(degrees at most `m`, `m`, `m+1`, `m+1`), then for `c ≠ 0`, `b ≠ 0` and `(u, w) ≠ (0, 0)` the two
linear forms `w hom(P) - u hom(Q)` (degree `m`) and `w hom(P') - u hom(Q')` (degree `m+1`) at
`(c, b)` are not both zero.

Proof: evaluating the determinant identity at `c / b` and multiplying by `b^(2m+1)` gives
`hom m P c b * hom (m+1) Q' c b - hom (m+1) P' c b * hom m Q c b = d c^(2m+1) ≠ 0`; if both forms
vanished, `u` and `w` would both annihilate this number.
Tested: 3,000 random cases with the true Pade pairs (`n ≤ 7`, `m ≤ 5`, all signs). -/
lemma nv (m : ℕ) (P Q P' Q' : ℤ[X]) (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ m)
    (hP' : P'.natDegree ≤ m + 1) (hQ' : Q'.natDegree ≤ m + 1) (d : ℤ) (hd : d ≠ 0)
    (hdet : P * Q' - P' * Q = C d * X ^ (2 * m + 1))
    (c b u w : ℤ) (hc : c ≠ 0) (hb : b ≠ 0) (huw : u ≠ 0 ∨ w ≠ 0) :
    w * hom m P c b - u * hom m Q c b ≠ 0 ∨
      w * hom (m + 1) P' c b - u * hom (m + 1) Q' c b ≠ 0 := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have key : hom m P c b * hom (m + 1) Q' c b - hom (m + 1) P' c b * hom m Q c b
      = d * c ^ (2 * m + 1) := by
    have h := congrArg (fun p : ℤ[X] => eval ((c : ℚ) / b) (p.map (Int.castRingHom ℚ))) hdet
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
      Polynomial.map_intCast, eval_sub, eval_mul, eval_pow, eval_intCast, eval_X,
      eq_intCast] at h
    have : ((hom m P c b * hom (m + 1) Q' c b - hom (m + 1) P' c b * hom m Q c b : ℤ) : ℚ)
        = ((d * c ^ (2 * m + 1) : ℤ) : ℚ) := by
      push_cast
      rw [hom_cast m P hP c b hb, hom_cast m Q hQ c b hb, hom_cast (m + 1) P' hP' c b hb,
        hom_cast (m + 1) Q' hQ' c b hb]
      have e : (d : ℚ) * (c : ℚ) ^ (2 * m + 1)
          = (b : ℚ) ^ m * (b : ℚ) ^ (m + 1) * ((d : ℚ) * ((c : ℚ) / b) ^ (2 * m + 1)) := by
        rw [div_pow, ← pow_add]
        have : m + (m + 1) = 2 * m + 1 := by ring
        rw [this]
        field_simp
      rw [e, ← h]
      ring
    exact_mod_cast this
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hne : d * c ^ (2 * m + 1) ≠ 0 := mul_ne_zero hd (pow_ne_zero _ hc)
  have hw : w * (d * c ^ (2 * m + 1)) = 0 := by
    rw [← key]; linear_combination (hom (m + 1) Q' c b) * h1 - (hom m Q c b) * h2
  have hu : u * (d * c ^ (2 * m + 1)) = 0 := by
    rw [← key]; linear_combination (hom (m + 1) P' c b) * h1 - (hom m P c b) * h2
  rcases huw with h | h
  · exact h ((mul_eq_zero.mp hu).resolve_right hne)
  · exact h ((mul_eq_zero.mp hw).resolve_right hne)

-- pair
section PR

lemma PR_hom_abs (j : ℕ) (P : ℤ[X]) (c b : ℤ) (hb : 0 ≤ b) (hbc : b ≤ c) :
    |hom j P c b| ≤ (∑ k ∈ Finset.range (j + 1), |P.coeff k|) * c ^ j := by
  have hc : 0 ≤ c := hb.trans hbc
  unfold hom
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hc k), abs_of_nonneg (pow_nonneg hb _),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc c ^ k * b ^ (j - k) ≤ c ^ k * c ^ (j - k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbc _) (pow_nonneg hc k)
    _ = c ^ j := by rw [← pow_add, Nat.add_sub_cancel' hk']

lemma PR_add_pow (u w N n : ℕ) (hu : u ^ n ≤ N) (hw : w ^ n ≤ N) :
    (u + w) ^ n ≤ 2 ^ n * N := by
  rcases le_total u w with h | h
  · calc (u + w) ^ n ≤ (2 * w) ^ n := Nat.pow_le_pow_left (by omega) n
      _ = 2 ^ n * w ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * N := Nat.mul_le_mul_left _ hw
  · calc (u + w) ^ n ≤ (2 * u) ^ n := Nat.pow_le_pow_left (by omega) n
      _ = 2 ^ n * u ^ n := mul_pow _ _ _
      _ ≤ 2 ^ n * N := Nat.mul_le_mul_left _ hu

/-- The linear form `L_j = w hom(P j) - u hom(Q j)` at `(c₁, b₁)` with `u = y₁ z₂`, `w = z₁ y₂`. -/
def PR_L (n : ℕ) (P Q : ℕ → ℤ[X]) (A B y₁ z₁ y₂ z₂ : ℕ) (j : ℕ) : ℤ :=
  ((z₁ : ℤ) * (y₂ : ℤ)) *
      hom j (P j) ((A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n) ((B : ℤ) * (z₁ : ℤ) ^ n)
    - ((y₁ : ℤ) * (z₂ : ℤ)) *
      hom j (Q j) ((A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n) ((B : ℤ) * (z₁ : ℤ) ^ n)

lemma PR_gcd_dvd (n K : ℕ) (P Q : ℕ → ℤ[X]) (hn : n.Prime) (hsys : PadeSys n K P Q)
    (A B y₁ z₁ y₂ z₂ : ℕ)
    (hcop₁ : (A * y₁ ^ n).Coprime (B * z₁ ^ n)) (hcop₂ : (A * y₂ ^ n).Coprime (B * z₂ ^ n))
    (hnc : ¬ n ∣ A * y₁ ^ n + B * z₁ ^ n)
    (hcong : ∀ p : ℕ, p.Prime → p ∣ A * y₁ ^ n + B * z₁ ^ n → p ∣ A * y₂ ^ n + B * z₂ ^ n →
      y₁ ≡ y₂ [MOD p] ∧ z₁ ≡ z₂ [MOD p])
    (j : ℕ) :
    Nat.gcd ((A * y₁ ^ n + B * z₁ ^ n) ^ (2 * j + 1)) (A * y₂ ^ n + B * z₂ ^ n) ∣
      (PR_L n P Q A B y₁ z₁ y₂ z₂ j).natAbs := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hpg := (dvd_pow_self p hk.ne').trans hpk
  have hpc1 : p ∣ A * y₁ ^ n + B * z₁ ^ n :=
    hp.dvd_of_dvd_pow (hpg.trans (Nat.gcd_dvd_left _ _))
  have hpc2 : p ∣ A * y₂ ^ n + B * z₂ ^ n := hpg.trans (Nat.gcd_dvd_right _ _)
  have hpn : p ≠ n := by rintro rfl; exact hnc hpc1
  have hpb1 : ¬ p ∣ B * z₁ ^ n := fun h => by
    have ha : p ∣ A * y₁ ^ n := (Nat.dvd_add_left h).mp hpc1
    have h1 := Nat.dvd_gcd ha h
    rw [Nat.Coprime.gcd_eq_one hcop₁] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hpz1 : ¬ p ∣ z₁ := fun h =>
    hpb1 (dvd_mul_of_dvd_right (dvd_pow h hn.ne_zero) _)
  have hpy2 : ¬ p ∣ y₂ := fun h => by
    have ha : p ∣ A * y₂ ^ n := dvd_mul_of_dvd_right (dvd_pow h hn.ne_zero) _
    have hb : p ∣ B * z₂ ^ n := (Nat.dvd_add_right ha).mp hpc2
    have h1 := Nat.dvd_gcd ha hb
    rw [Nat.Coprime.gcd_eq_one hcop₂] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hpw : ¬ p ∣ z₁ * y₂ := fun h => (hp.dvd_mul.mp h).elim hpz1 hpy2
  obtain ⟨hy, hz⟩ := hcong p hp hpc1 hpc2
  have hb' : ¬ (p : ℤ) ∣ (B : ℤ) * (z₁ : ℤ) ^ n := fun h => hpb1 (by exact_mod_cast h)
  have hw' : ¬ (p : ℤ) ∣ (z₁ : ℤ) * (y₂ : ℤ) := fun h => hpw (by exact_mod_cast h)
  have huw : (p : ℤ) ∣ (y₁ : ℤ) * (z₂ : ℤ) - (z₁ : ℤ) * (y₂ : ℤ) := by
    have h : z₁ * y₂ ≡ y₁ * z₂ [MOD p] := by
      have := hz.mul hy.symm
      rwa [mul_comm z₂ y₁] at this
    have h' := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h)
    push_cast at h'
    exact h'
  have h1 : (p : ℤ) ^ k ∣
      ((A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n) ^ (2 * j + 1) := by
    have := Int.natCast_dvd_natCast.mpr (hpk.trans (Nat.gcd_dvd_left _ _))
    exact_mod_cast this
  have h2 : (p : ℤ) ^ k ∣ (B : ℤ) * (z₁ : ℤ) ^ n * ((y₁ : ℤ) * (z₂ : ℤ)) ^ n
      + (A : ℤ) * (y₁ : ℤ) ^ n * ((z₁ : ℤ) * (y₂ : ℤ)) ^ n := by
    have h3 : (p : ℤ) ^ k ∣ (A : ℤ) * (y₂ : ℤ) ^ n + (B : ℤ) * (z₂ : ℤ) ^ n := by
      have := Int.natCast_dvd_natCast.mpr (hpk.trans (Nat.gcd_dvd_right _ _))
      exact_mod_cast this
    have e : (B : ℤ) * (z₁ : ℤ) ^ n * ((y₁ : ℤ) * (z₂ : ℤ)) ^ n
        + (A : ℤ) * (y₁ : ℤ) ^ n * ((z₁ : ℤ) * (y₂ : ℤ)) ^ n
        = ((y₁ : ℤ) * (z₁ : ℤ)) ^ n * ((A : ℤ) * (y₂ : ℤ) ^ n + (B : ℤ) * (z₂ : ℤ) ^ n) := by
      ring
    rw [e]
    exact dvd_mul_of_dvd_right h3 _
  have hdiv := div n p hn hp hpn j (2 * j + 1) (P j) (Q j) (hsys.degP j) (hsys.degQ j)
    (hsys.coeff_zero_eq j) (hsys.coeff_zero_ne j) (hsys.pade j)
    ((A : ℤ) * (y₁ : ℤ) ^ n) ((B : ℤ) * (z₁ : ℤ) ^ n)
    ((y₁ : ℤ) * (z₂ : ℤ)) ((z₁ : ℤ) * (y₂ : ℤ)) k hb' hw' huw h1 h2
  refine Int.natCast_dvd.mp ?_
  rw [PR_L]
  exact_mod_cast hdiv

lemma PR_size (n K : ℕ) (P Q : ℕ → ℤ[X]) (hsys : PadeSys n K P Q)
    (A B y₁ z₁ y₂ z₂ : ℕ) (j : ℕ) :
    (PR_L n P Q A B y₁ z₁ y₂ z₂ j).natAbs ≤
      (y₁ * z₂ + z₁ * y₂) * (K * (A * y₁ ^ n + B * z₁ ^ n)) ^ j := by
  have hb : (0 : ℤ) ≤ (B : ℤ) * (z₁ : ℤ) ^ n := by positivity
  have hbc : (B : ℤ) * (z₁ : ℤ) ^ n ≤ (A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n := by
    have : (0 : ℤ) ≤ (A : ℤ) * (y₁ : ℤ) ^ n := by positivity
    linarith
  have hc : (0 : ℤ) ≤ ((A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n) ^ j := by positivity
  have hP : |hom j (P j) ((A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n)
      ((B : ℤ) * (z₁ : ℤ) ^ n)|
      ≤ ((K : ℤ) * ((A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n)) ^ j := by
    rw [mul_pow]
    exact (PR_hom_abs j (P j) _ _ hb hbc).trans (mul_le_mul_of_nonneg_right (hsys.sizeP j) hc)
  have hQ : |hom j (Q j) ((A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n)
      ((B : ℤ) * (z₁ : ℤ) ^ n)|
      ≤ ((K : ℤ) * ((A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n)) ^ j := by
    rw [mul_pow]
    exact (PR_hom_abs j (Q j) _ _ hb hbc).trans (mul_le_mul_of_nonneg_right (hsys.sizeQ j) hc)
  have hw : (0 : ℤ) ≤ (z₁ : ℤ) * (y₂ : ℤ) := by positivity
  have hu : (0 : ℤ) ≤ (y₁ : ℤ) * (z₂ : ℤ) := by positivity
  have key : |PR_L n P Q A B y₁ z₁ y₂ z₂ j| ≤
      ((y₁ : ℤ) * (z₂ : ℤ) + (z₁ : ℤ) * (y₂ : ℤ))
        * ((K : ℤ) * ((A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n)) ^ j := by
    rw [PR_L]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul ((z₁ : ℤ) * (y₂ : ℤ)), abs_mul ((y₁ : ℤ) * (z₂ : ℤ)), abs_of_nonneg hw,
      abs_of_nonneg hu, add_mul]
    linarith [mul_le_mul_of_nonneg_left hP hw, mul_le_mul_of_nonneg_left hQ hu]
  rw [← Int.natCast_natAbs] at key
  exact_mod_cast key

lemma PR_final (n K : ℕ) (P Q : ℕ → ℤ[X]) (hn : n.Prime) (hsys : PadeSys n K P Q)
    (A B y₁ z₁ y₂ z₂ : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hcop₁ : (A * y₁ ^ n).Coprime (B * z₁ ^ n)) (hcop₂ : (A * y₂ ^ n).Coprime (B * z₂ ^ n))
    (hnc : ¬ n ∣ A * y₁ ^ n + B * z₁ ^ n)
    (hcong : ∀ p : ℕ, p.Prime → p ∣ A * y₁ ^ n + B * z₁ ^ n → p ∣ A * y₂ ^ n + B * z₂ ^ n →
      y₁ ≡ y₂ [MOD p] ∧ z₁ ≡ z₂ [MOD p])
    (j : ℕ) (hL : PR_L n P Q A B y₁ z₁ y₂ z₂ j ≠ 0) :
    (Nat.gcd ((A * y₁ ^ n + B * z₁ ^ n) ^ (2 * j + 1)) (A * y₂ ^ n + B * z₂ ^ n)) ^ n ≤
      (2 * (K * (A * y₁ ^ n + B * z₁ ^ n)) ^ j) ^ n
        * (A * y₁ ^ n + B * z₁ ^ n) * (A * y₂ ^ n + B * z₂ ^ n) := by
  have hg := Nat.le_of_dvd (Int.natAbs_pos.mpr hL)
    (PR_gcd_dvd n K P Q hn hsys A B y₁ z₁ y₂ z₂ hcop₁ hcop₂ hnc hcong j)
  have hle := hg.trans (PR_size n K P Q hsys A B y₁ z₁ y₂ z₂ j)
  have hy₁ : y₁ ^ n ≤ A * y₁ ^ n + B * z₁ ^ n :=
    (Nat.le_mul_of_pos_left _ hA).trans (Nat.le_add_right _ _)
  have hz₁ : z₁ ^ n ≤ A * y₁ ^ n + B * z₁ ^ n :=
    (Nat.le_mul_of_pos_left _ hB).trans (Nat.le_add_left _ _)
  have hy₂ : y₂ ^ n ≤ A * y₂ ^ n + B * z₂ ^ n :=
    (Nat.le_mul_of_pos_left _ hA).trans (Nat.le_add_right _ _)
  have hz₂ : z₂ ^ n ≤ A * y₂ ^ n + B * z₂ ^ n :=
    (Nat.le_mul_of_pos_left _ hB).trans (Nat.le_add_left _ _)
  have hu : (y₁ * z₂) ^ n ≤ (A * y₁ ^ n + B * z₁ ^ n) * (A * y₂ ^ n + B * z₂ ^ n) := by
    rw [mul_pow]; exact Nat.mul_le_mul hy₁ hz₂
  have hw : (z₁ * y₂) ^ n ≤ (A * y₁ ^ n + B * z₁ ^ n) * (A * y₂ ^ n + B * z₂ ^ n) := by
    rw [mul_pow]; exact Nat.mul_le_mul hz₁ hy₂
  calc (Nat.gcd ((A * y₁ ^ n + B * z₁ ^ n) ^ (2 * j + 1)) (A * y₂ ^ n + B * z₂ ^ n)) ^ n
      ≤ ((y₁ * z₂ + z₁ * y₂) * (K * (A * y₁ ^ n + B * z₁ ^ n)) ^ j) ^ n :=
        Nat.pow_le_pow_left hle n
    _ = (y₁ * z₂ + z₁ * y₂) ^ n * ((K * (A * y₁ ^ n + B * z₁ ^ n)) ^ j) ^ n := mul_pow _ _ _
    _ ≤ (2 ^ n * ((A * y₁ ^ n + B * z₁ ^ n) * (A * y₂ ^ n + B * z₂ ^ n)))
          * ((K * (A * y₁ ^ n + B * z₁ ^ n)) ^ j) ^ n :=
        Nat.mul_le_mul_right _ (PR_add_pow _ _ _ n hu hw)
    _ = (2 * (K * (A * y₁ ^ n + B * z₁ ^ n)) ^ j) ^ n
          * (A * y₁ ^ n + B * z₁ ^ n) * (A * y₂ ^ n + B * z₂ ^ n) := by
        rw [mul_pow]; ring

lemma pair (n K : ℕ) (P Q : ℕ → ℤ[X]) (hn : n.Prime) (hsys : PadeSys n K P Q)
    (A B y₁ z₁ y₂ z₂ : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hy₁ : 0 < y₁) (hz₁ : 0 < z₁) (hy₂ : 0 < y₂) (hz₂ : 0 < z₂)
    (hcop₁ : (A * y₁ ^ n).Coprime (B * z₁ ^ n)) (hcop₂ : (A * y₂ ^ n).Coprime (B * z₂ ^ n))
    (hnc : ¬ n ∣ A * y₁ ^ n + B * z₁ ^ n)
    (hcong : ∀ p : ℕ, p.Prime → p ∣ A * y₁ ^ n + B * z₁ ^ n → p ∣ A * y₂ ^ n + B * z₂ ^ n →
      y₁ ≡ y₂ [MOD p] ∧ z₁ ≡ z₂ [MOD p])
    (m : ℕ) :
    ∃ m' : ℕ, (m' = m ∨ m' = m + 1) ∧
      (Nat.gcd ((A * y₁ ^ n + B * z₁ ^ n) ^ (2 * m' + 1)) (A * y₂ ^ n + B * z₂ ^ n)) ^ n ≤
        (2 * (K * (A * y₁ ^ n + B * z₁ ^ n)) ^ m') ^ n
          * (A * y₁ ^ n + B * z₁ ^ n) * (A * y₂ ^ n + B * z₂ ^ n) := by
  -- `hz₂` is not needed for the bound; this line only keeps the unused-variable linter quiet.
  have _ := hz₂
  obtain ⟨d, hd, hdet⟩ := hsys.det m
  have hc : (A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n ≠ 0 := by positivity
  have hb : (B : ℤ) * (z₁ : ℤ) ^ n ≠ 0 := by positivity
  have hw : (z₁ : ℤ) * (y₂ : ℤ) ≠ 0 := by positivity
  rcases nv m (P m) (Q m) (P (m + 1)) (Q (m + 1)) (hsys.degP m) (hsys.degQ m)
    (hsys.degP (m + 1)) (hsys.degQ (m + 1)) d hd hdet
    ((A : ℤ) * (y₁ : ℤ) ^ n + (B : ℤ) * (z₁ : ℤ) ^ n) ((B : ℤ) * (z₁ : ℤ) ^ n)
    ((y₁ : ℤ) * (z₂ : ℤ)) ((z₁ : ℤ) * (y₂ : ℤ)) hc hb (Or.inr hw) with h | h
  · exact ⟨m, Or.inl rfl,
      PR_final n K P Q hn hsys A B y₁ z₁ y₂ z₂ hA hB hcop₁ hcop₂ hnc hcong m h⟩
  · exact ⟨m + 1, Or.inr rfl,
      PR_final n K P Q hn hsys A B y₁ z₁ y₂ z₂ hA hB hcop₁ hcop₂ hnc hcong (m + 1) h⟩

end PR

-- ### Part C: families and selection

-- rep
section RP

lemma rep (S : Finset ℕ) (n : ℕ) (hn : 0 < n) (a : ℕ) (ha : 0 < a) (haS : a.primeFactors ⊆ S) :
    ∃ A y : ℕ, a = A * y ^ n ∧ A ∣ (∏ p ∈ S.filter Nat.Prime, p) ^ (n - 1) := by
  refine ⟨∏ p ∈ a.primeFactors, p ^ (a.factorization p % n),
    ∏ p ∈ a.primeFactors, p ^ (a.factorization p / n), ?_, ?_⟩
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, ← pow_add, Nat.mod_add_div' (a.factorization p) n]
  · rw [← Finset.prod_pow]
    have hsub : a.primeFactors ⊆ S.filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨haS hp, Nat.prime_of_mem_primeFactors hp⟩
    refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_)
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    exact pow_dvd_pow p (Nat.le_sub_one_of_lt (Nat.mod_lt _ hn))

end RP

-- fam
section FM

lemma fam (S : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hinf : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      (p.1 * p.2 * (p.1 + p.2)).primeFactors ⊆ S}.Infinite) :
    ∃ (A B : ℕ) (G : Set (ℕ × ℕ)), 0 < A ∧ 0 < B ∧
      (∀ q ∈ G, 0 < q.1 ∧ 0 < q.2 ∧ (A * q.1 ^ n).Coprime (B * q.2 ^ n) ∧
        (A * q.1 ^ n + B * q.2 ^ n).primeFactors ⊆ S) ∧
      (∀ q ∈ G, ∀ q' ∈ G, ∀ p ∈ S, p.Prime → q.1 ≡ q'.1 [MOD p] ∧ q.2 ≡ q'.2 [MOD p]) ∧
      ((fun q : ℕ × ℕ => A * q.1 ^ n + B * q.2 ^ n) '' G).Infinite := by
  set Sol := {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      (p.1 * p.2 * (p.1 + p.2)).primeFactors ⊆ S} with hSol
  set Mp := ∏ p ∈ S.filter Nat.Prime, p with hMp
  have hMp0 : 0 < Mp := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hpM : ∀ p ∈ S, p.Prime → p ∣ Mp := fun p hp hpp =>
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpp⟩)
  -- the prime factors of the parts of a solution lie in `S`
  have hparts : ∀ q ∈ Sol, q.1.primeFactors ⊆ S ∧ q.2.primeFactors ⊆ S ∧
      (q.1 + q.2).primeFactors ⊆ S := by
    rintro q ⟨h1, h2, -, hS⟩
    have hne : q.1 * q.2 * (q.1 + q.2) ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · exact (Nat.primeFactors_mono (Dvd.intro (q.2 * (q.1 + q.2)) (by ring)) hne).trans hS
    · exact (Nat.primeFactors_mono (Dvd.intro (q.1 * (q.1 + q.2)) (by ring)) hne).trans hS
    · exact (Nat.primeFactors_mono (Dvd.intro_left _ rfl) hne).trans hS
  have hrep : ∀ q ∈ Sol, ∃ A y B z : ℕ, q.1 = A * y ^ n ∧ A ∣ Mp ^ (n - 1) ∧
      q.2 = B * z ^ n ∧ B ∣ Mp ^ (n - 1) := by
    intro q hq
    obtain ⟨A, y, hy, hA⟩ := rep S n hn q.1 hq.1 (hparts q hq).1
    obtain ⟨B, z, hz, hB⟩ := rep S n hn q.2 hq.2.1 (hparts q hq).2.1
    exact ⟨A, y, B, z, hy, hA, hz, hB⟩
  choose! fA fy fB fz hfy hfA hfz hfB using hrep
  set κ : ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun q => (fA q, fB q, fy q % Mp, fz q % Mp) with hκ
  set D := (Mp ^ (n - 1)).divisors with hD
  set T := D ×ˢ D ×ˢ Finset.range Mp ×ˢ Finset.range Mp with hT
  have hκT : ∀ q ∈ Sol, κ q ∈ T := by
    intro q hq
    have hM0 : Mp ^ (n - 1) ≠ 0 := pow_ne_zero _ hMp0.ne'
    simp only [hT, hD, hκ, Finset.mem_product, Nat.mem_divisors, Finset.mem_range]
    exact ⟨⟨hfA q hq, hM0⟩, ⟨hfB q hq, hM0⟩, Nat.mod_lt _ hMp0, Nat.mod_lt _ hMp0⟩
  -- pigeonhole: some fibre is infinite
  obtain ⟨k, -, hk⟩ : ∃ k ∈ T, {q | q ∈ Sol ∧ κ q = k}.Infinite := by
    by_contra hall
    push Not at hall
    refine hinf (Set.Finite.subset (Set.Finite.biUnion (t := fun k => {q | q ∈ Sol ∧ κ q = k})
      (T : Set (ℕ × ℕ × ℕ × ℕ)).toFinite fun k hk => hall k hk) ?_)
    intro q hq
    exact Set.mem_biUnion (x := κ q) (hκT q hq) ⟨hq, rfl⟩
  set Fb := {q | q ∈ Sol ∧ κ q = k} with hFb
  obtain ⟨q₀, hq₀, hκq₀⟩ := hk.nonempty
  have hAk : ∀ q ∈ Fb, fA q = k.1 := fun q hq => by
    have := hq.2; rw [hκ] at this; exact (Prod.ext_iff.mp this).1
  have hBk : ∀ q ∈ Fb, fB q = k.2.1 := fun q hq => by
    have := hq.2; rw [hκ] at this; exact (Prod.ext_iff.mp (Prod.ext_iff.mp this).2).1
  have hyk : ∀ q ∈ Fb, fy q % Mp = k.2.2.1 := fun q hq => by
    have := hq.2; rw [hκ] at this
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp this).2).2).1
  have hzk : ∀ q ∈ Fb, fz q % Mp = k.2.2.2 := fun q hq => by
    have := hq.2; rw [hκ] at this
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp this).2).2).2
  have hq1 : ∀ q ∈ Fb, q.1 = k.1 * fy q ^ n := fun q hq => by
    rw [← hAk q hq]; exact hfy q hq.1
  have hq2 : ∀ q ∈ Fb, q.2 = k.2.1 * fz q ^ n := fun q hq => by
    rw [← hBk q hq]; exact hfz q hq.1
  set A := k.1
  set B := k.2.1
  have hA : 0 < A := by
    rcases Nat.eq_zero_or_pos A with h | h
    · have := hq1 q₀ ⟨hq₀, hκq₀⟩; rw [h, zero_mul] at this; exact absurd this hq₀.1.ne'
    · exact h
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · have := hq2 q₀ ⟨hq₀, hκq₀⟩; rw [h, zero_mul] at this; exact absurd this hq₀.2.1.ne'
    · exact h
  let φ : ℕ × ℕ → ℕ × ℕ := fun q => (fy q, fz q)
  set G := φ '' Fb with hG
  have hinj : Set.InjOn φ Fb := by
    intro q hq q' hq' h
    have h1 : fy q = fy q' := (Prod.ext_iff.mp h).1
    have h2 : fz q = fz q' := (Prod.ext_iff.mp h).2
    refine Prod.ext ?_ ?_
    · rw [hq1 q hq, hq1 q' hq', h1]
    · rw [hq2 q hq, hq2 q' hq', h2]
  have hGinf : G.Infinite := hk.image hinj
  have hGprop : ∀ q ∈ G, 0 < q.1 ∧ 0 < q.2 ∧ (A * q.1 ^ n).Coprime (B * q.2 ^ n) ∧
      (A * q.1 ^ n + B * q.2 ^ n).primeFactors ⊆ S := by
    rintro _ ⟨q, hq, rfl⟩
    have e1 := hq1 q hq
    have e2 := hq2 q hq
    have hs := hq.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (fy q) with h | h
      · have := hs.1; rw [e1, h, zero_pow hn.ne', mul_zero] at this; exact absurd this (lt_irrefl 0)
      · exact h
    · rcases Nat.eq_zero_or_pos (fz q) with h | h
      · have := hs.2.1; rw [e2, h, zero_pow hn.ne', mul_zero] at this; exact absurd this (lt_irrefl 0)
      · exact h
    · show (A * fy q ^ n).Coprime (B * fz q ^ n)
      rw [← e1, ← e2]; exact hs.2.2.1
    · show (A * fy q ^ n + B * fz q ^ n).primeFactors ⊆ S
      rw [← e1, ← e2]; exact (hparts q hs).2.2
  refine ⟨A, B, G, hA, hB, hGprop, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ p hp hpp
    refine ⟨Nat.ModEq.of_dvd (hpM p hp hpp) ?_, Nat.ModEq.of_dvd (hpM p hp hpp) ?_⟩
    · show fy q % Mp = fy q' % Mp
      rw [hyk q hq, hyk q' hq']
    · show fz q % Mp = fz q' % Mp
      rw [hzk q hq, hzk q' hq']
  · intro hfin
    obtain ⟨N, hN⟩ := hfin.bddAbove
    apply hGinf
    refine (Set.finite_Iic N |>.prod (Set.finite_Iic N)).subset ?_
    intro q hq
    have hc : A * q.1 ^ n + B * q.2 ^ n ≤ N := hN ⟨q, hq, rfl⟩
    have hp := hGprop q hq
    have h1 : q.1 ≤ A * q.1 ^ n :=
      (Nat.le_self_pow hn.ne' q.1).trans (Nat.le_mul_of_pos_left _ hA)
    have h2 : q.2 ≤ B * q.2 ^ n :=
      (Nat.le_self_pow hn.ne' q.2).trans (Nat.le_mul_of_pos_left _ hB)
    exact ⟨Set.mem_Iic.mpr (by omega), Set.mem_Iic.mpr (by omega)⟩

end FM

-- cell
section CL

/-- The share is nonnegative. -/
lemma CL_share_nonneg (c p : ℕ) (hc : 2 ≤ c) :
    0 ≤ (c.factorization p : ℝ) * Real.log p / Real.log c := by
  have hlc : 0 < Real.log c := Real.log_pos (by exact_mod_cast hc)
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  positivity

/-- The share is at most one. -/
lemma CL_share_le_one (c p : ℕ) (hc : 2 ≤ c) :
    (c.factorization p : ℝ) * Real.log p / Real.log c ≤ 1 := by
  have hlc : 0 < Real.log c := Real.log_pos (by exact_mod_cast hc)
  rw [div_le_one hlc, ← Real.log_pow]
  have hpos : (0 : ℝ) < ((p ^ c.factorization p : ℕ) : ℝ) := by
    exact_mod_cast Nat.ordProj_pos c p
  have hle : ((p ^ c.factorization p : ℕ) : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast Nat.ordProj_le p (by omega)
  have := Real.log_le_log hpos hle
  push_cast at this
  exact this

lemma cell (S : Finset ℕ) (T : Set ℕ) (hT : T.Infinite) (hS : ∀ c ∈ T, c.primeFactors ⊆ S)
    (N L : ℕ) (hN : 0 < N) :
    ∃ c₁ ∈ T, ∃ c₂ ∈ T, 2 ≤ c₁ ∧ L ≤ c₁ ∧ c₁ ^ 5 ≤ c₂ ∧
      ∀ p ∈ S, (c₁.factorization p : ℝ) * Real.log p / Real.log c₁ - 1 / (N : ℝ) ≤
        (c₂.factorization p : ℝ) * Real.log p / Real.log c₂ := by
  set T' : Set ℕ := T \ Set.Iio 2 with hT'def
  have hT' : T'.Infinite := hT.sdiff (Set.finite_Iio 2)
  have hmem : ∀ c ∈ T', c ∈ T ∧ 2 ≤ c := fun c hc => ⟨hc.1, by
    have := hc.2; simp only [Set.mem_Iio, not_lt] at this; exact this⟩
  have : Infinite T' := hT'.to_subtype
  let f : T' → (S → Fin (N + 1)) := fun x p =>
    ⟨min ⌊(N : ℝ) * ((x.1.factorization p.1 : ℝ) * Real.log p.1 / Real.log x.1)⌋₊ N,
      Nat.lt_succ_of_le (min_le_right _ _)⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  set U : Set ℕ := Subtype.val '' (f ⁻¹' {y}) with hUdef
  have hU : U.Infinite :=
    (Set.infinite_coe_iff.mp hy).image Subtype.val_injective.injOn
  have hUT : ∀ c ∈ U, ∃ h : c ∈ T', f ⟨c, h⟩ = y := by
    rintro c ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  obtain ⟨c₁, hc₁U, hLc₁⟩ := hU.exists_gt L
  obtain ⟨c₂, hc₂U, h5⟩ := hU.exists_gt (c₁ ^ 5)
  obtain ⟨h₁, hf₁⟩ := hUT c₁ hc₁U
  obtain ⟨h₂, hf₂⟩ := hUT c₂ hc₂U
  obtain ⟨hT₁, h2₁⟩ := hmem c₁ h₁
  obtain ⟨hT₂, h2₂⟩ := hmem c₂ h₂
  refine ⟨c₁, hT₁, c₂, hT₂, h2₁, hLc₁.le, h5.le, ?_⟩
  intro p hp
  have hfeq := congrArg (fun g => (g ⟨p, hp⟩ : ℕ)) (hf₁.trans hf₂.symm)
  simp only [f] at hfeq
  set σ₁ := (c₁.factorization p : ℝ) * Real.log p / Real.log c₁ with hσ₁
  set σ₂ := (c₂.factorization p : ℝ) * Real.log p / Real.log c₂ with hσ₂
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h0₁ : 0 ≤ σ₁ := CL_share_nonneg c₁ p h2₁
  have h0₂ : 0 ≤ σ₂ := CL_share_nonneg c₂ p h2₂
  have hfl : ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → ⌊(N : ℝ) * σ⌋₊ ≤ N := by
    intro σ h0 h1
    have : (N : ℝ) * σ ≤ N := by nlinarith
    calc ⌊(N : ℝ) * σ⌋₊ ≤ ⌊(N : ℝ)⌋₊ := Nat.floor_le_floor this
      _ = N := Nat.floor_natCast N
  rw [min_eq_left (hfl σ₁ h0₁ (CL_share_le_one c₁ p h2₁)),
    min_eq_left (hfl σ₂ h0₂ (CL_share_le_one c₂ p h2₂))] at hfeq
  have ha := Nat.lt_floor_add_one ((N : ℝ) * σ₁)
  have hb := Nat.floor_le (mul_nonneg hN'.le h0₂)
  rw [hfeq] at ha
  have hlt : (N : ℝ) * σ₁ - 1 < (N : ℝ) * σ₂ := by linarith
  have : σ₁ - 1 / (N : ℝ) = ((N : ℝ) * σ₁ - 1) / N := by field_simp
  rw [this, div_le_iff₀ hN']
  linarith

end CL

-- ineq
section IQ

/-- `log c = ∑_{p ∈ T} v_p(c) log p` for every finite set `T` containing the prime factors of
`c ≠ 0` (step (1) of the sketch, and step (2) when applied to a gcd). -/
lemma IQ_log_eq_sum (c : ℕ) (hc : c ≠ 0) (T : Finset ℕ) (hT : c.primeFactors ⊆ T) :
    Real.log (c : ℝ) = ∑ p ∈ T, (c.factorization p : ℝ) * Real.log (p : ℝ) := by
  have h1 : (c : ℝ) = ∏ p ∈ c.primeFactors, (p : ℝ) ^ (c.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hc
    rw [Finsupp.prod, Nat.support_factorization] at h
    have h' := congrArg (fun x : ℕ => (x : ℝ)) h
    simp only [Nat.cast_prod, Nat.cast_pow] at h'
    exact h'.symm
  have h2 : Real.log (c : ℝ)
      = ∑ p ∈ c.primeFactors, (c.factorization p : ℝ) * Real.log (p : ℝ) := by
    have h3 : Real.log (∏ p ∈ c.primeFactors, (p : ℝ) ^ (c.factorization p))
        = ∑ p ∈ c.primeFactors, Real.log ((p : ℝ) ^ (c.factorization p)) := by
      apply Real.log_prod
      intro p hp
      have hp0 : (p : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      exact pow_ne_zero _ hp0
    rw [← h1] at h3
    rw [h3]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  rw [h2]
  refine Finset.sum_subset hT fun p _ hp => ?_
  have h0 : c.factorization p = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
    exact hp
  rw [h0]
  simp

/-- The real-variable inequality of step (3): `a = log 2`, `k = log K`, `l = log c₁`,
`L = log c₂`, `g = log gcd`. -/
lemma IQ_real (n m l L a k g : ℝ) (hn : 17 ≤ n) (hm : 1 ≤ m) (hl : 0 < l) (ha : 0 ≤ a)
    (hak : 2 * a + 2 * k ≤ l) (hL : L < (2 * m + 5) * l)
    (hg : (2 * m + 1) * l - L / 8 ≤ g) :
    n * (a + m * (k + l)) + l + L < n * g := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have h1 : n * ((2 * m + 1) * l - L / 8) ≤ n * g := mul_le_mul_of_nonneg_left hg hn0.le
  have h2 : m * k ≤ m * (l / 2 - a) := mul_le_mul_of_nonneg_left (by linarith) hm0
  have h2' : 0 ≤ (m - 1) * a := mul_nonneg (by linarith) ha
  have h3 : a + m * k ≤ m * l / 2 := by linarith
  have h4 : n * (a + m * k) ≤ n * (m * l / 2) := mul_le_mul_of_nonneg_left h3 hn0.le
  have h5 : (1 + n / 8) * L < (1 + n / 8) * ((2 * m + 5) * l) :=
    mul_lt_mul_of_pos_left hL (by linarith)
  have h6 : 0 ≤ l * ((n - 17) * (m / 4 + 3 / 8) + 9 / 4 * m + 3 / 8) := by
    apply mul_nonneg hl.le
    have : 0 ≤ (n - 17) * (m / 4 + 3 / 8) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

/-- The inequality for one `m` with `1 ≤ m` and `c₁^(2m+1) ≤ c₂ < c₁^(2m+5)`. -/
lemma IQ_core (S : Finset ℕ) (n K : ℕ) (hn : 17 ≤ n) (hK : 1 ≤ K) (c₁ c₂ : ℕ)
    (h2 : 2 ≤ c₁) (hL : 4 * K ^ 2 ≤ c₁)
    (hS₁ : c₁.primeFactors ⊆ S)
    (hshare : ∀ p ∈ S, (c₁.factorization p : ℝ) * Real.log p / Real.log c₁
        - 1 / ((8 * (S.card + 1) : ℕ) : ℝ) ≤
      (c₂.factorization p : ℝ) * Real.log p / Real.log c₂)
    (m : ℕ) (hm : 1 ≤ m) (hlo : c₁ ^ (2 * m + 1) ≤ c₂) (hhi : c₂ < c₁ ^ (2 * m + 5)) :
    (2 * (K * c₁) ^ m) ^ n * c₁ * c₂ < (Nat.gcd (c₁ ^ (2 * m + 1)) c₂) ^ n := by
  have hc₁0 : c₁ ≠ 0 := by omega
  have hc₁pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
  have hc₁R : (1 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 1 < c₁)
  have hc₂pos : 0 < c₂ := lt_of_lt_of_le (pow_pos (by omega) _) hlo
  have hc₂0 : c₂ ≠ 0 := hc₂pos.ne'
  have hc₂R : (0 : ℝ) < (c₂ : ℝ) := by exact_mod_cast hc₂pos
  have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hl : 0 < Real.log (c₁ : ℝ) := Real.log_pos hc₁R
  -- the size of `log c₂` against `log c₁`
  have hLlo : (2 * (m : ℝ) + 1) * Real.log (c₁ : ℝ) ≤ Real.log (c₂ : ℝ) := by
    have h : ((c₁ : ℝ)) ^ (2 * m + 1) ≤ (c₂ : ℝ) := by exact_mod_cast hlo
    have h' := Real.log_le_log (pow_pos hc₁pos _) h
    rw [Real.log_pow] at h'
    push_cast at h'
    exact h'
  have hLhi : Real.log (c₂ : ℝ) < (2 * (m : ℝ) + 5) * Real.log (c₁ : ℝ) := by
    have h : (c₂ : ℝ) < ((c₁ : ℝ)) ^ (2 * m + 5) := by exact_mod_cast hhi
    have h' := Real.log_lt_log hc₂R h
    rw [Real.log_pow] at h'
    push_cast at h'
    exact h'
  have hLpos : 0 < Real.log (c₂ : ℝ) := lt_of_lt_of_le (by positivity) hLlo
  -- `c₁ ≥ 4 K^2`
  have hak : 2 * Real.log 2 + 2 * Real.log (K : ℝ) ≤ Real.log (c₁ : ℝ) := by
    have h : (2 : ℝ) ^ 2 * (K : ℝ) ^ 2 ≤ (c₁ : ℝ) := by
      have : ((4 * K ^ 2 : ℕ) : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hL
      push_cast at this
      linarith
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h'
    push_cast at h'
    exact h'
  -- the gcd and its factorization
  have hpow0 : c₁ ^ (2 * m + 1) ≠ 0 := pow_ne_zero _ hc₁0
  have hg0 : Nat.gcd (c₁ ^ (2 * m + 1)) c₂ ≠ 0 :=
    (Nat.gcd_pos_of_pos_right _ hc₂pos).ne'
  have hgR : (0 : ℝ) < ((Nat.gcd (c₁ ^ (2 * m + 1)) c₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right _ hc₂pos
  have hgsub : (Nat.gcd (c₁ ^ (2 * m + 1)) c₂).primeFactors ⊆ c₁.primeFactors := by
    have h := Nat.primeFactors_mono (Nat.gcd_dvd_left (c₁ ^ (2 * m + 1)) c₂) hpow0
    rwa [Nat.primeFactors_pow _ (by omega)] at h
  have hlg := IQ_log_eq_sum (Nat.gcd (c₁ ^ (2 * m + 1)) c₂) hg0 c₁.primeFactors hgsub
  have hll := IQ_log_eq_sum c₁ hc₁0 c₁.primeFactors (Finset.Subset.refl _)
  have hfac : ∀ p, (Nat.gcd (c₁ ^ (2 * m + 1)) c₂).factorization p
      = min ((2 * m + 1) * c₁.factorization p) (c₂.factorization p) := by
    intro p
    rw [Nat.factorization_gcd hpow0 hc₂0, Finsupp.inf_apply, Nat.factorization_pow]
    simp
  have hεpos : (0 : ℝ) < 1 / ((8 * (S.card + 1) : ℕ) : ℝ) := by positivity
  have hεS : (S.card : ℝ) * (1 / ((8 * (S.card + 1) : ℕ) : ℝ)) ≤ 1 / 8 := by
    have h : (1 / ((8 * (S.card + 1) : ℕ) : ℝ)) * (8 * ((S.card : ℝ) + 1)) = 1 := by
      push_cast
      field_simp
    linarith
  -- one prime of `c₁`
  have hterm : ∀ p ∈ c₁.primeFactors,
      (2 * (m : ℝ) + 1) * ((c₁.factorization p : ℝ) * Real.log (p : ℝ))
        - Real.log (c₂ : ℝ) * (1 / ((8 * (S.card + 1) : ℕ) : ℝ))
      ≤ ((Nat.gcd (c₁ ^ (2 * m + 1)) c₂).factorization p : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
    have hv : 0 ≤ (c₁.factorization p : ℝ) * Real.log (p : ℝ) := by positivity
    have hLe : 0 ≤ Real.log (c₂ : ℝ) * (1 / ((8 * (S.card + 1) : ℕ) : ℝ)) :=
      mul_nonneg hLpos.le hεpos.le
    rw [hfac p]
    rcases min_choice ((2 * m + 1) * c₁.factorization p) (c₂.factorization p) with h | h
    · rw [h, Nat.cast_mul (2 * m + 1) (c₁.factorization p)]
      have hc : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
      rw [hc]
      linarith
    · rw [h]
      have hs := hshare p (hS₁ hp)
      have h1 : (c₁.factorization p : ℝ) * Real.log (p : ℝ) / Real.log (c₁ : ℝ)
            * Real.log (c₂ : ℝ)
          - 1 / ((8 * (S.card + 1) : ℕ) : ℝ) * Real.log (c₂ : ℝ)
          ≤ (c₂.factorization p : ℝ) * Real.log (p : ℝ) := by
        have h1' := mul_le_mul_of_nonneg_right hs hLpos.le
        rw [div_mul_cancel₀ _ hLpos.ne'] at h1'
        linarith
      have h2' : (2 * (m : ℝ) + 1) * ((c₁.factorization p : ℝ) * Real.log (p : ℝ))
          ≤ (c₁.factorization p : ℝ) * Real.log (p : ℝ) / Real.log (c₁ : ℝ)
            * Real.log (c₂ : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hl]
        have h3 := mul_le_mul_of_nonneg_left hLlo hv
        linarith
      linarith
  -- sum over the primes of `c₁`
  have hsum : (2 * (m : ℝ) + 1) * Real.log (c₁ : ℝ) - Real.log (c₂ : ℝ) / 8
      ≤ Real.log ((Nat.gcd (c₁ ^ (2 * m + 1)) c₂ : ℕ) : ℝ) := by
    rw [hlg]
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hll, Finset.sum_const, nsmul_eq_mul] at h1
    have hcard : (c₁.primeFactors.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hS₁
    have hLe : 0 ≤ Real.log (c₂ : ℝ) * (1 / ((8 * (S.card + 1) : ℕ) : ℝ)) :=
      mul_nonneg hLpos.le hεpos.le
    have h8 : (c₁.primeFactors.card : ℝ)
        * (Real.log (c₂ : ℝ) * (1 / ((8 * (S.card + 1) : ℕ) : ℝ))) ≤ Real.log (c₂ : ℝ) / 8 := by
      have ha := mul_le_mul_of_nonneg_right hcard hLe
      have hb := mul_le_mul_of_nonneg_left hεS hLpos.le
      linarith
    linarith
  -- the real inequality
  have hfin := IQ_real (n : ℝ) (m : ℝ) (Real.log (c₁ : ℝ)) (Real.log (c₂ : ℝ)) (Real.log 2)
    (Real.log (K : ℝ)) (Real.log ((Nat.gcd (c₁ ^ (2 * m + 1)) c₂ : ℕ) : ℝ))
    (by exact_mod_cast hn) (by exact_mod_cast hm) hl (Real.log_nonneg (by norm_num)) hak hLhi hsum
  -- exponentiate
  have e1 : Real.log ((2 * ((K : ℝ) * (c₁ : ℝ)) ^ m) ^ n * (c₁ : ℝ) * (c₂ : ℝ))
      = (n : ℝ) * (Real.log 2 + (m : ℝ) * (Real.log (K : ℝ) + Real.log (c₁ : ℝ)))
        + Real.log (c₁ : ℝ) + Real.log (c₂ : ℝ) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity)]
  have e2 : Real.log (((Nat.gcd (c₁ ^ (2 * m + 1)) c₂ : ℕ) : ℝ) ^ n)
      = (n : ℝ) * Real.log ((Nat.gcd (c₁ ^ (2 * m + 1)) c₂ : ℕ) : ℝ) := Real.log_pow _ _
  have hreal : (2 * ((K : ℝ) * (c₁ : ℝ)) ^ m) ^ n * (c₁ : ℝ) * (c₂ : ℝ)
      < ((Nat.gcd (c₁ ^ (2 * m + 1)) c₂ : ℕ) : ℝ) ^ n := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), e1, e2]
    exact hfin
  exact_mod_cast hreal

/-- LEMMA `ineq`: the final inequality. -/
lemma ineq (S : Finset ℕ) (n K : ℕ) (hn : 17 ≤ n) (hK : 1 ≤ K) (c₁ c₂ : ℕ)
    (h2 : 2 ≤ c₁) (hL : 4 * K ^ 2 ≤ c₁) (h5 : c₁ ^ 5 ≤ c₂)
    (hS₁ : c₁.primeFactors ⊆ S) (hS₂ : c₂.primeFactors ⊆ S)
    (hshare : ∀ p ∈ S, (c₁.factorization p : ℝ) * Real.log p / Real.log c₁
        - 1 / ((8 * (S.card + 1) : ℕ) : ℝ) ≤
      (c₂.factorization p : ℝ) * Real.log p / Real.log c₂) :
    ∃ m : ℕ, ∀ m' : ℕ, (m' = m ∨ m' = m + 1) →
      (2 * (K * c₁) ^ m') ^ n * c₁ * c₂ < (Nat.gcd (c₁ ^ (2 * m' + 1)) c₂) ^ n := by
  have _hS₂ := hS₂
  have hc₁1 : 1 < c₁ := by omega
  have hc₂0 : c₂ ≠ 0 := (lt_of_lt_of_le (pow_pos (by omega) 5) h5).ne'
  have hk5 : 5 ≤ Nat.log c₁ c₂ := Nat.le_log_of_pow_le hc₁1 h5
  have hklo : c₁ ^ Nat.log c₁ c₂ ≤ c₂ := Nat.pow_log_le_self c₁ hc₂0
  have hkhi : c₂ < c₁ ^ (Nat.log c₁ c₂ + 1) := Nat.lt_pow_succ_log_self hc₁1 c₂
  have hmono : ∀ a b : ℕ, a ≤ b → c₁ ^ a ≤ c₁ ^ b := fun a b h =>
    Nat.pow_le_pow_right (by omega) h
  refine ⟨(Nat.log c₁ c₂ - 3) / 2, ?_⟩
  intro m' hm'
  apply IQ_core S n K hn hK c₁ c₂ h2 hL hS₁ hshare m'
  · omega
  · exact le_trans (hmono _ _ (by omega)) hklo
  · exact lt_of_lt_of_le hkhi (hmono _ _ (by omega))

end IQ

/-- Selection (proved from `cell` and `ineq`): an infinite set of `S`-units contains two members
violating the bound of `pair`. -/
theorem sel (S : Finset ℕ) (T : Set ℕ) (hT : T.Infinite) (hS : ∀ c ∈ T, c.primeFactors ⊆ S)
    (n K : ℕ) (hn : 17 ≤ n) (hK : 1 ≤ K) :
    ∃ c₁ ∈ T, ∃ c₂ ∈ T, ∃ m : ℕ, ∀ m' : ℕ, (m' = m ∨ m' = m + 1) →
      (2 * (K * c₁) ^ m') ^ n * c₁ * c₂ < (Nat.gcd (c₁ ^ (2 * m' + 1)) c₂) ^ n := by
  obtain ⟨c₁, h1, c₂, h2, h2le, hL, h5, hsh⟩ :=
    cell S T hT hS (8 * (S.card + 1)) (4 * K ^ 2) (by positivity)
  obtain ⟨m, hm⟩ := ineq S n K hn hK c₁ c₂ h2le hL h5 (hS c₁ h1) (hS c₂ h2) hsh
  exact ⟨c₁, h1, c₂, h2, m, hm⟩

/-- The S-unit theorem over `ℚ` in the form of `H1`. -/
theorem main : OMA.R_mo_471583_R1_H2_R1_Aux._ABC_R1.H1 := by
  intro S
  by_contra hfin
  have hinf : {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      (p.1 * p.2 * (p.1 + p.2)).primeFactors ⊆ S}.Infinite := hfin
  obtain ⟨n, hnge, hnp⟩ := Nat.exists_infinite_primes (max 17 (S.sup id + 1))
  have hn17 : 17 ≤ n := le_trans (le_max_left _ _) hnge
  have hnS : n ∉ S := by
    intro h
    have h1 : n ≤ S.sup id := Finset.le_sup (f := id) h
    have h2 : S.sup id + 1 ≤ n := le_trans (le_max_right _ _) hnge
    omega
  obtain ⟨K, P, Q, hsys⟩ := pkg n hnp
  obtain ⟨A, B, G, hA, hB, hG, hcong, hGinf⟩ := fam S n hnp.pos hinf
  obtain ⟨c₁, hc₁, c₂, hc₂, m, hm⟩ :=
    sel S ((fun q : ℕ × ℕ => A * q.1 ^ n + B * q.2 ^ n) '' G) hGinf
      (by rintro c ⟨q, hq, rfl⟩; exact (hG q hq).2.2.2) n K hn17 hsys.one_le
  obtain ⟨q₁, hq₁, rfl⟩ := hc₁
  obtain ⟨q₂, hq₂, rfl⟩ := hc₂
  obtain ⟨h1y, h1z, h1c, h1S⟩ := hG q₁ hq₁
  obtain ⟨h2y, h2z, h2c, -⟩ := hG q₂ hq₂
  have hc₁pos : A * q₁.1 ^ n + B * q₁.2 ^ n ≠ 0 := by
    have := Nat.mul_pos hA (pow_pos h1y n)
    omega
  have hnc : ¬ n ∣ A * q₁.1 ^ n + B * q₁.2 ^ n := fun hdvd =>
    hnS (h1S (Nat.mem_primeFactors.mpr ⟨hnp, hdvd, hc₁pos⟩))
  obtain ⟨m', hm', hle⟩ := pair n K P Q hnp hsys A B q₁.1 q₁.2 q₂.1 q₂.2 hA hB h1y h1z h2y h2z
    h1c h2c hnc
    (fun p hp hp1 _ => hcong q₁ hq₁ q₂ hq₂ p
      (h1S (Nat.mem_primeFactors.mpr ⟨hp, hp1, hc₁pos⟩)) hp) m
  exact absurd (hm m' hm') (not_lt.mpr hle)

end OMA.R_mo_471583_R1_H2_R1_Aux._ABCSUnit

theorem OMA.R_mo_471583_R1_H2_R1_Aux._abc_h1_sol : OMA.R_mo_471583_R1_H2_R1_Aux._ABC_R1.H1 := OMA.R_mo_471583_R1_H2_R1_Aux._ABCSUnit.main


/-!
Reduction `ABC.abc.R1.H2.R3` of the Frey-curve formulation of the ABC conjecture
(`Y^2 + 27 z^2 = 4 X^3`).

Unconditionally proves:
1. Reduction of `ε > 0` to `0 < ε ≤ 1` (since `rad(z) ≥ 1`, larger `ε` only weakens the bound).
2. `2 ≤ X` (from `4 X^3 = Y^2 + 27 z^2 ≥ 27`).
3. Elimination of `Y = 0` for `B ≥ 2` (`2 < rad(z)`): if `Y = 0`, then `27 z^2 = 4 X^3` with
   `Coprime X z` forces `X = 3, z = 2`, giving `rad(z) = 2`.
4. Sign symmetry `(Y, r, s, t) ↦ (-Y, -r, -s, -t)` reduces WLOG to `0 < Y`.

Splits the remaining `0 < ε ≤ 1`, `2 ≤ X`, `0 < Y` frontier by parity of `z`:
- `H1`: Even `z`.
- `H2`: Odd `z`.
-/

-- Reduction ABC.abc.R1.H2.R3 of step ABC.abc.R1.H2
-- Credit: @danwahl

namespace OMA.R_mo_471583_R1_H2_R1_Aux._ABC_H2R3

private lemma radical_pos {z : ℕ} : 1 ≤ _root_.OMA.S_mo_471583.radical z := by
  have hne : _root_.OMA.S_mo_471583.radical z ≠ 0 := by
    simp only [_root_.OMA.S_mo_471583.radical]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).ne_zero
  omega

private lemma elim_Y_zero {X z : ℕ} (hcop : X.Coprime z)
    (hB : 2 < _root_.OMA.S_mo_471583.radical z) (heq : (0 : ℤ) ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3) :
    False := by
  have heq_nat : 27 * z ^ 2 = 4 * X ^ 3 := by exact_mod_cast (by linarith : (27 : ℤ) * z ^ 2 = 4 * X ^ 3)
  have h3X3 : 3 ∣ 4 * X ^ 3 := ⟨9 * z ^ 2, by omega⟩
  have h3X : 3 ∣ X := by
    have hcop34 : Nat.Coprime 3 4 := by decide
    exact (Nat.prime_three.dvd_of_dvd_pow (hcop34.dvd_of_dvd_mul_left h3X3))
  rcases h3X with ⟨u, rfl⟩
  have hu : z ^ 2 = 4 * u ^ 3 := by nlinarith
  have hu_dvd_z2 : u ∣ z ^ 2 := ⟨4 * u ^ 2, by nlinarith⟩
  have hu_cop : u.Coprime z := (Nat.coprime_mul_iff_left.mp hcop).2
  have hu_cop2 : u.Coprime (z ^ 2) := hu_cop.pow_right 2
  have hu1 : u = 1 := by
    have hg : u ∣ Nat.gcd u (z ^ 2) := Nat.dvd_gcd (dvd_refl u) hu_dvd_z2
    rw [hu_cop2.gcd_eq_one] at hg
    exact Nat.eq_one_of_dvd_one hg
  subst hu1
  have hz2 : z = 2 := by nlinarith
  subst hz2
  have hrad2 : _root_.OMA.S_mo_471583.radical 2 = 2 := by
    simp [_root_.OMA.S_mo_471583.radical, Nat.Prime.primeFactors Nat.prime_two]
  omega

/-- Even `z`, `0 < ε ≤ 1`, `2 ≤ X`, `0 < Y`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    2 ≤ X → 0 < z → Even z → 0 < Y → X.Coprime z → B < _root_.OMA.S_mo_471583.radical z →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    2 * (X : ℝ) ≤ ((_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε)) ^ 2

/-- Odd `z`, `0 < ε ≤ 1`, `2 ≤ X`, `0 < Y`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    2 ≤ X → 0 < z → Odd z → 0 < Y → X.Coprime z → B < _root_.OMA.S_mo_471583.radical z →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    2 * (X : ℝ) ≤ ((_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε)) ^ 2

theorem main : H1 → H2 → OMA.R_mo_471583_R1_H2_R1_Aux._ABC_R1.H2 := by
  intro h1 h2 ε hε
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  obtain ⟨B1, hB1⟩ := h1 ε' hε'_pos hε'_le1
  obtain ⟨B2, hB2⟩ := h2 ε' hε'_pos hε'_le1
  refine ⟨max B1 (max B2 2), ?_⟩
  intro X z Y hz hcop hrad heq hroots
  have hrad_ge1 : (1 : ℝ) ≤ (_root_.OMA.S_mo_471583.radical z : ℝ) := by exact_mod_cast radical_pos (z := z)
  have hmono : ((_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε')) ^ 2 ≤ ((_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε)) ^ 2 := by
    have hpow : (_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε') ≤ (_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hrad_ge1 (by linarith)
    have hnn : 0 ≤ (_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε') := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hX2 : 2 ≤ X := by
    have h1' : (27 : ℤ) ≤ 4 * (X : ℤ) ^ 3 := by nlinarith [sq_nonneg Y]
    by_contra hlt
    have hcases : X = 0 ∨ X = 1 := by omega
    rcases hcases with rfl | rfl <;> norm_num at h1'
  have hYne : Y ≠ 0 := by
    intro hY0
    subst hY0
    exact elim_Y_zero hcop (by omega) heq
  have hpos_case : ∀ Y' : ℤ, 0 < Y' →
      Y' ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
      (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y') →
      2 * (X : ℝ) ≤ ((_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε')) ^ 2 := by
    intro Y' hY' heq' hroots'
    rcases Nat.even_or_odd z with hev | hodd
    · exact hB1 X z Y' hX2 hz hev hY' hcop (by omega) heq' hroots'
    · exact hB2 X z Y' hX2 hz hodd hY' hcop (by omega) heq' hroots'
  refine le_trans ?_ hmono
  rcases lt_or_gt_of_ne hYne with hneg | hpos
  · obtain ⟨r, s, t, hsum, hsym, hprod⟩ := hroots
    exact hpos_case (-Y) (by omega) (by linarith [show (-Y) ^ 2 = Y ^ 2 by ring])
      ⟨-r, -s, -t, by linarith, by linarith, by linarith⟩
  · exact hpos_case Y hpos heq hroots

end OMA.R_mo_471583_R1_H2_R1_Aux._ABC_H2R3


-- Reused by lts-wiki: OMA.R_mo_471583_R1_H2_R1_Aux._ABC_H2R3.H2 states the same proposition as OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R2.H2,
-- solved in proofs/ABC.abc.variants.lt_constant_mul.R1.H2.R2.H2.lean (LTS c808956). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c808956a075f7791e1748f4bafeb57b167fd0934/proofs/ABC.abc.variants.lt_constant_mul.R1.H2.R2.H2.lean (via LTS Wiki)

-- Step ABC.abc.variants.lt_constant_mul.R1.H2.R2.H2: hypothesis H2 of reduction ABC.abc.variants.lt_constant_mul.R1.H2.R2
-- Credit: @granaria

theorem OMA.R_mo_471583_R1_H2_R1_Aux._abc_h2r3h2_sol : OMA.R_mo_471583_R1_H2_R1_Aux._ABC_H2R3.H2 := by
  intro ε _ _
  refine ⟨0, fun X z Y _ _ hz _ _ _ heq hcube => ?_⟩
  rcases hcube with ⟨r, s, t, hsum, _, hprod⟩
  rcases hz with ⟨k, rfl⟩
  have heven : 2 ∣ Y := by
    rw [← hprod]
    have hpar : 2 ∣ r ∨ 2 ∣ s ∨ 2 ∣ t := by omega
    rcases hpar with hr | hs | ht
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr s) t
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs r) t
    · exact dvd_mul_of_dvd_right ht (r * s)
  rcases heven with ⟨m, rfl⟩
  exfalso
  have hmod : ((2 * m) ^ 2 + 27 * ((2 * k + 1 : ℕ) : ℤ) ^ 2) % 2 = (4 * (X : ℤ) ^ 3) % 2 :=
    congrArg (· % 2) heq
  push_cast at hmod
  have h1 : ((2 * m) ^ 2 + 27 * (2 * (k : ℤ) + 1) ^ 2) % 2 = 1 := by
    have : (2 * m) ^ 2 + 27 * (2 * (k : ℤ) + 1) ^ 2 =
        2 * (2 * m ^ 2 + 54 * (k : ℤ) ^ 2 + 54 * (k : ℤ) + 13) + 1 := by ring
    rw [this]
    omega
  have h2 : (4 * (X : ℤ) ^ 3) % 2 = 0 := by
    have : 4 * (X : ℤ) ^ 3 = 2 * (2 * (X : ℤ) ^ 3) := by ring
    rw [this]
    omega
  omega


-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/ABC, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
Shallow <=4-hypothesis reduction (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.ABC.Basic ===
section
section
namespace OAI.NumberTheory.ABC
public def radical (n : ℕ) : ℕ := n.primeFactors.prod id
public def Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.ABC.Scale ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
public structure Scale where
  S : ℝ
  hS : 10 ^ 10 ≤ S
  n : ℕ
  hn : 1 ≤ n
namespace Scale
variable (σ : Scale)
public def Cstar : ℝ := σ.S ^ 2
public def rho : ℝ := 1 / σ.S ^ 3
public def zeta : ℝ := 1 / σ.S
public def B : ℝ := σ.S ^ 200
public def mstar : ℕ := ⌈Real.exp (100 * σ.n * σ.B)⌉₊
public def separation : ℝ := 1 + 64 * σ.mstar / σ.zeta
public def N : ℕ := ⌈Real.exp (1000 * σ.n * σ.B)⌉₊
public def gamma : ℝ := 1 / σ.S ^ 3
public def a : ℝ := 1 / σ.S ^ 7
public def beta : ℝ := 1 / σ.S ^ 10
public def lam : ℝ := 1 / σ.S ^ 5
public def kappa : ℝ := σ.S ^ 11
public def cmask : ℝ := σ.S ^ 20
end Scale
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.ABC.Seed ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
public structure Seed (σ : Scale) where
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ σ.n
  k : ℝ
  k_lo : Real.exp (σ.S ^ 225) ≤ k
  z : Fin σ.N → Axis → ℤ
  H : Fin σ.N → ℝ
  H_ge_sq : ∀ i, k ^ 2 ≤ H i
  H_ge_log : ∀ i, k * Real.log (Fintype.card Axis) ≤ H i
  H_sep : ∀ i j, i < j → σ.separation * H i ≤ H j
  small : ∀ i x, |(z i x : ℝ)| ≤ Real.exp (2 * H i / k)
public instance inst_OAI_NumberTheory_ABC_Seed_axisFin_0 : {σ : OAI.NumberTheory.ABC.Scale} → (self : OAI.NumberTheory.ABC.Seed σ) → Fintype self.Axis := @OAI.NumberTheory.ABC.Seed.axisFin
public instance inst_OAI_NumberTheory_ABC_Seed_axisDec_1 : {σ : OAI.NumberTheory.ABC.Scale} → (self : OAI.NumberTheory.ABC.Seed σ) → DecidableEq self.Axis := @OAI.NumberTheory.ABC.Seed.axisDec
public instance inst_OAI_NumberTheory_ABC_Seed_axisNe_2 : ∀ {σ : OAI.NumberTheory.ABC.Scale} (self : OAI.NumberTheory.ABC.Seed σ), Nonempty self.Axis := @OAI.NumberTheory.ABC.Seed.axisNe
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical TensorProduct
public class System (P : Type*) (K : outParam (Type*)) [outParam (Field K)] where
  abv : P → AbsoluteValue K ℝ
  IsArch : P → Prop
  nonarch (v : P) : ¬ IsArch v → IsNonarchimedean (abv v)
  mean : (P → ℝ) → ℝ
  light : (P → ℝ) → Prop
export System (abv IsArch mean)
variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
public abbrev Light (f : P → ℝ) : Prop := System.light f
public def arch (v : P) (c : ℝ) : ℝ := if IsArch v then c else 0
public class Laws (P : Type*) {K : outParam (Type*)} [outParam (Field K)] [outParam (System P K)] : Prop where
  light_arch (c : ℝ) : Light fun v : P => arch v c
  light_log (x : K) : Light fun v : P => log (abv v x)
  light_of_le {f g : P → ℝ} (hg : Light g)
    (h : ∀ v, |f v| ≤ |g v|) : Light f
  light_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    Light fun v => f v + g v
  light_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    Light fun v => c * f v
  mean_arch (c : ℝ) : mean (fun v : P => arch v c) = c
  product_formula (x : K) : mean (fun v : P => log (abv v x)) = 0
  mean_mono {f g : P → ℝ} (hf : Light f) (hg : Light g)
    (h : ∀ v, f v ≤ g v) : mean f ≤ mean g
  mean_add {f g : P → ℝ} (hf : Light f) (hg : Light g) :
    mean (fun v => f v + g v) = mean f + mean g
  mean_mul (c : ℝ) {f : P → ℝ} (hf : Light f) :
    mean (fun v => c * f v) = c * mean f
public structure IsSeminorm (v : P) (g : V → ℝ) : Prop where
  nonneg (x) : 0 ≤ g x
  add_le (x y) : g (x + y) ≤ g x + g y
  smul (a : K) (x) : g (a • x) = abv v a * g x
  nonarch : ¬ IsArch v → IsNonarchimedean g
public structure IsGauge (v : P) (g : V → ℝ) : Prop extends IsSeminorm v g where
  bound (f : V →ₗ[K] K) : ∃ C : ℝ, ∀ x, abv v (f x) ≤ C * g x
public structure Good (g : P → V → ℝ) : Prop where
  seminorm (v) : IsSeminorm v (g v)
  upper (x) : ∃ E, Light E ∧ ∀ v, g v x ≤ exp (E v)
  lower (f : V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x, abv v (f x) ≤ exp (E v) * g v x
public def height (g : P → V → ℝ) (x : V) : ℝ := mean fun v => log (g v x)
variable {ι : Type*}
public def frameCost [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b a : Basis ι K V) : ℝ :=
  (∑ i, log (g (a i))) - log (abv v (b.det a))
public def logDet [Fintype ι] [DecidableEq ι] (v : P) (g : V → ℝ)
    (b : Basis ι K V) : ℝ :=
  ⨅ a, frameCost v g b a
public def cost (g : P → V → ℝ) : ℝ :=
  if _ : FiniteDimensional K V then mean fun v => logDet v (g v) (Module.finBasis K V)
  else 0
public def sup (v : P) (x : ι → K) : ℝ := ⨆ i, abv v (x i)
public def test (v : P) (f : V →ₗ[K] (ι → K)) (x : V) : ℝ := sup v (f x)
public def quotient (g : V → ℝ) (p : V →ₗ[K] W) (y : W) : ℝ :=
  sInf (g '' {x | p x = y})
public def copies (g : V → ℝ) (x : ι → V) : ℝ := ⨆ i, g (x i)
public def tensor (v : P) (g : V → ℝ) (h : W → ℝ) (z : V ⊗[K] W) : ℝ :=
  sSup { a | ∃ r, IsSeminorm v r ∧ (∀ x y, r (x ⊗ₜ y) ≤ g x * h y) ∧ r z = a }
public def dual (v : P) (g : V → ℝ) (f : V →ₗ[K] K) : ℝ :=
  ⨆ x, abv v (f x) / g x
public def Detect (g : P → V → ℝ) (E : P → ℝ) : Prop :=
  ∀ S : Submodule K V, S ≠ ⊥ →
    ∃ f : V →ₗ[K] K, (∃ x ∈ S, f x ≠ 0) ∧
      ∀ v, ∀ x ∈ S, abv v (f x) ≤ exp (E v) * g v x
end OAI.NumberTheory.Transcendence.Arith.Gauge
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Place.Defs ===
section
section
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace OAI.NumberTheory.Transcendence.Arith
variable (K : Type*) [Field K] [NumberField K]
public abbrev FinPlace := HeightOneSpectrum (𝓞 K)
public inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)
variable {K}
variable {L : Type*} [Field L] [NumberField L]
namespace FinPlace
variable (v : FinPlace K)
public def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩
lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _
lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff
lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]
lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]
lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm
public abbrev place : Place K := .fin v
public def e : ℕ := v.asIdeal.ramificationIdx ℤ
public def f : ℕ := v.asIdeal.inertiaDeg ℤ
public def deg : ℕ := v.e * v.f
lemma e_pos : 0 < v.e := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.ramificationIdx_pos ..
lemma f_pos : 0 < v.f := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..
lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos
public def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v
lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm
lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
public def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩
  add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)
lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'
lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'
public def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w
omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl
omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl
@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm
end FinPlace
public abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}
variable {p : ℕ}
namespace PPlace
public def place (v : PPlace K p) : Place K := .fin v.val
public def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩
end PPlace
namespace Place
variable (v : Place K)
public def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv
public def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg
public def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime
public def IsInf : Prop := v.base = none
public def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)
section
variable (w : InfinitePlace K) (z : FinPlace K)
@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.place_eq : z.place = fin z := rfl
end
lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos
lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity
lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean
public def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)
omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl
@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]
@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]
end Place
lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x
namespace Place
variable (v : Place K)
lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)
public structure Completion where
  toRaw : AbsoluteValue.Completion v.abv
public def completionEquivRaw : v.Completion ≃ v.abv.Completion where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl
public instance : NormedField v.Completion :=
  letI : NormedField v.Completion := fast_instance% v.completionEquivRaw.normedField
  let e : v.Completion ≃+* v.abv.Completion :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K v.abv.Completion)
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K v.abv.Completion q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K v.abv.Completion q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }
public def completionEquiv : v.Completion ≃+* v.abv.Completion :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
public instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K v.abv.Completion)).toAlgebra with
    smul := fun x y => (⟨algebraMap K v.abv.Completion x⟩ : v.Completion) * y }
public instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective
lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl
public instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance
@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)
lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : v.abv.Completion ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩
public instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩
lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b
public instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
public instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)
section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)
include hf
omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)
public def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom
lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry
@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)
@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0
end
end Place
namespace PPlace
variable (v : PPlace K p)
@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _
end PPlace
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Minima ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module (Basis finrank)
open scoped Classical
variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
public def lowSpan (S : Set V) (h : V → ℝ) (t : ℝ) : Submodule K V :=
  Submodule.span K {x ∈ S | h x ≤ t}
public def minimum (S : Set V) (h : V → ℝ) (i : ℕ) : ℝ :=
  sInf {t | i < finrank K (lowSpan K S h t)}
public structure DiscreteCost (S : Set V) (h : V → ℝ) : Prop where
  span : Submodule.span K S = ⊤
  finite (t : ℝ) : (h '' {x ∈ S | h x ≤ t}).Finite
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Gauge.NF ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Gauge
open Real
open Module (Basis finrank)
open scoped Classical
universe u v
variable {K : Type u} [Field K] [NumberField K]
public instance : System (Place K) K where
  abv := Place.abv
  IsArch := Place.IsInf
  nonarch := Place.isNonarchimedean
  mean f := ∑ᶠ v, v.weight * f v
  light := Function.HasFiniteSupport
@[simp] theorem abv_place (w : Place K) : abv w = w.abv := rfl
@[simp] theorem isArch_place (w : Place K) : IsArch w ↔ w.IsInf := Iff.rfl
theorem mean_place (f : Place K → ℝ) :
    mean f = ∑ᶠ w, w.weight * f w := rfl
theorem light_place (f : Place K → ℝ) :
    Light f ↔ Function.HasFiniteSupport f := Iff.rfl
variable {V : Type v}
public def ball (g : Place K → V → ℝ) (t : ℝ) : Set V :=
  {x | ∀ w, g w x ≤ exp (arch w t)}
theorem mem_ball {g : Place K → V → ℝ} {t : ℝ} {x : V} :
    x ∈ ball g t ↔ ∀ w, g w x ≤ exp (arch w t) := Iff.rfl
public structure Rounds (g : Place K → V → ℝ) (E : Place K → ℝ) : Prop where
  light : Light E
  nonneg (w) : 0 ≤ E w
  up (w : Place K) (hw : ¬ w.IsInf) (x : V) :
    ∃ a : K, g w x ≤ w.abv a ∧ w.abv a ≤ exp (E w) * g w x
variable [AddCommGroup V] [Module K V]
public abbrev minHeight (g : Place K → V → ℝ) : ℕ → ℝ := minimum K Set.univ (height g)
variable (K)
public def spanLoss : ℝ :=
  max 0 (sInf {t | 0 ≤ t ∧ ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    (∀ i, IsIntegral ℤ (b i)) ∧ ∀ w : NumberField.InfinitePlace K,
      (∑ i, w (b i)) ≤ exp t})
public def fieldLoss : ℝ :=
  100 + |log (NumberField.discr K)| / finrank ℚ K + spanLoss K
theorem spanLoss_nonneg : 0 ≤ spanLoss K := le_max_left ..
theorem fieldLoss_ge : 100 ≤ fieldLoss K :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (spanLoss_nonneg _)
variable {K}
public def loss (n : ℕ) (E : Place K → ℝ) : ℝ :=
  fieldLoss K + mean E + 4 * log ((n : ℝ) + 1)
public class ScalarCover : Prop where
  cover {K : Type u} [Field K] [NumberField K] {R : Place K → ℝ} (hR : Light R)
    (hfinite : ∀ w : Place K, ¬ w.IsInf → ∃ a : K, w.abv a = exp (R w))
    (hmean : fieldLoss K ≤ mean R) (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ a : K, a ≠ 0 ∧ ∀ w, w.abv (a - c w) ≤ exp (R w)
public class MinkowskiLaws : Prop where
  finite {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) (t : ℝ) :
    (ball g t).Finite
  height_le {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {t : ℝ} {x : V}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : height g x ≤ t
  represent {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (x : V) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E)
  discrete {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) :
    DiscreteCost K Set.univ (height g)
  sum_minHeight {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E)
  log_count {K : Type u} [Field K] [NumberField K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) {E : Place K → ℝ} (hE : Rounds g E)
    (t : ℝ) :
    |log (ball g t).ncard / finrank ℚ K -
        ∑ i ∈ Finset.range (finrank K V), max 0 (t - minHeight g i)| ≤
      finrank K V * loss (finrank K V) E
end OAI.NumberTheory.Transcendence.Arith.Gauge
end

-- === MOD: OAI.NumberTheory.ABC.Probes ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
open NumberField
open OAI.NumberTheory.Transcendence.Arith
public structure LooseProbeData (K : Type) [Field K] [NumberField K] (σ : Scale)
    (Label : Type := Fin σ.N) where
  Row : Type
  Col : Type
  Alt : Type
  [rowFin : Fintype Row]
  [colFin : Fintype Col]
  [altFin : Fintype Alt]
  [rowDec : DecidableEq Row]
  [colDec : DecidableEq Col]
  [altDec : DecidableEq Alt]
  [rowNe : Nonempty Row]
  [colNe : Nonempty Col]
  [altNe : Nonempty Alt]
  first : Alt
  another : ∃ l : Alt, l ≠ first
  halt : Fintype.card Alt ≤ σ.S
  h : Label → ℝ
  h_pos : ∀ i, 0 < h i
  probe : Label → Alt → Matrix Row Col (𝓞 K)
  upper : ∀ i l (v : Place K) r c,
    v.abv (probe i l r c : K) ≤ Real.exp (Gauge.arch v (3 * h i))
  disjoint : ∀ i l, l ≠ first → ∀ r c, probe i first r c ≠ 0 →
    ∀ c', probe i l r c' = 0
  aspect : Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col)
public instance inst_OAI_NumberTheory_ABC_LooseProbeData_rowFin_0 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → Fintype self.Row := @OAI.NumberTheory.ABC.LooseProbeData.rowFin
public instance inst_OAI_NumberTheory_ABC_LooseProbeData_colFin_1 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → Fintype self.Col := @OAI.NumberTheory.ABC.LooseProbeData.colFin
public instance inst_OAI_NumberTheory_ABC_LooseProbeData_altFin_2 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → Fintype self.Alt := @OAI.NumberTheory.ABC.LooseProbeData.altFin
public instance inst_LPD_rowDec : {K : Type} → [Field K] → [NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → DecidableEq self.Row := @OAI.NumberTheory.ABC.LooseProbeData.rowDec
public instance inst_LPD_colDec : {K : Type} → [Field K] → [NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → DecidableEq self.Col := @OAI.NumberTheory.ABC.LooseProbeData.colDec
public instance inst_LPD_altDec : {K : Type} → [Field K] → [NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label) → DecidableEq self.Alt := @OAI.NumberTheory.ABC.LooseProbeData.altDec
public instance inst_LPD_rowNe : ∀ {K : Type} [Field K] [NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label), Nonempty self.Row := @OAI.NumberTheory.ABC.LooseProbeData.rowNe
public instance inst_LPD_colNe : ∀ {K : Type} [Field K] [NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label), Nonempty self.Col := @OAI.NumberTheory.ABC.LooseProbeData.colNe
public instance inst_LPD_altNe : ∀ {K : Type} [Field K] [NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.LooseProbeData K σ Label), Nonempty self.Alt := @OAI.NumberTheory.ABC.LooseProbeData.altNe
variable {K : Type} [Field K] [NumberField K] {σ : Scale} {L L' : Type}
public def LooseProbeData.Saves (d : LooseProbeData K σ L) (i : L) : Prop :=
  ∃ f : Place K → ℝ, Gauge.Light f ∧
    Gauge.mean f ≤ -σ.zeta * d.h i ∧
    ∀ v, ∃ l, ∀ r c, v.abv (d.probe i l r c : K) ≤ Real.exp (f v)
public def LooseProbeData.restrict (d : LooseProbeData K σ L) (f : L' → L) : LooseProbeData K σ L' where
  h i := d.h (f i)
  h_pos i := d.h_pos (f i)
  probe i := d.probe (f i)
  upper i := d.upper (f i)
  disjoint i := d.disjoint (f i)
  __ := d
public structure LooseProbeData.Wins (d : LooseProbeData K σ) (i : Fin σ.N) : Prop where
  sep : ∀ j, j < i → σ.separation * d.h j ≤ d.h i
  saving : d.Saves i
public structure ProbeData (K : Type) [Field K] [NumberField K] (σ : Scale) extends
    LooseProbeData K σ where
  h_sep : ∀ i j, i < j → σ.separation * h i ≤ h j
  saving : ∀ i, toLooseProbeData.Saves i
theorem ProbeData.wins (d : ProbeData K σ) (i : Fin σ.N) : d.Wins i where
  sep j := d.h_sep j i
  saving := d.saving i
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Vec ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
public structure W (p s : ℕ) (R : Type*) where
  slot : Fin s → R
namespace W
variable {p s : ℕ} {R S : Type*}
 theorem ext {x y : W p s R} (h : ∀ j, x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)
public def slotEquiv : W p s R ≃ (Fin s → R) :=
  ⟨slot, mk, fun _ => rfl, fun _ => rfl⟩
public def mathEquiv : W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot, fun x => mk fun j => x.coeff j, fun _ => rfl, fun _ => rfl⟩
variable [Fact p.Prime] [CommRing R] [CommRing S]
public noncomputable def setup : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y } :=
  Classical.choose (show ∃ _ : { _c : CommRing (W p s R) //
    letI := _c
    (∀ x y : W p s R, mathEquiv (x + y) = mathEquiv x + mathEquiv y) ∧
    ∀ x y : W p s R, mathEquiv (x * y) = mathEquiv x * mathEquiv y }, True from ⟨⟨mathEquiv.commRing, fun _ _ => rfl, fun _ _ => rfl⟩, trivial⟩)
public instance : CommRing (W p s R) := setup.val
public def mathRingEquiv : W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2
public def ofFull : WittVector p R →+* W p s R :=
  mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)
@[simp] theorem slot_ofFull (x : WittVector p R) (j : Fin s) :
    (ofFull x).slot j = x.coeff j := rfl
theorem ofFull_surjective : Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)
public def ofDesc (f : W p s R → S) (g : WittVector p R →+* S)
    (h : ∀ x, f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull, h, map_one]
  map_zero' := by rw [← map_zero ofFull, h, map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add, h, map_add, h, h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul, h, map_mul, h, h]
public def map {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f : R →+* S)))
    (by intro x; apply W.ext; intro j; simp)
public def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)
public def teich : R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }
public def trunc {t : ℕ} (h : t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)
public def Starts (n : ℕ) (x : W p s R) : Prop :=
  ∀ j : Fin s, j.val < n → x.slot j = 0
@[simp] theorem slot_zero (j : Fin s) : (0 : W p s R).slot j = 0 := by
  rw [← map_zero ofFull, slot_ofFull, WittVector.zero_coeff]
@[simp] theorem slot_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (x : W p s R) (j : Fin s) :
    (map f x).slot j = f (x.slot j) := rfl
theorem base_apply [NeZero s] (x : W p s R) : base x = x.slot 0 := rfl
@[simp] theorem slot_teich (r : R) (j : Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp
@[simp] theorem slot_trunc {t : ℕ} (h : t ≤ s) (x : W p s R) (j : Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl
end W
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Weight ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
variable {σ τ R : Type*} [CommSemiring R]
public def OnSupp (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support, P m
public def Deg (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m ≤ d) f
public def Low (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d ≤ Finsupp.weight w m) f
public def High (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d < Finsupp.weight w m) f
public def Homog (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m = d) f
public def coeffL (m : σ →₀ ℕ) : MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial τ R :=
  ((lcoeff (MvPolynomial τ R) m).restrictScalars R).comp (sumAlgEquiv R σ τ).toLinearMap
open Classical in
public def keep (P : (σ →₀ ℕ) → Prop) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv R :
    MvPolynomial σ R ≃ₗ[R] (σ →₀ ℕ) →₀ R)
  let g : ((σ →₀ ℕ) →₀ R) →ₗ[R] (σ →₀ ℕ) →₀ R :=
    { Finsupp.filterAddHom P with map_smul' := by intros; exact Finsupp.filter_smul }
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Witt.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Witt
open MvPolynomial
public abbrev WP (σ : Type*) (s : ℕ) (R : Type*) [CommSemiring R] :=
  MvPolynomial (σ × Fin s) R
variable {p s : ℕ} {σ τ R A : Type*} [CommRing R] [CommRing A]
public def wt (p : ℕ) (i : σ × Fin s) : ℝ := (p : ℝ) ^ i.2.val
public def scaledWt (p : ℕ) (v : σ → ℝ) (i : σ × Fin s) : ℝ :=
  v i.1 * wt p i
public def energy (p : ℕ) (i : σ × Fin s) : ℝ :=
  (i.2.val : ℝ) * wt p i
public def waeval [Algebra R A] (x : σ → W p s A) : WP σ s R →ₐ[R] A :=
  aeval fun i => (x i.1).slot i.2
public def wx (i : σ) : W p s (WP σ s R) :=
  W.mk fun j => X (i, j)
public def WDeg (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (d * (p:ℝ)^j.val) (x.slot j)
public def WLow (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Low w (d * (p:ℝ)^j.val) (x.slot j)
public def WHomog (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Homog w (d * (p:ℝ)^j.val) (x.slot j)
public def WEnergy (w : τ → ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (j.val * (p:ℝ)^j.val) (x.slot j)
variable [Fact p.Prime]
public def shift (z : σ → W p s R) : WP σ s R →ₐ[R] WP σ s R :=
  waeval fun i => W.map C (z i) + wx i
public def Jet (z : σ → W p s R) (d : ℝ) (f g : WP σ s R) : Prop :=
  High (wt p) d (shift z (f - g))
variable (p) in
public def coadd : WP σ s R →ₐ[R] MvPolynomial ((σ × Fin s) ⊕ (σ × Fin s)) R :=
  waeval fun i => W.map (rename Sum.inr) (wx (p := p) i) + W.map (rename Sum.inl) (wx i)
variable (p) in
public def invDeriv (m : σ × Fin s →₀ ℕ) : WP σ s R →ₗ[R] WP σ s R :=
  (coeffL m).comp (coadd p).toLinearMap
public def expandW : MvPolynomial σ (W p s R) →+* W p s (WP σ s R) :=
  eval₂Hom (W.map C) wx
end OAI.NumberTheory.ABC.Witt
end

-- === MOD: OAI.NumberTheory.ABC.Certificate ===
section
section
namespace OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Witt MvPolynomial
public def HasCert {σ I Alt Row Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Row] [DecidableEq Col]
    (z : I → σ → W p s K)
    (probe : I → Alt → Matrix Row Col K)
    (first : Alt) (target : I) (degree radius : ℝ) : Prop :=
  ∃ G : Matrix Col Row (WP σ s K),
    (∀ c r, Deg (wt p) degree (G c r)) ∧
    (∀ i ℓ c c', Jet (z i) radius
      ((G * (probe i first).map (C (σ := σ × Fin s))) c c')
      ((G * (probe i ℓ).map (C (σ := σ × Fin s))) c c')) ∧
    (∀ c c', Jet (z target) radius
      ((G * (probe target first).map (C (σ := σ × Fin s))) c c')
      ((1 : Matrix Col Col (WP σ s K)) c c'))
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.ABC.Obstruction ===
section
section
namespace OAI.NumberTheory.ABC
open NumberField Filter
public def Seed.Certified {σ : Scale} (seed : Seed σ) {K : Type} [Field K] [NumberField K]
    (T : ℕ) (d : ProbeData K σ) {p : ℕ} [Fact p.Prime]
    (red : 𝓞 K →+* ZMod p) : Prop :=
  ∀ target : Fin σ.N,
    HasCert
      (fun i x => (seed.z i x : Witt.W p seed.s (ZMod p)))
      (fun i l => (d.probe i l).map red)
      d.first target
      (σ.Cstar * T * (p : ℝ) ^ (seed.s - 1))
      (σ.rho * T * (p : ℝ) ^ (seed.s - 1))
public def Seed.GivesProbes {σ : Scale} (seed : Seed σ) (K : Type) [Field K] [NumberField K] :
    Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : ProbeData K σ,
      (∀ i, d.h i = T * seed.H i) ∧
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
          seed.Certified T d red
public def FiniteObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ) (K : Type) [Field K] [NumberField K],
    ¬ seed.GivesProbes K
end OAI.NumberTheory.ABC
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
section
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p
public abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val
public abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]
section
variable (p : Option Nat.Primes)
public instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
public instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance
public instance : CharZero (closureAt p) := by cases p <;> infer_instance
public instance : CharZero (completedAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
public instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance
public instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance
public instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance
lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance
lemma closureAt.denseRange_algebraMap : DenseRange (algebraMap (closureAt p) (completedAt p)) := by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe
end
public structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base
namespace Emb
variable {K L : Type*} [Field K] [Field L] (v : Emb K)
public def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom
lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl
public def abv : AbsoluteValue K ℝ := NumberField.place v.hom
@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl
@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]
lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..
public def arch (c : ℝ) : ℝ := if v.base = none then c else 0
@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]
lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl
lemma arch_le {c : ℝ} (h : 0 ≤ c) : v.arch c ≤ c := by
  unfold arch
  split
  · exact le_rfl
  · exact h
lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp
lemma arch_mono : Monotone v.arch := by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl
public def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩
section
variable (f : K →+* L) (w : Emb L)
@[simp] lemma base_comap : (w.comap f).base = w.base := rfl
lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl
lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl
@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl
@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl
end
public def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base
end Emb
end
namespace Emb
open Filter Topology
section
variable {ι : Type*} (l : Filter ι) [l.NeBot]
lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)
public def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose
lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h
lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx
end
open scoped BigOperators
section
variable {E F A : Type*} [Field E] [Field F] [Field A]
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩
lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]
lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]
end
variable (K : Type*) [Field K] [CharZero K]
public structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field
namespace Stage
variable {K}
public instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd
public instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩
public instance : Preorder (Stage K) := Preorder.lift field
public instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩
lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)
variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]
public def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose
lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x
variable [CharZero A]
public def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm
lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩
lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)
end Stage
variable [Algebra.IsAlgebraic ℚ K]
public def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))
variable {K} {p : Option Nat.Primes}
lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm
public def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))
lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl
variable (K) in
public def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))
lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)
end Emb
end OAI.NumberTheory.Transcendence.Arith
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
variable {m n K : Type*}
public def MatSmall [Norm K] (h : ℝ) (A : Matrix m n K) : Prop :=
  ∀ i j, ‖A i j‖ ≤ Real.exp h
public def LowRank [Fintype n] [Field K] (r : ℝ) (A : Matrix m n K) : Prop :=
  (A.rank : ℝ) ≤ r
public def Near [Fintype n] [NormedField K] (r h : ℝ) (A B : Matrix m n K) : Prop :=
  ∃ X, LowRank r X ∧ MatSmall h (A - B - X)
public structure Coord (m n K : Type*) [Fintype m] [Fintype n] [Semiring K] where
  mat : Matrix m n K
  inv : Matrix n m K
  mat_inv [DecidableEq m] : mat * inv = 1
  inv_mat [DecidableEq n] : inv * mat = 1
namespace Coord
variable {p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Semiring K]
@[simp] theorem mat_inv_simp [DecidableEq m] (G : Coord m n K) : G.mat * G.inv = 1 := G.mat_inv
@[simp] theorem inv_mat_simp [DecidableEq n] (G : Coord m n K) : G.inv * G.mat = 1 := G.inv_mat
public def symm (G : Coord m n K) : Coord n m K where
  mat := G.inv
  inv := G.mat
  mat_inv := G.inv_mat
  inv_mat := G.mat_inv
public def comp (G : Coord m n K) (H : Coord n p K) : Coord m p K where
  mat := G.mat * H.mat
  inv := H.inv * G.inv
  mat_inv := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H.mat, mat_inv, Matrix.one_mul, mat_inv]
  inv_mat := by
    intro
    classical
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.inv, inv_mat, Matrix.one_mul, inv_mat]
public def change (G : Coord m n K) (H : Coord p q K) (A : Matrix n q K) : Matrix m p K :=
  G.mat * A * H.inv
public def Small [Norm K] (G : Coord m n K) (h : ℝ) : Prop :=
  MatSmall h G.mat ∧ MatSmall h G.inv
end Coord
variable {ι : Type*} [Fintype ι] {μ ν : ι → Type*} [CommMonoid K]
public def piKronecker (A : ∀ i, Matrix (μ i) (ν i) K) : Matrix (∀ i, μ i) (∀ i, ν i) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)
theorem piKronecker_apply (A : ∀ i, Matrix (μ i) (ν i) K)
    (x : ∀ i, μ i) (y : ∀ i, ν i) :
    piKronecker A x y = ∏ i, A i (x i) (y i) := rfl
end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Decode ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {k : Type*} [CommRing k]
  {n : ℕ} {L A R D B V M : Type*}
  [Fintype R] [DecidableEq D] [Fintype V]
public def HasDecode (β : ℝ) (S : L → A → Matrix R D k) (first : A)
    (proj : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ (target : L) (mask : Fin n → M),
    ∃ dec : Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
        (J.card : ℝ) ≤ β * n →
        (∀ j ∉ J, P j = F i j (mask j)) →
        (∀ a, dec * (piKronecker P ⊗ₖ (S i first - S i a)) = 0) ∧
        (i = target → dec * (piKronecker P ⊗ₖ S i first)
          = piKronecker (fun j => proj * P j) ⊗ₖ (1 : Matrix D D k))
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Core ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
variable {ι κ τ G V B K : Type}
public def discrepancy [Ring K] (x y : ι → Matrix V B K) (R : Matrix ι ι K) :
    Matrix (ι × V) (ι × B) K :=
  Matrix.of fun (i, v) (j, b) => R i j * (x j v b - y i v b)
public def red (p : ℕ) (R : Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
  R.map (Int.castRingHom (ZMod p))
public def RowCost [Fintype κ] (R : Matrix ι κ ℤ) (h : ℝ) : Prop :=
  ∀ i, ∑ j, |(R i j : ℝ)| ≤ Real.exp h
public def Match [Fintype ι] (x y : ι → G) (ℓ : ℝ) : Prop :=
  ∃ e : Equiv.Perm ι, (Nat.card {i // x i ≠ y (e i)} : ℝ) ≤ ℓ * Fintype.card ι
public def EvenFibers (f : κ → ι) : Prop :=
  ∀ a b, Nat.card {j // f j = a} = Nat.card {j // f j = b}
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Cost.TailSplit ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
variable {I X Y F : Type} {n : ℕ}
public def vcat (A : I → Matrix Y X F) : Matrix (I × Y) X F :=
  Matrix.of fun p x => A p.1 p.2 x
public def HasSplit [Field F] [Fintype X]
    (lam κ B : ℝ) (Δ : I → Fin n → Matrix Y X F) : Prop :=
  ∀ j, ∃ E E' : I → Matrix Y X F,
    (∀ i, Δ i j = E i + E' i) ∧
    LowRank (Real.exp (-lam * B) * Fintype.card X) (vcat E) ∧
    ∀ i, LowRank (Real.exp (-κ * B) * Fintype.card X) (E' i)
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.ABC.Cost.Data ===
section
section
namespace OAI.NumberTheory.ABC.Cost
open NumberField Filter
open Fintype (card)
open Real (exp log)
public structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) (Label : Type := Fin σ.N) extends LooseProbeData K σ Label where
  D : Type
  Minus : Type
  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : Transport.EvenFibers minus
  even_plus : Transport.EvenFibers plus
  size_minus : log (card Minus) ≤ σ.B
  size_plus : log (card Plus) ≤ σ.cmask * σ.B
  R : Label → Fin σ.n → Matrix D D ℤ
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) : |(R i j y x : ℝ)| ≤ exp (σ.zeta * h i / (4 * σ.n))
namespace Data
public instance inst_OAI_NumberTheory_ABC_Cost_Data_finD_0 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → Fintype self.D := @OAI.NumberTheory.ABC.Cost.Data.finD
public instance inst_OAI_NumberTheory_ABC_Cost_Data_decD_1 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → DecidableEq self.D := @OAI.NumberTheory.ABC.Cost.Data.decD
public instance inst_OAI_NumberTheory_ABC_Cost_Data_inhD_2 : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.Cost.Data K σ Label), Nonempty self.D := @OAI.NumberTheory.ABC.Cost.Data.inhD
public instance inst_OAI_NumberTheory_ABC_Cost_Data_finMinus_3 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → Fintype self.Minus := @OAI.NumberTheory.ABC.Cost.Data.finMinus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_decMinus_4 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → DecidableEq self.Minus := @OAI.NumberTheory.ABC.Cost.Data.decMinus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_inhMinus_5 : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.Cost.Data K σ Label), Nonempty self.Minus := @OAI.NumberTheory.ABC.Cost.Data.inhMinus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_finPlus_6 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → Fintype self.Plus := @OAI.NumberTheory.ABC.Cost.Data.finPlus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_decPlus_7 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {Label : Type} → (self : OAI.NumberTheory.ABC.Cost.Data K σ Label) → DecidableEq self.Plus := @OAI.NumberTheory.ABC.Cost.Data.decPlus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_inhPlus_8 : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {Label : Type} (self : OAI.NumberTheory.ABC.Cost.Data K σ Label), Nonempty self.Plus := @OAI.NumberTheory.ABC.Cost.Data.inhPlus
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
public noncomputable def restrict {L L' : Type} (d : Data K σ L) (f : L' → L) : Data K σ L' where
  toLooseProbeData := d.toLooseProbeData.restrict f
  R i := d.R (f i)
  det_ne i := d.det_ne (f i)
  small i := d.small (f i)
  __ := d
public structure Residue (d : Data K σ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin σ.N → Fin σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : HasSplit σ.lam σ.kappa σ.B (fun i j =>
    Transport.discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus)
      (Transport.red p (d.R i j)))
  decode : Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_finV_0 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {d : OAI.NumberTheory.ABC.Cost.Data K σ} → {p : ℕ} → [inst_2 : Fact (Nat.Prime p)] → (self : d.Residue p) → Fintype self.V := @OAI.NumberTheory.ABC.Cost.Data.Residue.finV
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_finB_1 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {d : OAI.NumberTheory.ABC.Cost.Data K σ} → {p : ℕ} → [inst_2 : Fact (Nat.Prime p)] → (self : d.Residue p) → Fintype self.B := @OAI.NumberTheory.ABC.Cost.Data.Residue.finB
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_decV_2 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {d : OAI.NumberTheory.ABC.Cost.Data K σ} → {p : ℕ} → [inst_2 : Fact (Nat.Prime p)] → (self : d.Residue p) → DecidableEq self.V := @OAI.NumberTheory.ABC.Cost.Data.Residue.decV
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_decB_3 : {K : Type} → [inst : Field K] → [inst_1 : NumberField K] → {σ : OAI.NumberTheory.ABC.Scale} → {d : OAI.NumberTheory.ABC.Cost.Data K σ} → {p : ℕ} → [inst_2 : Fact (Nat.Prime p)] → (self : d.Residue p) → DecidableEq self.B := @OAI.NumberTheory.ABC.Cost.Data.Residue.decB
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_inhV_4 : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {d : OAI.NumberTheory.ABC.Cost.Data K σ} {p : ℕ} [inst_2 : Fact (Nat.Prime p)] (self : d.Residue p), Nonempty self.V := @OAI.NumberTheory.ABC.Cost.Data.Residue.inhV
public instance inst_OAI_NumberTheory_ABC_Cost_Data_Residue_inhB_5 : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K] {σ : OAI.NumberTheory.ABC.Scale} {d : OAI.NumberTheory.ABC.Cost.Data K σ} {p : ℕ} [inst_2 : Fact (Nat.Prime p)] (self : d.Residue p), Nonempty self.B := @OAI.NumberTheory.ABC.Cost.Data.Residue.inhB
variable (d : Data K σ)
public def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e
public def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i
end Data
public def NoTransport : Prop :=
  ∀ σ, ∃ h₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (d : Data K σ), (∀ i, d.Wins i) → d.Tall h₀ → ¬d.Decodable
end OAI.NumberTheory.ABC.Cost
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Layout ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
public structure Layout (S X : Type) where
  rel : S → X → X → Prop
  equivalence (s : S) : Equivalence (rel s)
  separate : ∀ {x y}, (∀ s, rel s x y) → x = y
  glue : ∀ (_ : X) (f : S → X), ∃ x, ∀ s, rel s x (f s)
variable {S S' X Y Z I K : Type}
namespace Layout
theorem ext {L M : Layout S X} (h : ∀ s x y, L.rel s x y ↔ M.rel s x y) : L = M := by
  have : L.rel = M.rel := by funext s x y; exact propext (h s x y)
  cases L; cases M; cases this; rfl
@[simp]
theorem refl (L : Layout S X) (s : S) (x : X) : L.rel s x x :=
  (L.equivalence s).refl x
theorem symm (L : Layout S X) {s : S} {x y : X} (h : L.rel s x y) : L.rel s y x :=
  (L.equivalence s).symm h
theorem trans (L : Layout S X) {s : S} {x y z : X}
    (h : L.rel s x y) (k : L.rel s y z) : L.rel s x z :=
  (L.equivalence s).trans h k
public def atom (s : S) (X : Type) : Layout S X where
  rel t x y := t = s → x = y
  equivalence _ :=
    ⟨fun _ _ => rfl, fun h e => (h e).symm, fun h k e => (h e).trans (k e)⟩
  separate h := h s rfl
  glue _ f := ⟨_, fun _ e => congrArg f e.symm⟩
@[simp]
theorem rel_atom (s t : S) (x y : X) :
    (atom s X).rel t x y ↔ (t = s → x = y) := Iff.rfl
public def subsingle (S X : Type) [Subsingleton X] : Layout S X where
  rel _ _ _ := True
  equivalence _ := ⟨fun _ => ⟨⟩, id, fun _ => id⟩
  separate _ := Subsingleton.elim ..
  glue x _ := ⟨x, fun _ => ⟨⟩⟩
public def prod (L : Layout S X) (M : Layout S Y) : Layout S (X × Y) where
  rel s a b := L.rel s a.1 b.1 ∧ M.rel s a.2 b.2
  equivalence s :=
    ⟨fun a => ⟨L.refl s a.1, M.refl s a.2⟩,
      fun h => ⟨L.symm h.1, M.symm h.2⟩,
      fun h k => ⟨L.trans h.1 k.1, M.trans h.2 k.2⟩⟩
  separate h := Prod.ext (L.separate fun s => (h s).1) (M.separate fun s => (h s).2)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue a.1 fun s => (f s).1
    obtain ⟨y,hy⟩ := M.glue a.2 fun s => (f s).2
    exact ⟨(x,y), fun s => ⟨hx s, hy s⟩⟩
public def pi {A : I → Type} (L : ∀ i, Layout S (A i)) : Layout S (∀ i, A i) where
  rel s a b := ∀ i, (L i).rel s (a i) (b i)
  equivalence s :=
    ⟨fun a i => (L i).refl s (a i),
      fun h i => (L i).symm (h i),
      fun h k i => (L i).trans (h i) (k i)⟩
  separate h := funext fun i => (L i).separate fun s => h s i
  glue a f := by
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice fun i => (L i).glue (a i) fun s => f s i
    exact ⟨x, fun s i => hx i s⟩
public def comap (L : Layout S X) (e : Y ≃ X) : Layout S Y where
  rel s a b := L.rel s (e a) (e b)
  equivalence s := ⟨fun a => L.refl s (e a), fun h => L.symm h, fun h k => L.trans h k⟩
  separate h := e.injective (L.separate h)
  glue a f := by
    obtain ⟨x,hx⟩ := L.glue (e a) fun s => e (f s)
    exact ⟨e.symm x, by simpa only [Equiv.apply_symm_apply]⟩
public def map (L : Layout S X) (f : S → S') : Layout S' X where
  rel t x y := ∀ s, f s = t → L.rel s x y
  equivalence t :=
    ⟨fun x s _ => L.refl s x,
      fun h s e => L.symm (h s e),
      fun h k s e => L.trans (h s e) (k s e)⟩
  separate h := L.separate fun s => h (f s) s rfl
  glue x g := by
    obtain ⟨y,hy⟩ := L.glue x fun s => g (f s)
    exact ⟨y, fun t s e => e ▸ hy s⟩
public abbrev pow (L : Layout S X) (n : ℕ) : Layout S (Fin n → X) := pi (fun _ => L)
public abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)
public abbrev triple (s t u : S) (X : Type) := (atom s X).prod (wire t u X)
public abbrev shared (f : I → S) (X : Type) := pi (fun i => atom (f i) X)
variable (L : Layout S X) (M : Layout S Y)
@[simp]
theorem rel_subsingle [Subsingleton X] (s : S) (x y : X) :
    (subsingle S X).rel s x y := trivial
@[simp]
theorem rel_prod (s : S) (a b : X × Y) :
    (L.prod M).rel s a b ↔ L.rel s a.1 b.1 ∧ M.rel s a.2 b.2 := Iff.rfl
@[simp]
theorem rel_pi {A : I → Type} (Ls : ∀ i, Layout S (A i)) (s : S) (a b : ∀ i, A i) :
    (pi Ls).rel s a b ↔ ∀ i, (Ls i).rel s (a i) (b i) := Iff.rfl
@[simp]
theorem rel_comap (e : Y ≃ X) (s : S) (a b : Y) :
    (L.comap e).rel s a b ↔ L.rel s (e a) (e b) := Iff.rfl
@[simp]
theorem rel_map (f : S → S') (t : S') (x y : X) :
    (L.map f).rel t x y ↔ ∀ s, f s = t → L.rel s x y := Iff.rfl
public def supp : Set S := {s | ∃ x y, ¬ L.rel s x y}
theorem rel_of_notMem {s : S} (h : s ∉ L.supp) (x y : X) : L.rel s x y :=
  Classical.byContradiction fun hn => h ⟨x,y,hn⟩
public def At (s : S) (f : X → K) : Prop :=
  ∀ x y, L.rel s x y → f x = f y
public def Local (f : X → Y) : Prop :=
  ∀ s, ∀ ⦃x y⦄, L.rel s x y → M.rel s (f x) (f y)
public def Pure [CommMonoid K] (T : X → K) : Prop :=
  ∃ (s : Finset S) (c : K) (f : S → X → K),
    (∀ i, L.At i (f i)) ∧ ∀ x, T x = c * ∏ i ∈ s, f i x
public def Res (L : Layout S X) [CommSemiring K] (T : X → K)
    (M : Layout S Y) (U : Y → K) : Prop :=
  ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ᶠ x, T x * f (x,y)
theorem res_iff [Fintype X] [CommSemiring K] (T : X → K) (U : Y → K) :
    L.Res T M U ↔ ∃ f : X × Y → K, (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x,y) := by
  simp only [Res, finsum_eq_sum_of_fintype]
end Layout
public def tmul [Mul K] (T : X → K) (U : Y → K) : X × Y → K :=
  fun p => T p.1 * U p.2
public def tpi [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) : (∀ i, A i) → K :=
  fun x => ∏ i, T i (x i)
public abbrev tpow [CommMonoid K] (T : X → K) (n : ℕ) : (Fin n → X) → K :=
  tpi (fun _ => T)
@[simp] theorem tmul_apply [Mul K] (T : X → K) (U : Y → K) (p : X × Y) :
    tmul T U p = T p.1 * U p.2 := rfl
@[simp] theorem tpi_apply [Fintype I] {A : I → Type} [CommMonoid K]
    (T : ∀ i, A i → K) (x : ∀ i, A i) :
    tpi T x = ∏ i, T i (x i) := rfl
theorem tpow_apply [CommMonoid K] (T : X → K) (n : ℕ) (x : Fin n → X) :
    tpow T n x = ∏ i, T (x i) := rfl
open Classical
public def wire (X K : Type) [Zero K] [One K] : X × X → K :=
  fun p => if p.1 = p.2 then 1 else 0
public def triple (X K : Type) [Zero K] [One K] : X × X × X → K :=
  fun p => if p.1 = p.2.1 ∧ p.1 = p.2.2 then 1 else 0
public def shared (I X K : Type) [Zero K] [One K] : (I → X) → K :=
  fun p => if ∀ i j, p i = p j then 1 else 0
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Price ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {S X : Type}
public def bits (X : Type) : ℝ := Real.logb 2 (Nat.card X)
public def perim3 [Dist S] (a b c : S) := (dist a b + dist b c + dist c a)/2
public structure Wires (S : Type) where
  E : Type
  [finE : Fintype E]
  src : E → S
  dst : E → S
  alphabet : E → Type
  [finA : ∀ i, Fintype (alphabet i)]
  [nonempty : ∀ i, Nonempty (alphabet i)]
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Wires_finE_0 : {S : Type} → (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) → Fintype self.E := @OAI.NumberTheory.Transcendence.Tensor.Wires.finE
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Wires_finA_1 : {S : Type} → (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) → (i : self.E) → Fintype (self.alphabet i) := @OAI.NumberTheory.Transcendence.Tensor.Wires.finA
public instance inst_OAI_NumberTheory_Transcendence_Tensor_Wires_nonempty_2 : ∀ {S : Type} (self : OAI.NumberTheory.Transcendence.Tensor.Wires S) (i : self.E), Nonempty (self.alphabet i) := @OAI.NumberTheory.Transcendence.Tensor.Wires.nonempty
namespace Wires
variable (W : Wires S)
public abbrev Index := ∀ i, W.alphabet i × W.alphabet i
public def layout : Layout S W.Index :=
  Layout.pi fun i => Layout.wire (W.src i) (W.dst i) (W.alphabet i)
public def tensor (K : Type) [CommSemiring K] : W.Index → K :=
  tpi fun i => wire (W.alphabet i) K
public def cost [Dist S] : ℝ :=
  ∑ i, dist (W.src i) (W.dst i) * bits (W.alphabet i)
end Wires
variable [Dist S]
public def Supply (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∃ W : Wires S, W.cost ≤ p ∧ W.layout.Res (W.tensor ℂ) L T
public def ShortSupply (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (U : I → X → ℂ),
    (Fintype.card I : ℝ) ≤ (2 : ℝ)^r ∧ (∀ i, Supply L (U i) p) ∧ T = ∑ i, U i
public def TP (L : Layout S X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
    ShortSupply (L.pow n) (tpow T n) ((p + ε) * n) (ε * n)
public structure Width (A : Set S) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  tp {I : Type} [Finite I] (f : I → S) (hf : ∀ i, f i ∈ A)
    (X : Type) [Finite X] :
    TP (Layout.shared f X) (shared I X ℂ) (w * bits X)
end OAI.NumberTheory.Transcendence.Tensor
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo
open OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker
public abbrev lg := Real.logb 2
public structure Levels where
  b : ℝ
  h : ℝ
  C : ℝ
  η : ℝ
  k : ℝ
  G : ℝ
  A : ℝ
  J : ℕ
namespace Levels
variable (p : Levels)
public def P : ℝ := 10^4 * (p.C + p.b + p.h)^2
public def γ : ℝ := p.G / lg p.k
public def s : ℝ := (2:ℝ)^(-12 * (p.P+10) * p.G)
public def R : ℝ := 10^6 * p.P * p.A / p.η
public structure Valid : Prop where
  bread : 1 ≤ p.b
  hexchange : 0 ≤ p.h
  dim : 2 ≤ p.C
  gap : 0 < p.η
  gap_le : p.η ≤ 1
  scale : 2 ≤ p.k
  gain : 10^6 * p.P / p.η ≤ p.G
  allowance : 2 ≤ p.A
  cat : 0 < p.J
  slope : p.γ ≤ 1/100
end Levels
public def ht (γ : ℝ) := Real.sqrt (γ + γ^2)
public inductive Site : Type where
  | chord (i : Bool)
  | rail (i : Bool)
  | hub
  deriving DecidableEq, Fintype
open Site
public def point (γ : ℝ) : Site → Plane
  | chord i => !₂[if i then 1 else 0, 0]
  | rail i => !₂[if i then 1 else 0, ht γ]
  | hub => !₂[1/2, ht γ]
public abbrev Label := { I : Finset Site // 2 ≤ I.card }
public abbrev Leg (I : Label) := { s // s ∈ I.val }
scoped instance (I : Label) : Nonempty (Leg I) :=
  I.val.nonempty_coe_sort.mpr (Finset.card_pos.mp (lt_of_lt_of_le (by decide) I.property))
public def perimeter (γ : ℝ) (I : Label) : ℝ :=
  if I.val.card ≤ 3 then
    Finset.univ.sup' Finset.univ_nonempty fun t : Leg I × Leg I × Leg I =>
      perim3 (point γ t.1) (point γ t.2.1) (point γ t.2.2)
  else if ∃ i, chord i ∉ I.val then
    (1 + ht γ + Real.sqrt (1 + (ht γ)^2)) / 2
  else if ∃ i, rail i ∉ I.val then
    (2 + ht γ + γ) / 2
  else
    1 + ht γ
public structure Shape (p : Levels) where
  N : ℝ
  M : ℝ
  alphabet : Label → ℕ
  alphabet_pos : ∀ I, 0 < alphabet I
  state : Bool → ℕ
  middle : ℕ
  memOut : Bool → ℕ
  memIn : Bool → ℕ
namespace Shape
variable {p : Levels} (s : Shape p)
public abbrev Symbol (I : Label) := Fin (s.alphabet I)
public abbrev Entry := ∀ I, Leg I → s.Symbol I
public abbrev Local (x : Site) := ∀ I : { I : Label // x ∈ I.val }, s.Symbol I.val
public def atSite (e : s.Entry) (x : Site) : s.Local x := fun I => e I.val ⟨x, I.property⟩
public def Y (e : s.Entry) : ℂ := ∏ I, if ∀ i j, e I i = e I j then 1 else 0
public def price : ℝ := ∑ I, perimeter p.γ I * lg (s.alphabet I)
public def baseline : ℝ := lg s.N + lg s.M + lg p.J
public structure Valid (m : ℕ) : Prop where
  N_one : 1 ≤ s.N
  M_one : 1 ≤ s.M
  N_le : s.N ≤ (2:ℝ)^(p.A*m)
  M_le : s.M ≤ p.C * p.k^(p.b+p.h)
  size_le : (Fintype.card s.Entry : ℝ) ≤ (2:ℝ)^(p.A*m)
  state_le (i) : s.state i ≤ s.N
  middle_le : s.middle ≤ s.N
  out_le (i) : s.memOut i ≤ s.M
  in_le (i) : s.memIn i ≤ s.M
  target : s.baseline + (p.b+2*p.h)*p.G - 10*lg p.C ≤ s.price
public abbrev State (i) := Fin (s.state i)
public abbrev Mid := Fin s.middle
public abbrev Out (i) := Fin (s.memOut i)
public abbrev In (i) := Fin (s.memIn i)
public abbrev Row (i) := s.State i × s.Out i
public abbrev Col (i) := s.Mid × s.In i
public abbrev StatePair := ∀ i, s.State i
public abbrev Memory := ∀ i, s.Out i × s.In i
public abbrev Seam := s.StatePair × s.Memory
public abbrev Route := s.Seam × (Bool → Fin p.J)
public def Plug : Site → Type
  | chord i => s.State i
  | rail i => s.Out i × Fin p.J
  | hub => ∀ i, s.In i × Fin p.J
public def plug (r : s.Route) : ∀ x, s.Plug x
  | chord i => r.1.1 i
  | rail i => ((r.1.2 i).1, r.2 i)
  | hub => fun i => ((r.1.2 i).2, r.2 i)
public abbrev Stops (R : Type) := ∀ x, s.Local x → s.Plug x → R
public abbrev Gates (R : Type) := ∀ i, Matrix (s.Row i) (s.Col i) R
section
variable {R : Type} [CommSemiring R]
public def seam (g : s.Gates R) (z : s.Seam) : R :=
  ∑ k : s.Mid, ∏ i, g i (z.1 i, (z.2 i).1) (k, (z.2 i).2)
public def close (v : s.Seam → R) (t : s.Stops R) (e : s.Entry) : R :=
  ∑ r : s.Route, v r.1 * ∏ x : Site, t x (s.atSite e x) (s.plug r x)
public def output (g : s.Gates R) (t : s.Stops R) : s.Entry → R :=
  s.close (s.seam g) t
end
public structure Cell where
  n : ℕ
  r : ℕ
  D : ℕ
  n_pos : 0 < n
  r_pos : 0 < r
  D_pos : 0 < D
public abbrev Cell.N (c : Cell) := Bool → Fin c.n
public abbrev Cell.U (c : Cell) := Bool → Fin c.r
public abbrev Cell.Plan (c : Cell) := (c.N × c.U) × Fin c.D
public structure Fill (c : Cell) (R : Type) where
  atEnd (i) : s.State i → Fin c.n → Fin c.r → R
  atMid : c.N → Fin c.D → R
  atHub : s.Memory → c.U → Fin c.D → R
public def cell {c : Cell} {R : Type} [CommSemiring R] (f : s.Fill c R) (z : s.Seam) : R :=
  ∑ h : c.Plan, f.atMid h.1.1 h.2 * f.atHub z.2 h.1.2 h.2 *
    ∏ i, f.atEnd i (z.1 i) (h.1.1 i) (h.1.2 i)
public structure Cells where
  ν : ℝ
  τ : ℝ
  num : ℕ
  c : Fin num → Cell
  ν_nonneg : 0 ≤ ν
  τ_nonneg : 0 ≤ τ
  gap : ν + 2*τ ≤ p.b + 2*p.h - p.η
  count : num ≤ p.C * p.k^ν
  slant (i) : (c i).r ≤ p.C * p.k^τ
  rise (i) : ht p.γ * lg (c i).D ≤ 1
  volume : ∑ i, ((c i).n : ℝ) * (c i).r ≤ p.C * s.N
public def cells (l : s.Cells) {R : Type} [CommSemiring R] (f : ∀ i, s.Fill (l.c i) R)
    (z : s.Seam) : R :=
  ∑ i, s.cell (f i) z
public def Terminal {K : Type} [Field K] (g : s.Gates K) : Prop :=
  ∃ l f, s.seam g = s.cells l f
public structure Family (E : Type) [Field E] where
  Param : Type
  [finite : Finite Param]
  gates : s.Gates (MvPolynomial Param E)
public instance inst_OAI_NumberTheory_Transcendence_Tensor_SensorTwo_Shape_Family_finite_0 : ∀ {p : OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Levels} {s : OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape p} {E : Type} [inst : Field E] (self : s.Family E), Finite self.Param := @OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Shape.Family.finite
namespace Family
variable {s} {E : Type} [Field E] (F : s.Family E)
public def specialize {K : Type} [Field K] (σ : E →+* K) (x : F.Param → K) : s.Gates K :=
  fun i => (F.gates i).map (MvPolynomial.eval₂Hom σ x)
public def Degree (d : ℕ) : Prop :=
  ∀ i a b, (F.gates i a b).totalDegree ≤ d
public def Height (m : ℕ) (H : ℝ) : Prop :=
  ∃ h : Option Nat.Primes → ℝ,
    (∀ v, 0 ≤ h v) ∧ Summable h ∧ (∑' v, h v) ≤ H*m ∧
    ∀ (v : Emb E) i a b,
      if v.base = none then
        ∑ t ∈ (F.gates i a b).support, v.abv ((F.gates i a b).coeff t)
          ≤ (2:ℝ)^(h v.base)
      else ∀ t, v.abv ((F.gates i a b).coeff t) ≤ (2:ℝ)^(h v.base)
end Family
public structure Gauge (K : Type) [Field K] where
  outer (i) : (Matrix (s.State i) (s.State i) K)ˣ
  inner : (Matrix s.Mid s.Mid K)ˣ
public def right {K : Type} [Field K] (h : s.Gauge K) : Bool → Matrix s.Mid s.Mid K
  | false => h.inner.val
  | true => h.inner.inv.transpose
public def gauge {K : Type} [Field K] (h : s.Gauge K) (g : s.Gates K) : s.Gates K :=
  fun i =>
    ((h.outer i).val ⊗ₖ (1 : Matrix (s.Out i) (s.Out i) K)) * g i *
    (s.right h i ⊗ₖ (1 : Matrix (s.In i) (s.In i) K))
public def Cost {K : Type} [Field K] (r : ℝ) (g : s.Gates K) : Prop :=
  ∀ i, (g i).rank ≤ r * (s.N * s.M)
public def Close {K : Type} [NormedField K] (r prec : ℝ) (g g' : s.Gates K) : Prop :=
  ∃ c, s.Cost r c ∧ ∀ i a b, ‖g i a b - (g' i a b + c i a b)‖ ≤ (2:ℝ)^(-prec)
variable {E : Type} [Field E]
public def Good (r : ℝ) (F : s.Family E) : Prop :=
  ∃ (σ : E →+* ℂ)
    (x : Bool → F.Param → ℂ)
    (c : Bool → s.Gates ℂ)
    (t : Bool → s.Stops ℂ),
    (∀ i, s.Cost r (c i)) ∧
    4 * ∑ e, ‖s.Y e - (∑ i, s.output (F.specialize σ (x i) + c i) (t i) e)‖ ^ 2
      ≤ ∑ e, ‖s.Y e‖ ^ 2
public def Move {K : Type} [NormedField K] (more : ℝ → s.Family E → Prop)
    (j : ℕ) (pre prec : ℝ) (g : Bool → s.Gates K) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ pre + r ≤ p.s ∧ (
    (∀ i, ∃ g', s.Terminal g' ∧ s.Close r prec (g i) g')
    ∨ ∃ (F' : s.Family E) (σ : E →+* K),
        more (pre + r) F' ∧
        ∀ i, ∃ x h,
          s.Close r (prec * j^2) (g i) (s.gauge h (F'.specialize σ x)))
public def threshold (m : ℕ) : ℝ := (2:ℝ)^((m:ℝ)^((3:ℝ)/4))
variable [NumberField E]
public def Stage (m degree j : ℕ) (more : ℝ → s.Family E → Prop)
    (pre : ℝ) (F : s.Family E) : Prop :=
  F.Degree degree ∧
  ∀ x : Bool → F.Param → ℤ, (∀ i a, |(x i a : ℝ)| ≤ threshold m) →
    ∃ (H d : ℝ) (free : Finset (Place E)),
      1 ≤ H ∧ F.Height m H ∧
      0 < d ∧
      d ≤ ∑ w ∈ free, w.weight ∧
      ∀ w ∈ free, s.Move more j pre (p.R^20 * (1+H) / d * m)
        (fun i => F.specialize (algebraMap E w.Completion) (fun a => (x i a : ℤ)))
public def Tree (m degree : ℕ) : ℕ → ℕ → ℝ → s.Family E → Prop
  | 0 => fun _ _ _ => False
  | depth + 1 => fun j => s.Stage m degree j (Tree m degree depth (j+1))
end Shape
public def SensorPrinciple : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (degree depth : ℕ),
    ∀ᶠ m in Filter.atTop, ∀ (s : Shape p), s.Valid m →
      ∀ (E : Type) [Field E] [NumberField E] (r : ℝ) (F : s.Family E),
        s.Good r F → ¬ s.Tree m degree depth 1 r F
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo
open scoped Classical
public def blockTensor (s : Finset Plane) {I X : Type} [Fintype I] (t : I → X → ℂ)
    (p : X × (↥s → I)) : ℂ :=
  ∑ i, if p.2 = (fun _ => i) then t i p.1 else 0
public structure FlatTest where
  ρ {X : Type} (L : Layout Plane X) (t : X → ℂ) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (t) : 0 ≤ ρ L t
  zero {X} [Finite X] [Nonempty X] (L : Layout Plane X) : ρ L 0 = 0
  mono {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {L : Layout Plane X} {M : Layout Plane Y} {t u} :
    L.Res t M u → ρ M u ≤ ρ L t
  prod {I} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (t) :
    ρ (Layout.pi L) (tpi t) = ∏ i, ρ (L i) (t i)
  directSum (s : Finset Plane) (hs : 2 ≤ s.card) :
    ∃ a : ℝ, 0 < a ∧ ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X),
      L.supp ⊆ s → ∀ {I : Type} [Fintype I] [Nonempty I] (t : I → X → ℂ),
        ρ (L.prod (Layout.shared Subtype.val I)) (blockTensor s t) ^ a⁻¹ =
          ∑ i, ρ L (t i) ^ a⁻¹
  bit (x y : Plane) :
    ρ (Layout.wire x y Bool) (wire Bool ℂ) = (2:ℝ) ^ dist x y
public def FlatBound : Prop :=
  ∀ (p : Levels), p.Valid → ∀ (s : Shape p) (h : FlatTest),
    h.ρ (Layout.pi fun I =>
      Layout.shared (fun i : Leg I => point p.γ i.val) (s.Symbol I))
      s.Y ≤ 2 ^ s.price
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Flat.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical
public def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p
public def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0
public structure Label where
  S : Finset Plane
  nonempty : S.Nonempty
  size : ℕ
  two : 2 ≤ size
namespace Label
variable (l : Label)
public instance : NeZero l.size := ⟨(lt_of_lt_of_le (by decide) l.two).ne'⟩
public abbrev Index := ↥l.S → Fin l.size
public def layout : Layout Plane l.Index :=
  Layout.shared Subtype.val _
public def tensor : l.Index → ℤ :=
  shared _ _ _
public def cost : ℝ :=
  width l.S * Real.logb 2 l.size
end Label
public structure Target where
  n : ℕ
  label : Fin n → Label
namespace Target
variable (t : Target)
public abbrev Index := ∀ i, (t.label i).Index
public def layout : Layout Plane t.Index :=
  Layout.pi fun i => (t.label i).layout
public def Y : t.Index → ℤ :=
  tpi fun i => (t.label i).tensor
public def cost : ℝ := ∑ i, (t.label i).cost
public def support : Finset Plane :=
  Finset.univ.biUnion (fun i => (t.label i).S)
end Target
lemma Target.Y_entry (t : Target) (x : t.Index) : t.Y x = 0 ∨ t.Y x = 1 := by
  unfold Target.Y tpi
  by_cases h : ∃ i, (t.label i).tensor (x i) = 0
  · obtain ⟨i, hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  refine Or.inr (Finset.prod_eq_one fun i _ => ?_)
  have hi : (t.label i).tensor (x i) ≠ 0 := fun he => h ⟨i, he⟩
  unfold Label.tensor shared at *
  dsimp only
  split at hi
  · exact if_pos ‹_›
  · exact (hi rfl).elim
lemma FTP.mono {X : Type} {L : Layout Plane X} {T : X → ℂ} {p q : ℝ}
    (h : FTP L T p) (hp : p ≤ q) : FTP L T q :=
  fun v => (h v).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
end OAI.NumberTheory.Transcendence.Tensor.Flat
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical
public def logBot (x : ℝ) : WithBot ℝ := if x = 0 then ⊥ else Real.log x
public def expBot (x : WithBot ℝ) : ℝ := WithBot.recBotCoe 0 Real.exp x
public def scaleBot (a : ℝ) (x : WithBot ℝ) : WithBot ℝ := x.map (a * ·)
public def soft {I : Type*} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) : WithBot ℝ :=
  if w = 0 then Finset.univ.sup c else
    scaleBot w (logBot (∑ i, expBot (scaleBot w⁻¹ (c i))))
public def IsBlock {S X K : Type} [Zero K] {I : Type*} (s : Finset S)
    (L : Layout S X) (T : I → X → K) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → T i x ≠ 0 → T j y ≠ 0 → i = j
public structure FlexPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  ultra : IsNonarchimedean v
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = logBot (v c) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T
public structure Price {S K : Type} [Field K] (W : Finset S → ℝ) (v : AbsoluteValue K ℝ)
    extends FlexPrice S v where
  width_nonneg (s : Finset S) (hs : s.Nonempty) : 0 ≤ W s
  width_singleton (a : S) : W {a} = 0
  direct {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
      {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) :
    val L (∑ i, T i) = soft (W s) (fun i => val L (T i))
public def FlexPrice.real {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0
public abbrev PlanePrice {K : Type} [Field K] (v : AbsoluteValue K ℝ) := Price Flat.width v
public def trivAV (K : Type) [Field K] : AbsoluteValue K ℝ := .trivial
public structure ColdPrice (K : Type) [Field K] extends Price Flat.width (trivAV K) where
  hom {X : Type} [Finite X] (L : Layout Plane X) (T) {a : ℝ} (ha : 0 < a) :
    val (L.map (a • ·)) T = scaleBot a (val L T)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula ===
section
section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField
variable {K : Type} [Field K] [NumberField K]
namespace Price
public def archEu {X : Type} (v : InfinitePlace K) (T : X → K) : ℝ :=
  Real.sqrt (∑ᶠ x, v (T x) ^ 2)
public def arch {X : Type} (T : X → K) : ℝ :=
  ∑ v, (Place.inf v).weight * Real.log (archEu v T)
end Price
variable {A : Type} [Field A]
namespace ColdPrice
public structure Sample (H : ColdPrice A) (i : K →+* A) (t : ℝ) (v : FinPlace K) where
  av : AbsoluteValue A ℝ
  price : PlanePrice av
  av_map (x : K) : av (i x) = v.abv x ^ t
  upper {X : Type} [Finite X] (L : Layout Plane X) {T : X → A} (h : ∀ x, av (T x) ≤ 1) :
    price.val L T ≤ H.val L T
public def ProductFormulaAt (H : ColdPrice A) (i : K →+* A) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
    ∃ P : ∀ v : s, Sample H i t v,
      0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T
public def ProductFormula (H : ColdPrice A) : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (i : F →+* A), ProductFormulaAt H i
end ColdPrice
public def Price.LocalProductFormula : Prop :=
  ∀ (F : Subfield ℂ) [NumberField F], Complex.I ∈ F →
    ∃ H : ColdPrice F, H.ProductFormulaAt (RingHom.id F)
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

-- === MOD: OAI.NumberTheory.ABC.HeightPrice.Spec ===
section
section
namespace OAI.NumberTheory.ABC.HeightPrice
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Real
variable {K : Type} [Field K] [NumberField K]
public def Menu (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {ζ h p : ℝ} {a : Place K → ℝ},
    s.Nonempty → L.supp ⊆ s →
    0 < ζ → ζ ≤ 1 → 16 ≤ ζ * h → log (Nat.card X) ≤ ζ * h / 8 →
    Gauge.Light a →
    Gauge.mean a ≤ -ζ * h / 2 →
    (∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v (10 * h))) →
    (∀ (v : Place K), ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T - Y) x) ≤ exp (a v)) →
    H.val L T ≤ ↑(p + (Flat.width s + 1) * 300 / ζ)
public def HasPrice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ H : ColdPrice K, Menu H ∧ H.ProductFormulaAt (RingHom.id K)
end OAI.NumberTheory.ABC.HeightPrice
end


section
namespace ABCFreyBridge

private lemma radical_eq (n : ℕ) : OAI.NumberTheory.ABC.radical n = _root_.OMA.S_mo_471583.radical n := rfl

private lemma radical_pos {n : ℕ} : 1 ≤ _root_.OMA.S_mo_471583.radical n := by
  have hne : _root_.OMA.S_mo_471583.radical n ≠ 0 := by
    simp only [_root_.OMA.S_mo_471583.radical]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).ne_zero
  omega

private lemma radical_dvd_le {m n : ℕ} (hn : 0 < n) (hd : m ∣ n) :
    _root_.OMA.S_mo_471583.radical m ≤ _root_.OMA.S_mo_471583.radical n := by
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · exact Nat.primeFactors_mono hd hn.ne'
  · intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_le

private lemma radical_27_mul_le (z : ℕ) :
    _root_.OMA.S_mo_471583.radical (27 * z) ≤ 3 * _root_.OMA.S_mo_471583.radical z := by
  by_cases hz : z = 0
  · simp [hz, _root_.OMA.S_mo_471583.radical]
  have hsub : (27 * z).primeFactors ⊆ insert 3 z.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp.1.dvd_mul.mp hp.2.1 with h27 | hdz
    · have : p ∣ 3 ^ 3 := by simpa using h27
      have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_three).mp (hp.1.dvd_of_dvd_pow this)
      simp [hp3]
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hp.1, hdz, hz⟩)
  calc _root_.OMA.S_mo_471583.radical (27 * z)
      = (27 * z).primeFactors.prod id := rfl
    _ ≤ (insert 3 z.primeFactors).prod id :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => by
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · norm_num
          · exact (Nat.prime_of_mem_primeFactors hp').one_le)
    _ ≤ 3 * z.primeFactors.prod id := by
        by_cases h3 : 3 ∈ z.primeFactors
        · rw [Finset.insert_eq_of_mem h3]
          omega
        · rw [Finset.prod_insert h3]; rfl

theorem of_conjecture (hABC : OAI.NumberTheory.ABC.Conjecture) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
      2 ≤ X → 0 < z → Even z → 0 < Y → X.Coprime z → B < _root_.OMA.S_mo_471583.radical z →
      Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
      (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
      2 * (X : ℝ) ≤ ((_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε)) ^ 2 := by
  intro ε hε _
  obtain ⟨K, hK, hbound⟩ := hABC (ε / 2) (by positivity)
  let C : ℝ := 2 * K ^ 2 * (3 : ℝ) ^ (2 + ε)
  have hCpos : 0 < C := by positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (C ^ (ε⁻¹))
  refine ⟨B, fun X z Y _ hz _ _ hcop hrad heq ⟨r, s, t, hsum, hsym, hprod⟩ => ?_⟩
  -- Sort r, s, t as u ≥ v ≥ w
  have hsort : ∃ u v w : ℤ, w ≤ v ∧ v ≤ u ∧ u + v + w = 0 ∧
      u * v + v * w + w * u = -3 * (X : ℤ) ∧ u * v * w = Y := by
    by_cases h1 : s ≤ r
    · by_cases h2 : t ≤ s
      · exact ⟨r, s, t, h2, h1, hsum, hsym, hprod⟩
      · by_cases h3 : t ≤ r
        · exact ⟨r, t, s, by omega, h3, by linarith, by linarith, by linarith⟩
        · exact ⟨t, r, s, h1, by omega, by linarith, by linarith, by linarith⟩
    · by_cases h2 : t ≤ r
      · exact ⟨s, r, t, h2, by omega, by linarith, by linarith, by linarith⟩
      · by_cases h3 : t ≤ s
        · exact ⟨s, t, r, by omega, h3, by linarith, by linarith, by linarith⟩
        · exact ⟨t, s, r, by omega, by omega, by linarith, by linarith, by linarith⟩
  obtain ⟨u, v, w, hwv, hvu, hs, hp, hr⟩ := hsort
  let a : ℤ := u - v
  let b : ℤ := v - w
  let c : ℤ := u - w
  have hdisc : (a * b * c) ^ 2 = (27 * (z : ℤ)) ^ 2 := by
    have h1 : (a * b * c) ^ 2 = 27 * (4 * (X : ℤ) ^ 3 - Y ^ 2) := by
      have hu : u = -(v + w) := by linarith
      have hx : 3 * (X : ℤ) = v ^ 2 + v * w + w ^ 2 := by
        rw [hu] at hp; linarith
      have hy : Y = -(v + w) * v * w := by
        rw [hu] at hr; exact hr.symm
      have h27 : 27 * (4 * (X : ℤ) ^ 3 - Y ^ 2) = 4 * (3 * (X : ℤ)) ^ 3 - 27 * Y ^ 2 := by ring
      rw [h27, hx, hy]
      dsimp only [a, b, c]
      rw [hu]; ring
    linarith
  have habc_eq_z : a * b * c = 27 * (z : ℤ) := by
    have ha0 : 0 ≤ a := by omega
    have hb0 : 0 ≤ b := by omega
    have hc0 : 0 ≤ c := by omega
    have hmul0 : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha0 hb0) hc0
    have hz0 : 0 ≤ 27 * (z : ℤ) := by positivity
    have hfac : (a * b * c - 27 * (z : ℤ)) * (a * b * c + 27 * (z : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h <;> linarith
  have ha_pos : 0 < a := by
    by_contra h
    have : a = 0 := by omega
    rw [this] at habc_eq_z; norm_num at habc_eq_z; omega
  have hb_pos : 0 < b := by
    by_contra h
    have : b = 0 := by omega
    rw [this] at habc_eq_z; norm_num at habc_eq_z; omega
  have hc_eq : c = a + b := by dsimp [a, b, c]; ring
  have h9X : 9 * (X : ℤ) = a ^ 2 + a * b + b ^ 2 := by
    have hsumsq : a ^ 2 + b ^ 2 + c ^ 2 = 18 * (X : ℤ) := by
      have h0 : (u + v + w) ^ 2 = 0 := by rw [hs]; norm_num
      have h1 : a ^ 2 + b ^ 2 + c ^ 2 = 2 * (u + v + w) ^ 2 - 6 * (u * v + v * w + w * u) := by
        dsimp only [a, b, c]; ring
      rw [h1, h0, hp]; ring
    rw [hc_eq] at hsumsq
    linarith
  -- Convert to ℕ
  let an : ℕ := a.toNat
  let bn : ℕ := b.toNat
  let cn : ℕ := c.toNat
  have ha_eq : (an : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
  have hb_eq : (bn : ℤ) = b := Int.toNat_of_nonneg hb_pos.le
  have hc_eq' : (cn : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hcn : an + bn = cn := by exact_mod_cast (by linarith : (an : ℤ) + bn = cn)
  have hzn : an * bn * cn = 27 * z := by
    have : (an : ℤ) * bn * cn = 27 * z := by rw [ha_eq, hb_eq, hc_eq']; exact habc_eq_z
    exact_mod_cast this
  have h9Xn : 9 * X = an ^ 2 + an * bn + bn ^ 2 := by
    have : (9 : ℤ) * X = (an : ℤ) ^ 2 + an * bn + bn ^ 2 := by rw [ha_eq, hb_eq]; exact h9X
    exact_mod_cast this
  let d : ℕ := Nat.gcd an bn
  have han_pos : 0 < an := by exact_mod_cast (ha_eq.symm ▸ ha_pos : (0 : ℤ) < an)
  have hbn_pos : 0 < bn := by exact_mod_cast (hb_eq.symm ▸ hb_pos : (0 : ℤ) < bn)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left bn han_pos
  have hda : d ∣ an := Nat.gcd_dvd_left an bn
  have hdb : d ∣ bn := Nat.gcd_dvd_right an bn
  have hdc : d ∣ cn := hcn ▸ dvd_add hda hdb
  -- Show d ≤ 3 using gcd(X, z) = 1
  have hd_dvd_9X : d ^ 2 ∣ 9 * X := by
    rcases hda with ⟨a1, ha1⟩
    rcases hdb with ⟨b1, hb1⟩
    refine ⟨a1 ^ 2 + a1 * b1 + b1 ^ 2, ?_⟩
    rw [h9Xn, ha1, hb1]; ring
  have hd_dvd_27z : d ^ 3 ∣ 27 * z := by
    rcases hda with ⟨a1, ha1⟩
    rcases hdb with ⟨b1, hb1⟩
    rcases hdc with ⟨c1, hc1⟩
    refine ⟨a1 * b1 * c1, ?_⟩
    rw [← hzn, ha1, hb1, hc1]; ring
  have hd_le3 : d ≤ 3 := by
    have hd_dvd_27 : d ^ 2 ∣ 27 := by
      have hg : d ^ 2 ∣ Nat.gcd (9 * X) (27 * z) :=
        Nat.dvd_gcd hd_dvd_9X (dvd_trans ⟨d, by ring⟩ hd_dvd_27z)
      have hgcd_le : Nat.gcd (9 * X) (27 * z) ∣ 27 := by
        have h1 : Nat.gcd (9 * X) (27 * z) ∣ 9 * Nat.gcd X (3 * z) := by
          rw [show 27 * z = 9 * (3 * z) by ring, Nat.gcd_mul_left]
        have h2 : Nat.gcd X (3 * z) ∣ 3 := by
          have hg1 : Nat.gcd X (3 * z) ∣ X := Nat.gcd_dvd_left X (3 * z)
          have hg2 : Nat.gcd X (3 * z) ∣ 3 * z := Nat.gcd_dvd_right X (3 * z)
          have hcz : Nat.Coprime (Nat.gcd X (3 * z)) z := hcop.coprime_dvd_left hg1
          exact hcz.dvd_of_dvd_mul_right hg2
        exact dvd_trans h1 (by simpa using Nat.mul_dvd_mul_left 9 h2)
      exact dvd_trans hg hgcd_le
    have hle5 : d ≤ 5 := by
      by_contra h
      have h6 : 6 ≤ d := by omega
      have h27 : d ^ 2 ≤ 27 := Nat.le_of_dvd (by norm_num) hd_dvd_27
      have h36 : 36 ≤ d ^ 2 := by
        simpa [sq] using Nat.mul_le_mul h6 h6
      omega
    interval_cases d <;> first | omega | norm_num at hd_dvd_27
  have ha'pos : 0 < an / d := Nat.div_pos (Nat.le_of_dvd han_pos hda) hd_pos
  have hb'pos : 0 < bn / d := Nat.div_pos (Nat.le_of_dvd hbn_pos hdb) hd_pos
  have hsum' : an / d + bn / d = cn / d :=
    Nat.eq_of_mul_eq_mul_left hd_pos (by
      rw [mul_add, Nat.mul_div_cancel' hda, Nat.mul_div_cancel' hdb, Nat.mul_div_cancel' hdc, hcn])
  have hc'pos : 0 < cn / d := by omega
  have hcop' : Nat.Coprime (an / d) (bn / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hdvd' : (an / d) * (bn / d) * (cn / d) ∣ 27 * z := by
    refine ⟨d ^ 3, ?_⟩
    have hae := Nat.mul_div_cancel' hda
    have hbe := Nat.mul_div_cancel' hdb
    have hce := Nat.mul_div_cancel' hdc
    calc 27 * z = an * bn * cn := hzn.symm
      _ = (d * (an / d)) * (d * (bn / d)) * (d * (cn / d)) := by rw [hae, hbe, hce]
      _ = (an / d) * (bn / d) * (cn / d) * d ^ 3 := by ring
  have hrad_le : (_root_.OMA.S_mo_471583.radical ((an / d) * (bn / d) * (cn / d)) : ℝ) ≤ 3 * (_root_.OMA.S_mo_471583.radical z : ℝ) := by
    exact_mod_cast le_trans (radical_dvd_le (by positivity) hdvd') (radical_27_mul_le z)
  have hbc : ((cn / d : ℕ) : ℝ) ≤ K * (_root_.OMA.S_mo_471583.radical ((an / d) * (bn / d) * (cn / d)) : ℝ) ^ (1 + ε / 2) :=
    hbound (an / d) (bn / d) (cn / d) ha'pos hb'pos hc'pos hsum' hcop'
  have hc_le : (cn : ℝ) ≤ 3 * K * (3 * (_root_.OMA.S_mo_471583.radical z : ℝ)) ^ (1 + ε / 2) := by
    have hce : (cn : ℝ) = (d : ℝ) * ((cn / d : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdc).symm
    rw [hce]
    have h1 : (d : ℝ) ≤ 3 := by exact_mod_cast hd_le3
    have h2 : (_root_.OMA.S_mo_471583.radical ((an / d) * (bn / d) * (cn / d)) : ℝ) ^ (1 + ε / 2) ≤
        (3 * (_root_.OMA.S_mo_471583.radical z : ℝ)) ^ (1 + ε / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le (by positivity)
    calc (d : ℝ) * ((cn / d : ℕ) : ℝ)
        ≤ 3 * (K * (_root_.OMA.S_mo_471583.radical ((an / d) * (bn / d) * (cn / d)) : ℝ) ^ (1 + ε / 2)) :=
          mul_le_mul h1 hbc (Nat.cast_nonneg _) (by norm_num)
      _ ≤ 3 * (K * (3 * (_root_.OMA.S_mo_471583.radical z : ℝ)) ^ (1 + ε / 2)) := by
          gcongr
      _ = 3 * K * (3 * (_root_.OMA.S_mo_471583.radical z : ℝ)) ^ (1 + ε / 2) := by ring
  have h9X_le_c2 : 9 * (X : ℝ) ≤ (cn : ℝ) ^ 2 := by
    have : 9 * X ≤ cn ^ 2 := by
      calc 9 * X = an ^ 2 + an * bn + bn ^ 2 := h9Xn
        _ ≤ an ^ 2 + an * bn + an * bn + bn ^ 2 := by omega
        _ = (an + bn) ^ 2 := by ring
        _ = cn ^ 2 := by rw [hcn]
    exact_mod_cast this
  have hRpos : (0 : ℝ) < (_root_.OMA.S_mo_471583.radical z : ℝ) := by exact_mod_cast radical_pos (n := z)
  have hC_le_R : C ≤ (_root_.OMA.S_mo_471583.radical z : ℝ) ^ ε := by
    have hB_lt_R : (B : ℝ) < (_root_.OMA.S_mo_471583.radical z : ℝ) := by exact_mod_cast hrad
    have hCpow : C ^ (ε⁻¹) < (_root_.OMA.S_mo_471583.radical z : ℝ) := lt_trans hB hB_lt_R
    have := Real.rpow_le_rpow (by positivity) hCpow.le hε.le
    rw [← Real.rpow_mul hCpos.le, inv_mul_cancel₀ hε.ne', Real.rpow_one] at this
    exact this
  calc 2 * (X : ℝ)
      ≤ 2 * ((cn : ℝ) ^ 2 / 9) := by linarith
    _ ≤ 2 * ((3 * K * (3 * (_root_.OMA.S_mo_471583.radical z : ℝ)) ^ (1 + ε / 2)) ^ 2 / 9) := by
        gcongr
    _ = C * ((_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε / 2)) ^ 2 := by
        dsimp only [C]
        rw [Real.mul_rpow (by norm_num) hRpos.le]
        have h3p : ((3 : ℝ) ^ (1 + ε / 2)) ^ 2 = (3 : ℝ) ^ (2 + ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
        have : (3 * K * ((3 : ℝ) ^ (1 + ε / 2) * (_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε / 2))) ^ 2 =
            9 * K ^ 2 * ((3 : ℝ) ^ (1 + ε / 2)) ^ 2 * ((_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε / 2)) ^ 2 := by ring
        rw [this, h3p]; ring
    _ ≤ (_root_.OMA.S_mo_471583.radical z : ℝ) ^ ε * ((_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε / 2)) ^ 2 := by
        gcongr
    _ = ((_root_.OMA.S_mo_471583.radical z : ℝ) ^ (1 + ε)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hRpos.le, ← Real.rpow_mul hRpos.le, ← Real.rpow_add hRpos]
        congr 1; push_cast; ring

end ABCFreyBridge
end


namespace OMA.R_mo_471583_R1_H2_R1_Aux._ABC_TGT

def H1 : Prop :=
  OAI.NumberTheory.ABC.FiniteObstruction → OAI.NumberTheory.ABC.Conjecture

def H2 : Prop :=
  OAI.NumberTheory.ABC.Cost.NoTransport → OAI.NumberTheory.ABC.FiniteObstruction

def H3 : Prop :=
  OAI.NumberTheory.ABC.HeightPrice.HasPrice → OAI.NumberTheory.ABC.Cost.NoTransport

def H4 : Prop :=
  OAI.NumberTheory.ABC.HeightPrice.HasPrice

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_471583_R1_H2_R1_Aux._ABC_H2R3.H1 :=
  fun h1 h2 h3 h4 => ABCFreyBridge.of_conjecture (h1 (h2 (h3 h4)))

end OMA.R_mo_471583_R1_H2_R1_Aux._ABC_TGT

namespace OMA.R_mo_471583_R1_H2_R1

open OMA.S_mo_471583 (IsABCTriple ProductBound radical)

def H1 : Prop := OMA.R_mo_471583_R1_H2_R1_Aux._ABC_TGT.H1
def H2 : Prop := OMA.R_mo_471583_R1_H2_R1_Aux._ABC_TGT.H2
def H3 : Prop := OMA.R_mo_471583_R1_H2_R1_Aux._ABC_TGT.H3
def H4 : Prop := OMA.R_mo_471583_R1_H2_R1_Aux._ABC_TGT.H4

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_471583_R1.H2 := by
  intro h1 h2 h3 h4 _hprod ε hε
  have habc := OMA.R_mo_471583_R1_H2_R1_Aux._ABC_R1.main
    OMA.R_mo_471583_R1_H2_R1_Aux._abc_h1_sol
    (OMA.R_mo_471583_R1_H2_R1_Aux._ABC_H2R3.main
      (OMA.R_mo_471583_R1_H2_R1_Aux._ABC_TGT.main h1 h2 h3 h4)
      OMA.R_mo_471583_R1_H2_R1_Aux._abc_h2r3h2_sol)
  have hfin := habc ε hε
  let S : Finset (ℕ × ℕ × ℕ) := hfin.toFinset
  let ratio : ℕ × ℕ × ℕ → ℝ := fun t => (t.2.2 : ℝ) / (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + ε)
  let C : ℝ := 2 + ∑ t ∈ S, ratio t
  have hratio_nn : ∀ t, 0 ≤ ratio t := fun t => div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hCpos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ t ∈ S, ratio t := Finset.sum_nonneg (fun t _ => hratio_nn t)
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro a b c habc_t _hsmall
  obtain ⟨ha, hb, hc, hadd, hab, hac, hbc⟩ := habc_t
  have hrad_pos : 0 < (radical (a * b * c) : ℝ) := by
    have hne : radical (a * b * c) ≠ 0 := by
      simp only [radical]
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact_mod_cast Nat.pos_of_ne_zero hne
  have hpow_pos : 0 < (radical (a * b * c) : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hrad_pos _
  by_cases hbad : (radical (a * b * c) : ℝ) ^ (1 + ε) < (c : ℝ)
  · have hmem : (a, b, c) ∈ S := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨ha, hb, hc, ?_, hadd, hbad⟩
      intro x hx y hy hxy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hac
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl hxy
    have hle : ratio (a, b, c) ≤ ∑ t ∈ S, ratio t :=
      Finset.single_le_sum (fun t _ => hratio_nn t) hmem
    have hlt : ratio (a, b, c) < C := by linarith
    dsimp [ratio] at hlt
    exact (div_lt_iff₀ hpow_pos).mp hlt
  · push Not at hbad
    have hCgt1 : 1 < C := by
      have hsum_nn : 0 ≤ ∑ t ∈ S, ratio t := Finset.sum_nonneg (fun t _ => hratio_nn t)
      linarith
    calc (c : ℝ) ≤ 1 * (radical (a * b * c) : ℝ) ^ (1 + ε) := by linarith
      _ < C * (radical (a * b * c) : ℝ) ^ (1 + ε) := mul_lt_mul_of_pos_right hCgt1 hpow_pos

end OMA.R_mo_471583_R1_H2_R1
