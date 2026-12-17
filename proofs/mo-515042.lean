import OMAStatements.S_mo_515042

namespace MO515042

open OMA.S_mo_515042 MvPowerSeries

noncomputable section

scoped instance factPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

section BaseRings

/-- The unramified quadratic extension `ℤ₃[i]` (`i² = -1`) represented as pairs over `ℤ_[3]`. -/
structure Z3i where
  re : ℤ_[3]
  im : ℤ_[3]

/-- The residue field `𝔽₉ = ℤ/3ℤ[i]` (`i² = -1`). -/
structure ZMod3i where
  re : ZMod 3
  im : ZMod 3
  deriving DecidableEq

namespace ZMod3i

lemma ext {x y : ZMod3i} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

instance : Zero ZMod3i := ⟨⟨0, 0⟩⟩
instance : One ZMod3i := ⟨⟨1, 0⟩⟩
instance : Add ZMod3i := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg ZMod3i := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub ZMod3i := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul ZMod3i := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re : (0 : ZMod3i).re = 0 := rfl
@[simp] lemma zero_im : (0 : ZMod3i).im = 0 := rfl
@[simp] lemma one_re : (1 : ZMod3i).re = 1 := rfl
@[simp] lemma one_im : (1 : ZMod3i).im = 0 := rfl
@[simp] lemma add_re (x y : ZMod3i) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : ZMod3i) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : ZMod3i) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : ZMod3i) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : ZMod3i) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : ZMod3i) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : ZMod3i) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : ZMod3i) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing ZMod3i where
  add_assoc a b c := by apply ZMod3i.ext <;> simp [add_assoc]
  zero_add a := by apply ZMod3i.ext <;> simp
  add_zero a := by apply ZMod3i.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply ZMod3i.ext <;> simp
  add_comm a b := by apply ZMod3i.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply ZMod3i.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply ZMod3i.ext <;> simp <;> ring
  one_mul a := by apply ZMod3i.ext <;> simp
  mul_one a := by apply ZMod3i.ext <;> simp
  left_distrib a b c := by apply ZMod3i.ext <;> simp <;> ring
  right_distrib a b c := by apply ZMod3i.ext <;> simp <;> ring
  zero_mul a := by apply ZMod3i.ext <;> simp
  mul_zero a := by apply ZMod3i.ext <;> simp
  mul_comm a b := by apply ZMod3i.ext <;> simp <;> ring

instance : CharP ZMod3i 3 := by
  refine ⟨fun n => ?_⟩
  have hcast : ∀ k : ℕ, (k : ZMod3i) = ⟨(k : ZMod 3), 0⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => apply ZMod3i.ext <;> simp [Nat.cast_succ, ih]
  constructor
  · intro h
    have hre : (n : ZMod 3) = 0 := by
      have := congrArg ZMod3i.re h
      rw [hcast] at this
      exact this
    exact (ZMod.natCast_eq_zero_iff n 3).1 hre
  · intro h
    rw [hcast, (ZMod.natCast_eq_zero_iff n 3).2 h]
    rfl

lemma pow_nine (x : ZMod3i) : x ^ 9 = x := by
  rcases x with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

def ofZMod : ZMod 3 →+* ZMod3i where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by apply ZMod3i.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply ZMod3i.ext <;> simp

end ZMod3i

namespace Z3i

lemma ext {x y : Z3i} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; congr

instance : Zero Z3i := ⟨⟨0, 0⟩⟩
instance : One Z3i := ⟨⟨1, 0⟩⟩
instance : Add Z3i := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg Z3i := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub Z3i := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul Z3i := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re : (0 : Z3i).re = 0 := rfl
@[simp] lemma zero_im : (0 : Z3i).im = 0 := rfl
@[simp] lemma one_re : (1 : Z3i).re = 1 := rfl
@[simp] lemma one_im : (1 : Z3i).im = 0 := rfl
@[simp] lemma add_re (x y : Z3i) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : Z3i) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : Z3i) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : Z3i) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : Z3i) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : Z3i) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : Z3i) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : Z3i) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing Z3i where
  add_assoc a b c := by apply Z3i.ext <;> simp [add_assoc]
  zero_add a := by apply Z3i.ext <;> simp
  add_zero a := by apply Z3i.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Z3i.ext <;> simp
  add_comm a b := by apply Z3i.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply Z3i.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply Z3i.ext <;> simp <;> ring
  one_mul a := by apply Z3i.ext <;> simp
  mul_one a := by apply Z3i.ext <;> simp
  left_distrib a b c := by apply Z3i.ext <;> simp <;> ring
  right_distrib a b c := by apply Z3i.ext <;> simp <;> ring
  zero_mul a := by apply Z3i.ext <;> simp
  mul_zero a := by apply Z3i.ext <;> simp
  mul_comm a b := by apply Z3i.ext <;> simp <;> ring

def ofZ3 : ℤ_[3] →+* Z3i where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by apply Z3i.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply Z3i.ext <;> simp

@[simp] lemma ofZ3_re (a : ℤ_[3]) : (ofZ3 a).re = a := rfl
@[simp] lemma ofZ3_im (a : ℤ_[3]) : (ofZ3 a).im = 0 := rfl

lemma three_eq_mk : (3 : Z3i) = ⟨(3 : ℤ_[3]), 0⟩ := by
  rw [← map_ofNat ofZ3 3]; rfl

def I : Z3i := ⟨0, 1⟩

@[simp] lemma I_re : I.re = 0 := rfl
@[simp] lemma I_im : I.im = 1 := rfl
lemma I_sq : I ^ 2 = -1 := by apply Z3i.ext <;> simp [pow_two]

def conj : Z3i →+* Z3i where
  toFun x := ⟨x.re, -x.im⟩
  map_one' := by apply Z3i.ext <;> simp
  map_mul' a b := by
    apply Z3i.ext
    · simp
    · simp; ring
  map_zero' := by apply Z3i.ext <;> simp
  map_add' a b := by apply Z3i.ext <;> simp [add_comm]

def toZMod3i : Z3i →+* ZMod3i where
  toFun x := ⟨PadicInt.toZMod x.re, PadicInt.toZMod x.im⟩
  map_one' := by apply ZMod3i.ext <;> simp
  map_mul' a b := by apply ZMod3i.ext <;> simp
  map_zero' := by apply ZMod3i.ext <;> simp
  map_add' a b := by apply ZMod3i.ext <;> simp

@[simp] lemma toZMod3i_re (x : Z3i) : (toZMod3i x).re = PadicInt.toZMod x.re := rfl
@[simp] lemma toZMod3i_im (x : Z3i) : (toZMod3i x).im = PadicInt.toZMod x.im := rfl

lemma three_dvd_iff_toZMod (a : ℤ_[3]) : (3 : ℤ_[3]) ∣ a ↔ PadicInt.toZMod a = 0 := by
  have h1 : a ∈ RingHom.ker (PadicInt.toZMod (p := 3)) ↔ PadicInt.toZMod a = 0 := Iff.rfl
  rw [← h1, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  norm_num

lemma isUnit_of_toZMod_ne_zero {a : ℤ_[3]} (h : PadicInt.toZMod a ≠ 0) : IsUnit a := by
  by_contra hnu
  have hmem : a ∈ IsLocalRing.maximalIdeal ℤ_[3] :=
    (IsLocalRing.mem_maximalIdeal a).2 hnu
  rw [← PadicInt.ker_toZMod] at hmem
  exact h hmem

lemma three_dvd_iff_toZMod3i (x : Z3i) : (3 : Z3i) ∣ x ↔ toZMod3i x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_mul]
    have h30 : toZMod3i 3 = 0 := by
      rw [map_ofNat]
      exact CharP.cast_eq_zero ZMod3i 3
    rw [h30, zero_mul]
  · intro h
    have hre : PadicInt.toZMod x.re = 0 := congrArg ZMod3i.re h
    have him : PadicInt.toZMod x.im = 0 := congrArg ZMod3i.im h
    rcases (three_dvd_iff_toZMod x.re).2 hre with ⟨a, ha⟩
    rcases (three_dvd_iff_toZMod x.im).2 him with ⟨b, hb⟩
    refine ⟨⟨a, b⟩, ?_⟩
    rw [three_eq_mk]
    apply Z3i.ext <;> simp [ha, hb]

lemma three_mul_cancel {x y : Z3i} (h : (3 : Z3i) * x = (3 : Z3i) * y) : x = y := by
  have h3ne : (3 : ℤ_[3]) ≠ 0 := by
    intro h0
    have hnorm := PadicInt.norm_p (p := 3)
    rw [show ((3 : ℕ) : ℤ_[3]) = 3 by norm_num, h0, norm_zero] at hnorm
    norm_num at hnorm
  rw [three_eq_mk] at h
  have hre : (3 : ℤ_[3]) * x.re = (3 : ℤ_[3]) * y.re := by
    have := congrArg Z3i.re h
    simpa only [mul_re, zero_mul, sub_zero] using this
  have him : (3 : ℤ_[3]) * x.im = (3 : ℤ_[3]) * y.im := by
    have := congrArg Z3i.im h
    simpa only [mul_im, zero_mul, add_zero] using this
  apply Z3i.ext
  · exact mul_left_cancel₀ h3ne hre
  · exact mul_left_cancel₀ h3ne him

lemma isUnit_two_Z3 : IsUnit (2 : ℤ_[3]) := by
  refine isUnit_of_toZMod_ne_zero ?_
  have : PadicInt.toZMod (2 : ℤ_[3]) = (2 : ZMod 3) := map_ofNat _ 2
  rw [this]
  decide

def inv2 : ℤ_[3] := ((isUnit_two_Z3.unit⁻¹ : ℤ_[3]ˣ) : ℤ_[3])

lemma two_mul_inv2 : (2 : ℤ_[3]) * inv2 = 1 :=
  isUnit_two_Z3.mul_val_inv

def pi : Z3i := ⟨3, 3⟩

def u : Z3i := ⟨inv2, -inv2⟩

lemma u_mul_pi : u * pi = 3 := by
  rw [three_eq_mk]
  apply Z3i.ext
  · simp only [u, pi, mul_re, neg_mul, sub_neg_eq_add]
    have h2 : inv2 * 3 + inv2 * 3 = (2 * inv2) * 3 := by ring
    rw [h2, two_mul_inv2, one_mul]
  · simp only [u, pi, mul_im, neg_mul, add_neg_cancel]

lemma pi_mul_u : pi * u = 3 := by rw [mul_comm, u_mul_pi]

lemma u_mul_one_add_I : u * (1 + I) = 1 := by
  apply Z3i.ext
  · simp only [u, I, add_re, add_im, one_re, one_im, mul_re, add_zero, zero_add, mul_one,
      sub_neg_eq_add]
    have h2 : inv2 + inv2 = 2 * inv2 := by ring
    rw [h2, two_mul_inv2]
  · simp only [u, I, add_re, add_im, one_re, one_im, mul_im, add_zero, zero_add, mul_one,
      add_neg_cancel]

lemma pi_eq_three_mul : pi = 3 * (1 + I) := by
  rw [three_eq_mk]
  apply Z3i.ext <;> simp [pi, I]

lemma isUnit_u : IsUnit u :=
  IsUnit.of_mul_eq_one (1 + I) u_mul_one_add_I

lemma toZMod3i_pi : toZMod3i pi = 0 := by
  rw [pi_eq_three_mul, map_mul]
  have h30 : toZMod3i 3 = 0 := by
    rw [map_ofNat]
    exact CharP.cast_eq_zero ZMod3i 3
  rw [h30, zero_mul]

lemma toZMod3i_u : toZMod3i u = ⟨2, 1⟩ := by
  have hmul : toZMod3i u * toZMod3i (1 + I) = 1 := by
    rw [← map_mul, u_mul_one_add_I, map_one]
  have h1I : toZMod3i (1 + I) = ⟨1, 1⟩ := by apply ZMod3i.ext <;> simp [I]
  rw [h1I] at hmul
  rcases h : toZMod3i u with ⟨a, b⟩
  rw [h] at hmul
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hmul (by decide)

lemma isUnit_of_toZMod3i_ne_zero {x : Z3i} (hx : toZMod3i x ≠ 0) : IsUnit x := by
  have hsq : ∀ a b : ZMod 3, a * a + b * b = 0 → a = 0 ∧ b = 0 := by decide
  have hnorm_ne : PadicInt.toZMod (x.re * x.re + x.im * x.im) ≠ 0 := by
    rw [map_add, map_mul, map_mul]
    intro h0
    have hboth := hsq (PadicInt.toZMod x.re) (PadicInt.toZMod x.im) h0
    apply hx
    exact ZMod3i.ext hboth.1 hboth.2
  have huN : IsUnit (x.re * x.re + x.im * x.im) := isUnit_of_toZMod_ne_zero hnorm_ne
  refine IsUnit.of_mul_eq_one (ofZ3 ((huN.unit⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * conj x) ?_
  have hxc : x * conj x = ofZ3 (x.re * x.re + x.im * x.im) := by
    apply Z3i.ext
    · simp [conj]
    · simp [conj]; ring
  calc x * (ofZ3 ((huN.unit⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * conj x)
      = ofZ3 ((huN.unit⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * (x * conj x) := by ring
    _ = ofZ3 (((huN.unit⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) * (x.re * x.re + x.im * x.im)) := by rw [hxc, map_mul]
    _ = ofZ3 1 := by rw [huN.val_inv_mul]
    _ = 1 := map_one _

lemma isUnit_one_sub_pi_pow {k : ℕ} (hk : 1 ≤ k) : IsUnit (1 - pi ^ k) := by
  refine isUnit_of_toZMod3i_ne_zero ?_
  rw [map_sub, map_one, map_pow, toZMod3i_pi, zero_pow (by omega), sub_zero]
  decide

lemma pi_mul_cancel {x y : Z3i} (h : pi * x = pi * y) : x = y := by
  have h3 : (3 : Z3i) * x = (3 : Z3i) * y := by
    calc (3 : Z3i) * x = u * (pi * x) := by rw [← mul_assoc, u_mul_pi]
      _ = u * (pi * y) := by rw [h]
      _ = (3 : Z3i) * y := by rw [← mul_assoc, u_mul_pi]
  exact three_mul_cancel h3

lemma pi_dvd_iff_toZMod3i (x : Z3i) : pi ∣ x ↔ toZMod3i x = 0 := by
  rw [← three_dvd_iff_toZMod3i]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨(1 + I) * y, ?_⟩
    rw [pi_eq_three_mul]; ring
  · rintro ⟨y, rfl⟩
    refine ⟨u * y, ?_⟩
    rw [← mul_assoc, pi_mul_u]

end Z3i

end BaseRings

section LubinTateConstruction

def fPoly {σ : Type*} (s : MvPowerSeries σ Z3i) : MvPowerSeries σ Z3i :=
  MvPowerSeries.C Z3i.pi * s + s ^ 9

def fLT : MvPowerSeries (Fin 1) Z3i :=
  fPoly (MvPowerSeries.X (0 : Fin 1))

lemma constantCoeff_fPoly {σ : Type*} {s : MvPowerSeries σ Z3i} (hs : s.constantCoeff = 0) :
    (fPoly s).constantCoeff = 0 := by
  simp [fPoly, hs]

lemma hasSubst_fX (k : ℕ) :
    HasSubst (fun i : Fin k => fPoly (MvPowerSeries.X (R := Z3i) i)) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_fPoly (by simp)

lemma subst_zero_eq {σ τ : Type*} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {a : σ → MvPowerSeries τ S} (ha : HasSubst a) :
    MvPowerSeries.subst a (0 : MvPowerSeries σ R) = 0 := by
  simpa [MvPowerSeries.substAlgHom_apply] using map_zero (MvPowerSeries.substAlgHom ha)

lemma subst_sum_eq {σ τ ι : Type*} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {a : σ → MvPowerSeries τ S} (ha : HasSubst a) (s : Finset ι) (f : ι → MvPowerSeries σ R) :
    MvPowerSeries.subst a (∑ i ∈ s, f i) = ∑ i ∈ s, MvPowerSeries.subst a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subst_zero_eq ha]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, MvPowerSeries.subst_add ha, ih]

lemma subst_prod_eq {σ τ ι : Type*} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {a : σ → MvPowerSeries τ S} (ha : HasSubst a) (s : Finset ι) (f : ι → MvPowerSeries σ R) :
    MvPowerSeries.subst a (∏ i ∈ s, f i) = ∏ i ∈ s, MvPowerSeries.subst a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    simpa [MvPowerSeries.substAlgHom_apply] using map_one (MvPowerSeries.substAlgHom ha)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, MvPowerSeries.subst_mul ha, ih]

/-- Total degree of a multi-index `m : Fin k →₀ ℕ`. -/
def mdeg {k : ℕ} (m : Fin k →₀ ℕ) : ℕ :=
  ∑ i : Fin k, m i

lemma mdeg_zero (k : ℕ) : mdeg (0 : Fin k →₀ ℕ) = 0 := by
  simp [mdeg]

lemma mdeg_eq_zero_iff {k : ℕ} {m : Fin k →₀ ℕ} : mdeg m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext i
    have hle : m i ≤ mdeg m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  · rintro rfl; exact mdeg_zero k

lemma mdeg_add {k : ℕ} (m n : Fin k →₀ ℕ) : mdeg (m + n) = mdeg m + mdeg n := by
  simp [mdeg, Finset.sum_add_distrib]

lemma mdeg_single {k : ℕ} (i : Fin k) (c : ℕ) : mdeg (Finsupp.single i c) = c := by
  simp [mdeg, Finsupp.single_apply]

lemma mdeg_eq_one_iff {k : ℕ} {m : Fin k →₀ ℕ} :
    mdeg m = 1 ↔ ∃ i : Fin k, m = Finsupp.single i 1 := by
  constructor
  · intro h
    have hne : m ≠ 0 := fun h0 => by rw [h0, mdeg_zero] at h; omega
    obtain ⟨i, hi⟩ : ∃ i : Fin k, m i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Finsupp.ext hall)
    refine ⟨i, Finsupp.ext fun j => ?_⟩
    by_cases hji : j = i
    · subst hji
      have hle : m j ≤ mdeg m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [Finsupp.single_eq_same]
      omega
    · have hsum : m i + m j ≤ mdeg m := by
        have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have h1 := Finset.sum_le_sum_of_subset (f := fun t => m t) hsub
        rw [Finset.sum_pair (Ne.symm hji)] at h1
        exact h1
      simp only [Finsupp.single_eq_of_ne hji]
      omega
  · rintro ⟨i, rfl⟩
    exact mdeg_single i 1

/-- Finite set of all multi-indices `m : Fin k →₀ ℕ` of total degree `< d`. -/
def belowDeg (k d : ℕ) : Finset (Fin k →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.range d).image
    (fun f => Finsupp.equivFunOnFinite.symm f)

lemma mem_belowDeg {k d : ℕ} {m : Fin k →₀ ℕ} : m ∈ belowDeg k d ↔ ∀ i, m i < d := by
  simp only [belowDeg, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    exact hf i
  · intro hm
    exact ⟨fun i => m i, hm, by ext i; rfl⟩

lemma mem_belowDeg_of_mdeg_lt {k d : ℕ} {m : Fin k →₀ ℕ} (h : mdeg m < d) :
    m ∈ belowDeg k d := by
  rw [mem_belowDeg]
  intro i
  have hle : m i ≤ mdeg m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Truncate a power series to all terms with `mdeg m < d`. -/
def truncLT {k : ℕ} (d : ℕ) (φ : MvPowerSeries (Fin k) Z3i) : MvPowerSeries (Fin k) Z3i :=
  ∑ m ∈ (belowDeg k d).filter (fun m => mdeg m < d),
    MvPowerSeries.monomial m (MvPowerSeries.coeff m φ)

lemma coeff_truncLT {k : ℕ} (d : ℕ) (φ : MvPowerSeries (Fin k) Z3i) (m : Fin k →₀ ℕ) :
    MvPowerSeries.coeff m (truncLT d φ) = if mdeg m < d then MvPowerSeries.coeff m φ else 0 := by
  unfold truncLT
  rw [map_sum]
  by_cases h : mdeg m < d
  · rw [if_pos h, Finset.sum_eq_single m]
    · simp
    · intro b _ hbm
      rw [MvPowerSeries.coeff_monomial, if_neg (Ne.symm hbm)]
    · intro hm
      exact absurd (Finset.mem_filter.2 ⟨mem_belowDeg_of_mdeg_lt h, h⟩) hm
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbd : mdeg b < d := (Finset.mem_filter.1 hb).2
    have hne : m ≠ b := fun heq => h (heq ▸ hbd)
    rw [MvPowerSeries.coeff_monomial, if_neg hne]

lemma coeff_pow_eq_of_agree_lt {k : ℕ} {d : ℕ} (_hd : 2 ≤ d)
    {φ ψ : MvPowerSeries (Fin k) Z3i}
    (hφ0 : φ.constantCoeff = 0) (hψ0 : ψ.constantCoeff = 0)
    (hag : ∀ m, mdeg m < d → MvPowerSeries.coeff m φ = MvPowerSeries.coeff m ψ)
    {n : ℕ} (hn : 2 ≤ n) {m : Fin k →₀ ℕ} (hm : mdeg m ≤ d) :
    MvPowerSeries.coeff m (φ ^ n) = MvPowerSeries.coeff m (ψ ^ n) := by
  have hmul : ∀ (A B C D : MvPowerSeries (Fin k) Z3i),
      A.constantCoeff = 0 → C.constantCoeff = 0 →
      B.constantCoeff = 0 → D.constantCoeff = 0 →
      (∀ e, mdeg e < d → MvPowerSeries.coeff e A = MvPowerSeries.coeff e C) →
      (∀ e, mdeg e < d → MvPowerSeries.coeff e B = MvPowerSeries.coeff e D) →
      ∀ e, mdeg e ≤ d → MvPowerSeries.coeff e (A * B) = MvPowerSeries.coeff e (C * D) := by
    intro A B C D hA0 hC0 hB0 hD0 hAC hBD e he
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hadd : p.1 + p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff, hA0, hC0, zero_mul, zero_mul]
    · by_cases hp2 : p.2 = 0
      · rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, hB0, hD0, mul_zero, mul_zero]
      · have hpos1 : 0 < mdeg p.1 := Nat.pos_of_ne_zero fun h0 => hp1 (mdeg_eq_zero_iff.1 h0)
        have hpos2 : 0 < mdeg p.2 := Nat.pos_of_ne_zero fun h0 => hp2 (mdeg_eq_zero_iff.1 h0)
        have hsum : mdeg p.1 + mdeg p.2 = mdeg e := by rw [← mdeg_add, hadd]
        rw [hAC p.1 (by omega), hBD p.2 (by omega)]
  have hpow_lt : ∀ r : ℕ, 1 ≤ r → ∀ e, mdeg e < d →
      MvPowerSeries.coeff e (φ ^ r) = MvPowerSeries.coeff e (ψ ^ r) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero => simpa using hag
      | succ r =>
        intro e he
        rw [pow_succ, pow_succ]
        have h0φ : (φ ^ (r + 1)).constantCoeff = 0 := by rw [map_pow, hφ0, zero_pow (Nat.succ_ne_zero r)]
        have h0ψ : (ψ ^ (r + 1)).constantCoeff = 0 := by rw [map_pow, hψ0, zero_pow (Nat.succ_ne_zero r)]
        exact hmul _ _ _ _ h0φ h0ψ hφ0 hψ0 (ih (by omega)) hag e he.le
  cases n with
  | zero => omega
  | succ r =>
    have hr : 1 ≤ r := by omega
    rw [pow_succ, pow_succ]
    have h0φ : (φ ^ r).constantCoeff = 0 := by rw [map_pow, hφ0, zero_pow (by omega)]
    have h0ψ : (ψ ^ r).constantCoeff = 0 := by rw [map_pow, hψ0, zero_pow (by omega)]
    exact hmul _ _ _ _ h0φ h0ψ hφ0 hψ0 (hpow_lt r hr) hag m hm

lemma coeff_pow_lt_of_const_zero {k : ℕ} {φ : MvPowerSeries (Fin k) Z3i}
    (h0 : φ.constantCoeff = 0) :
    ∀ r : ℕ, ∀ m : Fin k →₀ ℕ, mdeg m < r → MvPowerSeries.coeff m (φ ^ r) = 0 := by
  intro r
  induction r with
  | zero => intro m hm; omega
  | succ r ih =>
    intro m hm
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hadd : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have hsum : mdeg p.1 + mdeg p.2 = mdeg m := by rw [← mdeg_add, hadd]
    by_cases hp2 : p.2 = 0
    · rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
    · have hpos2 : 0 < mdeg p.2 := Nat.pos_of_ne_zero fun h => hp2 (mdeg_eq_zero_iff.1 h)
      rw [ih p.1 (by omega), zero_mul]

lemma coeff_prod_fX_lt_mdeg {k : ℕ} (e m : Fin k →₀ ℕ) (h : mdeg m < mdeg e) :
    MvPowerSeries.coeff m (e.prod fun i n => (fPoly (MvPowerSeries.X (R := Z3i) i)) ^ n) = 0 := by
  have hprod_finset : ∀ (s : Finset (Fin k)) (a : Fin k →₀ ℕ),
      mdeg a < ∑ i ∈ s, e i →
      MvPowerSeries.coeff a (∏ i ∈ s, (fPoly (MvPowerSeries.X (R := Z3i) i)) ^ (e i)) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro a ha; simp at ha
    | insert j s hj ih =>
      intro a ha
      rw [Finset.prod_insert hj, MvPowerSeries.coeff_mul]
      rw [Finset.sum_insert hj] at ha
      refine Finset.sum_eq_zero fun p hp => ?_
      have hadd : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have hsum : mdeg p.1 + mdeg p.2 = mdeg a := by rw [← mdeg_add, hadd]
      by_cases h1 : mdeg p.1 < e j
      · rw [coeff_pow_lt_of_const_zero (constantCoeff_fPoly (by simp)) (e j) p.1 h1, zero_mul]
      · rw [ih p.2 (by omega), mul_zero]
  have heq : (e.prod fun i n => (fPoly (MvPowerSeries.X (R := Z3i) i)) ^ n) =
      ∏ i ∈ Finset.univ, (fPoly (MvPowerSeries.X (R := Z3i) i)) ^ (e i) := by
    rw [Finsupp.prod]
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.1 hi, pow_zero]
  rw [heq]
  exact hprod_finset Finset.univ m h

lemma coeff_prod_fX_eq_mdeg {k : ℕ} (e m : Fin k →₀ ℕ) (h : mdeg m = mdeg e) :
    MvPowerSeries.coeff m (e.prod fun i n => (fPoly (MvPowerSeries.X (R := Z3i) i)) ^ n) =
      if m = e then Z3i.pi ^ mdeg e else 0 := by
  have hsingle : ∀ (i : Fin k) (r : ℕ) (a : Fin k →₀ ℕ),
      mdeg a ≤ r → MvPowerSeries.coeff a ((fPoly (MvPowerSeries.X (R := Z3i) i)) ^ r) =
        if a = Finsupp.single i r then Z3i.pi ^ r else 0 := by
    intro i r
    induction r with
    | zero =>
      intro a ha
      have ha0 : a = 0 := mdeg_eq_zero_iff.1 (by omega)
      subst ha0
      simp
    | succ r ih =>
      intro a ha
      rw [pow_succ, MvPowerSeries.coeff_mul]
      have hf1 : ∀ b : Fin k →₀ ℕ, mdeg b ≤ 1 →
          MvPowerSeries.coeff b (fPoly (MvPowerSeries.X (R := Z3i) i)) =
            if b = Finsupp.single i 1 then Z3i.pi else 0 := by
        intro b hb
        unfold fPoly
        rw [map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
        have hpow9 : MvPowerSeries.coeff b ((MvPowerSeries.X (R := Z3i) i) ^ 9) = 0 := by
          rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, if_neg]
          intro heq
          have := congrArg mdeg heq
          rw [mdeg_single] at this
          omega
        rw [hpow9, add_zero]
        split_ifs with hbi <;> simp
      by_cases ha_eq : a = Finsupp.single i (r + 1)
      · rw [if_pos ha_eq]
        have hmem : (Finsupp.single i r, Finsupp.single i 1) ∈ Finset.HasAntidiagonal.antidiagonal a := by
          rw [Finset.HasAntidiagonal.mem_antidiagonal, ha_eq, ← Finsupp.single_add]
        rw [Finset.sum_eq_single (Finsupp.single i r, Finsupp.single i 1)]
        · rw [ih _ (by rw [mdeg_single]), if_pos rfl, hf1 _ (by rw [mdeg_single]), if_pos rfl,
            pow_succ]
        · intro p hp hne
          have hadd : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          have hsum : mdeg p.1 + mdeg p.2 = r + 1 := by
            rw [← mdeg_add, hadd, ha_eq, mdeg_single]
          by_cases hp2 : p.2 = 0
          · rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_fPoly (by simp), mul_zero]
          · have hpos2 : 0 < mdeg p.2 := Nat.pos_of_ne_zero fun h0 => hp2 (mdeg_eq_zero_iff.1 h0)
            by_cases h1 : mdeg p.1 < r
            · rw [ih _ h1.le, if_neg (fun heq => by have := congrArg mdeg heq; rw [mdeg_single] at this; omega), zero_mul]
            · have hm1 : mdeg p.1 = r := by omega
              have hm2 : mdeg p.2 = 1 := by omega
              rw [ih _ hm1.le, hf1 _ hm2.le]
              split_ifs with hq1 hq2
              · exfalso; exact hne (Prod.ext hq1 hq2)
              · simp
              · simp
              · simp
        · intro hnot; exact absurd hmem hnot
      · rw [if_neg ha_eq]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hadd : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have hsum : mdeg p.1 + mdeg p.2 = mdeg a := by rw [← mdeg_add, hadd]
        by_cases hp2 : p.2 = 0
        · rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_fPoly (by simp), mul_zero]
        · have hpos2 : 0 < mdeg p.2 := Nat.pos_of_ne_zero fun h0 => hp2 (mdeg_eq_zero_iff.1 h0)
          have hm1 : mdeg p.1 ≤ r := by omega
          rw [ih _ hm1]
          split_ifs with hq1
          · have hm2 : mdeg p.2 ≤ 1 := by
              have := congrArg mdeg hq1
              rw [mdeg_single] at this
              omega
            rw [hf1 _ hm2]
            split_ifs with hq2
            · exfalso
              apply ha_eq
              rw [← hadd, hq1, hq2, ← Finsupp.single_add]
            · simp
          · simp
  have hdeg_sum : ∀ s : Finset (Fin k), mdeg (∑ i ∈ s, Finsupp.single i (e i)) = ∑ i ∈ s, e i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [mdeg_zero]
    | insert t s ht ihs =>
      rw [Finset.sum_insert ht, Finset.sum_insert ht, mdeg_add, mdeg_single, ihs]
  have hprod_finset : ∀ (s : Finset (Fin k)) (a : Fin k →₀ ℕ),
      mdeg a ≤ ∑ i ∈ s, e i →
      MvPowerSeries.coeff a (∏ i ∈ s, (fPoly (MvPowerSeries.X (R := Z3i) i)) ^ (e i)) =
        if a = ∑ i ∈ s, Finsupp.single i (e i) then Z3i.pi ^ (∑ i ∈ s, e i) else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a ha
      simp only [Finset.sum_empty, Finset.prod_empty, pow_zero] at ha ⊢
      have ha0 : a = 0 := mdeg_eq_zero_iff.1 (by omega)
      subst ha0
      simp
    | insert j s hj ih =>
      intro a ha
      rw [Finset.sum_insert hj] at ha
      rw [Finset.prod_insert hj, MvPowerSeries.coeff_mul, Finset.sum_insert hj, Finset.sum_insert hj]
      by_cases ha_eq : a = Finsupp.single j (e j) + ∑ i ∈ s, Finsupp.single i (e i)
      · rw [if_pos ha_eq]
        have hmem : (Finsupp.single j (e j), ∑ i ∈ s, Finsupp.single i (e i)) ∈ Finset.HasAntidiagonal.antidiagonal a := by
          rw [Finset.HasAntidiagonal.mem_antidiagonal, ha_eq]
        rw [Finset.sum_eq_single (Finsupp.single j (e j), ∑ i ∈ s, Finsupp.single i (e i))]
        · rw [hsingle j (e j) _ (by rw [mdeg_single]), if_pos rfl,
            ih _ (by rw [hdeg_sum]), if_pos rfl, ← pow_add]
        · intro p hp hne
          have hadd : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          have hsum : mdeg p.1 + mdeg p.2 = e j + ∑ i ∈ s, e i := by
            rw [← mdeg_add, hadd, ha_eq, mdeg_add, mdeg_single, hdeg_sum]
          by_cases h1 : mdeg p.1 < e j
          · rw [hsingle j (e j) p.1 h1.le,
              if_neg (fun heq => by have := congrArg mdeg heq; rw [mdeg_single] at this; omega), zero_mul]
          · have h2 : mdeg p.2 ≤ ∑ i ∈ s, e i := by omega
            rw [ih p.2 h2]
            split_ifs with hq2
            · have hm1 : mdeg p.1 = e j := by rw [hq2, hdeg_sum] at hsum; omega
              rw [hsingle j (e j) p.1 hm1.le]
              split_ifs with hq1
              · exfalso; exact hne (Prod.ext hq1 hq2)
              · simp
            · simp
        · intro hnot; exact absurd hmem hnot
      · rw [if_neg ha_eq]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hadd : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have hsum : mdeg p.1 + mdeg p.2 = mdeg a := by rw [← mdeg_add, hadd]
        by_cases h1 : mdeg p.1 ≤ e j
        · rw [hsingle j (e j) p.1 h1]
          split_ifs with hq1
          · have h2 : mdeg p.2 ≤ ∑ i ∈ s, e i := by
              have := congrArg mdeg hq1
              rw [mdeg_single] at this
              omega
            rw [ih p.2 h2]
            split_ifs with hq2
            · exfalso; apply ha_eq; rw [← hadd, hq1, hq2]
            · simp
          · simp
        · have h2 : mdeg p.2 < ∑ i ∈ s, e i := by omega
          rw [ih p.2 h2.le,
            if_neg (fun heq => by have := congrArg mdeg heq; rw [hdeg_sum] at this; omega), mul_zero]
  have heq_prod : (e.prod fun i n => (fPoly (MvPowerSeries.X (R := Z3i) i)) ^ n) =
      ∏ i ∈ Finset.univ, (fPoly (MvPowerSeries.X (R := Z3i) i)) ^ (e i) := by
    rw [Finsupp.prod]
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      rw [Finsupp.notMem_support_iff.1 hi, pow_zero]
  have heq_sum : ∑ i ∈ (Finset.univ : Finset (Fin k)), Finsupp.single i (e i) = e := by
    ext i
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [heq_prod, hprod_finset Finset.univ m h.le, heq_sum]
  rfl

lemma coeff_subst_fX_split {k : ℕ} (φ : MvPowerSeries (Fin k) Z3i) (m : Fin k →₀ ℕ) :
    MvPowerSeries.coeff m (φ.subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i))) =
      Z3i.pi ^ mdeg m * MvPowerSeries.coeff m φ +
      MvPowerSeries.coeff m ((truncLT (mdeg m) φ).subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i))) := by
  have hsub := hasSubst_fX k
  rw [MvPowerSeries.coeff_subst hsub φ m, MvPowerSeries.coeff_subst hsub (truncLT (mdeg m) φ) m]
  have hfin : ∀ ψ : MvPowerSeries (Fin k) Z3i,
      (∑ᶠ e : Fin k →₀ ℕ, MvPowerSeries.coeff e ψ •
        MvPowerSeries.coeff m (e.prod fun i n => (fPoly (MvPowerSeries.X (R := Z3i) i)) ^ n)) =
      ∑ e ∈ belowDeg k (mdeg m + 1), MvPowerSeries.coeff e ψ *
        MvPowerSeries.coeff m (e.prod fun i n => (fPoly (MvPowerSeries.X (R := Z3i) i)) ^ n) := by
    intro ψ
    rw [finsum_eq_sum_of_support_subset _ (s := belowDeg k (mdeg m + 1))]
    · rfl
    · intro e he
      rw [Function.mem_support] at he
      have hle : mdeg e ≤ mdeg m := by
        by_contra hgt
        push Not at hgt
        exact he (by rw [coeff_prod_fX_lt_mdeg e m hgt, smul_zero])
      exact mem_belowDeg_of_mdeg_lt (by omega)
  rw [hfin φ, hfin (truncLT (mdeg m) φ)]
  have hm_mem : m ∈ belowDeg k (mdeg m + 1) := mem_belowDeg_of_mdeg_lt (by omega)
  rw [← Finset.add_sum_erase _ _ hm_mem, ← Finset.add_sum_erase _ _ hm_mem]
  have hm_eq : MvPowerSeries.coeff m (m.prod fun i n => (fPoly (MvPowerSeries.X (R := Z3i) i)) ^ n) =
      Z3i.pi ^ mdeg m := by
    rw [coeff_prod_fX_eq_mdeg m m rfl, if_pos rfl]
  rw [hm_eq, coeff_truncLT, if_neg (lt_irrefl _), zero_mul, zero_add, mul_comm (MvPowerSeries.coeff m φ)]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  have hne : e ≠ m := (Finset.mem_erase.1 he).1
  by_cases hlt : mdeg e < mdeg m
  · rw [coeff_truncLT, if_pos hlt]
  · rw [coeff_truncLT, if_neg hlt, zero_mul]
    by_cases hgt : mdeg m < mdeg e
    · rw [coeff_prod_fX_lt_mdeg e m hgt, mul_zero]
    · have heq : mdeg m = mdeg e := by omega
      rw [coeff_prod_fX_eq_mdeg e m heq, if_neg (Ne.symm hne), mul_zero]

lemma map_toZMod3i_fPoly_eq {k : ℕ} (P : MvPowerSeries (Fin k) Z3i) :
    MvPowerSeries.map Z3i.toZMod3i (fPoly P) = (MvPowerSeries.map Z3i.toZMod3i P) ^ 9 := by
  unfold fPoly
  rw [map_add, map_mul, map_pow, MvPowerSeries.map_C, Z3i.toZMod3i_pi, map_zero, zero_mul, zero_add]

lemma mod3_trunc_comm {k : ℕ} (d : ℕ) (φ : MvPowerSeries (Fin k) Z3i) :
    MvPowerSeries.map Z3i.toZMod3i
      ((truncLT d φ).subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i)) - fPoly (truncLT d φ)) = 0 := by
  rw [map_sub, MvPowerSeries.map_subst (hasSubst_fX k), map_toZMod3i_fPoly_eq]
  have hf_bar : (fun i : Fin k => MvPowerSeries.map Z3i.toZMod3i (fPoly (MvPowerSeries.X (R := Z3i) i))) =
      fun i : Fin k => (MvPowerSeries.X (R := ZMod3i) i) ^ 9 := by
    funext i
    rw [map_toZMod3i_fPoly_eq, MvPowerSeries.map_X]
  rw [hf_bar]
  have hsub_bar : HasSubst (fun i : Fin k => (MvPowerSeries.X (R := ZMod3i) i) ^ 9) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp
  set S := (belowDeg k d).filter (fun m => mdeg m < d)
  have hmap_trunc : MvPowerSeries.map Z3i.toZMod3i (truncLT d φ) =
      ∑ m ∈ S, MvPowerSeries.monomial m (Z3i.toZMod3i (MvPowerSeries.coeff m φ)) := by
    unfold truncLT
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => MvPowerSeries.map_monomial _ _ _
  rw [hmap_trunc]
  have hpow_sum : (∑ m ∈ S, MvPowerSeries.monomial m (Z3i.toZMod3i (MvPowerSeries.coeff m φ))) ^ 9 =
      ∑ m ∈ S, (MvPowerSeries.monomial m (Z3i.toZMod3i (MvPowerSeries.coeff m φ))) ^ 9 := by
    have h3 : ∀ A B : MvPowerSeries (Fin k) ZMod3i, (A + B) ^ 3 = A ^ 3 + B ^ 3 := by
      intro A B
      have hchar : CharP (MvPowerSeries (Fin k) ZMod3i) 3 := by
        refine ⟨fun n => ?_⟩
        constructor
        · intro h
          have hc := congrArg MvPowerSeries.constantCoeff h
          rw [map_natCast, map_zero] at hc
          exact (CharP.cast_eq_zero_iff ZMod3i 3 n).1 hc
        · intro h
          have h0 : (n : ZMod3i) = 0 := (CharP.cast_eq_zero_iff ZMod3i 3 n).2 h
          rw [← map_natCast (MvPowerSeries.C (σ := Fin k) (R := ZMod3i)), h0, map_zero]
      exact add_pow_char A B 3
    have h9 : ∀ A B : MvPowerSeries (Fin k) ZMod3i, (A + B) ^ 9 = A ^ 9 + B ^ 9 := fun A B => by
      calc (A + B) ^ 9 = ((A + B) ^ 3) ^ 3 := by ring
        _ = (A ^ 3 + B ^ 3) ^ 3 := by rw [h3]
        _ = (A ^ 3) ^ 3 + (B ^ 3) ^ 3 := by rw [h3]
        _ = A ^ 9 + B ^ 9 := by ring
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h9, ih]
  rw [hpow_sum, subst_sum_eq hsub_bar, sub_eq_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hmon_eq : ∀ (c : ZMod3i), MvPowerSeries.monomial m c =
      MvPowerSeries.C c * m.prod (fun i n => (MvPowerSeries.X (R := ZMod3i) i) ^ n) := by
    intro c
    ext e
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
    have hprod : m.prod (fun i n => (MvPowerSeries.X (R := ZMod3i) i) ^ n) =
        MvPowerSeries.monomial m (1 : ZMod3i) := by
      have h1 : (m.prod fun i n => (MvPowerSeries.X (R := ZMod3i) i) ^ n) =
          ∏ i ∈ m.support, MvPowerSeries.monomial (Finsupp.single i (m i)) (1 : ZMod3i) := by
        rw [Finsupp.prod]
        refine Finset.prod_congr rfl fun i _ => MvPowerSeries.X_pow_eq i (m i)
      rw [h1]
      have hgen : ∀ s : Finset (Fin k),
          ∏ i ∈ s, MvPowerSeries.monomial (Finsupp.single i (m i)) (1 : ZMod3i) =
            MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i (m i)) (1 : ZMod3i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MvPowerSeries.monomial_zero_eq_C]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPowerSeries.monomial_mul_monomial, mul_one]
      have hsup : ∑ i ∈ m.support, Finsupp.single i (m i) = m := by
        ext j
        rw [Finsupp.finsetSum_apply]
        by_cases hj : j ∈ m.support
        · rw [Finset.sum_eq_single j]
          · simp
          · intro t _ htj; simp [htj]
          · intro h; exact absurd hj h
        · rw [Finsupp.notMem_support_iff.1 hj]
          refine Finset.sum_eq_zero fun t ht => ?_
          have htj : t ≠ j := fun h => hj (h ▸ ht)
          simp [htj]
      rw [hgen m.support, hsup]
    rw [hprod, MvPowerSeries.coeff_monomial]
    split_ifs <;> simp
  rw [hmon_eq, mul_pow, MvPowerSeries.subst_mul hsub_bar, MvPowerSeries.subst_C]
  have hC9 : (MvPowerSeries.C (σ := Fin k) (Z3i.toZMod3i (MvPowerSeries.coeff m φ))) ^ 9 =
      MvPowerSeries.C (Z3i.toZMod3i (MvPowerSeries.coeff m φ)) := by
    rw [← map_pow, ZMod3i.pow_nine]
  rw [hC9]
  congr 1
  rw [Finsupp.prod, subst_prod_eq hsub_bar, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MvPowerSeries.subst_pow hsub_bar, MvPowerSeries.subst_X hsub_bar, ← pow_mul, ← pow_mul, mul_comm]

/-- Next-degree Lubin–Tate step: given a series `prev` supported on `mdeg < d` (`d ≥ 2`), compute
the unique degree-`d` homogeneous correction. -/
def ltStep {k : ℕ} (d : ℕ) (hd : 2 ≤ d) (prev : MvPowerSeries (Fin k) Z3i)
    (hprev : truncLT d prev = prev) : MvPowerSeries (Fin k) Z3i :=
  fun m =>
    if mdeg m = d then
      let diff : Z3i := MvPowerSeries.coeff m
        (prev.subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i)) - fPoly prev)
      have hdiv : Z3i.pi ∣ diff := by
        rw [Z3i.pi_dvd_iff_toZMod3i]
        have h0 := congrArg (MvPowerSeries.coeff m) (mod3_trunc_comm d prev)
        rw [hprev, MvPowerSeries.coeff_map, map_zero] at h0
        exact h0
      (((Z3i.isUnit_one_sub_pi_pow (by omega : 1 ≤ d - 1)).unit⁻¹ : Z3iˣ) : Z3i) * hdiv.choose
    else 0

/-- Degree-`< n` truncation of the unique Lubin–Tate series with linear part `a`, defined by
ordinary `Nat` recursion! -/
def ltPoly {k : ℕ} (a : Fin k → Z3i) : ℕ → MvPowerSeries (Fin k) Z3i
  | 0 => 0
  | 1 => 0
  | 2 => ∑ i : Fin k, MvPowerSeries.C (a i) * MvPowerSeries.X i
  | d + 3 =>
    let prev := truncLT (d + 2) (ltPoly a (d + 2))
    prev + ltStep (d + 2) (by omega) prev (by
      ext e
      rw [coeff_truncLT, coeff_truncLT]
      split_ifs <;> rfl)

lemma coeff_ltPoly_ge {k : ℕ} (a : Fin k → Z3i) :
    ∀ n : ℕ, ∀ m : Fin k →₀ ℕ, n ≤ mdeg m → MvPowerSeries.coeff m (ltPoly a n) = 0 := by
  intro n
  cases n with
  | zero => intro m _; simp [ltPoly]
  | succ n =>
    cases n with
    | zero => intro m _; simp [ltPoly]
    | succ n =>
      cases n with
      | zero =>
        intro m hm
        simp only [ltPoly, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_neg, mul_zero]
        intro h; have := congrArg mdeg h; rw [mdeg_single] at this; omega
      | succ d =>
        intro m hm
        simp only [ltPoly, map_add, coeff_truncLT, if_neg (by omega : ¬ mdeg m < d + 2), zero_add]
        change (if mdeg m = d + 2 then _ else 0) = 0
        rw [if_neg (by omega)]

lemma truncLT_ltPoly {k : ℕ} (a : Fin k → Z3i) (n : ℕ) :
    truncLT n (ltPoly a n) = ltPoly a n := by
  ext m
  rw [coeff_truncLT]
  split_ifs with h
  · rfl
  · exact (coeff_ltPoly_ge a n m (by omega)).symm

lemma coeff_ltPoly_succ {k : ℕ} (a : Fin k → Z3i) (n : ℕ) (m : Fin k →₀ ℕ) (hm : mdeg m < n) :
    MvPowerSeries.coeff m (ltPoly a (n + 1)) = MvPowerSeries.coeff m (ltPoly a n) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      have hm0 : m = 0 := mdeg_eq_zero_iff.1 (by omega)
      subst hm0
      simp only [ltPoly, map_sum, map_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_neg, mul_zero]
      intro h; have := congrArg mdeg h; rw [mdeg_zero, mdeg_single] at this; omega
    | succ d =>
      simp only [ltPoly, map_add, coeff_truncLT, if_pos hm]
      have hstep0 : MvPowerSeries.coeff m (ltStep (d + 2) (by omega)
          (truncLT (d + 2) (ltPoly a (d + 2)))
          (by ext e; rw [coeff_truncLT, coeff_truncLT]; split_ifs <;> rfl)) = 0 := by
        change (if mdeg m = d + 2 then _ else 0) = 0
        rw [if_neg (by omega)]
      rw [hstep0, add_zero]

lemma coeff_ltPoly_of_le {k : ℕ} (a : Fin k → Z3i) {m : Fin k →₀ ℕ} {n₁ n₂ : ℕ}
    (h1 : mdeg m < n₁) (hle : n₁ ≤ n₂) :
    MvPowerSeries.coeff m (ltPoly a n₂) = MvPowerSeries.coeff m (ltPoly a n₁) := by
  induction hle with
  | refl => rfl
  | @step r hr ih =>
    have hlt : mdeg m < r := lt_of_lt_of_le h1 hr
    rw [coeff_ltPoly_succ a r m hlt, ih]

/-- The unique Lubin–Tate power series `ltSeries a` with linear part `a`. -/
def ltSeries {k : ℕ} (a : Fin k → Z3i) : MvPowerSeries (Fin k) Z3i :=
  fun m => MvPowerSeries.coeff m (ltPoly a (mdeg m + 1))

lemma truncLT_ltSeries {k : ℕ} (a : Fin k → Z3i) (d : ℕ) :
    truncLT d (ltSeries a) = ltPoly a d := by
  ext m
  rw [coeff_truncLT]
  by_cases h : mdeg m < d
  · rw [if_pos h]
    change MvPowerSeries.coeff m (ltPoly a (mdeg m + 1)) = MvPowerSeries.coeff m (ltPoly a d)
    exact (coeff_ltPoly_of_le a (Nat.lt_succ_self _) h).symm
  · rw [if_neg h]
    exact (coeff_ltPoly_ge a d m (by omega)).symm

lemma ltSeries_constantCoeff {k : ℕ} (a : Fin k → Z3i) :
    (ltSeries a).constantCoeff = 0 := by
  change MvPowerSeries.coeff 0 (ltPoly a (mdeg (0 : Fin k →₀ ℕ) + 1)) = 0
  rw [mdeg_zero]
  simp [ltPoly]

lemma ltSeries_coeff_single {k : ℕ} (a : Fin k → Z3i) (i : Fin k) :
    MvPowerSeries.coeff (Finsupp.single i 1) (ltSeries a) = a i := by
  change MvPowerSeries.coeff (Finsupp.single i 1) (ltPoly a (mdeg (Finsupp.single i 1) + 1)) = a i
  rw [mdeg_single]
  simp only [ltPoly, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_pos rfl, mul_one]
  · intro j _ hji
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_neg, mul_zero]
    intro h; apply hji
    have := congrArg (fun f : Fin k →₀ ℕ => f j) h
    simp [hji] at this
  · intro h; exact absurd (Finset.mem_univ i) h

lemma ltSeries_comm {k : ℕ} (a : Fin k → Z3i) :
    fPoly (ltSeries a) = (ltSeries a).subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i)) := by
  ext m
  set d := mdeg m with hd_def
  by_cases hd0 : d = 0
  · have hm0 : m = 0 := mdeg_eq_zero_iff.1 hd0
    subst hm0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_fPoly (ltSeries_constantCoeff a)]
    symm
    rw [MvPowerSeries.constantCoeff_subst (hasSubst_fX k), finsum_eq_zero_of_forall_eq_zero]
    intro e
    by_cases he0 : e = 0
    · rw [he0, MvPowerSeries.coeff_zero_eq_constantCoeff, ltSeries_constantCoeff, zero_smul]
    · obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
        by_contra hall; push Not at hall; exact he0 (Finsupp.ext hall)
      have h0 : (e.prod fun j n => (fPoly (MvPowerSeries.X (R := Z3i) j)) ^ n).constantCoeff = 0 := by
        rw [Finsupp.prod, map_prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) ?_
        rw [map_pow, constantCoeff_fPoly (by simp), zero_pow hi]
      rw [h0, smul_zero]
  · by_cases hd1 : d = 1
    · rcases mdeg_eq_one_iff.1 hd1 with ⟨i, rfl⟩
      rw [coeff_subst_fX_split, mdeg_single, pow_one, ltSeries_coeff_single]
      have htr0 : truncLT 1 (ltSeries a) = 0 := by
        rw [truncLT_ltSeries]; rfl
      rw [htr0, subst_zero_eq (hasSubst_fX k), map_zero, add_zero]
      unfold fPoly
      rw [map_add, MvPowerSeries.coeff_C_mul, ltSeries_coeff_single,
        coeff_pow_lt_of_const_zero (ltSeries_constantCoeff a) 9 _ (by rw [mdeg_single]; omega),
        add_zero]
    · have hd2 : 2 ≤ d := by omega
      obtain ⟨r, hr⟩ : ∃ r, d = r + 2 := ⟨d - 2, by omega⟩
      have hm_eq : mdeg m = r + 2 := by rw [← hd_def, hr]
      have htr_eq : truncLT (r + 2) (ltPoly a (r + 2)) = truncLT (r + 2) (ltSeries a) := by
        rw [truncLT_ltPoly, truncLT_ltSeries]
      have hcm : MvPowerSeries.coeff m (ltSeries a) =
          MvPowerSeries.coeff m (ltStep (r + 2) (by omega) (truncLT (r + 2) (ltSeries a))
            (by rw [truncLT_ltSeries, truncLT_ltPoly])) := by
        change MvPowerSeries.coeff m (ltPoly a (mdeg m + 1)) = _
        rw [hm_eq]
        have hlt_eq : ltPoly a (r + 3) =
            truncLT (r + 2) (ltPoly a (r + 2)) +
              ltStep (r + 2) (by omega) (truncLT (r + 2) (ltPoly a (r + 2))) (by
                ext e; rw [coeff_truncLT, coeff_truncLT]; split_ifs <;> rfl) := rfl
        rw [hlt_eq, map_add, coeff_truncLT, if_neg (by omega), zero_add]
        have hstep_congr : ∀ (P Q : MvPowerSeries (Fin k) Z3i)
            (hP : truncLT (r + 2) P = P) (hQ : truncLT (r + 2) Q = Q),
            P = Q → ltStep (r + 2) (by omega) P hP = ltStep (r + 2) (by omega) Q hQ := by
          intro P Q hP hQ hPQ; subst hPQ; rfl
        rw [hstep_congr _ _ _ (by rw [truncLT_ltSeries, truncLT_ltPoly]) htr_eq]
      have hspec : Z3i.pi * (1 - Z3i.pi ^ (r + 1)) * MvPowerSeries.coeff m (ltSeries a) =
          MvPowerSeries.coeff m
            ((truncLT (r + 2) (ltSeries a)).subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i)) -
              fPoly (truncLT (r + 2) (ltSeries a))) := by
        rw [hcm]
        change Z3i.pi * (1 - Z3i.pi ^ (r + 1)) * (if mdeg m = r + 2 then _ else 0) = _
        rw [if_pos hm_eq]
        set hu := Z3i.isUnit_one_sub_pi_pow (by omega : 1 ≤ r + 1)
        set hdiv : Z3i.pi ∣ MvPowerSeries.coeff m
            ((truncLT (r + 2) (ltSeries a)).subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i)) -
              fPoly (truncLT (r + 2) (ltSeries a))) := by
          rw [Z3i.pi_dvd_iff_toZMod3i]
          have h0 := congrArg (MvPowerSeries.coeff m) (mod3_trunc_comm (r + 2) (ltSeries a))
          rw [MvPowerSeries.coeff_map, map_zero] at h0
          exact h0
        calc Z3i.pi * (1 - Z3i.pi ^ (r + 1)) * (((hu.unit⁻¹ : Z3iˣ) : Z3i) * hdiv.choose)
            = Z3i.pi * (((1 - Z3i.pi ^ (r + 1)) * ((hu.unit⁻¹ : Z3iˣ) : Z3i)) * hdiv.choose) := by ring
          _ = Z3i.pi * (1 * hdiv.choose) := by rw [hu.mul_val_inv]
          _ = Z3i.pi * hdiv.choose := by rw [one_mul]
          _ = _ := hdiv.choose_spec.symm
      have hpow_pi : Z3i.pi * (1 - Z3i.pi ^ (r + 1)) = Z3i.pi - Z3i.pi ^ (r + 2) := by
        rw [mul_sub, mul_one, ← pow_succ']
      rw [hpow_pi, sub_mul, map_sub] at hspec
      have hpow9_eq : MvPowerSeries.coeff m ((ltSeries a) ^ 9) =
          MvPowerSeries.coeff m ((truncLT (r + 2) (ltSeries a)) ^ 9) := by
        refine coeff_pow_eq_of_agree_lt (by omega) (ltSeries_constantCoeff a) ?_ ?_ (by omega) hm_eq.le
        · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_truncLT, if_pos (by rw [mdeg_zero]; omega),
            MvPowerSeries.coeff_zero_eq_constantCoeff, ltSeries_constantCoeff]
        · intro e he; rw [coeff_truncLT, if_pos he]
      have hf_trunc : MvPowerSeries.coeff m (fPoly (truncLT (r + 2) (ltSeries a))) =
          MvPowerSeries.coeff m ((truncLT (r + 2) (ltSeries a)) ^ 9) := by
        unfold fPoly
        rw [map_add, MvPowerSeries.coeff_C_mul, coeff_truncLT, if_neg (by omega), mul_zero, zero_add]
      rw [hf_trunc, ← hpow9_eq] at hspec
      rw [coeff_subst_fX_split, hm_eq]
      conv_lhs => unfold fPoly
      rw [map_add, MvPowerSeries.coeff_C_mul]
      linear_combination hspec

theorem ltSeries_unique {k : ℕ} (a : Fin k → Z3i) (φ : MvPowerSeries (Fin k) Z3i)
    (h0 : φ.constantCoeff = 0)
    (h1 : ∀ i : Fin k, MvPowerSeries.coeff (Finsupp.single i 1) φ = a i)
    (hcomm : fPoly φ = φ.subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i))) :
    φ = ltSeries a := by
  have hdeg : ∀ d : ℕ, ∀ m : Fin k →₀ ℕ, mdeg m = d →
      MvPowerSeries.coeff m φ = MvPowerSeries.coeff m (ltSeries a) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro m hm
      by_cases hd0 : d = 0
      · have hm0 : m = 0 := mdeg_eq_zero_iff.1 (by omega)
        subst hm0
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff, h0, ltSeries_constantCoeff]
      · by_cases hd1 : d = 1
        · rcases mdeg_eq_one_iff.1 (by omega : mdeg m = 1) with ⟨i, rfl⟩
          rw [h1 i, ltSeries_coeff_single]
        · have hd2 : 2 ≤ d := by omega
          have htrunc : truncLT d φ = truncLT d (ltSeries a) := by
            ext e
            rw [coeff_truncLT, coeff_truncLT]
            split_ifs with he
            · exact ih (mdeg e) he e rfl
            · rfl
          have hpow9 : MvPowerSeries.coeff m (φ ^ 9) = MvPowerSeries.coeff m ((ltSeries a) ^ 9) :=
            coeff_pow_eq_of_agree_lt hd2 h0 (ltSeries_constantCoeff a)
              (fun e he => ih (mdeg e) he e rfl) (by omega) hm.le
          have hc1 := congrArg (MvPowerSeries.coeff m) hcomm
          have hc2 := congrArg (MvPowerSeries.coeff m) (ltSeries_comm a)
          rw [coeff_subst_fX_split, hm] at hc1 hc2
          unfold fPoly at hc1 hc2
          rw [map_add, MvPowerSeries.coeff_C_mul] at hc1 hc2
          rw [htrunc, hpow9] at hc1
          have hsub : (Z3i.pi - Z3i.pi ^ d) * MvPowerSeries.coeff m φ =
              (Z3i.pi - Z3i.pi ^ d) * MvPowerSeries.coeff m (ltSeries a) := by
            linear_combination hc1 - hc2
          have hfac : Z3i.pi - Z3i.pi ^ d = Z3i.pi * (1 - Z3i.pi ^ (d - 1)) := by
            rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [hfac, mul_assoc, mul_assoc] at hsub
          have hsub2 := Z3i.pi_mul_cancel hsub
          have hu := Z3i.isUnit_one_sub_pi_pow (by omega : 1 ≤ d - 1)
          exact hu.mul_left_cancel hsub2
  ext m
  exact hdeg (mdeg m) m rfl

/-- The 1-dimensional Lubin–Tate formal group law `G(X, Y)` over `Z3i`. -/
def G : MvPowerSeries (Fin 2) Z3i := ltSeries ![1, 1]

/-- The Lubin–Tate endomorphism `[a]_G(Z)` over `Z3i`. -/
def endLT (a : Z3i) : MvPowerSeries (Fin 1) Z3i := ltSeries ![a]

lemma G_constantCoeff : G.constantCoeff = 0 := ltSeries_constantCoeff _
lemma endLT_constantCoeff (a : Z3i) : (endLT a).constantCoeff = 0 := ltSeries_constantCoeff _

lemma G_coeff_single (i : Fin 2) : MvPowerSeries.coeff (Finsupp.single i 1) G = 1 := by
  have := ltSeries_coeff_single ![1, 1] i
  fin_cases i <;> exact this

lemma endLT_coeff_single (a : Z3i) : MvPowerSeries.coeff (Finsupp.single 0 1) (endLT a) = a :=
  ltSeries_coeff_single ![a] 0

lemma constantCoeff_subst_zero_of_zero {m n : ℕ} {φ : MvPowerSeries (Fin m) Z3i}
    {a : Fin m → MvPowerSeries (Fin n) Z3i} (hφ0 : φ.constantCoeff = 0)
    (ha0 : ∀ j, (a j).constantCoeff = 0) :
    (φ.subst a).constantCoeff = 0 := by
  have ha := hasSubst_of_constantCoeff_zero ha0
  rw [MvPowerSeries.constantCoeff_subst ha, finsum_eq_zero_of_forall_eq_zero]
  intro e
  by_cases he0 : e = 0
  · rw [he0, MvPowerSeries.coeff_zero_eq_constantCoeff, hφ0, zero_smul]
  · obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
      by_contra hall; push Not at hall; exact he0 (Finsupp.ext hall)
    have hc0 : (e.prod fun t r => (a t) ^ r).constantCoeff = 0 := by
      rw [Finsupp.prod, map_prod]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj) ?_
      rw [map_pow, ha0 j, zero_pow hj]
    rw [hc0, smul_zero]

lemma coeff_single_subst_of_zero {m n : ℕ} {φ : MvPowerSeries (Fin m) Z3i}
    {a : Fin m → MvPowerSeries (Fin n) Z3i} (hφ0 : φ.constantCoeff = 0)
    (ha0 : ∀ j, (a j).constantCoeff = 0) (i : Fin n) :
    MvPowerSeries.coeff (Finsupp.single i 1) (φ.subst a) =
      ∑ j : Fin m, MvPowerSeries.coeff (Finsupp.single j 1) φ *
        MvPowerSeries.coeff (Finsupp.single i 1) (a j) := by
  have ha := hasSubst_of_constantCoeff_zero ha0
  rw [MvPowerSeries.coeff_subst ha]
  have hge2 : ∀ e : Fin m →₀ ℕ, 2 ≤ mdeg e →
      MvPowerSeries.coeff (Finsupp.single i 1) (e.prod fun j r => (a j) ^ r) = 0 := by
    intro e he
    have hprod_deg : ∀ (s : Finset (Fin m)) (t : Fin n →₀ ℕ),
        mdeg t < ∑ j ∈ s, e j →
        MvPowerSeries.coeff t (∏ j ∈ s, (a j) ^ (e j)) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro t ht; simp at ht
      | insert j s hj ih =>
        intro t ht
        rw [Finset.prod_insert hj, MvPowerSeries.coeff_mul]
        rw [Finset.sum_insert hj] at ht
        refine Finset.sum_eq_zero fun p hp => ?_
        have hadd : p.1 + p.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have hsum : mdeg p.1 + mdeg p.2 = mdeg t := by rw [← mdeg_add, hadd]
        by_cases h1 : mdeg p.1 < e j
        · rw [coeff_pow_lt_of_const_zero (ha0 j) (e j) p.1 h1, zero_mul]
        · rw [ih p.2 (by omega), mul_zero]
    have hfull : (e.prod fun j r => (a j) ^ r) = ∏ j ∈ Finset.univ, (a j) ^ (e j) := by
      rw [Finsupp.prod]
      refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
        rw [Finsupp.notMem_support_iff.1 hj, pow_zero]
    rw [hfull]
    exact hprod_deg Finset.univ (Finsupp.single i 1) (by rw [mdeg_single]; exact he)
  have hsupp : Function.support (fun e : Fin m →₀ ℕ =>
      MvPowerSeries.coeff e φ • MvPowerSeries.coeff (Finsupp.single i 1) (e.prod fun j r => (a j) ^ r)) ⊆
      Finset.univ.image (fun j : Fin m => Finsupp.single j 1) := by
    intro e he
    rw [Function.mem_support] at he
    by_cases hd0 : mdeg e = 0
    · exact absurd (by rw [mdeg_eq_zero_iff.1 hd0, MvPowerSeries.coeff_zero_eq_constantCoeff,
        hφ0, zero_smul]) he
    · by_cases hd1 : mdeg e = 1
      · rcases mdeg_eq_one_iff.1 hd1 with ⟨j, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · exact absurd (by rw [hge2 e (by omega), smul_zero]) he
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.prod_single_index (by simp), pow_one, smul_eq_mul]
  · intro j₁ _ j₂ _ hEq
    by_contra hne
    have := congrArg (fun f : Fin m →₀ ℕ => f j₁) hEq
    simp [Ne.symm hne] at this

lemma fPoly_subst_comm {m n : ℕ} {φ : MvPowerSeries (Fin m) Z3i}
    {a : Fin m → MvPowerSeries (Fin n) Z3i} (ha0 : ∀ j, (a j).constantCoeff = 0)
    (hφ : fPoly φ = φ.subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i)))
    (ha_comm : ∀ j, fPoly (a j) = (a j).subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i))) :
    fPoly (φ.subst a) = (φ.subst a).subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i)) := by
  have ha := hasSubst_of_constantCoeff_zero ha0
  have hcompL : fPoly (φ.subst a) = (fPoly φ).subst a := by
    unfold fPoly
    rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_mul ha, MvPowerSeries.subst_C,
      MvPowerSeries.subst_pow ha]
  rw [hcompL, hφ]
  have h1 := congrFun (MvPowerSeries.subst_comp_subst (hasSubst_fX m) ha) φ
  have h2 := congrFun (MvPowerSeries.subst_comp_subst ha (hasSubst_fX n)) φ
  dsimp only [Function.comp_apply] at h1 h2
  rw [h1, h2]
  congr 1
  funext j
  have hfj : (fPoly (MvPowerSeries.X (R := Z3i) j)).subst a = fPoly (a j) := by
    unfold fPoly
    rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_mul ha, MvPowerSeries.subst_C,
      MvPowerSeries.subst_pow ha, MvPowerSeries.subst_X ha]
  rw [hfj, ha_comm j]

lemma G_zero_right : G.subst ![MvPowerSeries.X (R := Z3i) (0 : Fin 1), 0] = MvPowerSeries.X 0 := by
  have ha0 : ∀ j : Fin 2, (![MvPowerSeries.X (R := Z3i) (0 : Fin 1), (0 : MvPowerSeries (Fin 1) Z3i)] j).constantCoeff = 0 :=
    fun j => by fin_cases j <;> simp
  have h1 : G.subst ![MvPowerSeries.X (R := Z3i) (0 : Fin 1), 0] = ltSeries ![1] := by
    refine ltSeries_unique ![1] _ (constantCoeff_subst_zero_of_zero G_constantCoeff ha0) ?_ ?_
    · intro i; fin_cases i
      rw [coeff_single_subst_of_zero G_constantCoeff ha0, Fin.sum_univ_two]
      change MvPowerSeries.coeff (Finsupp.single 0 1) G * MvPowerSeries.coeff (Finsupp.single 0 1) (MvPowerSeries.X 0) +
        MvPowerSeries.coeff (Finsupp.single 1 1) G * MvPowerSeries.coeff (Finsupp.single 0 1) 0 = 1
      rw [G_coeff_single 0, MvPowerSeries.coeff_X, if_pos rfl, map_zero]
      simp
    · exact fPoly_subst_comm ha0 (ltSeries_comm ![1, 1]) fun j => by
        fin_cases j
        · exact (MvPowerSeries.subst_X (hasSubst_fX 1) 0).symm
        · change fPoly 0 = MvPowerSeries.subst _ 0
          rw [subst_zero_eq (hasSubst_fX 1)]
          simp [fPoly]
  have h2 : MvPowerSeries.X (R := Z3i) (0 : Fin 1) = ltSeries ![1] := by
    refine ltSeries_unique ![1] _ (by simp) (fun i => by fin_cases i; simp) ?_
    exact (MvPowerSeries.subst_X (hasSubst_fX 1) 0).symm
  rw [h1, h2]

lemma G_comm : G.subst ![MvPowerSeries.X (R := Z3i) (1 : Fin 2), MvPowerSeries.X 0] = G := by
  have ha0 : ∀ j : Fin 2, (![MvPowerSeries.X (R := Z3i) (1 : Fin 2), MvPowerSeries.X 0] j).constantCoeff = 0 :=
    fun j => by fin_cases j <;> simp
  refine ltSeries_unique ![1, 1] _ (constantCoeff_subst_zero_of_zero G_constantCoeff ha0) ?_ ?_
  · intro i
    rw [coeff_single_subst_of_zero G_constantCoeff ha0, Fin.sum_univ_two]
    have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    change MvPowerSeries.coeff (Finsupp.single 0 1) G * MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X 1) +
      MvPowerSeries.coeff (Finsupp.single 1 1) G * MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X 0) =
      (![1, 1] : Fin 2 → Z3i) i
    rw [G_coeff_single 0, G_coeff_single 1, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
    fin_cases i
    · simp [h01]
    · simp [Ne.symm h01]
  · exact fPoly_subst_comm ha0 (ltSeries_comm ![1, 1]) fun j => by
      fin_cases j
      · exact (MvPowerSeries.subst_X (hasSubst_fX 2) 1).symm
      · exact (MvPowerSeries.subst_X (hasSubst_fX 2) 0).symm

lemma G_assoc :
    G.subst ![G.subst ![MvPowerSeries.X (R := Z3i) (0 : Fin 3), MvPowerSeries.X 1], MvPowerSeries.X 2] =
    G.subst ![MvPowerSeries.X (R := Z3i) (0 : Fin 3), G.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]] := by
  have h01_0 : ∀ j : Fin 2, (![MvPowerSeries.X (R := Z3i) (0 : Fin 3), MvPowerSeries.X 1] j).constantCoeff = 0 :=
    fun j => by fin_cases j <;> simp
  have h12_0 : ∀ j : Fin 2, (![MvPowerSeries.X (R := Z3i) (1 : Fin 3), MvPowerSeries.X 2] j).constantCoeff = 0 :=
    fun j => by fin_cases j <;> simp
  have hG01_0 := constantCoeff_subst_zero_of_zero G_constantCoeff h01_0
  have hG12_0 := constantCoeff_subst_zero_of_zero G_constantCoeff h12_0
  have hL0 : ∀ j : Fin 2, (![G.subst ![MvPowerSeries.X (R := Z3i) (0 : Fin 3), MvPowerSeries.X 1], MvPowerSeries.X 2] j).constantCoeff = 0 :=
    fun j => by fin_cases j <;> simp [hG01_0]
  have hR0 : ∀ j : Fin 2, (![MvPowerSeries.X (R := Z3i) (0 : Fin 3), G.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]] j).constantCoeff = 0 :=
    fun j => by fin_cases j <;> simp [hG12_0]
  have hne : ∀ a b : Fin 3, a ≠ b → Finsupp.single a 1 ≠ Finsupp.single b 1 := by
    intro a b hab h
    have := congrArg (fun f : Fin 3 →₀ ℕ => f a) h
    simp [hab.symm] at this
  have hG01_comm := fPoly_subst_comm h01_0 (ltSeries_comm ![1, 1]) fun j => by
    fin_cases j
    · exact (MvPowerSeries.subst_X (hasSubst_fX 3) 0).symm
    · exact (MvPowerSeries.subst_X (hasSubst_fX 3) 1).symm
  have hG12_comm := fPoly_subst_comm h12_0 (ltSeries_comm ![1, 1]) fun j => by
    fin_cases j
    · exact (MvPowerSeries.subst_X (hasSubst_fX 3) 1).symm
    · exact (MvPowerSeries.subst_X (hasSubst_fX 3) 2).symm
  have hL : G.subst ![G.subst ![MvPowerSeries.X (R := Z3i) (0 : Fin 3), MvPowerSeries.X 1], MvPowerSeries.X 2] =
      ltSeries ![1, 1, 1] := by
    refine ltSeries_unique ![1, 1, 1] _ (constantCoeff_subst_zero_of_zero G_constantCoeff hL0) ?_ ?_
    · intro i
      rw [coeff_single_subst_of_zero G_constantCoeff hL0, Fin.sum_univ_two]
      change MvPowerSeries.coeff (Finsupp.single 0 1) G *
          MvPowerSeries.coeff (Finsupp.single i 1) (G.subst ![MvPowerSeries.X 0, MvPowerSeries.X 1]) +
        MvPowerSeries.coeff (Finsupp.single 1 1) G *
          MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X 2) = (![1, 1, 1] : Fin 3 → Z3i) i
      rw [coeff_single_subst_of_zero G_constantCoeff h01_0, Fin.sum_univ_two]
      change MvPowerSeries.coeff (Finsupp.single 0 1) G *
          (MvPowerSeries.coeff (Finsupp.single 0 1) G * MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X 0) +
           MvPowerSeries.coeff (Finsupp.single 1 1) G * MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X 1)) +
        MvPowerSeries.coeff (Finsupp.single 1 1) G *
          MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X 2) = (![1, 1, 1] : Fin 3 → Z3i) i
      rw [G_coeff_single 0, G_coeff_single 1, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X,
        MvPowerSeries.coeff_X]
      fin_cases i <;> simp [hne]
    · exact fPoly_subst_comm hL0 (ltSeries_comm ![1, 1]) fun j => by
        fin_cases j
        · exact hG01_comm
        · exact (MvPowerSeries.subst_X (hasSubst_fX 3) 2).symm
  have hR : G.subst ![MvPowerSeries.X (R := Z3i) (0 : Fin 3), G.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]] =
      ltSeries ![1, 1, 1] := by
    refine ltSeries_unique ![1, 1, 1] _ (constantCoeff_subst_zero_of_zero G_constantCoeff hR0) ?_ ?_
    · intro i
      rw [coeff_single_subst_of_zero G_constantCoeff hR0, Fin.sum_univ_two]
      change MvPowerSeries.coeff (Finsupp.single 0 1) G *
          MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X 0) +
        MvPowerSeries.coeff (Finsupp.single 1 1) G *
          MvPowerSeries.coeff (Finsupp.single i 1) (G.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]) =
        (![1, 1, 1] : Fin 3 → Z3i) i
      rw [coeff_single_subst_of_zero G_constantCoeff h12_0, Fin.sum_univ_two]
      change MvPowerSeries.coeff (Finsupp.single 0 1) G *
          MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X 0) +
        MvPowerSeries.coeff (Finsupp.single 1 1) G *
          (MvPowerSeries.coeff (Finsupp.single 0 1) G * MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X 1) +
           MvPowerSeries.coeff (Finsupp.single 1 1) G * MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.X 2)) =
        (![1, 1, 1] : Fin 3 → Z3i) i
      rw [G_coeff_single 0, G_coeff_single 1, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X,
        MvPowerSeries.coeff_X]
      fin_cases i <;> simp [hne]
    · exact fPoly_subst_comm hR0 (ltSeries_comm ![1, 1]) fun j => by
        fin_cases j
        · exact (MvPowerSeries.subst_X (hasSubst_fX 3) 0).symm
        · exact hG12_comm
  rw [hL, hR]

lemma endLT_zero : endLT 0 = 0 := by
  symm
  refine ltSeries_unique ![0] 0 (by simp) (fun i => by fin_cases i; simp) ?_
  rw [subst_zero_eq (hasSubst_fX 1)]
  simp [fPoly]

lemma endLT_one : endLT 1 = MvPowerSeries.X 0 := by
  symm
  refine ltSeries_unique ![1] (MvPowerSeries.X 0) (by simp) (fun i => by fin_cases i; simp) ?_
  exact (MvPowerSeries.subst_X (hasSubst_fX 1) 0).symm

lemma endLT_pi : endLT Z3i.pi = fLT := by
  symm
  refine ltSeries_unique ![Z3i.pi] fLT (constantCoeff_fPoly (by simp)) ?_ ?_
  · intro i; fin_cases i
    change MvPowerSeries.coeff (Finsupp.single 0 1) (MvPowerSeries.C Z3i.pi * MvPowerSeries.X 0 +
      (MvPowerSeries.X 0) ^ 9) = Z3i.pi
    rw [map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_pos rfl, mul_one,
      MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, if_neg, add_zero]
    intro h; have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h; simp at this
  · have hsub := hasSubst_fX 1
    have hf : fLT = MvPowerSeries.C Z3i.pi * MvPowerSeries.X 0 + (MvPowerSeries.X 0) ^ 9 := rfl
    conv_rhs => rw [hf]
    rw [MvPowerSeries.subst_add hsub, MvPowerSeries.subst_mul hsub, MvPowerSeries.subst_C,
      MvPowerSeries.subst_pow hsub, MvPowerSeries.subst_X hsub]
    rfl

lemma endLT_add (a b : Z3i) :
    endLT (a + b) = G.subst ![endLT a, endLT b] := by
  have ha0 : ∀ j : Fin 2, (![endLT a, endLT b] j).constantCoeff = 0 :=
    fun j => by fin_cases j <;> exact endLT_constantCoeff _
  symm
  refine ltSeries_unique ![a + b] (G.subst ![endLT a, endLT b])
    (constantCoeff_subst_zero_of_zero G_constantCoeff ha0) ?_ ?_
  · intro i; fin_cases i
    rw [coeff_single_subst_of_zero G_constantCoeff ha0, Fin.sum_univ_two]
    change MvPowerSeries.coeff (Finsupp.single 0 1) G * MvPowerSeries.coeff (Finsupp.single 0 1) (endLT a) +
      MvPowerSeries.coeff (Finsupp.single 1 1) G * MvPowerSeries.coeff (Finsupp.single 0 1) (endLT b) = a + b
    rw [G_coeff_single 0, G_coeff_single 1, endLT_coeff_single a, endLT_coeff_single b]
    simp
  · exact fPoly_subst_comm ha0 (ltSeries_comm ![1, 1]) fun j => by
      fin_cases j
      · exact ltSeries_comm ![a]
      · exact ltSeries_comm ![b]

lemma endLT_mul (a b : Z3i) :
    endLT (a * b) = (endLT a).subst ![endLT b] := by
  have ha0 : ∀ j : Fin 1, (![endLT b] j).constantCoeff = 0 :=
    fun j => by fin_cases j; exact endLT_constantCoeff b
  symm
  refine ltSeries_unique ![a * b] ((endLT a).subst ![endLT b])
    (constantCoeff_subst_zero_of_zero (endLT_constantCoeff a) ha0) ?_ ?_
  · intro i; fin_cases i
    rw [coeff_single_subst_of_zero (endLT_constantCoeff a) ha0, Fin.sum_univ_one]
    change MvPowerSeries.coeff (Finsupp.single 0 1) (endLT a) *
      MvPowerSeries.coeff (Finsupp.single 0 1) (endLT b) = a * b
    rw [endLT_coeff_single a, endLT_coeff_single b]
  · exact fPoly_subst_comm ha0 (ltSeries_comm ![a]) fun j => by
      fin_cases j; exact ltSeries_comm ![b]

/-- Exact vanishing of Lubin–Tate coefficients in degrees `2 ≤ mdeg m ≤ 8`. -/
lemma ltSeries_coeff_low_zero {k : ℕ} (a : Fin k → Z3i) {m : Fin k →₀ ℕ}
    (h2 : 2 ≤ mdeg m) (h8 : mdeg m ≤ 8) :
    MvPowerSeries.coeff m (ltSeries a) = 0 := by
  have hind : ∀ d : ℕ, 2 ≤ d → d ≤ 8 → ∀ e : Fin k →₀ ℕ, mdeg e = d →
      MvPowerSeries.coeff e (ltSeries a) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro hd2 hd8 e he
      have htr : truncLT d (ltSeries a) =
          ∑ i : Fin k, MvPowerSeries.C (a i) * MvPowerSeries.X i := by
        ext t
        rw [coeff_truncLT, map_sum]
        by_cases ht0 : mdeg t = 0
        · rw [if_pos (by omega), mdeg_eq_zero_iff.1 ht0, MvPowerSeries.coeff_zero_eq_constantCoeff,
            ltSeries_constantCoeff]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          simp
        · by_cases ht1 : mdeg t = 1
          · rcases mdeg_eq_one_iff.1 ht1 with ⟨j, rfl⟩
            rw [if_pos (by omega), ltSeries_coeff_single]
            rw [Finset.sum_eq_single j]
            · rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_pos rfl, mul_one]
            · intro i _ hij
              rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_neg, mul_zero]
              intro h; apply hij
              have := congrArg (fun f : Fin k →₀ ℕ => f i) h
              simp [hij] at this
            · intro h; exact absurd (Finset.mem_univ j) h
          · by_cases hlt : mdeg t < d
            · rw [if_pos hlt, ih (mdeg t) hlt (by omega) (by omega) t rfl]
              symm
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_neg, mul_zero]
              intro h; have := congrArg mdeg h; rw [mdeg_single] at this; omega
            · rw [if_neg hlt]
              symm
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_neg, mul_zero]
              intro h; have := congrArg mdeg h; rw [mdeg_single] at this; omega
      have hcomm := congrArg (MvPowerSeries.coeff e) (ltSeries_comm a)
      rw [coeff_subst_fX_split, he] at hcomm
      have hpow9_0 : MvPowerSeries.coeff e ((ltSeries a) ^ 9) = 0 :=
        coeff_pow_lt_of_const_zero (ltSeries_constantCoeff a) 9 e (by omega)
      have hsub_tr0 : MvPowerSeries.coeff e
          ((truncLT d (ltSeries a)).subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i))) = 0 := by
        rw [htr, subst_sum_eq (hasSubst_fX k), map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [MvPowerSeries.subst_mul (hasSubst_fX k), MvPowerSeries.subst_C,
          MvPowerSeries.subst_X (hasSubst_fX k)]
        unfold fPoly
        rw [MvPowerSeries.coeff_C_mul, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
          MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
        rw [if_neg (fun h => by have := congrArg mdeg h; rw [mdeg_single] at this; omega),
            if_neg (fun h => by have := congrArg mdeg h; rw [mdeg_single] at this; omega)]
        simp
      rw [hsub_tr0, add_zero] at hcomm
      unfold fPoly at hcomm
      rw [map_add, MvPowerSeries.coeff_C_mul, hpow9_0, add_zero] at hcomm
      have hdiff : Z3i.pi * ((1 - Z3i.pi ^ (d - 1)) * MvPowerSeries.coeff e (ltSeries a)) = Z3i.pi * 0 := by
        rw [mul_zero, ← mul_assoc, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega),
          sub_mul, hcomm, sub_self]
      have h2' : (1 - Z3i.pi ^ (d - 1)) * MvPowerSeries.coeff e (ltSeries a) = (1 - Z3i.pi ^ (d - 1)) * 0 := by
        rw [mul_zero]
        exact Z3i.pi_mul_cancel hdiff
      exact (Z3i.isUnit_one_sub_pi_pow (by omega : 1 ≤ d - 1)).mul_left_cancel h2'
  exact hind (mdeg m) h2 h8 m rfl

/-- Exact degree-9 coefficient of `G(X, Y)` at `(8, 1)`: `(π - π⁹) * G_{(8, 1)} = -9`. -/
lemma G_coeff_eight_one :
    (Z3i.pi - Z3i.pi ^ 9) * MvPowerSeries.coeff (Finsupp.single 0 8 + Finsupp.single 1 1) G = -9 := by
  set m : Fin 2 →₀ ℕ := Finsupp.single 0 8 + Finsupp.single 1 1
  have hmdeg : mdeg m = 9 := by simp [m, mdeg_add, mdeg_single]
  have htr : truncLT 9 G = MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X 1 := by
    ext e
    rw [coeff_truncLT, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
    by_cases hd0 : mdeg e = 0
    · rw [if_pos (by omega), mdeg_eq_zero_iff.1 hd0, MvPowerSeries.coeff_zero_eq_constantCoeff,
        G_constantCoeff]
      rw [if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm,
          if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, add_zero]
    · by_cases hd1 : mdeg e = 1
      · rcases mdeg_eq_one_iff.1 hd1 with ⟨i, rfl⟩
        rw [if_pos (by omega)]
        have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
        rw [G_coeff_single i]
        fin_cases i
        · change (1 : Z3i) = (if Finsupp.single (0 : Fin 2) 1 = Finsupp.single 0 1 then 1 else 0) +
            if Finsupp.single (0 : Fin 2) 1 = Finsupp.single 1 1 then 1 else 0
          simp [hne]
        · change (1 : Z3i) = (if Finsupp.single (1 : Fin 2) 1 = Finsupp.single 0 1 then 1 else 0) +
            if Finsupp.single (1 : Fin 2) 1 = Finsupp.single 1 1 then 1 else 0
          simp [Ne.symm hne]
      · by_cases hlt : mdeg e < 9
        · rw [if_pos hlt]
          have hz : MvPowerSeries.coeff e G = 0 := ltSeries_coeff_low_zero ![1, 1] (by omega) (by omega)
          rw [hz, if_neg (fun h => by have := congrArg mdeg h; rw [mdeg_single] at this; omega),
              if_neg (fun h => by have := congrArg mdeg h; rw [mdeg_single] at this; omega), add_zero]
        · rw [if_neg hlt,
              if_neg (fun h => by have := congrArg mdeg h; rw [mdeg_single] at this; omega),
              if_neg (fun h => by have := congrArg mdeg h; rw [mdeg_single] at this; omega), add_zero]
  have hcomm : MvPowerSeries.coeff m (fPoly G) =
      MvPowerSeries.coeff m (G.subst (fun i => fPoly (MvPowerSeries.X (R := Z3i) i))) :=
    congrArg (MvPowerSeries.coeff m) (ltSeries_comm ![1, 1])
  rw [coeff_subst_fX_split, hmdeg, htr] at hcomm
  have hpow9 : MvPowerSeries.coeff m (G ^ 9) =
      MvPowerSeries.coeff m ((MvPowerSeries.X (R := Z3i) (0 : Fin 2) + MvPowerSeries.X 1) ^ 9) := by
    rw [← htr]
    refine coeff_pow_eq_of_agree_lt (by omega) G_constantCoeff ?_ ?_ (by omega) hmdeg.le
    · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_truncLT, if_pos (by rw [mdeg_zero]; omega),
        MvPowerSeries.coeff_zero_eq_constantCoeff, G_constantCoeff]
    · intro e he; rw [coeff_truncLT, if_pos he]
  have hsub9 : MvPowerSeries.coeff m
      ((MvPowerSeries.X (R := Z3i) (0 : Fin 2) + MvPowerSeries.X 1).subst
        (fun i => fPoly (MvPowerSeries.X (R := Z3i) i))) = 0 := by
    rw [MvPowerSeries.subst_add (hasSubst_fX 2), MvPowerSeries.subst_X (hasSubst_fX 2),
      MvPowerSeries.subst_X (hasSubst_fX 2)]
    unfold fPoly
    rw [map_add, map_add, map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
    have hne1 : m ≠ Finsupp.single (0 : Fin 2) 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [m] at this
    have hne2 : m ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [m] at this
    have hne3 : m ≠ Finsupp.single (0 : Fin 2) 9 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [m] at this
    have hne4 : m ≠ Finsupp.single (1 : Fin 2) 9 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [m] at this
    simp [hne1, hne2, hne3, hne4]
  have hbin : MvPowerSeries.coeff m ((MvPowerSeries.X (R := Z3i) (0 : Fin 2) + MvPowerSeries.X 1) ^ 9) = 9 := by
    rw [add_pow, map_sum, Finset.sum_eq_single 8]
    · rw [show 9 - 8 = 1 by rfl, pow_one, MvPowerSeries.X_pow_eq,
        show MvPowerSeries.X (R := Z3i) (1 : Fin 2) = MvPowerSeries.monomial (Finsupp.single 1 1) 1 from by
          rw [← pow_one (MvPowerSeries.X 1), MvPowerSeries.X_pow_eq],
        MvPowerSeries.monomial_mul_monomial, mul_one, mul_comm,
        show ((Nat.choose 9 8 : ℕ) : MvPowerSeries (Fin 2) Z3i) = MvPowerSeries.C ((Nat.choose 9 8 : ℕ) : Z3i) from
          (map_natCast (MvPowerSeries.C (σ := Fin 2) (R := Z3i)) _).symm,
        MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, if_pos rfl, mul_one]
      norm_num
    · intro k hk hk8
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one,
        mul_comm,
        show ((Nat.choose 9 k : ℕ) : MvPowerSeries (Fin 2) Z3i) = MvPowerSeries.C ((Nat.choose 9 k : ℕ) : Z3i) from
          (map_natCast (MvPowerSeries.C (σ := Fin 2) (R := Z3i)) _).symm,
        MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, if_neg, mul_zero]
      intro hEq
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq
      simp [m] at this
      exact hk8 this.symm
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [hsub9, add_zero] at hcomm
  unfold fPoly at hcomm
  rw [map_add, MvPowerSeries.coeff_C_mul, hpow9, hbin] at hcomm
  linear_combination hcomm

end LubinTateConstruction

section WeilGroup

def reSeries {σ : Type*} (f : MvPowerSeries σ Z3i) : MvPowerSeries σ ℤ_[3] :=
  fun m => (MvPowerSeries.coeff m f).re

def imSeries {σ : Type*} (f : MvPowerSeries σ Z3i) : MvPowerSeries σ ℤ_[3] :=
  fun m => (MvPowerSeries.coeff m f).im

def ofZ3Series {σ : Type*} (f : MvPowerSeries σ ℤ_[3]) : MvPowerSeries σ Z3i :=
  MvPowerSeries.map Z3i.ofZ3 f

def cplxSeries {σ : Type*} (f0 f1 : MvPowerSeries σ ℤ_[3]) : MvPowerSeries σ Z3i :=
  ofZ3Series f0 + MvPowerSeries.C Z3i.I * ofZ3Series f1

@[simp] lemma coeff_reSeries {σ : Type*} (f : MvPowerSeries σ Z3i) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (reSeries f) = (MvPowerSeries.coeff m f).re := rfl

@[simp] lemma coeff_imSeries {σ : Type*} (f : MvPowerSeries σ Z3i) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (imSeries f) = (MvPowerSeries.coeff m f).im := rfl

lemma coeff_cplxSeries {σ : Type*} (f0 f1 : MvPowerSeries σ ℤ_[3]) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (cplxSeries f0 f1) = ⟨MvPowerSeries.coeff m f0, MvPowerSeries.coeff m f1⟩ := by
  unfold cplxSeries ofZ3Series
  rw [map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
  apply Z3i.ext <;> simp

lemma cplxSeries_re_im {σ : Type*} (f : MvPowerSeries σ Z3i) :
    cplxSeries (reSeries f) (imSeries f) = f := by
  ext m
  rw [coeff_cplxSeries]
  exact Z3i.ext rfl rfl

lemma cplxSeries_inj {σ : Type*} {f0 f1 g0 g1 : MvPowerSeries σ ℤ_[3]}
    (h : cplxSeries f0 f1 = cplxSeries g0 g1) : f0 = g0 ∧ f1 = g1 := by
  constructor
  · ext m
    have hc := congrArg (fun φ => (MvPowerSeries.coeff m φ).re) h
    simpa [coeff_cplxSeries] using hc
  · ext m
    have hc := congrArg (fun φ => (MvPowerSeries.coeff m φ).im) h
    simpa [coeff_cplxSeries] using hc

lemma constantCoeff_ofZ3Series {σ : Type*} (f : MvPowerSeries σ ℤ_[3]) :
    (ofZ3Series f).constantCoeff = Z3i.ofZ3 f.constantCoeff := by
  unfold ofZ3Series
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_zero_eq_constantCoeff]

lemma ofZ3Series_subst {σ τ : Type*} (f : MvPowerSeries σ ℤ_[3])
    {a : σ → MvPowerSeries τ ℤ_[3]} (ha : HasSubst a) :
    ofZ3Series (f.subst a) = (ofZ3Series f).subst (fun i => ofZ3Series (a i)) :=
  MvPowerSeries.map_subst ha f

lemma cplxSeries_subst {σ τ : Type*} [Finite σ] (f0 f1 : MvPowerSeries σ ℤ_[3])
    {a : σ → MvPowerSeries τ ℤ_[3]} (ha0 : ∀ i, (a i).constantCoeff = 0) :
    cplxSeries (f0.subst a) (f1.subst a) =
      (cplxSeries f0 f1).subst (fun i => ofZ3Series (a i)) := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have ha' : HasSubst (fun i => ofZ3Series (a i)) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [constantCoeff_ofZ3Series, ha0 i, map_zero]
  unfold cplxSeries
  rw [ofZ3Series_subst f0 ha, ofZ3Series_subst f1 ha,
    MvPowerSeries.subst_add ha', MvPowerSeries.subst_mul ha', MvPowerSeries.subst_C]

def ZL : MvPowerSeries (Fin 2 ⊕ Fin 2) Z3i :=
  MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inl 1)

def ZR : MvPowerSeries (Fin 2 ⊕ Fin 2) Z3i :=
  MvPowerSeries.X (Sum.inr 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inr 1)

def Z0 : MvPowerSeries (Fin 2) Z3i :=
  MvPowerSeries.X 0 + MvPowerSeries.C Z3i.I * MvPowerSeries.X 1

lemma ZL_constantCoeff : ZL.constantCoeff = 0 := by simp [ZL]
lemma ZR_constantCoeff : ZR.constantCoeff = 0 := by simp [ZR]
lemma Z0_constantCoeff : Z0.constantCoeff = 0 := by simp [Z0]

lemma hasSubst_ZLR : HasSubst ![ZL, ZR] :=
  hasSubst_of_constantCoeff_zero fun j => by fin_cases j <;> simp [ZL_constantCoeff, ZR_constantCoeff]

def G_cplx : MvPowerSeries (Fin 2 ⊕ Fin 2) Z3i :=
  G.subst ![ZL, ZR]

lemma G_cplx_constantCoeff : G_cplx.constantCoeff = 0 := by
  unfold G_cplx
  rw [MvPowerSeries.constantCoeff_subst hasSubst_ZLR, finsum_eq_zero_of_forall_eq_zero]
  intro e
  by_cases he0 : e = 0
  · rw [he0, MvPowerSeries.coeff_zero_eq_constantCoeff, G_constantCoeff, zero_smul]
  · obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
      by_contra hall; push Not at hall; exact he0 (Finsupp.ext hall)
    have hc0 : (e.prod fun t r => (![ZL, ZR] t) ^ r).constantCoeff = 0 := by
      rw [Finsupp.prod, map_prod]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj) ?_
      rw [map_pow]
      fin_cases j
      · change ZL.constantCoeff ^ e 0 = 0
        change e 0 ≠ 0 at hj
        rw [ZL_constantCoeff, zero_pow hj]
      · change ZR.constantCoeff ^ e 1 = 0
        change e 1 ≠ 0 at hj
        rw [ZR_constantCoeff, zero_pow hj]
    rw [hc0, smul_zero]

/-- The 2-dimensional formal Lie group `F = Res_{ℤ₃[i]/ℤ₃}(G)` over `ℤ_[3]`. -/
def F : FormalLieGroup ℤ_[3] 2 where
  law := ![reSeries G_cplx, imSeries G_cplx]
  law_zero i := by
    fin_cases i
    · change (MvPowerSeries.coeff 0 G_cplx).re = 0
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff, G_cplx_constantCoeff]; rfl
    · change (MvPowerSeries.coeff 0 G_cplx).im = 0
      rw [MvPowerSeries.coeff_zero_eq_constantCoeff, G_cplx_constantCoeff]; rfl
  identity := by
    have hpair : cplxSeries
        ((reSeries G_cplx).subst (Sum.elim (MvPowerSeries.X (R := ℤ_[3])) (fun _ => (0 : Series ℤ_[3] 2))))
        ((imSeries G_cplx).subst (Sum.elim (MvPowerSeries.X (R := ℤ_[3])) (fun _ => (0 : Series ℤ_[3] 2)))) =
        cplxSeries (MvPowerSeries.X 0) (MvPowerSeries.X 1) := by
      have ha0 : ∀ j : Fin 2 ⊕ Fin 2,
          (Sum.elim (MvPowerSeries.X (R := ℤ_[3])) (fun _ => (0 : Series ℤ_[3] 2)) j).constantCoeff = 0 := by
        intro j; cases j <;> simp
      have ha' : HasSubst (fun j : Fin 2 ⊕ Fin 2 =>
          ofZ3Series (Sum.elim (MvPowerSeries.X (R := ℤ_[3])) (fun _ => (0 : Series ℤ_[3] 2)) j)) :=
        hasSubst_of_constantCoeff_zero fun j => by rw [constantCoeff_ofZ3Series, ha0 j, map_zero]
      rw [cplxSeries_subst _ _ ha0, cplxSeries_re_im]
      unfold G_cplx
      have hcomp := congrFun (MvPowerSeries.subst_comp_subst hasSubst_ZLR ha') G
      dsimp only [Function.comp_apply] at hcomp
      rw [hcomp]
      have harg : (fun s : Fin 2 => MvPowerSeries.subst
          (fun j : Fin 2 ⊕ Fin 2 => ofZ3Series (Sum.elim (MvPowerSeries.X (R := ℤ_[3])) (fun _ => (0 : Series ℤ_[3] 2)) j))
          (![ZL, ZR] s)) = ![Z0, 0] := by
        funext s; fin_cases s
        · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inl 1)) = Z0
          rw [MvPowerSeries.subst_add ha', MvPowerSeries.subst_mul ha', MvPowerSeries.subst_C,
            MvPowerSeries.subst_X ha', MvPowerSeries.subst_X ha']
          simp [Z0, ofZ3Series]
        · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inr 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inr 1)) = 0
          rw [MvPowerSeries.subst_add ha', MvPowerSeries.subst_mul ha', MvPowerSeries.subst_C,
            MvPowerSeries.subst_X ha', MvPowerSeries.subst_X ha']
          simp [ofZ3Series]
      rw [harg]
      have hsub1 : HasSubst ![MvPowerSeries.X (R := Z3i) (0 : Fin 1), (0 : MvPowerSeries (Fin 1) Z3i)] :=
        hasSubst_of_constantCoeff_zero fun j => by fin_cases j <;> simp
      have hsubZ0 : HasSubst ![Z0] :=
        hasSubst_of_constantCoeff_zero fun j => by fin_cases j; exact Z0_constantCoeff
      have hpull := congrFun (MvPowerSeries.subst_comp_subst hsub1 hsubZ0) G
      dsimp only [Function.comp_apply] at hpull
      have harg2 : (fun s : Fin 2 => MvPowerSeries.subst ![Z0] (![MvPowerSeries.X (R := Z3i) (0 : Fin 1), 0] s)) = ![Z0, 0] := by
        funext s; fin_cases s
        · change MvPowerSeries.subst ![Z0] (MvPowerSeries.X 0) = Z0
          rw [MvPowerSeries.subst_X hsubZ0]; rfl
        · change MvPowerSeries.subst ![Z0] 0 = 0
          exact subst_zero_eq hsubZ0
      rw [← harg2, ← hpull, G_zero_right, MvPowerSeries.subst_X hsubZ0]
      change Z0 = ofZ3Series (MvPowerSeries.X 0) + MvPowerSeries.C Z3i.I * ofZ3Series (MvPowerSeries.X 1)
      simp [Z0, ofZ3Series]
    have hboth := cplxSeries_inj hpair
    intro i; fin_cases i
    · exact hboth.1
    · exact hboth.2
  commutative := by
    let sw : Fin 2 ⊕ Fin 2 → MvPowerSeries (Fin 2 ⊕ Fin 2) ℤ_[3] :=
      Sum.elim (fun j => MvPowerSeries.X (Sum.inr j)) (fun j => MvPowerSeries.X (Sum.inl j))
    have hsw0 : ∀ j, (sw j).constantCoeff = 0 := fun j => by cases j <;> simp [sw]
    have hsw' : HasSubst (fun j => ofZ3Series (sw j)) :=
      hasSubst_of_constantCoeff_zero fun j => by rw [constantCoeff_ofZ3Series, hsw0 j, map_zero]
    have hpair : cplxSeries ((reSeries G_cplx).subst sw) ((imSeries G_cplx).subst sw) =
        cplxSeries (reSeries G_cplx) (imSeries G_cplx) := by
      rw [cplxSeries_subst _ _ hsw0, cplxSeries_re_im]
      unfold G_cplx
      have hcomp := congrFun (MvPowerSeries.subst_comp_subst hasSubst_ZLR hsw') G
      dsimp only [Function.comp_apply] at hcomp
      rw [hcomp]
      have harg : (fun s : Fin 2 => MvPowerSeries.subst (fun j => ofZ3Series (sw j)) (![ZL, ZR] s)) = ![ZR, ZL] := by
        funext s; fin_cases s
        · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inl 1)) = ZR
          rw [MvPowerSeries.subst_add hsw', MvPowerSeries.subst_mul hsw', MvPowerSeries.subst_C,
            MvPowerSeries.subst_X hsw', MvPowerSeries.subst_X hsw']
          simp [ZR, sw, ofZ3Series]
        · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inr 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inr 1)) = ZL
          rw [MvPowerSeries.subst_add hsw', MvPowerSeries.subst_mul hsw', MvPowerSeries.subst_C,
            MvPowerSeries.subst_X hsw', MvPowerSeries.subst_X hsw']
          simp [ZL, sw, ofZ3Series]
      rw [harg]
      have hflip : HasSubst ![MvPowerSeries.X (R := Z3i) (1 : Fin 2), MvPowerSeries.X 0] :=
        hasSubst_of_constantCoeff_zero fun j => by fin_cases j <;> simp
      have hpull := congrFun (MvPowerSeries.subst_comp_subst hflip hasSubst_ZLR) G
      dsimp only [Function.comp_apply] at hpull
      have harg2 : (fun s : Fin 2 => MvPowerSeries.subst ![ZL, ZR] (![MvPowerSeries.X (R := Z3i) (1 : Fin 2), MvPowerSeries.X 0] s)) = ![ZR, ZL] := by
        funext s; fin_cases s <;> simp [MvPowerSeries.subst_X hasSubst_ZLR]
      rw [← harg2, ← hpull, G_comm]
    have hboth := cplxSeries_inj hpair
    intro i; fin_cases i
    · exact hboth.1
    · exact hboth.2
  associative := by
    let ZA : MvPowerSeries (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) Z3i :=
      MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inl 1)
    let ZB : MvPowerSeries (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) Z3i :=
      MvPowerSeries.X (Sum.inr (Sum.inl 0)) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inr (Sum.inl 1))
    let ZC : MvPowerSeries (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) Z3i :=
      MvPowerSeries.X (Sum.inr (Sum.inr 0)) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inr (Sum.inr 1))
    have hZABC : HasSubst ![ZA, ZB, ZC] :=
      hasSubst_of_constantCoeff_zero fun j => by fin_cases j <;> simp [ZA, ZB, ZC]
    let eAB : Fin 2 ⊕ Fin 2 → MvPowerSeries (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ℤ_[3] :=
      Sum.elim (fun k => MvPowerSeries.X (Sum.inl k)) (fun k => MvPowerSeries.X (Sum.inr (Sum.inl k)))
    let eBC : Fin 2 ⊕ Fin 2 → MvPowerSeries (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ℤ_[3] :=
      Sum.elim (fun k => MvPowerSeries.X (Sum.inr (Sum.inl k))) (fun k => MvPowerSeries.X (Sum.inr (Sum.inr k)))
    have heAB0 : ∀ j, (eAB j).constantCoeff = 0 := fun j => by cases j <;> simp [eAB]
    have heBC0 : ∀ j, (eBC j).constantCoeff = 0 := fun j => by cases j <;> simp [eBC]
    have heAB' : HasSubst (fun j => ofZ3Series (eAB j)) :=
      hasSubst_of_constantCoeff_zero fun j => by rw [constantCoeff_ofZ3Series, heAB0 j, map_zero]
    have heBC' : HasSubst (fun j => ofZ3Series (eBC j)) :=
      hasSubst_of_constantCoeff_zero fun j => by rw [constantCoeff_ofZ3Series, heBC0 j, map_zero]
    let law0 := reSeries G_cplx
    let law1 := imSeries G_cplx
    let fL : Fin 2 ⊕ Fin 2 → MvPowerSeries (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ℤ_[3] :=
      Sum.elim (fun j => (![law0, law1] j).subst eAB) (fun j => MvPowerSeries.X (Sum.inr (Sum.inr j)))
    let fR : Fin 2 ⊕ Fin 2 → MvPowerSeries (Fin 2 ⊕ (Fin 2 ⊕ Fin 2)) ℤ_[3] :=
      Sum.elim (fun j => MvPowerSeries.X (Sum.inl j)) (fun j => (![law0, law1] j).subst eBC)
    have hlaw0 : ∀ j : Fin 2, (![law0, law1] j).constantCoeff = 0 := fun j => by
      fin_cases j
      · change (MvPowerSeries.coeff 0 G_cplx).re = 0
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff, G_cplx_constantCoeff]; rfl
      · change (MvPowerSeries.coeff 0 G_cplx).im = 0
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff, G_cplx_constantCoeff]; rfl
    have hGAB : cplxSeries (law0.subst eAB) (law1.subst eAB) = G.subst ![ZA, ZB] := by
      rw [cplxSeries_subst _ _ heAB0, cplxSeries_re_im]
      unfold G_cplx
      have hc := congrFun (MvPowerSeries.subst_comp_subst hasSubst_ZLR heAB') G
      dsimp only [Function.comp_apply] at hc
      rw [hc]
      congr 1; funext s; fin_cases s
      · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inl 1)) = ZA
        rw [MvPowerSeries.subst_add heAB', MvPowerSeries.subst_mul heAB', MvPowerSeries.subst_C,
          MvPowerSeries.subst_X heAB', MvPowerSeries.subst_X heAB']
        simp [ZA, eAB, ofZ3Series]
      · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inr 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inr 1)) = ZB
        rw [MvPowerSeries.subst_add heAB', MvPowerSeries.subst_mul heAB', MvPowerSeries.subst_C,
          MvPowerSeries.subst_X heAB', MvPowerSeries.subst_X heAB']
        simp [ZB, eAB, ofZ3Series]
    have hGBC : cplxSeries (law0.subst eBC) (law1.subst eBC) = G.subst ![ZB, ZC] := by
      rw [cplxSeries_subst _ _ heBC0, cplxSeries_re_im]
      unfold G_cplx
      have hc := congrFun (MvPowerSeries.subst_comp_subst hasSubst_ZLR heBC') G
      dsimp only [Function.comp_apply] at hc
      rw [hc]
      congr 1; funext s; fin_cases s
      · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inl 1)) = ZB
        rw [MvPowerSeries.subst_add heBC', MvPowerSeries.subst_mul heBC', MvPowerSeries.subst_C,
          MvPowerSeries.subst_X heBC', MvPowerSeries.subst_X heBC']
        simp [ZB, eBC, ofZ3Series]
      · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inr 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inr 1)) = ZC
        rw [MvPowerSeries.subst_add heBC', MvPowerSeries.subst_mul heBC', MvPowerSeries.subst_C,
          MvPowerSeries.subst_X heBC', MvPowerSeries.subst_X heBC']
        simp [ZC, eBC, ofZ3Series]
    have hfL0 : ∀ j, (fL j).constantCoeff = 0 := by
      intro j; cases j with
      | inl k =>
        apply constantCoeff_subst_eq_zero _ _ (hlaw0 k)
        · exact hasSubst_of_constantCoeff_zero heAB0
        · exact heAB0
      | inr k => simp [fL]
    have hfR0 : ∀ j, (fR j).constantCoeff = 0 := by
      intro j; cases j with
      | inl k => simp [fR]
      | inr k =>
        apply constantCoeff_subst_eq_zero _ _ (hlaw0 k)
        · exact hasSubst_of_constantCoeff_zero heBC0
        · exact heBC0
    have hfL' : HasSubst (fun j => ofZ3Series (fL j)) :=
      hasSubst_of_constantCoeff_zero fun j => by rw [constantCoeff_ofZ3Series, hfL0 j, map_zero]
    have hfR' : HasSubst (fun j => ofZ3Series (fR j)) :=
      hasSubst_of_constantCoeff_zero fun j => by rw [constantCoeff_ofZ3Series, hfR0 j, map_zero]
    have hpair : cplxSeries (law0.subst fL) (law1.subst fL) = cplxSeries (law0.subst fR) (law1.subst fR) := by
      rw [cplxSeries_subst _ _ hfL0, cplxSeries_subst _ _ hfR0, cplxSeries_re_im]
      unfold G_cplx
      have hcL := congrFun (MvPowerSeries.subst_comp_subst hasSubst_ZLR hfL') G
      have hcR := congrFun (MvPowerSeries.subst_comp_subst hasSubst_ZLR hfR') G
      dsimp only [Function.comp_apply] at hcL hcR
      rw [hcL, hcR]
      have hargL : (fun s : Fin 2 => MvPowerSeries.subst (fun j => ofZ3Series (fL j)) (![ZL, ZR] s)) =
          ![G.subst ![ZA, ZB], ZC] := by
        funext s; fin_cases s
        · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inl 1)) = _
          rw [MvPowerSeries.subst_add hfL', MvPowerSeries.subst_mul hfL', MvPowerSeries.subst_C,
            MvPowerSeries.subst_X hfL', MvPowerSeries.subst_X hfL']
          exact hGAB
        · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inr 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inr 1)) = ZC
          rw [MvPowerSeries.subst_add hfL', MvPowerSeries.subst_mul hfL', MvPowerSeries.subst_C,
            MvPowerSeries.subst_X hfL', MvPowerSeries.subst_X hfL']
          simp [ZC, fL, ofZ3Series]
      have hargR : (fun s : Fin 2 => MvPowerSeries.subst (fun j => ofZ3Series (fR j)) (![ZL, ZR] s)) =
          ![ZA, G.subst ![ZB, ZC]] := by
        funext s; fin_cases s
        · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inl 1)) = ZA
          rw [MvPowerSeries.subst_add hfR', MvPowerSeries.subst_mul hfR', MvPowerSeries.subst_C,
            MvPowerSeries.subst_X hfR', MvPowerSeries.subst_X hfR']
          simp [ZA, fR, ofZ3Series]
        · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inr 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inr 1)) = _
          rw [MvPowerSeries.subst_add hfR', MvPowerSeries.subst_mul hfR', MvPowerSeries.subst_C,
            MvPowerSeries.subst_X hfR', MvPowerSeries.subst_X hfR']
          exact hGBC
      rw [hargL, hargR]
      have hs01 : HasSubst ![MvPowerSeries.X (R := Z3i) (0 : Fin 3), MvPowerSeries.X 1] :=
        hasSubst_of_constantCoeff_zero fun j => by fin_cases j <;> simp
      have hs12 : HasSubst ![MvPowerSeries.X (R := Z3i) (1 : Fin 3), MvPowerSeries.X 2] :=
        hasSubst_of_constantCoeff_zero fun j => by fin_cases j <;> simp
      have hG01_0 : (G.subst ![MvPowerSeries.X (R := Z3i) (0 : Fin 3), MvPowerSeries.X 1]).constantCoeff = 0 :=
        constantCoeff_subst_zero_of_zero G_constantCoeff (fun j => by fin_cases j <;> simp)
      have hG12_0 : (G.subst ![MvPowerSeries.X (R := Z3i) (1 : Fin 3), MvPowerSeries.X 2]).constantCoeff = 0 :=
        constantCoeff_subst_zero_of_zero G_constantCoeff (fun j => by fin_cases j <;> simp)
      have hsL : HasSubst ![G.subst ![MvPowerSeries.X (R := Z3i) (0 : Fin 3), MvPowerSeries.X 1], MvPowerSeries.X 2] :=
        hasSubst_of_constantCoeff_zero fun j => by fin_cases j <;> simp [hG01_0]
      have hsR : HasSubst ![MvPowerSeries.X (R := Z3i) (0 : Fin 3), G.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]] :=
        hasSubst_of_constantCoeff_zero fun j => by fin_cases j <;> simp [hG12_0]
      have hpull := congrArg (MvPowerSeries.subst ![ZA, ZB, ZC]) G_assoc
      have hc1 := congrFun (MvPowerSeries.subst_comp_subst hsL hZABC) G
      have hc2 := congrFun (MvPowerSeries.subst_comp_subst hsR hZABC) G
      have hc01 := congrFun (MvPowerSeries.subst_comp_subst hs01 hZABC) G
      have hc12 := congrFun (MvPowerSeries.subst_comp_subst hs12 hZABC) G
      dsimp only [Function.comp_apply] at hc1 hc2 hc01 hc12
      rw [hc1, hc2] at hpull
      have ha1 : (fun s : Fin 2 => MvPowerSeries.subst ![ZA, ZB, ZC]
          (![G.subst ![MvPowerSeries.X (R := Z3i) (0 : Fin 3), MvPowerSeries.X 1], MvPowerSeries.X 2] s)) =
          ![G.subst ![ZA, ZB], ZC] := by
        funext s; fin_cases s
        · change MvPowerSeries.subst ![ZA, ZB, ZC]
              (G.subst ![MvPowerSeries.X (R := Z3i) (0 : Fin 3), MvPowerSeries.X 1]) = G.subst ![ZA, ZB]
          rw [hc01]
          congr 1; funext t; fin_cases t <;> simp [MvPowerSeries.subst_X hZABC]
        · change MvPowerSeries.subst ![ZA, ZB, ZC] (MvPowerSeries.X (R := Z3i) (2 : Fin 3)) = ZC
          simp [MvPowerSeries.subst_X hZABC]
      have ha2 : (fun s : Fin 2 => MvPowerSeries.subst ![ZA, ZB, ZC]
          (![MvPowerSeries.X (R := Z3i) (0 : Fin 3), G.subst ![MvPowerSeries.X 1, MvPowerSeries.X 2]] s)) =
          ![ZA, G.subst ![ZB, ZC]] := by
        funext s; fin_cases s
        · change MvPowerSeries.subst ![ZA, ZB, ZC] (MvPowerSeries.X (R := Z3i) (0 : Fin 3)) = ZA
          simp [MvPowerSeries.subst_X hZABC]
        · change MvPowerSeries.subst ![ZA, ZB, ZC]
              (G.subst ![MvPowerSeries.X (R := Z3i) (1 : Fin 3), MvPowerSeries.X 2]) = G.subst ![ZB, ZC]
          rw [hc12]
          congr 1; funext t; fin_cases t <;> simp [MvPowerSeries.subst_X hZABC]
      rw [ha1, ha2] at hpull
      exact hpull
    have hboth := cplxSeries_inj hpair
    intro i; fin_cases i
    · exact hboth.1
    · exact hboth.2

lemma F_multiple_constantCoeff (n : ℕ) (i : Fin 2) : (F.multiple n i).constantCoeff = 0 := by
  induction n generalizing i with
  | zero => simp [FormalLieGroup.multiple]
  | succ n ih =>
    apply constantCoeff_subst_eq_zero _ _ (F.law_zero i)
    · exact hasSubst_of_constantCoeff_zero fun j => by
        cases j with
        | inl k => exact ih k
        | inr k => simp
    · intro j
      cases j with
      | inl k => exact ih k
      | inr k => simp

/-- Exact complexification of `F.multiple n`: `(F.multiple n 0) + I * (F.multiple n 1) = [n]_G(Z0)`. -/
lemma F_multiple_cplx (n : ℕ) :
    cplxSeries (F.multiple n 0) (F.multiple n 1) = (endLT (n : Z3i)).subst ![Z0] := by
  have hZ0 : HasSubst ![Z0] :=
    hasSubst_of_constantCoeff_zero fun j => by fin_cases j; exact Z0_constantCoeff
  induction n with
  | zero =>
    simp only [FormalLieGroup.multiple, Nat.cast_zero, endLT_zero, subst_zero_eq hZ0]
    unfold cplxSeries ofZ3Series
    simp
  | succ n ih =>
    let arg : Fin 2 ⊕ Fin 2 → Series ℤ_[3] 2 := Sum.elim (F.multiple n) (MvPowerSeries.X (R := ℤ_[3]))
    have harg0 : ∀ j, (arg j).constantCoeff = 0 := fun j => by
      cases j with
      | inl k => exact F_multiple_constantCoeff n k
      | inr k => simp [arg]
    have harg' : HasSubst (fun j => ofZ3Series (arg j)) :=
      hasSubst_of_constantCoeff_zero fun j => by rw [constantCoeff_ofZ3Series, harg0 j, map_zero]
    simp only [FormalLieGroup.multiple]
    change cplxSeries ((reSeries G_cplx).subst arg) ((imSeries G_cplx).subst arg) = _
    rw [cplxSeries_subst _ _ harg0, cplxSeries_re_im]
    unfold G_cplx
    have hc := congrFun (MvPowerSeries.subst_comp_subst hasSubst_ZLR harg') G
    dsimp only [Function.comp_apply] at hc
    rw [hc]
    have hsub_arg : (fun s : Fin 2 => MvPowerSeries.subst (fun j => ofZ3Series (arg j)) (![ZL, ZR] s)) =
        ![(endLT (n : Z3i)).subst ![Z0], Z0] := by
      funext s; fin_cases s
      · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inl 1)) = _
        rw [MvPowerSeries.subst_add harg', MvPowerSeries.subst_mul harg', MvPowerSeries.subst_C,
          MvPowerSeries.subst_X harg', MvPowerSeries.subst_X harg']
        exact ih
      · change MvPowerSeries.subst _ (MvPowerSeries.X (Sum.inr 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inr 1)) = Z0
        rw [MvPowerSeries.subst_add harg', MvPowerSeries.subst_mul harg', MvPowerSeries.subst_C,
          MvPowerSeries.subst_X harg', MvPowerSeries.subst_X harg']
        simp [Z0, arg, ofZ3Series]
    rw [hsub_arg, Nat.cast_succ, endLT_add]
    have hs : HasSubst ![endLT (n : Z3i), endLT 1] :=
      hasSubst_of_constantCoeff_zero fun j => by fin_cases j <;> exact endLT_constantCoeff _
    have hpull := congrFun (MvPowerSeries.subst_comp_subst hs hZ0) G
    dsimp only [Function.comp_apply] at hpull
    rw [hpull]
    congr 1; funext s; fin_cases s
    · rfl
    · change Z0 = (endLT 1).subst ![Z0]
      rw [endLT_one, MvPowerSeries.subst_X hZ0]; rfl

/-- Iterates of `fLT(Z) = π Z + Z⁹`. -/
def fLTIter : ℕ → MvPowerSeries (Fin 1) Z3i
  | 0 => MvPowerSeries.X 0
  | n + 1 => fPoly (fLTIter n)

lemma fLTIter_constantCoeff (n : ℕ) : (fLTIter n).constantCoeff = 0 := by
  induction n with
  | zero => simp [fLTIter]
  | succ n ih => exact constantCoeff_fPoly ih

lemma endLT_pi_pow (n : ℕ) : endLT (Z3i.pi ^ n) = fLTIter n := by
  induction n with
  | zero => rw [pow_zero, endLT_one]; rfl
  | succ n ih =>
    rw [pow_succ', endLT_mul, endLT_pi, ih]
    have hs : HasSubst ![fLTIter n] :=
      hasSubst_of_constantCoeff_zero fun j => by fin_cases j; exact fLTIter_constantCoeff n
    change MvPowerSeries.subst ![fLTIter n] (MvPowerSeries.C Z3i.pi * MvPowerSeries.X 0 + (MvPowerSeries.X 0) ^ 9) =
      fPoly (fLTIter n)
    rw [MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_C,
      MvPowerSeries.subst_pow hs, MvPowerSeries.subst_X hs]
    rfl

lemma endLT_three_pow (n : ℕ) :
    endLT (((3 ^ n : ℕ) : Z3i)) = (endLT (Z3i.u ^ n)).subst ![fLTIter n] := by
  have h3 : ((3 ^ n : ℕ) : Z3i) = Z3i.u ^ n * Z3i.pi ^ n := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, Z3i.u_mul_pi]
  rw [h3, endLT_mul, endLT_pi_pow]

end WeilGroup

section Simplicity

/-- Extract `PowerSeries` of `(k, 1)`-coefficients of a 2-variable series on `Fin 1 ⊕ Fin 1`. -/
def coeffS1 {R : Type*} [CommRing R] (φ : MvPowerSeries (Fin 1 ⊕ Fin 1) R) : PowerSeries R :=
  PowerSeries.mk fun k =>
    MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k + Finsupp.single (Sum.inr 0) 1) φ

lemma fin1_sum_eq_single_add (m : Fin 1 ⊕ Fin 1 →₀ ℕ) :
    m = Finsupp.single (Sum.inl 0) (m (Sum.inl 0)) + Finsupp.single (Sum.inr 0) (m (Sum.inr 0)) := by
  ext i
  cases i with
  | inl j => fin_cases j; simp
  | inr j => fin_cases j; simp

lemma coeff_pow_H_zero_and_one (H : FormalLieGroup ℤ_[3] 1) :
    let A : MvPowerSeries (Fin 1 ⊕ Fin 1) Z3i := ofZ3Series (H.law 0)
    let hZ3 : PowerSeries ℤ_[3] := coeffS1 (H.law 0)
    (∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k) A = if k = 1 then 1 else 0) ∧
    (PowerSeries.constantCoeff hZ3 = 1) ∧
    (∀ n k : ℕ, MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k) (A ^ n) = if k = n then 1 else 0) ∧
    (∀ n k : ℕ, MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k + Finsupp.single (Sum.inr 0) 1) (A ^ n) =
      if n = 0 then 0 else if n - 1 ≤ k then (n : Z3i) * Z3i.ofZ3 (PowerSeries.coeff (k - (n - 1)) hZ3) else 0) := by
  intro A hZ3
  have hId := H.identity 0
  have hComm := H.commutative 0
  have hA_inl : ∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k) (H.law 0) =
      if k = 1 then 1 else 0 := by
    intro k
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)) hId
    have hs : HasSubst (Sum.elim (MvPowerSeries.X (R := ℤ_[3])) (fun _ : Fin 1 => (0 : Series ℤ_[3] 1))) :=
      hasSubst_of_constantCoeff_zero fun j => by cases j <;> simp
    rw [MvPowerSeries.coeff_subst hs] at hc
    have hprod_eq : ∀ e : Fin 1 ⊕ Fin 1 →₀ ℕ,
        (e.prod fun j r => (Sum.elim (MvPowerSeries.X (R := ℤ_[3])) (fun _ : Fin 1 => (0 : Series ℤ_[3] 1)) j) ^ r) =
        if e (Sum.inr 0) = 0 then (MvPowerSeries.X (R := ℤ_[3]) (0 : Fin 1)) ^ (e (Sum.inl 0)) else 0 := by
      intro e
      have hfull : (e.prod fun j r => (Sum.elim (MvPowerSeries.X (R := ℤ_[3])) (fun _ : Fin 1 => (0 : Series ℤ_[3] 1)) j) ^ r) =
          ∏ j ∈ (Finset.univ : Finset (Fin 1 ⊕ Fin 1)),
            (Sum.elim (MvPowerSeries.X (R := ℤ_[3])) (fun _ : Fin 1 => (0 : Series ℤ_[3] 1)) j) ^ (e j) := by
        rw [Finsupp.prod]
        refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
          rw [Finsupp.notMem_support_iff.1 hj, pow_zero]
      rw [hfull, Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_one]
      simp only [Sum.elim_inl, Sum.elim_inr]
      split_ifs with h0
      · rw [h0, pow_zero, mul_one]
      · rw [zero_pow h0, mul_zero]
    have hterm : ∀ e : Fin 1 ⊕ Fin 1 →₀ ℕ, e ≠ Finsupp.single (Sum.inl 0) k →
        MvPowerSeries.coeff e (H.law 0) •
          MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k)
            (e.prod fun j r => (Sum.elim (MvPowerSeries.X (R := ℤ_[3])) (fun _ : Fin 1 => (0 : Series ℤ_[3] 1)) j) ^ r) = 0 := by
      intro e he
      rw [hprod_eq e]
      split_ifs with h0
      · rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
        intro hEq
        have he0 : e (Sum.inl 0) = k := by
          have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hEq
          simpa using this.symm
        apply he
        rw [fin1_sum_eq_single_add e, h0, he0]
        simp
      · simp
    rw [finsum_eq_single _ (Finsupp.single (Sum.inl 0) k) hterm, hprod_eq] at hc
    have h01 : (Finsupp.single (Sum.inl (0 : Fin 1)) k : Fin 1 ⊕ Fin 1 →₀ ℕ) (Sum.inr 0) = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    rw [h01, if_pos rfl, Finsupp.single_eq_same, MvPowerSeries.X_pow_eq,
      MvPowerSeries.coeff_monomial, if_pos rfl, smul_eq_mul, mul_one] at hc
    rw [hc, MvPowerSeries.coeff_X]
    by_cases hk : k = 1
    · subst hk; simp
    · rw [if_neg hk, if_neg]
      intro h1
      apply hk
      have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h1
      simpa using this
  have hA1 : ∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k) A = if k = 1 then 1 else 0 := by
    intro k
    unfold A ofZ3Series
    rw [MvPowerSeries.coeff_map, hA_inl k]
    split_ifs <;> simp
  have hConst : PowerSeries.constantCoeff hZ3 = 1 := by
    change MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) 0 + Finsupp.single (Sum.inr 0) 1) (H.law 0) = 1
    simp only [Finsupp.single_zero, zero_add]
    have hs : HasSubst (Sum.elim (fun j : Fin 1 => MvPowerSeries.X (R := ℤ_[3]) (Sum.inr j))
        (fun j : Fin 1 => MvPowerSeries.X (R := ℤ_[3]) (Sum.inl j))) :=
      hasSubst_of_constantCoeff_zero fun j => by cases j <;> simp
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (Sum.inl (0 : Fin 1)) 1)) hComm
    rw [MvPowerSeries.coeff_subst hs] at hc
    have hprod_sw : ∀ e : Fin 1 ⊕ Fin 1 →₀ ℕ,
        (e.prod fun j r => (Sum.elim (fun j : Fin 1 => MvPowerSeries.X (R := ℤ_[3]) (Sum.inr j))
          (fun j : Fin 1 => MvPowerSeries.X (R := ℤ_[3]) (Sum.inl j)) j) ^ r) =
        MvPowerSeries.monomial (Finsupp.single (Sum.inr 0) (e (Sum.inl 0)) +
          Finsupp.single (Sum.inl 0) (e (Sum.inr 0))) (1 : ℤ_[3]) := by
      intro e
      have hfull : (e.prod fun j r => (Sum.elim (fun j : Fin 1 => MvPowerSeries.X (R := ℤ_[3]) (Sum.inr j))
          (fun j : Fin 1 => MvPowerSeries.X (R := ℤ_[3]) (Sum.inl j)) j) ^ r) =
          ∏ j ∈ (Finset.univ : Finset (Fin 1 ⊕ Fin 1)),
            (Sum.elim (fun j : Fin 1 => MvPowerSeries.X (R := ℤ_[3]) (Sum.inr j))
              (fun j : Fin 1 => MvPowerSeries.X (R := ℤ_[3]) (Sum.inl j)) j) ^ (e j) := by
        rw [Finsupp.prod]
        refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
          rw [Finsupp.notMem_support_iff.1 hj, pow_zero]
      rw [hfull, Fintype.prod_sum_type, Fin.prod_univ_one, Fin.prod_univ_one]
      simp only [Sum.elim_inl, Sum.elim_inr, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, mul_one]
    have hterm : ∀ e : Fin 1 ⊕ Fin 1 →₀ ℕ, e ≠ Finsupp.single (Sum.inr 0) 1 →
        MvPowerSeries.coeff e (H.law 0) • MvPowerSeries.coeff (Finsupp.single (Sum.inl (0 : Fin 1)) 1)
          (e.prod fun j r => (Sum.elim (fun j : Fin 1 => MvPowerSeries.X (R := ℤ_[3]) (Sum.inr j))
            (fun j : Fin 1 => MvPowerSeries.X (R := ℤ_[3]) (Sum.inl j)) j) ^ r) = 0 := by
      intro e he
      rw [hprod_sw e, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
      intro hEq
      have h1 := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inr 0)) hEq
      have h2 := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hEq
      simp at h1 h2
      apply he
      rw [fin1_sum_eq_single_add e, h1.symm, h2.symm]
      simp
    rw [finsum_eq_single _ (Finsupp.single (Sum.inr 0) 1) hterm, hprod_sw, MvPowerSeries.coeff_monomial] at hc
    have heq_idx :
        Finsupp.single (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)
          ((Finsupp.single (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) 1) (Sum.inl 0)) +
        Finsupp.single (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1)
          ((Finsupp.single (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) 1) (Sum.inr 0)) =
        Finsupp.single (Sum.inl 0) 1 := by
      simp
    rw [heq_idx, if_pos rfl, smul_eq_mul, mul_one, hA_inl 1, if_pos rfl] at hc
    exact hc
  have hPow0 : ∀ n k : ℕ, MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k) (A ^ n) =
      if k = n then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [pow_zero]
      change MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k) (MvPowerSeries.C (1 : Z3i)) = _
      rw [MvPowerSeries.coeff_C]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [hk0]
    | succ n ih =>
      intro k
      rw [pow_succ, MvPowerSeries.coeff_mul]
      have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single (Sum.inl (0 : Fin 1)) k),
          p ≠ (Finsupp.single (Sum.inl 0) n, Finsupp.single (Sum.inl 0) 1) →
          MvPowerSeries.coeff p.1 (A ^ n) * MvPowerSeries.coeff p.2 A = 0 := by
        intro p hp hne
        have hadd : p.1 + p.2 = Finsupp.single (Sum.inl 0) k := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have hr0 : p.1 (Sum.inr 0) = 0 ∧ p.2 (Sum.inr 0) = 0 := by
          have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inr 0)) hadd
          simp at this
          omega
        have hp1 : p.1 = Finsupp.single (Sum.inl 0) (p.1 (Sum.inl 0)) := by
          rw [fin1_sum_eq_single_add p.1, hr0.1]; simp
        have hp2 : p.2 = Finsupp.single (Sum.inl 0) (p.2 (Sum.inl 0)) := by
          rw [fin1_sum_eq_single_add p.2, hr0.2]; simp
        rw [hp1, hp2, ih, hA1]
        split_ifs with h1 h2
        · exfalso; apply hne
          exact Prod.ext (by rw [hp1, h1]) (by rw [hp2, h2])
        · simp
        · simp
        · simp
      by_cases hkn : k = n + 1
      · rw [if_pos hkn]
        have hmem : (Finsupp.single (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) n,
            Finsupp.single (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) 1) ∈
            Finset.HasAntidiagonal.antidiagonal (Finsupp.single (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) k) := by
          rw [Finset.HasAntidiagonal.mem_antidiagonal, hkn, ← Finsupp.single_add]
        rw [Finset.sum_eq_single _ hterm (fun h => absurd hmem h), ih n, hA1 1, if_pos rfl,
          if_pos rfl, mul_one]
      · rw [if_neg hkn]
        refine Finset.sum_eq_zero fun p hp => ?_
        apply hterm p hp
        intro hEq
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [hEq] at hadd
        have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hadd
        simp at this
        exact hkn this.symm
  have hPow1 : ∀ n k : ℕ,
      MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k + Finsupp.single (Sum.inr 0) 1) (A ^ n) =
        if n = 0 then 0 else if n - 1 ≤ k then (n : Z3i) * Z3i.ofZ3 (PowerSeries.coeff (k - (n - 1)) hZ3) else 0 := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [pow_zero, if_pos rfl]
      change MvPowerSeries.coeff _ (MvPowerSeries.C (1 : Z3i)) = 0
      rw [MvPowerSeries.coeff_C, if_neg]
      intro h; have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inr 0)) h; simp at this
    | succ n ih =>
      intro k
      rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]
      rw [pow_succ, MvPowerSeries.coeff_mul]
      let pA : (Fin 1 ⊕ Fin 1 →₀ ℕ) × (Fin 1 ⊕ Fin 1 →₀ ℕ) :=
        (Finsupp.single (Sum.inl 0) n, Finsupp.single (Sum.inl 0) (k - n) + Finsupp.single (Sum.inr 0) 1)
      let pB : (Fin 1 ⊕ Fin 1 →₀ ℕ) × (Fin 1 ⊕ Fin 1 →₀ ℕ) :=
        (Finsupp.single (Sum.inl 0) (k - 1) + Finsupp.single (Sum.inr 0) 1, Finsupp.single (Sum.inl 0) 1)
      have hzero_other : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal
          (Finsupp.single (Sum.inl (0 : Fin 1)) k + Finsupp.single (Sum.inr 0) 1),
          p ≠ pA → p ≠ pB → MvPowerSeries.coeff p.1 (A ^ n) * MvPowerSeries.coeff p.2 A = 0 := by
        intro p hp hneA hneB
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have hrsum : p.1 (Sum.inr 0) + p.2 (Sum.inr 0) = 1 := by
          have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inr 0)) hadd
          simpa using this
        have hlsum : p.1 (Sum.inl 0) + p.2 (Sum.inl 0) = k := by
          have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hadd
          simpa using this
        have hcases : (p.1 (Sum.inr 0) = 0 ∧ p.2 (Sum.inr 0) = 1) ∨
            (p.1 (Sum.inr 0) = 1 ∧ p.2 (Sum.inr 0) = 0) := by omega
        rcases hcases with ⟨h1r, h2r⟩ | ⟨h1r, h2r⟩
        · have hp1 : p.1 = Finsupp.single (Sum.inl 0) (p.1 (Sum.inl 0)) := by
            rw [fin1_sum_eq_single_add p.1, h1r]; simp
          rw [hp1, hPow0]
          split_ifs with h1l
          · exfalso; apply hneA
            apply Prod.ext
            · rw [hp1, h1l]
            · rw [fin1_sum_eq_single_add p.2, h2r]
              have : p.2 (Sum.inl 0) = k - n := by omega
              rw [this]
          · simp
        · have hp2 : p.2 = Finsupp.single (Sum.inl 0) (p.2 (Sum.inl 0)) := by
            rw [fin1_sum_eq_single_add p.2, h2r]; simp
          rw [hp2, hA1]
          split_ifs with h2l
          · exfalso; apply hneB
            apply Prod.ext
            · rw [fin1_sum_eq_single_add p.1, h1r]
              have : p.1 (Sum.inl 0) = k - 1 := by omega
              rw [this]
            · rw [hp2, h2l]
          · simp
      have hne_AB : pA ≠ pB := by
        intro hEq
        have := congrArg (fun q => q.1 (Sum.inr 0)) hEq
        simp [pA, pB] at this
      by_cases hnk : n ≤ k
      · rw [if_pos hnk]
        have hpA_mem : pA ∈ Finset.HasAntidiagonal.antidiagonal
            (Finsupp.single (Sum.inl (0 : Fin 1)) k + Finsupp.single (Sum.inr 0) 1) := by
          rw [Finset.HasAntidiagonal.mem_antidiagonal]
          ext i; cases i with
          | inl j => fin_cases j; simp [pA]; omega
          | inr j => fin_cases j; simp [pA]
        have hvalA : MvPowerSeries.coeff pA.1 (A ^ n) * MvPowerSeries.coeff pA.2 A =
            Z3i.ofZ3 (PowerSeries.coeff (k - n) hZ3) := by
          dsimp only [pA]
          rw [hPow0 n n, if_pos rfl, one_mul]
          unfold A ofZ3Series hZ3 coeffS1
          rw [MvPowerSeries.coeff_map, PowerSeries.coeff_mk]
        by_cases hk0 : k = 0
        · have hn0 : n = 0 := by omega
          subst hk0; subst hn0
          rw [Finset.sum_eq_single pA]
          · rw [hvalA]; simp
          · intro p hp hne
            apply hzero_other p hp hne
            intro hEq
            have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
            rw [hEq] at hadd
            have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hadd
            simp [pB] at this
          · intro h; exact absurd hpA_mem h
        · have hpB_mem : pB ∈ Finset.HasAntidiagonal.antidiagonal
              (Finsupp.single (Sum.inl (0 : Fin 1)) k + Finsupp.single (Sum.inr 0) 1) := by
            rw [Finset.HasAntidiagonal.mem_antidiagonal]
            ext i; cases i with
            | inl j => fin_cases j; simp [pB]; omega
            | inr j => fin_cases j; simp [pB]
          have hsub : {pA, pB} ⊆ Finset.HasAntidiagonal.antidiagonal
              (Finsupp.single (Sum.inl (0 : Fin 1)) k + Finsupp.single (Sum.inr 0) 1) := by
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact hpA_mem
            · exact hpB_mem
          rw [← Finset.sum_subset hsub (fun p hp hnot => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hzero_other p hp hnot.1 hnot.2)]
          rw [Finset.sum_pair hne_AB, hvalA]
          dsimp only [pB]
          rw [ih (k - 1), hA1 1, if_pos rfl, mul_one]
          by_cases hn0 : n = 0
          · subst hn0; simp
          · rw [if_neg hn0, if_pos (by omega)]
            have hsub_eq : k - 1 - (n - 1) = k - n := by omega
            rw [hsub_eq, Nat.cast_succ]
            ring
      · rw [if_neg hnk]
        refine Finset.sum_eq_zero fun p hp => ?_
        by_cases h1 : p = pA
        · exfalso
          have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          rw [h1] at hadd
          have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hadd
          simp [pA] at this
          omega
        · by_cases h2 : p = pB
          · have hk1 : 1 ≤ k := by
              have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
              rw [h2] at hadd
              have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hadd
              simp [pB] at this
              omega
            rw [h2]
            dsimp only [pB]
            rw [ih (k - 1), hA1 1, if_pos rfl, mul_one]
            by_cases hn0 : n = 0
            · rw [if_pos hn0]
            · rw [if_neg hn0, if_neg (by omega)]
          · exact hzero_other p hp h1 h2
  exact ⟨hA1, hConst, hPow0, hPow1⟩

lemma no_unit_inv_one_add_I_in_ZMod3 :
    ∀ (a : ZMod3i) (s : ZMod 3), a ≠ 0 →
      -(⟨1, 1⟩ * (a * ⟨s, 0⟩)) = -a → False := by
  intro a s ha h
  rcases a with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> fin_cases s <;> first | exact absurd rfl ha | exact absurd h (by decide)

theorem F_isSimple : IsSimple F := by
  intro e he0 he2 H
  obtain rfl : e = 1 := by omega
  refine ⟨fun emb => ?_⟩
  let c0 : Series ℤ_[3] 1 := emb.coordinates 0
  let c1 : Series ℤ_[3] 1 := emb.coordinates 1
  let π₁ : MvPowerSeries (Fin 1) Z3i := cplxSeries c0 c1
  have hπ0 : π₁.constantCoeff = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_cplxSeries,
      MvPowerSeries.coeff_zero_eq_constantCoeff, emb.coordinates_zero 0, emb.coordinates_zero 1]
    rfl
  let α : Z3i := MvPowerSeries.coeff (Finsupp.single 0 1) π₁
  have hα_ne0 : Z3i.toZMod3i α ≠ 0 := by
    intro hα0
    have hc0_mod : PadicInt.toZMod (MvPowerSeries.coeff (Finsupp.single 0 1) c0) = 0 := by
      have := congrArg ZMod3i.re hα0
      simpa [α, π₁, coeff_cplxSeries] using this
    have hc1_mod : PadicInt.toZMod (MvPowerSeries.coeff (Finsupp.single 0 1) c1) = 0 := by
      have := congrArg ZMod3i.im hα0
      simpa [α, π₁, coeff_cplxSeries] using this
    rcases emb.closed (MvPowerSeries.X (R := ℤ_[3]) (0 : Fin 1)) with ⟨Q, hQ⟩
    have hsub := hasSubst_of_constantCoeff_zero emb.coordinates_zero
    have hQ' : Q.subst emb.coordinates = MvPowerSeries.X (R := ℤ_[3]) (0 : Fin 1) := by
      simpa [MvPowerSeries.substAlgHom_apply] using hQ
    have hc := congrArg (fun f => PadicInt.toZMod (MvPowerSeries.coeff (Finsupp.single 0 1) f)) hQ'
    rw [MvPowerSeries.coeff_X, if_pos rfl, map_one] at hc
    rw [MvPowerSeries.coeff_subst hsub] at hc
    have hge2 : ∀ d : Fin 2 →₀ ℕ, 2 ≤ mdeg d →
        MvPowerSeries.coeff (Finsupp.single 0 1) (d.prod fun j r => (emb.coordinates j) ^ r) = 0 := by
      intro d hd
      have hprod_deg : ∀ (s : Finset (Fin 2)) (m : Fin 1 →₀ ℕ),
          mdeg m < ∑ j ∈ s, d j →
          MvPowerSeries.coeff m (∏ j ∈ s, (emb.coordinates j) ^ (d j)) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro m hm; simp at hm
        | insert j s hj ih =>
          intro m hm
          rw [Finset.prod_insert hj, MvPowerSeries.coeff_mul]
          rw [Finset.sum_insert hj] at hm
          refine Finset.sum_eq_zero fun p hp => ?_
          have hadd : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          have hsum : mdeg p.1 + mdeg p.2 = mdeg m := by rw [← mdeg_add, hadd]
          have hpow_lt : ∀ r : ℕ, ∀ t : Fin 1 →₀ ℕ, mdeg t < r →
              MvPowerSeries.coeff t ((emb.coordinates j) ^ r) = 0 := by
            intro r
            induction r with
            | zero => intro t ht; omega
            | succ r ihr =>
              intro t ht
              rw [pow_succ, MvPowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun q hq => ?_
              have hqadd : q.1 + q.2 = t := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
              have hqsum : mdeg q.1 + mdeg q.2 = mdeg t := by rw [← mdeg_add, hqadd]
              by_cases hq2 : q.2 = 0
              · rw [hq2, MvPowerSeries.coeff_zero_eq_constantCoeff, emb.coordinates_zero j, mul_zero]
              · have hpos2 : 0 < mdeg q.2 := Nat.pos_of_ne_zero fun h0 => hq2 (mdeg_eq_zero_iff.1 h0)
                rw [ihr q.1 (by omega), zero_mul]
          by_cases h1 : mdeg p.1 < d j
          · rw [hpow_lt (d j) p.1 h1, zero_mul]
          · rw [ih p.2 (by omega), mul_zero]
      have hfull : (d.prod fun j r => (emb.coordinates j) ^ r) =
          ∏ j ∈ Finset.univ, (emb.coordinates j) ^ (d j) := by
        rw [Finsupp.prod]
        refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
          rw [Finsupp.notMem_support_iff.1 hj, pow_zero]
      rw [hfull]
      exact hprod_deg Finset.univ (Finsupp.single 0 1) (by rw [mdeg_single]; exact hd)
    have hsupp : Function.support (fun d : Fin 2 →₀ ℕ =>
        MvPowerSeries.coeff d Q •
          MvPowerSeries.coeff (Finsupp.single 0 1) (d.prod fun j r => (emb.coordinates j) ^ r)) ⊆
        (({Finsupp.single (0 : Fin 2) 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ)) := by
      intro d hd
      rw [Function.mem_support] at hd
      by_cases hd0 : mdeg d = 0
      · have hd0' : d = 0 := mdeg_eq_zero_iff.1 hd0
        have hc0 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1) (1 : Series ℤ_[3] 1) = 0 := by
          change MvPowerSeries.coeff _ (MvPowerSeries.C (1 : ℤ_[3])) = 0
          rw [MvPowerSeries.coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero)]
        exact absurd (by rw [hd0', Finsupp.prod_zero_index, hc0, smul_zero]) hd
      · by_cases hd1 : mdeg d = 1
        · rcases mdeg_eq_one_iff.1 hd1 with ⟨j, rfl⟩; fin_cases j <;> simp
        · exact absurd (by rw [hge2 d (by omega), smul_zero]) hd
    rw [finsum_eq_sum_of_support_subset _ hsupp] at hc
    have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    rw [Finset.sum_pair hne01, Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      pow_one, pow_one, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] at hc
    change PadicInt.toZMod _ * PadicInt.toZMod (MvPowerSeries.coeff (Finsupp.single 0 1) c0) +
      PadicInt.toZMod _ * PadicInt.toZMod (MvPowerSeries.coeff (Finsupp.single 0 1) c1) = 1 at hc
    rw [hc0_mod, hc1_mod, mul_zero, mul_zero, add_zero] at hc
    exact absurd hc (by decide)
  -- Complexify `emb.homomorphism`:
  have hhom : π₁.subst ![ofZ3Series (H.law 0)] =
      G.subst ![π₁.subst ![MvPowerSeries.X (Sum.inl 0)], π₁.subst ![MvPowerSeries.X (Sum.inr 0)]] := by
    have hH0 : ∀ j : Fin 1, (H.law j).constantCoeff = 0 := H.law_zero
    let embArg : Fin 2 ⊕ Fin 2 → MvPowerSeries (Fin 1 ⊕ Fin 1) ℤ_[3] :=
      Sum.elim
        (fun k => (emb.coordinates k).subst (fun r => MvPowerSeries.X (R := ℤ_[3]) (Sum.inl r)))
        (fun k => (emb.coordinates k).subst (fun r => MvPowerSeries.X (R := ℤ_[3]) (Sum.inr r)))
    have hembL : ∀ j : Fin 2 ⊕ Fin 2, (embArg j).constantCoeff = 0 := by
      intro j; cases j with
      | inl k =>
        apply constantCoeff_subst_eq_zero _ _ (emb.coordinates_zero k)
        · exact hasSubst_of_constantCoeff_zero fun _ => by simp
        · intro _; simp
      | inr k =>
        apply constantCoeff_subst_eq_zero _ _ (emb.coordinates_zero k)
        · exact hasSubst_of_constantCoeff_zero fun _ => by simp
        · intro _; simp
    have hemb' : HasSubst (fun j : Fin 2 ⊕ Fin 2 => ofZ3Series (embArg j)) :=
      hasSubst_of_constantCoeff_zero fun j => by rw [constantCoeff_ofZ3Series, hembL j, map_zero]
    have h0 := emb.homomorphism 0
    have h1 := emb.homomorphism 1
    have hcplx : cplxSeries ((emb.coordinates 0).subst H.law) ((emb.coordinates 1).subst H.law) =
        cplxSeries ((F.law 0).subst embArg) ((F.law 1).subst embArg) := by
      rw [h0, h1]
    rw [cplxSeries_subst _ _ hH0, cplxSeries_subst _ _ hembL] at hcplx
    have hlaw_cplx : cplxSeries (F.law 0) (F.law 1) = G_cplx := cplxSeries_re_im G_cplx
    rw [hlaw_cplx] at hcplx
    unfold G_cplx at hcplx
    have hcomp := congrFun (MvPowerSeries.subst_comp_subst hasSubst_ZLR hemb') G
    dsimp only [Function.comp_apply] at hcomp
    rw [hcomp] at hcplx
    have hfnL : (fun j : Fin 1 => ofZ3Series (H.law j)) = ![ofZ3Series (H.law 0)] := by
      funext j; fin_cases j; rfl
    have hfnR : (fun s : Fin 2 => MvPowerSeries.subst (fun j => ofZ3Series (embArg j)) (![ZL, ZR] s)) =
        ![π₁.subst ![MvPowerSeries.X (Sum.inl 0)], π₁.subst ![MvPowerSeries.X (Sum.inr 0)]] := by
      funext s; fin_cases s
      · change MvPowerSeries.subst (fun j => ofZ3Series (embArg j))
            (MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inl 1)) = _
        rw [MvPowerSeries.subst_add hemb', MvPowerSeries.subst_mul hemb', MvPowerSeries.subst_C,
          MvPowerSeries.subst_X hemb', MvPowerSeries.subst_X hemb']
        change cplxSeries (c0.subst (fun r => MvPowerSeries.X (Sum.inl r)))
            (c1.subst (fun r => MvPowerSeries.X (Sum.inl r))) = _
        rw [cplxSeries_subst c0 c1 (fun _ => by simp)]
        congr 1; funext r; fin_cases r; simp [ofZ3Series]
      · change MvPowerSeries.subst (fun j => ofZ3Series (embArg j))
            (MvPowerSeries.X (Sum.inr 0) + MvPowerSeries.C Z3i.I * MvPowerSeries.X (Sum.inr 1)) = _
        rw [MvPowerSeries.subst_add hemb', MvPowerSeries.subst_mul hemb', MvPowerSeries.subst_C,
          MvPowerSeries.subst_X hemb', MvPowerSeries.subst_X hemb']
        change cplxSeries (c0.subst (fun r => MvPowerSeries.X (Sum.inr r)))
            (c1.subst (fun r => MvPowerSeries.X (Sum.inr r))) = _
        rw [cplxSeries_subst c0 c1 (fun _ => by simp)]
        congr 1; funext r; fin_cases r; simp [ofZ3Series]
    rw [hfnL, hfnR] at hcplx
    exact hcplx
  -- Extract `S^1`-coefficients for `k = 0..8`:
  rcases coeff_pow_H_zero_and_one H with ⟨_, hConst, _, hPow1⟩
  set hZ3 : PowerSeries ℤ_[3] := coeffS1 (H.law 0)
  have hu_hZ3 : IsUnit hZ3 := (PowerSeries.isUnit_iff_constantCoeff).2 (by rw [hConst]; exact isUnit_one)
  let rZ3 : PowerSeries ℤ_[3] := ((hu_hZ3.unit⁻¹ : (PowerSeries ℤ_[3])ˣ) : PowerSeries ℤ_[3])
  have hhr : hZ3 * rZ3 = 1 := hu_hZ3.mul_val_inv
  have hr0 : PowerSeries.coeff 0 rZ3 = 1 := by
    have hc := congrArg PowerSeries.constantCoeff hhr
    rw [map_mul, map_one, hConst, one_mul] at hc
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hc
  let dπ₁ : PowerSeries Z3i := PowerSeries.mk fun k =>
    ((k + 1 : ℕ) : Z3i) * MvPowerSeries.coeff (Finsupp.single 0 (k + 1)) π₁
  let hC : PowerSeries Z3i := PowerSeries.map Z3i.ofZ3 hZ3
  let rC : PowerSeries Z3i := PowerSeries.map Z3i.ofZ3 rZ3
  have hhrC : hC * rC = 1 := by
    unfold hC rC; rw [← map_mul, hhr, map_one]
  -- LHS `(k, 1)`-coefficient = `PowerSeries.coeff k (dπ₁ * hC)`:
  have hLHS : ∀ k : ℕ,
      MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k + Finsupp.single (Sum.inr 0) 1)
        (π₁.subst ![ofZ3Series (H.law 0)]) =
      PowerSeries.coeff k (dπ₁ * hC) := by
    intro k
    have hs : HasSubst ![ofZ3Series (H.law 0)] :=
      hasSubst_of_constantCoeff_zero fun j => by
        fin_cases j
        change (ofZ3Series (H.law 0)).constantCoeff = 0
        rw [constantCoeff_ofZ3Series, H.law_zero 0, map_zero]
    rw [MvPowerSeries.coeff_subst hs]
    have hprod_fin1 : ∀ e : Fin 1 →₀ ℕ,
        (e.prod fun j r => (![ofZ3Series (H.law 0)] j) ^ r) = (ofZ3Series (H.law 0)) ^ (e 0) := by
      intro e
      rw [Finsupp.prod]
      have h1 := Finset.prod_subset (Finset.subset_univ e.support)
        (f := fun j : Fin 1 => (![ofZ3Series (H.law 0)] j) ^ (e j))
        (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
      rw [h1, Fin.prod_univ_one]; rfl
    have hsupp : Function.support (fun e : Fin 1 →₀ ℕ =>
        MvPowerSeries.coeff e π₁ •
          MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k + Finsupp.single (Sum.inr 0) 1)
            (e.prod fun j r => (![ofZ3Series (H.law 0)] j) ^ r)) ⊆
        (((Finset.range (k + 1)).image (fun j => Finsupp.single (0 : Fin 1) (j + 1))) : Set (Fin 1 →₀ ℕ)) := by
      intro e he
      rw [Function.mem_support] at he
      rw [hprod_fin1 e, hPow1 (e 0) k] at he
      by_cases he0 : e 0 = 0
      · rw [if_pos he0, smul_zero] at he; exact absurd rfl he
      · rw [if_neg he0] at he
        by_cases hle : e 0 - 1 ≤ k
        · refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨e 0 - 1, Finset.mem_range.2 (by omega), ?_⟩)
          refine Finsupp.ext fun i => ?_
          fin_cases i
          change (Finsupp.single (0 : Fin 1) (e 0 - 1 + 1)) 0 = e 0
          rw [Finsupp.single_eq_same]; omega
        · rw [if_neg hle, smul_zero] at he; exact absurd rfl he
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_image]
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a dπ₁ * PowerSeries.coeff b hC)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k := Finset.mem_range_succ_iff.1 hj
      rw [hprod_fin1, Finsupp.single_eq_same, hPow1 (j + 1) k, if_neg (Nat.succ_ne_zero j),
        Nat.add_sub_cancel, if_pos hjle, smul_eq_mul]
      dsimp only [dπ₁, hC]
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_map]
      ring
    · intro a _ b _ hEq
      have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hEq
      simp at this
      omega
  -- RHS `(k, 1)`-coefficient for `k ≤ 8`:
  let g81 : Z3i := MvPowerSeries.coeff (Finsupp.single 0 8 + Finsupp.single 1 1) G
  have hRHS : ∀ k ≤ 8,
      MvPowerSeries.coeff (Finsupp.single (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) k + Finsupp.single (Sum.inr 0) 1)
        (G.subst ![π₁.subst ![MvPowerSeries.X (Sum.inl 0)], π₁.subst ![MvPowerSeries.X (Sum.inr 0)]]) =
      (if k = 0 then α else 0) + (if k = 8 then g81 * α ^ 9 else 0) := by
    intro k hk8
    let πL : MvPowerSeries (Fin 1 ⊕ Fin 1) Z3i := π₁.subst ![MvPowerSeries.X (Sum.inl 0)]
    let πR : MvPowerSeries (Fin 1 ⊕ Fin 1) Z3i := π₁.subst ![MvPowerSeries.X (Sum.inr 0)]
    have hsL : HasSubst ![MvPowerSeries.X (R := Z3i) (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1)] :=
      hasSubst_of_constantCoeff_zero fun j => by fin_cases j; simp
    have hsR : HasSubst ![MvPowerSeries.X (R := Z3i) (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)] :=
      hasSubst_of_constantCoeff_zero fun j => by fin_cases j; simp
    have hπL_coeff : ∀ m : Fin 1 ⊕ Fin 1 →₀ ℕ,
        MvPowerSeries.coeff m πL = if m (Sum.inr 0) = 0 then MvPowerSeries.coeff (Finsupp.single 0 (m (Sum.inl 0))) π₁ else 0 := by
      intro m
      unfold πL
      rw [MvPowerSeries.coeff_subst hsL]
      have hpr : ∀ e : Fin 1 →₀ ℕ,
          (e.prod fun j r => (![MvPowerSeries.X (R := Z3i) (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1)] j) ^ r) =
          MvPowerSeries.monomial (Finsupp.single (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) (e 0)) (1 : Z3i) := by
        intro e
        rw [Finsupp.prod]
        have h1 := Finset.prod_subset (Finset.subset_univ e.support)
          (f := fun j : Fin 1 => (![MvPowerSeries.X (R := Z3i) (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1)] j) ^ (e j))
          (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
        rw [h1, Fin.prod_univ_one]; exact MvPowerSeries.X_pow_eq _ _
      by_cases hr0 : m (Sum.inr 0) = 0
      · rw [if_pos hr0, finsum_eq_single _ (Finsupp.single 0 (m (Sum.inl 0)))]
        · rw [hpr, Finsupp.single_eq_same, MvPowerSeries.coeff_monomial, if_pos (by
            rw [fin1_sum_eq_single_add m, hr0]; simp), smul_eq_mul, mul_one]
        · intro e he
          rw [hpr, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
          intro hEq
          apply he; refine Finsupp.ext fun i => ?_; fin_cases i
          have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hEq
          simpa using this.symm
      · rw [if_neg hr0, finsum_eq_zero_of_forall_eq_zero]
        intro e
        rw [hpr, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
        intro hEq
        have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inr 0)) hEq
        simp [hr0] at this
    have hπR_coeff : ∀ m : Fin 1 ⊕ Fin 1 →₀ ℕ,
        MvPowerSeries.coeff m πR = if m (Sum.inl 0) = 0 then MvPowerSeries.coeff (Finsupp.single 0 (m (Sum.inr 0))) π₁ else 0 := by
      intro m
      unfold πR
      rw [MvPowerSeries.coeff_subst hsR]
      have hpr : ∀ e : Fin 1 →₀ ℕ,
          (e.prod fun j r => (![MvPowerSeries.X (R := Z3i) (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)] j) ^ r) =
          MvPowerSeries.monomial (Finsupp.single (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1) (e 0)) (1 : Z3i) := by
        intro e
        rw [Finsupp.prod]
        have h1 := Finset.prod_subset (Finset.subset_univ e.support)
          (f := fun j : Fin 1 => (![MvPowerSeries.X (R := Z3i) (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)] j) ^ (e j))
          (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
        rw [h1, Fin.prod_univ_one]; exact MvPowerSeries.X_pow_eq _ _
      by_cases hl0 : m (Sum.inl 0) = 0
      · rw [if_pos hl0, finsum_eq_single _ (Finsupp.single 0 (m (Sum.inr 0)))]
        · rw [hpr, Finsupp.single_eq_same, MvPowerSeries.coeff_monomial, if_pos (by
            rw [fin1_sum_eq_single_add m, hl0]; simp), smul_eq_mul, mul_one]
        · intro e he
          rw [hpr, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
          intro hEq
          apply he; refine Finsupp.ext fun i => ?_; fin_cases i
          have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inr 0)) hEq
          simpa using this.symm
      · rw [if_neg hl0, finsum_eq_zero_of_forall_eq_zero]
        intro e
        rw [hpr, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
        intro hEq
        have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hEq
        simp [hl0] at this
    have hπL_pow_coeff : ∀ r : ℕ, ∀ m : Fin 1 ⊕ Fin 1 →₀ ℕ,
        MvPowerSeries.coeff m (πL ^ r) =
          if m (Sum.inr 0) = 0 then MvPowerSeries.coeff (Finsupp.single 0 (m (Sum.inl 0))) (π₁ ^ r) else 0 := by
      intro r
      induction r with
      | zero =>
        intro m; rw [pow_zero, pow_zero]
        change MvPowerSeries.coeff m (MvPowerSeries.C (1 : Z3i)) =
          if m (Sum.inr 0) = 0 then MvPowerSeries.coeff _ (MvPowerSeries.C (1 : Z3i)) else 0
        rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [if_neg hm0]
          split_ifs with hr0 hl0
          · exfalso; apply hm0
            rw [fin1_sum_eq_single_add m, hr0]
            have : m (Sum.inl 0) = 0 := by
              have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hl0; simpa using this
            rw [this]; simp
          · rfl
          · rfl
      | succ r ih =>
        intro m
        rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul]
        by_cases hr0 : m (Sum.inr 0) = 0
        · rw [if_pos hr0, MvPowerSeries.coeff_mul]
          let φ : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) → (Fin 1 ⊕ Fin 1 →₀ ℕ) × (Fin 1 ⊕ Fin 1 →₀ ℕ) :=
            fun q => (Finsupp.single (Sum.inl 0) (q.1 0), Finsupp.single (Sum.inl 0) (q.2 0))
          symm
          refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
          · intro q hq
            have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
            rw [Finset.HasAntidiagonal.mem_antidiagonal]
            rw [fin1_sum_eq_single_add m, hr0]
            have hsum : q.1 0 + q.2 0 = m (Sum.inl 0) := by
              have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hadd; simpa using this
            ext i; cases i with
            | inl j => fin_cases j; simp [φ, hsum]
            | inr j => fin_cases j; simp [φ]
          · intro q₁ _ q₂ _ hEq
            have h1 := congrArg (fun p => p.1 (Sum.inl 0)) hEq
            have h2 := congrArg (fun p => p.2 (Sum.inl 0)) hEq
            simp [φ] at h1 h2
            exact Prod.ext (Finsupp.ext fun j => by fin_cases j; exact h1)
              (Finsupp.ext fun j => by fin_cases j; exact h2)
          · intro p hp
            have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
            have hrp : p.1 (Sum.inr 0) = 0 ∧ p.2 (Sum.inr 0) = 0 := by
              have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inr 0)) hadd
              simp [hr0] at this; omega
            refine ⟨(Finsupp.single 0 (p.1 (Sum.inl 0)), Finsupp.single 0 (p.2 (Sum.inl 0))), ?_, ?_⟩
            · rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
              refine Finsupp.ext fun j => ?_; fin_cases j
              have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hadd
              simpa using this
            · apply Prod.ext
              · simp [φ]; rw [fin1_sum_eq_single_add p.1, hrp.1]; simp
              · simp [φ]; rw [fin1_sum_eq_single_add p.2, hrp.2]; simp
          · intro q _
            have h01 : (Finsupp.single (Sum.inl (0 : Fin 1)) (q.1 0) : Fin 1 ⊕ Fin 1 →₀ ℕ) (Sum.inr 0) = 0 :=
              Finsupp.single_eq_of_ne (by decide)
            have h02 : (Finsupp.single (Sum.inl (0 : Fin 1)) (q.2 0) : Fin 1 ⊕ Fin 1 →₀ ℕ) (Sum.inr 0) = 0 :=
              Finsupp.single_eq_of_ne (by decide)
            simp only [φ, ih, hπL_coeff, h01, h02, ↓reduceIte, Finsupp.single_eq_same]
            have hq1 : Finsupp.single (0 : Fin 1) (q.1 0) = q.1 := Finsupp.ext fun j => by fin_cases j; simp
            have hq2 : Finsupp.single (0 : Fin 1) (q.2 0) = q.2 := Finsupp.ext fun j => by fin_cases j; simp
            rw [hq1, hq2]
        · rw [if_neg hr0]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          have hrsum : p.1 (Sum.inr 0) + p.2 (Sum.inr 0) = m (Sum.inr 0) := by
            have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inr 0)) hadd; simpa using this
          rw [ih, hπL_coeff]
          by_cases h1 : p.1 (Sum.inr 0) = 0
          · rw [if_pos h1, if_neg (by omega), mul_zero]
          · rw [if_neg h1, zero_mul]
    have hπR_pow_coeff : ∀ r : ℕ, ∀ m : Fin 1 ⊕ Fin 1 →₀ ℕ,
        MvPowerSeries.coeff m (πR ^ r) =
          if m (Sum.inl 0) = 0 then MvPowerSeries.coeff (Finsupp.single 0 (m (Sum.inr 0))) (π₁ ^ r) else 0 := by
      intro r
      induction r with
      | zero =>
        intro m; rw [pow_zero, pow_zero]
        change MvPowerSeries.coeff m (MvPowerSeries.C (1 : Z3i)) =
          if m (Sum.inl 0) = 0 then MvPowerSeries.coeff _ (MvPowerSeries.C (1 : Z3i)) else 0
        rw [MvPowerSeries.coeff_C, MvPowerSeries.coeff_C]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · rw [if_neg hm0]
          split_ifs with hl0 hr0
          · exfalso; apply hm0
            rw [fin1_sum_eq_single_add m, hl0]
            have : m (Sum.inr 0) = 0 := by
              have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hr0; simpa using this
            rw [this]; simp
          · rfl
          · rfl
      | succ r ih =>
        intro m
        rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul]
        by_cases hl0 : m (Sum.inl 0) = 0
        · rw [if_pos hl0, MvPowerSeries.coeff_mul]
          let φ : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) → (Fin 1 ⊕ Fin 1 →₀ ℕ) × (Fin 1 ⊕ Fin 1 →₀ ℕ) :=
            fun q => (Finsupp.single (Sum.inr 0) (q.1 0), Finsupp.single (Sum.inr 0) (q.2 0))
          symm
          refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
          · intro q hq
            have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
            rw [Finset.HasAntidiagonal.mem_antidiagonal]
            rw [fin1_sum_eq_single_add m, hl0]
            have hsum : q.1 0 + q.2 0 = m (Sum.inr 0) := by
              have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hadd; simpa using this
            ext i; cases i with
            | inl j => fin_cases j; simp [φ]
            | inr j => fin_cases j; simp [φ, hsum]
          · intro q₁ _ q₂ _ hEq
            have h1 := congrArg (fun p => p.1 (Sum.inr 0)) hEq
            have h2 := congrArg (fun p => p.2 (Sum.inr 0)) hEq
            simp [φ] at h1 h2
            exact Prod.ext (Finsupp.ext fun j => by fin_cases j; exact h1)
              (Finsupp.ext fun j => by fin_cases j; exact h2)
          · intro p hp
            have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
            have hlp : p.1 (Sum.inl 0) = 0 ∧ p.2 (Sum.inl 0) = 0 := by
              have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hadd
              simp [hl0] at this; omega
            refine ⟨(Finsupp.single 0 (p.1 (Sum.inr 0)), Finsupp.single 0 (p.2 (Sum.inr 0))), ?_, ?_⟩
            · rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
              refine Finsupp.ext fun j => ?_; fin_cases j
              have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inr 0)) hadd
              simpa using this
            · apply Prod.ext
              · simp [φ]; rw [fin1_sum_eq_single_add p.1, hlp.1]; simp
              · simp [φ]; rw [fin1_sum_eq_single_add p.2, hlp.2]; simp
          · intro q _
            have h01 : (Finsupp.single (Sum.inr (0 : Fin 1)) (q.1 0) : Fin 1 ⊕ Fin 1 →₀ ℕ) (Sum.inl 0) = 0 :=
              Finsupp.single_eq_of_ne (by decide)
            have h02 : (Finsupp.single (Sum.inr (0 : Fin 1)) (q.2 0) : Fin 1 ⊕ Fin 1 →₀ ℕ) (Sum.inl 0) = 0 :=
              Finsupp.single_eq_of_ne (by decide)
            simp only [φ, ih, hπR_coeff, h01, h02, ↓reduceIte, Finsupp.single_eq_same]
            have hq1 : Finsupp.single (0 : Fin 1) (q.1 0) = q.1 := Finsupp.ext fun j => by fin_cases j; simp
            have hq2 : Finsupp.single (0 : Fin 1) (q.2 0) = q.2 := Finsupp.ext fun j => by fin_cases j; simp
            rw [hq1, hq2]
        · rw [if_neg hl0]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          have hlsum : p.1 (Sum.inl 0) + p.2 (Sum.inl 0) = m (Sum.inl 0) := by
            have := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hadd; simpa using this
          rw [ih, hπR_coeff]
          by_cases h1 : p.1 (Sum.inl 0) = 0
          · rw [if_pos h1, if_neg (by omega), mul_zero]
          · rw [if_neg h1, zero_mul]
    have hπLR_mul : ∀ a b : ℕ,
        MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k + Finsupp.single (Sum.inr 0) 1) (πL ^ a * πR ^ b) =
        MvPowerSeries.coeff (Finsupp.single 0 k) (π₁ ^ a) * MvPowerSeries.coeff (Finsupp.single 0 1) (π₁ ^ b) := by
      intro a b
      rw [MvPowerSeries.coeff_mul]
      let p0 : (Fin 1 ⊕ Fin 1 →₀ ℕ) × (Fin 1 ⊕ Fin 1 →₀ ℕ) :=
        (Finsupp.single (Sum.inl 0) k, Finsupp.single (Sum.inr 0) 1)
      have hp0_mem : p0 ∈ Finset.HasAntidiagonal.antidiagonal
          (Finsupp.single (Sum.inl 0) k + Finsupp.single (Sum.inr 0) 1) := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
      rw [Finset.sum_eq_single p0]
      · simp [p0, hπL_pow_coeff, hπR_pow_coeff]
      · intro p hp hne
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [hπL_pow_coeff, hπR_pow_coeff]
        by_cases h1 : p.1 (Sum.inr 0) = 0
        · by_cases h2 : p.2 (Sum.inl 0) = 0
          · exfalso; apply hne
            have hl := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inl 0)) hadd
            have hr := congrArg (fun f : Fin 1 ⊕ Fin 1 →₀ ℕ => f (Sum.inr 0)) hadd
            simp [h1, h2] at hl hr
            apply Prod.ext
            · rw [fin1_sum_eq_single_add p.1, h1, hl]; simp [p0]
            · rw [fin1_sum_eq_single_add p.2, h2, hr]; simp [p0]
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · intro h; exact absurd hp0_mem h
    have hπL0 : πL.constantCoeff = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hπL_coeff]
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hπ0]
    have hπR0 : πR.constantCoeff = 0 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, hπR_coeff]
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff, hπ0]
    have hsLR : HasSubst ![πL, πR] :=
      hasSubst_of_constantCoeff_zero fun j => by fin_cases j <;> simp [hπL0, hπR0]
    change MvPowerSeries.coeff _ (G.subst ![πL, πR]) = _
    rw [MvPowerSeries.coeff_subst hsLR]
    have hprod_fin2 : ∀ e : Fin 2 →₀ ℕ,
        (e.prod fun j r => (![πL, πR] j) ^ r) = πL ^ (e 0) * πR ^ (e 1) := by
      intro e
      rw [Finsupp.prod]
      have h1 := Finset.prod_subset (Finset.subset_univ e.support)
        (f := fun j : Fin 2 => (![πL, πR] j) ^ (e j))
        (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
      rw [h1, Fin.prod_univ_two]; rfl
    have hpow_single : ∀ r : ℕ, MvPowerSeries.coeff (Finsupp.single 0 r) (π₁ ^ r) = α ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul]
        let p0 : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) := (Finsupp.single 0 r, Finsupp.single 0 1)
        have hp0_mem : p0 ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 1) (r + 1)) := by
          rw [Finset.HasAntidiagonal.mem_antidiagonal, ← Finsupp.single_add]
        rw [Finset.sum_eq_single p0]
        · exact congrArg₂ (· * ·) ih rfl
        · intro p hp hne
          have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          have hsum : mdeg p.1 + mdeg p.2 = r + 1 := by rw [← mdeg_add, hadd, mdeg_single]
          by_cases hp2 : p.2 = 0
          · rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff, hπ0, mul_zero]
          · have hpos2 : 0 < mdeg p.2 := Nat.pos_of_ne_zero fun h0 => hp2 (mdeg_eq_zero_iff.1 h0)
            by_cases h1 : mdeg p.1 < r
            · rw [coeff_pow_lt_of_const_zero hπ0 r p.1 h1, zero_mul]
            · exfalso; apply hne
              have hm1 : p.1 0 = r := by simp [mdeg] at h1 hpos2 hsum; omega
              have hm2 : p.2 0 = 1 := by simp [mdeg] at h1 hpos2 hsum; omega
              exact Prod.ext (Finsupp.ext fun j => by fin_cases j; simp [p0, hm1])
                (Finsupp.ext fun j => by fin_cases j; simp [p0, hm2])
        · intro h; exact absurd hp0_mem h
    let e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
    let e81 : Fin 2 →₀ ℕ := Finsupp.single 0 8 + Finsupp.single 1 1
    have hsupp : Function.support (fun e : Fin 2 →₀ ℕ =>
        MvPowerSeries.coeff e G •
          MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) k + Finsupp.single (Sum.inr 0) 1)
            (e.prod fun j r => (![πL, πR] j) ^ r)) ⊆
        (({e01, e81} : Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ)) := by
      intro e he
      rw [Function.mem_support] at he
      rw [hprod_fin2 e, hπLR_mul] at he
      have he1 : e 1 = 1 := by
        by_cases h0 : e 1 = 0
        · have hc : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1) (1 : MvPowerSeries (Fin 1) Z3i) = 0 := by
            change MvPowerSeries.coeff _ (MvPowerSeries.C (1 : Z3i)) = 0
            rw [MvPowerSeries.coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero)]
          rw [h0, pow_zero, hc, mul_zero, smul_zero] at he
          exact absurd rfl he
        · by_cases h2 : 2 ≤ e 1
          · rw [coeff_pow_lt_of_const_zero hπ0 (e 1) (Finsupp.single 0 1) (by rw [mdeg_single]; omega),
              mul_zero, smul_zero] at he
            exact absurd rfl he
          · omega
      have he0_le : e 0 ≤ 8 := by
        by_contra hgt; push Not at hgt
        rw [coeff_pow_lt_of_const_zero hπ0 (e 0) (Finsupp.single 0 k) (by rw [mdeg_single]; omega),
          zero_mul, smul_zero] at he
        exact he rfl
      by_cases h0 : e 0 = 0
      · have heq : e = e01 := by
          ext j; fin_cases j <;> simp [e01, h0, he1]
        rw [heq]; simp
      · by_cases h8 : e 0 = 8
        · have heq : e = e81 := by
            ext j; fin_cases j <;> simp [e81, h8, he1]
          rw [heq]; simp
        · exfalso
          have hmdeg : mdeg e = e 0 + e 1 := by simp [mdeg, Fin.sum_univ_two]
          have hG0 : MvPowerSeries.coeff e G = 0 :=
            ltSeries_coeff_low_zero ![1, 1] (by omega) (by omega)
          rw [hG0, zero_smul] at he
          exact he rfl
    have hne_e : e01 ≠ e81 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [e01, e81] at this
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair hne_e,
      hprod_fin2 e01, hprod_fin2 e81, hπLR_mul, hπLR_mul]
    have he01_0 : e01 0 = 0 := by simp [e01]
    have he01_1 : e01 1 = 1 := by simp [e01]
    have he81_0 : e81 0 = 8 := by simp [e81]
    have he81_1 : e81 1 = 1 := by simp [e81]
    have hGe01 : MvPowerSeries.coeff e01 G = 1 := G_coeff_single 1
    rw [he01_0, he01_1, he81_0, he81_1, pow_zero, pow_one, hGe01,
      one_smul, smul_eq_mul]
    congr 1
    · change MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (MvPowerSeries.C (1 : Z3i)) * α = _
      rw [MvPowerSeries.coeff_C]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp [hk0]
    · by_cases hk8' : k = 8
      · subst hk8'
        rw [if_pos rfl, hpow_single 8]
        change g81 * (α ^ 8 * α) = g81 * α ^ 9
        ring
      · rw [if_neg hk8', coeff_pow_lt_of_const_zero hπ0 8 (Finsupp.single 0 k) (by rw [mdeg_single]; omega),
          zero_mul, mul_zero]
  -- Equate `k = 0..8` coefficients of `dπ₁ * hC` and multiply by `rC`:
  have hmul_coeff : ∀ k ≤ 8,
      PowerSeries.coeff k (dπ₁ * hC) = (if k = 0 then α else 0) + (if k = 8 then g81 * α ^ 9 else 0) := by
    intro k hk8
    rw [← hLHS k, hhom]
    exact hRHS k hk8
  have h8 : PowerSeries.coeff 8 dπ₁ = PowerSeries.coeff 8 ((dπ₁ * hC) * rC) := by
    rw [mul_assoc, hhrC, mul_one]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (dπ₁ * hC) * PowerSeries.coeff b rC)] at h8
  have hsum8 : ∑ j ∈ Finset.range 9, PowerSeries.coeff j (dπ₁ * hC) * PowerSeries.coeff (8 - j) rC =
      α * Z3i.ofZ3 (PowerSeries.coeff 8 rZ3) + g81 * α ^ 9 := by
    have hsub : ({0, 8} : Finset ℕ) ⊆ Finset.range 9 := by decide
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 8), hmul_coeff 0 (by omega), hmul_coeff 8 (by omega)]
      simp only [↓reduceIte, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, add_zero, zero_add,
        Nat.sub_zero, Nat.sub_self]
      change α * Z3i.ofZ3 (PowerSeries.coeff 8 rZ3) + g81 * α ^ 9 * Z3i.ofZ3 (PowerSeries.coeff 0 rZ3) = _
      rw [hr0, map_one, mul_one]
    · intro j hj hnot
      have hj8 : j ≤ 8 := Finset.mem_range_succ_iff.1 hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [hmul_coeff j hj8, if_neg hnot.1, if_neg hnot.2, add_zero, zero_mul]
  rw [hsum8] at h8
  set b9 : Z3i := MvPowerSeries.coeff (Finsupp.single 0 9) π₁
  set r8 : ℤ_[3] := PowerSeries.coeff 8 rZ3
  have hkey : (9 : Z3i) * b9 = α * Z3i.ofZ3 r8 + g81 * α ^ 9 := by
    have hd8 : PowerSeries.coeff 8 dπ₁ = (9 : Z3i) * b9 := by
      dsimp only [dπ₁, b9]
      rw [PowerSeries.coeff_mk]
      norm_num
    rw [← hd8, h8]
  have hg81 : (Z3i.pi - Z3i.pi ^ 9) * g81 = -9 := G_coeff_eight_one
  have hpi_fac : Z3i.pi - Z3i.pi ^ 9 = 3 * ((1 + Z3i.I) * (1 - Z3i.pi ^ 8)) := by
    rw [← mul_assoc, ← Z3i.pi_eq_three_mul, mul_sub, mul_one, ← pow_succ']
  have hmul_key : (3 : Z3i) * ((1 + Z3i.I) * (1 - Z3i.pi ^ 8) * (9 * b9 - α * Z3i.ofZ3 r8)) =
      (3 : Z3i) * (-(3 : Z3i) * α ^ 9) := by
    calc (3 : Z3i) * ((1 + Z3i.I) * (1 - Z3i.pi ^ 8) * (9 * b9 - α * Z3i.ofZ3 r8))
        = (Z3i.pi - Z3i.pi ^ 9) * (9 * b9 - α * Z3i.ofZ3 r8) := by rw [hpi_fac]; ring
      _ = (Z3i.pi - Z3i.pi ^ 9) * (g81 * α ^ 9) := by rw [hkey]; ring
      _ = ((Z3i.pi - Z3i.pi ^ 9) * g81) * α ^ 9 := by ring
      _ = (-9) * α ^ 9 := by rw [hg81]
      _ = (3 : Z3i) * (-(3 : Z3i) * α ^ 9) := by ring
  have hstep1 : (1 + Z3i.I) * (1 - Z3i.pi ^ 8) * (9 * b9 - α * Z3i.ofZ3 r8) = -(3 : Z3i) * α ^ 9 :=
    Z3i.three_mul_cancel hmul_key
  -- Deduce `3 ∣ r8` by reducing `hstep1` modulo `3`:
  have hr8_mod : PadicInt.toZMod r8 = 0 := by
    have hmod := congrArg Z3i.toZMod3i hstep1
    have h30 : Z3i.toZMod3i 3 = 0 := by rw [map_ofNat]; exact CharP.cast_eq_zero ZMod3i 3
    have h90 : Z3i.toZMod3i 9 = 0 := by
      rw [show (9 : Z3i) = 3 * 3 by norm_num, map_mul, h30, zero_mul]
    have hpi8 : Z3i.toZMod3i (1 - Z3i.pi ^ 8) = 1 := by
      rw [map_sub, map_one, map_pow, Z3i.toZMod3i_pi, zero_pow (by decide), sub_zero]
    have h1I : Z3i.toZMod3i (1 + Z3i.I) = ⟨1, 1⟩ := by apply ZMod3i.ext <;> simp [Z3i.I]
    have hr8_eq : Z3i.toZMod3i (Z3i.ofZ3 r8) = ⟨PadicInt.toZMod r8, 0⟩ := by
      apply ZMod3i.ext <;> simp
    rw [map_mul, map_mul, h1I, hpi8, mul_one, map_sub, map_mul, map_mul, h90, hr8_eq,
      zero_mul, zero_sub, map_mul, map_neg, h30, neg_zero, zero_mul] at hmod
    have hkill : ∀ (a : ZMod3i) (r : ZMod 3), a ≠ 0 → ⟨1, 1⟩ * -(a * ⟨r, 0⟩) = 0 → r = 0 := by
      intro a r ha hm
      rcases a with ⟨x, y⟩
      fin_cases x <;> fin_cases y <;> fin_cases r <;> first | rfl | exact absurd rfl ha | exact absurd hm (by decide)
    exact hkill (Z3i.toZMod3i α) (PadicInt.toZMod r8) hα_ne0 hmod
  rcases (Z3i.three_dvd_iff_toZMod r8).2 hr8_mod with ⟨s, hs⟩
  have hstep1' : (3 : Z3i) * ((1 + Z3i.I) * (1 - Z3i.pi ^ 8) * (3 * b9 - α * Z3i.ofZ3 s)) =
      (3 : Z3i) * (-(α ^ 9)) := by
    calc (3 : Z3i) * ((1 + Z3i.I) * (1 - Z3i.pi ^ 8) * (3 * b9 - α * Z3i.ofZ3 s))
        = (1 + Z3i.I) * (1 - Z3i.pi ^ 8) * (9 * b9 - α * Z3i.ofZ3 (3 * s)) := by
            rw [map_mul, map_ofNat]; ring
      _ = (1 + Z3i.I) * (1 - Z3i.pi ^ 8) * (9 * b9 - α * Z3i.ofZ3 r8) := by rw [← hs]
      _ = -(3 : Z3i) * α ^ 9 := hstep1
      _ = (3 : Z3i) * (-(α ^ 9)) := by ring
  have hstep2 : (1 + Z3i.I) * (1 - Z3i.pi ^ 8) * (3 * b9 - α * Z3i.ofZ3 s) = -(α ^ 9) :=
    Z3i.three_mul_cancel hstep1'
  have hmod2 := congrArg Z3i.toZMod3i hstep2
  have h30 : Z3i.toZMod3i 3 = 0 := by rw [map_ofNat]; exact CharP.cast_eq_zero ZMod3i 3
  have hpi8 : Z3i.toZMod3i (1 - Z3i.pi ^ 8) = 1 := by
    rw [map_sub, map_one, map_pow, Z3i.toZMod3i_pi, zero_pow (by decide), sub_zero]
  have h1I : Z3i.toZMod3i (1 + Z3i.I) = ⟨1, 1⟩ := by apply ZMod3i.ext <;> simp [Z3i.I]
  have hs_eq : Z3i.toZMod3i (Z3i.ofZ3 s) = ⟨PadicInt.toZMod s, 0⟩ := by
    apply ZMod3i.ext <;> simp
  rw [map_mul, map_mul, h1I, hpi8, mul_one, map_sub, map_mul, map_mul, h30, hs_eq,
    zero_mul, zero_sub, map_neg, map_pow, ZMod3i.pow_nine, mul_neg] at hmod2
  exact no_unit_inv_one_add_I_in_ZMod3 (Z3i.toZMod3i α) (PadicInt.toZMod s) hα_ne0 hmod2

end Simplicity

section PDivisible

/-! ### Part 1: General power-series order and reduction helpers -/

lemma coeff_mul_lt_order {n : ℕ} {R : Type*} [CommRing R]
    {A B : MvPowerSeries (Fin n) R} {k l : ℕ}
    (hA : ∀ m, mdeg m < k → MvPowerSeries.coeff m A = 0)
    (hB : ∀ m, mdeg m < l → MvPowerSeries.coeff m B = 0)
    {e : Fin n →₀ ℕ} (he : mdeg e < k + l) :
    MvPowerSeries.coeff e (A * B) = 0 := by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hmdeg : mdeg p.1 + mdeg p.2 = mdeg e := by
    rw [← mdeg_add, hadd]
  by_cases h1 : mdeg p.1 < k
  · rw [hA p.1 h1, zero_mul]
  · rw [hB p.2 (by omega), mul_zero]

lemma coeff_pow_eq_zero_of_order {n : ℕ} {R : Type*} [CommRing R]
    {A : MvPowerSeries (Fin n) R} {r : ℕ}
    (hA0 : A.constantCoeff = 0) {e : Fin n →₀ ℕ} (he : mdeg e < r) :
    MvPowerSeries.coeff e (A ^ r) = 0 := by
  induction r generalizing e with
  | zero => omega
  | succ r ih =>
    rw [pow_succ]
    exact coeff_mul_lt_order (k := r) (l := 1)
      (fun m hm => ih hm)
      (fun m hm => by
        have hm0 : m = 0 := mdeg_eq_zero_iff.1 (by omega)
        rw [hm0, MvPowerSeries.coeff_zero_eq_constantCoeff, hA0])
      he

lemma coeff_pow_sub_pow_eq_zero_of_order {n : ℕ} {R : Type*} [CommRing R]
    {L S : MvPowerSeries (Fin n) R}
    (hL0 : L.constantCoeff = 0)
    (hS : ∀ m, mdeg m ≤ 1 → MvPowerSeries.coeff m S = 0)
    (r : ℕ) {e : Fin n →₀ ℕ} (he : mdeg e ≤ r) :
    MvPowerSeries.coeff e ((L + S) ^ r - L ^ r) = 0 := by
  have hS0 : S.constantCoeff = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
    exact hS 0 (by simp [mdeg])
  have hLS0 : (L + S).constantCoeff = 0 := by
    rw [map_add, hL0, hS0, add_zero]
  induction r generalizing e with
  | zero =>
    rw [pow_zero, pow_zero, sub_self, map_zero]
  | succ r ih =>
    have hid : (L + S) ^ (r + 1) - L ^ (r + 1) =
        ((L + S) ^ r - L ^ r) * (L + S) + L ^ r * S := by ring
    rw [hid, map_add]
    have h1 : MvPowerSeries.coeff e (((L + S) ^ r - L ^ r) * (L + S)) = 0 :=
      coeff_mul_lt_order (k := r + 1) (l := 1)
        (fun m hm => ih (by omega))
        (fun m hm => by
          have hm0 : m = 0 := mdeg_eq_zero_iff.1 (by omega)
          rw [hm0, MvPowerSeries.coeff_zero_eq_constantCoeff, hLS0])
        (by omega)
    have h2 : MvPowerSeries.coeff e (L ^ r * S) = 0 :=
      coeff_mul_lt_order (k := r) (l := 2)
        (fun m hm => coeff_pow_eq_zero_of_order hL0 hm)
        (fun m hm => hS m (by omega))
        (by omega)
    rw [h1, h2, add_zero]

lemma coeff_prod_fin2_eq_zero_of_mdeg_lt {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin 2 → MvPowerSeries (Fin n) R) (ha0 : ∀ i, (a i).constantCoeff = 0)
    (d : Fin 2 →₀ ℕ) {e : Fin n →₀ ℕ} (he : mdeg e < mdeg d) :
    MvPowerSeries.coeff e (d.prod fun j r => (a j) ^ r) = 0 := by
  have hprod : (d.prod fun j r => (a j) ^ r) = (a 0) ^ (d 0) * (a 1) ^ (d 1) := by
    rw [Finsupp.prod]
    have h1 := Finset.prod_subset (Finset.subset_univ d.support)
      (f := fun j : Fin 2 => (a j) ^ (d j))
      (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
    rw [h1, Fin.prod_univ_two]
  rw [hprod]
  have hmdeg_d : mdeg d = d 0 + d 1 := by simp [mdeg, Fin.sum_univ_two]
  exact coeff_mul_lt_order (k := d 0) (l := d 1)
    (fun m hm => coeff_pow_eq_zero_of_order (ha0 0) hm)
    (fun m hm => coeff_pow_eq_zero_of_order (ha0 1) hm)
    (by omega)

lemma fin2_deg_finset_mem (N : ℕ) (d : Fin 2 →₀ ℕ) (hd : mdeg d ≤ N) :
    d ∈ ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).image
      (fun p : ℕ × ℕ => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2) := by
  have hmdeg_d : mdeg d = d 0 + d 1 := by simp [mdeg, Fin.sum_univ_two]
  refine Finset.mem_image.2 ⟨(d 0, d 1), Finset.mem_product.2
    ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, ?_⟩
  refine Finsupp.ext fun j => ?_
  fin_cases j <;> simp

lemma fin1_deg_finset_mem (N : ℕ) (d : Fin 1 →₀ ℕ) (hd : mdeg d ≤ N) :
    d ∈ (Finset.range (N + 1)).image (fun k : ℕ => Finsupp.single (0 : Fin 1) k) := by
  have hmdeg_d : mdeg d = d 0 := by simp [mdeg]
  refine Finset.mem_image.2 ⟨d 0, Finset.mem_range.2 (by omega), ?_⟩
  refine Finsupp.ext fun j => ?_
  fin_cases j; simp

lemma subst_X_id_fin2 {R : Type*} [CommRing R] (f : MvPowerSeries (Fin 2) R) :
    f.subst (MvPowerSeries.X (R := R)) = f := by
  have hX : HasSubst (MvPowerSeries.X (R := R) (σ := Fin 2)) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp
  ext m
  rw [MvPowerSeries.coeff_subst hX]
  have hprod : ∀ d : Fin 2 →₀ ℕ,
      (d.prod fun j r => (MvPowerSeries.X (R := R) j) ^ r) = MvPowerSeries.monomial d (1 : R) := by
    intro d
    rw [Finsupp.prod]
    have h1 := Finset.prod_subset (Finset.subset_univ d.support)
      (f := fun j : Fin 2 => (MvPowerSeries.X (R := R) j) ^ (d j))
      (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
    rw [h1, Fin.prod_univ_two, MvPowerSeries.X_pow_eq (R := R) (0 : Fin 2) (d 0),
      MvPowerSeries.X_pow_eq (R := R) (1 : Fin 2) (d 1),
      MvPowerSeries.monomial_mul_monomial, mul_one]
    have hd_eq : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d :=
      Finsupp.ext fun j => by fin_cases j <;> simp
    rw [hd_eq]
  rw [finsum_eq_single _ m]
  · rw [hprod m, MvPowerSeries.coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
  · intro d hd
    rw [hprod d, MvPowerSeries.coeff_monomial, if_neg (Ne.symm hd), smul_zero]

lemma map_subst_fin1 {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (f : MvPowerSeries (Fin 1) R) (a : Fin 1 → MvPowerSeries (Fin n) R)
    (ha0 : ∀ i, (a i).constantCoeff = 0) :
    MvPowerSeries.map g (f.subst a) =
      (MvPowerSeries.map g f).subst (fun i => MvPowerSeries.map g (a i)) := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have ha' : HasSubst (fun i => MvPowerSeries.map g (a i)) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [MvPowerSeries.constantCoeff_map, ha0 i, map_zero]
  ext m
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_subst ha, MvPowerSeries.coeff_subst ha']
  let Sfin : Finset (Fin 1 →₀ ℕ) :=
    (Finset.range (mdeg m + 1)).image (fun k : ℕ => Finsupp.single (0 : Fin 1) k)
  have hprodR : ∀ e : Fin 1 →₀ ℕ, (e.prod fun j r => (a j) ^ r) = (a 0) ^ (e 0) := by
    intro e
    rw [Finsupp.prod]
    have h1 := Finset.prod_subset (Finset.subset_univ e.support)
      (f := fun j : Fin 1 => (a j) ^ (e j))
      (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
    rw [h1, Fin.prod_univ_one]
  have hprodS : ∀ e : Fin 1 →₀ ℕ,
      (e.prod fun j r => (MvPowerSeries.map g (a j)) ^ r) = (MvPowerSeries.map g (a 0)) ^ (e 0) := by
    intro e
    rw [Finsupp.prod]
    have h1 := Finset.prod_subset (Finset.subset_univ e.support)
      (f := fun j : Fin 1 => (MvPowerSeries.map g (a j)) ^ (e j))
      (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
    rw [h1, Fin.prod_univ_one]
  have hsupp1 : Function.support (fun e : Fin 1 →₀ ℕ =>
      MvPowerSeries.coeff e f • MvPowerSeries.coeff m (e.prod fun j r => (a j) ^ r)) ⊆ (Sfin : Set _) := by
    intro e he
    rw [Function.mem_support] at he
    rw [Finset.mem_coe]
    refine fin1_deg_finset_mem (mdeg m) e ?_
    by_contra hlt
    push Not at hlt
    have hmdeg_e : mdeg e = e 0 := by simp [mdeg]
    rw [hprodR e, coeff_pow_eq_zero_of_order (ha0 0) (by omega), smul_zero] at he
    exact he rfl
  have hsupp2 : Function.support (fun e : Fin 1 →₀ ℕ =>
      MvPowerSeries.coeff e (MvPowerSeries.map g f) •
        MvPowerSeries.coeff m (e.prod fun j r => (MvPowerSeries.map g (a j)) ^ r)) ⊆ (Sfin : Set _) := by
    intro e he
    rw [Function.mem_support] at he
    rw [Finset.mem_coe]
    refine fin1_deg_finset_mem (mdeg m) e ?_
    by_contra hlt
    push Not at hlt
    have hmdeg_e : mdeg e = e 0 := by simp [mdeg]
    have h0' : (MvPowerSeries.map g (a 0)).constantCoeff = 0 := by
      rw [MvPowerSeries.constantCoeff_map, ha0 0, map_zero]
    rw [hprodS e, coeff_pow_eq_zero_of_order h0' (by omega), smul_zero] at he
    exact he rfl
  rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_eq_mul, smul_eq_mul, map_mul, MvPowerSeries.coeff_map, hprodR e,
    hprodS e, ← map_pow, MvPowerSeries.coeff_map]

lemma map_subst_fin2 {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (f : MvPowerSeries (Fin 2) R) (a : Fin 2 → MvPowerSeries (Fin n) R)
    (ha0 : ∀ i, (a i).constantCoeff = 0) :
    MvPowerSeries.map g (f.subst a) =
      (MvPowerSeries.map g f).subst (fun i => MvPowerSeries.map g (a i)) := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have ha' : HasSubst (fun i => MvPowerSeries.map g (a i)) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [MvPowerSeries.constantCoeff_map, ha0 i, map_zero]
  ext m
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_subst ha, MvPowerSeries.coeff_subst ha']
  let Sfin : Finset (Fin 2 →₀ ℕ) :=
    ((Finset.range (mdeg m + 1)) ×ˢ (Finset.range (mdeg m + 1))).image
      (fun p : ℕ × ℕ => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2)
  have hprodR : ∀ e : Fin 2 →₀ ℕ, (e.prod fun j r => (a j) ^ r) = (a 0) ^ (e 0) * (a 1) ^ (e 1) := by
    intro e
    rw [Finsupp.prod]
    have h1 := Finset.prod_subset (Finset.subset_univ e.support)
      (f := fun j : Fin 2 => (a j) ^ (e j))
      (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
    rw [h1, Fin.prod_univ_two]
  have hprodS : ∀ e : Fin 2 →₀ ℕ,
      (e.prod fun j r => (MvPowerSeries.map g (a j)) ^ r) =
      (MvPowerSeries.map g (a 0)) ^ (e 0) * (MvPowerSeries.map g (a 1)) ^ (e 1) := by
    intro e
    rw [Finsupp.prod]
    have h1 := Finset.prod_subset (Finset.subset_univ e.support)
      (f := fun j : Fin 2 => (MvPowerSeries.map g (a j)) ^ (e j))
      (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
    rw [h1, Fin.prod_univ_two]
  have hsupp1 : Function.support (fun e : Fin 2 →₀ ℕ =>
      MvPowerSeries.coeff e f • MvPowerSeries.coeff m (e.prod fun j r => (a j) ^ r)) ⊆ (Sfin : Set _) := by
    intro e he
    rw [Function.mem_support] at he
    rw [Finset.mem_coe]
    refine fin2_deg_finset_mem (mdeg m) e ?_
    by_contra hlt
    push Not at hlt
    rw [coeff_prod_fin2_eq_zero_of_mdeg_lt a ha0 e (by omega), smul_zero] at he
    exact he rfl
  have hsupp2 : Function.support (fun e : Fin 2 →₀ ℕ =>
      MvPowerSeries.coeff e (MvPowerSeries.map g f) •
        MvPowerSeries.coeff m (e.prod fun j r => (MvPowerSeries.map g (a j)) ^ r)) ⊆ (Sfin : Set _) := by
    intro e he
    rw [Function.mem_support] at he
    rw [Finset.mem_coe]
    refine fin2_deg_finset_mem (mdeg m) e ?_
    by_contra hlt
    push Not at hlt
    have ha0' : ∀ i, (MvPowerSeries.map g (a i)).constantCoeff = 0 := fun i => by
      rw [MvPowerSeries.constantCoeff_map, ha0 i, map_zero]
    rw [coeff_prod_fin2_eq_zero_of_mdeg_lt (fun i => MvPowerSeries.map g (a i)) ha0' e (by omega),
      smul_zero] at he
    exact he rfl
  rw [finsum_eq_sum_of_support_subset _ hsupp1, finsum_eq_sum_of_support_subset _ hsupp2, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_eq_mul, smul_eq_mul, map_mul, MvPowerSeries.coeff_map, hprodR e,
    hprodS e, ← map_pow, ← map_pow, ← map_mul (MvPowerSeries.map g), MvPowerSeries.coeff_map]

/-! ### Part 2: Reduction of `[3]_F` modulo `3` and factorization through `X₀⁹, X₁⁹` -/

def toZModSeries {σ : Type*} : MvPowerSeries σ ℤ_[3] →+* MvPowerSeries σ (ZMod 3) :=
  MvPowerSeries.map PadicInt.toZMod

def toZMod3iSeries {σ : Type*} : MvPowerSeries σ Z3i →+* MvPowerSeries σ ZMod3i :=
  MvPowerSeries.map Z3i.toZMod3i

def reMod {σ : Type*} (f : MvPowerSeries σ ZMod3i) : MvPowerSeries σ (ZMod 3) :=
  fun m => (MvPowerSeries.coeff m f).re

def imMod {σ : Type*} (f : MvPowerSeries σ ZMod3i) : MvPowerSeries σ (ZMod 3) :=
  fun m => (MvPowerSeries.coeff m f).im

@[simp] lemma coeff_reMod {σ : Type*} (f : MvPowerSeries σ ZMod3i) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (reMod f) = (MvPowerSeries.coeff m f).re := rfl

@[simp] lemma coeff_imMod {σ : Type*} (f : MvPowerSeries σ ZMod3i) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (imMod f) = (MvPowerSeries.coeff m f).im := rfl

def Ibar : ZMod3i := ⟨0, 1⟩

def cplxMod {σ : Type*} (a b : MvPowerSeries σ (ZMod 3)) : MvPowerSeries σ ZMod3i :=
  MvPowerSeries.map ZMod3i.ofZMod a + MvPowerSeries.C Ibar * MvPowerSeries.map ZMod3i.ofZMod b

@[simp] lemma coeff_cplxMod {σ : Type*} (a b : MvPowerSeries σ (ZMod 3)) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m (cplxMod a b) = ⟨MvPowerSeries.coeff m a, MvPowerSeries.coeff m b⟩ := by
  unfold cplxMod
  rw [map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
  apply ZMod3i.ext <;> simp [Ibar, ZMod3i.ofZMod]

lemma cplxMod_inj {σ : Type*} {a₁ b₁ a₂ b₂ : MvPowerSeries σ (ZMod 3)}
    (h : cplxMod a₁ b₁ = cplxMod a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · ext m
    have hm := congrArg (fun f => (MvPowerSeries.coeff m f).re) h
    simpa [coeff_cplxMod] using hm
  · ext m
    have hm := congrArg (fun f => (MvPowerSeries.coeff m f).im) h
    simpa [coeff_cplxMod] using hm

lemma cplxMod_re_im {σ : Type*} (f : MvPowerSeries σ ZMod3i) :
    cplxMod (reMod f) (imMod f) = f := by
  ext m
  rw [coeff_cplxMod]
  exact ZMod3i.ext rfl rfl

lemma toZMod3iSeries_cplxSeries {σ : Type*} (a b : MvPowerSeries σ ℤ_[3]) :
    toZMod3iSeries (cplxSeries a b) = cplxMod (toZModSeries a) (toZModSeries b) := by
  ext m
  rw [toZMod3iSeries, MvPowerSeries.coeff_map, coeff_cplxSeries, coeff_cplxMod,
    toZModSeries, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
  rfl

lemma cplxMod_subst_fin2 {n : ℕ}
    (a b : MvPowerSeries (Fin 2) (ZMod 3)) (u : Fin 2 → MvPowerSeries (Fin n) (ZMod 3))
    (hu0 : ∀ i, (u i).constantCoeff = 0) :
    cplxMod (a.subst u) (b.subst u) =
      (cplxMod a b).subst (fun i => MvPowerSeries.map ZMod3i.ofZMod (u i)) := by
  have hu' : HasSubst (fun i => MvPowerSeries.map ZMod3i.ofZMod (u i)) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [MvPowerSeries.constantCoeff_map, hu0 i, map_zero]
  unfold cplxMod
  rw [MvPowerSeries.subst_add hu', MvPowerSeries.subst_mul hu', MvPowerSeries.subst_C,
    map_subst_fin2 ZMod3i.ofZMod a u hu0, map_subst_fin2 ZMod3i.ofZMod b u hu0]

def Z0bar : MvPowerSeries (Fin 2) ZMod3i :=
  MvPowerSeries.X 0 + MvPowerSeries.C Ibar * MvPowerSeries.X 1

lemma Z0bar_constantCoeff : Z0bar.constantCoeff = 0 := by
  unfold Z0bar
  simp

lemma toZMod3iSeries_Z0 : toZMod3iSeries Z0 = Z0bar := by
  unfold toZMod3iSeries Z0 Z0bar
  rw [map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X, MvPowerSeries.map_X]
  have hI : Z3i.toZMod3i Z3i.I = Ibar := by apply ZMod3i.ext <;> simp [Z3i.I, Ibar]
  rw [hI]

lemma toZMod3iSeries_fLT : toZMod3iSeries fLT = (MvPowerSeries.X (R := ZMod3i) (0 : Fin 1)) ^ 9 := by
  unfold toZMod3iSeries fLT fPoly
  rw [map_add, map_mul, map_pow, MvPowerSeries.map_C, MvPowerSeries.map_X,
    Z3i.toZMod3i_pi, map_zero, zero_mul, zero_add]

lemma char3_add_pow_three {R : Type*} [CommRing R] [CharP R 3] (x y : R) :
    (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  have h3 : (3 : R) = 0 := CharP.cast_eq_zero R 3
  calc (x + y) ^ 3 = x ^ 3 + (3 : R) * (x ^ 2 * y + x * y ^ 2) + y ^ 3 := by ring
    _ = x ^ 3 + y ^ 3 := by rw [h3, zero_mul, add_zero]

lemma Z0bar_pow_nine :
    Z0bar ^ 9 = (MvPowerSeries.X (R := ZMod3i) (0 : Fin 2)) ^ 9 +
      MvPowerSeries.C Ibar * (MvPowerSeries.X (R := ZMod3i) (1 : Fin 2)) ^ 9 := by
  have hchar : CharP (MvPowerSeries (Fin 2) ZMod3i) 3 := by
    refine ⟨fun n => ?_⟩
    constructor
    · intro h
      have hc := congrArg MvPowerSeries.constantCoeff h
      rw [map_natCast, map_zero] at hc
      exact (CharP.cast_eq_zero_iff ZMod3i 3 n).1 hc
    · intro h
      have h0 : (n : ZMod3i) = 0 := (CharP.cast_eq_zero_iff ZMod3i 3 n).2 h
      rw [show (n : MvPowerSeries (Fin 2) ZMod3i) = MvPowerSeries.C (n : ZMod3i) by simp,
        h0, map_zero]
  have : CharP (MvPowerSeries (Fin 2) ZMod3i) 3 := hchar
  unfold Z0bar
  rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, char3_add_pow_three, char3_add_pow_three,
    ← pow_mul, ← pow_mul, mul_pow, ← map_pow, ZMod3i.pow_nine]

def P3 : Fin 2 → Series ℤ_[3] 2 := F.multiple 3

def Pbar : Fin 2 → MvPowerSeries (Fin 2) (ZMod 3) := fun i => toZModSeries (P3 i)

def Qcplx : MvPowerSeries (Fin 2) ZMod3i :=
  (toZMod3iSeries (endLT Z3i.u)).subst ![Z0bar]

def Qmod : Fin 2 → MvPowerSeries (Fin 2) (ZMod 3) := ![reMod Qcplx, imMod Qcplx]

lemma Qmod_constantCoeff (i : Fin 2) : (Qmod i).constantCoeff = 0 := by
  have hQ0 : Qcplx.constantCoeff = 0 := by
    unfold Qcplx
    apply constantCoeff_subst_eq_zero
    · exact hasSubst_of_constantCoeff_zero fun j => by fin_cases j; exact Z0bar_constantCoeff
    · intro j; fin_cases j; exact Z0bar_constantCoeff
    · rw [toZMod3iSeries, MvPowerSeries.constantCoeff_map, endLT_constantCoeff, map_zero]
  fin_cases i
  · change (MvPowerSeries.coeff 0 Qcplx).re = 0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hQ0]; rfl
  · change (MvPowerSeries.coeff 0 Qcplx).im = 0
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hQ0]; rfl

lemma Qmod_deg1 :
    MvPowerSeries.coeff (Finsupp.single 0 1) (Qmod 0) = 2 ∧
    MvPowerSeries.coeff (Finsupp.single 1 1) (Qmod 0) = 2 ∧
    MvPowerSeries.coeff (Finsupp.single 0 1) (Qmod 1) = 1 ∧
    MvPowerSeries.coeff (Finsupp.single 1 1) (Qmod 1) = 2 := by
  have hZ0b : HasSubst ![Z0bar] :=
    hasSubst_of_constantCoeff_zero fun j => by fin_cases j; exact Z0bar_constantCoeff
  have hcoeff1 : ∀ j : Fin 2,
      MvPowerSeries.coeff (Finsupp.single j 1) Qcplx =
        Z3i.toZMod3i Z3i.u * MvPowerSeries.coeff (Finsupp.single j 1) Z0bar := by
    intro j
    unfold Qcplx
    rw [MvPowerSeries.coeff_subst hZ0b]
    have hprod1 : ∀ e : Fin 1 →₀ ℕ, (e.prod fun t r => (![Z0bar] t) ^ r) = Z0bar ^ (e 0) := by
      intro e
      rw [Finsupp.prod]
      have h1 := Finset.prod_subset (Finset.subset_univ e.support)
        (f := fun t : Fin 1 => (![Z0bar] t) ^ (e t))
        (fun t _ ht => by rw [Finsupp.notMem_support_iff.1 ht, pow_zero])
      rw [h1, Fin.prod_univ_one]; rfl
    rw [finsum_eq_single _ (Finsupp.single (0 : Fin 1) 1)]
    · rw [hprod1, Finsupp.single_eq_same, pow_one, smul_eq_mul, toZMod3iSeries,
        MvPowerSeries.coeff_map, endLT_coeff_single]
    · intro e he
      rw [hprod1]
      by_cases he0 : e 0 = 0
      · have hez : e = 0 := Finsupp.ext fun t => by fin_cases t; exact he0
        rw [hez, toZMod3iSeries, MvPowerSeries.coeff_map,
          MvPowerSeries.coeff_zero_eq_constantCoeff, endLT_constantCoeff, map_zero, zero_smul]
      · have hge2 : 2 ≤ e 0 := by
          by_contra hlt
          apply he
          refine Finsupp.ext fun t => ?_; fin_cases t
          change e 0 = (Finsupp.single (0 : Fin 1) 1) 0
          rw [Finsupp.single_eq_same]; omega
        rw [coeff_pow_eq_zero_of_order Z0bar_constantCoeff (by rw [mdeg_single]; omega), smul_zero]
  have hZ0_0 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1) Z0bar = 1 := by
    unfold Z0bar
    rw [map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
      if_pos rfl, if_neg (by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this),
      mul_zero, add_zero]
  have hZ0_1 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) Z0bar = Ibar := by
    unfold Z0bar
    rw [map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X,
      if_neg (by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this),
      if_pos rfl, mul_one, zero_add]
  have hc0 : MvPowerSeries.coeff (Finsupp.single 0 1) Qcplx = ⟨2, 1⟩ := by
    rw [hcoeff1 0, hZ0_0, mul_one, Z3i.toZMod3i_u]
  have hc1 : MvPowerSeries.coeff (Finsupp.single 1 1) Qcplx = ⟨2, 2⟩ := by
    rw [hcoeff1 1, hZ0_1, Z3i.toZMod3i_u]
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (MvPowerSeries.coeff (Finsupp.single 0 1) Qcplx).re = 2; rw [hc0]
  · change (MvPowerSeries.coeff (Finsupp.single 1 1) Qcplx).re = 2; rw [hc1]
  · change (MvPowerSeries.coeff (Finsupp.single 0 1) Qcplx).im = 1; rw [hc0]
  · change (MvPowerSeries.coeff (Finsupp.single 1 1) Qcplx).im = 2; rw [hc1]

def pow9Arg {R : Type*} [CommRing R] : Fin 2 → MvPowerSeries (Fin 2) R :=
  ![(MvPowerSeries.X (R := R) (0 : Fin 2)) ^ 9, (MvPowerSeries.X (R := R) (1 : Fin 2)) ^ 9]

lemma pow9Arg_constantCoeff {R : Type*} [CommRing R] (i : Fin 2) :
    (pow9Arg (R := R) i).constantCoeff = 0 := by
  fin_cases i <;> simp [pow9Arg]

lemma Pbar_eq_Qmod_subst_pow9 (i : Fin 2) :
    Pbar i = (Qmod i).subst (pow9Arg (R := ZMod 3)) := by
  have hpair : cplxMod (Pbar 0) (Pbar 1) =
      cplxMod ((Qmod 0).subst (pow9Arg (R := ZMod 3)))
              ((Qmod 1).subst (pow9Arg (R := ZMod 3))) := by
    change cplxMod (toZModSeries (P3 0)) (toZModSeries (P3 1)) = _
    rw [← toZMod3iSeries_cplxSeries]
    have h3 : cplxSeries (P3 0) (P3 1) = (endLT Z3i.u).subst ![fLT.subst ![Z0]] := by
      change cplxSeries (F.multiple 3 0) (F.multiple 3 1) = _
      rw [F_multiple_cplx 3]
      have h31 : ((3 : ℕ) : Z3i) = ((3 ^ 1 : ℕ) : Z3i) := by norm_num
      rw [h31, endLT_three_pow 1, pow_one]
      have hf1 : fLTIter 1 = fLT := rfl
      have hfLT0 : fLT.constantCoeff = 0 := fLTIter_constantCoeff 1
      rw [hf1]
      have hs1 : HasSubst ![fLT] :=
        hasSubst_of_constantCoeff_zero fun j => by fin_cases j; exact hfLT0
      have hs2 : HasSubst ![Z0] :=
        hasSubst_of_constantCoeff_zero fun j => by fin_cases j; exact Z0_constantCoeff
      have hc := congrFun (MvPowerSeries.subst_comp_subst hs1 hs2) (endLT Z3i.u)
      dsimp only [Function.comp_apply] at hc
      rw [hc]
      congr 1; funext j; fin_cases j; rfl
    rw [h3]
    have hfLT0 : fLT.constantCoeff = 0 := fLTIter_constantCoeff 1
    have hfZ0_0 : ∀ j : Fin 1, (![fLT.subst ![Z0]] j).constantCoeff = 0 := fun j => by
      fin_cases j
      apply constantCoeff_subst_eq_zero _ _ hfLT0
      · exact hasSubst_of_constantCoeff_zero fun t => by fin_cases t; exact Z0_constantCoeff
      · intro t; fin_cases t; exact Z0_constantCoeff
    rw [toZMod3iSeries, map_subst_fin1 Z3i.toZMod3i (endLT Z3i.u) ![fLT.subst ![Z0]] hfZ0_0]
    have hmap_arg : (fun j : Fin 1 => MvPowerSeries.map Z3i.toZMod3i (![fLT.subst ![Z0]] j)) =
        ![Z0bar.subst (pow9Arg (R := ZMod3i))] := by
      funext j; fin_cases j
      change MvPowerSeries.map Z3i.toZMod3i (fLT.subst ![Z0]) = _
      rw [map_subst_fin1 Z3i.toZMod3i fLT ![Z0] (fun t => by fin_cases t; exact Z0_constantCoeff)]
      have h1 : (fun t : Fin 1 => MvPowerSeries.map Z3i.toZMod3i (![Z0] t)) = ![Z0bar] := by
        funext t; fin_cases t; exact toZMod3iSeries_Z0
      rw [h1]
      change (toZMod3iSeries fLT).subst ![Z0bar] = _
      rw [toZMod3iSeries_fLT]
      have hsZ : HasSubst ![Z0bar] :=
        hasSubst_of_constantCoeff_zero fun t => by fin_cases t; exact Z0bar_constantCoeff
      have hsP : HasSubst (pow9Arg (R := ZMod3i)) :=
        hasSubst_of_constantCoeff_zero pow9Arg_constantCoeff
      rw [MvPowerSeries.subst_pow hsZ, MvPowerSeries.subst_X hsZ]
      change Z0bar ^ 9 = Z0bar.subst (pow9Arg (R := ZMod3i))
      rw [Z0bar_pow_nine]
      unfold Z0bar
      rw [MvPowerSeries.subst_add hsP, MvPowerSeries.subst_mul hsP, MvPowerSeries.subst_C,
        MvPowerSeries.subst_X hsP, MvPowerSeries.subst_X hsP]
      rfl
    rw [hmap_arg]
    have hsZ : HasSubst ![Z0bar] :=
      hasSubst_of_constantCoeff_zero fun t => by fin_cases t; exact Z0bar_constantCoeff
    have hsP : HasSubst (pow9Arg (R := ZMod3i)) :=
      hasSubst_of_constantCoeff_zero pow9Arg_constantCoeff
    have hcomp := congrFun (MvPowerSeries.subst_comp_subst hsZ hsP) (toZMod3iSeries (endLT Z3i.u))
    dsimp only [Function.comp_apply] at hcomp
    have hfn : (fun t : Fin 1 => MvPowerSeries.subst (pow9Arg (R := ZMod3i)) (![Z0bar] t)) =
        ![Z0bar.subst (pow9Arg (R := ZMod3i))] := by
      funext t; fin_cases t; rfl
    rw [hfn] at hcomp
    change (toZMod3iSeries (endLT Z3i.u)).subst ![Z0bar.subst (pow9Arg (R := ZMod3i))] = _
    rw [← hcomp]
    change Qcplx.subst (pow9Arg (R := ZMod3i)) = _
    rw [cplxMod_subst_fin2 (Qmod 0) (Qmod 1) (pow9Arg (R := ZMod 3)) pow9Arg_constantCoeff]
    have hQc : cplxMod (Qmod 0) (Qmod 1) = Qcplx := cplxMod_re_im Qcplx
    rw [hQc]
    congr 1; funext j; fin_cases j <;> simp [pow9Arg]
  have hboth := cplxMod_inj hpair
  fin_cases i
  · exact hboth.1
  · exact hboth.2

/-! ### Part 3: Formal inverse function theorem over `ZMod 3` for `Qmod` -/

def Lmod : Fin 2 → MvPowerSeries (Fin 2) (ZMod 3) :=
  ![(2 : MvPowerSeries (Fin 2) (ZMod 3)) * MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1,
    MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1]

def Linv : Fin 2 → MvPowerSeries (Fin 2) (ZMod 3) :=
  ![MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1, MvPowerSeries.X 0 + MvPowerSeries.X 1]

lemma Lmod_constantCoeff (i : Fin 2) : (Lmod i).constantCoeff = 0 := by
  fin_cases i <;> simp [Lmod]

lemma Linv_constantCoeff (i : Fin 2) : (Linv i).constantCoeff = 0 := by
  fin_cases i <;> simp [Linv]

lemma hasSubst_Qmod : HasSubst Qmod := hasSubst_of_constantCoeff_zero Qmod_constantCoeff
lemma hasSubst_Lmod : HasSubst Lmod := hasSubst_of_constantCoeff_zero Lmod_constantCoeff
lemma hasSubst_Linv : HasSubst Linv := hasSubst_of_constantCoeff_zero Linv_constantCoeff

lemma two_eq_C_zmod3 : (2 : MvPowerSeries (Fin 2) (ZMod 3)) = MvPowerSeries.C (2 : ZMod 3) :=
  (map_ofNat MvPowerSeries.C 2).symm

lemma three_eq_zero_zmod3 : (3 : MvPowerSeries (Fin 2) (ZMod 3)) = 0 := by
  rw [(map_ofNat MvPowerSeries.C 3).symm]
  have : (3 : ZMod 3) = 0 := by decide
  rw [this, map_zero]

lemma Lmod_subst_Linv (i : Fin 2) : (Lmod i).subst Linv = MvPowerSeries.X i := by
  fin_cases i
  · change ((2 : MvPowerSeries (Fin 2) (ZMod 3)) * MvPowerSeries.X 0 +
      2 * MvPowerSeries.X 1).subst Linv = MvPowerSeries.X 0
    rw [MvPowerSeries.subst_add hasSubst_Linv, MvPowerSeries.subst_mul hasSubst_Linv,
      MvPowerSeries.subst_mul hasSubst_Linv, two_eq_C_zmod3, MvPowerSeries.subst_C,
      MvPowerSeries.subst_X hasSubst_Linv, MvPowerSeries.subst_X hasSubst_Linv, ← two_eq_C_zmod3]
    change 2 * (MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) +
      2 * (MvPowerSeries.X 0 + MvPowerSeries.X 1) = MvPowerSeries.X 0
    calc 2 * (MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) +
          2 * (MvPowerSeries.X 0 + MvPowerSeries.X 1)
        = (3 : MvPowerSeries (Fin 2) (ZMod 3)) * (MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) +
            MvPowerSeries.X 0 := by ring
      _ = MvPowerSeries.X 0 := by rw [three_eq_zero_zmod3, zero_mul, zero_add]
  · change (MvPowerSeries.X 0 + (2 : MvPowerSeries (Fin 2) (ZMod 3)) * MvPowerSeries.X 1).subst Linv =
      MvPowerSeries.X 1
    rw [MvPowerSeries.subst_add hasSubst_Linv, MvPowerSeries.subst_mul hasSubst_Linv,
      two_eq_C_zmod3, MvPowerSeries.subst_C, MvPowerSeries.subst_X hasSubst_Linv,
      MvPowerSeries.subst_X hasSubst_Linv, ← two_eq_C_zmod3]
    change (MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) +
      2 * (MvPowerSeries.X 0 + MvPowerSeries.X 1) = MvPowerSeries.X 1
    calc (MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) +
          2 * (MvPowerSeries.X 0 + MvPowerSeries.X 1)
        = (3 : MvPowerSeries (Fin 2) (ZMod 3)) * (MvPowerSeries.X 0 + MvPowerSeries.X 1) +
            MvPowerSeries.X 1 := by ring
      _ = MvPowerSeries.X 1 := by rw [three_eq_zero_zmod3, zero_mul, zero_add]

lemma Linv_subst_Lmod (i : Fin 2) : (Linv i).subst Lmod = MvPowerSeries.X i := by
  fin_cases i
  · change (MvPowerSeries.X 0 + (2 : MvPowerSeries (Fin 2) (ZMod 3)) * MvPowerSeries.X 1).subst Lmod =
      MvPowerSeries.X 0
    rw [MvPowerSeries.subst_add hasSubst_Lmod, MvPowerSeries.subst_mul hasSubst_Lmod,
      two_eq_C_zmod3, MvPowerSeries.subst_C, MvPowerSeries.subst_X hasSubst_Lmod,
      MvPowerSeries.subst_X hasSubst_Lmod, ← two_eq_C_zmod3]
    change (2 * MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) +
      2 * (MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) = MvPowerSeries.X 0
    calc (2 * MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) +
          2 * (MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1)
        = (3 : MvPowerSeries (Fin 2) (ZMod 3)) * (MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) +
            MvPowerSeries.X 0 := by ring
      _ = MvPowerSeries.X 0 := by rw [three_eq_zero_zmod3, zero_mul, zero_add]
  · change MvPowerSeries.subst Lmod
      (MvPowerSeries.X (R := ZMod 3) (0 : Fin 2) + MvPowerSeries.X 1) = MvPowerSeries.X 1
    rw [MvPowerSeries.subst_add hasSubst_Lmod, MvPowerSeries.subst_X hasSubst_Lmod,
      MvPowerSeries.subst_X hasSubst_Lmod]
    change (2 * MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) +
      (MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) = MvPowerSeries.X 1
    calc (2 * MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1) +
          (MvPowerSeries.X 0 + 2 * MvPowerSeries.X 1)
        = (3 : MvPowerSeries (Fin 2) (ZMod 3)) * (MvPowerSeries.X 0 + MvPowerSeries.X 1) +
            MvPowerSeries.X 1 := by ring
      _ = MvPowerSeries.X 1 := by rw [three_eq_zero_zmod3, zero_mul, zero_add]

lemma subst_Lmod_Linv (f : MvPowerSeries (Fin 2) (ZMod 3)) :
    (f.subst Lmod).subst Linv = f := by
  have hc := congrFun (MvPowerSeries.subst_comp_subst hasSubst_Lmod hasSubst_Linv) f
  dsimp only [Function.comp_apply] at hc
  rw [hc, show (fun i => (Lmod i).subst Linv) = MvPowerSeries.X from funext Lmod_subst_Linv,
    subst_X_id_fin2]

lemma subst_Linv_Lmod (f : MvPowerSeries (Fin 2) (ZMod 3)) :
    (f.subst Linv).subst Lmod = f := by
  have hc := congrFun (MvPowerSeries.subst_comp_subst hasSubst_Linv hasSubst_Lmod) f
  dsimp only [Function.comp_apply] at hc
  rw [hc, show (fun i => (Linv i).subst Lmod) = MvPowerSeries.X from funext Linv_subst_Lmod,
    subst_X_id_fin2]

def homog (n : ℕ) (f : MvPowerSeries (Fin 2) (ZMod 3)) : MvPowerSeries (Fin 2) (ZMod 3) :=
  fun e => if mdeg e = n then MvPowerSeries.coeff e f else 0

lemma coeff_homog (n : ℕ) (f : MvPowerSeries (Fin 2) (ZMod 3)) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (homog n f) = if mdeg e = n then MvPowerSeries.coeff e f else 0 := rfl

lemma isHomog_mul {n m : ℕ} {A B : MvPowerSeries (Fin 2) (ZMod 3)}
    (hA : ∀ e, mdeg e ≠ n → MvPowerSeries.coeff e A = 0)
    (hB : ∀ e, mdeg e ≠ m → MvPowerSeries.coeff e B = 0)
    {e : Fin 2 →₀ ℕ} (he : mdeg e ≠ n + m) :
    MvPowerSeries.coeff e (A * B) = 0 := by
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hmdeg : mdeg p.1 + mdeg p.2 = mdeg e := by rw [← mdeg_add, hadd]
  by_cases h1 : mdeg p.1 = n
  · rw [hB p.2 (by omega), mul_zero]
  · rw [hA p.1 h1, zero_mul]

lemma isHomog_pow {A : MvPowerSeries (Fin 2) (ZMod 3)}
    (hA : ∀ e, mdeg e ≠ 1 → MvPowerSeries.coeff e A = 0) (r : ℕ)
    {e : Fin 2 →₀ ℕ} (he : mdeg e ≠ r) :
    MvPowerSeries.coeff e (A ^ r) = 0 := by
  induction r generalizing e with
  | zero =>
    rw [pow_zero]
    change MvPowerSeries.coeff e (MvPowerSeries.C (1 : ZMod 3)) = 0
    rw [MvPowerSeries.coeff_C, if_neg (fun h0 => he (by rw [h0]; simp [mdeg]))]
  | succ r ih =>
    rw [pow_succ]
    exact isHomog_mul (fun d hd => ih hd) hA he

lemma isHomog_linear_subst {u : Fin 2 → MvPowerSeries (Fin 2) (ZMod 3)}
    (hu : ∀ i e, mdeg e ≠ 1 → MvPowerSeries.coeff e (u i) = 0)
    {n : ℕ} {f : MvPowerSeries (Fin 2) (ZMod 3)}
    (hf : ∀ e, mdeg e ≠ n → MvPowerSeries.coeff e f = 0)
    {e : Fin 2 →₀ ℕ} (he : mdeg e ≠ n) :
    MvPowerSeries.coeff e (f.subst u) = 0 := by
  have hu0 : ∀ i, (u i).constantCoeff = 0 := fun i => by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff]
    exact hu i 0 (by simp [mdeg])
  have hsu : HasSubst u := hasSubst_of_constantCoeff_zero hu0
  rw [MvPowerSeries.coeff_subst hsu]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  by_cases hdn : mdeg d = n
  · have hprod : (d.prod fun j r => (u j) ^ r) = (u 0) ^ (d 0) * (u 1) ^ (d 1) := by
      rw [Finsupp.prod]
      have h1 := Finset.prod_subset (Finset.subset_univ d.support)
        (f := fun j : Fin 2 => (u j) ^ (d j))
        (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
      rw [h1, Fin.prod_univ_two]
    have hmdeg_d : d 0 + d 1 = n := by
      have : mdeg d = d 0 + d 1 := by simp [mdeg, Fin.sum_univ_two]
      omega
    rw [hprod, isHomog_mul (fun m hm => isHomog_pow (hu 0) (d 0) hm)
      (fun m hm => isHomog_pow (hu 1) (d 1) hm) (by omega), smul_zero]
  · rw [hf d hdn, zero_smul]

lemma Lmod_isHomog (i : Fin 2) (e : Fin 2 →₀ ℕ) (he : mdeg e ≠ 1) :
    MvPowerSeries.coeff e (Lmod i) = 0 := by
  have hX : ∀ j : Fin 2, MvPowerSeries.coeff e (MvPowerSeries.X (R := ZMod 3) j) = 0 := fun j => by
    rw [MvPowerSeries.coeff_X, if_neg]
    intro hEq; apply he; rw [hEq, mdeg_single]
  have h2X : ∀ j : Fin 2, MvPowerSeries.coeff e
      ((2 : MvPowerSeries (Fin 2) (ZMod 3)) * MvPowerSeries.X j) = 0 := fun j => by
    rw [two_eq_C_zmod3, MvPowerSeries.coeff_C_mul, hX j, mul_zero]
  fin_cases i
  · change MvPowerSeries.coeff e ((2 : MvPowerSeries (Fin 2) (ZMod 3)) * MvPowerSeries.X 0 +
      2 * MvPowerSeries.X 1) = 0
    rw [map_add, h2X 0, h2X 1, add_zero]
  · change MvPowerSeries.coeff e (MvPowerSeries.X 0 +
      (2 : MvPowerSeries (Fin 2) (ZMod 3)) * MvPowerSeries.X 1) = 0
    rw [map_add, hX 0, h2X 1, add_zero]

lemma Linv_isHomog (i : Fin 2) (e : Fin 2 →₀ ℕ) (he : mdeg e ≠ 1) :
    MvPowerSeries.coeff e (Linv i) = 0 := by
  have hX : ∀ j : Fin 2, MvPowerSeries.coeff e (MvPowerSeries.X (R := ZMod 3) j) = 0 := fun j => by
    rw [MvPowerSeries.coeff_X, if_neg]
    intro hEq; apply he; rw [hEq, mdeg_single]
  have h2X : ∀ j : Fin 2, MvPowerSeries.coeff e
      ((2 : MvPowerSeries (Fin 2) (ZMod 3)) * MvPowerSeries.X j) = 0 := fun j => by
    rw [two_eq_C_zmod3, MvPowerSeries.coeff_C_mul, hX j, mul_zero]
  fin_cases i
  · change MvPowerSeries.coeff e (MvPowerSeries.X 0 +
      (2 : MvPowerSeries (Fin 2) (ZMod 3)) * MvPowerSeries.X 1) = 0
    rw [map_add, hX 0, h2X 1, add_zero]
  · change MvPowerSeries.coeff e (MvPowerSeries.X 0 + MvPowerSeries.X 1) = 0
    rw [map_add, hX 0, hX 1, add_zero]

lemma Qmod_sub_Lmod_deg_le_one (i : Fin 2) (d : Fin 2 →₀ ℕ) (hd : mdeg d ≤ 1) :
    MvPowerSeries.coeff d (Qmod i - Lmod i) = 0 := by
  rw [map_sub]
  rcases Qmod_deg1 with ⟨h00, h01, h10, h11⟩
  have hL00 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1) (Lmod 0) = 2 := by
    change MvPowerSeries.coeff _ (MvPowerSeries.C (2 : ZMod 3) * MvPowerSeries.X 0 +
      MvPowerSeries.C (2 : ZMod 3) * MvPowerSeries.X 1) = 2
    rw [map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_X, MvPowerSeries.coeff_X, if_pos rfl,
      if_neg (by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this)]
    ring
  have hL01 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) (Lmod 0) = 2 := by
    change MvPowerSeries.coeff _ (MvPowerSeries.C (2 : ZMod 3) * MvPowerSeries.X 0 +
      MvPowerSeries.C (2 : ZMod 3) * MvPowerSeries.X 1) = 2
    rw [map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_X, MvPowerSeries.coeff_X,
      if_neg (by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this),
      if_pos rfl]
    ring
  have hL10 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1) (Lmod 1) = 1 := by
    change MvPowerSeries.coeff _ (MvPowerSeries.X 0 +
      MvPowerSeries.C (2 : ZMod 3) * MvPowerSeries.X 1) = 1
    rw [map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X,
      if_pos rfl,
      if_neg (by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this)]
    ring
  have hL11 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) (Lmod 1) = 2 := by
    change MvPowerSeries.coeff _ (MvPowerSeries.X 0 +
      MvPowerSeries.C (2 : ZMod 3) * MvPowerSeries.X 1) = 2
    rw [map_add, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X,
      if_neg (by intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this),
      if_pos rfl]
    ring
  by_cases hd0 : mdeg d = 0
  · have hz : d = 0 := mdeg_eq_zero_iff.1 hd0
    rw [hz, MvPowerSeries.coeff_zero_eq_constantCoeff,
      Qmod_constantCoeff i, Lmod_constantCoeff i, sub_self]
  · have hd1 : mdeg d = 1 := by omega
    rcases mdeg_eq_one_iff.1 hd1 with ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, hL00, hL01, hL10, hL11]

lemma subst_Qmod_eq_subst_Lmod_on_deg {n : ℕ} {f : MvPowerSeries (Fin 2) (ZMod 3)}
    (hf : ∀ d, mdeg d < n → MvPowerSeries.coeff d f = 0) :
    (∀ e, mdeg e < n → MvPowerSeries.coeff e (f.subst Qmod) = 0) ∧
    (∀ e, mdeg e = n → MvPowerSeries.coeff e (f.subst Qmod) =
      MvPowerSeries.coeff e ((homog n f).subst Lmod)) := by
  have hlt : ∀ e, mdeg e < n → MvPowerSeries.coeff e (f.subst Qmod) = 0 := by
    intro e he
    rw [MvPowerSeries.coeff_subst hasSubst_Qmod]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    by_cases hdn : mdeg d < n
    · rw [hf d hdn, zero_smul]
    · rw [coeff_prod_fin2_eq_zero_of_mdeg_lt Qmod Qmod_constantCoeff d (by omega), smul_zero]
  refine ⟨hlt, fun e he => ?_⟩
  rw [MvPowerSeries.coeff_subst hasSubst_Qmod, MvPowerSeries.coeff_subst hasSubst_Lmod]
  let Sfin : Finset (Fin 2 →₀ ℕ) :=
    ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).image
      (fun p : ℕ × ℕ => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2)
  have hsuppQ : Function.support (fun d : Fin 2 →₀ ℕ =>
      MvPowerSeries.coeff d f • MvPowerSeries.coeff e (d.prod fun j r => (Qmod j) ^ r)) ⊆ (Sfin : Set _) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe]
    refine fin2_deg_finset_mem n d ?_
    by_contra hgt; push Not at hgt
    rw [coeff_prod_fin2_eq_zero_of_mdeg_lt Qmod Qmod_constantCoeff d (by omega), smul_zero] at hd
    exact hd rfl
  have hsuppL : Function.support (fun d : Fin 2 →₀ ℕ =>
      MvPowerSeries.coeff d (homog n f) • MvPowerSeries.coeff e (d.prod fun j r => (Lmod j) ^ r)) ⊆ (Sfin : Set _) := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe]
    refine fin2_deg_finset_mem n d ?_
    by_contra hgt; push Not at hgt
    rw [coeff_prod_fin2_eq_zero_of_mdeg_lt Lmod Lmod_constantCoeff d (by omega), smul_zero] at hd
    exact hd rfl
  rw [finsum_eq_sum_of_support_subset _ hsuppQ, finsum_eq_sum_of_support_subset _ hsuppL]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hdn : mdeg d = n
  · rw [coeff_homog, if_pos hdn]
    congr 1
    have hprodQ : (d.prod fun j r => (Qmod j) ^ r) = (Qmod 0) ^ (d 0) * (Qmod 1) ^ (d 1) := by
      rw [Finsupp.prod]
      have h1 := Finset.prod_subset (Finset.subset_univ d.support)
        (f := fun j : Fin 2 => (Qmod j) ^ (d j))
        (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
      rw [h1, Fin.prod_univ_two]
    have hprodL : (d.prod fun j r => (Lmod j) ^ r) = (Lmod 0) ^ (d 0) * (Lmod 1) ^ (d 1) := by
      rw [Finsupp.prod]
      have h1 := Finset.prod_subset (Finset.subset_univ d.support)
        (f := fun j : Fin 2 => (Lmod j) ^ (d j))
        (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
      rw [h1, Fin.prod_univ_two]
    rw [hprodQ, hprodL]
    have hmdeg_d : d 0 + d 1 = n := by
      have : mdeg d = d 0 + d 1 := by simp [mdeg, Fin.sum_univ_two]
      omega
    have hdiff : (Qmod 0) ^ (d 0) * (Qmod 1) ^ (d 1) - (Lmod 0) ^ (d 0) * (Lmod 1) ^ (d 1) =
        ((Qmod 0) ^ (d 0) - (Lmod 0) ^ (d 0)) * (Qmod 1) ^ (d 1) +
        (Lmod 0) ^ (d 0) * ((Qmod 1) ^ (d 1) - (Lmod 1) ^ (d 1)) := by ring
    have hsub0 : MvPowerSeries.coeff e
        ((Qmod 0) ^ (d 0) * (Qmod 1) ^ (d 1) - (Lmod 0) ^ (d 0) * (Lmod 1) ^ (d 1)) = 0 := by
      rw [hdiff, map_add]
      have hQeq : ∀ i : Fin 2, Qmod i = Lmod i + (Qmod i - Lmod i) := fun i => by ring
      have ht1 : MvPowerSeries.coeff e
          (((Qmod 0) ^ (d 0) - (Lmod 0) ^ (d 0)) * (Qmod 1) ^ (d 1)) = 0 :=
        coeff_mul_lt_order (k := d 0 + 1) (l := d 1)
          (fun m hm => by
            rw [hQeq 0]
            exact coeff_pow_sub_pow_eq_zero_of_order (Lmod_constantCoeff 0)
              (Qmod_sub_Lmod_deg_le_one 0) (d 0) (by omega))
          (fun m hm => coeff_pow_eq_zero_of_order (Qmod_constantCoeff 1) hm)
          (by omega)
      have ht2 : MvPowerSeries.coeff e
          ((Lmod 0) ^ (d 0) * ((Qmod 1) ^ (d 1) - (Lmod 1) ^ (d 1))) = 0 :=
        coeff_mul_lt_order (k := d 0) (l := d 1 + 1)
          (fun m hm => coeff_pow_eq_zero_of_order (Lmod_constantCoeff 0) hm)
          (fun m hm => by
            rw [hQeq 1]
            exact coeff_pow_sub_pow_eq_zero_of_order (Lmod_constantCoeff 1)
              (Qmod_sub_Lmod_deg_le_one 1) (d 1) (by omega))
          (by omega)
      rw [ht1, ht2, add_zero]
    rw [map_sub] at hsub0
    exact sub_eq_zero.1 hsub0
  · rw [coeff_homog, if_neg hdn, zero_smul]
    by_cases hlt' : mdeg d < n
    · rw [hf d hlt', zero_smul]
    · rw [coeff_prod_fin2_eq_zero_of_mdeg_lt Qmod Qmod_constantCoeff d (by omega), smul_zero]

lemma subst_Qmod_bijective :
    Function.Bijective (fun f : MvPowerSeries (Fin 2) (ZMod 3) => f.subst Qmod) := by
  constructor
  · intro f₁ f₂ hEq
    dsimp only at hEq
    have hdiff : (f₁ - f₂).subst Qmod = 0 := by
      rw [MvPowerSeries.subst_sub hasSubst_Qmod, hEq, sub_self]
    have hzero : ∀ n : ℕ, ∀ e : Fin 2 →₀ ℕ, mdeg e = n → MvPowerSeries.coeff e (f₁ - f₂) = 0 := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        have hlt : ∀ d, mdeg d < n → MvPowerSeries.coeff d (f₁ - f₂) = 0 :=
          fun d hd => ih (mdeg d) hd d rfl
        have hL0 : (homog n (f₁ - f₂)).subst Lmod = 0 := by
          ext e
          rw [map_zero]
          by_cases hen : mdeg e = n
          · rw [← (subst_Qmod_eq_subst_Lmod_on_deg hlt).2 e hen, hdiff, map_zero]
          · exact isHomog_linear_subst Lmod_isHomog
              (fun d hd => by rw [coeff_homog, if_neg hd]) hen
        have hhom0 : homog n (f₁ - f₂) = 0 := by
          rw [← subst_Lmod_Linv (homog n (f₁ - f₂)), hL0, subst_zero_eq hasSubst_Linv]
        intro e he
        have hc := congrArg (MvPowerSeries.coeff e) hhom0
        rw [coeff_homog, if_pos he, map_zero] at hc
        exact hc
    ext e
    exact sub_eq_zero.1 (by rw [← map_sub]; exact hzero (mdeg e) e rfl)
  · intro h
    let S : ℕ → MvPowerSeries (Fin 2) (ZMod 3) :=
      Nat.rec 0 (fun n s => s + (homog n (h - s.subst Qmod)).subst Linv)
    let p : ℕ → MvPowerSeries (Fin 2) (ZMod 3) :=
      fun n => (homog n (h - (S n).subst Qmod)).subst Linv
    have hS_succ : ∀ n, S (n + 1) = S n + p n := fun _ => rfl
    have hp_homog : ∀ n e, mdeg e ≠ n → MvPowerSeries.coeff e (p n) = 0 := fun n e he =>
      isHomog_linear_subst Linv_isHomog (fun d hd => by rw [coeff_homog, if_neg hd]) he
    have hr_vanish : ∀ n e, mdeg e < n → MvPowerSeries.coeff e (h - (S n).subst Qmod) = 0 := by
      intro n
      induction n with
      | zero => intro e he; omega
      | succ n ih =>
        intro e he
        rw [hS_succ, MvPowerSeries.subst_add hasSubst_Qmod]
        have hsplit : h - ((S n).subst Qmod + (p n).subst Qmod) =
            (h - (S n).subst Qmod) - (p n).subst Qmod := by ring
        rw [hsplit, map_sub]
        have hp_lt : ∀ d, mdeg d < n → MvPowerSeries.coeff d (p n) = 0 :=
          fun d hd => hp_homog n d (by omega)
        by_cases hlt : mdeg e < n
        · rw [ih e hlt, (subst_Qmod_eq_subst_Lmod_on_deg hp_lt).1 e hlt, sub_self]
        · have hen : mdeg e = n := by omega
          rw [(subst_Qmod_eq_subst_Lmod_on_deg hp_lt).2 e hen]
          have hhp : homog n (p n) = p n := by
            ext d
            rw [coeff_homog]
            split_ifs with hd
            · rfl
            · exact (hp_homog n d hd).symm
          rw [hhp]
          change MvPowerSeries.coeff e (h - (S n).subst Qmod) -
            MvPowerSeries.coeff e (((homog n (h - (S n).subst Qmod)).subst Linv).subst Lmod) = 0
          rw [subst_Linv_Lmod, coeff_homog, if_pos hen, sub_self]
    have hS_coeff : ∀ N e, mdeg e < N →
        MvPowerSeries.coeff e (S N) = MvPowerSeries.coeff e (p (mdeg e)) := by
      intro N
      induction N with
      | zero => intro e he; omega
      | succ N ih =>
        intro e he
        rw [hS_succ, map_add]
        by_cases hlt : mdeg e < N
        · rw [ih e hlt, hp_homog N e (by omega), add_zero]
        · have heN : mdeg e = N := by omega
          have hSN0 : ∀ k, mdeg e ≥ k → MvPowerSeries.coeff e (S k) = 0 := by
            intro k
            induction k with
            | zero => intro _; simp [S]
            | succ k ihk =>
              intro hk
              rw [hS_succ, map_add, ihk (by omega), hp_homog k e (by omega), add_zero]
          rw [hSN0 N (by omega), zero_add, heN]
    let f : MvPowerSeries (Fin 2) (ZMod 3) :=
      fun e => MvPowerSeries.coeff e (p (mdeg e))
    refine ⟨f, ?_⟩
    ext e
    let N := mdeg e + 1
    have hdiff_lt : ∀ d, mdeg d < N → MvPowerSeries.coeff d (f - S N) = 0 := by
      intro d hd
      rw [map_sub]
      change MvPowerSeries.coeff d (p (mdeg d)) - MvPowerSeries.coeff d (S N) = 0
      rw [hS_coeff N d hd, sub_self]
    have hsub0 : MvPowerSeries.coeff e ((f - S N).subst Qmod) = 0 :=
      (subst_Qmod_eq_subst_Lmod_on_deg hdiff_lt).1 e (by omega)
    rw [MvPowerSeries.subst_sub hasSubst_Qmod, map_sub] at hsub0
    have h1 : MvPowerSeries.coeff e (f.subst Qmod) = MvPowerSeries.coeff e ((S N).subst Qmod) :=
      sub_eq_zero.1 hsub0
    have h2 : MvPowerSeries.coeff e (h - (S N).subst Qmod) = 0 := hr_vanish N e (by omega)
    rw [map_sub] at h2
    rw [h1, (sub_eq_zero.1 h2).symm]

/-! ### Part 4: Bijectivity of `Ψ_bar` mod `3` -/

abbrev Idx81 := Fin 9 × Fin 9

def basisMon (R : Type*) [CommRing R] (ab : Idx81) : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.X (R := R) 0 ^ (ab.1 : ℕ) * MvPowerSeries.X (R := R) 1 ^ (ab.2 : ℕ)

lemma basisMon_eq_monomial (R : Type*) [CommRing R] (ab : Idx81) :
    basisMon R ab = MvPowerSeries.monomial
      (Finsupp.single (0 : Fin 2) (ab.1 : ℕ) + Finsupp.single 1 (ab.2 : ℕ)) (1 : R) := by
  unfold basisMon
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]

def Theta (h : Idx81 → MvPowerSeries (Fin 2) (ZMod 3)) : MvPowerSeries (Fin 2) (ZMod 3) :=
  ∑ ab : Idx81, (h ab).subst (pow9Arg (R := ZMod 3)) * basisMon (ZMod 3) ab

lemma coeff_subst_pow9 (g : MvPowerSeries (Fin 2) (ZMod 3)) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (g.subst (pow9Arg (R := ZMod 3))) =
      if 9 ∣ e 0 ∧ 9 ∣ e 1 then
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (e 0 / 9) + Finsupp.single 1 (e 1 / 9)) g
      else 0 := by
  have hs : HasSubst (pow9Arg (R := ZMod 3)) :=
    hasSubst_of_constantCoeff_zero pow9Arg_constantCoeff
  rw [MvPowerSeries.coeff_subst hs]
  have hprod : ∀ d : Fin 2 →₀ ℕ,
      (d.prod fun j r => (pow9Arg (R := ZMod 3) j) ^ r) =
      MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) (9 * d 0) + Finsupp.single 1 (9 * d 1)) (1 : ZMod 3) := by
    intro d
    rw [Finsupp.prod]
    have h1 := Finset.prod_subset (Finset.subset_univ d.support)
      (f := fun j : Fin 2 => (pow9Arg (R := ZMod 3) j) ^ (d j))
      (fun j _ hj => by rw [Finsupp.notMem_support_iff.1 hj, pow_zero])
    rw [h1, Fin.prod_univ_two]
    change ((MvPowerSeries.X (R := ZMod 3) 0) ^ 9) ^ (d 0) *
        ((MvPowerSeries.X (R := ZMod 3) 1) ^ 9) ^ (d 1) = _
    rw [← pow_mul, ← pow_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
      MvPowerSeries.monomial_mul_monomial, mul_one]
  by_cases hdiv : 9 ∣ e 0 ∧ 9 ∣ e 1
  · rw [if_pos hdiv]
    let d0 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (e 0 / 9) + Finsupp.single 1 (e 1 / 9)
    rw [finsum_eq_single _ d0]
    · rw [hprod d0, MvPowerSeries.coeff_monomial, if_pos, smul_eq_mul, mul_one]
      refine Finsupp.ext fun j => ?_
      fin_cases j
      · simp [d0, Nat.mul_div_cancel' hdiv.1]
      · simp [d0, Nat.mul_div_cancel' hdiv.2]
    · intro d hd
      rw [hprod d, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
      intro hEq
      apply hd
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hEq
      simp at h0 h1
      refine Finsupp.ext fun j => ?_
      fin_cases j
      · simp [d0]; omega
      · simp [d0]; omega
  · rw [if_neg hdiv]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    rw [hprod d, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
    intro hEq
    apply hdiv
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hEq
    simp at h0 h1
    exact ⟨⟨d 0, h0⟩, ⟨d 1, h1⟩⟩

lemma coeff_mul_basisMon_pow9 (g : MvPowerSeries (Fin 2) (ZMod 3)) (ab : Idx81) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (g.subst (pow9Arg (R := ZMod 3)) * basisMon (ZMod 3) ab) =
      if e 0 % 9 = (ab.1 : ℕ) ∧ e 1 % 9 = (ab.2 : ℕ) then
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (e 0 / 9) + Finsupp.single 1 (e 1 / 9)) g
      else 0 := by
  rw [basisMon_eq_monomial, MvPowerSeries.coeff_mul]
  let m0 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (ab.1 : ℕ) + Finsupp.single 1 (ab.2 : ℕ)
  by_cases hrem : e 0 % 9 = (ab.1 : ℕ) ∧ e 1 % 9 = (ab.2 : ℕ)
  · rw [if_pos hrem]
    let p0 : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) :=
      (Finsupp.single (0 : Fin 2) (9 * (e 0 / 9)) + Finsupp.single 1 (9 * (e 1 / 9)), m0)
    have hp0 : p0 ∈ Finset.HasAntidiagonal.antidiagonal e := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      refine Finsupp.ext fun j => ?_
      fin_cases j
      · simp [p0, m0, ← hrem.1, Nat.div_add_mod]
      · simp [p0, m0, ← hrem.2, Nat.div_add_mod]
    rw [Finset.sum_eq_single p0]
    · rw [MvPowerSeries.coeff_monomial, if_pos rfl, mul_one, coeff_subst_pow9]
      have h0 : p0.1 0 = 9 * (e 0 / 9) := by simp [p0]
      have h1 : p0.1 1 = 9 * (e 1 / 9) := by simp [p0]
      rw [h0, h1, if_pos ⟨dvd_mul_right 9 _, dvd_mul_right 9 _⟩,
        Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    · intro p hp hne
      rw [MvPowerSeries.coeff_monomial]
      split_ifs with h2
      · exfalso; apply hne
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hadd
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hadd
        simp [h2] at h0 h1
        refine Prod.ext (Finsupp.ext fun j => ?_) h2
        fin_cases j
        · simp [p0]; omega
        · simp [p0]; omega
      · rw [mul_zero]
    · intro hnot; exact absurd hp0 hnot
  · rw [if_neg hrem]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [MvPowerSeries.coeff_monomial]
    split_ifs with h2
    · rw [mul_one, coeff_subst_pow9, if_neg]
      rintro ⟨hd0, hd1⟩
      apply hrem
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hadd
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hadd
      simp [h2] at h0 h1
      rcases hd0 with ⟨q0, hq0⟩
      rcases hd1 with ⟨q1, hq1⟩
      have hab1 : (ab.1 : ℕ) < 9 := ab.1.2
      have hab2 : (ab.2 : ℕ) < 9 := ab.2.2
      constructor <;> omega
    · rw [mul_zero]

lemma coeff_Theta (h : Idx81 → MvPowerSeries (Fin 2) (ZMod 3)) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (Theta h) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (e 0 / 9) + Finsupp.single 1 (e 1 / 9))
        (h (⟨e 0 % 9, Nat.mod_lt _ (by decide)⟩, ⟨e 1 % 9, Nat.mod_lt _ (by decide)⟩)) := by
  unfold Theta
  rw [map_sum]
  let ab0 : Idx81 := (⟨e 0 % 9, Nat.mod_lt _ (by decide)⟩, ⟨e 1 % 9, Nat.mod_lt _ (by decide)⟩)
  rw [Finset.sum_eq_single ab0]
  · rw [coeff_mul_basisMon_pow9, if_pos ⟨rfl, rfl⟩]
  · intro ab _ hne
    rw [coeff_mul_basisMon_pow9, if_neg]
    rintro ⟨h1, h2⟩
    apply hne
    exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
  · intro hnot; exact absurd (Finset.mem_univ ab0) hnot

lemma Theta_bijective : Function.Bijective Theta := by
  let inv : MvPowerSeries (Fin 2) (ZMod 3) → (Idx81 → MvPowerSeries (Fin 2) (ZMod 3)) :=
    fun f ab d =>
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (9 * d 0 + (ab.1 : ℕ)) +
        Finsupp.single 1 (9 * d 1 + (ab.2 : ℕ))) f
  refine Function.bijective_iff_has_inverse.2 ⟨inv, ?_, ?_⟩
  · intro h
    funext ab
    ext d
    dsimp only [inv]
    let m0 : Fin 2 →₀ ℕ :=
      Finsupp.single (0 : Fin 2) (9 * d 0 + (ab.1 : ℕ)) + Finsupp.single 1 (9 * d 1 + (ab.2 : ℕ))
    change MvPowerSeries.coeff m0 (Theta h) = MvPowerSeries.coeff d (h ab)
    rw [coeff_Theta]
    have hab1 : (ab.1 : ℕ) < 9 := ab.1.2
    have hab2 : (ab.2 : ℕ) < 9 := ab.2.2
    have h0 : m0 0 = 9 * d 0 + (ab.1 : ℕ) := by simp [m0]
    have h1 : m0 1 = 9 * d 1 + (ab.2 : ℕ) := by simp [m0]
    have hab_eq : (⟨(9 * d 0 + (ab.1 : ℕ)) % 9, Nat.mod_lt _ (by decide)⟩,
        ⟨(9 * d 1 + (ab.2 : ℕ)) % 9, Nat.mod_lt _ (by decide)⟩) = ab :=
      Prod.ext (Fin.ext (by change (9 * d 0 + (ab.1 : ℕ)) % 9 = (ab.1 : ℕ); omega))
        (Fin.ext (by change (9 * d 1 + (ab.2 : ℕ)) % 9 = (ab.2 : ℕ); omega))
    have hd_eq : Finsupp.single (0 : Fin 2) ((9 * d 0 + (ab.1 : ℕ)) / 9) +
        Finsupp.single 1 ((9 * d 1 + (ab.2 : ℕ)) / 9) = d := by
      refine Finsupp.ext fun j => ?_
      fin_cases j <;> simp <;> omega
    simp only [h0, h1, hab_eq, hd_eq]
  · intro f
    ext e
    rw [coeff_Theta]
    let d0 : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (e 0 / 9) + Finsupp.single 1 (e 1 / 9)
    change MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) (9 * d0 0 + (e 0 % 9)) +
      Finsupp.single 1 (9 * d0 1 + (e 1 % 9))) f = MvPowerSeries.coeff e f
    refine congrArg (fun m => MvPowerSeries.coeff m f) ?_
    refine Finsupp.ext fun j => ?_
    fin_cases j <;> simp [d0, Nat.div_add_mod]

def PsiBar (g : Idx81 → MvPowerSeries (Fin 2) (ZMod 3)) : MvPowerSeries (Fin 2) (ZMod 3) :=
  ∑ ab : Idx81, (g ab).subst Pbar * basisMon (ZMod 3) ab

lemma PsiBar_eq_Theta_comp :
    PsiBar = fun g => Theta (fun ab => (g ab).subst Qmod) := by
  funext g
  unfold PsiBar Theta
  refine Finset.sum_congr rfl fun ab _ => ?_
  congr 1
  have hsP : HasSubst (pow9Arg (R := ZMod 3)) :=
    hasSubst_of_constantCoeff_zero pow9Arg_constantCoeff
  have hc := congrFun (MvPowerSeries.subst_comp_subst hasSubst_Qmod hsP) (g ab)
  dsimp only [Function.comp_apply] at hc
  rw [hc]
  congr 1
  funext i
  exact Pbar_eq_Qmod_subst_pow9 i

lemma PsiBar_bijective : Function.Bijective PsiBar := by
  rw [PsiBar_eq_Theta_comp]
  have hQ_pi : Function.Bijective
      (fun g : Idx81 → MvPowerSeries (Fin 2) (ZMod 3) => fun ab => (g ab).subst Qmod) := by
    constructor
    · intro g₁ g₂ hEq
      funext ab
      exact subst_Qmod_bijective.1 (congrFun hEq ab)
    · intro h
      choose g hg using fun ab => subst_Qmod_bijective.2 (h ab)
      exact ⟨g, funext hg⟩
  exact Theta_bijective.comp hQ_pi

/-! ### Part 5: Lift bijectivity from `ZMod 3` to `ℤ_[3]` and build the `Fin (3 ^ 4)` basis -/

lemma eq_zero_of_forall_three_pow_dvd {a : ℤ_[3]}
    (h : ∀ k : ℕ, (3 : ℤ_[3]) ^ k ∣ a) : a = 0 := by
  have hnorm_le : ∀ k : ℕ, ‖a‖ ≤ ((3 : ℝ)⁻¹) ^ k := by
    intro k
    rcases h k with ⟨b, rfl⟩
    rw [norm_mul, norm_pow]
    have h3 : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by
      have hp := PadicInt.norm_p (p := 3)
      simpa using hp
    calc ‖(3 : ℤ_[3])‖ ^ k * ‖b‖ ≤ ((3 : ℝ)⁻¹) ^ k * 1 := by
          rw [h3]
          exact mul_le_mul_of_nonneg_left (PadicInt.norm_le_one b) (by positivity)
      _ = ((3 : ℝ)⁻¹) ^ k := mul_one _
  have h0 : ‖a‖ ≤ 0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 : ℝ)⁻¹ < 1))
      (Filter.Eventually.of_forall hnorm_le)
  exact norm_le_zero_iff.1 h0

lemma summable_three_pow_mul (c : ℕ → ℤ_[3]) :
    Summable fun n : ℕ => (3 : ℤ_[3]) ^ n * c n := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((3 : ℝ)⁻¹) ^ n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun n => ?_
  rw [norm_mul, norm_pow]
  have h3 : ‖(3 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by
    have hp := PadicInt.norm_p (p := 3)
    simpa using hp
  calc ‖(3 : ℤ_[3])‖ ^ n * ‖c n‖ ≤ ((3 : ℝ)⁻¹) ^ n * 1 := by
        rw [h3]
        exact mul_le_mul_of_nonneg_left (PadicInt.norm_le_one (c n)) (by positivity)
    _ = ((3 : ℝ)⁻¹) ^ n := mul_one _

def Psi (g : Idx81 → Series ℤ_[3] 2) : Series ℤ_[3] 2 :=
  ∑ ab : Idx81, (g ab).subst P3 * basisMon ℤ_[3] ab

lemma hasSubst_P3 : HasSubst P3 :=
  hasSubst_of_constantCoeff_zero (F_multiple_constantCoeff 3)

lemma Psi_add (g₁ g₂ : Idx81 → Series ℤ_[3] 2) :
    Psi (g₁ + g₂) = Psi g₁ + Psi g₂ := by
  unfold Psi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ab _ => ?_
  change (g₁ ab + g₂ ab).subst P3 * basisMon ℤ_[3] ab = _
  rw [MvPowerSeries.subst_add hasSubst_P3, add_mul]

lemma Psi_sub (g₁ g₂ : Idx81 → Series ℤ_[3] 2) :
    Psi (g₁ - g₂) = Psi g₁ - Psi g₂ := by
  unfold Psi
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ab _ => ?_
  change (g₁ ab - g₂ ab).subst P3 * basisMon ℤ_[3] ab = _
  rw [MvPowerSeries.subst_sub hasSubst_P3, sub_mul]

lemma Psi_smul_series (r : Series ℤ_[3] 2) (g : Idx81 → Series ℤ_[3] 2) :
    Psi (fun ab => r * g ab) = r.subst P3 * Psi g := by
  unfold Psi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [MvPowerSeries.subst_mul hasSubst_P3, mul_assoc]

lemma Psi_smul_C (c : ℤ_[3]) (g : Idx81 → Series ℤ_[3] 2) :
    Psi (fun ab => MvPowerSeries.C c * g ab) = MvPowerSeries.C c * Psi g := by
  rw [Psi_smul_series, MvPowerSeries.subst_C]

lemma Psi_sum {ι : Type*} (s : Finset ι) (g : ι → Idx81 → Series ℤ_[3] 2) :
    Psi (fun ab => ∑ i ∈ s, g i ab) = ∑ i ∈ s, Psi (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold Psi
    refine Finset.sum_eq_zero fun ab _ => ?_
    rw [subst_zero_eq hasSubst_P3, zero_mul]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfun : (fun ab => g i ab + ∑ j ∈ s, g j ab) = (g i) + (fun ab => ∑ j ∈ s, g j ab) := rfl
    rw [hfun, Psi_add, ih]

lemma toZModSeries_Psi (g : Idx81 → Series ℤ_[3] 2) :
    toZModSeries (Psi g) = PsiBar (fun ab => toZModSeries (g ab)) := by
  unfold Psi PsiBar
  rw [map_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [map_mul, toZModSeries, map_subst_fin2 PadicInt.toZMod (g ab) P3 (F_multiple_constantCoeff 3)]
  congr 1
  unfold basisMon
  rw [map_mul, map_pow, map_pow, MvPowerSeries.map_X, MvPowerSeries.map_X]

lemma Psi_injective : Function.Injective Psi := by
  intro g₁ g₂ hEq
  have hdiff : Psi (g₁ - g₂) = 0 := by rw [Psi_sub, hEq, sub_self]
  have hdvd : ∀ k : ℕ, ∀ ab m, (3 : ℤ_[3]) ^ k ∣ MvPowerSeries.coeff m ((g₁ - g₂) ab) := by
    intro k
    induction k with
    | zero => intro ab m; rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      let h : Idx81 → Series ℤ_[3] 2 := fun ab m => Classical.choose (ih ab m)
      have hEq_g : g₁ - g₂ = fun ab => MvPowerSeries.C ((3 : ℤ_[3]) ^ k) * h ab := by
        funext ab; ext m
        rw [MvPowerSeries.coeff_C_mul]
        exact Classical.choose_spec (ih ab m)
      have hPsi_h : Psi h = 0 := by
        have hmul : MvPowerSeries.C ((3 : ℤ_[3]) ^ k) * Psi h = 0 := by
          rw [← Psi_smul_C, ← hEq_g, hdiff]
        have h3ne : (3 : ℤ_[3]) ^ k ≠ 0 := pow_ne_zero k (by
          intro h0
          have hp := PadicInt.norm_p (p := 3)
          rw [show ((3 : ℕ) : ℤ_[3]) = 3 by norm_num, h0, norm_zero] at hp
          norm_num at hp)
        ext m
        have hm := congrArg (MvPowerSeries.coeff m) hmul
        rw [MvPowerSeries.coeff_C_mul, map_zero] at hm
        exact (mul_eq_zero.1 hm).resolve_left h3ne
      have hbar : PsiBar (fun ab => toZModSeries (h ab)) = 0 := by
        rw [← toZModSeries_Psi, hPsi_h, map_zero]
      have hbar0 : (fun ab => toZModSeries (h ab)) = 0 := by
        apply PsiBar_bijective.1
        rw [hbar]
        unfold PsiBar
        symm
        refine Finset.sum_eq_zero fun ab _ => ?_
        have hs : HasSubst Pbar := hasSubst_of_constantCoeff_zero fun i => by
          rw [Pbar, P3, toZModSeries, MvPowerSeries.constantCoeff_map,
            F_multiple_constantCoeff 3 i, map_zero]
        change (0 : MvPowerSeries (Fin 2) (ZMod 3)).subst Pbar * basisMon (ZMod 3) ab = 0
        rw [subst_zero_eq hs, zero_mul]
      intro ab m
      have hto0 : PadicInt.toZMod (MvPowerSeries.coeff m (h ab)) = 0 := by
        have := congrArg (fun fn => MvPowerSeries.coeff m (fn ab)) hbar0
        simpa [toZModSeries] using this
      rcases (Z3i.three_dvd_iff_toZMod (MvPowerSeries.coeff m (h ab))).2 hto0 with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hcm := congrArg (fun fn => MvPowerSeries.coeff m (fn ab)) hEq_g
      rw [MvPowerSeries.coeff_C_mul, hq] at hcm
      rw [hcm, pow_succ]; ring
  funext ab; ext m
  exact sub_eq_zero.1 (eq_zero_of_forall_three_pow_dvd fun k => hdvd k ab m)

lemma lift_step (r : Series ℤ_[3] 2) :
    ∃ (g : Idx81 → Series ℤ_[3] 2) (r' : Series ℤ_[3] 2),
      r = Psi g + MvPowerSeries.C (3 : ℤ_[3]) * r' := by
  rcases PsiBar_bijective.2 (toZModSeries r) with ⟨gbar, hgbar⟩
  let g : Idx81 → Series ℤ_[3] 2 := fun ab m =>
    (((MvPowerSeries.coeff m (gbar ab)).val : ℕ) : ℤ_[3])
  have hg_mod : ∀ ab, toZModSeries (g ab) = gbar ab := by
    intro ab; ext m
    rw [toZModSeries, MvPowerSeries.coeff_map]
    change PadicInt.toZMod (((MvPowerSeries.coeff m (gbar ab)).val : ℕ) : ℤ_[3]) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hdiff_mod : toZModSeries (r - Psi g) = 0 := by
    rw [map_sub, toZModSeries_Psi, show (fun ab => toZModSeries (g ab)) = gbar from funext hg_mod,
      hgbar, sub_self]
  have h3dvd : ∀ m, (3 : ℤ_[3]) ∣ MvPowerSeries.coeff m (r - Psi g) := fun m => by
    apply (Z3i.three_dvd_iff_toZMod _).2
    have := congrArg (MvPowerSeries.coeff m) hdiff_mod
    simpa [toZModSeries] using this
  let r' : Series ℤ_[3] 2 := fun m => Classical.choose (h3dvd m)
  refine ⟨g, r', ?_⟩
  ext m
  have hspec : MvPowerSeries.coeff m r - MvPowerSeries.coeff m (Psi g) =
      3 * MvPowerSeries.coeff m r' := by
    calc MvPowerSeries.coeff m r - MvPowerSeries.coeff m (Psi g)
        = MvPowerSeries.coeff m (r - Psi g) := (map_sub _ _ _).symm
      _ = 3 * MvPowerSeries.coeff m r' := Classical.choose_spec (h3dvd m)
  rw [map_add, MvPowerSeries.coeff_C_mul, ← hspec]
  ring

lemma Psi_surjective : Function.Surjective Psi := by
  intro f
  let nextStep : Series ℤ_[3] 2 → (Idx81 → Series ℤ_[3] 2) × Series ℤ_[3] 2 :=
    fun r => (Classical.choose (lift_step r), Classical.choose (Classical.choose_spec (lift_step r)))
  have hnext : ∀ r, r = Psi (nextStep r).1 + MvPowerSeries.C (3 : ℤ_[3]) * (nextStep r).2 :=
    fun r => Classical.choose_spec (Classical.choose_spec (lift_step r))
  let rem : ℕ → Series ℤ_[3] 2 := Nat.rec f (fun _ r => (nextStep r).2)
  let gseq : ℕ → Idx81 → Series ℤ_[3] 2 := fun n => (nextStep (rem n)).1
  have hrec : ∀ n, rem n = Psi (gseq n) + MvPowerSeries.C (3 : ℤ_[3]) * rem (n + 1) :=
    fun n => hnext (rem n)
  have htelescope : ∀ N : ℕ,
      f = (∑ n ∈ Finset.range N, MvPowerSeries.C ((3 : ℤ_[3]) ^ n) * Psi (gseq n)) +
          MvPowerSeries.C ((3 : ℤ_[3]) ^ N) * rem N := by
    intro N
    induction N with
    | zero => simp [rem]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc]
      calc f = (∑ n ∈ Finset.range N, MvPowerSeries.C ((3 : ℤ_[3]) ^ n) * Psi (gseq n)) +
              MvPowerSeries.C ((3 : ℤ_[3]) ^ N) * rem N := ih
        _ = (∑ n ∈ Finset.range N, MvPowerSeries.C ((3 : ℤ_[3]) ^ n) * Psi (gseq n)) +
              MvPowerSeries.C ((3 : ℤ_[3]) ^ N) *
                (Psi (gseq N) + MvPowerSeries.C (3 : ℤ_[3]) * rem (N + 1)) := by rw [← hrec N]
        _ = (∑ n ∈ Finset.range N, MvPowerSeries.C ((3 : ℤ_[3]) ^ n) * Psi (gseq n)) +
              (MvPowerSeries.C ((3 : ℤ_[3]) ^ N) * Psi (gseq N) +
                MvPowerSeries.C ((3 : ℤ_[3]) ^ (N + 1)) * rem (N + 1)) := by
              rw [mul_add, ← mul_assoc, ← map_mul, pow_succ]
  let G : Idx81 → Series ℤ_[3] 2 := fun ab m =>
    ∑' n : ℕ, (3 : ℤ_[3]) ^ n * MvPowerSeries.coeff m (gseq n ab)
  refine ⟨G, ?_⟩
  ext m
  apply sub_eq_zero.1
  rw [← map_sub]
  refine eq_zero_of_forall_three_pow_dvd fun N => ?_
  let tailN : Idx81 → Series ℤ_[3] 2 := fun ab m' =>
    ∑' k : ℕ, (3 : ℤ_[3]) ^ k * MvPowerSeries.coeff m' (gseq (k + N) ab)
  have hG_split : G = (fun ab => ∑ n ∈ Finset.range N, MvPowerSeries.C ((3 : ℤ_[3]) ^ n) * gseq n ab) +
      (fun ab => MvPowerSeries.C ((3 : ℤ_[3]) ^ N) * tailN ab) := by
    funext ab; ext m'
    change (∑' n : ℕ, (3 : ℤ_[3]) ^ n * MvPowerSeries.coeff m' (gseq n ab)) =
      MvPowerSeries.coeff m' ((∑ n ∈ Finset.range N, MvPowerSeries.C ((3 : ℤ_[3]) ^ n) * gseq n ab) +
        MvPowerSeries.C ((3 : ℤ_[3]) ^ N) * tailN ab)
    rw [map_add, map_sum, MvPowerSeries.coeff_C_mul]
    have hsum_eq : (∑ n ∈ Finset.range N,
        MvPowerSeries.coeff m' (MvPowerSeries.C ((3 : ℤ_[3]) ^ n) * gseq n ab)) =
        ∑ n ∈ Finset.range N, (3 : ℤ_[3]) ^ n * MvPowerSeries.coeff m' (gseq n ab) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [MvPowerSeries.coeff_C_mul]
    rw [hsum_eq]
    have htsum : (3 : ℤ_[3]) ^ N * MvPowerSeries.coeff m' (tailN ab) =
        ∑' k : ℕ, (3 : ℤ_[3]) ^ (k + N) * MvPowerSeries.coeff m' (gseq (k + N) ab) := by
      change (3 : ℤ_[3]) ^ N * (∑' k : ℕ, (3 : ℤ_[3]) ^ k * MvPowerSeries.coeff m' (gseq (k + N) ab)) = _
      have hhs := ((summable_three_pow_mul fun k => MvPowerSeries.coeff m' (gseq (k + N) ab)).hasSum).mul_left
        ((3 : ℤ_[3]) ^ N)
      rw [← hhs.tsum_eq]
      congr 1; funext k
      rw [pow_add]; ring
    rw [htsum]
    exact ((summable_three_pow_mul fun n => MvPowerSeries.coeff m' (gseq n ab)).sum_add_tsum_nat_add N).symm
  have hPsi_split : Psi G =
      (∑ n ∈ Finset.range N, MvPowerSeries.C ((3 : ℤ_[3]) ^ n) * Psi (gseq n)) +
      MvPowerSeries.C ((3 : ℤ_[3]) ^ N) * Psi tailN := by
    conv_lhs => rw [hG_split]
    rw [Psi_add, Psi_sum, Psi_smul_C]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    exact Psi_smul_C ((3 : ℤ_[3]) ^ n) (gseq n)
  have hdiff_eq : Psi G - f = MvPowerSeries.C ((3 : ℤ_[3]) ^ N) * (Psi tailN - rem N) := by
    calc Psi G - f
        = ((∑ n ∈ Finset.range N, MvPowerSeries.C ((3 : ℤ_[3]) ^ n) * Psi (gseq n)) +
            MvPowerSeries.C ((3 : ℤ_[3]) ^ N) * Psi tailN) -
          ((∑ n ∈ Finset.range N, MvPowerSeries.C ((3 : ℤ_[3]) ^ n) * Psi (gseq n)) +
            MvPowerSeries.C ((3 : ℤ_[3]) ^ N) * rem N) := by
            conv_lhs => rw [hPsi_split, htelescope N]
      _ = MvPowerSeries.C ((3 : ℤ_[3]) ^ N) * (Psi tailN - rem N) := by ring
  rw [hdiff_eq, MvPowerSeries.coeff_C_mul]
  exact dvd_mul_right _ _

lemma basis_of_bijective_abstract {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : (Idx81 → R) →ₗ[R] M) (hf_bij : Function.Bijective f) :
    Nonempty (Module.Basis (Fin (3 ^ 4)) R M) := by
  let e : (Idx81 → R) ≃ₗ[R] M := LinearEquiv.ofBijective f hf_bij
  let b0 : Module.Basis Idx81 R M := (Pi.basisFun R Idx81).map e
  exact ⟨b0.reindex (finProdFinEquiv.trans (finCongr (by decide)))⟩

lemma basis_of_bijective_compHom {R : Type*} [CommRing R] (φ : R →+* R)
    (f : (Idx81 → R) → R)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ r x, f (fun i => r * x i) = φ r * f x)
    (hf_bij : Function.Bijective f) :
    @Nonempty (@Module.Basis (Fin (3 ^ 4)) R R _ _ (Module.compHom R φ)) := by
  let Ψ : @LinearMap R R _ _ (RingHom.id R) (Idx81 → R) R _ _
      (@Pi.Function.module Idx81 R R _ _ Semiring.toModule) (Module.compHom R φ) :=
    @LinearMap.mk R R _ _ (RingHom.id R) (Idx81 → R) R _ _
      (@Pi.Function.module Idx81 R R _ _ Semiring.toModule) (Module.compHom R φ)
      ⟨f, hf_add⟩ hf_smul
  exact @basis_of_bijective_abstract R R _ _ (Module.compHom R φ) Ψ hf_bij

theorem F_isPDivisible : IsPDivisible 3 F := by
  unfold IsPDivisible
  refine ⟨4, ?_⟩
  exact basis_of_bijective_compHom
    (MvPowerSeries.substAlgHom (R := ℤ_[3]) (hasSubst_of_constantCoeff_zero (F_multiple_constantCoeff 3))).toRingHom
    Psi Psi_add
    (fun r g => by
      change Psi (fun ab => r * g ab) =
        (MvPowerSeries.substAlgHom (R := ℤ_[3]) (hasSubst_of_constantCoeff_zero (F_multiple_constantCoeff 3)) r) * Psi g
      rw [MvPowerSeries.substAlgHom_apply, Psi_smul_series]
      rfl)
    ⟨Psi_injective, Psi_surjective⟩

end PDivisible

section Counterexample

/-! ### Part 1: Norms in `PadicComplex 3` and the two embeddings `Z3i →+* ℂ_[3]` -/

lemma norm_coefficientMap (a : ℤ_[3]) : ‖coefficientMap 3 a‖ = ‖a‖ := by
  unfold coefficientMap
  change ‖algebraMap ℚ_[3] (PadicComplex 3) (a : ℚ_[3])‖ = ‖a‖
  rw [norm_algebraMap' (PadicComplex 3), PadicInt.norm_def]

lemma norm_coefficientMap_le_one (a : ℤ_[3]) : ‖coefficientMap 3 a‖ ≤ 1 := by
  rw [norm_coefficientMap]
  exact PadicInt.norm_le_one a

lemma norm_three_C : ‖(3 : PadicComplex 3)‖ = (3 : ℝ)⁻¹ := by
  have h : (3 : PadicComplex 3) = coefficientMap 3 (3 : ℤ_[3]) := (map_ofNat (coefficientMap 3) 3).symm
  rw [h, norm_coefficientMap]
  have hp := PadicInt.norm_p (p := 3)
  simpa using hp

lemma norm_two_C : ‖(2 : PadicComplex 3)‖ = 1 := by
  have h2 : (2 : PadicComplex 3) = coefficientMap 3 (2 : ℤ_[3]) := (map_ofNat (coefficientMap 3) 2).symm
  have h1 : ‖(2 : ℤ_[3])‖ * ‖Z3i.inv2‖ = 1 := by
    rw [← norm_mul, Z3i.two_mul_inv2, norm_one]
  have hle1 : ‖(2 : ℤ_[3])‖ ≤ 1 := PadicInt.norm_le_one 2
  have hle2 : ‖Z3i.inv2‖ ≤ 1 := PadicInt.norm_le_one Z3i.inv2
  have hnn : 0 ≤ ‖(2 : ℤ_[3])‖ := norm_nonneg _
  rw [h2, norm_coefficientMap]
  nlinarith

lemma norm_add_le_max_C (a b : PadicComplex 3) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  have : IsUltrametricDist (PadicComplex 3) := PadicComplex.isUltrametricDist 3
  exact IsUltrametricDist.norm_add_le_max a b

lemma norm_add_eq_left_of_lt_C {a b : PadicComplex 3} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ := by
  apply le_antisymm
  · exact (norm_add_le_max_C a b).trans (max_le le_rfl h.le)
  · have h1 : ‖a‖ ≤ max ‖a + b‖ ‖b‖ := by
      have hsub : a = (a + b) + (-b) := by ring
      conv_lhs => rw [hsub]
      simpa only [norm_neg] using norm_add_le_max_C (a + b) (-b)
    rcases le_max_iff.1 h1 with hle | hle
    · exact hle
    · linarith

lemma exists_sqrt_neg_one_C : ∃ ι : PadicComplex 3, ι ^ 2 = -1 := by
  have : IsAlgClosed (PadicComplex 3) := PadicComplex.isAlgClosed 3
  let P : Polynomial (PadicComplex 3) := Polynomial.X ^ 2 + 1
  have hdeg : P.degree ≠ 0 := by
    have hX2 : (Polynomial.X ^ 2 : Polynomial (PadicComplex 3)).degree = 2 := by simp
    have h1 : (1 : Polynomial (PadicComplex 3)).degree = 0 := Polynomial.degree_one
    have hP : P.degree = 2 := by
      unfold P
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact hX2
      · rw [h1, hX2]; decide
    rw [hP]; decide
  rcases IsAlgClosed.exists_root P hdeg with ⟨ι, hι⟩
  refine ⟨ι, ?_⟩
  rw [Polynomial.IsRoot.def] at hι
  simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hι
  exact eq_neg_of_add_eq_zero_left hι

def iotaC : PadicComplex 3 := Classical.choose exists_sqrt_neg_one_C

lemma iotaC_sq : iotaC ^ 2 = -1 := Classical.choose_spec exists_sqrt_neg_one_C

lemma norm_iotaC : ‖iotaC‖ = 1 := by
  have hsq : ‖iotaC‖ ^ 2 = 1 := by
    rw [← norm_pow, iotaC_sq, norm_neg, norm_one]
  have hnn : 0 ≤ ‖iotaC‖ := norm_nonneg _
  nlinarith

lemma iotaC_ne_zero : iotaC ≠ 0 := by
  intro h
  have := norm_iotaC
  rw [h, norm_zero] at this
  norm_num at this

lemma two_C_ne_zero : (2 : PadicComplex 3) ≠ 0 := by
  intro h
  have := norm_two_C
  rw [h, norm_zero] at this
  norm_num at this

def psiPlus : Z3i →+* PadicComplex 3 where
  toFun x := coefficientMap 3 x.re + iotaC * coefficientMap 3 x.im
  map_one' := by simp
  map_mul' a b := by
    simp only [Z3i.mul_re, Z3i.mul_im, map_sub, map_add, map_mul]
    have hsq : iotaC * iotaC = -1 := by rw [← pow_two, iotaC_sq]
    calc coefficientMap 3 a.re * coefficientMap 3 b.re -
          coefficientMap 3 a.im * coefficientMap 3 b.im +
          iotaC * (coefficientMap 3 a.re * coefficientMap 3 b.im +
            coefficientMap 3 a.im * coefficientMap 3 b.re)
        = coefficientMap 3 a.re * coefficientMap 3 b.re +
          (iotaC * iotaC) * (coefficientMap 3 a.im * coefficientMap 3 b.im) +
          iotaC * (coefficientMap 3 a.re * coefficientMap 3 b.im +
            coefficientMap 3 a.im * coefficientMap 3 b.re) := by rw [hsq]; ring
      _ = (coefficientMap 3 a.re + iotaC * coefficientMap 3 a.im) *
          (coefficientMap 3 b.re + iotaC * coefficientMap 3 b.im) := by ring
  map_zero' := by simp
  map_add' a b := by simp only [Z3i.add_re, Z3i.add_im, map_add]; ring

def psiMinus : Z3i →+* PadicComplex 3 where
  toFun x := coefficientMap 3 x.re - iotaC * coefficientMap 3 x.im
  map_one' := by simp
  map_mul' a b := by
    simp only [Z3i.mul_re, Z3i.mul_im, map_sub, map_add, map_mul]
    have hsq : iotaC * iotaC = -1 := by rw [← pow_two, iotaC_sq]
    calc coefficientMap 3 a.re * coefficientMap 3 b.re -
          coefficientMap 3 a.im * coefficientMap 3 b.im -
          iotaC * (coefficientMap 3 a.re * coefficientMap 3 b.im +
            coefficientMap 3 a.im * coefficientMap 3 b.re)
        = coefficientMap 3 a.re * coefficientMap 3 b.re +
          (iotaC * iotaC) * (coefficientMap 3 a.im * coefficientMap 3 b.im) -
          iotaC * (coefficientMap 3 a.re * coefficientMap 3 b.im +
            coefficientMap 3 a.im * coefficientMap 3 b.re) := by rw [hsq]; ring
      _ = (coefficientMap 3 a.re - iotaC * coefficientMap 3 a.im) *
          (coefficientMap 3 b.re - iotaC * coefficientMap 3 b.im) := by ring
  map_zero' := by simp
  map_add' a b := by simp only [Z3i.add_re, Z3i.add_im, map_add]; ring

lemma norm_psiPlus_le_one (x : Z3i) : ‖psiPlus x‖ ≤ 1 := by
  change ‖coefficientMap 3 x.re + iotaC * coefficientMap 3 x.im‖ ≤ 1
  refine (norm_add_le_max_C _ _).trans (max_le (norm_coefficientMap_le_one _) ?_)
  rw [norm_mul, norm_iotaC, one_mul]
  exact norm_coefficientMap_le_one _

lemma norm_psiMinus_le_one (x : Z3i) : ‖psiMinus x‖ ≤ 1 := by
  change ‖coefficientMap 3 x.re - iotaC * coefficientMap 3 x.im‖ ≤ 1
  rw [sub_eq_add_neg]
  refine (norm_add_le_max_C _ _).trans (max_le (norm_coefficientMap_le_one _) ?_)
  rw [norm_neg, norm_mul, norm_iotaC, one_mul]
  exact norm_coefficientMap_le_one _

lemma psiPlus_I : psiPlus Z3i.I = iotaC := by
  change coefficientMap 3 0 + iotaC * coefficientMap 3 1 = iotaC
  simp

lemma psiMinus_I : psiMinus Z3i.I = -iotaC := by
  change coefficientMap 3 0 - iotaC * coefficientMap 3 1 = -iotaC
  simp

def piC : PadicComplex 3 := psiPlus Z3i.pi

lemma norm_piC : ‖piC‖ = (3 : ℝ)⁻¹ := by
  have hpi : piC = (3 : PadicComplex 3) * (1 + iotaC) := by
    unfold piC
    rw [Z3i.pi_eq_three_mul, map_mul, map_ofNat, map_add, map_one, psiPlus_I]
  have h1le : ‖(1 : PadicComplex 3) + iotaC‖ ≤ 1 := by
    refine (norm_add_le_max_C _ _).trans (max_le (by rw [norm_one]) (by rw [norm_iotaC]))
  have h2le : ‖(1 : PadicComplex 3) - iotaC‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (norm_add_le_max_C _ _).trans (max_le (by rw [norm_one]) (by rw [norm_neg, norm_iotaC]))
  have hprod : ‖(1 : PadicComplex 3) + iotaC‖ * ‖(1 : PadicComplex 3) - iotaC‖ = 1 := by
    rw [← norm_mul]
    have hmul : ((1 : PadicComplex 3) + iotaC) * (1 - iotaC) = 2 := by
      have : ((1 : PadicComplex 3) + iotaC) * (1 - iotaC) = 1 - iotaC ^ 2 := by ring
      rw [this, iotaC_sq]; ring
    rw [hmul, norm_two_C]
  have h1eq : ‖(1 : PadicComplex 3) + iotaC‖ = 1 := by
    have hnn : 0 ≤ ‖(1 : PadicComplex 3) + iotaC‖ := norm_nonneg _
    nlinarith
  rw [hpi, norm_mul, norm_three_C, h1eq, mul_one]

/-! ### Part 2: Sequence of torsion roots `z n ∈ PadicComplex 3` of `fC^[n]` -/

def fC (w : PadicComplex 3) : PadicComplex 3 := piC * w + w ^ 9

lemma exists_z1 : ∃ w : PadicComplex 3, w ^ 8 + piC = 0 := by
  have : IsAlgClosed (PadicComplex 3) := PadicComplex.isAlgClosed 3
  let P : Polynomial (PadicComplex 3) := Polynomial.X ^ 8 + Polynomial.C piC
  have hdeg : P.degree ≠ 0 := by
    have hX : (Polynomial.X ^ 8 : Polynomial (PadicComplex 3)).degree = 8 := by simp
    have hC : (Polynomial.C piC : Polynomial (PadicComplex 3)).degree ≤ 0 :=
      Polynomial.degree_C_le
    have hP : P.degree = 8 := by
      unfold P
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact hX
      · exact lt_of_le_of_lt hC (by rw [hX]; decide)
    rw [hP]; decide
  rcases IsAlgClosed.exists_root P hdeg with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  rw [Polynomial.IsRoot.def] at hw
  simpa [P] using hw

lemma exists_fC_preimage (c : PadicComplex 3) : ∃ w : PadicComplex 3, fC w = c := by
  have : IsAlgClosed (PadicComplex 3) := PadicComplex.isAlgClosed 3
  let P : Polynomial (PadicComplex 3) :=
    Polynomial.X ^ 9 + (Polynomial.C piC * Polynomial.X - Polynomial.C c)
  have hdeg : P.degree ≠ 0 := by
    have hX : (Polynomial.X ^ 9 : Polynomial (PadicComplex 3)).degree = 9 := by simp
    have htail : (Polynomial.C piC * Polynomial.X - Polynomial.C c : Polynomial (PadicComplex 3)).degree < 9 := by
      have h1 : (Polynomial.C piC * Polynomial.X : Polynomial (PadicComplex 3)).degree ≤ 1 := by
        calc (Polynomial.C piC * Polynomial.X).degree
            ≤ (Polynomial.C piC).degree + (Polynomial.X : Polynomial (PadicComplex 3)).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ = 1 := zero_add 1
      have h2 : (Polynomial.C c : Polynomial (PadicComplex 3)).degree ≤ 0 := Polynomial.degree_C_le
      have hsub : (Polynomial.C piC * Polynomial.X - Polynomial.C c).degree ≤ 1 :=
        le_trans (Polynomial.degree_sub_le _ _) (max_le h1 (h2.trans (by decide)))
      exact lt_of_le_of_lt hsub (by decide)
    have hP : P.degree = 9 := by
      unfold P
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact hX
      · rw [hX]; exact htail
    rw [hP]; decide
  rcases IsAlgClosed.exists_root P hdeg with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  rw [Polynomial.IsRoot.def] at hw
  simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hw
  unfold fC
  linear_combination hw

def zSeq : ℕ → PadicComplex 3
  | 0 => 0
  | 1 => Classical.choose exists_z1
  | n + 2 => Classical.choose (exists_fC_preimage (zSeq (n + 1)))

lemma zSeq_one_eq : zSeq 1 ^ 8 + piC = 0 := Classical.choose_spec exists_z1

lemma fC_zSeq_one : fC (zSeq 1) = 0 := by
  unfold fC
  calc piC * zSeq 1 + zSeq 1 ^ 9 = zSeq 1 * (zSeq 1 ^ 8 + piC) := by ring
    _ = zSeq 1 * 0 := by rw [zSeq_one_eq]
    _ = 0 := mul_zero _

lemma fC_zSeq_succ (n : ℕ) : fC (zSeq (n + 2)) = zSeq (n + 1) :=
  Classical.choose_spec (exists_fC_preimage (zSeq (n + 1)))

lemma fC_iter_zSeq (n : ℕ) : fC^[n] (zSeq n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simpa using fC_zSeq_one
    | succ m =>
      rw [Function.iterate_succ_apply, fC_zSeq_succ m]
      exact ih

lemma zSeq_norm_props (n : ℕ) :
    (3 : ℝ)⁻¹ ≤ ‖zSeq (n + 1)‖ ^ 8 ∧ ‖zSeq (n + 1)‖ < 1 ∧ ‖zSeq (n + 1)‖ < ‖zSeq (n + 2)‖ := by
  have hstep : ∀ c w : PadicComplex 3, fC w = c →
      (3 : ℝ)⁻¹ ≤ ‖c‖ ^ 8 → ‖c‖ < 1 →
      (3 : ℝ)⁻¹ ≤ ‖w‖ ^ 8 ∧ ‖w‖ < 1 ∧ ‖c‖ < ‖w‖ := by
    intro c w hfw hc_lo hc_lt
    have hlt1 : ‖w‖ < 1 := by
      by_contra hge
      push Not at hge
      have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) hge
      have hpow_ge : ‖w‖ ≤ ‖w‖ ^ 9 := by
        calc ‖w‖ = ‖w‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖w‖ ^ 9 := pow_le_pow_right₀ hge (by decide)
      have hpi_lt : ‖piC * w‖ < ‖w ^ 9‖ := by
        rw [norm_mul, norm_piC, norm_pow]
        nlinarith
      have hcnorm : ‖c‖ = ‖w ^ 9‖ := by
        rw [← hfw, fC, add_comm]
        exact norm_add_eq_left_of_lt_C hpi_lt
      rw [norm_pow] at hcnorm
      linarith
    have hgt3 : (3 : ℝ)⁻¹ < ‖w‖ ^ 8 := by
      by_contra hle
      push Not at hle
      have hle_pi : ‖w ^ 9‖ ≤ ‖piC * w‖ := by
        rw [norm_pow, norm_mul, norm_piC]
        calc ‖w‖ ^ 9 = ‖w‖ ^ 8 * ‖w‖ := by ring
          _ ≤ (3 : ℝ)⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg w)
      have hc_le : ‖c‖ ≤ (3 : ℝ)⁻¹ * ‖w‖ := by
        rw [← hfw, fC]
        refine (norm_add_le_max_C _ _).trans (max_le (by rw [norm_mul, norm_piC]) ?_)
        exact hle_pi.trans (by rw [norm_mul, norm_piC])
      have hc8 : ‖c‖ ^ 8 ≤ ((3 : ℝ)⁻¹ * ‖w‖) ^ 8 :=
        pow_le_pow_left₀ (norm_nonneg c) hc_le 8
      rw [mul_pow] at hc8
      have hbound : ((3 : ℝ)⁻¹) ^ 8 * ‖w‖ ^ 8 ≤ ((3 : ℝ)⁻¹) ^ 8 * (3 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have : (3 : ℝ)⁻¹ ≤ ((3 : ℝ)⁻¹) ^ 8 * (3 : ℝ)⁻¹ := le_trans hc_lo (le_trans hc8 hbound)
      norm_num at this
    have hw_pos : 0 < ‖w‖ := by
      by_contra h0
      have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg w)
      rw [hw0, zero_pow (by decide)] at hgt3
      norm_num at hgt3
    have hpi_lt : ‖piC * w‖ < ‖w ^ 9‖ := by
      rw [norm_mul, norm_piC, norm_pow]
      have : (3 : ℝ)⁻¹ * ‖w‖ < ‖w‖ ^ 8 * ‖w‖ := mul_lt_mul_of_pos_right hgt3 hw_pos
      linarith [show ‖w‖ ^ 9 = ‖w‖ ^ 8 * ‖w‖ by ring]
    have hcnorm : ‖c‖ = ‖w‖ ^ 9 := by
      rw [← hfw, fC, add_comm, ← norm_pow]
      exact norm_add_eq_left_of_lt_C hpi_lt
    have hc_lt_w : ‖c‖ < ‖w‖ := by
      rw [hcnorm]
      calc ‖w‖ ^ 9 < ‖w‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ hw_pos hlt1 (by decide)
        _ = ‖w‖ := pow_one _
    exact ⟨hgt3.le, hlt1, hc_lt_w⟩
  have hbase : (3 : ℝ)⁻¹ ≤ ‖zSeq 1‖ ^ 8 ∧ ‖zSeq 1‖ < 1 := by
    have h8 : ‖zSeq 1‖ ^ 8 = (3 : ℝ)⁻¹ := by
      rw [← norm_pow, eq_neg_of_add_eq_zero_left zSeq_one_eq, norm_neg, norm_piC]
    refine ⟨h8.ge, ?_⟩
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ ‖zSeq 1‖ ^ 8 := one_le_pow₀ hge
    linarith
  induction n with
  | zero =>
    have hnext := hstep (zSeq 1) (zSeq 2) (fC_zSeq_succ 0) hbase.1 hbase.2
    exact ⟨hbase.1, hbase.2, hnext.2.2⟩
  | succ n ih =>
    have hcur := hstep (zSeq (n + 1)) (zSeq (n + 2)) (fC_zSeq_succ n) ih.1 ih.2.1
    have hnext := hstep (zSeq (n + 2)) (zSeq (n + 3)) (fC_zSeq_succ (n + 1)) hcur.1 hcur.2.1
    exact ⟨hcur.1, hcur.2.1, hnext.2.2⟩

lemma norm_zSeq_strictMono : StrictMono (fun n : ℕ => ‖zSeq (n + 1)‖) :=
  strictMono_nat_of_lt_succ fun n => (zSeq_norm_props n).2.2

/-! ### Part 3: Convergent evaluation lemmas on `OpenPolydisc 3 2` -/

def eval1 (ψ : Z3i →+* PadicComplex 3) (g : MvPowerSeries (Fin 1) Z3i) (w : PadicComplex 3) :
    PadicComplex 3 :=
  ∑' k : ℕ, ψ (MvPowerSeries.coeff (Finsupp.single 0 k) g) * w ^ k

def eval2 (ψ : Z3i →+* PadicComplex 3) (φ : MvPowerSeries (Fin 2) Z3i)
    (x : Fin 2 → PadicComplex 3) : PadicComplex 3 :=
  ∑' m : Fin 2 →₀ ℕ, ψ (MvPowerSeries.coeff m φ) * m.prod (fun i r => x i ^ r)

lemma summable_eval1_norm (ψ : Z3i →+* PadicComplex 3) (hψ : ∀ c, ‖ψ c‖ ≤ 1)
    (g : MvPowerSeries (Fin 1) Z3i) {w : PadicComplex 3} (hw : ‖w‖ < 1) :
    Summable fun k : ℕ => ‖ψ (MvPowerSeries.coeff (Finsupp.single 0 k) g) * w ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg w) hw)
  rw [norm_mul, norm_pow]
  calc ‖ψ (MvPowerSeries.coeff (Finsupp.single 0 k) g)‖ * ‖w‖ ^ k
      ≤ 1 * ‖w‖ ^ k := mul_le_mul_of_nonneg_right (hψ _) (by positivity)
    _ = ‖w‖ ^ k := one_mul _

lemma summable_eval1 (ψ : Z3i →+* PadicComplex 3) (hψ : ∀ c, ‖ψ c‖ ≤ 1)
    (g : MvPowerSeries (Fin 1) Z3i) {w : PadicComplex 3} (hw : ‖w‖ < 1) :
    Summable fun k : ℕ => ψ (MvPowerSeries.coeff (Finsupp.single 0 k) g) * w ^ k :=
  (summable_eval1_norm ψ hψ g hw).of_norm

lemma summable_fin2_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : Fin 2 →₀ ℕ => r ^ m 0 * r ^ m 1 := by
  have hg : Summable fun k : ℕ => r ^ k := summable_geometric_of_lt_one hr0 hr1
  have htsum_ge : ∀ N : ℕ, ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
    intro N
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact hg.sum_le_tsum (Finset.range N) (fun k _ => pow_nonneg hr0 k)
  refine summable_of_sum_le (c := (1 - r)⁻¹ * (1 - r)⁻¹)
    (fun m => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)) fun s => ?_
  let N : ℕ := (s.sup fun m : Fin 2 →₀ ℕ => max (m 0) (m 1)) + 1
  let box : Finset (Fin 2 →₀ ℕ) :=
    ((Finset.range N) ×ˢ (Finset.range N)).image
      (fun p : ℕ × ℕ => Finsupp.single (0 : Fin 2) p.1 + Finsupp.single 1 p.2)
  have hsub : s ⊆ box := by
    intro m hm
    have hle : max (m 0) (m 1) ≤ s.sup (fun m : Fin 2 →₀ ℕ => max (m 0) (m 1)) :=
      Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => max (m 0) (m 1)) hm
    have h0 : m 0 < N := by have := le_trans (le_max_left _ _) hle; omega
    have h1 : m 1 < N := by have := le_trans (le_max_right _ _) hle; omega
    refine Finset.mem_image.2 ⟨(m 0, m 1), Finset.mem_product.2
      ⟨Finset.mem_range.2 h0, Finset.mem_range.2 h1⟩, ?_⟩
    refine Finsupp.ext fun j => ?_
    fin_cases j <;> simp
  have hle_box : ∑ m ∈ s, r ^ m 0 * r ^ m 1 ≤ ∑ m ∈ box, r ^ m 0 * r ^ m 1 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
      mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)
  have hbox_eq : ∑ m ∈ box, r ^ m 0 * r ^ m 1 =
      (∑ i ∈ Finset.range N, r ^ i) * (∑ j ∈ Finset.range N, r ^ j) := by
    unfold box
    rw [Finset.sum_image]
    · rw [Finset.sum_product, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp
    · intro p₁ _ p₂ _ hEq
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hEq
      simp at h0 h1
      exact Prod.ext h0 h1
  calc ∑ m ∈ s, r ^ m 0 * r ^ m 1
      ≤ (∑ i ∈ Finset.range N, r ^ i) * (∑ j ∈ Finset.range N, r ^ j) := by
        rw [← hbox_eq]; exact hle_box
    _ ≤ (1 - r)⁻¹ * (1 - r)⁻¹ :=
        mul_le_mul (htsum_ge N) (htsum_ge N)
          (Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _)
          (inv_nonneg.2 (by linarith))

lemma summable_fin2_bound (c : (Fin 2 →₀ ℕ) → PadicComplex 3) (hc : ∀ m, ‖c m‖ ≤ 1)
    {x : Fin 2 → PadicComplex 3} (hx : x ∈ OpenPolydisc 3 2) :
    Summable fun m : Fin 2 →₀ ℕ => ‖c m * m.prod (fun i r => x i ^ r)‖ := by
  let r : ℝ := max ‖x 0‖ ‖x 1‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg (x 0)) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (hx 0) (hx 1)
  have hprod_eq : ∀ m : Fin 2 →₀ ℕ, m.prod (fun i k => x i ^ k) = x 0 ^ m 0 * x 1 ^ m 1 := by
    intro m
    rw [Finsupp.prod]
    have h1 := Finset.prod_subset (Finset.subset_univ m.support)
      (f := fun i : Fin 2 => x i ^ m i)
      (fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, pow_zero])
    rw [h1, Fin.prod_univ_two]
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) (summable_fin2_real hr0 hr1)
  rw [hprod_eq m, norm_mul, norm_mul, norm_pow, norm_pow]
  have h0 : ‖x 0‖ ^ m 0 ≤ r ^ m 0 := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
  have h1 : ‖x 1‖ ^ m 1 ≤ r ^ m 1 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
  have h01 : ‖x 0‖ ^ m 0 * ‖x 1‖ ^ m 1 ≤ r ^ m 0 * r ^ m 1 :=
    mul_le_mul h0 h1 (pow_nonneg (norm_nonneg _) _) (pow_nonneg hr0 _)
  calc ‖c m‖ * (‖x 0‖ ^ m 0 * ‖x 1‖ ^ m 1)
      ≤ 1 * (r ^ m 0 * r ^ m 1) :=
        mul_le_mul (hc m) h01 (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)) zero_le_one
    _ = r ^ m 0 * r ^ m 1 := one_mul _

lemma summable_evaluate_norm {f : Series ℤ_[3] 2} {x : Fin 2 → PadicComplex 3}
    (hx : x ∈ OpenPolydisc 3 2) :
    Summable fun m : Fin 2 →₀ ℕ =>
      ‖coefficientMap 3 (MvPowerSeries.coeff m f) * m.prod (fun i r => x i ^ r)‖ :=
  summable_fin2_bound (fun m => coefficientMap 3 (MvPowerSeries.coeff m f))
    (fun _ => norm_coefficientMap_le_one _) hx

lemma summable_evaluate {f : Series ℤ_[3] 2} {x : Fin 2 → PadicComplex 3}
    (hx : x ∈ OpenPolydisc 3 2) :
    Summable fun m : Fin 2 →₀ ℕ =>
      coefficientMap 3 (MvPowerSeries.coeff m f) * m.prod (fun i r => x i ^ r) :=
  (summable_evaluate_norm hx).of_norm

lemma summable_eval2_norm (ψ : Z3i →+* PadicComplex 3) (hψ : ∀ c, ‖ψ c‖ ≤ 1)
    (φ : MvPowerSeries (Fin 2) Z3i) {x : Fin 2 → PadicComplex 3} (hx : x ∈ OpenPolydisc 3 2) :
    Summable fun m : Fin 2 →₀ ℕ => ‖ψ (MvPowerSeries.coeff m φ) * m.prod (fun i r => x i ^ r)‖ :=
  summable_fin2_bound (fun m => ψ (MvPowerSeries.coeff m φ)) (fun _ => hψ _) hx

lemma evaluate_cplx_plus (a b : Series ℤ_[3] 2) {x : Fin 2 → PadicComplex 3}
    (hx : x ∈ OpenPolydisc 3 2) :
    evaluate 3 a x + iotaC * evaluate 3 b x = eval2 psiPlus (cplxSeries a b) x := by
  unfold evaluate eval2
  have ha := (summable_evaluate (f := a) hx).hasSum
  have hb := ((summable_evaluate (f := b) hx).hasSum).mul_left iotaC
  have hsum := ha.add hb
  rw [← hsum.tsum_eq]
  congr 1; funext m
  rw [coeff_cplxSeries]
  change coefficientMap 3 (MvPowerSeries.coeff m a) * m.prod (fun i r => x i ^ r) +
      iotaC * (coefficientMap 3 (MvPowerSeries.coeff m b) * m.prod (fun i r => x i ^ r)) =
    (coefficientMap 3 (MvPowerSeries.coeff m a) + iotaC * coefficientMap 3 (MvPowerSeries.coeff m b)) *
      m.prod (fun i r => x i ^ r)
  ring

lemma evaluate_cplx_minus (a b : Series ℤ_[3] 2) {x : Fin 2 → PadicComplex 3}
    (hx : x ∈ OpenPolydisc 3 2) :
    evaluate 3 a x - iotaC * evaluate 3 b x = eval2 psiMinus (cplxSeries a b) x := by
  unfold evaluate eval2
  have ha := (summable_evaluate (f := a) hx).hasSum
  have hb := ((summable_evaluate (f := b) hx).hasSum).mul_left iotaC
  have hsum := ha.sub hb
  rw [← hsum.tsum_eq]
  congr 1; funext m
  rw [coeff_cplxSeries]
  change coefficientMap 3 (MvPowerSeries.coeff m a) * m.prod (fun i r => x i ^ r) -
      iotaC * (coefficientMap 3 (MvPowerSeries.coeff m b) * m.prod (fun i r => x i ^ r)) =
    (coefficientMap 3 (MvPowerSeries.coeff m a) - iotaC * coefficientMap 3 (MvPowerSeries.coeff m b)) *
      m.prod (fun i r => x i ^ r)
  ring

lemma coeff_Z0_pow (k : ℕ) (m : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff m (Z0 ^ k) =
      if m 0 + m 1 = k then (Nat.choose k (m 0) : Z3i) * Z3i.I ^ (m 1) else 0 := by
  unfold Z0
  rw [add_pow, map_sum]
  have hterm : ∀ j : ℕ,
      MvPowerSeries.coeff m (MvPowerSeries.X (R := Z3i) (0 : Fin 2) ^ j *
          (MvPowerSeries.C Z3i.I * MvPowerSeries.X 1) ^ (k - j) * (Nat.choose k j : MvPowerSeries (Fin 2) Z3i)) =
      if m = Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (k - j) then
        (Nat.choose k j : Z3i) * Z3i.I ^ (k - j)
      else 0 := by
    intro j
    rw [mul_pow, ← map_pow, show (Nat.choose k j : MvPowerSeries (Fin 2) Z3i) = MvPowerSeries.C (Nat.choose k j : Z3i) by simp,
      MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq]
    have hmul : MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) j) (1 : Z3i) *
        (MvPowerSeries.C (Z3i.I ^ (k - j)) * MvPowerSeries.monomial (Finsupp.single 1 (k - j)) 1) *
        MvPowerSeries.C (Nat.choose k j : Z3i) =
        MvPowerSeries.C ((Nat.choose k j : Z3i) * Z3i.I ^ (k - j)) *
        MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (k - j)) 1 := by
      calc MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) j) (1 : Z3i) *
            (MvPowerSeries.C (Z3i.I ^ (k - j)) * MvPowerSeries.monomial (Finsupp.single 1 (k - j)) 1) *
            MvPowerSeries.C (Nat.choose k j : Z3i)
          = MvPowerSeries.C ((Nat.choose k j : Z3i) * Z3i.I ^ (k - j)) *
            (MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) j) (1 : Z3i) *
              MvPowerSeries.monomial (Finsupp.single 1 (k - j)) 1) := by rw [map_mul]; ring
        _ = MvPowerSeries.C ((Nat.choose k j : Z3i) * Z3i.I ^ (k - j)) *
            MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (k - j)) 1 := by
            rw [MvPowerSeries.monomial_mul_monomial, mul_one]
    rw [hmul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
    split_ifs <;> simp
  by_cases hsum : m 0 + m 1 = k
  · rw [if_pos hsum]
    have hm0_mem : m 0 ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single (m 0)]
    · rw [hterm (m 0), if_pos, show k - m 0 = m 1 by omega]
      refine Finsupp.ext fun t => ?_
      fin_cases t <;> simp; omega
    · intro j _ hne
      rw [hterm j, if_neg]
      intro hEq; apply hne
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq
      simpa using this.symm
    · intro hnot; exact absurd hm0_mem hnot
  · rw [if_neg hsum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjle : j ≤ k := Finset.mem_range_succ_iff.1 hj
    rw [hterm j, if_neg]
    intro hEq; apply hsum
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hEq
    simp at h0 h1
    omega

lemma coeff_subst_Z0 (g : MvPowerSeries (Fin 1) Z3i) (m : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff m (g.subst ![Z0]) =
      MvPowerSeries.coeff (Finsupp.single 0 (m 0 + m 1)) g *
        ((Nat.choose (m 0 + m 1) (m 0) : Z3i) * Z3i.I ^ (m 1)) := by
  have hZ0 : HasSubst ![Z0] :=
    hasSubst_of_constantCoeff_zero fun j => by fin_cases j; exact Z0_constantCoeff
  rw [MvPowerSeries.coeff_subst hZ0]
  have hprod : ∀ e : Fin 1 →₀ ℕ, (e.prod fun t r => (![Z0] t) ^ r) = Z0 ^ (e 0) := by
    intro e
    rw [Finsupp.prod]
    have h1 := Finset.prod_subset (Finset.subset_univ e.support)
      (f := fun t : Fin 1 => (![Z0] t) ^ (e t))
      (fun t _ ht => by rw [Finsupp.notMem_support_iff.1 ht, pow_zero])
    rw [h1, Fin.prod_univ_one]; rfl
  rw [finsum_eq_single _ (Finsupp.single 0 (m 0 + m 1))]
  · rw [hprod, Finsupp.single_eq_same, coeff_Z0_pow, if_pos rfl, smul_eq_mul]
  · intro e he
    rw [hprod, coeff_Z0_pow, if_neg, smul_zero]
    intro hEq
    apply he
    refine Finsupp.ext fun t => ?_; fin_cases t
    change e 0 = (Finsupp.single (0 : Fin 1) (m 0 + m 1)) 0
    rw [Finsupp.single_eq_same]; exact hEq.symm

lemma eval2_subst_Z0 (ψ : Z3i →+* PadicComplex 3) (hψ : ∀ c, ‖ψ c‖ ≤ 1)
    (g : MvPowerSeries (Fin 1) Z3i) {x : Fin 2 → PadicComplex 3} (hx : x ∈ OpenPolydisc 3 2) :
    eval2 ψ (g.subst ![Z0]) x = eval1 ψ g (x 0 + ψ Z3i.I * x 1) := by
  unfold eval2 eval1
  let F : (Fin 2 →₀ ℕ) → PadicComplex 3 := fun m =>
    ψ (MvPowerSeries.coeff m (g.subst ![Z0])) * m.prod (fun i r => x i ^ r)
  let G : ℕ → PadicComplex 3 := fun k =>
    ψ (MvPowerSeries.coeff (Finsupp.single 0 k) g) * (x 0 + ψ Z3i.I * x 1) ^ k
  have hsummF : Summable F := (summable_eval2_norm ψ hψ (g.subst ![Z0]) hx).of_norm
  have hw_lt : ‖x 0 + ψ Z3i.I * x 1‖ < 1 := by
    have hle : ‖x 0 + ψ Z3i.I * x 1‖ ≤ max ‖x 0‖ ‖ψ Z3i.I * x 1‖ := norm_add_le_max_C _ _
    have h1 : ‖ψ Z3i.I * x 1‖ ≤ ‖x 1‖ := by
      rw [norm_mul]
      calc ‖ψ Z3i.I‖ * ‖x 1‖ ≤ 1 * ‖x 1‖ := mul_le_mul_of_nonneg_right (hψ _) (norm_nonneg _)
        _ = ‖x 1‖ := one_mul _
    exact lt_of_le_of_lt (hle.trans (max_le_max_left _ h1)) (max_lt (hx 0) (hx 1))
  have hsummG : Summable G := summable_eval1 ψ hψ g hw_lt
  let fiber : ℕ → Finset (Fin 2 →₀ ℕ) := fun k =>
    (Finset.range (k + 1)).image (fun j => Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (k - j))
  have hfiber_sum : ∀ k : ℕ, ∑ m ∈ fiber k, F m = G k := by
    intro k
    rw [Finset.sum_image]
    · simp only [G, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k := Finset.mem_range_succ_iff.1 hj
      let m : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (k - j)
      have hm0 : m 0 = j := by simp [m]
      have hm1 : m 1 = k - j := by simp [m]
      have hmsum : m 0 + m 1 = k := by omega
      have hprod_m : m.prod (fun i r => x i ^ r) = x 0 ^ j * x 1 ^ (k - j) := by
        rw [Finsupp.prod]
        have h1 := Finset.prod_subset (Finset.subset_univ m.support)
          (f := fun i : Fin 2 => x i ^ m i)
          (fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, pow_zero])
        rw [h1, Fin.prod_univ_two, hm0, hm1]
      change ψ (MvPowerSeries.coeff m (g.subst ![Z0])) * m.prod (fun i r => x i ^ r) = _
      rw [coeff_subst_Z0, hmsum, hm0, hm1, hprod_m, map_mul, map_mul, map_natCast, map_pow, mul_pow]
      ring
    · intro a _ b _ hEq
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq
      simpa using this
  let SN : ℕ → Finset (Fin 2 →₀ ℕ) := fun N => (Finset.range N).biUnion fiber
  have hSN_sum : ∀ N : ℕ, ∑ m ∈ SN N, F m = ∑ k ∈ Finset.range N, G k := by
    intro N
    unfold SN
    rw [Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun k _ => hfiber_sum k
    · intro k₁ _ k₂ _ hne
      change Disjoint (fiber k₁) (fiber k₂)
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      rcases Finset.mem_image.1 hm1 with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.1 hm2 with ⟨j₂, hj₂, hEq⟩
      have hj₁le : j₁ ≤ k₁ := Finset.mem_range_succ_iff.1 hj₁
      have hj₂le : j₂ ≤ k₂ := Finset.mem_range_succ_iff.1 hj₂
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hEq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hEq
      simp at h0 h1
      exact hne (by omega)
  have htendF : Filter.Tendsto (fun N : ℕ => ∑ m ∈ SN N, F m) Filter.atTop (nhds (∑' m, F m)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhs := Metric.tendsto_atTop.1 hsummF.hasSum ε hε
    rcases hhs with ⟨s₀, hs₀⟩
    refine ⟨(s₀.sup fun m => m 0 + m 1) + 1, fun N hN => hs₀ (SN N) ?_⟩
    intro m hm
    have hle : m 0 + m 1 ≤ s₀.sup (fun m : Fin 2 →₀ ℕ => m 0 + m 1) :=
      Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 + m 1) hm
    refine Finset.mem_biUnion.2 ⟨m 0 + m 1, Finset.mem_range.2 (by omega), ?_⟩
    refine Finset.mem_image.2 ⟨m 0, Finset.mem_range.2 (by omega), ?_⟩
    refine Finsupp.ext fun j => ?_
    fin_cases j <;> simp
  have htendG : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, G k) Filter.atTop (nhds (∑' k, G k)) :=
    hsummG.hasSum.tendsto_sum_nat
  simp_rw [hSN_sum] at htendF
  exact tendsto_nhds_unique htendF htendG

/-! ### Part 4: Polynomial `eval1` homomorphism and `eval1` of `A.subst ![B]` when `eval1 B w = 0` -/

lemma eval1_add (ψ : Z3i →+* PadicComplex 3) (hψ : ∀ c, ‖ψ c‖ ≤ 1)
    (A B : MvPowerSeries (Fin 1) Z3i) {w : PadicComplex 3} (hw : ‖w‖ < 1) :
    eval1 ψ (A + B) w = eval1 ψ A w + eval1 ψ B w := by
  unfold eval1
  have hA := summable_eval1 ψ hψ A hw
  have hB := summable_eval1 ψ hψ B hw
  rw [← hA.tsum_add hB]
  congr 1; funext k
  rw [map_add, map_add, add_mul]

lemma eval1_C_mul (ψ : Z3i →+* PadicComplex 3) (hψ : ∀ c, ‖ψ c‖ ≤ 1)
    (c : Z3i) (A : MvPowerSeries (Fin 1) Z3i) {w : PadicComplex 3} (hw : ‖w‖ < 1) :
    eval1 ψ (MvPowerSeries.C c * A) w = ψ c * eval1 ψ A w := by
  unfold eval1
  have hhs := ((summable_eval1 ψ hψ A hw).hasSum).mul_left (ψ c)
  rw [← hhs.tsum_eq]
  congr 1; funext k
  rw [MvPowerSeries.coeff_C_mul, map_mul, mul_assoc]

lemma eval1_X (ψ : Z3i →+* PadicComplex 3) (w : PadicComplex 3) :
    eval1 ψ (MvPowerSeries.X 0) w = w := by
  unfold eval1
  rw [tsum_eq_single 1]
  · rw [MvPowerSeries.coeff_X, if_pos rfl, map_one, one_mul, pow_one]
  · intro k hk
    rw [MvPowerSeries.coeff_X, if_neg, map_zero, zero_mul]
    intro hEq; apply hk
    have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hEq
    simpa using this

lemma eval1_eq_sum_of_deg_le (ψ : Z3i →+* PadicComplex 3) (g : MvPowerSeries (Fin 1) Z3i)
    (D : ℕ) (hdeg : ∀ k > D, MvPowerSeries.coeff (Finsupp.single 0 k) g = 0)
    (w : PadicComplex 3) :
    eval1 ψ g w = ∑ k ∈ Finset.range (D + 1), ψ (MvPowerSeries.coeff (Finsupp.single 0 k) g) * w ^ k := by
  unfold eval1
  refine tsum_eq_sum fun k hk => ?_
  have hgt : k > D := by
    rw [Finset.mem_range] at hk; omega
  rw [hdeg k hgt, map_zero, zero_mul]

lemma eval1_mul_of_deg_le (ψ : Z3i →+* PadicComplex 3)
    (A B : MvPowerSeries (Fin 1) Z3i) (DA DB : ℕ)
    (hA : ∀ k > DA, MvPowerSeries.coeff (Finsupp.single 0 k) A = 0)
    (hB : ∀ k > DB, MvPowerSeries.coeff (Finsupp.single 0 k) B = 0)
    (w : PadicComplex 3) :
    eval1 ψ (A * B) w = eval1 ψ A w * eval1 ψ B w := by
  have hAB : ∀ k > DA + DB, MvPowerSeries.coeff (Finsupp.single 0 k) (A * B) = 0 := by
    intro k hk
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have hsum : p.1 0 + p.2 0 = k := by
      have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hadd; simpa using this
    have hp1 : p.1 = Finsupp.single 0 (p.1 0) := Finsupp.ext fun j => by fin_cases j; simp
    have hp2 : p.2 = Finsupp.single 0 (p.2 0) := Finsupp.ext fun j => by fin_cases j; simp
    rw [hp1, hp2]
    by_cases h1 : p.1 0 > DA
    · rw [hA _ h1, zero_mul]
    · rw [hB _ (by omega), mul_zero]
  rw [eval1_eq_sum_of_deg_le ψ (A * B) (DA + DB) hAB w,
    eval1_eq_sum_of_deg_le ψ A DA hA w, eval1_eq_sum_of_deg_le ψ B DB hB w,
    Finset.sum_mul_sum]
  have hcoeff_sum : ∀ k : ℕ,
      ψ (MvPowerSeries.coeff (Finsupp.single 0 k) (A * B)) * w ^ k =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (ψ (MvPowerSeries.coeff (Finsupp.single 0 p.1) A) * w ^ p.1) *
        (ψ (MvPowerSeries.coeff (Finsupp.single 0 p.2) B) * w ^ p.2) := by
    intro k
    rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    let φ : ℕ × ℕ → (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ) :=
      fun p => (Finsupp.single 0 p.1, Finsupp.single 0 p.2)
    symm
    refine Finset.sum_nbij φ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      refine Finsupp.ext fun j => ?_; fin_cases j; simp [φ, hadd]
    · intro p₁ _ p₂ _ hEq
      have h1 := congrArg (fun q => q.1 0) hEq
      have h2 := congrArg (fun q => q.2 0) hEq
      simp [φ] at h1 h2
      exact Prod.ext h1 h2
    · intro q hq
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have hsum : q.1 0 + q.2 0 = k := by
        have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hadd; simpa using this
      refine ⟨(q.1 0, q.2 0), Finset.mem_coe.2 (Finset.HasAntidiagonal.mem_antidiagonal.2 hsum), ?_⟩
      exact Prod.ext (Finsupp.ext fun j => by fin_cases j; simp [φ])
        (Finsupp.ext fun j => by fin_cases j; simp [φ])
    · intro p hp
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      simp only [φ, map_mul]
      rw [← hadd, pow_add]; ring
  simp_rw [hcoeff_sum]
  let Ssig := (Finset.range (DA + DB + 1)).sigma fun k => Finset.HasAntidiagonal.antidiagonal k
  let Sprod := (Finset.range (DA + 1)) ×ˢ (Finset.range (DB + 1))
  let Fterm : ℕ × ℕ → PadicComplex 3 := fun p =>
    (ψ (MvPowerSeries.coeff (Finsupp.single 0 p.1) A) * w ^ p.1) *
    (ψ (MvPowerSeries.coeff (Finsupp.single 0 p.2) B) * w ^ p.2)
  have hL : (∑ k ∈ Finset.range (DA + DB + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, Fterm p) =
      ∑ s ∈ Ssig, Fterm s.2 :=
    Finset.sum_sigma' (Finset.range (DA + DB + 1)) (fun k => Finset.HasAntidiagonal.antidiagonal k)
      (fun _ p => Fterm p)
  have hR : (∑ i ∈ Finset.range (DA + 1), ∑ j ∈ Finset.range (DB + 1), Fterm (i, j)) =
      ∑ p ∈ Sprod, Fterm p :=
    (Finset.sum_product' (Finset.range (DA + 1)) (Finset.range (DB + 1)) (fun i j => Fterm (i, j))).symm
  change (∑ k ∈ Finset.range (DA + DB + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, Fterm p) =
      ∑ i ∈ Finset.range (DA + 1), ∑ j ∈ Finset.range (DB + 1), Fterm (i, j)
  rw [hL, hR]
  let emb : ℕ × ℕ → (k : ℕ) × (ℕ × ℕ) := fun p => ⟨p.1 + p.2, p⟩
  have hemb_sub : Sprod.image emb ⊆ Ssig := by
    intro s hs
    rcases Finset.mem_image.1 hs with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range] at hp1 hp2
    dsimp only [emb]
    exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by change p.1 + p.2 < DA + DB + 1; omega),
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl⟩
  rw [← Finset.sum_subset hemb_sub]
  · rw [Finset.sum_image]
    intro p₁ _ p₂ _ hEq
    exact congrArg Sigma.snd hEq
  · intro s hs hnot
    rcases Finset.mem_sigma.1 hs with ⟨hk, hp⟩
    have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    by_cases h1 : s.2.1 ≤ DA
    · by_cases h2 : s.2.2 ≤ DB
      · exfalso; apply hnot
        refine Finset.mem_image.2 ⟨s.2, Finset.mem_product.2
          ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, ?_⟩
        cases s with
        | mk k p =>
          dsimp only [emb] at hadd ⊢
          subst hadd; rfl
      · simp only [Fterm, hB s.2.2 (by omega), map_zero, zero_mul, mul_zero]
    · simp only [Fterm, hA s.2.1 (by omega), map_zero, zero_mul]

lemma deg_le_mul_fin1 {A B : MvPowerSeries (Fin 1) Z3i} {DA DB : ℕ}
    (hA : ∀ k > DA, MvPowerSeries.coeff (Finsupp.single 0 k) A = 0)
    (hB : ∀ k > DB, MvPowerSeries.coeff (Finsupp.single 0 k) B = 0) :
    ∀ k > DA + DB, MvPowerSeries.coeff (Finsupp.single 0 k) (A * B) = 0 := by
  intro k hk
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hsum : p.1 0 + p.2 0 = k := by
    have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hadd; simpa using this
  have hp1 : p.1 = Finsupp.single 0 (p.1 0) := Finsupp.ext fun j => by fin_cases j; simp
  have hp2 : p.2 = Finsupp.single 0 (p.2 0) := Finsupp.ext fun j => by fin_cases j; simp
  rw [hp1, hp2]
  by_cases h1 : p.1 0 > DA
  · rw [hA _ h1, zero_mul]
  · rw [hB _ (by omega), mul_zero]

lemma deg_le_pow_fin1 {B : MvPowerSeries (Fin 1) Z3i} {DB : ℕ}
    (hB : ∀ k > DB, MvPowerSeries.coeff (Finsupp.single 0 k) B = 0) (r : ℕ) :
    ∀ k > r * DB, MvPowerSeries.coeff (Finsupp.single 0 k) (B ^ r) = 0 := by
  induction r with
  | zero =>
    intro k hk
    rw [pow_zero]
    change MvPowerSeries.coeff (Finsupp.single 0 k) (MvPowerSeries.C (1 : Z3i)) = 0
    rw [MvPowerSeries.coeff_C, if_neg]
    intro h0
    have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h0
    simp at this; omega
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact deg_le_mul_fin1 ih hB

lemma eval1_pow_of_deg_le (ψ : Z3i →+* PadicComplex 3)
    (B : MvPowerSeries (Fin 1) Z3i) (DB : ℕ)
    (hB : ∀ k > DB, MvPowerSeries.coeff (Finsupp.single 0 k) B = 0)
    (r : ℕ) (w : PadicComplex 3) :
    eval1 ψ (B ^ r) w = (eval1 ψ B w) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero]
    unfold eval1
    rw [tsum_eq_single 0]
    · rw [Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff, map_one, map_one,
        pow_zero, mul_one]
    · intro k hk
      have h1 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (1 : MvPowerSeries (Fin 1) Z3i) = 0 := by
        rw [show (1 : MvPowerSeries (Fin 1) Z3i) = MvPowerSeries.C 1 from (map_one MvPowerSeries.C).symm,
          MvPowerSeries.coeff_C, if_neg]
        intro h0
        have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h0
        simp at this; exact hk this
      rw [h1, map_zero, zero_mul]
  | succ r ih =>
    rw [pow_succ, pow_succ, eval1_mul_of_deg_le ψ (B ^ r) B (r * DB) DB (deg_le_pow_fin1 hB r) hB w, ih]

lemma fLTIter_deg_and_eval (n : ℕ) (w : PadicComplex 3) :
    (∀ k > 9 ^ n, MvPowerSeries.coeff (Finsupp.single 0 k) (fLTIter n) = 0) ∧
    eval1 psiPlus (fLTIter n) w = fC^[n] w := by
  induction n with
  | zero =>
    refine ⟨fun k hk => ?_, ?_⟩
    · change MvPowerSeries.coeff (Finsupp.single 0 k) (MvPowerSeries.X 0) = 0
      rw [MvPowerSeries.coeff_X, if_neg]
      intro hEq
      have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hEq
      simp at this; omega
    · change eval1 psiPlus (MvPowerSeries.X 0) w = w
      exact eval1_X psiPlus w
  | succ n ih =>
    rcases ih with ⟨hdeg, heval⟩
    have hdeg9 : ∀ k > 9 ^ (n + 1),
        MvPowerSeries.coeff (Finsupp.single 0 k) (fLTIter n ^ 9) = 0 := by
      have h9 : 9 ^ (n + 1) = 9 * 9 ^ n := by rw [pow_succ']
      rw [h9]
      exact deg_le_pow_fin1 hdeg 9
    have hdeg_succ : ∀ k > 9 ^ (n + 1),
        MvPowerSeries.coeff (Finsupp.single 0 k) (fLTIter (n + 1)) = 0 := by
      intro k hk
      change MvPowerSeries.coeff (Finsupp.single 0 k)
        (MvPowerSeries.C Z3i.pi * fLTIter n + fLTIter n ^ 9) = 0
      have hle : 9 ^ n ≤ 9 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
      rw [map_add, MvPowerSeries.coeff_C_mul, hdeg k (by omega), hdeg9 k hk, mul_zero, add_zero]
    refine ⟨hdeg_succ, ?_⟩
    rw [Function.iterate_succ_apply', eval1_eq_sum_of_deg_le psiPlus (fLTIter (n + 1)) (9 ^ (n + 1)) hdeg_succ w]
    have hlin : eval1 psiPlus (MvPowerSeries.C Z3i.pi * fLTIter n) w = piC * fC^[n] w := by
      rw [eval1_eq_sum_of_deg_le psiPlus _ (9 ^ n)
        (fun k hk => by rw [MvPowerSeries.coeff_C_mul, hdeg k hk, mul_zero]) w,
        ← heval, eval1_eq_sum_of_deg_le psiPlus _ (9 ^ n) hdeg w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPowerSeries.coeff_C_mul, map_mul, mul_assoc]; rfl
    have hpow : eval1 psiPlus (fLTIter n ^ 9) w = (fC^[n] w) ^ 9 := by
      rw [eval1_pow_of_deg_le psiPlus (fLTIter n) (9 ^ n) hdeg 9 w, heval]
    change _ = piC * fC^[n] w + (fC^[n] w) ^ 9
    rw [← hlin, ← hpow,
      eval1_eq_sum_of_deg_le psiPlus (MvPowerSeries.C Z3i.pi * fLTIter n) (9 ^ (n + 1))
        (fun k hk => by
          have hle : 9 ^ n ≤ 9 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
          rw [MvPowerSeries.coeff_C_mul, hdeg k (by omega), mul_zero]) w,
      eval1_eq_sum_of_deg_le psiPlus (fLTIter n ^ 9) (9 ^ (n + 1)) hdeg9 w,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change psiPlus (MvPowerSeries.coeff (Finsupp.single 0 k)
      (MvPowerSeries.C Z3i.pi * fLTIter n + fLTIter n ^ 9)) * w ^ k = _
    rw [map_add, map_add, add_mul]

lemma eval1_subst_eq_zero_of_eval_zero (ψ : Z3i →+* PadicComplex 3) (hψ : ∀ c, ‖ψ c‖ ≤ 1)
    (A B : MvPowerSeries (Fin 1) Z3i) (DB : ℕ)
    (hA0 : A.constantCoeff = 0) (hB0 : B.constantCoeff = 0)
    (hBdeg : ∀ k > DB, MvPowerSeries.coeff (Finsupp.single 0 k) B = 0)
    {w : PadicComplex 3} (hw : ‖w‖ < 1) (hBw : eval1 ψ B w = 0) :
    eval1 ψ (A.subst ![B]) w = 0 := by
  have hsB : HasSubst ![B] := hasSubst_of_constantCoeff_zero fun j => by fin_cases j; exact hB0
  have hnorm_le : ∀ N : ℕ, ‖eval1 ψ (A.subst ![B]) w‖ ≤ ‖w‖ ^ N * (1 - ‖w‖)⁻¹ := by
    intro N
    let Alt : MvPowerSeries (Fin 1) Z3i :=
      fun e => if e 0 < N then MvPowerSeries.coeff e A else 0
    let Age : MvPowerSeries (Fin 1) Z3i :=
      fun e => if e 0 < N then 0 else MvPowerSeries.coeff e A
    have hAsplit : A = Alt + Age := by
      ext e
      rw [map_add]
      change MvPowerSeries.coeff e A =
        (if e 0 < N then MvPowerSeries.coeff e A else 0) +
        (if e 0 < N then 0 else MvPowerSeries.coeff e A)
      split_ifs <;> simp
    have hAlt_eq : Alt = ∑ k ∈ Finset.range N,
        MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single 0 k) A) *
          (MvPowerSeries.X (R := Z3i) (0 : Fin 1)) ^ k := by
      ext e
      rw [map_sum]
      change (if e 0 < N then MvPowerSeries.coeff e A else 0) = _
      have he_eq : e = Finsupp.single 0 (e 0) := Finsupp.ext fun j => by fin_cases j; simp
      by_cases hlt : e 0 < N
      · rw [if_pos hlt, Finset.sum_eq_single (e 0)]
        · rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial,
            if_pos he_eq, mul_one, ← he_eq]
        · intro k _ hne
          rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial,
            if_neg, mul_zero]
          intro hEq; apply hne
          have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hEq
          simpa using this.symm
        · intro hnot; exact absurd (Finset.mem_range.2 hlt) hnot
      · rw [if_neg hlt]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial,
          if_neg, mul_zero]
        intro hEq
        have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hEq
        simp at this
        have hlt' := Finset.mem_range.1 hk
        omega
    have hAlt_subst : Alt.subst ![B] = ∑ k ∈ Finset.range N,
        MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single 0 k) A) * B ^ k := by
      rw [hAlt_eq, ← MvPowerSeries.substAlgHom_apply hsB, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MvPowerSeries.substAlgHom_apply hsB, MvPowerSeries.subst_mul hsB, MvPowerSeries.subst_C,
        MvPowerSeries.subst_pow hsB, MvPowerSeries.subst_X hsB]; rfl
    have hAlt_eval : eval1 ψ (Alt.subst ![B]) w = 0 := by
      rw [hAlt_subst]
      have hsum_eval : ∀ s : Finset ℕ,
          eval1 ψ (∑ k ∈ s, MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single 0 k) A) * B ^ k) w =
          ∑ k ∈ s, ψ (MvPowerSeries.coeff (Finsupp.single 0 k) A) * eval1 ψ (B ^ k) w := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          unfold eval1; simp
        | insert k s hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, eval1_add ψ hψ _ _ hw,
            eval1_C_mul ψ hψ _ _ hw, ih]
      rw [hsum_eval]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk0 : k = 0
      · subst hk0
        have : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 0) A = 0 := by
          rw [Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff, hA0]
        rw [this, map_zero, zero_mul]
      · rw [eval1_pow_of_deg_le ψ B DB hBdeg k w, hBw, zero_pow hk0, mul_zero]
    have hAge_vanish : ∀ k < N, MvPowerSeries.coeff (Finsupp.single 0 k) (Age.subst ![B]) = 0 := by
      intro k hk
      rw [MvPowerSeries.coeff_subst hsB]
      refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
      by_cases hlt : e 0 < N
      · change (if e 0 < N then 0 else MvPowerSeries.coeff e A) • _ = 0
        rw [if_pos hlt, zero_smul]
      · have hprod : (e.prod fun t r => (![B] t) ^ r) = B ^ (e 0) := by
          rw [Finsupp.prod]
          have h1 := Finset.prod_subset (Finset.subset_univ e.support)
            (f := fun t : Fin 1 => (![B] t) ^ (e t))
            (fun t _ ht => by rw [Finsupp.notMem_support_iff.1 ht, pow_zero])
          rw [h1, Fin.prod_univ_one]; rfl
        rw [hprod, coeff_pow_eq_zero_of_order hB0 (by rw [mdeg_single]; omega), smul_zero]
    have hEq : eval1 ψ (A.subst ![B]) w = eval1 ψ (Age.subst ![B]) w := by
      conv_lhs => rw [hAsplit, MvPowerSeries.subst_add hsB, eval1_add ψ hψ _ _ hw, hAlt_eval, zero_add]
    rw [hEq]
    unfold eval1
    have hsn := summable_eval1_norm ψ hψ (Age.subst ![B]) hw
    have hsplit_tsum : (∑' k : ℕ, ‖ψ (MvPowerSeries.coeff (Finsupp.single 0 k) (Age.subst ![B])) * w ^ k‖) =
        ∑' j : ℕ, ‖ψ (MvPowerSeries.coeff (Finsupp.single 0 (j + N)) (Age.subst ![B])) * w ^ (j + N)‖ := by
      have h0 : ∑ k ∈ Finset.range N,
          ‖ψ (MvPowerSeries.coeff (Finsupp.single 0 k) (Age.subst ![B])) * w ^ k‖ = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hAge_vanish k (Finset.mem_range.1 hk), map_zero, zero_mul, norm_zero]
      have htot := hsn.sum_add_tsum_nat_add N
      rw [h0, zero_add] at htot
      exact htot.symm
    have hgeom : Summable fun j : ℕ => ‖w‖ ^ N * ‖w‖ ^ j :=
      (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left (‖w‖ ^ N)
    calc ‖∑' k : ℕ, ψ (MvPowerSeries.coeff (Finsupp.single 0 k) (Age.subst ![B])) * w ^ k‖
        ≤ ∑' k : ℕ, ‖ψ (MvPowerSeries.coeff (Finsupp.single 0 k) (Age.subst ![B])) * w ^ k‖ :=
          norm_tsum_le_tsum_norm hsn
      _ = ∑' j : ℕ, ‖ψ (MvPowerSeries.coeff (Finsupp.single 0 (j + N)) (Age.subst ![B])) * w ^ (j + N)‖ :=
          hsplit_tsum
      _ ≤ ∑' j : ℕ, ‖w‖ ^ N * ‖w‖ ^ j := by
          refine Summable.tsum_le_tsum (fun j => ?_) ((summable_nat_add_iff N).2 hsn) hgeom
          rw [norm_mul, norm_pow, pow_add, mul_comm (‖w‖ ^ j)]
          calc ‖ψ (MvPowerSeries.coeff (Finsupp.single 0 (j + N)) (Age.subst ![B]))‖ * (‖w‖ ^ N * ‖w‖ ^ j)
              ≤ 1 * (‖w‖ ^ N * ‖w‖ ^ j) := mul_le_mul_of_nonneg_right (hψ _) (by positivity)
            _ = ‖w‖ ^ N * ‖w‖ ^ j := one_mul _
      _ = ‖w‖ ^ N * (1 - ‖w‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw]
  have htend : Filter.Tendsto (fun N : ℕ => ‖w‖ ^ N * (1 - ‖w‖)⁻¹) Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg w) hw
    simpa [zero_mul] using h0.mul_const ((1 - ‖w‖)⁻¹)
  exact norm_le_zero_iff.1 (ge_of_tendsto htend (Filter.Eventually.of_forall hnorm_le))

/-! ### Part 5: Explicit infinite non-dense torsion subset `Z ⊆ Torsion 3 F` -/

def embedPt (w : PadicComplex 3) : Fin 2 → PadicComplex 3 :=
  ![w / 2, w / (2 * iotaC)]

def Zset : Set (Fin 2 → PadicComplex 3) :=
  Set.range fun n : ℕ => embedPt (zSeq (n + 1))

lemma embedPt_mem_OpenPolydisc {w : PadicComplex 3} (hw : ‖w‖ < 1) :
    embedPt w ∈ OpenPolydisc 3 2 := by
  intro i
  fin_cases i
  · change ‖w / 2‖ < 1
    rw [norm_div, norm_two_C, div_one]; exact hw
  · change ‖w / (2 * iotaC)‖ < 1
    rw [norm_div, norm_mul, norm_two_C, norm_iotaC, mul_one, div_one]; exact hw

lemma embedPt_mem_Torsion (n : ℕ) : embedPt (zSeq (n + 1)) ∈ Torsion 3 F := by
  have hw_lt : ‖zSeq (n + 1)‖ < 1 := (zSeq_norm_props n).2.1
  have hx_open : embedPt (zSeq (n + 1)) ∈ OpenPolydisc 3 2 := embedPt_mem_OpenPolydisc hw_lt
  refine ⟨hx_open, n + 1, ?_⟩
  let x := embedPt (zSeq (n + 1))
  let a := F.multiple (3 ^ (n + 1)) 0
  let b := F.multiple (3 ^ (n + 1)) 1
  have hx_plus : x 0 + psiPlus Z3i.I * x 1 = zSeq (n + 1) := by
    rw [psiPlus_I]
    change zSeq (n + 1) / 2 + iotaC * (zSeq (n + 1) / (2 * iotaC)) = zSeq (n + 1)
    have h2 : (2 : PadicComplex 3) ≠ 0 := two_C_ne_zero
    have hi : iotaC ≠ 0 := iotaC_ne_zero
    field_simp
    ring
  have hx_minus : x 0 + psiMinus Z3i.I * x 1 = 0 := by
    rw [psiMinus_I]
    change zSeq (n + 1) / 2 + (-iotaC) * (zSeq (n + 1) / (2 * iotaC)) = 0
    have h2 : (2 : PadicComplex 3) ≠ 0 := two_C_ne_zero
    have hi : iotaC ≠ 0 := iotaC_ne_zero
    field_simp
    ring
  have hplus : evaluate 3 a x + iotaC * evaluate 3 b x = 0 := by
    rw [evaluate_cplx_plus a b hx_open]
    change eval2 psiPlus (cplxSeries (F.multiple (3 ^ (n + 1)) 0) (F.multiple (3 ^ (n + 1)) 1)) x = 0
    rw [F_multiple_cplx (3 ^ (n + 1)), eval2_subst_Z0 psiPlus norm_psiPlus_le_one _ hx_open,
      hx_plus, endLT_three_pow (n + 1)]
    have hfn := fLTIter_deg_and_eval (n + 1) (zSeq (n + 1))
    exact eval1_subst_eq_zero_of_eval_zero psiPlus norm_psiPlus_le_one
      (endLT (Z3i.u ^ (n + 1))) (fLTIter (n + 1)) (9 ^ (n + 1))
      (endLT_constantCoeff _) (fLTIter_constantCoeff (n + 1)) hfn.1 hw_lt
      (by rw [hfn.2, fC_iter_zSeq (n + 1)])
  have hminus : evaluate 3 a x - iotaC * evaluate 3 b x = 0 := by
    rw [evaluate_cplx_minus a b hx_open]
    change eval2 psiMinus (cplxSeries (F.multiple (3 ^ (n + 1)) 0) (F.multiple (3 ^ (n + 1)) 1)) x = 0
    rw [F_multiple_cplx (3 ^ (n + 1)), eval2_subst_Z0 psiMinus norm_psiMinus_le_one _ hx_open, hx_minus]
    unfold eval1
    rw [tsum_eq_single 0]
    · rw [Finsupp.single_zero, MvPowerSeries.coeff_zero_eq_constantCoeff, endLT_constantCoeff,
        map_zero, zero_mul]
    · intro k hk
      rw [zero_pow hk, mul_zero]
  have ha0 : evaluate 3 a x = 0 := by
    have h2a : (2 : PadicComplex 3) * evaluate 3 a x = 0 := by linear_combination hplus + hminus
    exact (mul_eq_zero.1 h2a).resolve_left two_C_ne_zero
  have hb0 : evaluate 3 b x = 0 := by
    have h2b : (2 * iotaC) * evaluate 3 b x = 0 := by linear_combination hplus - hminus
    exact (mul_eq_zero.1 h2b).resolve_left (mul_ne_zero two_C_ne_zero iotaC_ne_zero)
  intro i
  fin_cases i
  · exact ha0
  · exact hb0

lemma Zset_subset_Torsion : Zset ⊆ Torsion 3 F := by
  rintro _ ⟨n, rfl⟩
  exact embedPt_mem_Torsion n

lemma Zset_infinite : Zset.Infinite := by
  refine Set.infinite_range_of_injective ?_
  intro m n hEq
  have h0 : zSeq (m + 1) / 2 = zSeq (n + 1) / 2 := congrFun hEq 0
  have hnorm : ‖zSeq (m + 1)‖ = ‖zSeq (n + 1)‖ := by
    have h := congrArg (fun v : PadicComplex 3 => ‖v‖) h0
    simpa only [norm_div, norm_two_C, div_one] using h
  exact norm_zSeq_strictMono.injective hnorm

lemma Zset_not_dense : ¬ IsFormallyZariskiDense 3 Zset := by
  intro hdense
  let ann : Series ℤ_[3] 2 := MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ 2
  have hann_eval : ∀ x ∈ Zset, evaluate 3 ann x = 0 := by
    rintro _ ⟨n, rfl⟩
    unfold evaluate
    let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 2
    let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 2
    have hne : e0 ≠ e1 := by
      intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [e0, e1] at this
    have hcoeff : ∀ m : Fin 2 →₀ ℕ,
        MvPowerSeries.coeff m ann = (if m = e0 then 1 else 0) + (if m = e1 then 1 else 0) := by
      intro m
      unfold ann
      rw [map_add, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
        MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
    rw [tsum_eq_sum (s := ({e0, e1} : Finset (Fin 2 →₀ ℕ)))]
    · rw [Finset.sum_pair hne, hcoeff e0, hcoeff e1, if_pos rfl, if_neg hne,
        if_neg hne.symm, if_pos rfl, add_zero, zero_add, map_one, one_mul, one_mul]
      have hp0 : e0.prod (fun i r => embedPt (zSeq (n + 1)) i ^ r) = (zSeq (n + 1) / 2) ^ 2 := by
        rw [Finsupp.prod_single_index (by simp)]; rfl
      have hp1 : e1.prod (fun i r => embedPt (zSeq (n + 1)) i ^ r) =
          (zSeq (n + 1) / (2 * iotaC)) ^ 2 := by
        rw [Finsupp.prod_single_index (by simp)]; rfl
      rw [hp0, hp1]
      have h2 : (2 : PadicComplex 3) ≠ 0 := two_C_ne_zero
      have hi : iotaC ≠ 0 := iotaC_ne_zero
      have hsq : iotaC ^ 2 = -1 := iotaC_sq
      field_simp
      rw [hsq]; ring
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      rw [hcoeff m, if_neg hm.1, if_neg hm.2, add_zero, map_zero, zero_mul]
  have hann0 : ann = 0 := hdense ann hann_eval
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2)) hann0
  unfold ann at hc
  rw [map_add, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial,
    MvPowerSeries.coeff_monomial, if_pos rfl, if_neg, add_zero, map_zero] at hc
  · exact one_ne_zero hc
  · intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this

theorem mo515042_counterexample :
    ∃ Z : Set (Fin 2 → PadicComplex 3),
      Z ⊆ Torsion 3 F ∧ Z.Infinite ∧ ¬ IsFormallyZariskiDense 3 Z :=
  ⟨Zset, Zset_subset_Torsion, Zset_infinite, Zset_not_dense⟩

end Counterexample

end

end MO515042

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515042.main) := by
  intro hmain
  rcases MO515042.mo515042_counterexample with ⟨Z, hZ_tor, hZ_inf, hZ_nd⟩
  exact hZ_nd (@hmain 3 MO515042.factPrimeThree 2 MO515042.F
    MO515042.F_isPDivisible MO515042.F_isSimple Z hZ_tor hZ_inf)
