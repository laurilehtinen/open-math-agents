import OMAStatements.S_mo_438470

open scoped BigOperators Matrix

namespace MO438470

open OMA.S_mo_438470

/-! ### Finite projective plane `PG2 K` via canonical representatives -/

inductive PG2 (K : Type)
  | aff (x y : K)
  | inf (y : K)
  | ptInf
  deriving DecidableEq

def pg2Equiv (K : Type) : PG2 K ≃ (K × K) ⊕ K ⊕ Unit where
  toFun
    | PG2.aff x y => Sum.inl (x, y)
    | PG2.inf y => Sum.inr (Sum.inl y)
    | PG2.ptInf => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (x, y) => PG2.aff x y
    | Sum.inr (Sum.inl y) => PG2.inf y
    | Sum.inr (Sum.inr ()) => PG2.ptInf
  left_inv p := by cases p <;> rfl
  right_inv x := by rcases x with ⟨x, y⟩ | y | ⟨⟩ <;> rfl

instance instFintypePG2 (K : Type) [Fintype K] : Fintype (PG2 K) :=
  Fintype.ofEquiv _ (pg2Equiv K).symm

lemma card_PG2 (K : Type) [Fintype K] :
    Fintype.card (PG2 K) = Fintype.card K ^ 2 + Fintype.card K + 1 := by
  rw [Fintype.card_congr (pg2Equiv K)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  ring

def toVec {K : Type} [Zero K] [One K] : PG2 K → (Fin 3 → K)
  | PG2.aff x y => ![1, x, y]
  | PG2.inf y => ![0, 1, y]
  | PG2.ptInf => ![0, 0, 1]

lemma toVec_ne_zero {K : Type} [Field K] (P : PG2 K) : toVec P ≠ 0 := by
  cases P with
  | aff x y =>
    intro h
    have h0 := congrFun h 0
    simp [toVec] at h0
  | inf y =>
    intro h
    have h1 := congrFun h 1
    simp [toVec] at h1
  | ptInf =>
    intro h
    have h2 := congrFun h 2
    simp [toVec] at h2

def normalize {K : Type} [Field K] [DecidableEq K] (v : Fin 3 → K) : PG2 K :=
  if v 0 ≠ 0 then PG2.aff (v 1 / v 0) (v 2 / v 0)
  else if v 1 ≠ 0 then PG2.inf (v 2 / v 1)
  else PG2.ptInf

def leadCoeff {K : Type} [Field K] [DecidableEq K] (v : Fin 3 → K) : K :=
  if v 0 ≠ 0 then v 0
  else if v 1 ≠ 0 then v 1
  else v 2

lemma leadCoeff_ne_zero {K : Type} [Field K] [DecidableEq K] {v : Fin 3 → K} (hv : v ≠ 0) :
    leadCoeff v ≠ 0 := by
  unfold leadCoeff
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · push Not at h0 h1
    intro h2
    apply hv
    ext i
    fin_cases i <;> simp [h0, h1, h2]

lemma toVec_normalize {K : Type} [Field K] [DecidableEq K] {v : Fin 3 → K} (hv : v ≠ 0) :
    toVec (normalize v) = (leadCoeff v)⁻¹ • v := by
  have hlc := leadCoeff_ne_zero hv
  unfold normalize leadCoeff at *
  split_ifs with h0 h1
  · ext i; fin_cases i <;> simp [toVec, div_eq_inv_mul, inv_mul_cancel₀ h0]
  · push Not at h0
    ext i; fin_cases i <;> simp [toVec, h0, div_eq_inv_mul, inv_mul_cancel₀ h1]
  · push Not at h0 h1
    simp only [h0, h1, ne_eq, not_true_eq_false, ↓reduceIte] at hlc
    ext i; fin_cases i <;> simp [toVec, h0, h1, inv_mul_cancel₀ hlc]

lemma normalize_toVec {K : Type} [Field K] [DecidableEq K] (P : PG2 K) :
    normalize (toVec P) = P := by
  cases P <;> simp [normalize, toVec]

lemma normalize_smul {K : Type} [Field K] [DecidableEq K] {c : K} (hc : c ≠ 0) (v : Fin 3 → K) :
    normalize (c • v) = normalize v := by
  unfold normalize
  simp only [Pi.smul_apply, smul_eq_mul]
  have h0 : c * v 0 ≠ 0 ↔ v 0 ≠ 0 := by simp [hc]
  have h1 : c * v 1 ≠ 0 ↔ v 1 ≠ 0 := by simp [hc]
  by_cases hv0 : v 0 ≠ 0
  · rw [if_pos (h0.mpr hv0), if_pos hv0, mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]
  · rw [if_neg (mt h0.mp hv0), if_neg hv0]
    by_cases hv1 : v 1 ≠ 0
    · rw [if_pos (h1.mpr hv1), if_pos hv1, mul_div_mul_left _ _ hc]
    · rw [if_neg (mt h1.mp hv1), if_neg hv1]

lemma normalize_eq_iff {K : Type} [Field K] [DecidableEq K] {u v : Fin 3 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    normalize u = normalize v ↔ ∃ c : K, c ≠ 0 ∧ u = c • v := by
  constructor
  · intro heq
    have h1 := toVec_normalize hu
    have h2 := toVec_normalize hv
    rw [heq] at h1
    have hlc_u := leadCoeff_ne_zero hu
    have hlc_v := leadCoeff_ne_zero hv
    refine ⟨leadCoeff u * (leadCoeff v)⁻¹, mul_ne_zero hlc_u (inv_ne_zero hlc_v), ?_⟩
    have h3 : (leadCoeff u)⁻¹ • u = (leadCoeff v)⁻¹ • v := h1.symm.trans h2
    calc
      u = leadCoeff u • ((leadCoeff u)⁻¹ • u) := by rw [smul_smul, mul_inv_cancel₀ hlc_u, one_smul]
      _ = leadCoeff u • ((leadCoeff v)⁻¹ • v) := by rw [h3]
      _ = (leadCoeff u * (leadCoeff v)⁻¹) • v := by rw [smul_smul]
  · rintro ⟨c, hc, rfl⟩
    exact normalize_smul hc v

lemma toVec_eq_smul_iff {K : Type} [Field K] [DecidableEq K] (P Q : PG2 K) :
    (∃ c : K, c ≠ 0 ∧ toVec P = c • toVec Q) ↔ P = Q := by
  rw [← normalize_eq_iff (toVec_ne_zero P) (toVec_ne_zero Q), normalize_toVec, normalize_toVec]

/-! ### 3×3 determinant, cross product, lines, and incidence -/

def det3 {K : Type} [CommRing K] (u v w : Fin 3 → K) : K :=
  Matrix.det (Matrix.of fun i j : Fin 3 => ![u, v, w] j i)

lemma det3_eq {K : Type} [CommRing K] (u v w : Fin 3 → K) :
    det3 u v w =
      u 0 * (v 1 * w 2 - v 2 * w 1) -
      v 0 * (u 1 * w 2 - u 2 * w 1) +
      w 0 * (u 1 * v 2 - u 2 * v 1) := by
  unfold det3
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma det3_aff {K : Type} [CommRing K] (a b c : K × K) :
    det3 (toVec (PG2.aff a.1 a.2)) (toVec (PG2.aff b.1 b.2)) (toVec (PG2.aff c.1 c.2)) =
      Matrix.det !![(1 : K), 1, 1; a.1, b.1, c.1; a.2, b.2, c.2] := by
  rw [det3_eq, Matrix.det_fin_three]
  simp [toVec]
  ring

lemma det3_smul_left {K : Type} [CommRing K] (c : K) (u v w : Fin 3 → K) :
    det3 (c • u) v w = c * det3 u v w := by
  simp only [det3_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma det3_smul_mid {K : Type} [CommRing K] (c : K) (u v w : Fin 3 → K) :
    det3 u (c • v) w = c * det3 u v w := by
  simp only [det3_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma det3_smul_right {K : Type} [CommRing K] (c : K) (u v w : Fin 3 → K) :
    det3 u v (c • w) = c * det3 u v w := by
  simp only [det3_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma det3_swap12 {K : Type} [CommRing K] (u v w : Fin 3 → K) :
    det3 v u w = -det3 u v w := by
  simp only [det3_eq]; ring

lemma det3_swap23 {K : Type} [CommRing K] (u v w : Fin 3 → K) :
    det3 u w v = -det3 u v w := by
  simp only [det3_eq]; ring

lemma det3_mulVec {K : Type} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K) (u v w : Fin 3 → K) :
    det3 (A.mulVec u) (A.mulVec v) (A.mulVec w) = A.det * det3 u v w := by
  unfold det3
  have hmat : (Matrix.of fun i j : Fin 3 => ![A.mulVec u, A.mulVec v, A.mulVec w] j i) =
      A * (Matrix.of fun i j : Fin 3 => ![u, v, w] j i) := by
    ext i j
    fin_cases j <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmat, Matrix.det_mul]

def cross3 {K : Type} [CommRing K] (u v : Fin 3 → K) : Fin 3 → K :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma dot_cross3_left {K : Type} [CommRing K] (u v : Fin 3 → K) :
    dotProduct (cross3 u v) u = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma dot_cross3_right {K : Type} [CommRing K] (u v : Fin 3 → K) :
    dotProduct (cross3 u v) v = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, cross3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma dot_cross3_eq_det3 {K : Type} [CommRing K] (u v w : Fin 3 → K) :
    dotProduct (cross3 u v) w = det3 u v w := by
  rw [det3_eq]
  simp only [dotProduct, Fin.sum_univ_three, cross3, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma cross3_eq_zero_iff {K : Type} [Field K] {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    cross3 u v = 0 ↔ ∃ c : K, c ≠ 0 ∧ u = c • v := by
  constructor
  · intro h
    have h0 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [cross3] using congrFun h 0
    have h1 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [cross3] using congrFun h 1
    have h2 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [cross3] using congrFun h 2
    by_cases hv0 : v 0 ≠ 0
    · have hu0 : u 0 ≠ 0 := by
        intro hu0
        apply hu; ext i; fin_cases i
        · exact hu0
        · have : u 1 * v 0 = 0 := by linear_combination -h2 + hu0 * v 1
          exact (mul_eq_zero.mp this).resolve_right hv0
        · have : u 2 * v 0 = 0 := by linear_combination h1 + hu0 * v 2
          exact (mul_eq_zero.mp this).resolve_right hv0
      refine ⟨u 0 / v 0, div_ne_zero hu0 hv0, ?_⟩
      ext i; fin_cases i
      · change u 0 = u 0 / v 0 * v 0
        exact (div_mul_cancel₀ _ hv0).symm
      · change u 1 = u 0 / v 0 * v 1
        field_simp [hv0]; linear_combination -h2
      · change u 2 = u 0 / v 0 * v 2
        field_simp [hv0]; linear_combination h1
    · push Not at hv0
      by_cases hv1 : v 1 ≠ 0
      · have hu1 : u 1 ≠ 0 := by
          intro hu1
          apply hu; ext i; fin_cases i
          · have : u 0 * v 1 = 0 := by linear_combination h2 + hv0 * u 1
            exact (mul_eq_zero.mp this).resolve_right hv1
          · exact hu1
          · have : u 2 * v 1 = 0 := by linear_combination -h0 + hu1 * v 2
            exact (mul_eq_zero.mp this).resolve_right hv1
        refine ⟨u 1 / v 1, div_ne_zero hu1 hv1, ?_⟩
        ext i; fin_cases i
        · change u 0 = u 1 / v 1 * v 0
          rw [hv0, mul_zero]
          have : u 0 * v 1 = 0 := by linear_combination h2 + hv0 * u 1
          exact (mul_eq_zero.mp this).resolve_right hv1
        · change u 1 = u 1 / v 1 * v 1
          exact (div_mul_cancel₀ _ hv1).symm
        · change u 2 = u 1 / v 1 * v 2
          field_simp [hv1]; linear_combination -h0
      · push Not at hv1
        have hv2 : v 2 ≠ 0 := by
          intro hv2; apply hv; ext i; fin_cases i <;> simp [hv0, hv1, hv2]
        have hu2 : u 2 ≠ 0 := by
          intro hu2
          apply hu; ext i; fin_cases i
          · have : u 0 * v 2 = 0 := by linear_combination -h1 + hv0 * u 2
            exact (mul_eq_zero.mp this).resolve_right hv2
          · have : u 1 * v 2 = 0 := by linear_combination h0 + hv1 * u 2
            exact (mul_eq_zero.mp this).resolve_right hv2
          · exact hu2
        refine ⟨u 2 / v 2, div_ne_zero hu2 hv2, ?_⟩
        ext i; fin_cases i
        · change u 0 = u 2 / v 2 * v 0
          rw [hv0, mul_zero]
          have : u 0 * v 2 = 0 := by linear_combination -h1 + hv0 * u 2
          exact (mul_eq_zero.mp this).resolve_right hv2
        · change u 1 = u 2 / v 2 * v 1
          rw [hv1, mul_zero]
          have : u 1 * v 2 = 0 := by linear_combination h0 + hv1 * u 2
          exact (mul_eq_zero.mp this).resolve_right hv2
        · change u 2 = u 2 / v 2 * v 2
          exact (div_mul_cancel₀ _ hv2).symm
  · rintro ⟨c, _, rfl⟩
    ext i; fin_cases i <;> simp [cross3] <;> ring

lemma cross3_ne_zero_of_ne {K : Type} [Field K] [DecidableEq K] {P Q : PG2 K} (h : P ≠ Q) :
    cross3 (toVec P) (toVec Q) ≠ 0 := by
  intro hc
  rw [cross3_eq_zero_iff (toVec_ne_zero P) (toVec_ne_zero Q), toVec_eq_smul_iff] at hc
  exact h hc

/-- Incidence of point `P` on line `L` (both represented in `PG2 K`). -/
def onLine {K : Type} [CommRing K] (L P : PG2 K) : Prop :=
  dotProduct (toVec L) (toVec P) = 0

instance instDecidableOnLine {K : Type} [CommRing K] [DecidableEq K] (L P : PG2 K) :
    Decidable (onLine L P) :=
  inferInstanceAs (Decidable (dotProduct (toVec L) (toVec P) = 0))

def lineAtInf {K : Type} [Zero K] : PG2 K := PG2.aff 0 0

lemma not_onLine_inf_iff {K : Type} [Field K] (P : PG2 K) :
    ¬ onLine lineAtInf P ↔ ∃ x y : K, P = PG2.aff x y := by
  cases P with
  | aff x y =>
    simp [onLine, lineAtInf, toVec, dotProduct, Fin.sum_univ_three]
  | inf y =>
    simp [onLine, lineAtInf, toVec, dotProduct, Fin.sum_univ_three]
  | ptInf =>
    simp [onLine, lineAtInf, toVec, dotProduct, Fin.sum_univ_three]

def joinLine {K : Type} [Field K] [DecidableEq K] (P Q : PG2 K) : PG2 K :=
  normalize (cross3 (toVec P) (toVec Q))

lemma onLine_joinLine_left {K : Type} [Field K] [DecidableEq K] {P Q : PG2 K} (h : P ≠ Q) :
    onLine (joinLine P Q) P := by
  unfold onLine joinLine
  rw [toVec_normalize (cross3_ne_zero_of_ne h), smul_dotProduct, dot_cross3_left, smul_zero]

lemma onLine_joinLine_right {K : Type} [Field K] [DecidableEq K] {P Q : PG2 K} (h : P ≠ Q) :
    onLine (joinLine P Q) Q := by
  unfold onLine joinLine
  rw [toVec_normalize (cross3_ne_zero_of_ne h), smul_dotProduct, dot_cross3_right, smul_zero]

lemma onLine_joinLine_iff {K : Type} [Field K] [DecidableEq K] {P Q : PG2 K} (h : P ≠ Q) (R : PG2 K) :
    onLine (joinLine P Q) R ↔ det3 (toVec P) (toVec Q) (toVec R) = 0 := by
  unfold onLine joinLine
  have hc := cross3_ne_zero_of_ne h
  rw [toVec_normalize hc, smul_dotProduct, dot_cross3_eq_det3, smul_eq_mul, mul_eq_zero]
  simp [inv_ne_zero (leadCoeff_ne_zero hc)]

lemma onLine_comm {K : Type} [CommRing K] (L P : PG2 K) :
    onLine L P ↔ onLine P L := by
  unfold onLine
  rw [dotProduct_comm]

lemma line_unique {K : Type} [Field K] [DecidableEq K] {L P Q : PG2 K}
    (hPQ : P ≠ Q) (hP : onLine L P) (hQ : onLine L Q) :
    L = joinLine P Q := by
  have hc := cross3_ne_zero_of_ne hPQ
  have hdot : ∀ i, cross3 (toVec L) (cross3 (toVec P) (toVec Q)) i = 0 := by
    have hp : dotProduct (toVec L) (toVec P) = 0 := hP
    have hq : dotProduct (toVec L) (toVec Q) = 0 := hQ
    simp only [dotProduct, Fin.sum_univ_three] at hp hq
    have h0 : cross3 (toVec L) (cross3 (toVec P) (toVec Q)) 0 = 0 := by
      simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination toVec P 0 * hq - toVec Q 0 * hp
    have h1 : cross3 (toVec L) (cross3 (toVec P) (toVec Q)) 1 = 0 := by
      simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination toVec P 1 * hq - toVec Q 1 * hp
    have h2 : cross3 (toVec L) (cross3 (toVec P) (toVec Q)) 2 = 0 := by
      simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination toVec P 2 * hq - toVec Q 2 * hp
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hzero : cross3 (toVec L) (cross3 (toVec P) (toVec Q)) = 0 := funext hdot
  rw [cross3_eq_zero_iff (toVec_ne_zero L) hc] at hzero
  rw [← normalize_toVec L, joinLine, normalize_eq_iff (toVec_ne_zero L) hc]
  exact hzero

lemma joinLine_symm {K : Type} [Field K] [DecidableEq K] {P Q : PG2 K} (h : P ≠ Q) :
    joinLine P Q = joinLine Q P :=
  line_unique h.symm (onLine_joinLine_right h) (onLine_joinLine_left h)

lemma exists_unique_meet {K : Type} [Field K] [DecidableEq K] {L₁ L₂ : PG2 K} (h : L₁ ≠ L₂) :
    ∃! P : PG2 K, onLine L₁ P ∧ onLine L₂ P := by
  refine ⟨joinLine L₁ L₂, ⟨(onLine_comm _ _).mp (onLine_joinLine_left h),
    (onLine_comm _ _).mp (onLine_joinLine_right h)⟩, ?_⟩
  intro P ⟨h1, h2⟩
  exact line_unique h ((onLine_comm _ _).mp h1) ((onLine_comm _ _).mp h2)

lemma card_points_onLine {K : Type} [Field K] [Fintype K] [DecidableEq K] (L : PG2 K) :
    (Finset.univ.filter fun P : PG2 K => onLine L P).card = Fintype.card K + 1 := by
  cases L with
  | ptInf =>
    have hbij : (Finset.univ.filter fun P : PG2 K => onLine PG2.ptInf P).card =
        Fintype.card (K ⊕ Unit) := by
      refine Finset.card_bij (fun P _ =>
        match P with
        | PG2.aff x _ => Sum.inl x
        | PG2.inf _ => Sum.inr ()
        | PG2.ptInf => Sum.inr ()) ?_ ?_ ?_
      · intro P _; exact Finset.mem_univ _
      · intro P hP Q hQ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, onLine, toVec,
          dotProduct, Fin.sum_univ_three] at hP hQ
        cases P <;> cases Q <;> simp_all
      · intro b _
        rcases b with x | ⟨⟩
        · exact ⟨PG2.aff x 0, by simp [onLine, toVec, dotProduct, Fin.sum_univ_three], rfl⟩
        · exact ⟨PG2.inf 0, by simp [onLine, toVec, dotProduct, Fin.sum_univ_three], rfl⟩
    simpa [Fintype.card_sum] using hbij
  | inf b =>
    have hbij : (Finset.univ.filter fun P : PG2 K => onLine (PG2.inf b) P).card =
        Fintype.card (K ⊕ Unit) := by
      refine Finset.card_bij (fun P _ =>
        match P with
        | PG2.aff _ y => Sum.inl y
        | PG2.inf _ => Sum.inr ()
        | PG2.ptInf => Sum.inr ()) ?_ ?_ ?_
      · intro P _; exact Finset.mem_univ _
      · intro P hP Q hQ heq
        cases P with
        | aff x y =>
          cases Q with
          | aff x' y' =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, onLine, toVec,
              dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val] at hP hQ
            simp only [Sum.inl.injEq] at heq
            subst heq
            have hx : x = x' := by linear_combination hP - hQ
            rw [hx]
          | inf _ => simp at heq
          | ptInf => simp at heq
        | inf y =>
          cases Q with
          | aff _ _ => simp at heq
          | inf y' =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, onLine, toVec,
              dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val] at hP hQ
            have hb : b ≠ 0 := by intro h0; simp [h0] at hP
            have hy : y = y' := mul_left_cancel₀ hb (by linear_combination hP - hQ)
            rw [hy]
          | ptInf =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, onLine, toVec,
              dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val] at hP hQ
            have hb0 : b = 0 := by linear_combination hQ
            simp [hb0] at hP
        | ptInf =>
          cases Q with
          | aff _ _ => simp at heq
          | inf _ =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, onLine, toVec,
              dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val] at hP hQ
            have hb0 : b = 0 := by linear_combination hP
            simp [hb0] at hQ
          | ptInf => rfl
      · intro u _
        rcases u with y | ⟨⟩
        · refine ⟨PG2.aff (-(b * y)) y, ?_, rfl⟩
          simp [onLine, toVec, dotProduct, Fin.sum_univ_three]
        · by_cases hb : b = 0
          · exact ⟨PG2.ptInf, by simp [hb, onLine, toVec, dotProduct, Fin.sum_univ_three], rfl⟩
          · refine ⟨PG2.inf (-b⁻¹), ?_, rfl⟩
            simp [onLine, toVec, dotProduct, Fin.sum_univ_three, mul_inv_cancel₀ hb]
    simpa [Fintype.card_sum] using hbij
  | aff a b =>
    by_cases hb : b = 0
    · by_cases ha : a = 0
      · subst ha; subst hb
        have hbij : (Finset.univ.filter fun P : PG2 K => onLine (PG2.aff 0 0) P).card =
            Fintype.card (K ⊕ Unit) := by
          refine Finset.card_bij (fun P _ =>
            match P with
            | PG2.inf y => Sum.inl y
            | PG2.ptInf => Sum.inr ()
            | PG2.aff _ _ => Sum.inr ()) ?_ ?_ ?_
          · intro P _; exact Finset.mem_univ _
          · intro P hP Q hQ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, onLine, toVec,
              dotProduct, Fin.sum_univ_three] at hP hQ
            cases P <;> cases Q <;> simp_all
          · intro u _
            rcases u with y | ⟨⟩
            · exact ⟨PG2.inf y, by simp [onLine, toVec, dotProduct, Fin.sum_univ_three], rfl⟩
            · exact ⟨PG2.ptInf, by simp [onLine, toVec, dotProduct, Fin.sum_univ_three], rfl⟩
        simpa [Fintype.card_sum] using hbij
      · subst hb
        have hbij : (Finset.univ.filter fun P : PG2 K => onLine (PG2.aff a 0) P).card =
            Fintype.card (K ⊕ Unit) := by
          refine Finset.card_bij (fun P _ =>
            match P with
            | PG2.aff _ y => Sum.inl y
            | PG2.ptInf => Sum.inr ()
            | PG2.inf _ => Sum.inr ()) ?_ ?_ ?_
          · intro P _; exact Finset.mem_univ _
          · intro P hP Q hQ heq
            cases P with
            | aff x y =>
              cases Q with
              | aff x' y' =>
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, onLine, toVec,
                  dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Matrix.cons_val] at hP hQ
                simp only [Sum.inl.injEq] at heq; subst heq
                have hx : x = x' := mul_left_cancel₀ ha (by linear_combination hP - hQ)
                rw [hx]
              | inf _ => simp at heq
              | ptInf => simp at heq
            | inf _ =>
              simp [onLine, toVec, dotProduct, Fin.sum_univ_three, ha] at hP
            | ptInf =>
              cases Q with
              | aff _ _ => simp at heq
              | inf _ => simp [onLine, toVec, dotProduct, Fin.sum_univ_three, ha] at hQ
              | ptInf => rfl
          · intro u _
            rcases u with y | ⟨⟩
            · refine ⟨PG2.aff (-a⁻¹) y, ?_, rfl⟩
              simp [onLine, toVec, dotProduct, Fin.sum_univ_three, mul_inv_cancel₀ ha]
            · exact ⟨PG2.ptInf, by simp [onLine, toVec, dotProduct, Fin.sum_univ_three], rfl⟩
        simpa [Fintype.card_sum] using hbij
    · have hbij : (Finset.univ.filter fun P : PG2 K => onLine (PG2.aff a b) P).card =
          Fintype.card (K ⊕ Unit) := by
        refine Finset.card_bij (fun P _ =>
          match P with
          | PG2.aff x _ => Sum.inl x
          | PG2.inf _ => Sum.inr ()
          | PG2.ptInf => Sum.inr ()) ?_ ?_ ?_
        · intro P _; exact Finset.mem_univ _
        · intro P hP Q hQ heq
          cases P with
          | aff x y =>
            cases Q with
            | aff x' y' =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, onLine, toVec,
                dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val] at hP hQ
              simp only [Sum.inl.injEq] at heq; subst heq
              have hy : y = y' := mul_left_cancel₀ hb (by linear_combination hP - hQ)
              rw [hy]
            | inf _ => simp at heq
            | ptInf => simp at heq
          | inf y =>
            cases Q with
            | aff _ _ => simp at heq
            | inf y' =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, onLine, toVec,
                dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val] at hP hQ
              have hy : y = y' := mul_left_cancel₀ hb (by linear_combination hP - hQ)
              rw [hy]
            | ptInf => simp [onLine, toVec, dotProduct, Fin.sum_univ_three, hb] at hQ
          | ptInf => simp [onLine, toVec, dotProduct, Fin.sum_univ_three, hb] at hP
        · intro u _
          rcases u with x | ⟨⟩
          · refine ⟨PG2.aff x (-(1 + a * x) / b), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, onLine, toVec,
              dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            field_simp [hb]; ring
          · refine ⟨PG2.inf (-a / b), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, onLine, toVec,
              dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            field_simp [hb]; ring
      simpa [Fintype.card_sum] using hbij

/-! ### Action of `GL (Fin 3) K` on points and lines -/

def actPt {K : Type} [Field K] [DecidableEq K] (A : GL (Fin 3) K) (P : PG2 K) : PG2 K :=
  normalize (A.1.mulVec (toVec P))

def actLine {K : Type} [Field K] [DecidableEq K] (A : GL (Fin 3) K) (L : PG2 K) : PG2 K :=
  normalize ((A⁻¹.1)ᵀ.mulVec (toVec L))

lemma mulVec_ne_zero_of_GL {K : Type} [Field K] (A : GL (Fin 3) K) {v : Fin 3 → K} (hv : v ≠ 0) :
    A.1.mulVec v ≠ 0 := by
  intro h
  apply hv
  have h1 := congrArg A⁻¹.1.mulVec h
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact h1

lemma actPt_mul {K : Type} [Field K] [DecidableEq K] (A B : GL (Fin 3) K) (P : PG2 K) :
    actPt (A * B) P = actPt A (actPt B P) := by
  unfold actPt
  have hB : B.1.mulVec (toVec P) ≠ 0 := mulVec_ne_zero_of_GL B (toVec_ne_zero P)
  rw [toVec_normalize hB, Matrix.mulVec_smul,
    normalize_smul (inv_ne_zero (leadCoeff_ne_zero hB)), Matrix.mulVec_mulVec]
  rfl

lemma actPt_one {K : Type} [Field K] [DecidableEq K] (P : PG2 K) :
    actPt 1 P = P := by
  simp [actPt, normalize_toVec]

lemma actPt_injective {K : Type} [Field K] [DecidableEq K] (A : GL (Fin 3) K) :
    Function.Injective (actPt A) := by
  intro P Q h
  have h1 := congrArg (actPt A⁻¹) h
  rw [← actPt_mul, ← actPt_mul, inv_mul_cancel, actPt_one, actPt_one] at h1
  exact h1

lemma actPt_det3_eq_zero_iff {K : Type} [Field K] [DecidableEq K]
    (A : GL (Fin 3) K) (P Q R : PG2 K) :
    det3 (toVec (actPt A P)) (toVec (actPt A Q)) (toVec (actPt A R)) = 0 ↔
      det3 (toVec P) (toVec Q) (toVec R) = 0 := by
  unfold actPt
  have hP := mulVec_ne_zero_of_GL A (toVec_ne_zero P)
  have hQ := mulVec_ne_zero_of_GL A (toVec_ne_zero Q)
  have hR := mulVec_ne_zero_of_GL A (toVec_ne_zero R)
  rw [toVec_normalize hP, toVec_normalize hQ, toVec_normalize hR,
    det3_smul_left, det3_smul_mid, det3_smul_right, det3_mulVec]
  have hdet : A.1.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit |>.ne_zero
  simp [inv_ne_zero (leadCoeff_ne_zero hP), inv_ne_zero (leadCoeff_ne_zero hQ),
    inv_ne_zero (leadCoeff_ne_zero hR), hdet]

lemma onLine_actLine_actPt {K : Type} [Field K] [DecidableEq K]
    (A : GL (Fin 3) K) (L P : PG2 K) :
    onLine (actLine A L) (actPt A P) ↔ onLine L P := by
  unfold onLine actLine actPt
  have hP := mulVec_ne_zero_of_GL A (toVec_ne_zero P)
  have hL : (A⁻¹.1)ᵀ.mulVec (toVec L) ≠ 0 := by
    intro h
    apply toVec_ne_zero L
    have h1 := congrArg (A.1ᵀ.mulVec) h
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.inv_mul,
      Matrix.transpose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hdot : dotProduct ((A⁻¹.1)ᵀ.mulVec (toVec L)) (A.1.mulVec (toVec P)) =
      dotProduct (toVec L) (toVec P) := by
    rw [Matrix.dotProduct_mulVec]
    have hvec : Matrix.vecMul ((A⁻¹.1)ᵀ.mulVec (toVec L)) A.1 = toVec L := by
      have htr : Matrix.vecMul ((A⁻¹.1)ᵀ.mulVec (toVec L)) A.1 =
          A.1ᵀ.mulVec ((A⁻¹.1)ᵀ.mulVec (toVec L)) := by
        ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [htr, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.inv_mul,
        Matrix.transpose_one, Matrix.one_mulVec]
    rw [hvec]
  rw [toVec_normalize hL, toVec_normalize hP, smul_dotProduct, dotProduct_smul, hdot]
  simp only [smul_eq_mul, mul_eq_zero, inv_ne_zero (leadCoeff_ne_zero hL),
    inv_ne_zero (leadCoeff_ne_zero hP), false_or]

lemma exists_GL_actLine_inf {K : Type} [Field K] [DecidableEq K] (L : PG2 K) :
    ∃ A : GL (Fin 3) K, actLine A lineAtInf = L := by
  have hGL_of_det : ∀ M : Matrix (Fin 3) (Fin 3) K, M.det ≠ 0 →
      ∃ A : GL (Fin 3) K, A⁻¹.1ᵀ = M := fun M hdet => by
    have hMt : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det Mᵀ).mpr (isUnit_iff_ne_zero.mpr hMt)
    refine ⟨U⁻¹, ?_⟩
    simp [hU]
  cases L with
  | aff a b =>
    let M : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; a, 1, 0; b, 0, 1]
    have hdet : M.det ≠ 0 := by simp [M, Matrix.det_fin_three]
    obtain ⟨A, hA⟩ := hGL_of_det M hdet
    refine ⟨A, ?_⟩
    unfold actLine
    rw [hA]
    have hm : M.mulVec (toVec lineAtInf) = toVec (PG2.aff a b) := by
      ext i; fin_cases i <;> simp [M, lineAtInf, toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hm, normalize_toVec]
  | inf b =>
    let M : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 1, 0, 0; b, 0, 1]
    have hdet : M.det ≠ 0 := by simp [M, Matrix.det_fin_three]
    obtain ⟨A, hA⟩ := hGL_of_det M hdet
    refine ⟨A, ?_⟩
    unfold actLine
    rw [hA]
    have hm : M.mulVec (toVec lineAtInf) = toVec (PG2.inf b) := by
      ext i; fin_cases i <;> simp [M, lineAtInf, toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hm, normalize_toVec]
  | ptInf =>
    let M : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
    have hdet : M.det ≠ 0 := by simp [M, Matrix.det_fin_three]
    obtain ⟨A, hA⟩ := hGL_of_det M hdet
    refine ⟨A, ?_⟩
    unfold actLine
    rw [hA]
    have hm : M.mulVec (toVec lineAtInf) = toVec PG2.ptInf := by
      ext i; fin_cases i <;> simp [M, lineAtInf, toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hm, normalize_toVec]

/-! ### Ordered affine and projective `n`-arcs and double counting -/

def IsProjArc {K : Type} [Field K] {n : ℕ} (f : Fin n → PG2 K) : Prop :=
  Function.Injective f ∧
    ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      det3 (toVec (f i)) (toVec (f j)) (toVec (f k)) ≠ 0

def IsAffArc {K : Type} [Field K] {n : ℕ} (f : Fin n → K × K) : Prop :=
  Function.Injective f ∧
    ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      Matrix.det !![(1 : K), 1, 1; (f i).1, (f j).1, (f k).1; (f i).2, (f j).2, (f k).2] ≠ 0

instance instDecidableIsProjArc {K : Type} [Field K] [DecidableEq K] {n : ℕ} (f : Fin n → PG2 K) :
    Decidable (IsProjArc f) := by
  unfold IsProjArc Function.Injective
  infer_instance

instance instDecidableIsAffArc {K : Type} [Field K] [DecidableEq K] {n : ℕ} (f : Fin n → K × K) :
    Decidable (IsAffArc f) := by
  unfold IsAffArc Function.Injective
  infer_instance

def orderedAffArcs (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    Finset (Fin n → K × K) :=
  Finset.univ.filter IsAffArc

def orderedProjArcs (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    Finset (Fin n → PG2 K) :=
  Finset.univ.filter IsProjArc

private lemma card_filter_add_not {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := fun x _ => by
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

lemma factorial_mul_countArcs (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    n.factorial * countArcs K n = (orderedAffArcs K n).card := by
  classical
  unfold orderedAffArcs
  set S_arc := ((Finset.univ : Finset (K × K)).powersetCard n).filter fun S =>
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      Matrix.det !![(1 : K), 1, 1; a.1, b.1, c.1; a.2, b.2, c.2] ≠ 0
  have hS_eq : countArcs K n = S_arc.card := by
    unfold countArcs
    congr 1
    ext S
    simp [S_arc]
  rw [hS_eq]
  have hfiber : ∀ S ∈ S_arc,
      ((Finset.univ.filter IsAffArc).filter fun f : Fin n → K × K =>
        Finset.univ.image f = S).card = n.factorial := by
    intro S hS
    simp only [S_arc, Finset.mem_filter, Finset.mem_powersetCard] at hS
    have hcardS : S.card = n := hS.1.2
    have hdetS := hS.2
    have heq_set : ((Finset.univ.filter IsAffArc).filter fun f : Fin n → K × K =>
        Finset.univ.image f = S) =
        Finset.univ.filter (fun f : Fin n → K × K => Function.Injective f ∧ Finset.univ.image f = S) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hf, him⟩; exact ⟨hf.1, him⟩
      · intro ⟨hinj, him⟩
        refine ⟨⟨hinj, fun i j k hij hik hjk => ?_⟩, him⟩
        have hi : f i ∈ S := him ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
        have hj : f j ∈ S := him ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
        have hk : f k ∈ S := him ▸ Finset.mem_image_of_mem f (Finset.mem_univ k)
        exact hdetS (f i) hi (f j) hj (f k) hk (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk)
    rw [heq_set]
    have hequiv : Fintype.card (Fin n ≃ S) = n.factorial := by
      have eS : S ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardS])
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) eS),
        Fintype.card_perm, Fintype.card_fin]
    rw [← hequiv]
    refine Finset.card_bij (fun f hf =>
      Equiv.ofBijective (fun i => ⟨f i, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact hf.2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        constructor
        · intro i j hij
          exact hf.1 (congrArg Subtype.val hij)
        · rintro ⟨x, hx⟩
          rw [← hf.2, Finset.mem_image] at hx
          obtain ⟨i, _, hi⟩ := hx
          exact ⟨i, Subtype.ext hi⟩)) ?_ ?_ ?_
    · intro f _; exact Finset.mem_univ _
    · intro f _ g _ h
      funext i
      exact congrArg Subtype.val (Equiv.congr_fun h i)
    · intro e _
      refine ⟨fun i => (e i).1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i j hij => e.injective (Subtype.ext hij), ?_⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
      · exact Equiv.ext fun i => Subtype.ext rfl
  have hmaps : ∀ f ∈ Finset.univ.filter (IsAffArc (K := K) (n := n)),
      Finset.univ.image f ∈ S_arc := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [S_arc, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨by rw [Finset.card_image_of_injective _ hf.1, Finset.card_fin], ?_⟩
    intro a ha b hb c hc hab hac hbc
    rw [Finset.mem_image] at ha hb hc
    obtain ⟨i, _, rfl⟩ := ha
    obtain ⟨j, _, rfl⟩ := hb
    obtain ⟨k, _, rfl⟩ := hc
    exact hf.2 i j k (fun h => hab (congrArg f h)) (fun h => hac (congrArg f h))
      (fun h => hbc (congrArg f h))
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_disjoint_lines_of_projArc {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} {f : Fin n → PG2 K} (hf : IsProjArc f) :
    (Finset.univ.filter fun L : PG2 K => ∀ i : Fin n, ¬ onLine L (f i)).card +
      n * (Fintype.card K + 1) =
        Fintype.card K ^ 2 + Fintype.card K + 1 + n * (n - 1) / 2 := by
  have htotal : (Finset.univ.filter fun L : PG2 K => ∀ i : Fin n, ¬ onLine L (f i)).card +
      (Finset.univ.filter fun L : PG2 K => ∃ i : Fin n, onLine L (f i)).card =
        Fintype.card K ^ 2 + Fintype.card K + 1 := by
    have h1 := card_filter_add_not
      (Finset.univ : Finset (PG2 K)) (fun L => ∀ i : Fin n, ¬ onLine L (f i))
    have hneg : (Finset.univ.filter fun L : PG2 K => ¬ ∀ i : Fin n, ¬ onLine L (f i)) =
        Finset.univ.filter (fun L : PG2 K => ∃ i : Fin n, onLine L (f i)) := by
      ext L; simp
    rw [hneg, Finset.card_univ, card_PG2] at h1
    exact h1
  -- Every line meets f in at most 2 points (0, 1, or 2)
  let m : PG2 K → ℕ := fun L => (Finset.univ.filter fun i : Fin n => onLine L (f i)).card
  have hm_le : ∀ L : PG2 K, m L ≤ 2 := by
    intro L
    by_contra hgt
    push Not at hgt
    have h3 : 2 < (Finset.univ.filter fun i : Fin n => onLine L (f i)).card := hgt
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h3)
    rw [Finset.card_eq_three] at hs_card
    obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := hs_card
    have hi : onLine L (f i) := (Finset.mem_filter.mp (hs_sub (by simp))).2
    have hj : onLine L (f j) := (Finset.mem_filter.mp (hs_sub (by simp))).2
    have hk : onLine L (f k) := (Finset.mem_filter.mp (hs_sub (by simp))).2
    have hL : L = joinLine (f i) (f j) := line_unique (hf.1.ne hij) hi hj
    rw [hL, onLine_joinLine_iff (hf.1.ne hij)] at hk
    exact hf.2 i j k hij hik hjk hk
  -- Sum of m L = n * (q + 1)
  have hsum1 : ∑ L : PG2 K, m L = n * (Fintype.card K + 1) := by
    calc
      ∑ L : PG2 K, m L = ∑ L : PG2 K, ∑ i : Fin n, if onLine L (f i) then 1 else 0 := by
        refine Finset.sum_congr rfl fun L _ => by simp [m]
      _ = ∑ i : Fin n, ∑ L : PG2 K, if onLine L (f i) then 1 else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, (Finset.univ.filter fun L : PG2 K => onLine (f i) L).card := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.card_filter]
        congr 1; ext L; simp [onLine_comm]
      _ = ∑ _i : Fin n, (Fintype.card K + 1) :=
        Finset.sum_congr rfl fun i _ => card_points_onLine (f i)
      _ = n * (Fintype.card K + 1) := by simp
  -- Count secant lines (m L = 2): bijection with unordered pairs of Fin n
  have hsum2 : (Finset.univ.filter fun L : PG2 K => m L = 2).card = n * (n - 1) / 2 := by
    have hpair : ((Finset.univ : Finset (Fin n)).powersetCard 2).card = n * (n - 1) / 2 := by
      rw [Finset.card_powersetCard, Finset.card_fin, Nat.choose_two_right]
    rw [← hpair]
    refine Finset.card_bij (fun L _ => Finset.univ.filter fun i : Fin n => onLine L (f i))
      ?_ ?_ ?_
    · intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
      simp [Finset.mem_powersetCard, m] at hL ⊢
      exact hL
    · intro L₁ hL₁ L₂ hL₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, m] at hL₁
      rw [Finset.card_eq_two] at hL₁
      obtain ⟨i, j, hij, hset⟩ := hL₁
      have hi_mem : i ∈ ({i, j} : Finset (Fin n)) := by simp
      have hj_mem : j ∈ ({i, j} : Finset (Fin n)) := by simp
      have hi1 : onLine L₁ (f i) :=
        (Finset.mem_filter.mp (show i ∈ Finset.univ.filter (fun k : Fin n => onLine L₁ (f k)) from hset.symm ▸ hi_mem)).2
      have hj1 : onLine L₁ (f j) :=
        (Finset.mem_filter.mp (show j ∈ Finset.univ.filter (fun k : Fin n => onLine L₁ (f k)) from hset.symm ▸ hj_mem)).2
      have hset2 : (Finset.univ.filter fun k : Fin n => onLine L₂ (f k)) = {i, j} := heq.symm.trans hset
      have hi2 : onLine L₂ (f i) :=
        (Finset.mem_filter.mp (show i ∈ Finset.univ.filter (fun k : Fin n => onLine L₂ (f k)) from hset2.symm ▸ hi_mem)).2
      have hj2 : onLine L₂ (f j) :=
        (Finset.mem_filter.mp (show j ∈ Finset.univ.filter (fun k : Fin n => onLine L₂ (f k)) from hset2.symm ▸ hj_mem)).2
      rw [line_unique (hf.1.ne hij) hi1 hj1, line_unique (hf.1.ne hij) hi2 hj2]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rw [Finset.card_eq_two] at hs
      obtain ⟨i, j, hij, rfl⟩ := hs.2
      refine ⟨joinLine (f i) (f j), ?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun k : Fin n => onLine (joinLine (f i) (f j)) (f k)) = {i, j} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hk
            by_contra hne
            push Not at hne
            rw [onLine_joinLine_iff (hf.1.ne hij)] at hk
            exact hf.2 i j k hij (Ne.symm hne.1) (Ne.symm hne.2) hk
          · rintro (rfl | rfl)
            · exact onLine_joinLine_left (hf.1.ne hij)
            · exact onLine_joinLine_right (hf.1.ne hij)
        simp [m, hfilt, hij]
      · ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hk
          by_contra hne
          push Not at hne
          rw [onLine_joinLine_iff (hf.1.ne hij)] at hk
          exact hf.2 i j k hij (Ne.symm hne.1) (Ne.symm hne.2) hk
        · rintro (rfl | rfl)
          · exact onLine_joinLine_left (hf.1.ne hij)
          · exact onLine_joinLine_right (hf.1.ne hij)
  -- Pointwise identity for m L ∈ {0, 1, 2}: m L = (1 if m L ≥ 1 else 0) + (1 if m L = 2 else 0)
  have hpt : ∀ L : PG2 K, m L =
      (if ∃ i : Fin n, onLine L (f i) then 1 else 0) + (if m L = 2 then 1 else 0) := by
    intro L
    have hle := hm_le L
    have hex : (∃ i : Fin n, onLine L (f i)) ↔ 0 < m L := by
      simp [m, Finset.card_pos, Finset.Nonempty]
    by_cases h : ∃ i : Fin n, onLine L (f i)
    · have hpos := hex.mp h
      simp only [h, ↓reduceIte]
      split_ifs <;> omega
    · have hzero : m L = 0 := by have := mt hex.mpr h; omega
      simp only [h, ↓reduceIte, hzero]
      decide
  have hsum_split : ∑ L : PG2 K, m L =
      (Finset.univ.filter fun L : PG2 K => ∃ i : Fin n, onLine L (f i)).card +
      (Finset.univ.filter fun L : PG2 K => m L = 2).card := by
    calc
      ∑ L : PG2 K, m L = ∑ L : PG2 K,
          ((if ∃ i : Fin n, onLine L (f i) then 1 else 0) + (if m L = 2 then 1 else 0)) :=
        Finset.sum_congr rfl fun L _ => hpt L
      _ = (∑ L : PG2 K, if ∃ i : Fin n, onLine L (f i) then 1 else 0) +
          (∑ L : PG2 K, if m L = 2 then 1 else 0) := Finset.sum_add_distrib
      _ = _ := by rw [← Finset.card_filter, ← Finset.card_filter]
  omega

lemma card_projArcs_disjoint_line_eq_aff (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (n : ℕ) (L : PG2 K) :
    ((orderedProjArcs K n).filter fun f => ∀ i : Fin n, ¬ onLine L (f i)).card =
      (orderedAffArcs K n).card := by
  obtain ⟨A, hA⟩ := exists_GL_actLine_inf L
  refine Finset.card_bij
    (fun f hf i =>
      match actPt A⁻¹ (f i) with
      | PG2.aff x y => (x, y)
      | PG2.inf _ => (0, 0)
      | PG2.ptInf => (0, 0)) ?_ ?_ ?_
  · intro f hf
    simp only [orderedProjArcs, orderedAffArcs, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    have haff : ∀ i : Fin n, ∃ x y : K, actPt A⁻¹ (f i) = PG2.aff x y := by
      intro i
      rw [← not_onLine_inf_iff]
      intro hon
      have h1 : onLine (actLine A lineAtInf) (actPt A (actPt A⁻¹ (f i))) :=
        (onLine_actLine_actPt A lineAtInf _).mpr hon
      rw [hA, ← actPt_mul, mul_inv_cancel, actPt_one] at h1
      exact hf.2 i h1
    have hrec : ∀ i, PG2.aff (match actPt A⁻¹ (f i) with | PG2.aff x y => x | _ => 0)
        (match actPt A⁻¹ (f i) with | PG2.aff x y => y | _ => 0) = actPt A⁻¹ (f i) := by
      intro i; obtain ⟨x, y, hxy⟩ := haff i; simp [hxy]
    refine ⟨?_, ?_⟩
    · intro i j hij
      have h1 : actPt A⁻¹ (f i) = actPt A⁻¹ (f j) := by
        rw [← hrec i, ← hrec j]
        obtain ⟨x, y, hxy⟩ := haff i
        obtain ⟨x', y', hxy'⟩ := haff j
        simp only [hxy, hxy', Prod.mk.injEq] at hij ⊢
        rw [hij.1, hij.2]
      exact hf.1.1 (actPt_injective A⁻¹ h1)
    · intro i j k hij hik hjk
      have hdet := (actPt_det3_eq_zero_iff A⁻¹ (f i) (f j) (f k)).not.mpr
        (hf.1.2 i j k hij hik hjk)
      obtain ⟨xi, yi, hi⟩ := haff i
      obtain ⟨xj, yj, hj⟩ := haff j
      obtain ⟨xk, yk, hk⟩ := haff k
      simp only [hi, hj, hk] at hdet ⊢
      rwa [det3_aff (xi, yi) (xj, yj) (xk, yk)] at hdet
  · intro f hf g hg heq
    simp only [orderedProjArcs, Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
    ext i
    have haff_f : ∃ x y : K, actPt A⁻¹ (f i) = PG2.aff x y := by
      rw [← not_onLine_inf_iff]
      intro hon
      have h1 := (onLine_actLine_actPt A lineAtInf _).mpr hon
      rw [hA, ← actPt_mul, mul_inv_cancel, actPt_one] at h1
      exact hf.2 i h1
    have haff_g : ∃ x y : K, actPt A⁻¹ (g i) = PG2.aff x y := by
      rw [← not_onLine_inf_iff]
      intro hon
      have h1 := (onLine_actLine_actPt A lineAtInf _).mpr hon
      rw [hA, ← actPt_mul, mul_inv_cancel, actPt_one] at h1
      exact hg.2 i h1
    obtain ⟨xf, yf, hxf⟩ := haff_f
    obtain ⟨xg, yg, hxg⟩ := haff_g
    have hi := congrFun heq i
    simp only [hxf, hxg, Prod.mk.injEq] at hi
    apply actPt_injective A⁻¹
    rw [hxf, hxg, hi.1, hi.2]
  · intro g hg
    simp only [orderedProjArcs, orderedAffArcs, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    refine ⟨fun i => actPt A (PG2.aff (g i).1 (g i).2), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i j hij
      have h1 := actPt_injective A hij
      injection h1 with h1a h1b
      exact hg.1 (Prod.ext h1a h1b)
    · intro i j k hij hik hjk
      dsimp only
      rw [ne_eq, actPt_det3_eq_zero_iff, det3_aff]
      exact hg.2 i j k hij hik hjk
    · intro i hon
      rw [← hA, onLine_actLine_actPt] at hon
      exact (not_onLine_inf_iff _).mpr ⟨(g i).1, (g i).2, rfl⟩ hon
    · ext i <;> simp [← actPt_mul, inv_mul_cancel, actPt_one]

lemma proj_aff_double_count (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) :
    (Fintype.card K ^ 2 + Fintype.card K + 1) * (orderedAffArcs K n).card =
      (Fintype.card K ^ 2 + Fintype.card K + 1 + n * (n - 1) / 2 - n * (Fintype.card K + 1)) *
        (orderedProjArcs K n).card := by
  set q := Fintype.card K
  have hLHS : ∑ L : PG2 K, ((orderedProjArcs K n).filter fun f => ∀ i : Fin n, ¬ onLine L (f i)).card =
      (q ^ 2 + q + 1) * (orderedAffArcs K n).card := by
    calc
      ∑ L : PG2 K, ((orderedProjArcs K n).filter fun f => ∀ i : Fin n, ¬ onLine L (f i)).card
          = ∑ _L : PG2 K, (orderedAffArcs K n).card :=
            Finset.sum_congr rfl fun L _ => card_projArcs_disjoint_line_eq_aff K n L
      _ = Fintype.card (PG2 K) * (orderedAffArcs K n).card := by simp
      _ = (q ^ 2 + q + 1) * (orderedAffArcs K n).card := by rw [card_PG2]
  have hRHS : ∑ L : PG2 K, ((orderedProjArcs K n).filter fun f => ∀ i : Fin n, ¬ onLine L (f i)).card =
      (q ^ 2 + q + 1 + n * (n - 1) / 2 - n * (q + 1)) * (orderedProjArcs K n).card := by
    calc
      ∑ L : PG2 K, ((orderedProjArcs K n).filter fun f => ∀ i : Fin n, ¬ onLine L (f i)).card
          = ∑ L : PG2 K, ∑ f ∈ orderedProjArcs K n, if ∀ i : Fin n, ¬ onLine L (f i) then 1 else 0 := by
            refine Finset.sum_congr rfl fun L _ => by simp
      _ = ∑ f ∈ orderedProjArcs K n, ∑ L : PG2 K, if ∀ i : Fin n, ¬ onLine L (f i) then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ f ∈ orderedProjArcs K n, (Finset.univ.filter fun L : PG2 K => ∀ i : Fin n, ¬ onLine L (f i)).card := by
            refine Finset.sum_congr rfl fun f _ => by simp
      _ = ∑ _f ∈ orderedProjArcs K n, (q ^ 2 + q + 1 + n * (n - 1) / 2 - n * (q + 1)) := by
            refine Finset.sum_congr rfl fun f hf => ?_
            have h1 := card_disjoint_lines_of_projArc (Finset.mem_filter.mp hf).2
            change (Finset.univ.filter fun L : PG2 K => ∀ i : Fin n, ¬ onLine L (f i)).card +
              n * (q + 1) = q ^ 2 + q + 1 + n * (n - 1) / 2 at h1
            omega
      _ = (q ^ 2 + q + 1 + n * (n - 1) / 2 - n * (q + 1)) * (orderedProjArcs K n).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact hLHS.symm.trans hRHS

/-! ### `GL (Fin 3) K` cardinality and normalization of projective `n`-arcs (`n ≥ 4`) -/

lemma card_GL3 (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Fintype.card (GL (Fin 3) K) =
      (Fintype.card K ^ 3 - 1) * (Fintype.card K ^ 3 - Fintype.card K) *
        (Fintype.card K ^ 3 - Fintype.card K ^ 2) := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have h1 : Fintype.card (GL (Fin 3) K) =
      (Finset.univ.filter fun M : Matrix (Fin 3) (Fin 3) K => M.det ≠ 0).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun A => ⟨A.1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ((Matrix.isUnit_iff_isUnit_det A.1).mp A.isUnit).ne_zero⟩
        invFun := fun M =>
          ((Matrix.isUnit_iff_isUnit_det M.1).mpr
            (isUnit_iff_ne_zero.mpr (Finset.mem_filter.mp M.2).2)).unit
        left_inv := fun A => by ext i j; rfl
        right_inv := fun M => by ext i j; rfl }
  rw [h1]
  -- Biject invertible 3×3 matrices with triples of columns (u, v, w) having det3 u v w ≠ 0
  have hcol : (Finset.univ.filter fun M : Matrix (Fin 3) (Fin 3) K => M.det ≠ 0).card =
      (Finset.univ.filter fun p : (Fin 3 → K) × (Fin 3 → K) × (Fin 3 → K) =>
        det3 p.1 p.2.1 p.2.2 ≠ 0).card := by
    refine Finset.card_bij (fun M _ => (fun i => M i 0, fun i => M i 1, fun i => M i 2)) ?_ ?_ ?_
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      have heq : det3 (fun i => M i 0) (fun i => M i 1) (fun i => M i 2) = M.det := by
        unfold det3
        congr 1; ext i j; fin_cases j <;> rfl
      rwa [heq]
    · intro M _ N _ h
      simp only [Prod.mk.injEq] at h
      ext i j
      fin_cases j
      · exact congrFun h.1 i
      · exact congrFun h.2.1 i
      · exact congrFun h.2.2 i
    · rintro ⟨u, v, w⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨Matrix.of fun i j => ![u, v, w] j i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp
      · ext i <;> rfl
  rw [hcol]
  -- Count triples (u, v, w) with det3 u v w ≠ 0
  -- First fix u ≠ 0 (q^3 - 1 choices)
  -- Next fix v with cross3 u v ≠ 0 (q^3 - q choices, since cross3 u v = 0 iff v ∈ K·u)
  -- Finally fix w with dotProduct (cross3 u v) w ≠ 0 (q^3 - q^2 choices, since hyperplane has q^2 pts)
  have hcard_vec : Fintype.card (Fin 3 → K) = q ^ 3 := by simp [q]
  have hcard_w : ∀ (u v : Fin 3 → K), cross3 u v ≠ 0 →
      (Finset.univ.filter fun w : Fin 3 → K => det3 u v w ≠ 0).card = q ^ 3 - q ^ 2 := by
    intro u v hc
    set n := cross3 u v
    have hdot_eq : (Finset.univ.filter fun w : Fin 3 → K => det3 u v w ≠ 0).card +
        (Finset.univ.filter fun w : Fin 3 → K => dotProduct n w = 0).card = q ^ 3 := by
      have h := card_filter_add_not
        (Finset.univ : Finset (Fin 3 → K)) (fun w => dotProduct n w ≠ 0)
      have h1 : (Finset.univ.filter fun w : Fin 3 → K => det3 u v w ≠ 0) =
          Finset.univ.filter (fun w => dotProduct n w ≠ 0) := by
        ext w; simp [n, dot_cross3_eq_det3]
      have h2 : (Finset.univ.filter fun w : Fin 3 → K => ¬ dotProduct n w ≠ 0) =
          Finset.univ.filter (fun w => dotProduct n w = 0) := by
        ext w; simp
      rw [← h1, h2, Finset.card_univ, hcard_vec] at h
      exact h
    have hker : (Finset.univ.filter fun w : Fin 3 → K => dotProduct n w = 0).card = q ^ 2 := by
      have hex : ∃ i : Fin 3, n i ≠ 0 := Function.ne_iff.mp hc
      obtain ⟨i0, hi0⟩ := hex
      have hbij : (Finset.univ.filter fun w : Fin 3 → K => dotProduct n w = 0).card =
          Fintype.card (K × K) := by
        fin_cases i0
        · have hn0 : n 0 ≠ 0 := hi0
          refine Finset.card_bij (fun w _ => (w 1, w 2)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro w₁ h1 w₂ h2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dotProduct,
              Fin.sum_univ_three] at h1 h2
            simp only [Prod.mk.injEq] at heq
            ext i; fin_cases i
            · change w₁ 0 = w₂ 0
              exact mul_left_cancel₀ hn0 (by linear_combination h1 - h2 - n 1 * heq.1 - n 2 * heq.2)
            · exact heq.1
            · exact heq.2
          · rintro ⟨y, z⟩ _
            refine ⟨![-(n 1 * y + n 2 * z) / n 0, y, z], ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dotProduct,
              Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            field_simp [hn0]; ring
        · have hn1 : n 1 ≠ 0 := hi0
          refine Finset.card_bij (fun w _ => (w 0, w 2)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro w₁ h1 w₂ h2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dotProduct,
              Fin.sum_univ_three] at h1 h2
            simp only [Prod.mk.injEq] at heq
            ext i; fin_cases i
            · exact heq.1
            · change w₁ 1 = w₂ 1
              exact mul_left_cancel₀ hn1 (by linear_combination h1 - h2 - n 0 * heq.1 - n 2 * heq.2)
            · exact heq.2
          · rintro ⟨x, z⟩ _
            refine ⟨![x, -(n 0 * x + n 2 * z) / n 1, z], ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dotProduct,
              Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            field_simp [hn1]; ring
        · have hn2 : n 2 ≠ 0 := hi0
          refine Finset.card_bij (fun w _ => (w 0, w 1)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro w₁ h1 w₂ h2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dotProduct,
              Fin.sum_univ_three] at h1 h2
            simp only [Prod.mk.injEq] at heq
            ext i; fin_cases i
            · exact heq.1
            · exact heq.2
            · change w₁ 2 = w₂ 2
              exact mul_left_cancel₀ hn2 (by linear_combination h1 - h2 - n 0 * heq.1 - n 1 * heq.2)
          · rintro ⟨x, y⟩ _
            refine ⟨![x, y, -(n 0 * x + n 1 * y) / n 2], ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, dotProduct,
              Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            field_simp [hn2]; ring
      simpa [q, sq] using hbij
    omega
  have hcard_v : ∀ (u : Fin 3 → K), u ≠ 0 →
      (Finset.univ.filter fun v : Fin 3 → K => cross3 u v ≠ 0).card = q ^ 3 - q := by
    intro u hu
    have hsum := card_filter_add_not
      (Finset.univ : Finset (Fin 3 → K)) (fun v => cross3 u v ≠ 0)
    have hneg : (Finset.univ.filter fun v : Fin 3 → K => ¬ cross3 u v ≠ 0) =
        Finset.univ.filter (fun v => cross3 u v = 0) := by ext v; simp
    rw [hneg, Finset.card_univ, hcard_vec] at hsum
    have hline : (Finset.univ.filter fun v : Fin 3 → K => cross3 u v = 0).card = q := by
      have hbij : (Finset.univ.filter fun v : Fin 3 → K => cross3 u v = 0).card = Fintype.card K := by
        refine Finset.card_bij (fun v hv =>
          if h0 : v = 0 then (0 : K) else leadCoeff v / leadCoeff u) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro v₁ hv₁ v₂ hv₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
          have hlc_u := leadCoeff_ne_zero hu
          by_cases h1 : v₁ = 0 <;> by_cases h2 : v₂ = 0
          · rw [h1, h2]
          · simp only [h1, h2, ↓reduceDIte] at heq
            exact absurd (div_eq_zero_iff.mp heq.symm |>.resolve_right hlc_u) (leadCoeff_ne_zero h2)
          · simp only [h1, h2, ↓reduceDIte] at heq
            exact absurd (div_eq_zero_iff.mp heq |>.resolve_right hlc_u) (leadCoeff_ne_zero h1)
          · simp only [h1, h2, ↓reduceDIte] at heq
            have hlc_eq : leadCoeff v₁ = leadCoeff v₂ := by
              have := congrArg (· * leadCoeff u) heq
              simpa [div_mul_cancel₀ _ hlc_u] using this
            have hn1 : normalize v₁ = normalize u :=
              (normalize_eq_iff h1 hu).mpr (by
                obtain ⟨c, hc, hcu⟩ := (cross3_eq_zero_iff hu h1).mp hv₁
                exact ⟨c⁻¹, inv_ne_zero hc, by rw [hcu, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩)
            have hn2 : normalize v₂ = normalize u :=
              (normalize_eq_iff h2 hu).mpr (by
                obtain ⟨c, hc, hcu⟩ := (cross3_eq_zero_iff hu h2).mp hv₂
                exact ⟨c⁻¹, inv_ne_zero hc, by rw [hcu, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩)
            have ht1 := toVec_normalize h1
            have ht2 := toVec_normalize h2
            rw [hn1, ← hn2, ht2, hlc_eq] at ht1
            have hsm := congrArg (leadCoeff v₂ • ·) ht1
            have hveq : v₂ = v₁ := by
              simpa [smul_smul, mul_inv_cancel₀ (leadCoeff_ne_zero h2)] using hsm
            exact hveq.symm
        · intro c _
          refine ⟨c • u, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hc : c = 0
            · subst hc; ext i; fin_cases i <;> simp [cross3]
            · exact (cross3_eq_zero_iff hu (smul_ne_zero hc hu)).mpr
                ⟨c⁻¹, inv_ne_zero hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
          · by_cases hc : c = 0
            · subst hc; simp
            · have hcu : c • u ≠ 0 := smul_ne_zero hc hu
              simp only [hcu, ↓reduceDIte]
              have hlc : leadCoeff (c • u) = c * leadCoeff u := by
                unfold leadCoeff
                simp only [Pi.smul_apply, smul_eq_mul]
                have h0 : c * u 0 ≠ 0 ↔ u 0 ≠ 0 := by simp [hc]
                have h1 : c * u 1 ≠ 0 ↔ u 1 ≠ 0 := by simp [hc]
                by_cases hu0 : u 0 ≠ 0
                · rw [if_pos (h0.mpr hu0), if_pos hu0]
                · rw [if_neg (mt h0.mp hu0), if_neg hu0]
                  by_cases hu1 : u 1 ≠ 0
                  · rw [if_pos (h1.mpr hu1), if_pos hu1]
                  · rw [if_neg (mt h1.mp hu1), if_neg hu1]
              rw [hlc, mul_div_cancel_right₀ _ (leadCoeff_ne_zero hu)]
      simpa [q] using hbij
    omega
  have hcard_u : (Finset.univ.filter fun u : Fin 3 → K => u ≠ 0).card = q ^ 3 - 1 := by
    have h := card_filter_add_not
      (Finset.univ : Finset (Fin 3 → K)) (fun u => u ≠ 0)
    have h0 : (Finset.univ.filter fun u : Fin 3 → K => ¬ u ≠ 0) = {0} := by ext u; simp
    rw [h0, Finset.card_singleton, Finset.card_univ, hcard_vec] at h
    omega
  -- Sum over u, v, w
  have hsum : (Finset.univ.filter fun p : (Fin 3 → K) × (Fin 3 → K) × (Fin 3 → K) =>
      det3 p.1 p.2.1 p.2.2 ≠ 0).card =
      ∑ u ∈ Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0),
        ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → K => cross3 u v ≠ 0),
          (Finset.univ.filter fun w : Fin 3 → K => det3 u v w ≠ 0).card := by
    rw [Finset.card_filter]
    calc
      ∑ p : (Fin 3 → K) × (Fin 3 → K) × (Fin 3 → K), (if det3 p.1 p.2.1 p.2.2 ≠ 0 then 1 else 0)
          = ∑ u : Fin 3 → K, ∑ v : Fin 3 → K, ∑ w : Fin 3 → K, if det3 u v w ≠ 0 then 1 else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _
      _ = ∑ u ∈ Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0),
            ∑ v : Fin 3 → K, ∑ w : Fin 3 → K, if det3 u v w ≠ 0 then 1 else 0 := by
            rw [← Finset.sum_subset (Finset.filter_subset (fun u : Fin 3 → K => u ≠ 0) Finset.univ)]
            intro u _ hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu
            subst hu
            exact Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => by
              simp [det3_eq]
      _ = ∑ u ∈ Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0),
            ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → K => cross3 u v ≠ 0),
              ∑ w : Fin 3 → K, if det3 u v w ≠ 0 then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_subset (Finset.filter_subset (fun v : Fin 3 → K => cross3 u v ≠ 0) Finset.univ)]
            intro v _ hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
            exact Finset.sum_eq_zero fun w _ => by
              rw [← dot_cross3_eq_det3, hv, zero_dotProduct]; simp
      _ = _ := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
              (Finset.card_filter (fun w : Fin 3 → K => det3 u v w ≠ 0) Finset.univ).symm
  rw [hsum]
  calc
    ∑ u ∈ Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0),
        ∑ v ∈ Finset.univ.filter (fun v : Fin 3 → K => cross3 u v ≠ 0),
          (Finset.univ.filter fun w : Fin 3 → K => det3 u v w ≠ 0).card
        = ∑ u ∈ Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0),
            ∑ _v ∈ Finset.univ.filter (fun v : Fin 3 → K => cross3 u v ≠ 0), (q ^ 3 - q ^ 2) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv =>
            hcard_w u v (Finset.mem_filter.mp hv).2
    _ = ∑ u ∈ Finset.univ.filter (fun u : Fin 3 → K => u ≠ 0), (q ^ 3 - q) * (q ^ 3 - q ^ 2) := by
          refine Finset.sum_congr rfl fun u hu => by
            rw [Finset.sum_const, smul_eq_mul, hcard_v u (Finset.mem_filter.mp hu).2]
    _ = (q ^ 3 - 1) * ((q ^ 3 - q) * (q ^ 3 - q ^ 2)) := by
          rw [Finset.sum_const, smul_eq_mul, hcard_u]
    _ = (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2) := by ring

/-! ### Standard projective frame and sharp `GL₃ / Kˣ` normalization -/

def stdFrame {K : Type} [Zero K] [One K] : Fin 4 → PG2 K
  | 0 => PG2.aff 0 0
  | 1 => PG2.inf 0
  | 2 => PG2.ptInf
  | 3 => PG2.aff 1 1

def IsNormProjArc {K : Type} [Field K] {n : ℕ} (hn : 4 ≤ n) (f : Fin n → PG2 K) : Prop :=
  IsProjArc f ∧ ∀ i : Fin 4, f ⟨i.1, lt_of_lt_of_le i.2 hn⟩ = stdFrame i

instance instDecidableIsNormProjArc {K : Type} [Field K] [DecidableEq K] {n : ℕ} (hn : 4 ≤ n)
    (f : Fin n → PG2 K) : Decidable (IsNormProjArc hn f) := by
  unfold IsNormProjArc
  infer_instance

def normProjArcs (K : Type) [Field K] [Fintype K] [DecidableEq K] {n : ℕ} (hn : 4 ≤ n) :
    Finset (Fin n → PG2 K) :=
  Finset.univ.filter (IsNormProjArc hn)

lemma exists_GL_of_fourArc {K : Type} [Field K] [DecidableEq K]
    (P : Fin 4 → PG2 K) (hP : IsProjArc P) :
    ∃ A : GL (Fin 3) K, ∀ i : Fin 4, actPt A (stdFrame i) = P i := by
  let M : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun r j => ![toVec (P 0), toVec (P 1), toVec (P 2)] j r
  have hMdet : M.det ≠ 0 := hP.2 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hMdet)
  let c : Fin 3 → K := U⁻¹.1.mulVec (toVec (P 3))
  have hMc : M.mulVec c = toVec (P 3) := by
    rw [← hU]
    change U.1.mulVec (U⁻¹.1.mulVec (toVec (P 3))) = toVec (P 3)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  have hc_ne : ∀ j : Fin 3, c j ≠ 0 := by
    intro j hj
    have hP3 : toVec (P 3) = c 0 • toVec (P 0) + c 1 • toVec (P 1) + c 2 • toVec (P 2) := by
      rw [← hMc]
      ext r
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    fin_cases j
    · have hj0 : c 0 = 0 := hj
      have h0 : det3 (toVec (P 1)) (toVec (P 2)) (toVec (P 3)) = 0 := by
        rw [hP3, hj0, zero_smul, zero_add]
        simp only [det3_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact hP.2 1 2 3 (by decide) (by decide) (by decide) h0
    · have hj1 : c 1 = 0 := hj
      have h0 : det3 (toVec (P 0)) (toVec (P 2)) (toVec (P 3)) = 0 := by
        rw [hP3, hj1, zero_smul, add_zero]
        simp only [det3_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact hP.2 0 2 3 (by decide) (by decide) (by decide) h0
    · have hj2 : c 2 = 0 := hj
      have h0 : det3 (toVec (P 0)) (toVec (P 1)) (toVec (P 3)) = 0 := by
        rw [hP3, hj2, zero_smul, add_zero]
        simp only [det3_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact hP.2 0 1 3 (by decide) (by decide) (by decide) h0
  let Dmat : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal c
  have hDdet : Dmat.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    exact mul_ne_zero (mul_ne_zero (hc_ne 0) (hc_ne 1)) (hc_ne 2)
  obtain ⟨D, hD⟩ := (Matrix.isUnit_iff_isUnit_det Dmat).mpr (isUnit_iff_ne_zero.mpr hDdet)
  refine ⟨U * D, fun i => ?_⟩
  have hUD : (U * D).1 = M * Dmat := by simp [hU, hD]
  fin_cases i
  · change normalize ((U * D).1.mulVec (toVec (stdFrame 0))) = P 0
    rw [hUD, ← Matrix.mulVec_mulVec]
    have hv : (M.mulVec (Dmat.mulVec (toVec (stdFrame 0)))) = c 0 • toVec (P 0) := by
      ext r
      simp [M, Dmat, stdFrame, toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    rw [hv, normalize_smul (hc_ne 0), normalize_toVec]
  · change normalize ((U * D).1.mulVec (toVec (stdFrame 1))) = P 1
    rw [hUD, ← Matrix.mulVec_mulVec]
    have hv : (M.mulVec (Dmat.mulVec (toVec (stdFrame 1)))) = c 1 • toVec (P 1) := by
      ext r
      simp [M, Dmat, stdFrame, toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    rw [hv, normalize_smul (hc_ne 1), normalize_toVec]
  · change normalize ((U * D).1.mulVec (toVec (stdFrame 2))) = P 2
    rw [hUD, ← Matrix.mulVec_mulVec]
    have hv : (M.mulVec (Dmat.mulVec (toVec (stdFrame 2)))) = c 2 • toVec (P 2) := by
      ext r
      simp [M, Dmat, stdFrame, toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    rw [hv, normalize_smul (hc_ne 2), normalize_toVec]
  · change normalize ((U * D).1.mulVec (toVec (stdFrame 3))) = P 3
    rw [hUD, ← Matrix.mulVec_mulVec]
    have hv : Dmat.mulVec (toVec (stdFrame 3)) = c := by
      ext r; fin_cases r <;> simp [Dmat, stdFrame, toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hv, hMc, normalize_toVec]

lemma GL_fix_stdFrame_iff {K : Type} [Field K] [DecidableEq K] (A : GL (Fin 3) K) :
    (∀ i : Fin 4, actPt A (stdFrame i) = stdFrame i) ↔ ∃ c : Kˣ, A.1 = (c : K) • (1 : Matrix (Fin 3) (Fin 3) K) := by
  constructor
  · intro hfix
    have hcol : ∀ j : Fin 3, ∃ d : K, d ≠ 0 ∧ (fun r => A.1 r j) = d • toVec (stdFrame ⟨j.1, by omega⟩) := by
      intro j
      have hj : normalize (A.1.mulVec (toVec (stdFrame ⟨j.1, by omega⟩))) =
          normalize (toVec (stdFrame ⟨j.1, by omega⟩)) :=
        (hfix ⟨j.1, by omega⟩).trans (normalize_toVec _).symm
      rw [normalize_eq_iff (mulVec_ne_zero_of_GL A (toVec_ne_zero _)) (toVec_ne_zero _)] at hj
      obtain ⟨d, hd, hdj⟩ := hj
      refine ⟨d, hd, ?_⟩
      ext r
      have hr := congrFun hdj r
      fin_cases j <;>
        simpa [stdFrame, toVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hr
    obtain ⟨d0, hd0, h0⟩ := hcol 0
    obtain ⟨d1, hd1, h1⟩ := hcol 1
    obtain ⟨d2, hd2, h2⟩ := hcol 2
    have hdiag : ∀ r j : Fin 3, A.1 r j = if r = j then ![d0, d1, d2] j else 0 := by
      intro r j
      fin_cases j
      · have hr := congrFun h0 r
        fin_cases r <;> simpa [stdFrame, toVec] using hr
      · have hr := congrFun h1 r
        fin_cases r <;> simpa [stdFrame, toVec] using hr
      · have hr := congrFun h2 r
        fin_cases r <;> simpa [stdFrame, toVec] using hr
    have h3 : normalize (A.1.mulVec (toVec (stdFrame 3))) = normalize (toVec (stdFrame 3)) :=
      (hfix 3).trans (normalize_toVec _).symm
    rw [normalize_eq_iff (mulVec_ne_zero_of_GL A (toVec_ne_zero _)) (toVec_ne_zero _)] at h3
    obtain ⟨c, hc, hc3⟩ := h3
    have hmul3 : A.1.mulVec (toVec (stdFrame 3)) = ![d0, d1, d2] := by
      ext r
      fin_cases r <;> simp [Matrix.mulVec, dotProduct, hdiag, stdFrame, toVec]
    rw [hmul3] at hc3
    have hd0c : d0 = c := by simpa [stdFrame, toVec] using congrFun hc3 0
    have hd1c : d1 = c := by simpa [stdFrame, toVec] using congrFun hc3 1
    have hd2c : d2 = c := by simpa [stdFrame, toVec] using congrFun hc3 2
    refine ⟨Units.mk0 c hc, ?_⟩
    ext r j
    rw [hdiag r j, hd0c, hd1c, hd2c]
    fin_cases j <;> simp [Matrix.one_apply]
  · rintro ⟨c, hc⟩ i
    unfold actPt
    rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec, normalize_smul c.ne_zero, normalize_toVec]

lemma card_orderedProjArcs_eq_norm (K : Type) [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} (hn : 4 ≤ n) :
    (Fintype.card K - 1) * (orderedProjArcs K n).card =
      Fintype.card (GL (Fin 3) K) * (normProjArcs K hn).card := by
  let S : Finset (GL (Fin 3) K × (Fin n → PG2 K)) :=
    Finset.univ ×ˢ normProjArcs K hn
  let phi : GL (Fin 3) K × (Fin n → PG2 K) → (Fin n → PG2 K) :=
    fun p i => actPt p.1 (p.2 i)
  have hmaps : ∀ p ∈ S, phi p ∈ orderedProjArcs K n := by
    rintro ⟨A, g⟩ hp
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and, normProjArcs,
      Finset.mem_filter] at hp
    simp only [orderedProjArcs, Finset.mem_filter, Finset.mem_univ, true_and, phi]
    refine ⟨fun i j hij => hp.1.1 (actPt_injective A hij), fun i j k hij hik hjk => ?_⟩
    dsimp only
    rw [ne_eq, actPt_det3_eq_zero_iff]
    exact hp.1.2 i j k hij hik hjk
  have hfiber : ∀ f ∈ orderedProjArcs K n,
      (S.filter fun p => phi p = f).card = Fintype.card K - 1 := by
    intro f hf
    simp only [orderedProjArcs, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have h4 : IsProjArc (fun i : Fin 4 => f ⟨i.1, lt_of_lt_of_le i.2 hn⟩) := by
      refine ⟨fun i j hij => Fin.ext (congrArg (Fin.val : Fin n → ℕ) (hf.1 hij)),
        fun i j k hij hik hjk => hf.2 _ _ _
          (fun h => hij (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))
          (fun h => hik (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))
          (fun h => hjk (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))⟩
    obtain ⟨A0, hA0⟩ := exists_GL_of_fourArc _ h4
    have hcard_units : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K
    rw [← hcard_units]
    have hfix_p : ∀ p ∈ S.filter (fun p => phi p = f),
        ∀ i : Fin 4, actPt (A0⁻¹ * p.1) (stdFrame i) = stdFrame i := by
      intro p hp i
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and,
        normProjArcs] at hp
      have hfi : actPt p.1 (p.2 ⟨i.1, lt_of_lt_of_le i.2 hn⟩) = f ⟨i.1, lt_of_lt_of_le i.2 hn⟩ :=
        congrFun hp.2 ⟨i.1, lt_of_lt_of_le i.2 hn⟩
      calc
        actPt (A0⁻¹ * p.1) (stdFrame i) = actPt A0⁻¹ (actPt p.1 (stdFrame i)) := actPt_mul _ _ _
        _ = actPt A0⁻¹ (actPt p.1 (p.2 ⟨i.1, lt_of_lt_of_le i.2 hn⟩)) := by rw [hp.1.2 i]
        _ = actPt A0⁻¹ (f ⟨i.1, lt_of_lt_of_le i.2 hn⟩) := by rw [hfi]
        _ = actPt A0⁻¹ (actPt A0 (stdFrame i)) := by rw [hA0 i]
        _ = stdFrame i := by rw [← actPt_mul, inv_mul_cancel, actPt_one]
    refine Finset.card_bij
      (fun p hp => Classical.choose ((GL_fix_stdFrame_iff (A0⁻¹ * p.1)).mp (hfix_p p hp)))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p hp q hq heq
      have hp_spec : (A0⁻¹ * p.1).1 =
          ((Classical.choose ((GL_fix_stdFrame_iff (A0⁻¹ * p.1)).mp (hfix_p p hp)) : Kˣ) : K) • 1 :=
        Classical.choose_spec ((GL_fix_stdFrame_iff (A0⁻¹ * p.1)).mp (hfix_p p hp))
      have hq_spec : (A0⁻¹ * q.1).1 =
          ((Classical.choose ((GL_fix_stdFrame_iff (A0⁻¹ * q.1)).mp (hfix_p q hq)) : Kˣ) : K) • 1 :=
        Classical.choose_spec ((GL_fix_stdFrame_iff (A0⁻¹ * q.1)).mp (hfix_p q hq))
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and,
        normProjArcs] at hp hq
      rw [heq] at hp_spec
      have hA_eq : p.1 = q.1 := by
        have h1 : A0⁻¹ * p.1 = A0⁻¹ * q.1 := Units.ext (hp_spec.trans hq_spec.symm)
        exact mul_left_cancel h1
      have hg_eq : p.2 = q.2 := by
        ext i
        apply actPt_injective p.1
        have h1 : actPt p.1 (p.2 i) = f i := congrFun hp.2 i
        have h2 : actPt q.1 (q.2 i) = f i := congrFun hq.2 i
        rw [← hA_eq] at h2
        exact h1.trans h2.symm
      exact Prod.ext hA_eq hg_eq
    · intro c _
      let sc : GL (Fin 3) K :=
        ((Matrix.isUnit_iff_isUnit_det ((c : K) • (1 : Matrix (Fin 3) (Fin 3) K))).mpr (by
          rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
          exact isUnit_iff_ne_zero.mpr (pow_ne_zero 3 c.ne_zero))).unit
      have hsc_val : sc.1 = (c : K) • (1 : Matrix (Fin 3) (Fin 3) K) := rfl
      let A := A0 * sc
      let g : Fin n → PG2 K := fun i => actPt A⁻¹ (f i)
      have hmem : (A, g) ∈ S.filter (fun p => phi p = f) := by
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and,
          normProjArcs, phi]
        refine ⟨⟨⟨fun i j hij => hf.1 (actPt_injective A⁻¹ hij), fun i j k hij hik hjk => ?_⟩, ?_⟩, ?_⟩
        · dsimp only [g]
          rw [ne_eq, actPt_det3_eq_zero_iff]
          exact hf.2 i j k hij hik hjk
        · intro i
          have hfix_sc : actPt sc (stdFrame i) = stdFrame i :=
            (GL_fix_stdFrame_iff sc).mpr ⟨c, hsc_val⟩ i
          calc
            actPt A⁻¹ (f ⟨i.1, lt_of_lt_of_le i.2 hn⟩)
                = actPt A⁻¹ (actPt A0 (stdFrame i)) := by rw [hA0 i]
            _ = actPt A⁻¹ (actPt A0 (actPt sc (stdFrame i))) := by rw [hfix_sc]
            _ = actPt (A⁻¹ * (A0 * sc)) (stdFrame i) := by rw [← actPt_mul, ← actPt_mul, mul_assoc]
            _ = stdFrame i := by simp [A, actPt_one]
        · ext i
          show actPt A (actPt A⁻¹ (f i)) = f i
          rw [← actPt_mul, mul_inv_cancel, actPt_one]
      refine ⟨(A, g), hmem, ?_⟩
      have hspec : (A0⁻¹ * A).1 =
          ((Classical.choose ((GL_fix_stdFrame_iff (A0⁻¹ * A)).mp (hfix_p (A, g) hmem)) : Kˣ) : K) • 1 :=
        Classical.choose_spec ((GL_fix_stdFrame_iff (A0⁻¹ * A)).mp (hfix_p (A, g) hmem))
      have hval : (A0⁻¹ * A).1 = (c : K) • (1 : Matrix (Fin 3) (Fin 3) K) := by
        simp [A, hsc_val]
      have heqM := hval.symm.trans hspec
      have h00 := congrFun (congrFun heqM 0) 0
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      exact Units.ext h00.symm
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  simpa [S, Finset.card_product] using hsum.symm

/-! ### Extending a projective `n`-arc by one point -/

def extPoints {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (f : Fin n → PG2 K) : Finset (PG2 K) :=
  Finset.univ.filter fun P =>
    (∀ i : Fin n, P ≠ f i) ∧
    ∀ i j : Fin n, i ≠ j → det3 (toVec (f i)) (toVec (f j)) (toVec P) ≠ 0

lemma isProjArc_snoc_iff {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (f : Fin n → PG2 K) (hf : IsProjArc f) (P : PG2 K) :
    IsProjArc (Fin.snoc f P) ↔ P ∈ extPoints f := by
  simp only [extPoints, Finset.mem_filter, Finset.mem_univ, true_and, IsProjArc]
  constructor
  · intro ⟨hinj, hdet⟩
    refine ⟨fun i hP => ?_, fun i j hij => ?_⟩
    · have hEq : (Fin.snoc f P : Fin (n + 1) → PG2 K) (Fin.last n) =
          (Fin.snoc f P : Fin (n + 1) → PG2 K) i.castSucc := by
        rw [Fin.snoc_last, Fin.snoc_castSucc, hP]
      exact (Fin.castSucc_ne_last i) (hinj hEq).symm
    · have h := hdet i.castSucc j.castSucc (Fin.last n)
        (Fin.castSucc_injective n |>.ne hij) (Fin.castSucc_ne_last i) (Fin.castSucc_ne_last j)
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using h
  · intro ⟨hne, hdetP⟩
    refine ⟨?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h (hne j')
      · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h.symm (hne i')
        · simp only [Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hf.1 h)
    · intro i j k
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun hij _ _ => absurd rfl hij) (fun j' => ?_) j
        · refine Fin.lastCases (fun _ hik _ => absurd rfl hik) (fun k' _ _ hjk => ?_) k
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro h0
            have hjk' : j' ≠ k' := fun h => hjk (congrArg Fin.castSucc h)
            have h1 : det3 (toVec (f j')) (toVec (f k')) (toVec P) = 0 := by
              rw [det3_swap23, det3_swap12, neg_neg]
              exact h0
            exact hdetP j' k' hjk' h1
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.lastCases (fun _ _ hjk => absurd rfl hjk) (fun k' _ hik _ => ?_) k
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            intro h0
            have hik' : i' ≠ k' := fun h => hik (congrArg Fin.castSucc h)
            have h1 : det3 (toVec (f i')) (toVec (f k')) (toVec P) = 0 := by
              rw [det3_swap23, neg_eq_zero]
              exact h0
            exact hdetP i' k' hik' h1
        · refine Fin.lastCases (fun hij _ _ => ?_) (fun k' hij hik hjk => ?_) k
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact hdetP i' j' (fun h => hij (congrArg Fin.castSucc h))
          · simp only [Fin.snoc_castSucc]
            exact hf.2 i' j' k' (fun h => hij (congrArg Fin.castSucc h))
              (fun h => hik (congrArg Fin.castSucc h)) (fun h => hjk (congrArg Fin.castSucc h))

lemma card_normProjArcs_succ (K : Type) [Field K] [Fintype K] [DecidableEq K]
    {n : ℕ} (hn : 4 ≤ n) :
    (normProjArcs K (le_trans hn (Nat.le_succ n))).card =
      ∑ f ∈ normProjArcs K hn, (extPoints f).card := by
  have hbij : (normProjArcs K (le_trans hn (Nat.le_succ n))).card =
      ((normProjArcs K hn).sigma fun f => extPoints f).card := by
    refine Finset.card_bij
      (fun g _ => ⟨fun i : Fin n => g i.castSucc, g (Fin.last n)⟩) ?_ ?_ ?_
    · intro g hg
      simp only [normProjArcs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sigma] at hg ⊢
      have hinit : IsNormProjArc hn (fun i : Fin n => g i.castSucc) := by
        refine ⟨⟨fun i j hij => Fin.castSucc_injective n (hg.1.1 hij),
          fun i j k hij hik hjk => hg.1.2 i.castSucc j.castSucc k.castSucc
            (Fin.castSucc_injective n |>.ne hij) (Fin.castSucc_injective n |>.ne hik)
            (Fin.castSucc_injective n |>.ne hjk)⟩, fun i => hg.2 i⟩
      have hsnoc : Fin.snoc (fun i : Fin n => g i.castSucc) (g (Fin.last n)) = g :=
        Fin.snoc_init_self g
      refine ⟨hinit, (isProjArc_snoc_iff _ hinit.1 _).mp (hsnoc.symm ▸ hg.1)⟩
    · intro g₁ _ g₂ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      have h1 : Fin.init g₁ = Fin.init g₂ := heq.1
      rw [← Fin.snoc_init_self g₁, ← Fin.snoc_init_self g₂, h1, heq.2]
    · rintro ⟨f, P⟩ hfp
      simp only [Finset.mem_sigma, normProjArcs, Finset.mem_filter, Finset.mem_univ,
        true_and] at hfp ⊢
      refine ⟨Fin.snoc f P, ⟨(isProjArc_snoc_iff f hfp.1.1 P).mpr hfp.2, ?_⟩, ?_⟩
      · intro i
        have hcast : (⟨i.1, lt_of_lt_of_le i.2 (le_trans hn (Nat.le_succ n))⟩ : Fin (n + 1)) =
            (⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin n).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
        exact hfp.1.2 i
      · ext : 1
        · funext i; simp [Fin.snoc_castSucc]
        · exact heq_of_eq (by simp [Fin.snoc_last])
  rw [hbij, Finset.card_sigma]

/-! ### Exact count of normalized `5`-arcs -/

lemma isProjArc_stdFrame {K : Type} [Field K] : IsProjArc (stdFrame (K := K)) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [stdFrame] at hij ⊢
  · intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hik
      | exact absurd rfl hjk
      | simp [stdFrame, toVec, det3_eq]

lemma det3_stdFrame_aff {K : Type} [Field K] {a b : K}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hab : a ≠ b)
    (i j : Fin 4) (hij : i ≠ j) :
    det3 (toVec (stdFrame i)) (toVec (stdFrame j)) (toVec (PG2.aff a b)) ≠ 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp only [stdFrame, toVec, det3_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val];
       intro h0;
       first
       | exact ha0 (by linear_combination -h0)
       | exact ha0 (by linear_combination h0)
       | exact ha1 (by linear_combination -h0)
       | exact ha1 (by linear_combination h0)
       | exact hb0 (by linear_combination -h0)
       | exact hb0 (by linear_combination h0)
       | exact hb1 (by linear_combination -h0)
       | exact hb1 (by linear_combination h0)
       | exact hab (by linear_combination -h0)
       | exact hab (by linear_combination h0)
       | exact one_ne_zero (by linear_combination h0)
       | exact one_ne_zero (by linear_combination -h0))

lemma card_normProjArcs_five (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (normProjArcs K (by decide : 4 ≤ 5)).card = (Fintype.card K - 2) * (Fintype.card K - 3) := by
  set q := Fintype.card K
  let S : Finset (K × K) := Finset.univ.filter fun p : K × K =>
    p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2
  have hS_card : S.card = (q - 2) * (q - 3) := by
    let A : Finset K := Finset.univ.filter fun a : K => a ≠ 0 ∧ a ≠ 1
    have hA : A.card = q - 2 := by
      have heq : A = Finset.univ \ ({0, 1} : Finset K) := by
        ext a; simp [A]
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair zero_ne_one]
    have hbij : S.card = (A.sigma fun a => Finset.univ.filter fun b : K => b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [S, A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
      · rintro ⟨a, b⟩ h
        simp only [S, A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact ⟨(a, b), ⟨h.1.1, h.1.2, h.2⟩, rfl⟩
    rw [hbij, Finset.card_sigma]
    have hinner : ∀ a ∈ A, (Finset.univ.filter fun b : K => b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b).card = q - 3 := by
      intro a ha
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have heq : (Finset.univ.filter fun b : K => b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b) =
          Finset.univ \ ({0, 1, a} : Finset K) := by
        ext b; simp [ne_comm]
      have hcard3 : ({0, 1, a} : Finset K).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm ha.2)]
        simp [zero_ne_one, ha.1.symm]
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard3]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hA]
  rw [← hS_card]
  have hnorm_eq : (normProjArcs K (by decide : 4 ≤ 5)).card = (extPoints (stdFrame (K := K))).card := by
    rw [card_normProjArcs_succ K (by decide : 4 ≤ 4)]
    have h4 : normProjArcs K (by decide : 4 ≤ 4) = {stdFrame} := by
      ext f
      simp only [normProjArcs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hf; ext i; exact hf.2 i
      · rintro rfl; exact ⟨isProjArc_stdFrame, fun _ => rfl⟩
    rw [h4, Finset.sum_singleton]
  rw [hnorm_eq]
  refine Finset.card_bij
    (fun P hP => match P with | PG2.aff a b => (a, b) | _ => (0, 0)) ?_ ?_ ?_
  · intro P hP
    simp only [extPoints, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    cases P with
    | ptInf => exact absurd rfl (hP.1 2)
    | inf y =>
      have h := hP.2 1 2 (by decide)
      simp [stdFrame, toVec, det3_eq] at h
    | aff a b =>
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have h01 := hP.2 0 1 (by decide)
      have h02 := hP.2 0 2 (by decide)
      have h03 := hP.2 0 3 (by decide)
      have h13 := hP.2 1 3 (by decide)
      have h23 := hP.2 2 3 (by decide)
      simp only [stdFrame, toVec, det3_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h01 h02 h03 h13 h23
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro ha; apply h02; rw [ha]; ring
      · intro ha; apply h23; rw [ha]; ring
      · intro hb; apply h01; rw [hb]; ring
      · intro hb; apply h13; rw [hb]; ring
      · intro hab; apply h03; rw [hab]; ring
  · intro P hP Q hQ heq
    simp only [extPoints, Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
    cases P with
    | ptInf => exact absurd rfl (hP.1 2)
    | inf y => have h := hP.2 1 2 (by decide); simp [stdFrame, toVec, det3_eq] at h
    | aff a b =>
      cases Q with
      | ptInf => exact absurd rfl (hQ.1 2)
      | inf y => have h := hQ.2 1 2 (by decide); simp [stdFrame, toVec, det3_eq] at h
      | aff a' b' =>
        simp only [Prod.mk.injEq] at heq
        rw [heq.1, heq.2]
  · rintro ⟨a, b⟩ hab
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    refine ⟨PG2.aff a b, ?_, rfl⟩
    simp only [extPoints, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i => ?_, fun i j hij =>
      det3_stdFrame_aff hab.1 hab.2.1 hab.2.2.1 hab.2.2.2.1 hab.2.2.2.2 i j hij⟩
    fin_cases i <;> simp [stdFrame, hab.1, hab.2.1, hab.2.2.1, hab.2.2.2.1]

/-! ### Secant-line multiplicity and exact extension counts for `5`-arcs and `6`-arcs -/

def onSecant {K : Type} [Field K] [DecidableEq K] {n : ℕ}
    (f : Fin n → PG2 K) (s : Finset (Fin n)) (P : PG2 K) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → onLine (joinLine (f i) (f j)) P

instance instDecidableOnSecant {K : Type} [Field K] [DecidableEq K] {n : ℕ}
    (f : Fin n → PG2 K) (s : Finset (Fin n)) (P : PG2 K) : Decidable (onSecant f s P) := by
  unfold onSecant; infer_instance

def secantsAt {K : Type} [Field K] [DecidableEq K] {n : ℕ}
    (f : Fin n → PG2 K) (P : PG2 K) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun s => onSecant f s P

lemma onSecant_pair_iff {K : Type} [Field K] [DecidableEq K] {n : ℕ}
    {f : Fin n → PG2 K} (hf : IsProjArc f) {i j : Fin n} (hij : i ≠ j) (P : PG2 K) :
    onSecant f {i, j} P ↔ onLine (joinLine (f i) (f j)) P := by
  constructor
  · intro h; exact h i (by simp) j (by simp) hij
  · intro h a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact h
    · rw [joinLine_symm (hf.1.ne hij.symm)]; exact h
    · exact absurd rfl hab

lemma secantsAt_pairwise_disjoint {K : Type} [Field K] [DecidableEq K] {n : ℕ}
    {f : Fin n → PG2 K} (hf : IsProjArc f) {P : PG2 K} (hP : ∀ i : Fin n, P ≠ f i) :
    (secantsAt f P : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro s₁ hs₁ s₂ hs₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [Finset.mem_coe, secantsAt, Finset.mem_filter, Finset.mem_powersetCard] at hs₁ hs₂
  rw [Finset.card_eq_two] at hs₁ hs₂
  obtain ⟨a₁, b₁, hab₁, hs₁_eq⟩ := hs₁.1.2
  obtain ⟨a₂, b₂, hab₂, hs₂_eq⟩ := hs₂.1.2
  have hex1 : ∃ j₁ ∈ s₁, i ≠ j₁ := by
    rw [hs₁_eq] at hi₁ ⊢
    rcases Finset.mem_insert.mp hi₁ with rfl | h
    · exact ⟨b₁, by simp, hab₁⟩
    · rw [Finset.mem_singleton.mp h]; exact ⟨a₁, by simp, hab₁.symm⟩
  have hex2 : ∃ j₂ ∈ s₂, i ≠ j₂ := by
    rw [hs₂_eq] at hi₂ ⊢
    rcases Finset.mem_insert.mp hi₂ with rfl | h
    · exact ⟨b₂, by simp, hab₂⟩
    · rw [Finset.mem_singleton.mp h]; exact ⟨a₂, by simp, hab₂.symm⟩
  obtain ⟨j₁, hj₁, hij₁⟩ := hex1
  obtain ⟨j₂, hj₂, hij₂⟩ := hex2
  have hj₁₂ : j₁ ≠ j₂ := by
    intro heq; subst heq
    have hs1 : s₁ = {i, j₁} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [hs₁_eq] at hx hi₁ hj₁
        rcases Finset.mem_insert.mp hx with rfl | hx <;>
          rcases Finset.mem_insert.mp hi₁ with rfl | hi₁ <;>
          rcases Finset.mem_insert.mp hj₁ with rfl | hj₁ <;>
          simp_all
      · rw [Finset.card_pair hij₁, hs₁_eq, Finset.card_pair hab₁]
    have hs2 : s₂ = {i, j₁} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [hs₂_eq] at hx hi₂ hj₂
        rcases Finset.mem_insert.mp hx with rfl | hx <;>
          rcases Finset.mem_insert.mp hi₂ with rfl | hi₂ <;>
          rcases Finset.mem_insert.mp hj₂ with rfl | hj₂ <;>
          simp_all
      · rw [Finset.card_pair hij₁, hs₂_eq, Finset.card_pair hab₂]
    exact hne (hs1.trans hs2.symm)
  have h1 : onLine (joinLine (f i) (f j₁)) P := hs₁.2 i hi₁ j₁ hj₁ hij₁
  have h2 : onLine (joinLine (f i) (f j₂)) P := hs₂.2 i hi₂ j₂ hj₂ hij₂
  have hL : joinLine (f i) (f j₁) = joinLine (f i) (f j₂) := by
    rw [line_unique (hP i) h1 (onLine_joinLine_left (hf.1.ne hij₁)),
      line_unique (hP i) h2 (onLine_joinLine_left (hf.1.ne hij₂))]
  have hon : onLine (joinLine (f i) (f j₁)) (f j₂) := hL ▸ onLine_joinLine_right (hf.1.ne hij₂)
  rw [onLine_joinLine_iff (hf.1.ne hij₁)] at hon
  exact hf.2 i j₁ j₂ hij₁ hij₂ hj₁₂ hon

lemma two_mul_card_secantsAt_le {K : Type} [Field K] [DecidableEq K] {n : ℕ}
    {f : Fin n → PG2 K} (hf : IsProjArc f) {P : PG2 K} (hP : ∀ i : Fin n, P ≠ f i) :
    2 * (secantsAt f P).card ≤ n := by
  have hdisj := secantsAt_pairwise_disjoint hf hP
  have hcard : ((secantsAt f P).biUnion id).card = ∑ s ∈ secantsAt f P, s.card :=
    Finset.card_biUnion hdisj
  have h2 : ∑ s ∈ secantsAt f P, s.card = 2 * (secantsAt f P).card := by
    calc
      ∑ s ∈ secantsAt f P, s.card = ∑ _s ∈ secantsAt f P, 2 :=
        Finset.sum_congr rfl fun s hs => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
      _ = 2 * (secantsAt f P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : ((secantsAt f P).biUnion id).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_fin] at hle
  omega

lemma secantsAt_eq_empty_iff {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    {f : Fin n → PG2 K} (hf : IsProjArc f) {P : PG2 K} (hP : ∀ i : Fin n, P ≠ f i) :
    (secantsAt f P).card = 0 ↔ P ∈ extPoints f := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp only [secantsAt, extPoints, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_powersetCard, Finset.subset_univ, not_and]
  constructor
  · intro h
    refine ⟨hP, fun i j hij hdet => ?_⟩
    have hmem : onSecant f {i, j} P :=
      (onSecant_pair_iff hf hij P).mpr ((onLine_joinLine_iff (hf.1.ne hij) P).mpr hdet)
    exact h {i, j} (Finset.card_pair hij) hmem
  · intro h s hs hon
    rw [Finset.card_eq_two] at hs
    obtain ⟨i, j, hij, rfl⟩ := hs
    have hon' := (onSecant_pair_iff hf hij P).mp hon
    rw [onLine_joinLine_iff (hf.1.ne hij) P] at hon'
    exact h.2 i j hij hon'

lemma sum_card_secantsAt {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    {f : Fin n → PG2 K} (hf : IsProjArc f) :
    ∑ P ∈ Finset.univ.filter (fun P : PG2 K => ∀ i : Fin n, P ≠ f i), (secantsAt f P).card =
      (n * (n - 1) / 2) * (Fintype.card K - 1) := by
  let U : Finset (PG2 K) := Finset.univ.filter fun P => ∀ i : Fin n, P ≠ f i
  let Pairs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hPairs : Pairs.card = n * (n - 1) / 2 := by
    rw [Finset.card_powersetCard, Finset.card_fin, Nat.choose_two_right]
  calc
    ∑ P ∈ U, (secantsAt f P).card
        = ∑ P ∈ U, ∑ s ∈ Pairs, if onSecant f s P then 1 else 0 := by
          refine Finset.sum_congr rfl fun P _ => by simp [secantsAt, Pairs]
    _ = ∑ s ∈ Pairs, ∑ P ∈ U, if onSecant f s P then 1 else 0 := Finset.sum_comm
    _ = ∑ _s ∈ Pairs, (Fintype.card K - 1) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.mem_powersetCard] at hs
          rw [Finset.card_eq_two] at hs
          obtain ⟨i, j, hij, rfl⟩ := hs.2
          rw [Finset.sum_boole, Nat.cast_id]
          let L := joinLine (f i) (f j)
          have hLcard := card_points_onLine L
          have hfilt : (U.filter fun P => onSecant f {i, j} P) =
              (Finset.univ.filter fun P : PG2 K => onLine L P) \ {f i, f j} := by
            ext P
            simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
              Finset.mem_insert, Finset.mem_singleton, not_or, onSecant_pair_iff hf hij]
            constructor
            · rintro ⟨hP, hon⟩; exact ⟨hon, hP i, hP j⟩
            · rintro ⟨hon, hPi, hPj⟩
              refine ⟨fun k hk => ?_, hon⟩
              subst hk
              by_cases hki : k = i
              · exact hPi (congrArg f hki)
              · by_cases hkj : k = j
                · exact hPj (congrArg f hkj)
                · rw [onLine_joinLine_iff (hf.1.ne hij)] at hon
                  exact hf.2 i j k hij (Ne.symm hki) (Ne.symm hkj) hon
          have hsub : ({f i, f j} : Finset (PG2 K)) ⊆ Finset.univ.filter fun P => onLine L P := by
            intro P hP
            simp only [Finset.mem_insert, Finset.mem_singleton] at hP
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, L]
            rcases hP with rfl | rfl
            · exact onLine_joinLine_left (hf.1.ne hij)
            · exact onLine_joinLine_right (hf.1.ne hij)
          rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hLcard, Finset.card_pair (hf.1.ne hij)]
          omega
    _ = (n * (n - 1) / 2) * (Fintype.card K - 1) := by
          rw [Finset.sum_const, smul_eq_mul, hPairs]

lemma sum_choose_two_secantsAt {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    {f : Fin n → PG2 K} (hf : IsProjArc f) :
    2 * ∑ P ∈ Finset.univ.filter (fun P : PG2 K => ∀ i : Fin n, P ≠ f i),
          (secantsAt f P).card.choose 2 =
      (n * (n - 1) / 2) * ((n - 2) * (n - 3) / 2) := by
  let U : Finset (PG2 K) := Finset.univ.filter fun P => ∀ i : Fin n, P ≠ f i
  let Pairs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  let DisjPairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Pairs ×ˢ Pairs).filter fun p => Disjoint p.1 p.2
  have hDisj_card : DisjPairs.card = (n * (n - 1) / 2) * ((n - 2) * (n - 3) / 2) := by
    have hbij : DisjPairs.card =
        (Pairs.sigma fun s => (Finset.univ \ s).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · rintro ⟨s₁, s₂⟩ hp
        simp only [DisjPairs, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.mem_sigma, Finset.subset_univ, true_and] at hp ⊢
        refine ⟨hp.1.1, ?_, hp.1.2⟩
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact Finset.disjoint_right.mp hp.2 hx
      · rintro ⟨s₁, s₂⟩ _ ⟨t₁, t₂⟩ _ h; cases h; rfl
      · rintro ⟨s₁, s₂⟩ h
        simp only [DisjPairs, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.mem_sigma, Finset.subset_univ, true_and] at h ⊢
        refine ⟨(s₁, s₂), ⟨⟨h.1, h.2.2⟩, Finset.disjoint_left.mpr fun x hx1 hx2 => ?_⟩, rfl⟩
        exact (Finset.mem_sdiff.mp (h.2.1 hx2)).2 hx1
    rw [hbij, Finset.card_sigma]
    have hinner : ∀ s ∈ Pairs, ((Finset.univ \ s).powersetCard 2).card = (n - 2) * (n - 3) / 2 := by
      intro s hs
      rw [Finset.mem_powersetCard] at hs
      rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        hs.2, Nat.choose_two_right, Nat.sub_sub]
    have hPairs : Pairs.card = n * (n - 1) / 2 := by
      rw [Finset.card_powersetCard, Finset.card_fin, Nat.choose_two_right]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hPairs]
  rw [← hDisj_card]
  -- Biject DisjPairs with {(P, s₁, s₂) | P ∈ U, s₁ ∈ secantsAt f P, s₂ ∈ secantsAt f P, s₁ ≠ s₂}
  have hLHS : 2 * ∑ P ∈ U, (secantsAt f P).card.choose 2 =
      (U.sigma fun P => ((secantsAt f P) ×ˢ (secantsAt f P)).filter fun q => q.1 ≠ q.2).card := by
    rw [Finset.card_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hoff : (((secantsAt f P) ×ˢ (secantsAt f P)).filter fun q => q.1 ≠ q.2).card =
        (secantsAt f P).card * ((secantsAt f P).card - 1) := by
      have htot : (((secantsAt f P) ×ˢ (secantsAt f P)).filter fun q => q.1 ≠ q.2).card +
          (((secantsAt f P) ×ˢ (secantsAt f P)).filter fun q => ¬ q.1 ≠ q.2).card =
          ((secantsAt f P) ×ˢ (secantsAt f P)).card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        have h1 : ∀ q ∈ (secantsAt f P) ×ˢ (secantsAt f P),
            (if q.1 ≠ q.2 then 1 else 0) + (if ¬ q.1 ≠ q.2 then 1 else 0) = 1 := fun q _ => by
          split_ifs <;> omega
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      have hdiag : (((secantsAt f P) ×ˢ (secantsAt f P)).filter fun q => ¬ q.1 ≠ q.2).card =
          (secantsAt f P).card := by
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq; exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
        · intro q₁ h₁ q₂ h₂ heq
          simp only [Finset.mem_filter, not_not] at h₁ h₂
          exact Prod.ext heq (h₁.2.symm.trans (heq.trans h₂.2))
        · intro s hs; exact ⟨(s, s), by simp [hs], rfl⟩
      rw [hdiag, Finset.card_product] at htot
      have hmul : (secantsAt f P).card * (secantsAt f P).card =
          (secantsAt f P).card * ((secantsAt f P).card - 1) + (secantsAt f P).card := by
        cases h : (secantsAt f P).card <;> simp [Nat.mul_succ, add_comm]
      omega
    rw [hoff, Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
  rw [hLHS]
  refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
  · rintro ⟨P, s₁, s₂⟩ hx
    simp only [Finset.mem_sigma, U, Finset.mem_filter, Finset.mem_product, secantsAt,
      DisjPairs, Pairs, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨⟨hx.2.1.1.1, hx.2.1.2.1⟩, ?_⟩
    exact secantsAt_pairwise_disjoint hf hx.1
      (Finset.mem_filter.mpr ⟨hx.2.1.1.1, hx.2.1.1.2⟩)
      (Finset.mem_filter.mpr ⟨hx.2.1.2.1, hx.2.1.2.2⟩) hx.2.2
  · rintro ⟨P₁, s₁, s₂⟩ hx₁ ⟨P₂, t₁, t₂⟩ hx₂ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [Finset.mem_sigma, U, Finset.mem_filter, Finset.mem_product, secantsAt,
      Finset.mem_univ, true_and, Finset.mem_powersetCard] at hx₁ hx₂
    have h1 := hx₁.2.1.1.1.2; rw [Finset.card_eq_two] at h1; obtain ⟨a₁, b₁, hab₁, hs1⟩ := h1
    have h2 := hx₁.2.1.2.1.2; rw [Finset.card_eq_two] at h2; obtain ⟨a₂, b₂, hab₂, hs2⟩ := h2
    have hdisj : Disjoint s₁ s₂ :=
      secantsAt_pairwise_disjoint hf hx₁.1
        (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr hx₁.2.1.1.1, hx₁.2.1.1.2⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr hx₁.2.1.2.1, hx₁.2.1.2.2⟩) hx₁.2.2
    have hLne : joinLine (f a₁) (f b₁) ≠ joinLine (f a₂) (f b₂) := by
      intro hLeq
      have hon : onLine (joinLine (f a₁) (f b₁)) (f a₂) :=
        hLeq ▸ onLine_joinLine_left (hf.1.ne hab₂)
      rw [onLine_joinLine_iff (hf.1.ne hab₁)] at hon
      have ha2_ne1 : a₁ ≠ a₂ := fun h => by
        have hm1 : a₁ ∈ s₁ := by rw [hs1]; simp
        have hm2 : a₁ ∈ s₂ := by rw [hs2, h]; simp
        exact Finset.disjoint_left.mp hdisj hm1 hm2
      have ha2_ne2 : b₁ ≠ a₂ := fun h => by
        have hm1 : b₁ ∈ s₁ := by rw [hs1]; simp
        have hm2 : b₁ ∈ s₂ := by rw [hs2, h]; simp
        exact Finset.disjoint_left.mp hdisj hm1 hm2
      exact hf.2 a₁ b₁ a₂ hab₁ ha2_ne1 ha2_ne2 hon
    have hP1 : onLine (joinLine (f a₁) (f b₁)) P₁ ∧ onLine (joinLine (f a₂) (f b₂)) P₁ :=
      ⟨(onSecant_pair_iff hf hab₁ P₁).mp (hs1 ▸ hx₁.2.1.1.2),
       (onSecant_pair_iff hf hab₂ P₁).mp (hs2 ▸ hx₁.2.1.2.2)⟩
    have hP2 : onLine (joinLine (f a₁) (f b₁)) P₂ ∧ onLine (joinLine (f a₂) (f b₂)) P₂ :=
      ⟨(onSecant_pair_iff hf hab₁ P₂).mp (hs1 ▸ hx₂.2.1.1.2),
       (onSecant_pair_iff hf hab₂ P₂).mp (hs2 ▸ hx₂.2.1.2.2)⟩
    obtain ⟨Q, _, hQuniq⟩ := exists_unique_meet hLne
    have hPeq : P₁ = P₂ := (hQuniq P₁ hP1).trans (hQuniq P₂ hP2).symm
    subst hPeq
    rfl
  · rintro ⟨s₁, s₂⟩ h
    simp only [DisjPairs, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
      Finset.subset_univ, true_and] at h
    have h1 := h.1.1; rw [Finset.card_eq_two] at h1; obtain ⟨a₁, b₁, hab₁, hs1⟩ := h1
    have h2 := h.1.2; rw [Finset.card_eq_two] at h2; obtain ⟨a₂, b₂, hab₂, hs2⟩ := h2
    have hLne : joinLine (f a₁) (f b₁) ≠ joinLine (f a₂) (f b₂) := by
      intro hLeq
      have hon : onLine (joinLine (f a₁) (f b₁)) (f a₂) :=
        hLeq ▸ onLine_joinLine_left (hf.1.ne hab₂)
      rw [onLine_joinLine_iff (hf.1.ne hab₁)] at hon
      have ha2_ne1 : a₁ ≠ a₂ := fun heq => by
        have hm1 : a₁ ∈ s₁ := by rw [hs1]; simp
        have hm2 : a₁ ∈ s₂ := by rw [hs2, heq]; simp
        exact Finset.disjoint_left.mp h.2 hm1 hm2
      have ha2_ne2 : b₁ ≠ a₂ := fun heq => by
        have hm1 : b₁ ∈ s₁ := by rw [hs1]; simp
        have hm2 : b₁ ∈ s₂ := by rw [hs2, heq]; simp
        exact Finset.disjoint_left.mp h.2 hm1 hm2
      exact hf.2 a₁ b₁ a₂ hab₁ ha2_ne1 ha2_ne2 hon
    obtain ⟨P, ⟨hP1, hP2⟩, _⟩ := exists_unique_meet hLne
    have hPU : P ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r hr
      subst hr
      have hr1 : r ∈ s₁ := by
        rw [hs1]; by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [onLine_joinLine_iff (hf.1.ne hab₁)] at hP1
        exact hf.2 a₁ b₁ r hab₁ (Ne.symm hnot.1) (Ne.symm hnot.2) hP1
      have hr2 : r ∈ s₂ := by
        rw [hs2]; by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rw [onLine_joinLine_iff (hf.1.ne hab₂)] at hP2
        exact hf.2 a₂ b₂ r hab₂ (Ne.symm hnot.1) (Ne.symm hnot.2) hP2
      exact Finset.disjoint_left.mp h.2 hr1 hr2
    have hsne : s₁ ≠ s₂ := by
      intro heq; subst heq
      have hm : a₁ ∈ s₁ := by rw [hs1]; simp
      exact Finset.disjoint_left.mp h.2 hm hm
    refine ⟨⟨P, (s₁, s₂)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, secantsAt,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    refine ⟨hPU, ⟨⟨⟨h.1.1, ?_⟩, ⟨h.1.2, ?_⟩⟩, hsne⟩⟩
    · rw [hs1]; exact (onSecant_pair_iff hf hab₁ P).mpr hP1
    · rw [hs2]; exact (onSecant_pair_iff hf hab₂ P).mpr hP2

lemma card_outside_projArc {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    {f : Fin n → PG2 K} (hf : IsProjArc f) :
    (Finset.univ.filter fun P : PG2 K => ∀ i : Fin n, P ≠ f i).card + n =
      Fintype.card K ^ 2 + Fintype.card K + 1 := by
  have heq : (Finset.univ.filter fun P : PG2 K => ∀ i : Fin n, P ≠ f i) =
      Finset.univ \ (Finset.univ.image f) := by
    ext P; simp [ne_comm]
  rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_PG2,
    Finset.card_image_of_injective _ hf.1, Finset.card_fin]
  have hle : n ≤ Fintype.card K ^ 2 + Fintype.card K + 1 := by
    calc
      n = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf.1, Finset.card_fin]
      _ ≤ (Finset.univ : Finset (PG2 K)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card K ^ 2 + Fintype.card K + 1 := by rw [Finset.card_univ, card_PG2]
  omega

lemma card_extPoints_five {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {f : Fin 5 → PG2 K} (hf : IsProjArc f) :
    ((extPoints f).card : ℤ) = (Fintype.card K : ℤ) ^ 2 - 9 * Fintype.card K + 21 := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let U : Finset (PG2 K) := Finset.univ.filter fun P => ∀ i : Fin 5, P ≠ f i
  have hU := card_outside_projArc hf
  have hsum1 := sum_card_secantsAt hf
  have hsum2 := sum_choose_two_secantsAt hf
  have hpt : ∀ P ∈ U, (if P ∈ extPoints f then 1 else 0) + (secantsAt f P).card =
      1 + (secantsAt f P).card.choose 2 := by
    intro P hP
    have hP' := (Finset.mem_filter.mp hP).2
    have hle : (secantsAt f P).card ≤ 2 := by
      have := two_mul_card_secantsAt_le hf hP'; omega
    have hiff := secantsAt_eq_empty_iff hf hP'
    by_cases hmem : P ∈ extPoints f
    · simp only [hmem, ↓reduceIte, hiff.mpr hmem]; decide
    · have hpos : 0 < (secantsAt f P).card := Nat.pos_of_ne_zero (mt hiff.mp hmem)
      simp only [hmem, ↓reduceIte]
      set m := (secantsAt f P).card
      interval_cases m <;> decide
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hext_sum : (∑ P ∈ U, if P ∈ extPoints f then 1 else 0) = (extPoints f).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext P
    simp only [Finset.mem_filter, U, extPoints, Finset.mem_univ, true_and]
    tauto
  rw [hext_sum] at hsum
  change (extPoints f).card + ∑ P ∈ U, (secantsAt f P).card =
    U.card + ∑ P ∈ U, (secantsAt f P).card.choose 2 at hsum
  change 2 * ∑ P ∈ U, (secantsAt f P).card.choose 2 = (5 * (5 - 1) / 2) * ((5 - 2) * (5 - 3) / 2) at hsum2
  have hsum2' : ∑ P ∈ U, (secantsAt f P).card.choose 2 = 15 := by omega
  have hsum1' : ∑ P ∈ U, (secantsAt f P).card = 10 * (q - 1) := by simpa [U, q] using hsum1
  have hU' : U.card + 5 = q ^ 2 + q + 1 := by simpa [U, q] using hU
  have hq1 : 1 ≤ q := by omega
  zify [hq1] at hsum hsum1' hsum2' hU'
  linarith

lemma card_normProjArcs_six (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ((normProjArcs K (by decide : 4 ≤ 6)).card : ℤ) =
      ((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) *
        ((Fintype.card K : ℤ) ^ 2 - 9 * Fintype.card K + 21) := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  rw [card_normProjArcs_succ K (by decide : 4 ≤ 5)]
  push_cast
  have hterm : ∀ f ∈ normProjArcs K (by decide : 4 ≤ 5),
      ((extPoints f).card : ℤ) = (q : ℤ) ^ 2 - 9 * q + 21 := fun f hf =>
    card_extPoints_five (Finset.mem_filter.mp hf).2.1
  have h5 : (normProjArcs K (by decide : 4 ≤ 5)).card = (q - 2) * (q - 3) :=
    card_normProjArcs_five K
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, h5]
  by_cases hq2 : q = 2
  · simp [hq2]
  · have hq3 : 3 ≤ q := by omega
    push_cast [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub hq3]
    ring

def tripleCount {K : Type} [Field K] [Fintype K] [DecidableEq K] (f : Fin 6 → PG2 K) : ℕ :=
  (Finset.univ.filter fun P : PG2 K => (∀ i : Fin 6, P ≠ f i) ∧ (secantsAt f P).card = 3).card

lemma card_extPoints_six {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {f : Fin 6 → PG2 K} (hf : IsProjArc f) :
    ((extPoints f).card : ℤ) + (tripleCount f : ℤ) =
      (Fintype.card K : ℤ) ^ 2 - 14 * Fintype.card K + 55 := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let U : Finset (PG2 K) := Finset.univ.filter fun P => ∀ i : Fin 6, P ≠ f i
  have hU := card_outside_projArc hf
  have hsum1 := sum_card_secantsAt hf
  have hsum2 := sum_choose_two_secantsAt hf
  have hpt : ∀ P ∈ U, (if P ∈ extPoints f then 1 else 0) + (secantsAt f P).card +
      (if (secantsAt f P).card = 3 then 1 else 0) = 1 + (secantsAt f P).card.choose 2 := by
    intro P hP
    have hP' := (Finset.mem_filter.mp hP).2
    have hle : (secantsAt f P).card ≤ 3 := by
      have := two_mul_card_secantsAt_le hf hP'; omega
    have hiff := secantsAt_eq_empty_iff hf hP'
    by_cases hmem : P ∈ extPoints f
    · simp only [hmem, ↓reduceIte, hiff.mpr hmem]; decide
    · have hpos : 0 < (secantsAt f P).card := Nat.pos_of_ne_zero (mt hiff.mp hmem)
      simp only [hmem, ↓reduceIte]
      set m := (secantsAt f P).card
      interval_cases m <;> decide
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hext_sum : (∑ P ∈ U, if P ∈ extPoints f then 1 else 0) = (extPoints f).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext P
    simp only [Finset.mem_filter, U, extPoints, Finset.mem_univ, true_and]
    tauto
  have htri_sum : (∑ P ∈ U, if (secantsAt f P).card = 3 then 1 else 0) = tripleCount f := by
    rw [Finset.sum_boole, Nat.cast_id]
    unfold tripleCount
    congr 1; ext P
    simp [U]
  rw [hext_sum, htri_sum] at hsum
  change (extPoints f).card + (∑ P ∈ U, (secantsAt f P).card) + tripleCount f =
    U.card + ∑ P ∈ U, (secantsAt f P).card.choose 2 at hsum
  change 2 * ∑ P ∈ U, (secantsAt f P).card.choose 2 = (6 * (6 - 1) / 2) * ((6 - 2) * (6 - 3) / 2) at hsum2
  have hsum2' : ∑ P ∈ U, (secantsAt f P).card.choose 2 = 45 := by omega
  have hsum1' : ∑ P ∈ U, (secantsAt f P).card = 15 * (q - 1) := by simpa [U, q] using hsum1
  have hU' : U.card + 6 = q ^ 2 + q + 1 := by simpa [U, q] using hU
  have hq1 : 1 ≤ q := by omega
  zify [hq1] at hsum hsum1' hsum2' hU'
  linarith

/-! ### Concurrent perfect matchings of `6`-arcs and characteristic-2 split -/

def IsConcMatching {K : Type} [Field K] [DecidableEq K] (f : Fin 6 → PG2 K) : Prop :=
  det3 (toVec (joinLine (f 0) (f 1))) (toVec (joinLine (f 2) (f 3)))
    (toVec (joinLine (f 4) (f 5))) = 0

instance instDecidableIsConcMatching {K : Type} [Field K] [DecidableEq K] (f : Fin 6 → PG2 K) :
    Decidable (IsConcMatching f) := by
  unfold IsConcMatching; infer_instance

lemma isConcMatching_iff_exists_point {K : Type} [Field K] [DecidableEq K]
    {f : Fin 6 → PG2 K} (hf : IsProjArc f) :
    IsConcMatching f ↔
      ∃ P : PG2 K, onLine (joinLine (f 0) (f 1)) P ∧
        onLine (joinLine (f 2) (f 3)) P ∧ onLine (joinLine (f 4) (f 5)) P := by
  have h01 : f 0 ≠ f 1 := hf.1.ne (by decide)
  have h23 : f 2 ≠ f 3 := hf.1.ne (by decide)
  have h45 : f 4 ≠ f 5 := hf.1.ne (by decide)
  have hLne : joinLine (f 0) (f 1) ≠ joinLine (f 2) (f 3) := by
    intro h
    have hon : onLine (joinLine (f 0) (f 1)) (f 2) := h ▸ onLine_joinLine_left h23
    rw [onLine_joinLine_iff h01] at hon
    exact hf.2 0 1 2 (by decide) (by decide) (by decide) hon
  set L01 := joinLine (f 0) (f 1)
  set L23 := joinLine (f 2) (f 3)
  set L45 := joinLine (f 4) (f 5)
  constructor
  · intro hdet
    refine ⟨joinLine L01 L23, (onLine_comm _ _).mp (onLine_joinLine_left hLne),
      (onLine_comm _ _).mp (onLine_joinLine_right hLne), ?_⟩
    rw [onLine_comm, onLine_joinLine_iff hLne]
    exact hdet
  · rintro ⟨P, h1, h2, h3⟩
    have hP : P = joinLine L01 L23 :=
      line_unique hLne ((onLine_comm _ _).mp h1) ((onLine_comm _ _).mp h2)
    rw [hP, onLine_comm, onLine_joinLine_iff hLne] at h3
    exact h3

def PerfectMatchings6 : Finset (Finset (Finset (Fin 6))) :=
  ((Finset.univ : Finset (Fin 6)).powersetCard 2).powersetCard 3 |>.filter fun M =>
    M.biUnion id = Finset.univ

lemma perfectMatching6_pairwiseDisjoint {M : Finset (Finset (Fin 6))} (hM : M ∈ PerfectMatchings6) :
    (M : Set (Finset (Fin 6))).PairwiseDisjoint id := by
  simp only [PerfectMatchings6, Finset.mem_filter, Finset.mem_powersetCard] at hM
  have hsum : ∑ s ∈ M, s.card = 6 := by
    calc
      ∑ s ∈ M, s.card = ∑ _s ∈ M, 2 :=
        Finset.sum_congr rfl fun s hs => (Finset.mem_powersetCard.mp (hM.1.1 hs)).2
      _ = 2 * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 6 := by rw [hM.1.2]
  have hbi : (M.biUnion id).card = ∑ s ∈ M, s.card := by
    rw [hM.2, Finset.card_univ, Fintype.card_fin, hsum]
  intro s₁ hs₁ s₂ hs₂ hne
  by_contra hnot
  rw [Function.onFun, Finset.not_disjoint_iff] at hnot
  obtain ⟨x, hx1, hx2⟩ := hnot
  have hlt : (s₁ ∪ s₂).card < s₁.card + s₂.card := by
    have h := Finset.card_union_add_card_inter s₁ s₂
    have hpos : 0 < (s₁ ∩ s₂).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
    omega
  have hM' : M = insert s₁ (insert s₂ (M.erase s₁ |>.erase s₂)) := by
    ext s; simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases h1 : s = s₁
    · subst h1; simp [Finset.mem_coe.mp hs₁]
    · by_cases h2 : s = s₂
      · subst h2; simp [Finset.mem_coe.mp hs₂]
      · simp [h1, h2]
  have hs12_not : s₁ ∉ insert s₂ ((M.erase s₁).erase s₂) := by simp [hne]
  have hs2_not : s₂ ∉ (M.erase s₁).erase s₂ := by simp
  have hle : (M.biUnion id).card < ∑ s ∈ M, s.card := by
    rw [hM', Finset.biUnion_insert, Finset.biUnion_insert, ← Finset.union_assoc,
      Finset.sum_insert hs12_not, Finset.sum_insert hs2_not, ← add_assoc]
    calc
      ((s₁ ∪ s₂) ∪ ((M.erase s₁).erase s₂).biUnion id).card
          ≤ (s₁ ∪ s₂).card + (((M.erase s₁).erase s₂).biUnion id).card := Finset.card_union_le _ _
      _ ≤ (s₁ ∪ s₂).card + ∑ s ∈ (M.erase s₁).erase s₂, s.card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ < s₁.card + s₂.card + ∑ s ∈ (M.erase s₁).erase s₂, s.card :=
          Nat.add_lt_add_right hlt _
  omega

lemma card_PerfectMatchings6 : PerfectMatchings6.card = 15 := by
  let S15 : Finset (Fin 6 × Fin 6) := Finset.univ.filter fun p : Fin 6 × Fin 6 =>
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 ∧ p.2 ≠ (if p.1 = 1 then 2 else 1)
  have hS15 : S15.card = 15 := by decide
  let mkM : Fin 6 × Fin 6 → Finset (Finset (Fin 6)) := fun p =>
    let a : Fin 6 := if p.1 = 1 then 2 else 1
    {{0, p.1}, {a, p.2}, Finset.univ \ {0, p.1, a, p.2}}
  rw [← hS15]
  symm
  refine Finset.card_bij (fun p _ => mkM p) ?_ ?_ ?_
  · intro p hp
    have hall : ∀ q ∈ S15, mkM q ∈ PerfectMatchings6 := by decide
    exact hall p hp
  · intro p hp q hq heq
    have hinj : ∀ a ∈ S15, ∀ b ∈ S15, mkM a = mkM b → a = b := by decide
    exact hinj p hp q hq heq
  · intro M hM
    have hdisj := perfectMatching6_pairwiseDisjoint hM
    simp only [PerfectMatchings6, Finset.mem_filter, Finset.mem_powersetCard] at hM
    have h0 : (0 : Fin 6) ∈ M.biUnion id := hM.2 ▸ Finset.mem_univ 0
    rw [Finset.mem_biUnion] at h0
    obtain ⟨s₁, hs₁M, h0s₁⟩ := h0
    have hs₁2 := (Finset.mem_powersetCard.mp (hM.1.1 hs₁M)).2
    rw [Finset.card_eq_two] at hs₁2
    obtain ⟨x₁, y₁, hxy₁, hs₁_eq⟩ := hs₁2
    have hb_ex : ∃ b : Fin 6, b ≠ 0 ∧ s₁ = {0, b} := by
      dsimp only [id] at h0s₁
      rw [hs₁_eq, Finset.mem_insert, Finset.mem_singleton] at h0s₁
      rcases h0s₁ with rfl | rfl
      · exact ⟨y₁, hxy₁.symm, hs₁_eq⟩
      · exact ⟨x₁, hxy₁, by rw [hs₁_eq, Finset.pair_comm]⟩
    obtain ⟨b, hb0, rfl⟩ := hb_ex
    let a : Fin 6 := if b = 1 then 2 else 1
    have ha0 : a ≠ 0 := by dsimp only [a]; split_ifs <;> decide
    have hab : a ≠ b := by
      dsimp only [a]; split_ifs with h
      · rw [h]; decide
      · exact Ne.symm h
    have ha_mem : a ∈ M.biUnion id := hM.2 ▸ Finset.mem_univ a
    rw [Finset.mem_biUnion] at ha_mem
    obtain ⟨s₂, hs₂M, has₂⟩ := ha_mem
    have hs₂_ne1 : s₂ ≠ {0, b} := by
      intro h; dsimp only [id] at has₂; rw [h] at has₂; simp [ha0, hab] at has₂
    have hdisj12 : Disjoint {0, b} s₂ := hdisj hs₁M hs₂M hs₂_ne1.symm
    have hs₂2 := (Finset.mem_powersetCard.mp (hM.1.1 hs₂M)).2
    rw [Finset.card_eq_two] at hs₂2
    obtain ⟨x₂, y₂, hxy₂, hs₂_eq⟩ := hs₂2
    have hc_ex : ∃ c : Fin 6, c ≠ a ∧ s₂ = {a, c} := by
      dsimp only [id] at has₂
      rw [hs₂_eq, Finset.mem_insert, Finset.mem_singleton] at has₂
      rcases has₂ with rfl | rfl
      · exact ⟨y₂, hxy₂.symm, hs₂_eq⟩
      · exact ⟨x₂, hxy₂, by rw [hs₂_eq, Finset.pair_comm]⟩
    obtain ⟨c, hca, rfl⟩ := hc_ex
    have hc0 : c ≠ 0 := fun h => by
      have h1 : (0 : Fin 6) ∈ ({0, b} : Finset (Fin 6)) := by simp
      have h2 : (0 : Fin 6) ∈ ({a, c} : Finset (Fin 6)) := by simp [h]
      exact Finset.disjoint_left.mp hdisj12 h1 h2
    have hcb : c ≠ b := fun h => by
      have h1 : b ∈ ({0, b} : Finset (Fin 6)) := by simp
      have h2 : b ∈ ({a, c} : Finset (Fin 6)) := by simp [h]
      exact Finset.disjoint_left.mp hdisj12 h1 h2
    have hpS15 : (b, c) ∈ S15 := by
      simp only [S15, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hb0, hc0, hcb, hca⟩
    have hM3 := hM.1.2
    rw [Finset.card_eq_three] at hM3
    obtain ⟨t₁, t₂, t₃, ht12, ht13, ht23, hMeq⟩ := hM3
    have hex3 : ∃ s₃ ∈ M, s₃ ≠ {0, b} ∧ s₃ ≠ {a, c} ∧ M = {{0, b}, {a, c}, s₃} := by
      have hcard_er : ((M.erase {0, b}).erase {a, c}).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs₂_ne1, hs₂M⟩),
          Finset.card_erase_of_mem hs₁M, hM.1.2]
      rw [Finset.card_eq_one] at hcard_er
      obtain ⟨s₃, hs₃_eq⟩ := hcard_er
      have hs₃_mem : s₃ ∈ (M.erase {0, b}).erase {a, c} := by rw [hs₃_eq]; simp
      simp only [Finset.mem_erase] at hs₃_mem
      refine ⟨s₃, hs₃_mem.2.2, hs₃_mem.2.1, hs₃_mem.1, ?_⟩
      ext s
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hs
        by_cases h1 : s = {0, b}
        · exact Or.inl h1
        · by_cases h2 : s = {a, c}
          · exact Or.inr (Or.inl h2)
          · right; right
            have : s ∈ (M.erase {0, b}).erase {a, c} :=
              Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hs⟩⟩
            rw [hs₃_eq, Finset.mem_singleton] at this
            exact this
      · rintro (rfl | rfl | rfl)
        · exact hs₁M
        · exact hs₂M
        · exact hs₃_mem.2.2
    obtain ⟨s₃, hs₃M, hs3_ne1, hs3_ne2, hM_eq⟩ := hex3
    have hdisj13 : Disjoint {0, b} s₃ := hdisj hs₁M hs₃M hs3_ne1.symm
    have hdisj23 : Disjoint {a, c} s₃ := hdisj hs₂M hs₃M hs3_ne2.symm
    have hs3_eq : s₃ = Finset.univ \ {0, b, a, c} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · intro hx
        refine ⟨fun h => Finset.disjoint_left.mp hdisj13 (by simp) (h ▸ hx),
          fun h => Finset.disjoint_left.mp hdisj13 (by simp) (h ▸ hx),
          fun h => Finset.disjoint_left.mp hdisj23 (by simp) (h ▸ hx),
          fun h => Finset.disjoint_left.mp hdisj23 (by simp) (h ▸ hx)⟩
      · rintro ⟨hx0, hxb, hxa, hxc⟩
        have hx_mem : x ∈ M.biUnion id := hM.2 ▸ Finset.mem_univ x
        rw [hM_eq] at hx_mem
        simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx_mem
        rcases hx_mem with (rfl | rfl) | (rfl | rfl) | hx3
        · exact absurd rfl hx0
        · exact absurd rfl hxb
        · exact absurd rfl hxa
        · exact absurd rfl hxc
        · exact hx3
    exact ⟨(b, c), hpS15, by simp only [mkM]; rw [← hs3_eq, hM_eq]⟩

lemma exists_perm_of_perfectMatching6 {M : Finset (Finset (Fin 6))} (hM : M ∈ PerfectMatchings6) :
    ∃ σ : Equiv.Perm (Fin 6), M = {{σ 0, σ 1}, {σ 2, σ 3}, {σ 4, σ 5}} := by
  simp only [PerfectMatchings6, Finset.mem_filter, Finset.mem_powersetCard] at hM
  rw [Finset.card_eq_three] at hM
  obtain ⟨s₁, s₂, s₃, _, _, _, hMeq⟩ := hM.1.2
  have hs1 : s₁.card = 2 := (Finset.mem_powersetCard.mp (hM.1.1 (by rw [hMeq]; simp))).2
  have hs2 : s₂.card = 2 := (Finset.mem_powersetCard.mp (hM.1.1 (by rw [hMeq]; simp))).2
  have hs3 : s₃.card = 2 := (Finset.mem_powersetCard.mp (hM.1.1 (by rw [hMeq]; simp))).2
  rw [Finset.card_eq_two] at hs1 hs2 hs3
  obtain ⟨a₁, b₁, _, rfl⟩ := hs1
  obtain ⟨a₂, b₂, _, rfl⟩ := hs2
  obtain ⟨a₃, b₃, _, rfl⟩ := hs3
  let g : Fin 6 → Fin 6 := ![a₁, b₁, a₂, b₂, a₃, b₃]
  have hsurj : Function.Surjective g := by
    intro x
    have hx : x ∈ M.biUnion id := hM.2 ▸ Finset.mem_univ x
    rw [hMeq] at hx
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  have hbij : Function.Bijective g := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨Equiv.ofBijective g hbij, ?_⟩
  exact hMeq

lemma sum_tripleCount_orderedProjArcs6 (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ∑ f ∈ orderedProjArcs K 6, tripleCount f =
      15 * ((orderedProjArcs K 6).filter IsConcMatching).card := by
  -- For any f ∈ orderedProjArcs K 6, tripleCount f = #{M ∈ PerfectMatchings6 | M's 3 lines concur}
  have htri_eq : ∀ f ∈ orderedProjArcs K 6,
      tripleCount f = (PerfectMatchings6.filter fun M =>
        ∃ P : PG2 K, (∀ i : Fin 6, P ≠ f i) ∧ ∀ s ∈ M, onSecant f s P).card := by
    intro f hf
    have hfa : IsProjArc f := (Finset.mem_filter.mp hf).2
    unfold tripleCount
    refine Finset.card_bij (fun P _ => secantsAt f P) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      have hdisj := secantsAt_pairwise_disjoint hfa hP.1
      have hbi : ((secantsAt f P).biUnion id).card = 6 := by
        rw [Finset.card_biUnion hdisj]
        calc
          ∑ s ∈ secantsAt f P, s.card = ∑ _s ∈ secantsAt f P, 2 :=
            Finset.sum_congr rfl fun s hs => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
          _ = 2 * (secantsAt f P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = 6 := by rw [hP.2]
      have hcov : (secantsAt f P).biUnion id = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hbi)
      simp only [Finset.mem_filter, PerfectMatchings6, Finset.mem_powersetCard]
      refine ⟨⟨⟨fun s hs => (Finset.mem_filter.mp hs).1, hP.2⟩, hcov⟩,
        P, hP.1, fun s hs => (Finset.mem_filter.mp hs).2⟩
    · intro P₁ hP₁ P₂ hP₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
      have hpos : 1 < (secantsAt f P₁).card := by omega
      obtain ⟨s₁, hs₁, s₂, hs₂, hsne⟩ := Finset.one_lt_card.mp hpos
      have hdisj := secantsAt_pairwise_disjoint hfa hP₁.1 hs₁ hs₂ hsne
      have hs1_2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs₁).1).2
      have hs2_2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs₂).1).2
      rw [Finset.card_eq_two] at hs1_2 hs2_2
      obtain ⟨a₁, b₁, hab₁, h1eq⟩ := hs1_2
      obtain ⟨a₂, b₂, hab₂, h2eq⟩ := hs2_2
      have hLne : joinLine (f a₁) (f b₁) ≠ joinLine (f a₂) (f b₂) := by
        intro hL
        have hon : onLine (joinLine (f a₁) (f b₁)) (f a₂) :=
          hL ▸ onLine_joinLine_left (hfa.1.ne hab₂)
        rw [onLine_joinLine_iff (hfa.1.ne hab₁)] at hon
        have ha1 : a₁ ≠ a₂ := fun h => by
          have hm1 : a₁ ∈ s₁ := by rw [h1eq]; simp
          have hm2 : a₁ ∈ s₂ := by rw [h2eq, h]; simp
          exact Finset.disjoint_left.mp hdisj hm1 hm2
        have hb1 : b₁ ≠ a₂ := fun h => by
          have hm1 : b₁ ∈ s₁ := by rw [h1eq]; simp
          have hm2 : b₁ ∈ s₂ := by rw [h2eq, h]; simp
          exact Finset.disjoint_left.mp hdisj hm1 hm2
        exact hfa.2 a₁ b₁ a₂ hab₁ ha1 hb1 hon
      have hP1a : onLine (joinLine (f a₁) (f b₁)) P₁ :=
        (onSecant_pair_iff hfa hab₁ P₁).mp (h1eq ▸ (Finset.mem_filter.mp hs₁).2)
      have hP1b : onLine (joinLine (f a₂) (f b₂)) P₁ :=
        (onSecant_pair_iff hfa hab₂ P₁).mp (h2eq ▸ (Finset.mem_filter.mp hs₂).2)
      have hs₁' : s₁ ∈ secantsAt f P₂ := heq ▸ hs₁
      have hs₂' : s₂ ∈ secantsAt f P₂ := heq ▸ hs₂
      have hP2a : onLine (joinLine (f a₁) (f b₁)) P₂ :=
        (onSecant_pair_iff hfa hab₁ P₂).mp (h1eq ▸ (Finset.mem_filter.mp hs₁').2)
      have hP2b : onLine (joinLine (f a₂) (f b₂)) P₂ :=
        (onSecant_pair_iff hfa hab₂ P₂).mp (h2eq ▸ (Finset.mem_filter.mp hs₂').2)
      obtain ⟨Q, _, hQ⟩ := exists_unique_meet hLne
      exact (hQ P₁ ⟨hP1a, hP1b⟩).trans (hQ P₂ ⟨hP2a, hP2b⟩).symm
    · intro M hM
      simp only [Finset.mem_filter, PerfectMatchings6, Finset.mem_powersetCard] at hM
      obtain ⟨P, hP, hMP⟩ := hM.2
      have hsub : M ⊆ secantsAt f P := fun s hs =>
        Finset.mem_filter.mpr ⟨hM.1.1.1 hs, hMP s hs⟩
      have hcard_le := two_mul_card_secantsAt_le hfa hP
      have hcard_ge : 3 ≤ (secantsAt f P).card := by
        rw [← hM.1.1.2]; exact Finset.card_le_card hsub
      have hcard_eq : (secantsAt f P).card = 3 := by omega
      have hMeq : secantsAt f P = M :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, hM.1.1.2])).symm
      exact ⟨P, by simp [hP, hcard_eq], hMeq⟩
  rw [Finset.sum_congr rfl htri_eq]
  -- Swap sums over f and M ∈ PerfectMatchings6
  calc
    ∑ f ∈ orderedProjArcs K 6, (PerfectMatchings6.filter fun M =>
        ∃ P : PG2 K, (∀ i : Fin 6, P ≠ f i) ∧ ∀ s ∈ M, onSecant f s P).card
        = ∑ f ∈ orderedProjArcs K 6, ∑ M ∈ PerfectMatchings6,
            if ∃ P : PG2 K, (∀ i : Fin 6, P ≠ f i) ∧ ∀ s ∈ M, onSecant f s P then 1 else 0 := by
          refine Finset.sum_congr rfl fun f _ => by simp
    _ = ∑ M ∈ PerfectMatchings6, ∑ f ∈ orderedProjArcs K 6,
            if ∃ P : PG2 K, (∀ i : Fin 6, P ≠ f i) ∧ ∀ s ∈ M, onSecant f s P then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ _M ∈ PerfectMatchings6, ((orderedProjArcs K 6).filter IsConcMatching).card := by
          refine Finset.sum_congr rfl fun M hM => ?_
          obtain ⟨σ, hσ⟩ := exists_perm_of_perfectMatching6 hM
          rw [Finset.sum_boole, Nat.cast_id]
          refine Finset.card_bij (fun f _ => f ∘ σ) ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, orderedProjArcs, Finset.mem_univ, true_and] at hf ⊢
            have hcomp : IsProjArc (f ∘ σ) :=
              ⟨hf.1.1.comp σ.injective, fun i j k hij hik hjk =>
                hf.1.2 (σ i) (σ j) (σ k) (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk)⟩
            refine ⟨hcomp, (isConcMatching_iff_exists_point hcomp).mpr ?_⟩
            obtain ⟨P, _, hP⟩ := hf.2
            refine ⟨P,
              (onSecant_pair_iff hf.1 (σ.injective.ne (by decide : (0 : Fin 6) ≠ 1)) P).mp
                (hP {σ 0, σ 1} (by rw [hσ]; simp)),
              (onSecant_pair_iff hf.1 (σ.injective.ne (by decide : (2 : Fin 6) ≠ 3)) P).mp
                (hP {σ 2, σ 3} (by rw [hσ]; simp)),
              (onSecant_pair_iff hf.1 (σ.injective.ne (by decide : (4 : Fin 6) ≠ 5)) P).mp
                (hP {σ 4, σ 5} (by rw [hσ]; simp))⟩
          · intro f _ g _ heq
            ext i
            have := congrFun heq (σ.symm i)
            simpa using this
          · intro g hg
            simp only [Finset.mem_filter, orderedProjArcs, Finset.mem_univ, true_and] at hg ⊢
            have hcomp : IsProjArc (g ∘ σ.symm) :=
              ⟨hg.1.1.comp σ.symm.injective, fun i j k hij hik hjk =>
                hg.1.2 (σ.symm i) (σ.symm j) (σ.symm k)
                  (σ.symm.injective.ne hij) (σ.symm.injective.ne hik) (σ.symm.injective.ne hjk)⟩
            obtain ⟨P, hP01, hP23, hP45⟩ := (isConcMatching_iff_exists_point hg.1).mp hg.2
            have hPne : ∀ i : Fin 6, P ≠ g (σ.symm i) := by
              intro i hi
              have h01' : g 0 ≠ g 1 := hg.1.1.ne (by decide)
              have h23' : g 2 ≠ g 3 := hg.1.1.ne (by decide)
              rw [hi] at hP01 hP23
              have h1 : σ.symm i = 0 ∨ σ.symm i = 1 := by
                by_contra hnot; push Not at hnot
                rw [onLine_joinLine_iff h01'] at hP01
                exact hg.1.2 0 1 (σ.symm i) (by decide) (Ne.symm hnot.1) (Ne.symm hnot.2) hP01
              have h2 : σ.symm i = 2 ∨ σ.symm i = 3 := by
                by_contra hnot; push Not at hnot
                rw [onLine_joinLine_iff h23'] at hP23
                exact hg.1.2 2 3 (σ.symm i) (by decide) (Ne.symm hnot.1) (Ne.symm hnot.2) hP23
              rcases h1 with h | h <;> rcases h2 with h' | h' <;> rw [h] at h' <;> simp at h'
            refine ⟨g ∘ σ.symm, ⟨hcomp, P, hPne, ?_⟩, by ext i; simp⟩
            intro s hs
            rw [hσ] at hs
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl | rfl
            · exact (onSecant_pair_iff hcomp (σ.injective.ne (by decide)) P).mpr (by simpa using hP01)
            · exact (onSecant_pair_iff hcomp (σ.injective.ne (by decide)) P).mpr (by simpa using hP23)
            · exact (onSecant_pair_iff hcomp (σ.injective.ne (by decide)) P).mpr (by simpa using hP45)
    _ = 15 * ((orderedProjArcs K 6).filter IsConcMatching).card := by
          rw [Finset.sum_const, smul_eq_mul, card_PerfectMatchings6]

lemma isConcMatching_actPt_iff {K : Type} [Field K] [DecidableEq K]
    (A : GL (Fin 3) K) {f : Fin 6 → PG2 K} (hf : IsProjArc f) :
    IsConcMatching (fun i => actPt A (f i)) ↔ IsConcMatching f := by
  have hfa : IsProjArc (fun i => actPt A (f i)) :=
    ⟨fun i j hij => hf.1 (actPt_injective A hij), fun i j k hij hik hjk => by
      dsimp only
      rw [ne_eq, actPt_det3_eq_zero_iff]; exact hf.2 i j k hij hik hjk⟩
  rw [isConcMatching_iff_exists_point hfa, isConcMatching_iff_exists_point hf]
  have hjoin : ∀ (P Q : PG2 K), P ≠ Q →
      joinLine (actPt A P) (actPt A Q) = actLine A (joinLine P Q) := fun P Q hPQ =>
    (line_unique ((actPt_injective A).ne hPQ)
      ((onLine_actLine_actPt A _ _).mpr (onLine_joinLine_left hPQ))
      ((onLine_actLine_actPt A _ _).mpr (onLine_joinLine_right hPQ))).symm
  constructor
  · rintro ⟨P, h1, h2, h3⟩
    refine ⟨actPt A⁻¹ P, ?_, ?_, ?_⟩
    · rw [← onLine_actLine_actPt A, ← hjoin _ _ (hf.1.ne (by decide)), ← actPt_mul,
        mul_inv_cancel, actPt_one]; exact h1
    · rw [← onLine_actLine_actPt A, ← hjoin _ _ (hf.1.ne (by decide)), ← actPt_mul,
        mul_inv_cancel, actPt_one]; exact h2
    · rw [← onLine_actLine_actPt A, ← hjoin _ _ (hf.1.ne (by decide)), ← actPt_mul,
        mul_inv_cancel, actPt_one]; exact h3
  · rintro ⟨P, h1, h2, h3⟩
    refine ⟨actPt A P, ?_, ?_, ?_⟩
    · rw [hjoin _ _ (hf.1.ne (by decide)), onLine_actLine_actPt]; exact h1
    · rw [hjoin _ _ (hf.1.ne (by decide)), onLine_actLine_actPt]; exact h2
    · rw [hjoin _ _ (hf.1.ne (by decide)), onLine_actLine_actPt]; exact h3

lemma card_concMatching_eq_norm (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (Fintype.card K - 1) * ((orderedProjArcs K 6).filter IsConcMatching).card =
      Fintype.card (GL (Fin 3) K) * ((normProjArcs K (by decide : 4 ≤ 6)).filter IsConcMatching).card := by
  let S : Finset (GL (Fin 3) K × (Fin 6 → PG2 K)) :=
    Finset.univ ×ˢ ((normProjArcs K (by decide : 4 ≤ 6)).filter IsConcMatching)
  let phi : GL (Fin 3) K × (Fin 6 → PG2 K) → (Fin 6 → PG2 K) := fun p i => actPt p.1 (p.2 i)
  have hmaps : ∀ p ∈ S, phi p ∈ (orderedProjArcs K 6).filter IsConcMatching := by
    rintro ⟨A, g⟩ hp
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter,
      normProjArcs, orderedProjArcs, phi] at hp ⊢
    refine ⟨⟨fun i j hij => hp.1.1.1 (actPt_injective A hij), fun i j k hij hik hjk => by
      dsimp only
      rw [ne_eq, actPt_det3_eq_zero_iff]; exact hp.1.1.2 i j k hij hik hjk⟩,
      (isConcMatching_actPt_iff A hp.1.1).mpr hp.2⟩
  have hfiber : ∀ f ∈ (orderedProjArcs K 6).filter IsConcMatching,
      (S.filter fun p => phi p = f).card = Fintype.card K - 1 := by
    intro f hf
    simp only [Finset.mem_filter, orderedProjArcs, Finset.mem_univ, true_and] at hf
    have h4 : IsProjArc (fun i : Fin 4 => f ⟨i.1, by omega⟩) :=
      ⟨fun i j hij => Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) (hf.1.1 hij)),
        fun i j k hij hik hjk => hf.1.2 _ _ _
          (fun h => hij (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)))
          (fun h => hik (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)))
          (fun h => hjk (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h)))⟩
    obtain ⟨A0, hA0⟩ := exists_GL_of_fourArc _ h4
    rw [← Fintype.card_units K]
    have hfix_p : ∀ p ∈ S.filter (fun p => phi p = f),
        ∀ i : Fin 4, actPt (A0⁻¹ * p.1) (stdFrame i) = stdFrame i := by
      intro p hp i
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and,
        normProjArcs] at hp
      have hfi : actPt p.1 (p.2 ⟨i.1, by omega⟩) = f ⟨i.1, by omega⟩ :=
        congrFun hp.2 ⟨i.1, by omega⟩
      calc
        actPt (A0⁻¹ * p.1) (stdFrame i) = actPt A0⁻¹ (actPt p.1 (stdFrame i)) := actPt_mul _ _ _
        _ = actPt A0⁻¹ (actPt p.1 (p.2 ⟨i.1, by omega⟩)) := by rw [hp.1.1.2 i]
        _ = actPt A0⁻¹ (f ⟨i.1, by omega⟩) := by rw [hfi]
        _ = actPt A0⁻¹ (actPt A0 (stdFrame i)) := by rw [hA0 i]
        _ = stdFrame i := by rw [← actPt_mul, inv_mul_cancel, actPt_one]
    refine Finset.card_bij
      (fun p hp => Classical.choose ((GL_fix_stdFrame_iff (A0⁻¹ * p.1)).mp (hfix_p p hp)))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p hp q hq heq
      have hp_spec : (A0⁻¹ * p.1).1 =
          ((Classical.choose ((GL_fix_stdFrame_iff (A0⁻¹ * p.1)).mp (hfix_p p hp)) : Kˣ) : K) • 1 :=
        Classical.choose_spec ((GL_fix_stdFrame_iff (A0⁻¹ * p.1)).mp (hfix_p p hp))
      have hq_spec : (A0⁻¹ * q.1).1 =
          ((Classical.choose ((GL_fix_stdFrame_iff (A0⁻¹ * q.1)).mp (hfix_p q hq)) : Kˣ) : K) • 1 :=
        Classical.choose_spec ((GL_fix_stdFrame_iff (A0⁻¹ * q.1)).mp (hfix_p q hq))
      simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and,
        normProjArcs] at hp hq
      rw [heq] at hp_spec
      have hA_eq : p.1 = q.1 := mul_left_cancel (Units.ext (hp_spec.trans hq_spec.symm))
      have hg_eq : p.2 = q.2 := by
        ext i; apply actPt_injective p.1
        have h1 : actPt p.1 (p.2 i) = f i := congrFun hp.2 i
        have h2 : actPt q.1 (q.2 i) = f i := congrFun hq.2 i
        rw [← hA_eq] at h2; exact h1.trans h2.symm
      exact Prod.ext hA_eq hg_eq
    · intro c _
      let sc : GL (Fin 3) K :=
        ((Matrix.isUnit_iff_isUnit_det ((c : K) • (1 : Matrix (Fin 3) (Fin 3) K))).mpr (by
          rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
          exact isUnit_iff_ne_zero.mpr (pow_ne_zero 3 c.ne_zero))).unit
      have hsc_val : sc.1 = (c : K) • (1 : Matrix (Fin 3) (Fin 3) K) := rfl
      let A := A0 * sc
      let g : Fin 6 → PG2 K := fun i => actPt A⁻¹ (f i)
      have hmem : (A, g) ∈ S.filter (fun p => phi p = f) := by
        simp only [Finset.mem_filter, S, Finset.mem_product, Finset.mem_univ, true_and,
          normProjArcs, phi]
        refine ⟨⟨⟨⟨fun i j hij => hf.1.1 (actPt_injective A⁻¹ hij), fun i j k hij hik hjk => by
          dsimp only [g]
          rw [ne_eq, actPt_det3_eq_zero_iff]; exact hf.1.2 i j k hij hik hjk⟩, ?_⟩,
          (isConcMatching_actPt_iff A⁻¹ hf.1).mpr hf.2⟩, ?_⟩
        · intro i
          have hfix_sc : actPt sc (stdFrame i) = stdFrame i :=
            (GL_fix_stdFrame_iff sc).mpr ⟨c, hsc_val⟩ i
          calc
            actPt A⁻¹ (f ⟨i.1, by omega⟩) = actPt A⁻¹ (actPt A0 (stdFrame i)) := by rw [hA0 i]
            _ = actPt A⁻¹ (actPt A0 (actPt sc (stdFrame i))) := by rw [hfix_sc]
            _ = actPt (A⁻¹ * (A0 * sc)) (stdFrame i) := by rw [← actPt_mul, ← actPt_mul, mul_assoc]
            _ = stdFrame i := by simp [A, actPt_one]
        · ext i
          show actPt A (actPt A⁻¹ (f i)) = f i
          rw [← actPt_mul, mul_inv_cancel, actPt_one]
      refine ⟨(A, g), hmem, ?_⟩
      have hspec : (A0⁻¹ * A).1 =
          ((Classical.choose ((GL_fix_stdFrame_iff (A0⁻¹ * A)).mp (hfix_p (A, g) hmem)) : Kˣ) : K) • 1 :=
        Classical.choose_spec ((GL_fix_stdFrame_iff (A0⁻¹ * A)).mp (hfix_p (A, g) hmem))
      have hval : (A0⁻¹ * A).1 = (c : K) • (1 : Matrix (Fin 3) (Fin 3) K) := by
        simp [A, hsc_val]
      have heqM := hval.symm.trans hspec
      have h00 := congrFun (congrFun heqM 0) 0
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      exact Units.ext h00.symm
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  simpa [S, Finset.card_product] using hsum.symm

def goodUV (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset (K × K) :=
  Finset.univ.filter fun p : K × K => p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2

def forbidUV {K : Type} [Field K] [DecidableEq K] (p : K × K) : Finset K :=
  {0, -p.1, -p.2, 1 - p.1, 1 - p.2}

def goodUVT (K : Type) [Field K] [Fintype K] [DecidableEq K] : Finset (K × K × K) :=
  Finset.univ.filter fun x : K × K × K =>
    (x.1, x.2.1) ∈ goodUV K ∧ x.2.2 ∉ forbidUV (x.1, x.2.1)

lemma card_normConcMatching_eq_goodUVT (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ((normProjArcs K (by decide : 4 ≤ 6)).filter IsConcMatching).card = (goodUVT K).card := by
  have hL01 : joinLine (stdFrame (K := K) 0) (stdFrame 1) = PG2.ptInf := by
    unfold joinLine stdFrame toVec cross3 normalize
    simp
  have hL23 : joinLine (stdFrame (K := K) 2) (stdFrame 3) = PG2.aff (-1) 0 := by
    unfold joinLine stdFrame toVec cross3 normalize
    simp
  have hnorm_aff : ∀ f ∈ normProjArcs K (by decide : 4 ≤ 6),
      ∀ idx : Fin 6, idx = 4 ∨ idx = 5 →
        ∃ a b : K, f idx = PG2.aff a b ∧ a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b := by
    intro f hf idx hidx
    simp only [normProjArcs, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hf0 : f 0 = stdFrame 0 := hf.2 0
    have hf1 : f 1 = stdFrame 1 := hf.2 1
    have hf2 : f 2 = stdFrame 2 := hf.2 2
    have hf3 : f 3 = stdFrame 3 := hf.2 3
    have hne2 : idx ≠ 2 := by rcases hidx with rfl | rfl <;> decide
    have hne0 : idx ≠ 0 := by rcases hidx with rfl | rfl <;> decide
    have hne1 : idx ≠ 1 := by rcases hidx with rfl | rfl <;> decide
    have hne3 : idx ≠ 3 := by rcases hidx with rfl | rfl <;> decide
    cases hP : f idx with
    | ptInf =>
      have : f idx = f 2 := by rw [hP, hf2]; rfl
      exact absurd (hf.1.1 this) hne2
    | inf y =>
      have h := hf.1.2 1 2 idx (by decide) hne1.symm hne2.symm
      rw [hf1, hf2, hP] at h
      simp [stdFrame, toVec, det3_eq] at h
    | aff a b =>
      have h01 := hf.1.2 0 1 idx (by decide) hne0.symm hne1.symm
      have h02 := hf.1.2 0 2 idx (by decide) hne0.symm hne2.symm
      have h03 := hf.1.2 0 3 idx (by decide) hne0.symm hne3.symm
      have h13 := hf.1.2 1 3 idx (by decide) hne1.symm hne3.symm
      have h23 := hf.1.2 2 3 idx (by decide) hne2.symm hne3.symm
      simp only [hf0, hf1, hf2, hf3, hP, stdFrame, toVec, det3_eq, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h01 h02 h03 h13 h23
      refine ⟨a, b, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro ha; apply h02; rw [ha]; ring
      · intro ha; apply h23; rw [ha]; ring
      · intro hb; apply h01; rw [hb]; ring
      · intro hb; apply h13; rw [hb]; ring
      · intro hab; apply h03; rw [hab]; ring
  have hconc_det : ∀ (a b c d : K), PG2.aff a b ≠ PG2.aff c d →
      (det3 (toVec (PG2.ptInf (K := K))) (toVec (PG2.aff (-1) 0))
        (toVec (joinLine (PG2.aff a b) (PG2.aff c d))) = 0 ↔
        (a - 1) * d = (c - 1) * b) := by
    intro a b c d hne
    have hc := cross3_ne_zero_of_ne hne
    unfold joinLine
    rw [toVec_normalize hc, det3_smul_right, mul_eq_zero,
      or_iff_right (inv_ne_zero (leadCoeff_ne_zero hc))]
    simp only [toVec, det3_eq, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor <;> intro h <;> linear_combination h
  refine Finset.card_bij
    (fun f hf =>
      match f 4, f 5 with
      | PG2.aff a b, PG2.aff _ d => (b⁻¹, a * b⁻¹, d⁻¹ - b⁻¹)
      | _, _ => (0, 0, 0)) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter] at hf
    obtain ⟨a, b, hf4, ha0, ha1, hb0, hb1, hab⟩ := hnorm_aff f hf.1 4 (Or.inl rfl)
    obtain ⟨c, d, hf5, hc0, hc1, hd0, hd1, hcd⟩ := hnorm_aff f hf.1 5 (Or.inr rfl)
    have hfa := (Finset.mem_filter.mp hf.1).2
    have hfa0 : f 0 = stdFrame 0 := hfa.2 0
    have hfa1 : f 1 = stdFrame 1 := hfa.2 1
    have hfa2 : f 2 = stdFrame 2 := hfa.2 2
    have hfa3 : f 3 = stdFrame 3 := hfa.2 3
    have hne45 : PG2.aff a b ≠ PG2.aff c d := by
      rw [← hf4, ← hf5]; exact hfa.1.1.ne (by decide)
    have hconc : (a - 1) * d = (c - 1) * b := by
      have hm : IsConcMatching f := hf.2
      unfold IsConcMatching at hm
      rw [hfa0, hfa1, hfa2, hfa3, hf4, hf5, hL01, hL23] at hm
      exact (hconc_det a b c d hne45).mp hm
    have hbd_ne : b ≠ d := by
      intro hbd
      subst hbd
      have hac : a = c := by
        have : (a - c) * b = 0 := by linear_combination hconc
        have := (mul_eq_zero.mp this).resolve_right hb0
        linear_combination this
      exact hne45 (by rw [hac])
    simp only [hf4, hf5, goodUVT, goodUV, forbidUV, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
    have hu0 : b⁻¹ ≠ 0 := inv_ne_zero hb0
    have hu1 : b⁻¹ ≠ 1 := fun h => hb1 (by have := congrArg Inv.inv h; simpa using this)
    have hv0 : a * b⁻¹ ≠ 0 := mul_ne_zero ha0 hu0
    have hv1 : a * b⁻¹ ≠ 1 := fun h => hab (by
      have h1 := congrArg (· * b) h
      rw [inv_mul_cancel_right₀ hb0, one_mul] at h1
      exact h1)
    have huv : b⁻¹ ≠ a * b⁻¹ := fun h => ha1 (by
      have h1 := congrArg (· * b) h
      rw [inv_mul_cancel₀ hb0, inv_mul_cancel_right₀ hb0] at h1
      exact h1.symm)
    have hv_shift : a * b⁻¹ + (d⁻¹ - b⁻¹) = c * d⁻¹ := by
      field_simp [hb0, hd0]
      linear_combination hconc
    refine ⟨⟨hu0, hu1, hv0, hv1, huv⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; apply hbd_ne
      have : d⁻¹ = b⁻¹ := by linear_combination h
      exact (inv_injective this).symm
    · intro h; apply inv_ne_zero hd0; linear_combination h
    · intro h; apply mul_ne_zero hc0 (inv_ne_zero hd0); linear_combination -hv_shift + h
    · intro h; apply hd1
      have h1 : d⁻¹ = 1 := by linear_combination h
      have := congrArg Inv.inv h1; simpa using this
    · intro h; apply hcd
      have h1 : c * d⁻¹ = 1 := by linear_combination -hv_shift + h
      have h2 := congrArg (· * d) h1
      rw [inv_mul_cancel_right₀ hd0, one_mul] at h2
      exact h2
  · intro f hf g hg heq
    simp only [Finset.mem_filter] at hf hg
    obtain ⟨af, bf, hf4, _, _, hbf0, _, _⟩ := hnorm_aff f hf.1 4 (Or.inl rfl)
    obtain ⟨cf, df, hf5, _, _, hdf0, _, _⟩ := hnorm_aff f hf.1 5 (Or.inr rfl)
    obtain ⟨ag, bg, hg4, _, _, hbg0, _, _⟩ := hnorm_aff g hg.1 4 (Or.inl rfl)
    obtain ⟨cg, dg, hg5, _, _, hdg0, _, _⟩ := hnorm_aff g hg.1 5 (Or.inr rfl)
    simp only [hf4, hf5, hg4, hg5, Prod.mk.injEq] at heq
    have hbf_eq : bf = bg := inv_injective heq.1
    have haf_eq : af = ag := by
      have h1 := congrArg (· * bf) heq.2.1
      rw [hbf_eq, inv_mul_cancel_right₀ hbg0, inv_mul_cancel_right₀ hbg0] at h1
      exact h1
    have hdf_eq : df = dg := inv_injective (by linear_combination heq.2.2 + heq.1)
    have hff := (Finset.mem_filter.mp hf.1).2
    have hfg := (Finset.mem_filter.mp hg.1).2
    have hff0 : f 0 = stdFrame 0 := hff.2 0
    have hff1 : f 1 = stdFrame 1 := hff.2 1
    have hff2 : f 2 = stdFrame 2 := hff.2 2
    have hff3 : f 3 = stdFrame 3 := hff.2 3
    have hfg0 : g 0 = stdFrame 0 := hfg.2 0
    have hfg1 : g 1 = stdFrame 1 := hfg.2 1
    have hfg2 : g 2 = stdFrame 2 := hfg.2 2
    have hfg3 : g 3 = stdFrame 3 := hfg.2 3
    have hcf_conc : (af - 1) * df = (cf - 1) * bf := by
      have hm := hf.2; unfold IsConcMatching at hm
      rw [hff0, hff1, hff2, hff3, hf4, hf5, hL01, hL23] at hm
      exact (hconc_det af bf cf df (by rw [← hf4, ← hf5]; exact hff.1.1.ne (by decide))).mp hm
    have hcg_conc : (ag - 1) * dg = (cg - 1) * bg := by
      have hm := hg.2; unfold IsConcMatching at hm
      rw [hfg0, hfg1, hfg2, hfg3, hg4, hg5, hL01, hL23] at hm
      exact (hconc_det ag bg cg dg (by rw [← hg4, ← hg5]; exact hfg.1.1.ne (by decide))).mp hm
    have hcf_eq : cf = cg := by
      rw [haf_eq, hbf_eq, hdf_eq] at hcf_conc
      have : (cf - cg) * bg = 0 := by linear_combination hcg_conc - hcf_conc
      have := (mul_eq_zero.mp this).resolve_right hbg0
      linear_combination this
    ext i
    fin_cases i
    · exact hff0.trans hfg0.symm
    · exact hff1.trans hfg1.symm
    · exact hff2.trans hfg2.symm
    · exact hff3.trans hfg3.symm
    · change f 4 = g 4; rw [hf4, hg4, haf_eq, hbf_eq]
    · change f 5 = g 5; rw [hf5, hg5, hcf_eq, hdf_eq]
  · rintro ⟨u, v, t⟩ hx
    simp only [goodUVT, goodUV, forbidUV, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rcases hx with ⟨⟨hu0, hu1, hv0, hv1, huv⟩, ht0, htu, htv, ht1u, ht1v⟩
    have hu'0 : u + t ≠ 0 := fun h => htu (by linear_combination h)
    have hu'1 : u + t ≠ 1 := fun h => ht1u (by linear_combination h)
    have hv'0 : v + t ≠ 0 := fun h => htv (by linear_combination h)
    have hv'1 : v + t ≠ 1 := fun h => ht1v (by linear_combination h)
    have huv' : u + t ≠ v + t := fun h => huv (by linear_combination h)
    let a := v / u; let b := u⁻¹
    let c := (v + t) / (u + t); let d := (u + t)⁻¹
    have ha0 : a ≠ 0 := div_ne_zero hv0 hu0
    have ha1 : a ≠ 1 := fun h => huv ((div_eq_one_iff_eq hu0).mp h).symm
    have hb0 : b ≠ 0 := inv_ne_zero hu0
    have hb1 : b ≠ 1 := fun h => hu1 (by dsimp only [b] at h; have := congrArg Inv.inv h; simpa using this)
    have hab : a ≠ b := fun h => hv1 (by
      have h1 := congrArg (· * u) h
      dsimp only [a, b] at h1
      rw [div_mul_cancel₀ _ hu0, inv_mul_cancel₀ hu0] at h1
      exact h1)
    have hc0 : c ≠ 0 := div_ne_zero hv'0 hu'0
    have hc1 : c ≠ 1 := fun h => huv' ((div_eq_one_iff_eq hu'0).mp h).symm
    have hd0 : d ≠ 0 := inv_ne_zero hu'0
    have hd1 : d ≠ 1 := fun h => hu'1 (by dsimp only [d] at h; have := congrArg Inv.inv h; simpa using this)
    have hcd : c ≠ d := fun h => hv'1 (by
      have h1 := congrArg (· * (u + t)) h
      dsimp only [c, d] at h1
      rw [div_mul_cancel₀ _ hu'0, inv_mul_cancel₀ hu'0] at h1
      exact h1)
    have hbd : b ≠ d := fun h => ht0 (by
      have := inv_injective h; linear_combination -this)
    let f : Fin 6 → PG2 K := ![stdFrame 0, stdFrame 1, stdFrame 2, stdFrame 3, PG2.aff a b, PG2.aff c d]
    have hconc_eq : (a - 1) * d = (c - 1) * b := by
      simp only [a, b, c, d]; field_simp [hu0, hu'0]; ring
    have hdet_045 : det3 (toVec (stdFrame (K := K) 0)) (toVec (PG2.aff a b)) (toVec (PG2.aff c d)) ≠ 0 := by
      have hval : det3 (toVec (stdFrame (K := K) 0)) (toVec (PG2.aff a b)) (toVec (PG2.aff c d)) =
          -t / (u * (u + t)) := by
        simp only [stdFrame, toVec, det3_eq, a, b, c, d, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        field_simp [hu0, hu'0]; ring
      rw [hval]
      exact div_ne_zero (neg_ne_zero.mpr ht0) (mul_ne_zero hu0 hu'0)
    have hdet_145 : det3 (toVec (stdFrame (K := K) 1)) (toVec (PG2.aff a b)) (toVec (PG2.aff c d)) ≠ 0 := by
      have hval : det3 (toVec (stdFrame (K := K) 1)) (toVec (PG2.aff a b)) (toVec (PG2.aff c d)) =
          t / (u * (u + t)) := by
        simp only [stdFrame, toVec, det3_eq, a, b, c, d, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        field_simp [hu0, hu'0]; ring
      rw [hval]
      exact div_ne_zero ht0 (mul_ne_zero hu0 hu'0)
    have hdet_245 : det3 (toVec (stdFrame (K := K) 2)) (toVec (PG2.aff a b)) (toVec (PG2.aff c d)) ≠ 0 := by
      have hval : det3 (toVec (stdFrame (K := K) 2)) (toVec (PG2.aff a b)) (toVec (PG2.aff c d)) =
          (u - v) * t / (u * (u + t)) := by
        simp only [stdFrame, toVec, det3_eq, a, b, c, d, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        field_simp [hu0, hu'0]; ring
      rw [hval]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr huv) ht0) (mul_ne_zero hu0 hu'0)
    have hdet_345 : det3 (toVec (stdFrame (K := K) 3)) (toVec (PG2.aff a b)) (toVec (PG2.aff c d)) ≠ 0 := by
      have hval : det3 (toVec (stdFrame (K := K) 3)) (toVec (PG2.aff a b)) (toVec (PG2.aff c d)) =
          (u - v) * t / (u * (u + t)) := by
        simp only [stdFrame, toVec, det3_eq, a, b, c, d, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        field_simp [hu0, hu'0]; ring
      rw [hval]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr huv) ht0) (mul_ne_zero hu0 hu'0)
    have hstd_lt : ∀ i : Fin 6, (hi : i.1 < 4) → f i = stdFrame ⟨i.1, hi⟩ := by
      intro i hi
      fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
    have hf4 : f 4 = PG2.aff a b := rfl
    have hf5 : f 5 = PG2.aff c d := rfl
    have hdet_ordered : ∀ i j k : Fin 6, i < j → j < k →
        det3 (toVec (f i)) (toVec (f j)) (toVec (f k)) ≠ 0 := by
      intro i j k hij hjk
      have hi4 : i.1 < 4 := by omega
      by_cases hk4 : k.1 < 4
      · have hj4 : j.1 < 4 := by omega
        rw [hstd_lt i hi4, hstd_lt j hj4, hstd_lt k hk4]
        exact isProjArc_stdFrame.2 ⟨i.1, hi4⟩ ⟨j.1, hj4⟩ ⟨k.1, hk4⟩
          (fun h => (ne_of_lt hij) (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)))
          (fun h => (ne_of_lt (lt_trans hij hjk)) (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)))
          (fun h => (ne_of_lt hjk) (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)))
      · by_cases hkeq4 : k = 4
        · subst hkeq4
          have hj4 : j.1 < 4 := by omega
          rw [hstd_lt i hi4, hstd_lt j hj4, hf4]
          exact det3_stdFrame_aff ha0 ha1 hb0 hb1 hab ⟨i.1, hi4⟩ ⟨j.1, hj4⟩
            (fun h => (ne_of_lt hij) (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)))
        · have hkeq5 : k = 5 := by ext; omega
          subst hkeq5
          by_cases hj4 : j.1 < 4
          · rw [hstd_lt i hi4, hstd_lt j hj4, hf5]
            exact det3_stdFrame_aff hc0 hc1 hd0 hd1 hcd ⟨i.1, hi4⟩ ⟨j.1, hj4⟩
              (fun h => (ne_of_lt hij) (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)))
          · have hjeq4 : j = 4 := by ext; omega
            subst hjeq4
            rw [hf4, hf5]
            have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
            rcases hi_cases with rfl | rfl | rfl | rfl
            · exact hdet_045
            · exact hdet_145
            · exact hdet_245
            · exact hdet_345
    have hdet_all : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
        det3 (toVec (f i)) (toVec (f j)) (toVec (f k)) ≠ 0 := by
      intro i j k hij hik hjk
      rcases lt_or_gt_of_ne hij with h1 | h1
      · rcases lt_or_gt_of_ne hjk with h2 | h2
        · exact hdet_ordered i j k h1 h2
        · rcases lt_or_gt_of_ne hik with h3 | h3
          · rw [det3_swap23]; exact neg_ne_zero.mpr (hdet_ordered i k j h3 h2)
          · rw [det3_swap23, det3_swap12]; simp [hdet_ordered k i j h3 h1]
      · rcases lt_or_gt_of_ne hik with h2 | h2
        · rw [det3_swap12]; exact neg_ne_zero.mpr (hdet_ordered j i k h1 h2)
        · rcases lt_or_gt_of_ne hjk with h3 | h3
          · rw [det3_swap12, det3_swap23]; simp [hdet_ordered j k i h3 h2]
          · rw [det3_swap12, det3_swap23, det3_swap12]; simp [hdet_ordered k j i h3 h1]
    have hne_std_aff : ∀ {x y : K}, x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 →
        ∀ i : Fin 4, stdFrame i ≠ PG2.aff x y := by
      intro x y hx0 hx1 hy0 hy1 i
      fin_cases i <;> simp [stdFrame, hx0.symm, hx1.symm, hy0.symm, hy1.symm]
    have hlt_ne : ∀ i j : Fin 6, i < j → f i ≠ f j := by
      intro i j hij
      by_cases hj4 : j.1 < 4
      · have hi4 : i.1 < 4 := by omega
        rw [hstd_lt i hi4, hstd_lt j hj4]
        exact isProjArc_stdFrame.1.ne
          (fun h => (ne_of_lt hij) (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)))
      · by_cases hjeq4 : j = 4
        · subst hjeq4
          have hi4 : i.1 < 4 := by omega
          rw [hstd_lt i hi4, hf4]
          exact hne_std_aff ha0 ha1 hb0 hb1 ⟨i.1, hi4⟩
        · have hjeq5 : j = 5 := by ext; omega
          subst hjeq5
          by_cases hi4 : i.1 < 4
          · rw [hstd_lt i hi4, hf5]
            exact hne_std_aff hc0 hc1 hd0 hd1 ⟨i.1, hi4⟩
          · have hieq4 : i = 4 := by ext; omega
            subst hieq4
            rw [hf4, hf5]
            intro h; injection h with _ h2; exact hbd h2
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt_ne i j h hij
      · exact hlt_ne j i h hij.symm
    refine ⟨f, ?_, ?_⟩
    · simp only [Finset.mem_filter, normProjArcs, Finset.mem_univ, true_and]
      refine ⟨⟨⟨hinj, hdet_all⟩, fun i => by fin_cases i <;> rfl⟩, ?_⟩
      unfold IsConcMatching
      change det3 (toVec (joinLine (stdFrame 0) (stdFrame 1)))
        (toVec (joinLine (stdFrame 2) (stdFrame 3)))
        (toVec (joinLine (PG2.aff a b) (PG2.aff c d))) = 0
      rw [hL01, hL23, hconc_det a b c d (by intro h; injection h with _ h2; exact hbd h2)]
      exact hconc_eq
    · change (b⁻¹, a * b⁻¹, d⁻¹ - b⁻¹) = (u, v, t)
      simp only [a, b, d, inv_inv, div_eq_mul_inv, mul_assoc,
        inv_mul_cancel₀ hu0, mul_one, add_sub_cancel_left]

lemma card_goodUVT (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ((goodUVT K).card : ℤ) =
      ((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) * ((Fintype.card K : ℤ) - 5) +
      if Odd (Fintype.card K) then 2 * ((Fintype.card K : ℤ) - 3)
      else 2 * ((Fintype.card K : ℤ) - 2) := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hsum_uvt : (goodUVT K).card = ∑ p ∈ goodUV K, (q - (forbidUV p).card) := by
    have h1 : (goodUVT K).card = ((goodUV K).sigma fun p => Finset.univ \ forbidUV p).card := by
      refine Finset.card_bij (fun x _ => ⟨(x.1, x.2.1), x.2.2⟩) ?_ ?_ ?_
      · rintro ⟨u, v, t⟩ hx
        simp only [goodUVT, Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · rintro ⟨u₁, v₁, t₁⟩ _ ⟨u₂, v₂, t₂⟩ _ h; cases h; rfl
      · rintro ⟨⟨u, v⟩, t⟩ h
        simp only [goodUVT, Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_univ, true_and] at h ⊢
        exact ⟨(u, v, t), h, rfl⟩
    rw [h1, Finset.card_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hGoodUV_card : (goodUV K).card = (q - 2) * (q - 3) := by
    let A : Finset K := Finset.univ.filter fun a : K => a ≠ 0 ∧ a ≠ 1
    have hA : A.card = q - 2 := by
      have heq : A = Finset.univ \ ({0, 1} : Finset K) := by ext a; simp [A]
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair zero_ne_one]
    have h1 : (goodUV K).card = (A.sigma fun a => Finset.univ.filter fun b : K => b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [goodUV, A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
      · rintro ⟨a, b⟩ h
        simp only [goodUV, A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact ⟨(a, b), ⟨h.1.1, h.1.2, h.2⟩, rfl⟩
    rw [h1, Finset.card_sigma]
    have hinner : ∀ a ∈ A, (Finset.univ.filter fun b : K => b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b).card = q - 3 := by
      intro a ha
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have heq : (Finset.univ.filter fun b : K => b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b) =
          Finset.univ \ ({0, 1, a} : Finset K) := by ext b; simp [ne_comm]
      have hcard3 : ({0, 1, a} : Finset K).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm ha.2)]
        simp [zero_ne_one, ha.1.symm]
      rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard3]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hA]
  have hforbid_le : ∀ p ∈ goodUV K, (forbidUV p).card ≤ q := fun p _ =>
    Finset.card_le_univ _
  have hchar2 : Odd q ↔ (2 : K) ≠ 0 := by
    have h2 : (2 : K) = 0 ↔ Even q := by
      constructor
      · intro h20
        have : CharP K 2 := by
          have hprime := CharP.char_is_prime K (ringChar K)
          have hdvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp (by simpa using h20)
          have heq : ringChar K = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hdvd
          rw [← heq]; exact ringChar.charP K
        obtain ⟨n, _, hcard⟩ := FiniteField.card K 2
        change Even (Fintype.card K)
        rw [hcard]
        exact even_iff_two_dvd.mpr (dvd_pow_self 2 (PNat.ne_zero n))
      · intro hev
        have hprime : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
        have : CharP K (ringChar K) := ringChar.charP K
        obtain ⟨n, _, hcard⟩ := FiniteField.card K (ringChar K)
        have h2dvd : 2 ∣ ringChar K ^ (n : ℕ) := even_iff_two_dvd.mp (hcard ▸ hev)
        have hp2 : ringChar K = 2 :=
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp
            (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)).symm
        have hcast : ((ringChar K : ℕ) : K) = 0 := CharP.cast_eq_zero K (ringChar K)
        rw [hp2] at hcast
        simpa using hcast
    rw [← Nat.not_even_iff_odd]
    exact h2.not.symm
  by_cases hq2 : q = 2
  · have hEmpty : goodUV K = ∅ := Finset.card_eq_zero.mp (by rw [hGoodUV_card, hq2])
    have hnotodd2 : ¬ Odd 2 := by decide
    rw [hsum_uvt, hEmpty, Finset.sum_empty]
    change (0 : ℤ) = ((q : ℤ) - 2) * ((q : ℤ) - 3) * ((q : ℤ) - 5) +
      if Odd q then 2 * ((q : ℤ) - 3) else 2 * ((q : ℤ) - 2)
    rw [hq2, if_neg hnotodd2]; norm_num
  by_cases hq3 : q = 3
  · have hEmpty : goodUV K = ∅ := Finset.card_eq_zero.mp (by rw [hGoodUV_card, hq3])
    have hodd3 : Odd 3 := by decide
    rw [hsum_uvt, hEmpty, Finset.sum_empty]
    change (0 : ℤ) = ((q : ℤ) - 2) * ((q : ℤ) - 3) * ((q : ℤ) - 5) +
      if Odd q then 2 * ((q : ℤ) - 3) else 2 * ((q : ℤ) - 2)
    rw [hq3, if_pos hodd3]; norm_num
  have hq4 : 4 ≤ q := by omega
  have hforbid_card : ∀ p ∈ goodUV K,
      ((forbidUV p).card : ℤ) =
        5 - (if p.1 - p.2 = 1 then (1 : ℤ) else 0) - (if p.2 - p.1 = 1 then (1 : ℤ) else 0) := by
    intro ⟨u, v⟩ hp
    simp only [goodUV, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hu0, hu1, hv0, hv1, huv⟩
    have h0_nu : (0 : K) ≠ -u := fun h => hu0 (by linear_combination h)
    have h0_nv : (0 : K) ≠ -v := fun h => hv0 (by linear_combination h)
    have hnu_nv : -u ≠ -v := fun h => huv (by linear_combination -h)
    have h0_1u : (0 : K) ≠ 1 - u := fun h => hu1 (by linear_combination h)
    have h0_1v : (0 : K) ≠ 1 - v := fun h => hv1 (by linear_combination h)
    have hnu_1u : -u ≠ 1 - u := fun h => one_ne_zero (by linear_combination -h)
    have hnv_1v : -v ≠ 1 - v := fun h => one_ne_zero (by linear_combination -h)
    have h1u_1v : 1 - u ≠ 1 - v := fun h => huv (by linear_combination -h)
    have h3 : ({0, -u, -v} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hnu_nv]
      simp [h0_nu, h0_nv]
    have h4 : ({0, -u, -v, 1 - u} : Finset K).card =
        if u - v = 1 then 3 else 4 := by
      have heq : ({0, -u, -v, 1 - u} : Finset K) = insert (1 - u) {0, -u, -v} := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h) <;> simp [h]
        · rintro (h | h | h | h) <;> simp [h]
      rw [heq]
      have hmem : (1 - u : K) ∈ ({0, -u, -v} : Finset K) ↔ u - v = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, h0_1u.symm, hnu_1u.symm, false_or]
        constructor <;> intro h <;> linear_combination -h
      by_cases h : u - v = 1
      · rw [if_pos h, Finset.insert_eq_of_mem (hmem.mpr h), h3]
      · rw [if_neg h, Finset.card_insert_of_notMem (mt hmem.mp h), h3]
    have h5 : (forbidUV (u, v)).card =
        ({0, -u, -v, 1 - u} : Finset K).card + (if v - u = 1 then 0 else 1) := by
      have heq : forbidUV (u, v) = insert (1 - v) {0, -u, -v, 1 - u} := by
        ext x
        simp only [forbidUV, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h | h) <;> simp [h]
        · rintro (h | h | h | h | h) <;> simp [h]
      rw [heq]
      have hmem : (1 - v : K) ∈ ({0, -u, -v, 1 - u} : Finset K) ↔ v - u = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, h0_1v.symm, hnv_1v.symm,
          h1u_1v.symm, false_or, or_false]
        constructor <;> intro h <;> linear_combination -h
      by_cases h : v - u = 1
      · rw [if_pos h, Finset.insert_eq_of_mem (hmem.mpr h), add_zero]
      · rw [if_neg h, Finset.card_insert_of_notMem (mt hmem.mp h)]
    rw [h5, h4]
    split_ifs <;> norm_num
  rw [hsum_uvt]
  push_cast
  have hterm : ∀ p ∈ goodUV K, ((q - (forbidUV p).card : ℕ) : ℤ) =
      (q : ℤ) - 5 + (if p.1 - p.2 = 1 then (1 : ℤ) else 0) + (if p.2 - p.1 = 1 then (1 : ℤ) else 0) := by
    intro p hp
    rw [Nat.cast_sub (hforbid_le p hp), hforbid_card p hp]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, hGoodUV_card]
  have hcast_uv : (((q - 2) * (q - 3) : ℕ) : ℤ) = ((q : ℤ) - 2) * ((q : ℤ) - 3) := by
    push_cast [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub (by omega : 3 ≤ q)]; ring
  rw [hcast_uv]
  have hcount_sub1 : ((goodUV K).filter fun p => p.1 - p.2 = 1).card =
      if Odd q then q - 3 else q - 2 := by
    have hbij : ((goodUV K).filter fun p => p.1 - p.2 = 1).card =
        (Finset.univ.filter fun v : K => v ≠ 0 ∧ v ≠ 1 ∧ v ≠ -1).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · rintro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, goodUV, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨hp.1.2.2.1, hp.1.2.2.2.1, fun hv => hp.1.1 (by linear_combination hp.2 + hv)⟩
      · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
        simp only [Finset.mem_filter] at h₁ h₂
        exact Prod.ext (by linear_combination h₁.2 - h₂.2 + heq) heq
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨(v + 1, v), ?_, rfl⟩
        simp only [Finset.mem_filter, goodUV, Finset.mem_univ, true_and]
        refine ⟨⟨fun h => hv.2.2 (by linear_combination h), fun h => hv.1 (by linear_combination h),
          hv.1, hv.2.1, fun h => one_ne_zero (by linear_combination h)⟩, by ring⟩
    rw [hbij]
    have heq : (Finset.univ.filter fun v : K => v ≠ 0 ∧ v ≠ 1 ∧ v ≠ -1) =
        Finset.univ \ ({0, 1, -1} : Finset K) := by ext v; simp
    rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    by_cases hodd : Odd q
    · have h2ne : (2 : K) ≠ 0 := hchar2.mp hodd
      have h1m1 : (1 : K) ≠ -1 := fun h => h2ne (by linear_combination h)
      have h0m1 : (0 : K) ≠ -1 := fun h => one_ne_zero (by linear_combination h)
      have hcard3 : ({0, 1, -1} : Finset K).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h1m1]
        simp [zero_ne_one, h0m1]
      rw [if_pos hodd, hcard3]
    · have h2eq : (2 : K) = 0 := by
        by_contra hne; exact hodd (hchar2.mpr hne)
      have h1m1 : (-1 : K) = 1 := by linear_combination -h2eq
      have hcard2 : ({0, 1, -1} : Finset K).card = 2 := by
        rw [h1m1]
        have : ({0, 1, 1} : Finset K) = {0, 1} := by ext x; simp
        rw [this, Finset.card_pair zero_ne_one]
      rw [if_neg hodd, hcard2]
  have hcount_sub2 : ((goodUV K).filter fun p => p.2 - p.1 = 1).card =
      ((goodUV K).filter fun p => p.1 - p.2 = 1).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, goodUV, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.2.2.1, hp.1.2.2.2.1, hp.1.1, hp.1.2.1, hp.1.2.2.2.2.symm⟩, hp.2⟩
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, goodUV, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(v, u), ⟨⟨hp.1.2.2.1, hp.1.2.2.2.1, hp.1.1, hp.1.2.1, hp.1.2.2.2.2.symm⟩, hp.2⟩, rfl⟩
  have hs1 : (∑ p ∈ goodUV K, if p.1 - p.2 = 1 then (1 : ℤ) else 0) =
      (((goodUV K).filter fun p => p.1 - p.2 = 1).card : ℤ) := by
    rw [Finset.sum_boole]
  have hs2 : (∑ p ∈ goodUV K, if p.2 - p.1 = 1 then (1 : ℤ) else 0) =
      (((goodUV K).filter fun p => p.2 - p.1 = 1).card : ℤ) := by
    rw [Finset.sum_boole]
  rw [hs1, hs2, hcount_sub2, hcount_sub1]
  split_ifs with hodd
  · push_cast [Nat.cast_sub (by omega : 3 ≤ q)]; ring
  · push_cast [Nat.cast_sub (by omega : 2 ≤ q)]; ring

lemma card_normConcMatching (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (((normProjArcs K (by decide : 4 ≤ 6)).filter IsConcMatching).card : ℤ) =
      ((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) * ((Fintype.card K : ℤ) - 5) +
      if Odd (Fintype.card K) then 2 * ((Fintype.card K : ℤ) - 3)
      else 2 * ((Fintype.card K : ℤ) - 2) := by
  rw [card_normConcMatching_eq_goodUVT, card_goodUVT]

/-! ### Exact closed-form formulas for `countArcs K 5` and `countArcs K 7` -/

lemma countArcs_five_formula (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (120 : ℤ) * (countArcs K 5 : ℤ) =
      (Fintype.card K : ℤ) ^ 3 * ((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) ^ 2 - 1) *
        ((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) *
        ((Fintype.card K : ℤ) ^ 2 - 4 * Fintype.card K + 6) := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hfac := factorial_mul_countArcs K 5
  have hdbl := proj_aff_double_count K 5
  have hnorm := card_orderedProjArcs_eq_norm K (by decide : 4 ≤ 5)
  have hGL := card_GL3 K
  have h5 := card_normProjArcs_five K
  have hq1_pos : (0 : ℤ) < (q : ℤ) - 1 := by omega
  have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 + (q : ℤ) + 1 := by nlinarith
  have hsub1 : ((q ^ 3 - 1 : ℕ) : ℤ) = (q : ℤ) ^ 3 - 1 := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ q ^ 3)]; push_cast; rfl
  have hsub_q : ((q ^ 3 - q : ℕ) : ℤ) = (q : ℤ) ^ 3 - q := by
    rw [Nat.cast_sub (by nlinarith : q ≤ q ^ 3)]; push_cast; rfl
  have hsub_q2 : ((q ^ 3 - q ^ 2 : ℕ) : ℤ) = (q : ℤ) ^ 3 - q ^ 2 := by
    rw [Nat.cast_sub (by nlinarith : q ^ 2 ≤ q ^ 3)]; push_cast; rfl
  have h5_z : ((normProjArcs K (by decide : 4 ≤ 5)).card : ℤ) = ((q : ℤ) - 2) * ((q : ℤ) - 3) := by
    change (normProjArcs K (by decide : 4 ≤ 5)).card = (q - 2) * (q - 3) at h5
    rw [h5]
    by_cases hq2 : q = 2
    · simp [hq2]
    · have hq3 : 3 ≤ q := by omega
      push_cast [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub hq3]; ring
  have hGL_z : (Fintype.card (GL (Fin 3) K) : ℤ) =
      ((q : ℤ) ^ 3 - 1) * ((q : ℤ) ^ 3 - q) * ((q : ℤ) ^ 3 - q ^ 2) := by
    change Fintype.card (GL (Fin 3) K) = (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2) at hGL
    rw [hGL]
    push_cast
    rw [hsub1, hsub_q, hsub_q2]
  have hnorm_z : ((q : ℤ) - 1) * ((orderedProjArcs K 5).card : ℤ) =
      (Fintype.card (GL (Fin 3) K) : ℤ) * ((normProjArcs K (by decide : 4 ≤ 5)).card : ℤ) := by
    change (q - 1) * (orderedProjArcs K 5).card =
      Fintype.card (GL (Fin 3) K) * (normProjArcs K (by decide : 4 ≤ 5)).card at hnorm
    have h := congrArg (Nat.cast (R := ℤ)) hnorm
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at h
    exact h
  have hdbl_z : ((q : ℤ) ^ 2 + q + 1) * ((orderedAffArcs K 5).card : ℤ) =
      ((q : ℤ) ^ 2 - 4 * q + 6) * ((orderedProjArcs K 5).card : ℤ) := by
    change (q ^ 2 + q + 1) * (orderedAffArcs K 5).card =
      (q ^ 2 + q + 1 + 5 * (5 - 1) / 2 - 5 * (q + 1)) * (orderedProjArcs K 5).card at hdbl
    have h := congrArg (Nat.cast (R := ℤ)) hdbl
    have hge : 5 * (q + 1) ≤ q ^ 2 + q + 1 + 5 * (5 - 1) / 2 := by
      zify; nlinarith [sq_nonneg ((q : ℤ) - 2)]
    have hcoef : ((q ^ 2 + q + 1 + 5 * (5 - 1) / 2 - 5 * (q + 1) : ℕ) : ℤ) =
        (q : ℤ) ^ 2 - 4 * q + 6 := by
      rw [Nat.cast_sub hge]; push_cast; ring
    push_cast at h
    rw [hcoef] at h
    exact h
  have hfac_z : (120 : ℤ) * (countArcs K 5 : ℤ) = ((orderedAffArcs K 5).card : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) hfac
    have hf5 : (Nat.factorial 5 : ℤ) = 120 := by decide
    push_cast at h
    rwa [hf5] at h
  have hmul : (((q : ℤ) ^ 2 + q + 1) * ((q : ℤ) - 1)) * ((120 : ℤ) * (countArcs K 5 : ℤ)) =
      (((q : ℤ) ^ 2 + q + 1) * ((q : ℤ) - 1)) *
        ((q : ℤ) ^ 3 * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - 1) *
          ((q : ℤ) - 2) * ((q : ℤ) - 3) * ((q : ℤ) ^ 2 - 4 * q + 6)) := by
    calc
      (((q : ℤ) ^ 2 + q + 1) * ((q : ℤ) - 1)) * ((120 : ℤ) * (countArcs K 5 : ℤ))
          = ((q : ℤ) - 1) * (((q : ℤ) ^ 2 + q + 1) * ((orderedAffArcs K 5).card : ℤ)) := by
            rw [hfac_z]; ring
      _ = ((q : ℤ) ^ 2 - 4 * q + 6) * (((q : ℤ) - 1) * ((orderedProjArcs K 5).card : ℤ)) := by
            rw [hdbl_z]; ring
      _ = ((q : ℤ) ^ 2 - 4 * q + 6) *
            (((q : ℤ) ^ 3 - 1) * ((q : ℤ) ^ 3 - q) * ((q : ℤ) ^ 3 - q ^ 2) *
              (((q : ℤ) - 2) * ((q : ℤ) - 3))) := by
            rw [hnorm_z, hGL_z, h5_z]
      _ = _ := by ring
  exact mul_left_cancel₀ (mul_ne_zero (ne_of_gt hq2_pos) (ne_of_gt hq1_pos)) hmul

lemma countArcs_seven_formula (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    (5040 : ℤ) * (countArcs K 7 : ℤ) =
      (Fintype.card K : ℤ) ^ 3 * ((Fintype.card K : ℤ) - 1) * ((Fintype.card K : ℤ) ^ 2 - 1) *
        ((Fintype.card K : ℤ) ^ 2 - 6 * Fintype.card K + 15) *
        (((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) *
            ((Fintype.card K : ℤ) ^ 2 - 9 * Fintype.card K + 21) *
            ((Fintype.card K : ℤ) ^ 2 - 14 * Fintype.card K + 55) -
          15 * (((Fintype.card K : ℤ) - 2) * ((Fintype.card K : ℤ) - 3) * ((Fintype.card K : ℤ) - 5) +
            if Odd (Fintype.card K) then 2 * ((Fintype.card K : ℤ) - 3)
            else 2 * ((Fintype.card K : ℤ) - 2))) := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1_pos : (0 : ℤ) < (q : ℤ) - 1 := by omega
  have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 + (q : ℤ) + 1 := by nlinarith
  have hfac := factorial_mul_countArcs K 7
  have hdbl := proj_aff_double_count K 7
  have hGL := card_GL3 K
  have hsub1 : ((q ^ 3 - 1 : ℕ) : ℤ) = (q : ℤ) ^ 3 - 1 := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ q ^ 3)]; push_cast; rfl
  have hsub_q : ((q ^ 3 - q : ℕ) : ℤ) = (q : ℤ) ^ 3 - q := by
    rw [Nat.cast_sub (by nlinarith : q ≤ q ^ 3)]; push_cast; rfl
  have hsub_q2 : ((q ^ 3 - q ^ 2 : ℕ) : ℤ) = (q : ℤ) ^ 3 - q ^ 2 := by
    rw [Nat.cast_sub (by nlinarith : q ^ 2 ≤ q ^ 3)]; push_cast; rfl
  have hGL_z : (Fintype.card (GL (Fin 3) K) : ℤ) =
      ((q : ℤ) ^ 3 - 1) * ((q : ℤ) ^ 3 - q) * ((q : ℤ) ^ 3 - q ^ 2) := by
    change Fintype.card (GL (Fin 3) K) = (q ^ 3 - 1) * (q ^ 3 - q) * (q ^ 3 - q ^ 2) at hGL
    rw [hGL]; push_cast; rw [hsub1, hsub_q, hsub_q2]
  -- Count orderedProjArcs K 7 by summing extPoints over orderedProjArcs K 6
  have hord7 : (orderedProjArcs K 7).card =
      ∑ f ∈ orderedProjArcs K 6, (extPoints f).card := by
    have hbij : (orderedProjArcs K 7).card =
        ((orderedProjArcs K 6).sigma fun f => extPoints f).card := by
      refine Finset.card_bij
        (fun g _ => ⟨fun i : Fin 6 => g i.castSucc, g (Fin.last 6)⟩) ?_ ?_ ?_
      · intro g hg
        simp only [orderedProjArcs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sigma] at hg ⊢
        have hinit : IsProjArc (fun i : Fin 6 => g i.castSucc) :=
          ⟨fun i j hij => Fin.castSucc_injective 6 (hg.1 hij),
            fun i j k hij hik hjk => hg.2 i.castSucc j.castSucc k.castSucc
              (Fin.castSucc_injective 6 |>.ne hij) (Fin.castSucc_injective 6 |>.ne hik)
              (Fin.castSucc_injective 6 |>.ne hjk)⟩
        have hsnoc : Fin.snoc (fun i : Fin 6 => g i.castSucc) (g (Fin.last 6)) = g :=
          Fin.snoc_init_self g
        exact ⟨hinit, (isProjArc_snoc_iff _ hinit _).mp (hsnoc.symm ▸ hg)⟩
      · intro g₁ _ g₂ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        have h1 : Fin.init g₁ = Fin.init g₂ := heq.1
        rw [← Fin.snoc_init_self g₁, ← Fin.snoc_init_self g₂, h1, heq.2]
      · rintro ⟨f, P⟩ hfp
        simp only [Finset.mem_sigma, orderedProjArcs, Finset.mem_filter, Finset.mem_univ,
          true_and] at hfp ⊢
        refine ⟨Fin.snoc f P, (isProjArc_snoc_iff f hfp.1 P).mpr hfp.2, ?_⟩
        ext : 1
        · funext i; simp [Fin.snoc_castSucc]
        · exact heq_of_eq (Fin.snoc_last (α := fun _ => PG2 K) P f)
    rw [hbij, Finset.card_sigma]
  have hord7_z : ((orderedProjArcs K 7).card : ℤ) =
      ((q : ℤ) ^ 2 - 14 * q + 55) * ((orderedProjArcs K 6).card : ℤ) -
        15 * (((orderedProjArcs K 6).filter IsConcMatching).card : ℤ) := by
    have hsum_tri := congrArg (Nat.cast (R := ℤ)) (sum_tripleCount_orderedProjArcs6 K)
    push_cast at hsum_tri
    have hsum_ext : ∑ f ∈ orderedProjArcs K 6, (((extPoints f).card : ℤ) + (tripleCount f : ℤ)) =
        ((q : ℤ) ^ 2 - 14 * q + 55) * ((orderedProjArcs K 6).card : ℤ) := by
      have hterm : ∀ f ∈ orderedProjArcs K 6,
          (((extPoints f).card : ℤ) + (tripleCount f : ℤ)) = (q : ℤ) ^ 2 - 14 * q + 55 :=
        fun f hf => card_extPoints_six (Finset.mem_filter.mp hf).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib] at hsum_ext
    have hord7' : ∑ f ∈ orderedProjArcs K 6, ((extPoints f).card : ℤ) =
        ((orderedProjArcs K 7).card : ℤ) := by
      rw [hord7]; push_cast; rfl
    linarith
  have hnorm6_z : ((q : ℤ) - 1) * ((orderedProjArcs K 6).card : ℤ) =
      (Fintype.card (GL (Fin 3) K) : ℤ) * ((normProjArcs K (by decide : 4 ≤ 6)).card : ℤ) := by
    have h0 := card_orderedProjArcs_eq_norm K (by decide : 4 ≤ 6)
    change (q - 1) * (orderedProjArcs K 6).card =
      Fintype.card (GL (Fin 3) K) * (normProjArcs K (by decide : 4 ≤ 6)).card at h0
    have h := congrArg (Nat.cast (R := ℤ)) h0
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at h
    exact h
  have hconc_z : ((q : ℤ) - 1) * (((orderedProjArcs K 6).filter IsConcMatching).card : ℤ) =
      (Fintype.card (GL (Fin 3) K) : ℤ) *
        (((normProjArcs K (by decide : 4 ≤ 6)).filter IsConcMatching).card : ℤ) := by
    have h0 := card_concMatching_eq_norm K
    change (q - 1) * ((orderedProjArcs K 6).filter IsConcMatching).card =
      Fintype.card (GL (Fin 3) K) * ((normProjArcs K (by decide : 4 ≤ 6)).filter IsConcMatching).card at h0
    have h := congrArg (Nat.cast (R := ℤ)) h0
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at h
    exact h
  have hdbl_z : ((q : ℤ) ^ 2 + q + 1) * ((orderedAffArcs K 7).card : ℤ) =
      ((q : ℤ) ^ 2 - 6 * q + 15) * ((orderedProjArcs K 7).card : ℤ) := by
    change (q ^ 2 + q + 1) * (orderedAffArcs K 7).card =
      (q ^ 2 + q + 1 + 7 * (7 - 1) / 2 - 7 * (q + 1)) * (orderedProjArcs K 7).card at hdbl
    have h := congrArg (Nat.cast (R := ℤ)) hdbl
    have hge : 7 * (q + 1) ≤ q ^ 2 + q + 1 + 7 * (7 - 1) / 2 := by
      zify; nlinarith [sq_nonneg ((q : ℤ) - 3)]
    have hcoef : ((q ^ 2 + q + 1 + 7 * (7 - 1) / 2 - 7 * (q + 1) : ℕ) : ℤ) =
        (q : ℤ) ^ 2 - 6 * q + 15 := by
      rw [Nat.cast_sub hge]; push_cast; ring
    push_cast at h
    rw [hcoef] at h
    exact h
  have hfac_z : (5040 : ℤ) * (countArcs K 7 : ℤ) = ((orderedAffArcs K 7).card : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) hfac
    have hf7 : (Nat.factorial 7 : ℤ) = 5040 := by decide
    push_cast at h
    rwa [hf7] at h
  have hmul : (((q : ℤ) ^ 2 + q + 1) * ((q : ℤ) - 1)) * ((5040 : ℤ) * (countArcs K 7 : ℤ)) =
      (((q : ℤ) ^ 2 + q + 1) * ((q : ℤ) - 1)) *
        ((q : ℤ) ^ 3 * ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - 1) *
          ((q : ℤ) ^ 2 - 6 * q + 15) *
          (((q : ℤ) - 2) * ((q : ℤ) - 3) * ((q : ℤ) ^ 2 - 9 * q + 21) *
              ((q : ℤ) ^ 2 - 14 * q + 55) -
            15 * (((q : ℤ) - 2) * ((q : ℤ) - 3) * ((q : ℤ) - 5) +
              if Odd q then 2 * ((q : ℤ) - 3) else 2 * ((q : ℤ) - 2)))) := by
    calc
      (((q : ℤ) ^ 2 + q + 1) * ((q : ℤ) - 1)) * ((5040 : ℤ) * (countArcs K 7 : ℤ))
          = ((q : ℤ) - 1) * (((q : ℤ) ^ 2 + q + 1) * ((orderedAffArcs K 7).card : ℤ)) := by
            rw [hfac_z]; ring
      _ = ((q : ℤ) ^ 2 - 6 * q + 15) * (((q : ℤ) - 1) * ((orderedProjArcs K 7).card : ℤ)) := by
            rw [hdbl_z]; ring
      _ = ((q : ℤ) ^ 2 - 6 * q + 15) *
            (((q : ℤ) ^ 2 - 14 * q + 55) * (((q : ℤ) - 1) * ((orderedProjArcs K 6).card : ℤ)) -
              15 * (((q : ℤ) - 1) * (((orderedProjArcs K 6).filter IsConcMatching).card : ℤ))) := by
            rw [hord7_z]; ring
      _ = ((q : ℤ) ^ 2 - 6 * q + 15) * (Fintype.card (GL (Fin 3) K) : ℤ) *
            (((q : ℤ) ^ 2 - 14 * q + 55) * ((normProjArcs K (by decide : 4 ≤ 6)).card : ℤ) -
              15 * (((normProjArcs K (by decide : 4 ≤ 6)).filter IsConcMatching).card : ℤ)) := by
            rw [hnorm6_z, hconc_z]; ring
      _ = _ := by
            rw [hGL_z, card_normProjArcs_six, card_normConcMatching]
            ring
  exact mul_left_cancel₀ (mul_ne_zero (ne_of_gt hq2_pos) (ne_of_gt hq1_pos)) hmul

noncomputable def P_odd : Polynomial ℚ :=
  Polynomial.C (1 / 5040 : ℚ) *
    (Polynomial.X ^ 3 * (Polynomial.X - 1) * (Polynomial.X ^ 2 - 1) *
      (Polynomial.X ^ 2 - Polynomial.C 6 * Polynomial.X + Polynomial.C 15) *
      ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3) *
          (Polynomial.X ^ 2 - Polynomial.C 9 * Polynomial.X + Polynomial.C 21) *
          (Polynomial.X ^ 2 - Polynomial.C 14 * Polynomial.X + Polynomial.C 55) -
        Polynomial.C 15 * ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3) *
            (Polynomial.X - Polynomial.C 5) +
          Polynomial.C 2 * (Polynomial.X - Polynomial.C 3))))

lemma eval_P_odd (x : ℚ) :
    P_odd.eval x =
      (1 / 5040 : ℚ) *
        (x ^ 3 * (x - 1) * (x ^ 2 - 1) * (x ^ 2 - 6 * x + 15) *
          ((x - 2) * (x - 3) * (x ^ 2 - 9 * x + 21) * (x ^ 2 - 14 * x + 55) -
            15 * ((x - 2) * (x - 3) * (x - 5) + 2 * (x - 3)))) := by
  simp [P_odd]

lemma clause2_proof :
    ∀ (K : Type) [Field K] [Fintype K],
      (P_odd.eval (Fintype.card K : ℚ) = (countArcs K 7 : ℚ) ↔ Odd (Fintype.card K)) := by
  intro K _ _
  classical
  set q : ℚ := (Fintype.card K : ℚ)
  have hq_nat : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq : (2 : ℚ) ≤ q := by change (2 : ℚ) ≤ (Fintype.card K : ℚ); exact_mod_cast hq_nat
  have h7 := congrArg (Int.cast (R := ℚ)) (countArcs_seven_formula K)
  push_cast at h7
  constructor
  · intro heq
    by_contra hnot
    simp only [if_neg hnot] at h7
    have hdiff : (5040 : ℚ) * (P_odd.eval q - (countArcs K 7 : ℚ)) =
        30 * (q ^ 3 * (q - 1) * (q ^ 2 - 1) * (q ^ 2 - 6 * q + 15)) := by
      rw [eval_P_odd]
      linear_combination -h7
    have hpos1 : (0 : ℚ) < q ^ 3 := by positivity
    have hpos2 : (0 : ℚ) < q - 1 := by linarith
    have hpos3 : (0 : ℚ) < q ^ 2 - 1 := by nlinarith
    have hpos4 : (0 : ℚ) < q ^ 2 - 6 * q + 15 := by nlinarith [sq_nonneg (q - 3)]
    have hpos : (0 : ℚ) < (5040 : ℚ) * (P_odd.eval q - (countArcs K 7 : ℚ)) := by
      rw [hdiff]
      positivity
    rw [heq, sub_self, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hodd
    simp only [if_pos hodd] at h7
    have hmul : (5040 : ℚ) * P_odd.eval q = (5040 : ℚ) * (countArcs K 7 : ℚ) := by
      rw [eval_P_odd]
      linear_combination -h7
    linarith

lemma clause3_proof :
    ∀ (K : Type) [Field K] [Fintype K],
      Fintype.card K = 32 → countArcs K 5 = 6795662573568 := by
  intro K _ _ hcard
  classical
  have h5 := countArcs_five_formula K
  rw [hcard] at h5
  omega

private noncomputable def oddPrimeSeq : ℕ → ℕ
  | 0 => 3
  | k + 1 => Nat.find (Nat.exists_infinite_primes (oddPrimeSeq k + 1))

private lemma oddPrimeSeq_prime (k : ℕ) : (oddPrimeSeq k).Prime := by
  cases k with
  | zero => exact Nat.prime_three
  | succ k => exact (Nat.find_spec (Nat.exists_infinite_primes (oddPrimeSeq k + 1))).2

private lemma oddPrimeSeq_step (k : ℕ) : oddPrimeSeq k < oddPrimeSeq (k + 1) := by
  have h := (Nat.find_spec (Nat.exists_infinite_primes (oddPrimeSeq k + 1))).1
  exact Nat.lt_of_succ_le h

private lemma oddPrimeSeq_strictMono : StrictMono oddPrimeSeq :=
  strictMono_nat_of_lt_succ oddPrimeSeq_step

private lemma oddPrimeSeq_odd (k : ℕ) : Odd (oddPrimeSeq k) := by
  have hge : 3 ≤ oddPrimeSeq k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans ih (le_of_lt (oddPrimeSeq_step k))
  exact (oddPrimeSeq_prime k).odd_of_ne_two (by omega)

lemma clause1_proof :
    ¬ ∃ P : Polynomial ℂ, ∀ (K : Type) [Field K] [Fintype K],
        P.eval (Fintype.card K : ℂ) = (countArcs K 7 : ℂ) := by
  rintro ⟨P, hP⟩
  let P_c : Polynomial ℂ := P_odd.map (algebraMap ℚ ℂ)
  let Q : Polynomial ℂ := P - P_c
  have hQ_zero : Q = 0 := by
    by_contra hQne
    let S : Finset ℂ := (Finset.range (Q.natDegree + 1)).image (fun k => (oddPrimeSeq k : ℂ))
    have hS_card : S.card = Q.natDegree + 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro a b hab
        exact oddPrimeSeq_strictMono.injective (Nat.cast_injective hab)
    have hS_sub : S ⊆ Q.roots.toFinset := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨k, _, rfl⟩ := hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
      have : Fact (oddPrimeSeq k).Prime := ⟨oddPrimeSeq_prime k⟩
      have h1 : P.eval (oddPrimeSeq k : ℂ) = (countArcs (ZMod (oddPrimeSeq k)) 7 : ℂ) := by
        simpa [ZMod.card] using hP (ZMod (oddPrimeSeq k))
      have h2 : P_odd.eval (oddPrimeSeq k : ℚ) = (countArcs (ZMod (oddPrimeSeq k)) 7 : ℚ) := by
        have h := (clause2_proof (ZMod (oddPrimeSeq k))).mpr
          (by simpa [ZMod.card] using oddPrimeSeq_odd k)
        simpa [ZMod.card] using h
      have h2c : P_c.eval (oddPrimeSeq k : ℂ) = (countArcs (ZMod (oddPrimeSeq k)) 7 : ℂ) := by
        have hmap : P_c.eval (algebraMap ℚ ℂ (oddPrimeSeq k : ℚ)) =
            algebraMap ℚ ℂ (P_odd.eval (oddPrimeSeq k : ℚ)) :=
          Polynomial.eval_map_apply (algebraMap ℚ ℂ) (oddPrimeSeq k : ℚ)
        rw [h2] at hmap
        simpa [P_c] using hmap
      simp [Q, h1, h2c]
    have hle : S.card ≤ Q.natDegree :=
      le_trans (Finset.card_le_card hS_sub)
        (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' Q))
    omega
  have hP_eq : P = P_c := sub_eq_zero.mp hQ_zero
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2P : P.eval (2 : ℂ) = (countArcs (ZMod 2) 7 : ℂ) := by
    simpa [ZMod.card] using hP (ZMod 2)
  have h2Pc : P_c.eval (2 : ℂ) = algebraMap ℚ ℂ (P_odd.eval (2 : ℚ)) := by
    have hmap : P_c.eval (algebraMap ℚ ℂ (2 : ℚ)) = algebraMap ℚ ℂ (P_odd.eval (2 : ℚ)) :=
      Polynomial.eval_map_apply (algebraMap ℚ ℂ) (2 : ℚ)
    simpa [P_c] using hmap
  rw [hP_eq, h2Pc] at h2P
  have h2q : P_odd.eval (2 : ℚ) = (countArcs (ZMod 2) 7 : ℚ) := by
    apply Rat.cast_injective (α := ℂ)
    simpa using h2P
  have hodd2 : Odd (Fintype.card (ZMod 2)) :=
    (clause2_proof (ZMod 2)).mp (by simpa [ZMod.card] using h2q)
  rw [ZMod.card 2] at hodd2
  exact absurd hodd2 (by decide)

end MO438470

theorem OMA.solution : type_of% @OMA.S_mo_438470.main :=
  ⟨MO438470.clause1_proof, ⟨MO438470.P_odd, MO438470.clause2_proof⟩, MO438470.clause3_proof⟩
