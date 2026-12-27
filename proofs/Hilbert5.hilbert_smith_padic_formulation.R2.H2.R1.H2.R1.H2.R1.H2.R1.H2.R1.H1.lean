import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Formalization of the Hilbert-Smith conjecture for p-adic actions on topological manifolds
-- Based on adbrw/HS_proof (commit b75523f0036bc857f31620ee18af970151036311, Apache-2.0 / MIT)


section -- HSFormal.Cubical.Filling
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Cubical

open Matrix

namespace BasedComplex

section CircleArith

variable (L : ℝ) [Fact (0 < L)] (m : ℕ) [NeZero m]

omit [Fact (0 < L)] in
theorem coe_mesh_sub (a b : Fin m) :
    ((BasedComplex.mesh L m * a - BasedComplex.mesh L m * b : ℝ) : AddCircle L) =
      ((BasedComplex.mesh L m * ((a - b : Fin m) : ℕ) : ℝ)) := by
  have hL : BasedComplex.mesh L m * m = L := mesh_mul L m
  rw [Fin.val_sub]
  rcases le_or_gt (b : ℕ) a with h | h
  · rw [show m - (b : ℕ) + a = (a - b : ℕ) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.cast_sub h]
    ring_nf
  · rw [Nat.mod_eq_of_lt (by omega), Nat.cast_add, Nat.cast_sub (by omega)]
    rw [show BasedComplex.mesh L m * ((m : ℝ) - b + a) = (BasedComplex.mesh L m * a - BasedComplex.mesh L m * b) + L by
      linear_combination hL]
    rw [AddCircle.coe_add_period]

theorem norm_coe_mesh_mul (j : ℕ) (hj : j < m) :
    ‖((BasedComplex.mesh L m * j : ℝ) : AddCircle L)‖ = BasedComplex.mesh L m * ((min j (m - j) : ℕ) : ℝ) := by
  have hL : BasedComplex.mesh L m * m = L := mesh_mul L m
  have hη := mesh_pos L m
  have hL0 : (0 : ℝ) < L := Fact.out
  rcases le_or_gt (2 * j) m with h | h
  · rw [min_eq_left (by omega)]
    have : (2 * j : ℝ) ≤ m := by exact_mod_cast h
    have h1 : |BasedComplex.mesh L m * j| ≤ |L| / 2 := by
      rw [abs_of_nonneg (by positivity), abs_of_pos hL0]; nlinarith
    rw [(AddCircle.norm_coe_eq_abs_iff L hL0.ne').mpr h1, abs_of_nonneg (by positivity)]
  · rw [min_eq_right (by omega)]
    have : (m : ℝ) < 2 * j := by exact_mod_cast h
    have hjm : (j : ℝ) < m := by exact_mod_cast hj
    set k : ℝ := ((m - j : ℕ) : ℝ) with hk
    have hk' : k = m - j := by rw [hk, Nat.cast_sub hj.le]
    have e : ((BasedComplex.mesh L m * j : ℝ) : AddCircle L) = ((-(BasedComplex.mesh L m * k) : ℝ) : AddCircle L) := by
      have : BasedComplex.mesh L m * j = -(BasedComplex.mesh L m * k) + L := by rw [hk']; linear_combination hL
      rw [this, AddCircle.coe_add_period]
    have hk0 : 0 ≤ k := by positivity
    have h1 : |-(BasedComplex.mesh L m * k)| ≤ |L| / 2 := by
      rw [abs_neg, abs_of_nonneg (by positivity), abs_of_pos hL0, hk']; nlinarith
    rw [e, (AddCircle.norm_coe_eq_abs_iff L hL0.ne').mpr h1, abs_neg,
      abs_of_nonneg (by positivity)]

theorem circle.dist_inl (a b : Fin m) :
    dist (BasedComplex.circle.center L m (.inl a)) (BasedComplex.circle.center L m (.inl b)) =
      BasedComplex.mesh L m * ((min ((a - b : Fin m) : ℕ) (m - ((a - b : Fin m) : ℕ)) : ℕ) : ℝ) := by
  simp only [BasedComplex.circle.center]
  rw [dist_eq_norm, ← AddCircle.coe_sub, coe_mesh_sub, norm_coe_mesh_mul L m _ (Fin.isLt _)]

def circle.ball (b : Fin m) (R : ℕ) : (BasedComplex.circle m).X → Prop :=
  BasedComplex.circle.InArc m (b - Fin.ofNat m R) (2 * R)

theorem circle.ball_inl_iff {b v : Fin m} {R : ℕ} (hR : 2 * R < m) :
    BasedComplex.circle.ball m b R (.inl v) ↔
      dist (BasedComplex.circle.center L m (.inl v)) (BasedComplex.circle.center L m (.inl b)) ≤ R * BasedComplex.mesh L m := by
  have hη := mesh_pos L m
  change ((v - (b - Fin.ofNat m R) : Fin m) : ℕ) ≤ 2 * R ↔ _
  rw [show v - (b - Fin.ofNat m R) = (v - b) + Fin.ofNat m R by abel, Fin.val_add,
    Fin.val_ofNat, Nat.mod_eq_of_lt (show R < m by omega), BasedComplex.circle.dist_inl, mul_comm (R : ℝ),
    mul_le_mul_iff_right₀ hη, Nat.cast_le]
  have hj := (v - b : Fin m).isLt
  generalize ((v - b : Fin m) : ℕ) = j at hj ⊢
  rcases lt_or_ge (j + R) m with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

theorem circle.ball_inr_iff {b e : Fin m} {R : ℕ} (hR : 2 * R + 1 < m) :
    BasedComplex.circle.ball m b R (.inr e) ↔ BasedComplex.circle.ball m b R (.inl e) ∧ BasedComplex.circle.ball m b R (.inl (e + 1)) := by
  change ((e - _ : Fin m) : ℕ) < 2 * R ↔ ((e - _ : Fin m) : ℕ) ≤ 2 * R ∧
    ((e + 1 - _ : Fin m) : ℕ) ≤ 2 * R
  rw [BasedComplex.circle.sub_succ, fin_val_add_one]
  split_ifs with h <;> omega

theorem circle.dist_inr_inl_le (e : Fin m) :
    dist (BasedComplex.circle.center L m (.inr e)) (BasedComplex.circle.center L m (.inl e)) ≤ BasedComplex.mesh L m / 2 := by
  have := BasedComplex.circle.edist_center_le L m (σ := .inr e) (τ := .inl e) (.inl rfl)
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by linarith [mesh_pos L m])] at this

theorem circle.dist_inr_inl_succ_le (e : Fin m) :
    dist (BasedComplex.circle.center L m (.inr e)) (BasedComplex.circle.center L m (.inl (e + 1))) ≤ BasedComplex.mesh L m / 2 := by
  have := BasedComplex.circle.edist_center_le L m (σ := .inr e) (τ := .inl (e + 1)) (.inr rfl)
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by linarith [mesh_pos L m])] at this

theorem circle.ball_of_dist {b : Fin m} {R : ℕ} (hR : 2 * R + 1 < m) {σ : (BasedComplex.circle m).X}
    (h : dist (BasedComplex.circle.center L m σ) (BasedComplex.circle.center L m (.inl b)) + BasedComplex.mesh L m / 2 ≤ R * BasedComplex.mesh L m) :
    BasedComplex.circle.ball m b R σ := by
  have hη := mesh_pos L m
  rcases σ with v | e
  · exact (BasedComplex.circle.ball_inl_iff L m (by omega)).mpr (by linarith)
  · refine (BasedComplex.circle.ball_inr_iff m hR).mpr ⟨(BasedComplex.circle.ball_inl_iff L m (by omega)).mpr ?_,
      (BasedComplex.circle.ball_inl_iff L m (by omega)).mpr ?_⟩
    · have := dist_triangle (BasedComplex.circle.center L m (.inl e)) (BasedComplex.circle.center L m (.inr e))
        (BasedComplex.circle.center L m (.inl b))
      linarith [BasedComplex.circle.dist_inr_inl_le L m e, dist_comm (BasedComplex.circle.center L m (.inl e))
        (BasedComplex.circle.center L m (.inr e))]
    · have := dist_triangle (BasedComplex.circle.center L m (.inl (e + 1))) (BasedComplex.circle.center L m (.inr e))
        (BasedComplex.circle.center L m (.inl b))
      linarith [BasedComplex.circle.dist_inr_inl_succ_le L m e, dist_comm (BasedComplex.circle.center L m (.inl (e + 1)))
        (BasedComplex.circle.center L m (.inr e))]

theorem circle.dist_of_ball {b : Fin m} {R : ℕ} (hR : 2 * R + 1 < m) {σ : (BasedComplex.circle m).X}
    (h : BasedComplex.circle.ball m b R σ) :
    dist (BasedComplex.circle.center L m σ) (BasedComplex.circle.center L m (.inl b)) ≤ R * BasedComplex.mesh L m + BasedComplex.mesh L m / 2 := by
  have hη := mesh_pos L m
  rcases σ with v | e
  · linarith [(BasedComplex.circle.ball_inl_iff L m (by omega)).mp h]
  · have h₁ := (BasedComplex.circle.ball_inl_iff L m (by omega)).mp ((BasedComplex.circle.ball_inr_iff m hR).mp h).1
    linarith [dist_triangle (BasedComplex.circle.center L m (.inr e)) (BasedComplex.circle.center L m (.inl e))
      (BasedComplex.circle.center L m (.inl b)), BasedComplex.circle.dist_inr_inl_le L m e]

theorem circle.ball_mono {b b' : Fin m} {R R' : ℕ} (hR : 2 * R + 1 < m) (hRR : R' ≤ R)
    (h : dist (BasedComplex.circle.center L m (.inl b')) (BasedComplex.circle.center L m (.inl b)) + R' * BasedComplex.mesh L m ≤
      R * BasedComplex.mesh L m) {σ : (BasedComplex.circle m).X} (hσ : BasedComplex.circle.ball m b' R' σ) : BasedComplex.circle.ball m b R σ := by
  have key : ∀ v, BasedComplex.circle.ball m b' R' (.inl v) → BasedComplex.circle.ball m b R (.inl v) := fun v hv ↦ by
    rw [BasedComplex.circle.ball_inl_iff L m (by omega)] at hv ⊢
    linarith [dist_triangle (BasedComplex.circle.center L m (.inl v)) (BasedComplex.circle.center L m (.inl b'))
      (BasedComplex.circle.center L m (.inl b))]
  rcases σ with v | e
  · exact key v hσ
  · rw [BasedComplex.circle.ball_inr_iff m (by omega)] at hσ ⊢
    exact ⟨key _ hσ.1, key _ hσ.2⟩

end CircleArith

section TorusBox

variable (L : ℝ) [Fact (0 < L)] (m n : ℕ) [NeZero m]

omit [Fact (0 < L)] [NeZero m] in
theorem prodLabel_apply {E : Type*} : (n : ℕ) → {C : Fin n → Cubical.BasedComplex} →
    (a : ∀ i, (C i).X → E) → (σ : (BasedComplex.prodComplex n C).X) → (k : Fin n) →
    BasedComplex.prodLabel n a σ k = a k (BasedComplex.coord n σ k)
  | 0, _, _, _, k => k.elim0
  | n + 1, _, a, σ, k => by
    induction k using Fin.cases with
    | zero => rfl
    | succ k => exact prodLabel_apply n (fun i ↦ a i.succ) σ.2 k

omit [Fact (0 < L)] in
theorem torus.center_apply (σ : (BasedComplex.torus m n).X) (k : Fin n) :
    BasedComplex.torus.center L m n σ k = BasedComplex.circle.center L m (BasedComplex.coord n σ k) :=
  prodLabel_apply n _ σ k

def torus.near (y : Fin n → AddCircle L) : Fin n → Fin m :=
  fun k ↦ Classical.choose (BasedComplex.circle.exists_near L m (y k))

theorem torus.dist_near (y : Fin n → AddCircle L) (k : Fin n) :
    dist (y k) (BasedComplex.circle.center L m (.inl (BasedComplex.torus.near L m n y k))) ≤ BasedComplex.mesh L m / 2 :=
  Classical.choose_spec (BasedComplex.circle.exists_near L m (y k))

def torus.ballBox (y : Fin n → AddCircle L) (R : Fin n → ℕ) : (BasedComplex.torus m n).X → Prop :=
  BasedComplex.torus.InBox m n (fun k ↦ BasedComplex.torus.near L m n y k - Fin.ofNat m (R k)) (fun k ↦ 2 * R k)

theorem torus.ballBox_iff (y : Fin n → AddCircle L) (R : Fin n → ℕ) (σ : (BasedComplex.torus m n).X) :
    BasedComplex.torus.ballBox L m n y R σ ↔ ∀ k, BasedComplex.circle.ball m (BasedComplex.torus.near L m n y k) (R k) (BasedComplex.coord n σ k) :=
  Iff.rfl

def torus.ballBoxContraction (y : Fin n → AddCircle L) (R : Fin n → ℕ)
    (hR : ∀ k, 2 * R k + 1 < m) : BasedComplex.SubContraction (BasedComplex.torus m n) (BasedComplex.torus.ballBox L m n y R) :=
  BasedComplex.torus.inBoxContraction m n _ _ fun k ↦ by have := hR k; omega

variable {L m n}

theorem torus.ballBox_of_dist {y : Fin n → AddCircle L} {R : Fin n → ℕ}
    (hR : ∀ k, 2 * R k + 1 < m) {σ : (BasedComplex.torus m n).X}
    (h : ∀ k, dist (BasedComplex.torus.center L m n σ k) (y k) + BasedComplex.mesh L m ≤ R k * BasedComplex.mesh L m) :
    BasedComplex.torus.ballBox L m n y R σ := fun k ↦ by
  refine BasedComplex.circle.ball_of_dist L m (hR k) ?_
  rw [← BasedComplex.torus.center_apply]
  linarith [h k, dist_triangle (BasedComplex.torus.center L m n σ k) (y k)
    (BasedComplex.circle.center L m (.inl (BasedComplex.torus.near L m n y k))), BasedComplex.torus.dist_near L m n y k]

theorem torus.dist_of_ballBox {y : Fin n → AddCircle L} {R : Fin n → ℕ}
    (hR : ∀ k, 2 * R k + 1 < m) {σ : (BasedComplex.torus m n).X} (h : BasedComplex.torus.ballBox L m n y R σ) (k : Fin n) :
    dist (BasedComplex.torus.center L m n σ k) (y k) ≤ R k * BasedComplex.mesh L m + BasedComplex.mesh L m := by
  have h₁ := BasedComplex.circle.dist_of_ball L m (hR k) (h k)
  rw [← BasedComplex.torus.center_apply] at h₁
  have h₂ := BasedComplex.torus.dist_near L m n y k
  rw [dist_comm] at h₂
  linarith [dist_triangle (BasedComplex.torus.center L m n σ k)
    (BasedComplex.circle.center L m (.inl (BasedComplex.torus.near L m n y k))) (y k)]

theorem torus.ballBox_mono {y y' : Fin n → AddCircle L} {R R' : Fin n → ℕ}
    (hR : ∀ k, 2 * R k + 1 < m) (hRR : ∀ k, R' k ≤ R k)
    (h : ∀ k, dist (y' k) (y k) + R' k * BasedComplex.mesh L m + BasedComplex.mesh L m ≤ R k * BasedComplex.mesh L m)
    {σ : (BasedComplex.torus m n).X} (hσ : BasedComplex.torus.ballBox L m n y' R' σ) : BasedComplex.torus.ballBox L m n y R σ :=
  fun k ↦ BasedComplex.circle.ball_mono L m (hR k) (hRR k) (by
    have h₁ := BasedComplex.torus.dist_near L m n y k
    have h₂ := BasedComplex.torus.dist_near L m n y' k
    rw [dist_comm] at h₂
    linarith [h k, dist_triangle (BasedComplex.circle.center L m (.inl (BasedComplex.torus.near L m n y' k))) (y' k)
      (BasedComplex.circle.center L m (.inl (BasedComplex.torus.near L m n y k))),
      dist_triangle (y' k) (y k) (BasedComplex.circle.center L m (.inl (BasedComplex.torus.near L m n y k)))]) (hσ k)

end TorusBox

end BasedComplex

end HSFormal.Cubical

namespace HSFormal.Cubical

open Matrix

namespace BasedComplex

section Approx

variable {L : ℝ} [Fact (0 < L)] {m n : ℕ} [NeZero m]

theorem torus.dist_center_le_of_d {σ τ : (BasedComplex.torus m n).X} (h : (BasedComplex.torus m n).d τ σ ≠ 0) :
    dist (BasedComplex.torus.center L m n τ) (BasedComplex.torus.center L m n σ) ≤ BasedComplex.mesh L m / 2 := by
  have := (edist_le_prop h).trans (BasedComplex.torus.prop_d_le L m n)
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by linarith [mesh_pos L m])] at this

theorem torus.isAugmented : (BasedComplex.torus m n).IsAugmented :=
  BasedComplex.IsAugmented.prod n fun _ ↦ isAugmented_oneDim _ _ _ _

theorem torus.center_mem (σ : (BasedComplex.torus m n).X) :
    BasedComplex.torus.center L m n σ ∈ (BasedComplex.torus.geometry L m n).carrier σ := by
  rw [← BasedComplex.torus.geometry_center]; exact (BasedComplex.torus.geometry L m n).center_mem σ

def FixCell (g : (Fin n → AddCircle L) → Fin n → AddCircle L) (σ : (BasedComplex.torus m n).X) : Prop :=
  ∀ x ∈ (BasedComplex.torus.geometry L m n).carrier σ, g x = x

theorem FixCell.of_face {g : (Fin n → AddCircle L) → Fin n → AddCircle L} {σ τ : (BasedComplex.torus m n).X}
    (h : (BasedComplex.torus m n).d τ σ ≠ 0) (hσ : FixCell g σ) : FixCell g τ :=
  fun x hx ↦ hσ x ((BasedComplex.torus.geometry L m n).face_sub τ σ h hx)

variable (L m n) in

structure ApproxParams (g : (Fin n → AddCircle L) → Fin n → AddCircle L) where
  R₀ : ℕ
  s : ℕ
  two_le : 2 ≤ R₀
  hs : ∀ x y, dist x y ≤ BasedComplex.mesh L m / 2 → dist (g x) (g y) + BasedComplex.mesh L m ≤ s * BasedComplex.mesh L m
  hm : 2 * (R₀ + n * s) + 1 < m

def torus.nearVertex (y : Fin n → AddCircle L) : (BasedComplex.torus m n).X := BasedComplex.torus.vertex m n (BasedComplex.torus.near L m n y)

theorem torus.deg_nearVertex (y : Fin n → AddCircle L) : (BasedComplex.torus m n).deg (BasedComplex.torus.nearVertex y) = 0 :=
  BasedComplex.torus.deg_vertex m n _

open scoped Classical in

def approxPre (g : (Fin n → AddCircle L) → Fin n → AddCircle L) :
    Matrix (BasedComplex.torus m n).X (BasedComplex.torus m n).X ℚ := fun ρ σ ↦
  if FixCell g σ then (if ρ = σ then 1 else 0)
  else (if ρ = BasedComplex.torus.nearVertex (g (BasedComplex.torus.center L m n σ)) then 1 else 0)

def ApproxFixed (g : (Fin n → AddCircle L) → Fin n → AddCircle L) (σ : (BasedComplex.torus m n).X) : Prop :=
  FixCell g σ ∨ (BasedComplex.torus m n).deg σ = 0

theorem approxPre_of_fix {g : (Fin n → AddCircle L) → Fin n → AddCircle L} {σ : (BasedComplex.torus m n).X}
    (hf : FixCell g σ) (ρ : (BasedComplex.torus m n).X) : approxPre g ρ σ = if ρ = σ then 1 else 0 := by
  simp [approxPre, hf]

theorem approxPre_of_not_fix {g : (Fin n → AddCircle L) → Fin n → AddCircle L}
    {σ : (BasedComplex.torus m n).X} (hf : ¬FixCell g σ) (ρ : (BasedComplex.torus m n).X) :
    approxPre g ρ σ = if ρ = BasedComplex.torus.nearVertex (g (BasedComplex.torus.center L m n σ)) then 1 else 0 := by
  simp [approxPre, hf]

theorem approxPre_col_vertex {g : (Fin n → AddCircle L) → Fin n → AddCircle L}
    {σ : (BasedComplex.torus m n).X} (h0 : (BasedComplex.torus m n).deg σ = 0) :
    ∃ v, (BasedComplex.torus m n).deg v = 0 ∧ ∀ ρ, approxPre g ρ σ = if ρ = v then 1 else 0 := by
  by_cases hf : FixCell g σ
  · exact ⟨σ, h0, approxPre_of_fix hf⟩
  · exact ⟨_, BasedComplex.torus.deg_nearVertex _, approxPre_of_not_fix hf⟩

theorem sum_aug_single {v : (BasedComplex.torus m n).X} (hv : (BasedComplex.torus m n).deg v = 0) :
    ∑ ρ, (BasedComplex.torus m n).aug ρ * (if ρ = v then (1 : ℚ) else 0) = 1 := by
  rw [Finset.sum_eq_single v (fun κ _ hκ ↦ by simp [hκ]) (by simp)]
  simp [BasedComplex.aug, hv]

namespace ApproxParams

variable {g : (Fin n → AddCircle L) → Fin n → AddCircle L} (P : ApproxParams L m n g)

def rad (σ : (BasedComplex.torus m n).X) : Fin n → ℕ := fun _ ↦ P.R₀ + (BasedComplex.torus m n).deg σ * P.s

omit [Fact (0 < L)] in
theorem rad_le (σ : (BasedComplex.torus m n).X) (k : Fin n) : P.rad σ k ≤ P.R₀ + n * P.s := by
  have := BasedComplex.torus.dimLE m n σ
  simp only [rad]
  gcongr

omit [Fact (0 < L)] in
theorem rad_lt (σ : (BasedComplex.torus m n).X) (k : Fin n) : 2 * P.rad σ k + 1 < m := by
  have := P.rad_le σ k; have := P.hm; omega

omit [Fact (0 < L)] in
theorem two_le_rad (σ : (BasedComplex.torus m n).X) (k : Fin n) : (2 : ℝ) ≤ P.rad σ k := by
  have : 2 ≤ P.rad σ k := le_trans P.two_le (Nat.le_add_right _ _)
  exact_mod_cast this

def box (σ : (BasedComplex.torus m n).X) : (BasedComplex.torus m n).X → Prop :=
  BasedComplex.torus.ballBox L m n (g (BasedComplex.torus.center L m n σ)) (P.rad σ)

theorem box_nest (τ σ : (BasedComplex.torus m n).X) (h : (BasedComplex.torus m n).d τ σ ≠ 0) (ρ : (BasedComplex.torus m n).X)
    (hρ : P.box τ ρ) : P.box σ ρ := by
  have hdeg := (BasedComplex.torus m n).d_deg τ σ h
  have hd := P.hs _ _ (BasedComplex.torus.dist_center_le_of_d (L := L) h)
  have hRR : ∀ k, P.rad τ k ≤ P.rad σ k := fun k ↦ by
    simp only [rad, hdeg]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
  refine BasedComplex.torus.ballBox_mono (P.rad_lt σ) hRR (fun k ↦ ?_) hρ
  have := dist_le_pi_dist (g (BasedComplex.torus.center L m n τ)) (g (BasedComplex.torus.center L m n σ)) k
  simp only [rad, hdeg]
  push_cast
  nlinarith

theorem pre_supp (ρ σ : (BasedComplex.torus m n).X) (h : approxPre g ρ σ ≠ 0) : P.box σ ρ := by
  have hη := mesh_pos L m
  have hrad : ∀ k, (2 : ℝ) * BasedComplex.mesh L m ≤ P.rad σ k * BasedComplex.mesh L m := fun k ↦
    mul_le_mul_of_nonneg_right (P.two_le_rad σ k) hη.le
  by_cases hf : FixCell g σ
  · rw [approxPre_of_fix hf] at h
    obtain rfl : ρ = σ := by by_contra h'; simp [h'] at h
    refine BasedComplex.torus.ballBox_of_dist (P.rad_lt ρ) fun k ↦ ?_
    rw [hf _ (BasedComplex.torus.center_mem ρ), dist_self]
    linarith [hrad k]
  · rw [approxPre_of_not_fix hf] at h
    obtain rfl : ρ = BasedComplex.torus.nearVertex (g (BasedComplex.torus.center L m n σ)) := by
      by_contra h'; simp [h'] at h
    refine BasedComplex.torus.ballBox_of_dist (P.rad_lt σ) fun k ↦ ?_
    rw [BasedComplex.torus.nearVertex, BasedComplex.torus.center_vertex, dist_comm]
    linarith [hrad k, BasedComplex.torus.dist_near L m n (g (BasedComplex.torus.center L m n σ)) k]

theorem pre_comm (ρ σ : (BasedComplex.torus m n).X) (hσ : ApproxFixed g σ) :
    ((BasedComplex.torus m n).d * approxPre (m := m) g) ρ σ = (approxPre (m := m) g * (BasedComplex.torus m n).d) ρ σ := by
  by_cases hf : FixCell g σ
  · have e₁ : ((BasedComplex.torus m n).d * approxPre (m := m) g) ρ σ = (BasedComplex.torus m n).d ρ σ := by
      rw [mul_apply, Finset.sum_eq_single σ (fun κ _ hκ ↦ by simp [approxPre_of_fix hf, hκ])
        (by simp)]
      simp [approxPre_of_fix hf]
    have e₂ : (approxPre (m := m) g * (BasedComplex.torus m n).d) ρ σ = (BasedComplex.torus m n).d ρ σ := by
      rw [mul_apply, Finset.sum_eq_single ρ (fun τ _ hτ ↦ by
        by_cases h : (BasedComplex.torus m n).d τ σ = 0
        · simp [h]
        · simp [approxPre_of_fix (FixCell.of_face h hf), Ne.symm hτ]) (by simp)]
      by_cases h : (BasedComplex.torus m n).d ρ σ = 0
      · simp [h]
      · simp [approxPre_of_fix (FixCell.of_face h hf)]
    rw [e₁, e₂]
  · have h0 : (BasedComplex.torus m n).deg σ = 0 := hσ.resolve_left hf
    set v := BasedComplex.torus.nearVertex (L := L) (m := m) (g (BasedComplex.torus.center L m n σ))
    have e₁ : ((BasedComplex.torus m n).d * approxPre (m := m) g) ρ σ = (BasedComplex.torus m n).d ρ v := by
      rw [mul_apply, Finset.sum_eq_single v (fun κ _ hκ ↦ by simp [approxPre_of_not_fix hf, hκ, v])
        (by simp)]
      simp [approxPre_of_not_fix hf, v]
    have e₂ : (approxPre (m := m) g * (BasedComplex.torus m n).d) ρ σ = 0 :=
      Finset.sum_eq_zero fun τ _ ↦ by
        by_cases h : (BasedComplex.torus m n).d τ σ = 0
        · simp [h]
        · have := (BasedComplex.torus m n).d_deg τ σ h; omega
    rw [e₁, e₂]
    by_contra h
    have := (BasedComplex.torus m n).d_deg ρ v h
    rw [BasedComplex.torus.deg_nearVertex] at this
    omega

open scoped Classical in

def hom : BasedComplex.Hom (BasedComplex.torus m n) (BasedComplex.torus m n) :=
  BasedComplex.carrierHom (fun σ ↦ BasedComplex.torus.ballBoxContraction L m n _ _ (P.rad_lt σ)) (ApproxFixed g)
    (approxPre g) (fun τ σ h ρ hρ ↦ P.box_nest τ σ h ρ hρ)
    (fun τ σ h hσ ↦ hσ.elim (fun hf ↦ .inl (FixCell.of_face h hf)) fun h0 ↦ by
      have := (BasedComplex.torus m n).d_deg τ σ h; omega)
    (fun σ h ↦ .inr h)
    (fun ρ σ hσ h ↦ by
      by_cases hf : FixCell g σ
      · rw [approxPre_of_fix hf] at h
        obtain rfl : ρ = σ := by by_contra h'; simp [h'] at h
        rfl
      · rw [approxPre_of_not_fix hf] at h
        obtain rfl : ρ = BasedComplex.torus.nearVertex (g (BasedComplex.torus.center L m n σ)) := by
          by_contra h'; simp [h'] at h
        rw [BasedComplex.torus.deg_nearVertex, hσ.resolve_left hf])
    (fun ρ σ _ h ↦ P.pre_supp ρ σ h) (fun ρ σ hσ ↦ pre_comm ρ σ hσ)
    (fun σ hσ ↦ by
      obtain ⟨v, hv, hcol⟩ := approxPre_col_vertex (g := g) (L := L) hσ
      simp_rw [hcol]
      exact sum_aug_single hv)
    BasedComplex.torus.isAugmented

theorem hom_supp {ρ σ : (BasedComplex.torus m n).X} (h : P.hom.f ρ σ ≠ 0) : P.box σ ρ := by
  classical
  exact carrierHom_supp _ _ _ _ _ _ _ _ _ _ _ h

theorem hom_of_fixed {σ : (BasedComplex.torus m n).X} (hσ : ApproxFixed g σ) (ρ : (BasedComplex.torus m n).X) :
    P.hom.f ρ σ = approxPre g ρ σ := by
  classical
  rw [hom]
  exact carrierHom_f_of_fixed _ _ _ _ _ _ _ _ _ _ _ hσ ρ

theorem hom_of_fix {σ : (BasedComplex.torus m n).X} (hσ : FixCell g σ) (ρ : (BasedComplex.torus m n).X) :
    P.hom.f ρ σ = if ρ = σ then 1 else 0 := by
  rw [P.hom_of_fixed (.inl hσ), approxPre_of_fix hσ]

theorem hom_dist {ρ σ : (BasedComplex.torus m n).X} (h : P.hom.f ρ σ ≠ 0) :
    dist (BasedComplex.torus.center L m n ρ) (g (BasedComplex.torus.center L m n σ)) ≤
      (P.R₀ + n * P.s + 1 : ℕ) * BasedComplex.mesh L m := by
  have hη := mesh_pos L m
  refine (dist_pi_le_iff (by positivity)).mpr fun k ↦ ?_
  refine (BasedComplex.torus.dist_of_ballBox (P.rad_lt σ) (P.hom_supp h) k).trans ?_
  have : (P.rad σ k : ℝ) ≤ (P.R₀ + n * P.s : ℕ) := by exact_mod_cast P.rad_le σ k
  push_cast at this ⊢
  nlinarith

theorem hom_eq_id (hg : ∀ x, g x = x) : P.hom = BasedComplex.Hom.id (BasedComplex.torus m n) :=
  BasedComplex.Hom.ext <| by
    ext ρ σ
    rw [P.hom_of_fix (fun x _ ↦ hg x)]
    simp [BasedComplex.Hom.id, one_apply]

theorem hom_aug (σ : (BasedComplex.torus m n).X) :
    ∑ ρ, (BasedComplex.torus m n).aug ρ * P.hom.f ρ σ = (BasedComplex.torus m n).aug σ := by
  by_cases h0 : (BasedComplex.torus m n).deg σ = 0
  · simp_rw [P.hom_of_fixed (.inr h0)]
    obtain ⟨v, hv, hcol⟩ := approxPre_col_vertex (g := g) (L := L) h0
    simp_rw [hcol]
    rw [sum_aug_single hv]
    simp [BasedComplex.aug, h0]
  · rw [show (BasedComplex.torus m n).aug σ = 0 by simp [BasedComplex.aug, h0]]
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases h : P.hom.f ρ σ = 0
    · simp [h]
    · have := P.hom.deg0 ρ σ h
      simp [BasedComplex.aug, show (BasedComplex.torus m n).deg ρ ≠ 0 by omega]

theorem hom_mulVec_cycle {z : (BasedComplex.torus m n).X → ℚ} (hz : BasedComplex.IsCycle (BasedComplex.torus m n) n z)
    {Q : (BasedComplex.torus m n).X → Prop} (SQ : BasedComplex.SubContraction (BasedComplex.torus m n) Q)
    (hQ : ∀ σ, ¬FixCell g σ → Q σ ∧ ∀ ρ, P.hom.f ρ σ ≠ 0 → Q ρ) : P.hom.f *ᵥ z = z := by
  set γ : (BasedComplex.torus m n).X → ℚ := P.hom.f *ᵥ z - z with hγ
  have hγ' : ∀ ρ, γ ρ = ∑ σ, (P.hom.f - 1) ρ σ * z σ := fun ρ ↦ by
    simp only [hγ, Pi.sub_apply, mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
      one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsupp : ∀ ρ, γ ρ ≠ 0 → Q ρ := fun ρ h ↦ by
    rw [hγ'] at h
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h₁ := left_ne_zero_of_mul hσ
    have hf : ¬FixCell g σ := fun hf ↦ h₁ (by
      rw [Matrix.sub_apply, P.hom_of_fix hf, one_apply]; simp)
    obtain ⟨hQσ, hQρ⟩ := hQ σ hf
    by_cases hρ : P.hom.f ρ σ = 0
    · rw [Matrix.sub_apply, hρ, one_apply] at h₁
      by_cases e : ρ = σ
      · exact e ▸ hQσ
      · simp [e] at h₁
    · exact hQρ ρ hρ
  have hcyc : (BasedComplex.torus m n).d *ᵥ γ = 0 := by
    rw [hγ, mulVec_sub, mulVec_mulVec, P.hom.comm, ← mulVec_mulVec, hz.cycle, mulVec_zero,
      sub_zero]
  have haug : ∑ ρ, (BasedComplex.torus m n).aug ρ * γ ρ = 0 := by
    simp only [hγ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, mulVec, dotProduct,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, P.hom_aug]
    ring
  have hdeg : ∀ κ, γ κ ≠ 0 → (BasedComplex.torus m n).deg κ = n := fun κ h ↦ by
    rw [hγ'] at h
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hzσ := hz.deg σ (right_ne_zero_of_mul hσ)
    have h₁ := left_ne_zero_of_mul hσ
    by_cases hρ : P.hom.f κ σ = 0
    · rw [Matrix.sub_apply, hρ, one_apply] at h₁
      by_cases e : κ = σ
      · rw [e, hzσ]
      · simp [e] at h₁
    · have := P.hom.deg0 κ σ hρ; omega
  have hs : SQ.s *ᵥ γ = 0 := by
    ext ρ
    simp only [mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun κ _ ↦ ?_
    by_cases h : γ κ = 0
    · rw [h, mul_zero]
    · rw [SQ.s_eq_zero (k := n) (fun ρ _ ↦ BasedComplex.torus.dimLE m n ρ) (hdeg κ h).ge, zero_mul]
  have := SQ.fill hsupp hcyc haug
  rw [hs, mulVec_zero] at this
  exact (sub_eq_zero.mp this.symm)

end ApproxParams

def boxHtpy {C : Cubical.BasedComplex} (F G : BasedComplex.Hom C (BasedComplex.torus m n)) (p : C.X → Fin n → AddCircle L)
    (r : C.X → Fin n → ℕ) (hr : ∀ σ k, 2 * r σ k + 1 < m)
    (hnest : ∀ τ σ, C.d τ σ ≠ 0 → ∀ k, r τ k ≤ r σ k ∧
      dist (p τ k) (p σ k) + r τ k * BasedComplex.mesh L m + BasedComplex.mesh L m ≤ r σ k * BasedComplex.mesh L m)
    (hF : ∀ ρ σ, F.f ρ σ ≠ 0 → BasedComplex.torus.ballBox L m n (p σ) (r σ) ρ)
    (hG : ∀ ρ σ, G.f ρ σ ≠ 0 → BasedComplex.torus.ballBox L m n (p σ) (r σ) ρ)
    (haug : ∀ σ, C.deg σ = 0 →
      ∑ ρ, (BasedComplex.torus m n).aug ρ * F.f ρ σ = ∑ ρ, (BasedComplex.torus m n).aug ρ * G.f ρ σ) : BasedComplex.Htpy F G :=
  BasedComplex.carrierHtpy (fun σ ↦ BasedComplex.torus.ballBoxContraction L m n (p σ) (r σ) (hr σ)) F G
    (fun τ σ h _ hρ ↦ BasedComplex.torus.ballBox_mono (hr σ) (fun k ↦ (hnest τ σ h k).1)
      (fun k ↦ (hnest τ σ h k).2) hρ) hF hG haug

theorem boxHtpy_supp {C : Cubical.BasedComplex} {F G : BasedComplex.Hom C (BasedComplex.torus m n)}
    {p : C.X → Fin n → AddCircle L} {r : C.X → Fin n → ℕ} {hr hnest hF hG haug}
    {ρ : (BasedComplex.torus m n).X} {σ : C.X} (h : (boxHtpy F G p r hr hnest hF hG haug).h ρ σ ≠ 0) :
    BasedComplex.torus.ballBox L m n (p σ) (r σ) ρ :=
  carrierHtpy_supp _ _ _ _ _ _ _ h

theorem boxHtpy_dist {C : Cubical.BasedComplex} {F G : BasedComplex.Hom C (BasedComplex.torus m n)}
    {p : C.X → Fin n → AddCircle L} {r : C.X → Fin n → ℕ} {hr hnest hF hG haug}
    {ρ : (BasedComplex.torus m n).X} {σ : C.X} (h : (boxHtpy F G p r hr hnest hF hG haug).h ρ σ ≠ 0)
    (k : Fin n) : dist (BasedComplex.torus.center L m n ρ k) (p σ k) ≤ r σ k * BasedComplex.mesh L m + BasedComplex.mesh L m :=
  BasedComplex.torus.dist_of_ballBox (hr σ) (boxHtpy_supp h) k

theorem boxHtpy_eq_zero {C : Cubical.BasedComplex} {F G : BasedComplex.Hom C (BasedComplex.torus m n)}
    {p : C.X → Fin n → AddCircle L} {r : C.X → Fin n → ℕ} {hr hnest hF hG haug}
    {Z : C.X → Prop} (hZ : ∀ τ σ, C.d τ σ ≠ 0 → Z σ → Z τ)
    (hFG : ∀ ρ σ, Z σ → F.f ρ σ = G.f ρ σ) {σ : C.X} (hσ : Z σ) (ρ : (BasedComplex.torus m n).X) :
    (boxHtpy F G p r hr hnest hF hG haug).h ρ σ = 0 :=
  carrierHtpy_eq_zero _ _ _ _ _ _ _ hZ hFG hσ ρ

end Approx

end BasedComplex

end HSFormal.Cubical
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.ChainModelMaps
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Filter Metric Topology Set
open HSFormal.Cubical HSFormal.Cubical.BasedComplex

namespace HSFormal.FixedData



variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  (d : HSFormal.FixedData p n M)

def cutoff (t : ℝ) : ℝ := max 0 (min 1 (3 - 2 * t))

theorem cutoff_nonneg (t : ℝ) : 0 ≤ cutoff t := le_max_left _ _

theorem cutoff_le_one (t : ℝ) : cutoff t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutoff_of_le_one {t : ℝ} (ht : t ≤ 1) : cutoff t = 1 := by
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem cutoff_of_ge {t : ℝ} (ht : 3 / 2 ≤ t) : cutoff t = 0 := by
  rw [cutoff, max_eq_left (min_le_of_right_le (by linarith))]

theorem continuous_cutoff : Continuous cutoff := by unfold cutoff; fun_prop

def chartAct (a : ℤ_[p]) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  d.φ (a +ᵥ d.φ.symm v)

theorem symm_mem_source {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 2) : d.φ.symm v ∈ d.φ.source :=
  d.φ.map_target (d.mem_target_of_norm_lt hv (by norm_num))

theorem apply_symm {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 2) : d.φ (d.φ.symm v) = v :=
  d.φ.right_inv (d.mem_target_of_norm_lt hv (by norm_num))

theorem vadd_symm_mem_source {a : ℤ_[p]} (ha : a ∈ d.H) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ ≤ 2) : a +ᵥ d.φ.symm v ∈ d.φ.source :=
  d.vadd_mem_source a ha _ (d.symm_mem_source hv) (by rwa [d.apply_symm hv])

theorem norm_chartAct_sub_le {a : ℤ_[p]} (ha : a ∈ d.H) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ ≤ 2) : ‖d.chartAct a v - v‖ ≤ d.D := by
  have := d.displacement_le a ha _ (d.symm_mem_source hv) (by rwa [d.apply_symm hv])
  rwa [d.apply_symm hv] at this

theorem chartAct_zero {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 2) : d.chartAct 0 v = v := by
  rw [chartAct, zero_vadd, d.apply_symm hv]

theorem symm_chartAct {a : ℤ_[p]} (ha : a ∈ d.H) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 2) :
    d.φ.symm (d.chartAct a v) = a +ᵥ d.φ.symm v :=
  d.φ.left_inv (d.vadd_symm_mem_source ha hv)

theorem chartAct_chartAct {a b : ℤ_[p]} (ha : a ∈ d.H) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ ≤ 2) : d.chartAct b (d.chartAct a v) = d.chartAct (b + a) v := by
  rw [chartAct, d.symm_chartAct ha hv, vadd_vadd]; rfl

def disp (a : ℤ_[p]) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if ‖v‖ < 2 then cutoff ‖v‖ • (d.chartAct a v - v) else 0

theorem norm_disp_le {a : ℤ_[p]} (ha : a ∈ d.H) (v : EuclideanSpace ℝ (Fin n)) :
    ‖d.disp a v‖ ≤ d.D := by
  unfold disp
  split_ifs with hv
  · rw [norm_smul, Real.norm_of_nonneg (cutoff_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one _)).trans
      (d.norm_chartAct_sub_le ha hv.le)
  · simpa using d.D_nonneg

theorem disp_of_ge {a : ℤ_[p]} {v : EuclideanSpace ℝ (Fin n)} (hv : 3 / 2 ≤ ‖v‖) :
    d.disp a v = 0 := by
  unfold disp
  split_ifs
  · rw [cutoff_of_ge hv, zero_smul]
  · rfl

theorem add_disp_of_le_one (a : ℤ_[p]) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) :
    v + d.disp a v = d.chartAct a v := by
  rw [disp, if_pos (by linarith), cutoff_of_le_one hv, one_smul, add_sub_cancel]

theorem disp_zero (v : EuclideanSpace ℝ (Fin n)) : d.disp 0 v = 0 := by
  unfold disp
  split_ifs with hv
  · rw [d.chartAct_zero hv.le, sub_self, smul_zero]
  · rfl

def toTorus (w : EuclideanSpace ℝ (Fin n)) : Fin n → AddCircle (16 : ℝ) :=
  fun k ↦ ((w k : ℝ) : AddCircle (16 : ℝ))

def hatT (a : ℤ_[p]) (x : Fin n → AddCircle (16 : ℝ)) : Fin n → AddCircle (16 : ℝ) :=
  x + toTorus (d.disp a (HSFormal.Cubical.BasedComplex.liftVec 16 x))

theorem hatT_zero (x : Fin n → AddCircle (16 : ℝ)) : d.hatT 0 x = x := by
  ext k; simp [hatT, disp_zero, toTorus]

theorem hatT_of_ge {a : ℤ_[p]} {x : Fin n → AddCircle (16 : ℝ)} (hx : 3 / 2 ≤ ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖) :
    d.hatT a x = x := by
  ext k; simp [hatT, d.disp_of_ge hx, toTorus]

theorem liftHalf_coe {t : ℝ} (ht : t ∈ Ico (-8 : ℝ) 8) : HSFormal.Cubical.BasedComplex.liftHalf 16 (t : AddCircle (16 : ℝ)) = t := by
  have ht' : t ∈ Ico (-((16 : ℝ) / 2)) (-((16 : ℝ) / 2) + 16) := by
    constructor <;> linarith [ht.1, ht.2]
  rw [HSFormal.Cubical.BasedComplex.liftHalf, AddCircle.equivIco_coe_eq ht']

theorem liftVec_apply (x : Fin n → AddCircle (16 : ℝ)) (k : Fin n) :
    HSFormal.Cubical.BasedComplex.liftVec 16 x k = HSFormal.Cubical.BasedComplex.liftHalf 16 (x k) := rfl

theorem toTorus_liftVec (x : Fin n → AddCircle (16 : ℝ)) : toTorus (HSFormal.Cubical.BasedComplex.liftVec 16 x) = x := by
  ext k; exact coe_liftHalf 16 (x k)

theorem abs_coord_le_norm (w : EuclideanSpace ℝ (Fin n)) (k : Fin n) : |w k| ≤ ‖w‖ := by
  have := PiLp.norm_apply_le w k
  rwa [Real.norm_eq_abs] at this

theorem liftVec_toTorus {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ < 8) :
    HSFormal.Cubical.BasedComplex.liftVec 16 (toTorus w) = w := by
  ext k
  rw [liftVec_apply, toTorus, liftHalf_coe]
  have := abs_coord_le_norm w k
  constructor <;> [linarith [neg_abs_le (w k)]; linarith [le_abs_self (w k)]]

theorem liftVec_add_toTorus {x : Fin n → AddCircle (16 : ℝ)} {w : EuclideanSpace ℝ (Fin n)}
    (h : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x + w‖ < 8) : HSFormal.Cubical.BasedComplex.liftVec 16 (x + toTorus w) = HSFormal.Cubical.BasedComplex.liftVec 16 x + w := by
  ext k
  have e : x k + toTorus w k = ((HSFormal.Cubical.BasedComplex.liftVec 16 x k + w k : ℝ) : AddCircle (16 : ℝ)) := by
    rw [AddCircle.coe_add, liftVec_apply, coe_liftHalf]; rfl
  rw [liftVec_apply, Pi.add_apply, e, liftHalf_coe]
  · rfl
  · have := abs_coord_le_norm (HSFormal.Cubical.BasedComplex.liftVec 16 x + w) k
    simp only [PiLp.add_apply] at this
    constructor <;> [linarith [neg_abs_le (HSFormal.Cubical.BasedComplex.liftVec 16 x k + w k)];
      linarith [le_abs_self (HSFormal.Cubical.BasedComplex.liftVec 16 x k + w k)]]

theorem liftVec_hatT {a : ℤ_[p]} (ha : a ∈ d.H) (x : Fin n → AddCircle (16 : ℝ)) :
    HSFormal.Cubical.BasedComplex.liftVec 16 (d.hatT a x) = HSFormal.Cubical.BasedComplex.liftVec 16 x + d.disp a (HSFormal.Cubical.BasedComplex.liftVec 16 x) := by
  by_cases hx : 3 / 2 ≤ ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖
  · rw [d.hatT_of_ge hx, d.disp_of_ge hx, add_zero]
  · refine liftVec_add_toTorus ?_
    linarith [norm_add_le (HSFormal.Cubical.BasedComplex.liftVec 16 x) (d.disp a (HSFormal.Cubical.BasedComplex.liftVec 16 x)), d.norm_disp_le ha
      (HSFormal.Cubical.BasedComplex.liftVec 16 x), d.D_lt]

theorem liftVec_hatT_of_le_one {a : ℤ_[p]} (ha : a ∈ d.H) {x : Fin n → AddCircle (16 : ℝ)}
    (hx : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ ≤ 1) : HSFormal.Cubical.BasedComplex.liftVec 16 (d.hatT a x) = d.chartAct a (HSFormal.Cubical.BasedComplex.liftVec 16 x) := by
  rw [d.liftVec_hatT ha, d.add_disp_of_le_one a hx]

theorem hatT_of_le_one {a : ℤ_[p]} (ha : a ∈ d.H) {x : Fin n → AddCircle (16 : ℝ)}
    (hx : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ ≤ 1) : d.hatT a x = toTorus (d.chartAct a (HSFormal.Cubical.BasedComplex.liftVec 16 x)) := by
  rw [← d.liftVec_hatT_of_le_one ha hx, toTorus_liftVec]

theorem dist_coe_coord_le (t : ℝ) : ‖((t : ℝ) : AddCircle (16 : ℝ))‖ ≤ |t| := by
  rw [← Real.norm_eq_abs]; exact QuotientAddGroup.norm_mk_le_norm

theorem dist_add_toTorus_le (x : Fin n → AddCircle (16 : ℝ)) (w : EuclideanSpace ℝ (Fin n)) :
    dist (x + toTorus w) x ≤ ‖w‖ := by
  refine (dist_pi_le_iff (norm_nonneg _)).mpr fun k ↦ ?_
  rw [Pi.add_apply, dist_eq_norm, add_sub_cancel_left]
  exact (dist_coe_coord_le _).trans (abs_coord_le_norm w k)

theorem dist_hatT_le {a : ℤ_[p]} (ha : a ∈ d.H) (x : Fin n → AddCircle (16 : ℝ)) :
    dist (d.hatT a x) x ≤ d.D :=
  (dist_add_toTorus_le x _).trans (d.norm_disp_le ha _)

def l2 (x y : Fin n → AddCircle (16 : ℝ)) : ℝ :=
  dist (WithLp.toLp 2 x : PiLp 2 fun _ : Fin n ↦ AddCircle (16 : ℝ)) (WithLp.toLp 2 y)

theorem l2_eq (x y : Fin n → AddCircle (16 : ℝ)) : l2 x y = √(∑ k, dist (x k) (y k) ^ 2) := by
  rw [l2, PiLp.dist_eq_of_L2]

theorem l2_triangle (x y z : Fin n → AddCircle (16 : ℝ)) : l2 x z ≤ l2 x y + l2 y z :=
  dist_triangle _ _ _

theorem l2_comm (x y : Fin n → AddCircle (16 : ℝ)) : l2 x y = l2 y x := dist_comm _ _

theorem norm_liftVec_eq (x : Fin n → AddCircle (16 : ℝ)) : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ = l2 x 0 := by
  rw [EuclideanSpace.norm_eq, l2_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs]
  change |HSFormal.Cubical.BasedComplex.liftHalf 16 (x k)| ^ 2 = _
  rw [abs_liftHalf]

theorem l2_add_toTorus_le (x : Fin n → AddCircle (16 : ℝ)) (w : EuclideanSpace ℝ (Fin n)) :
    l2 (x + toTorus w) x ≤ ‖w‖ := by
  rw [l2_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [Pi.add_apply, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (dist_coe_coord_le _) 2

theorem l2_hatT_le {a : ℤ_[p]} (ha : a ∈ d.H) (x : Fin n → AddCircle (16 : ℝ)) :
    l2 (d.hatT a x) x ≤ d.D :=
  (l2_add_toTorus_le x _).trans (d.norm_disp_le ha _)

theorem l2_le_of_coord_le {x y : Fin n → AddCircle (16 : ℝ)} {a : Fin n → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ k, dist (x k) (y k) ≤ a k + δ) :
    l2 x y ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n))‖ + √n * δ := by
  have e : ‖(WithLp.toLp 2 (fun _ : Fin n ↦ δ) : EuclideanSpace ℝ (Fin n))‖ = √n * δ := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ]
  rw [← e]
  refine le_trans ?_ (norm_add_le _ _)
  rw [l2_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  simp only [PiLp.add_apply, Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ dist_nonneg (h k) 2

theorem norm_toLp_le_l2 {x y : Fin n → AddCircle (16 : ℝ)} {a : Fin n → ℝ}
    (h : ∀ k, 0 ≤ a k ∧ a k ≤ dist (x k) (y k)) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n))‖ ≤ l2 x y := by
  rw [l2_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ (h k).1 (h k).2 2

theorem l2_le_sqrt_mul_dist (x y : Fin n → AddCircle (16 : ℝ)) : l2 x y ≤ √n * dist x y := by
  rw [l2_eq, ← Real.sqrt_sq dist_nonneg, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ k, dist (x k) (y k) ^ 2 ≤ ∑ _k : Fin n, dist x y ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist x y k) 2
    _ = n * dist x y ^ 2 := by simp

theorem dist_le_l2 (x y : Fin n → AddCircle (16 : ℝ)) : dist x y ≤ l2 x y := by
  refine (dist_pi_le_iff (by rw [l2]; exact dist_nonneg)).mpr fun k ↦ ?_
  rw [l2_eq]
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun k ↦ dist (x k) (y k) ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ k)

section Label

variable [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M] [FirstCountableTopology M]

theorem fhat_eq_chartHomotopyFun (v : EuclideanSpace ℝ (Fin n)) :
    d.fhat v = d.chartHomotopyFun (0, v) := rfl

theorem fhat_eq_infty {v : EuclideanSpace ℝ (Fin n)} (hv : d.ρ + 2 * d.D < ‖v‖) :
    d.fhat v = OnePoint.infty := by
  rw [fhat_eq_chartHomotopyFun]; exact d.chartHomotopyFun_eq_infty hv

theorem fhat_chartAct {a : ℤ_[p]} (ha : a ∈ d.H) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 1) :
    d.fhat (d.chartAct a v) = d.fhat v := by
  have hv2 : ‖v‖ ≤ 2 := by linarith
  have hw : ‖d.chartAct a v‖ < 4 := by
    linarith [norm_sub_norm_le (d.chartAct a v) v, d.norm_chartAct_sub_le ha hv2, d.D_lt]
  rw [d.fhat_coe_of_mem_target (d.mem_target_of_norm_lt le_rfl hw),
    d.fhat_coe_of_mem_target (d.mem_target_of_norm_lt hv2 (by norm_num)), d.symm_chartAct ha hv2,
    d.f_vadd ha]

theorem torusLabel_hatT {a : ℤ_[p]} (ha : a ∈ d.H) (x : Fin n → AddCircle (16 : ℝ)) :
    d.torusLabel (d.hatT a x) = d.torusLabel x := by
  have hρ := d.ρ_lt.trans d.ρplus_lt
  have hD := d.D_lt
  have hD0 := d.D_nonneg
  change d.fhat (HSFormal.Cubical.BasedComplex.liftVec 16 (d.hatT a x)) = d.fhat (HSFormal.Cubical.BasedComplex.liftVec 16 x)
  by_cases hx : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ ≤ 1
  · rw [d.liftVec_hatT_of_le_one ha hx, d.fhat_chartAct ha hx]
  · push_neg at hx
    rw [d.liftVec_hatT ha, d.fhat_eq_infty (v := HSFormal.Cubical.BasedComplex.liftVec 16 x) (by linarith),
      d.fhat_eq_infty]
    have h₁ := norm_sub_le (HSFormal.Cubical.BasedComplex.liftVec 16 x + d.disp a (HSFormal.Cubical.BasedComplex.liftVec 16 x)) (d.disp a (HSFormal.Cubical.BasedComplex.liftVec 16 x))
    rw [add_sub_cancel_right] at h₁
    linarith [d.norm_disp_le ha (HSFormal.Cubical.BasedComplex.liftVec 16 x)]

end Label

theorem continuous_toTorus : Continuous (toTorus (n := n)) :=
  continuous_pi fun k ↦ QuotientAddGroup.continuous_mk.comp ((PiLp.continuous_apply 2 _ k))

theorem norm_liftVec_eq_sqrt (x : Fin n → AddCircle (16 : ℝ)) :
    ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ = √(∑ k, ‖x k‖ ^ 2) := by
  rw [norm_liftVec_eq, l2_eq]
  simp

theorem continuous_norm_liftVec : Continuous fun x : Fin n → AddCircle (16 : ℝ) ↦ ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ := by
  simp_rw [norm_liftVec_eq_sqrt]
  fun_prop

theorem continuousAt_liftVec {x : Fin n → AddCircle (16 : ℝ)} (hx : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ < 8) :
    ContinuousAt (HSFormal.Cubical.BasedComplex.liftVec 16) x := by
  have hx' : ∀ k, x k ≠ ((-((16 : ℝ) / 2) : ℝ) : AddCircle (16 : ℝ)) := fun k h ↦ by
    have h₁ : |HSFormal.Cubical.BasedComplex.liftHalf 16 (x k)| ≤ ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ := abs_coord_le_norm (HSFormal.Cubical.BasedComplex.liftVec 16 x) k
    rw [abs_liftHalf, h, (AddCircle.norm_coe_eq_abs_iff 16 (by norm_num)).mpr (by norm_num)]
      at h₁
    norm_num at h₁
    linarith
  have h₁ : ∀ i, ContinuousAt (fun y : Fin n → AddCircle (16 : ℝ) ↦ HSFormal.Cubical.BasedComplex.liftHalf 16 (y i)) x :=
    fun i ↦ (continuous_subtype_val.continuousAt.comp
      (AddCircle.continuousAt_equivIco 16 _ (hx' i))).comp
        (f := fun y : Fin n → AddCircle (16 : ℝ) ↦ y i) (continuous_apply i).continuousAt
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr h₁)

theorem toTorus_zero : toTorus (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  funext k; simp [toTorus]

def hatDisp (q : ℤ_[p] × (Fin n → AddCircle (16 : ℝ))) : Fin n → AddCircle (16 : ℝ) :=
  toTorus (d.disp q.1 (HSFormal.Cubical.BasedComplex.liftVec 16 q.2))

theorem hatT_eq (a : ℤ_[p]) (x : Fin n → AddCircle (16 : ℝ)) : d.hatT a x = x + d.hatDisp (a, x) :=
  rfl

section Equi

variable [ContinuousVAdd ℤ_[p] M]

theorem continuousAt_disp {a : ℤ_[p]} (ha : a ∈ d.H) {v : EuclideanSpace ℝ (Fin n)}
    (h2 : ‖v‖ < 2) : ContinuousAt (fun q : ℤ_[p] × EuclideanSpace ℝ (Fin n) ↦ d.disp q.1 q.2)
      (a, v) := by
  have hvt : v ∈ d.φ.target := d.mem_target_of_norm_lt h2.le (by norm_num)
  have h₀ : ContinuousAt (fun q : ℤ_[p] × EuclideanSpace ℝ (Fin n) ↦ d.φ.symm q.2) (a, v) :=
    ContinuousAt.comp (g := d.φ.symm) (f := Prod.snd) (d.φ.continuousAt_symm hvt)
      continuousAt_snd
  have h₁ : ContinuousAt (fun q : ℤ_[p] × EuclideanSpace ℝ (Fin n) ↦
      q.1 +ᵥ d.φ.symm q.2) (a, v) := continuousAt_fst.vadd h₀
  have h₂ : ContinuousAt (fun q : ℤ_[p] × EuclideanSpace ℝ (Fin n) ↦
      d.φ (q.1 +ᵥ d.φ.symm q.2)) (a, v) :=
    ContinuousAt.comp (g := d.φ) (f := fun q : ℤ_[p] × EuclideanSpace ℝ (Fin n) ↦
      q.1 +ᵥ d.φ.symm q.2) (d.φ.continuousAt (d.vadd_symm_mem_source ha h2.le)) h₁
  have hF : ContinuousAt (fun q : ℤ_[p] × EuclideanSpace ℝ (Fin n) ↦
      cutoff ‖q.2‖ • (d.φ (q.1 +ᵥ d.φ.symm q.2) - q.2)) (a, v) :=
    ((continuous_cutoff.comp (continuous_norm.comp continuous_snd)).continuousAt).smul
      (h₂.sub continuousAt_snd)
  refine hF.congr ?_
  filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually
    (gt_mem_nhds (b := ‖(a, v).2‖) h2)] with q hq
  simp only [Function.comp_apply] at hq
  simp [disp, hq, chartAct]

theorem continuousAt_hatDisp {a : ℤ_[p]} (ha : a ∈ d.H) (x : Fin n → AddCircle (16 : ℝ)) :
    ContinuousAt d.hatDisp (a, x) := by
  have hN := (continuous_norm_liftVec (n := n)).comp continuous_snd
    (X := ℤ_[p] × (Fin n → AddCircle (16 : ℝ)))
  rcases lt_or_ge (3 / 2) ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ with h | h
  · have hev : ∀ᶠ q in 𝓝 (a, x), d.hatDisp q = 0 := by
      filter_upwards [hN.continuousAt.eventually (lt_mem_nhds h)] with q hq
      simp [hatDisp, d.disp_of_ge (a := q.1) hq.le, toTorus_zero]
    exact continuousAt_const.congr (hev.mono fun q hq ↦ hq.symm)
  · have h2 : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ < 2 := by linarith
    have hlift : ContinuousAt (fun q : ℤ_[p] × (Fin n → AddCircle (16 : ℝ)) ↦
        (q.1, HSFormal.Cubical.BasedComplex.liftVec 16 q.2)) (a, x) :=
      continuousAt_fst.prodMk ((continuousAt_liftVec (by linarith)).comp continuousAt_snd)
    exact continuous_toTorus.continuousAt.comp
      (ContinuousAt.comp (f := fun q : ℤ_[p] × (Fin n → AddCircle (16 : ℝ)) ↦
        (q.1, HSFormal.Cubical.BasedComplex.liftVec 16 q.2)) (g := fun q ↦ d.disp q.1 q.2) (d.continuousAt_disp ha h2) hlift)

theorem uniformContinuousOn_hatDisp :
    UniformContinuousOn d.hatDisp ((d.H : Set ℤ_[p]) ×ˢ univ) :=
  ((padicPowerSubgroup_isClosed _).isCompact.prod isCompact_univ).uniformContinuousOn_of_continuous
    fun q hq ↦ (d.continuousAt_hatDisp hq.1 q.2).continuousWithinAt

theorem dist_torus_le (x y : Fin n → AddCircle (16 : ℝ)) : dist x y ≤ 8 :=
  (dist_pi_le_iff (by norm_num)).mpr fun k ↦ by
    rw [dist_eq_norm]
    exact (AddCircle.norm_le_half_period 16 (by norm_num)).trans (by norm_num)

def hatModulus (δ : ℝ) : ℝ :=
  sSup ((fun q : ℤ_[p] × (Fin n → AddCircle (16 : ℝ)) × (Fin n → AddCircle (16 : ℝ)) ↦
    dist (d.hatT q.1 q.2.1) (d.hatT q.1 q.2.2)) '' {q | q.1 ∈ d.H ∧ dist q.2.1 q.2.2 ≤ δ})

theorem bddAbove_hatModulus (δ : ℝ) :
    BddAbove ((fun q : ℤ_[p] × (Fin n → AddCircle (16 : ℝ)) × (Fin n → AddCircle (16 : ℝ)) ↦
      dist (d.hatT q.1 q.2.1) (d.hatT q.1 q.2.2)) '' {q | q.1 ∈ d.H ∧ dist q.2.1 q.2.2 ≤ δ}) :=
  ⟨8, by rintro _ ⟨q, -, rfl⟩; exact dist_torus_le _ _⟩

theorem dist_hatT_le_hatModulus {a : ℤ_[p]} (ha : a ∈ d.H) {x y : Fin n → AddCircle (16 : ℝ)}
    {δ : ℝ} (h : dist x y ≤ δ) : dist (d.hatT a x) (d.hatT a y) ≤ d.hatModulus δ :=
  le_csSup (d.bddAbove_hatModulus δ) ⟨(a, x, y), ⟨ha, h⟩, rfl⟩

theorem hatModulus_nonneg {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ d.hatModulus δ :=
  dist_nonneg.trans (d.dist_hatT_le_hatModulus (zero_mem d.H) (x := 0) (y := 0)
    (by rwa [dist_self]))

theorem hatModulus_mono {δ δ' : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ δ') : d.hatModulus δ ≤ d.hatModulus δ' :=
  csSup_le_csSup (d.bddAbove_hatModulus δ') ⟨_, ⟨(0, 0, 0), ⟨zero_mem _, by simpa using hδ⟩, rfl⟩⟩
    (image_mono fun _ hq ↦ ⟨hq.1, hq.2.trans h⟩)

theorem hatModulus_le_eight (δ : ℝ) (hδ : 0 ≤ δ) : d.hatModulus δ ≤ 8 :=
  csSup_le ⟨_, ⟨(0, 0, 0), ⟨zero_mem _, by simpa using hδ⟩, rfl⟩⟩ (by
    rintro _ ⟨q, -, rfl⟩; exact dist_torus_le _ _)

theorem exists_hatModulus_le {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, d.hatModulus δ ≤ ε := by
  obtain ⟨δ₁, hδ₁, h⟩ := Metric.uniformContinuousOn_iff.mp d.uniformContinuousOn_hatDisp (ε / 2)
    (half_pos hε)
  refine ⟨min (δ₁ / 2) (ε / 2), lt_min (half_pos hδ₁) (half_pos hε), ?_⟩
  refine csSup_le ⟨_, ⟨(0, 0, 0), ⟨zero_mem _, by
    simp only [dist_self]; exact (lt_min (half_pos hδ₁) (half_pos hε)).le⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨a, x, y⟩, ⟨ha, hxy⟩, rfl⟩
  simp only at ha hxy ⊢
  have hlt : dist (a, x) (a, y) < δ₁ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    linarith [min_le_left (δ₁ / 2) (ε / 2)]
  have h₁ := (h (a, x) ⟨ha, trivial⟩ (a, y) ⟨ha, trivial⟩ hlt).le
  rw [d.hatT_eq, d.hatT_eq]
  refine (dist_add_add_le _ _ _ _).trans ?_
  linarith [min_le_right (δ₁ / 2) (ε / 2)]

theorem tendsto_hatModulus {δ : ℕ → ℝ} (h0 : ∀ i, 0 ≤ δ i) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun i ↦ d.hatModulus (δ i)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨δ₀, hδ₀, hle⟩ := d.exists_hatModulus_le (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ δ₀ hδ₀
  refine ⟨N, fun i hi ↦ ?_⟩
  have h₁ : δ i ≤ δ₀ := by
    have := hN i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 i)] at this
    exact this.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (d.hatModulus_nonneg (h0 i))]
  linarith [d.hatModulus_mono (h0 i) h₁]

end Equi

theorem toTorus_add (v w : EuclideanSpace ℝ (Fin n)) : toTorus (v + w) = toTorus v + toTorus w := by
  funext k; simp [toTorus]

theorem dist_toTorus_le (v w : EuclideanSpace ℝ (Fin n)) :
    dist (toTorus w) (toTorus v) ≤ ‖w - v‖ := by
  have : toTorus w = toTorus v + toTorus (w - v) := by rw [← toTorus_add, add_sub_cancel]
  rw [this]; exact dist_add_toTorus_le _ _

theorem norm_chartAct_le {a : ℤ_[p]} (ha : a ∈ d.H) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 2) :
    ‖d.chartAct a v‖ ≤ ‖v‖ + d.D := by
  have := norm_le_insert' (d.chartAct a v) v
  linarith [d.norm_chartAct_sub_le ha hv, norm_sub_norm_le (d.chartAct a v) v]

theorem hatT_toTorus_of_le_one {a : ℤ_[p]} (ha : a ∈ d.H) {w : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w‖ ≤ 1) : d.hatT a (toTorus w) = toTorus (d.chartAct a w) := by
  rw [d.hatT_of_le_one ha (by rwa [liftVec_toTorus (by linarith)]),
    liftVec_toTorus (by linarith)]

theorem hatT_hatT_of_le {a b c k : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hk : k ∈ d.H)
    (habc : a + b = c + k) {x : Fin n → AddCircle (16 : ℝ)} (hx : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ ≤ 1 / 2) :
    d.hatT a (d.hatT b x) = d.hatT c (toTorus (d.chartAct k (HSFormal.Cubical.BasedComplex.liftVec 16 x))) := by
  have hD := d.D_lt
  have hD0 := d.D_nonneg
  have hv2 : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ ≤ 2 := by linarith
  have hb1 : ‖d.chartAct b (HSFormal.Cubical.BasedComplex.liftVec 16 x)‖ ≤ 1 := by linarith [d.norm_chartAct_le hb hv2]
  have hk1 : ‖d.chartAct k (HSFormal.Cubical.BasedComplex.liftVec 16 x)‖ ≤ 1 := by linarith [d.norm_chartAct_le hk hv2]
  have hc : c ∈ d.H := by
    have : c = a + b - k := by rw [habc]; abel
    rw [this]; exact d.H.sub_mem (d.H.add_mem ha hb) hk
  rw [d.hatT_of_le_one hb (by linarith), d.hatT_toTorus_of_le_one ha hb1,
    d.hatT_toTorus_of_le_one hc hk1, d.chartAct_chartAct hb hv2, d.chartAct_chartAct hk hv2, habc]

theorem dist_toTorus_chartAct_le (k : ℤ_[p]) (x : Fin n → AddCircle (16 : ℝ)) :
    dist (toTorus (d.chartAct k (HSFormal.Cubical.BasedComplex.liftVec 16 x))) x ≤ ‖d.chartAct k (HSFormal.Cubical.BasedComplex.liftVec 16 x) - HSFormal.Cubical.BasedComplex.liftVec 16 x‖ := by
  have := dist_toTorus_le (HSFormal.Cubical.BasedComplex.liftVec 16 x) (d.chartAct k (HSFormal.Cubical.BasedComplex.liftVec 16 x))
  rwa [toTorus_liftVec] at this

theorem symm_mem_Q {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ 2) : d.φ.symm v ∈ d.Q :=
  ⟨(0, d.φ.symm v), ⟨zero_mem _, d.symm_mem_source hv, by
    simp only [mem_preimage, mem_closedBall, dist_zero_right]; rwa [d.apply_symm hv]⟩,
    zero_vadd _ _⟩

theorem eventually_cocycle_chartAct_lt [ContinuousVAdd ℤ_[p] M] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ g h : d.G i, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 2 →
      ‖d.chartAct (d.cocycle i g h).val v - v‖ < ε := by
  filter_upwards [d.eventually_cocycle_displacement_lt hε] with i hi g h v hv
  have := (hi g h (d.φ.symm v) (d.symm_mem_Q hv)).2
  rwa [HSFormal.PadicTail.smul_def, d.apply_symm hv] at this

theorem abs_liftHalf_sub_le {a b : AddCircle (16 : ℝ)} (hb : |HSFormal.Cubical.BasedComplex.liftHalf 16 b| ≤ 6)
    (h : dist a b ≤ 1) : |HSFormal.Cubical.BasedComplex.liftHalf 16 a - HSFormal.Cubical.BasedComplex.liftHalf 16 b| ≤ dist a b := by
  have ha : |HSFormal.Cubical.BasedComplex.liftHalf 16 a| ≤ 8 := by
    rw [abs_liftHalf]; exact (AddCircle.norm_le_half_period 16 (by norm_num)).trans (by norm_num)
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hnorm : ‖((HSFormal.Cubical.BasedComplex.liftHalf 16 a - HSFormal.Cubical.BasedComplex.liftHalf 16 b : ℝ) : AddCircle (16 : ℝ))‖ = dist a b := by
    rw [AddCircle.coe_sub, coe_liftHalf, coe_liftHalf, dist_eq_norm]
  have ht : -14 ≤ HSFormal.Cubical.BasedComplex.liftHalf 16 a - HSFormal.Cubical.BasedComplex.liftHalf 16 b ∧ HSFormal.Cubical.BasedComplex.liftHalf 16 a - HSFormal.Cubical.BasedComplex.liftHalf 16 b ≤ 14 :=
    ⟨by linarith, by linarith⟩
  generalize HSFormal.Cubical.BasedComplex.liftHalf 16 a - HSFormal.Cubical.BasedComplex.liftHalf 16 b = t at hnorm ht ⊢
  have hcoe : ∀ u : ℝ, |u| ≤ 8 → ‖((u : ℝ) : AddCircle (16 : ℝ))‖ = |u| := fun u hu ↦
    (AddCircle.norm_coe_eq_abs_iff 16 (by norm_num)).mpr (by norm_num; linarith)
  rcases le_or_gt |t| 8 with h8 | h8
  · rw [← hnorm, hcoe t h8]
  · exfalso
    rcases lt_abs.mp h8 with h₁ | h₁
    · have e := AddCircle.coe_add_period (16 : ℝ) (t - 16)
      rw [sub_add_cancel] at e
      rw [e, hcoe _ (by rw [abs_le]; constructor <;> linarith),
        abs_of_neg (by linarith)] at hnorm
      linarith
    · have e := AddCircle.coe_add_period (16 : ℝ) t
      rw [← e, hcoe _ (by rw [abs_le]; constructor <;> linarith),
        abs_of_pos (by linarith)] at hnorm
      linarith

theorem norm_liftVec_sub_le {x y : Fin n → AddCircle (16 : ℝ)} (hy : ‖HSFormal.Cubical.BasedComplex.liftVec 16 y‖ ≤ 6)
    (h : dist x y ≤ 1) : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x - HSFormal.Cubical.BasedComplex.liftVec 16 y‖ ≤ √n * dist x y := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq dist_nonneg, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ k, ‖(HSFormal.Cubical.BasedComplex.liftVec 16 x - HSFormal.Cubical.BasedComplex.liftVec 16 y) k‖ ^ 2 ≤ ∑ _k : Fin n, dist x y ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Real.norm_eq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have hk := dist_le_pi_dist x y k
        exact (abs_liftHalf_sub_le ((abs_coord_le_norm (HSFormal.Cubical.BasedComplex.liftVec 16 y) k).trans hy)
          (hk.trans h)).trans hk
    _ = n * dist x y ^ 2 := by simp

def rhoChart (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Fin d.m) := d.ρtilde (d.φ.symm v)

theorem rhoChart_chartAct {a : ℤ_[p]} (ha : a ∈ d.H) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ ≤ 2) : d.rhoChart (d.chartAct a v) = (HSFormal.padicChar p d.j a : ℂ) • d.rhoChart v := by
  rw [rhoChart, d.symm_chartAct ha hv, d.ρtilde_vadd a ha]; rfl

end HSFormal.FixedData
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.ChainModelCore
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Filter Metric Topology Set Matrix
open HSFormal.Cubical HSFormal.Cubical.BasedComplex
open scoped Kronecker

namespace HSFormal.FixedData

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  (d : HSFormal.FixedData p n M)

def gu (m : ℕ) (x : ℝ) : ℕ := ⌈x / HSFormal.Cubical.BasedComplex.mesh 16 m⌉₊

theorem mesh_nonneg (m : ℕ) : 0 ≤ HSFormal.Cubical.BasedComplex.mesh 16 m := div_nonneg (by norm_num) (Nat.cast_nonneg _)

theorem le_gu_mul (m : ℕ) [NeZero m] (x : ℝ) : x ≤ gu m x * HSFormal.Cubical.BasedComplex.mesh 16 m := by
  have := Nat.le_ceil (x / HSFormal.Cubical.BasedComplex.mesh 16 m)
  rwa [div_le_iff₀ (mesh_pos 16 m)] at this

theorem gu_mul_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : (gu m x : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤ x + HSFormal.Cubical.BasedComplex.mesh 16 m := by
  rcases (mesh_nonneg m).eq_or_lt with h | h
  · rw [← h]; simp [hx]
  · have := (Nat.ceil_lt_add_one (div_nonneg hx h.le)).le
    rw [gu]
    calc (⌈x / HSFormal.Cubical.BasedComplex.mesh 16 m⌉₊ : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤ (x / HSFormal.Cubical.BasedComplex.mesh 16 m + 1) * HSFormal.Cubical.BasedComplex.mesh 16 m :=
          mul_le_mul_of_nonneg_right this h.le
      _ = x + HSFormal.Cubical.BasedComplex.mesh 16 m := by field_simp

theorem gu_mono (m : ℕ) {x y : ℝ} (h : x ≤ y) : gu m x ≤ gu m y :=
  Nat.ceil_mono (div_le_div_of_nonneg_right h (mesh_nonneg m))

theorem lt_of_mul_mesh_lt {m N : ℕ} [NeZero m] (h : (N : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m < 16) : N < m := by
  have : (N : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m < m * HSFormal.Cubical.BasedComplex.mesh 16 m := by rwa [mul_comm (m : ℝ), mesh_mul]
  exact_mod_cast lt_of_mul_lt_mul_right this (mesh_nonneg m)

section Radii

variable [ContinuousVAdd ℤ_[p] M] (m : ℕ)

def sA : ℕ := gu m (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2)) + 1

def RA : ℕ := 2 + n * d.sA m + 1

def RQ : ℕ := gu m 2

def SB : ℕ := d.RA m + gu m (d.hatModulus (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m)) + 1

def sB : ℕ := gu m (2 * d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) + d.hatModulus (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2))) + 2

def TB : ℕ := gu m (3 * d.D) + d.SB m + n * d.sB m + 1

def SU : ℕ := 2 * d.RA m + gu m (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2)) + 2

def TU : ℕ := d.SU m + 2 * n

structure Good : Prop where
  hA : 2 * (2 + n * d.sA m) + 1 < m
  hQ : 3 / 2 + d.D + (d.RA m + 2) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤ 2
  hQm : 2 * RQ m + 1 < m
  hB : 2 * d.TB m + 1 < m
  hU : 2 * d.TU m + 1 < m
  hη : HSFormal.Cubical.BasedComplex.mesh 16 m ≤ 1 / 4

end Radii

section Eventually

variable [ContinuousVAdd ℤ_[p] M]

theorem tendsto_mesh_atTop : Tendsto (fun m : ℕ ↦ HSFormal.Cubical.BasedComplex.mesh 16 m) atTop (𝓝 0) :=
  tendsto_mesh 16 tendsto_id

theorem hatModulus_nonneg' (m : ℕ) : 0 ≤ d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) :=
  d.hatModulus_nonneg (by linarith [mesh_nonneg m])

theorem tendsto_ω₁ : Tendsto (fun m : ℕ ↦ d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2)) atTop (𝓝 0) :=
  d.tendsto_hatModulus (fun m ↦ by linarith [mesh_nonneg m]) (by
    simpa using tendsto_mesh_atTop.div_const 2)

theorem sA_mul_le (m : ℕ) :
    (d.sA m : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤ d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) + 2 * HSFormal.Cubical.BasedComplex.mesh 16 m := by
  have := gu_mul_le m (d.hatModulus_nonneg' m)
  rw [sA]; push_cast; linarith

theorem RA_mul_le (m : ℕ) :
    (d.RA m : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤ 3 * HSFormal.Cubical.BasedComplex.mesh 16 m + n * (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) + 2 * HSFormal.Cubical.BasedComplex.mesh 16 m) := by
  have := d.sA_mul_le m
  rw [RA]; push_cast
  nlinarith [mesh_nonneg m, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem tendsto_RA : Tendsto (fun m : ℕ ↦ 3 * HSFormal.Cubical.BasedComplex.mesh 16 m + n * (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) +
    2 * HSFormal.Cubical.BasedComplex.mesh 16 m)) atTop (𝓝 0) := by
  have h := ((tendsto_mesh_atTop.const_mul 3).add (((d.tendsto_ω₁).add
    (tendsto_mesh_atTop.const_mul 2)).const_mul (n : ℝ)))
  simpa using h

theorem RA_mul_nonneg (m : ℕ) : 0 ≤ (d.RA m : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m :=
  mul_nonneg (Nat.cast_nonneg _) (mesh_nonneg m)

theorem tendsto_RA_mul : Tendsto (fun m : ℕ ↦ (d.RA m : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d.tendsto_RA d.RA_mul_nonneg
    d.RA_mul_le

theorem SB_mul_le (m : ℕ) : (d.SB m : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤
    d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m + d.hatModulus (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m) + 2 * HSFormal.Cubical.BasedComplex.mesh 16 m := by
  have := gu_mul_le m (d.hatModulus_nonneg (d.RA_mul_nonneg m))
  rw [SB]; push_cast; linarith

theorem sB_mul_le (m : ℕ) : (d.sB m : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤
    2 * d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) + d.hatModulus (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2)) +
      3 * HSFormal.Cubical.BasedComplex.mesh 16 m := by
  have := gu_mul_le m (x := 2 * d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) +
    d.hatModulus (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2))) (by
      have := d.hatModulus_nonneg (d.hatModulus_nonneg' m)
      linarith [d.hatModulus_nonneg' m])
  rw [sB]; push_cast; linarith

theorem tendsto_SB : Tendsto (fun m : ℕ ↦ d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m + d.hatModulus (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m) +
    2 * HSFormal.Cubical.BasedComplex.mesh 16 m) atTop (𝓝 0) := by
  simpa using (d.tendsto_RA_mul.add (d.tendsto_hatModulus d.RA_mul_nonneg d.tendsto_RA_mul)).add
    (tendsto_mesh_atTop.const_mul 2)

theorem tendsto_sB : Tendsto (fun m : ℕ ↦ 2 * d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) +
    d.hatModulus (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2)) + 3 * HSFormal.Cubical.BasedComplex.mesh 16 m) atTop (𝓝 0) := by
  simpa using ((d.tendsto_ω₁.const_mul 2).add (d.tendsto_hatModulus d.hatModulus_nonneg'
    d.tendsto_ω₁)).add (tendsto_mesh_atTop.const_mul 3)

theorem SU_mul_le (m : ℕ) : (d.SU m : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤
    2 * (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m) + d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) + 3 * HSFormal.Cubical.BasedComplex.mesh 16 m := by
  have := gu_mul_le m (d.hatModulus_nonneg' m)
  rw [SU]; push_cast; linarith

def TBbound (m : ℕ) : ℝ :=
  3 * d.D + HSFormal.Cubical.BasedComplex.mesh 16 m + (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m + d.hatModulus (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m) + 2 * HSFormal.Cubical.BasedComplex.mesh 16 m)
    + n * (2 * d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) + d.hatModulus (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2)) +
      3 * HSFormal.Cubical.BasedComplex.mesh 16 m) + HSFormal.Cubical.BasedComplex.mesh 16 m

theorem TB_mul_le (m : ℕ) : (d.TB m : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤ d.TBbound m := by
  have h₁ := gu_mul_le m (x := 3 * d.D) (by linarith [d.D_nonneg])
  have h₂ := d.SB_mul_le m
  have h₃ := d.sB_mul_le m
  rw [TB, TBbound]; push_cast
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem tendsto_TBbound : Tendsto d.TBbound atTop (𝓝 (3 * d.D)) := by
  have := ((((tendsto_const_nhds (x := 3 * d.D)).add tendsto_mesh_atTop).add d.tendsto_SB).add
    (d.tendsto_sB.const_mul (n : ℝ))).add tendsto_mesh_atTop
  simp only [mul_zero, add_zero] at this
  exact this

def TUbound (m : ℕ) : ℝ :=
  2 * (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m) + d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) + 3 * HSFormal.Cubical.BasedComplex.mesh 16 m + 2 * n * HSFormal.Cubical.BasedComplex.mesh 16 m

theorem TU_mul_le (m : ℕ) : (d.TU m : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤ d.TUbound m := by
  have := d.SU_mul_le m
  rw [TU, TUbound]; push_cast; nlinarith

theorem tendsto_TUbound : Tendsto d.TUbound atTop (𝓝 0) := by
  have := (((d.tendsto_RA_mul.const_mul 2).add d.tendsto_ω₁).add
    (tendsto_mesh_atTop.const_mul 3)).add (tendsto_mesh_atTop.const_mul (2 * (n : ℝ)))
  simp only [mul_zero, add_zero] at this
  exact this

theorem eventually_lt_of_mul {N : ℕ → ℕ} {B : ℕ → ℝ} {c : ℝ} (hc : c < 16)
    (hB : Tendsto B atTop (𝓝 c)) (hN : ∀ m, (N m : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤ B m) :
    ∀ᶠ m in atTop, N m < m := by
  filter_upwards [hB.eventually (gt_mem_nhds hc), eventually_gt_atTop 0] with m hm hm0
  haveI : NeZero m := ⟨hm0.ne'⟩
  exact lt_of_mul_mesh_lt ((hN m).trans_lt hm)

theorem eventually_good : ∀ᶠ m in atTop, d.Good m := by
  have hD := d.D_lt
  have hD0 := d.D_nonneg
  have hA : ∀ᶠ m in atTop, 2 * (2 + n * d.sA m) + 1 < m := by
    refine eventually_lt_of_mul (c := 0) (by norm_num)
      (B := fun m ↦ 5 * HSFormal.Cubical.BasedComplex.mesh 16 m + 2 * n * (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) + 2 * HSFormal.Cubical.BasedComplex.mesh 16 m)) ?_
      fun m ↦ ?_
    · simpa using (tendsto_mesh_atTop.const_mul 5).add
        ((d.tendsto_ω₁.add (tendsto_mesh_atTop.const_mul 2)).const_mul (2 * (n : ℝ)))
    · have := d.sA_mul_le m
      push_cast
      nlinarith [mesh_nonneg m, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hQ : ∀ᶠ m in atTop, 3 / 2 + d.D + (d.RA m + 2) * HSFormal.Cubical.BasedComplex.mesh 16 m ≤ 2 := by
    have : Tendsto (fun m : ℕ ↦ (d.RA m : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m + 2 * HSFormal.Cubical.BasedComplex.mesh 16 m) atTop (𝓝 0) := by
      simpa using d.tendsto_RA_mul.add (tendsto_mesh_atTop.const_mul 2)
    filter_upwards [this.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 - d.D by linarith))]
      with m hm
    nlinarith
  have hQm : ∀ᶠ m in atTop, 2 * RQ m + 1 < m := by
    refine eventually_lt_of_mul (c := 4) (by norm_num) (B := fun m ↦ 4 + 3 * HSFormal.Cubical.BasedComplex.mesh 16 m) ?_
      fun m ↦ ?_
    · simpa using (tendsto_mesh_atTop.const_mul 3).const_add 4
    · have := gu_mul_le m (x := 2) (by norm_num)
      rw [RQ]; push_cast; nlinarith
  have hB : ∀ᶠ m in atTop, 2 * d.TB m + 1 < m := by
    refine eventually_lt_of_mul (c := 6 * d.D) (by linarith)
      (B := fun m ↦ 2 * d.TBbound m + HSFormal.Cubical.BasedComplex.mesh 16 m) ?_ fun m ↦ ?_
    · simpa [show 2 * (3 * d.D) = 6 * d.D by ring] using
        (d.tendsto_TBbound.const_mul 2).add tendsto_mesh_atTop
    · have := d.TB_mul_le m; push_cast; nlinarith
  have hU : ∀ᶠ m in atTop, 2 * d.TU m + 1 < m := by
    refine eventually_lt_of_mul (c := 0) (by norm_num)
      (B := fun m ↦ 2 * d.TUbound m + HSFormal.Cubical.BasedComplex.mesh 16 m) ?_ fun m ↦ ?_
    · simpa using (d.tendsto_TUbound.const_mul 2).add tendsto_mesh_atTop
    · have := d.TU_mul_le m; push_cast; nlinarith
  have hη : ∀ᶠ m in atTop, HSFormal.Cubical.BasedComplex.mesh 16 m ≤ 1 / 4 :=
    tendsto_mesh_atTop.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hA, hQ, hQm, hB, hU, hη] with m h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

end Eventually

theorem sum_aug_mul {C D E : Cubical.BasedComplex} (u : Matrix E.X D.X ℚ) (v : Matrix D.X C.X ℚ)
    (w : D.X → ℚ) (hu : ∀ κ, ∑ ρ, E.aug ρ * u ρ κ = w κ) (σ : C.X) :
    ∑ ρ, E.aug ρ * (u * v) ρ σ = ∑ κ, w κ * v κ σ := by
  simp only [mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [← hu κ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

section Torus

variable [ContinuousVAdd ℤ_[p] M] {m : ℕ} [NeZero m] (hG : d.Good m)

def approxParams {a : ℤ_[p]} (ha : a ∈ d.H) : ApproxParams 16 m n (d.hatT a) where
  R₀ := 2
  s := d.sA m
  two_le := le_rfl
  hs x y hxy := by
    have h₁ := d.dist_hatT_le_hatModulus ha hxy
    have h₂ := le_gu_mul m (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2))
    rw [sA]; push_cast; linarith
  hm := hG.hA

def aT {a : ℤ_[p]} (ha : a ∈ d.H) : HSFormal.Cubical.BasedComplex.Hom (HSFormal.Cubical.BasedComplex.torus m n) (HSFormal.Cubical.BasedComplex.torus m n) := (d.approxParams hG ha).hom

theorem aT_dist {a : ℤ_[p]} (ha : a ∈ d.H) {ρ σ : (HSFormal.Cubical.BasedComplex.torus m n).X} (h : (d.aT hG ha).f ρ σ ≠ 0) :
    dist (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) (d.hatT a (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ)) ≤ d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m := by
  have := (d.approxParams hG ha).hom_dist h
  simpa [approxParams, RA] using this

theorem aT_zero (h0 : (0 : ℤ_[p]) ∈ d.H) : d.aT hG h0 = Hom.id (HSFormal.Cubical.BasedComplex.torus m n) :=
  (d.approxParams hG h0).hom_eq_id (d.hatT_zero)

theorem aT_aug {a : ℤ_[p]} (ha : a ∈ d.H) (σ : (HSFormal.Cubical.BasedComplex.torus m n).X) :
    ∑ ρ, (HSFormal.Cubical.BasedComplex.torus m n).aug ρ * (d.aT hG ha).f ρ σ = (HSFormal.Cubical.BasedComplex.torus m n).aug σ :=
  (d.approxParams hG ha).hom_aug σ

theorem norm_coord_le_of_norm_liftVec_le {x : Fin n → AddCircle (16 : ℝ)} {r : ℝ}
    (hx : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ ≤ r) (k : Fin n) : dist (x k) 0 ≤ r := by
  rw [dist_zero_right, ← abs_liftHalf]
  exact (abs_coord_le_norm (HSFormal.Cubical.BasedComplex.liftVec 16 x) k).trans hx

theorem aT_z {a : ℤ_[p]} (ha : a ∈ d.H) : (d.aT hG ha).f *ᵥ HSFormal.Cubical.BasedComplex.torus.z m n = HSFormal.Cubical.BasedComplex.torus.z m n := by
  have hη := mesh_pos 16 m
  have hQ := hG.hQ
  have hη4 := hG.hη
  have h2 : (2 : ℝ) ≤ RQ m * HSFormal.Cubical.BasedComplex.mesh 16 m := le_gu_mul m 2
  refine (d.approxParams hG ha).hom_mulVec_cycle (HSFormal.Cubical.BasedComplex.torus.isCycle_z m n)
    (HSFormal.Cubical.BasedComplex.torus.ballBoxContraction 16 m n 0 (fun _ ↦ RQ m) fun _ ↦ hG.hQm) fun σ hσ ↦ ?_
  obtain ⟨x, hx, hne⟩ : ∃ x ∈ (HSFormal.Cubical.BasedComplex.torus.geometry 16 m n).carrier σ, d.hatT a x ≠ x := by
    by_contra h; push_neg at h; exact hσ h
  have hx32 : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ < 3 / 2 := by
    by_contra h; exact hne (d.hatT_of_ge (not_lt.mp h))
  have hcx := HSFormal.Cubical.BasedComplex.torus.dist_center_le_of_mem 16 m n hx
  have hσk : ∀ k, dist (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ k) 0 ≤ HSFormal.Cubical.BasedComplex.mesh 16 m / 2 + 3 / 2 := fun k ↦ by
    have := norm_coord_le_of_norm_liftVec_le hx32.le k
    have := dist_le_pi_dist x (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k
    linarith [dist_triangle (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ k) (x k) 0, dist_comm (x k)
      (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ k)]
  refine ⟨HSFormal.Cubical.BasedComplex.torus.ballBox_of_dist (fun _ ↦ hG.hQm) fun k ↦ ?_, fun ρ hρ ↦
    HSFormal.Cubical.BasedComplex.torus.ballBox_of_dist (fun _ ↦ hG.hQm) fun k ↦ ?_⟩
  · simp only [Pi.zero_apply] at hσk ⊢
    linarith [hσk k]
  · have h₁ := dist_le_pi_dist _ _ k |>.trans (d.aT_dist hG ha hρ)
    have h₂ := dist_le_pi_dist _ _ k |>.trans (d.dist_hatT_le ha (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ))
    simp only [Pi.zero_apply] at hσk ⊢
    linarith [hσk k, dist_triangle (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ k)
      (d.hatT a (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k) 0, dist_triangle (d.hatT a (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k)
      (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ k) 0]

def psi (a b c : ℤ_[p]) (x : Fin n → AddCircle (16 : ℝ)) (k : Fin n) : ℝ :=
  dist (d.hatT a (d.hatT b x) k) (d.hatT c x k)

theorem psi_nonneg (a b c : ℤ_[p]) (x : Fin n → AddCircle (16 : ℝ)) (k : Fin n) :
    0 ≤ d.psi a b c x k := dist_nonneg

theorem dist_hatT_hatT_le {a b c : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H)
    (x : Fin n → AddCircle (16 : ℝ)) : dist (d.hatT a (d.hatT b x)) (d.hatT c x) ≤ 3 * d.D := by
  have := dist_triangle4 (d.hatT a (d.hatT b x)) (d.hatT b x) x (d.hatT c x)
  linarith [d.dist_hatT_le ha (d.hatT b x), d.dist_hatT_le hb x, d.dist_hatT_le hc x,
    dist_comm x (d.hatT c x)]

theorem psi_le {a b c : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H)
    (x : Fin n → AddCircle (16 : ℝ)) (k : Fin n) : d.psi a b c x k ≤ 3 * d.D :=
  (dist_le_pi_dist _ _ k).trans (d.dist_hatT_hatT_le ha hb hc x)

def rB (a b c : ℤ_[p]) (σ : (HSFormal.Cubical.BasedComplex.torus m n).X) : Fin n → ℕ :=
  fun k ↦ gu m (d.psi a b c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k) + d.SB m + (HSFormal.Cubical.BasedComplex.torus m n).deg σ * d.sB m

include hG in
theorem rB_lt {a b c : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H) (σ : (HSFormal.Cubical.BasedComplex.torus m n).X)
    (k : Fin n) : 2 * d.rB a b c σ k + 1 < m := by
  have h₁ := gu_mono m (d.psi_le ha hb hc (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k)
  have h₂ : (HSFormal.Cubical.BasedComplex.torus m n).deg σ * d.sB m ≤ n * d.sB m := Nat.mul_le_mul_right _ (HSFormal.Cubical.BasedComplex.torus.dimLE m n σ)
  have := hG.hB
  simp only [rB, TB] at *
  omega

theorem rB_nest {a b c : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H)
    {τ σ : (HSFormal.Cubical.BasedComplex.torus m n).X} (h : (HSFormal.Cubical.BasedComplex.torus m n).d τ σ ≠ 0) (k : Fin n) :
    d.rB a b c τ k ≤ d.rB a b c σ k ∧
      dist (d.hatT c (HSFormal.Cubical.BasedComplex.torus.center 16 m n τ) k) (d.hatT c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k) +
        d.rB a b c τ k * HSFormal.Cubical.BasedComplex.mesh 16 m + HSFormal.Cubical.BasedComplex.mesh 16 m ≤ d.rB a b c σ k * HSFormal.Cubical.BasedComplex.mesh 16 m := by
  have hη := mesh_pos 16 m
  have hdeg := (HSFormal.Cubical.BasedComplex.torus m n).d_deg τ σ h
  set x := HSFormal.Cubical.BasedComplex.torus.center 16 m n τ
  set y := HSFormal.Cubical.BasedComplex.torus.center 16 m n σ
  have hxy : dist x y ≤ HSFormal.Cubical.BasedComplex.mesh 16 m / 2 := HSFormal.Cubical.BasedComplex.torus.dist_center_le_of_d h
  set ω₁ := d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2)
  have hb₁ : dist (d.hatT b x) (d.hatT b y) ≤ ω₁ := d.dist_hatT_le_hatModulus hb hxy
  have hc₁ : dist (d.hatT c x) (d.hatT c y) ≤ ω₁ := d.dist_hatT_le_hatModulus hc hxy
  have ha₂ : dist (d.hatT a (d.hatT b x)) (d.hatT a (d.hatT b y)) ≤ d.hatModulus ω₁ :=
    d.dist_hatT_le_hatModulus ha hb₁
  have hψ : d.psi a b c x k ≤ d.psi a b c y k + d.hatModulus ω₁ + ω₁ := by
    have e₁ := dist_le_pi_dist _ _ k |>.trans ha₂
    have e₂ := dist_le_pi_dist _ _ k |>.trans hc₁
    have := dist_triangle4 (d.hatT a (d.hatT b x) k) (d.hatT a (d.hatT b y) k) (d.hatT c y k)
      (d.hatT c x k)
    simp only [psi]
    linarith [dist_comm (d.hatT c y k) (d.hatT c x k)]
  have hsB : 2 * ω₁ + d.hatModulus ω₁ + 2 * HSFormal.Cubical.BasedComplex.mesh 16 m ≤ d.sB m * HSFormal.Cubical.BasedComplex.mesh 16 m := by
    have := le_gu_mul m (2 * ω₁ + d.hatModulus ω₁)
    rw [sB]; push_cast; linarith
  have hg₁ := gu_mul_le m (d.psi_nonneg a b c x k)
  have hg₂ := le_gu_mul m (d.psi a b c y k)
  have hck := dist_le_pi_dist _ _ k |>.trans hc₁
  have key : dist (d.hatT c x k) (d.hatT c y k) + d.rB a b c τ k * HSFormal.Cubical.BasedComplex.mesh 16 m + HSFormal.Cubical.BasedComplex.mesh 16 m ≤
      d.rB a b c σ k * HSFormal.Cubical.BasedComplex.mesh 16 m := by
    simp only [rB, hdeg]
    push_cast
    nlinarith
  refine ⟨?_, key⟩
  have : (d.rB a b c τ k : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 m < d.rB a b c σ k * HSFormal.Cubical.BasedComplex.mesh 16 m := by
    linarith [dist_nonneg (x := d.hatT c x k) (y := d.hatT c y k)]
  exact_mod_cast (lt_of_mul_lt_mul_right this hη.le).le

def BT {a b c : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H) :
    HSFormal.Cubical.BasedComplex.Htpy ((d.aT hG ha).comp (d.aT hG hb)) (d.aT hG hc) :=
  boxHtpy _ _ (fun σ ↦ d.hatT c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ)) (d.rB a b c) (d.rB_lt hG ha hb hc)
    (fun τ σ h k ↦ d.rB_nest ha hb hc h k)
    (fun ρ σ h ↦ by
      have hη := mesh_pos 16 m
      obtain ⟨κ, h₁, h₂⟩ := exists_mul_apply_ne_zero h
      have e₁ := d.aT_dist hG hb h₂
      have e₂ := d.aT_dist hG ha h₁
      have e₃ := d.dist_hatT_le_hatModulus ha e₁
      refine HSFormal.Cubical.BasedComplex.torus.ballBox_of_dist (d.rB_lt hG ha hb hc σ) fun k ↦ ?_
      have hSB : d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m + d.hatModulus (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m) + HSFormal.Cubical.BasedComplex.mesh 16 m ≤
          d.SB m * HSFormal.Cubical.BasedComplex.mesh 16 m := by
        have := le_gu_mul m (d.hatModulus (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m))
        rw [SB]; push_cast; linarith
      have hg := le_gu_mul m (d.psi a b c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k)
      have hdist := dist_le_pi_dist (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ)
        (d.hatT a (d.hatT b (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ))) k
      have := dist_triangle (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ k) (d.hatT a (HSFormal.Cubical.BasedComplex.torus.center 16 m n κ) k)
        (d.hatT a (d.hatT b (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ)) k)
      have := dist_triangle (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ k)
        (d.hatT a (d.hatT b (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ)) k) (d.hatT c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k)
      have hρκ := dist_le_pi_dist _ _ k |>.trans e₂
      have hκσ := dist_le_pi_dist _ _ k |>.trans e₃
      have hψ : dist (d.hatT a (d.hatT b (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ)) k)
          (d.hatT c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k) = d.psi a b c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k := rfl
      simp only [rB]
      push_cast
      have : (0 : ℝ) ≤ (HSFormal.Cubical.BasedComplex.torus m n).deg σ * d.sB m * HSFormal.Cubical.BasedComplex.mesh 16 m := by positivity
      nlinarith)
    (fun ρ σ h ↦ by
      have hη := mesh_pos 16 m
      have e : ∀ k, dist (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ k) (d.hatT c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k) ≤
          d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m := fun k ↦ (dist_le_pi_dist _ _ k).trans (d.aT_dist hG hc h)
      refine HSFormal.Cubical.BasedComplex.torus.ballBox_of_dist (d.rB_lt hG ha hb hc σ) fun k ↦ ?_
      have hg := (Nat.cast_nonneg (gu m (d.psi a b c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k)) : (0 : ℝ) ≤ _)
      have : (d.RA m + 1 : ℝ) ≤ d.SB m := by rw [SB]; push_cast; linarith [(Nat.cast_nonneg
        (gu m (d.hatModulus (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m))) : (0 : ℝ) ≤ _)]
      have := e k
      simp only [rB]
      push_cast
      have : (0 : ℝ) ≤ (HSFormal.Cubical.BasedComplex.torus m n).deg σ * d.sB m * HSFormal.Cubical.BasedComplex.mesh 16 m := by positivity
      nlinarith)
    (fun σ _ ↦ by
      rw [Hom.comp_f, sum_aug_mul _ _ _ (d.aT_aug hG ha), d.aT_aug hG hc]
      exact d.aT_aug hG hb σ)

theorem BT_dist {a b c : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H)
    {ρ σ : (HSFormal.Cubical.BasedComplex.torus m n).X} (h : (d.BT hG ha hb hc).h ρ σ ≠ 0) (k : Fin n) :
    dist (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ k) (d.hatT c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k) ≤
      d.psi a b c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k + (d.SB m + n * d.sB m + 2) * HSFormal.Cubical.BasedComplex.mesh 16 m := by
  have hη := mesh_pos 16 m
  unfold BT at h
  have h₁ := boxHtpy_dist h k
  have h₂ := gu_mul_le m (d.psi_nonneg a b c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) k)
  have h₃ : ((HSFormal.Cubical.BasedComplex.torus m n).deg σ : ℝ) * d.sB m ≤ n * d.sB m := by
    have := HSFormal.Cubical.BasedComplex.torus.dimLE m n σ
    gcongr
  simp only [rB] at h₁
  push_cast at h₁
  nlinarith

omit [ContinuousVAdd ℤ_[p] M] in
theorem phiT_dist {ρ σ : (HSFormal.Cubical.BasedComplex.torus m n).X} (h : (HSFormal.Cubical.BasedComplex.torus.duality m n).hom.f ρ σ ≠ 0) :
    dist (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) ≤ HSFormal.Cubical.BasedComplex.mesh 16 m / 2 := by
  have := (edist_le_prop h).trans (HSFormal.Cubical.BasedComplex.torus.propLE 16 m n).hom
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by linarith [mesh_pos 16 m])] at this

def rU (σ : (HSFormal.Cubical.BasedComplex.torus m n).X) : Fin n → ℕ := fun _ ↦ d.SU m + (n - (HSFormal.Cubical.BasedComplex.torus m n).deg σ) * 2

include hG in
theorem rU_lt (σ : (HSFormal.Cubical.BasedComplex.torus m n).X) (k : Fin n) : 2 * d.rU σ k + 1 < m := by
  have := hG.hU
  simp only [rU, TU] at *
  omega

def aphia {a : ℤ_[p]} (ha : a ∈ d.H) :
    HSFormal.Cubical.BasedComplex.Hom ((HSFormal.Cubical.BasedComplex.torus m n).dual n (HSFormal.Cubical.BasedComplex.torus.dimLE m n)) (HSFormal.Cubical.BasedComplex.torus m n) :=
  ((d.aT hG ha).comp (HSFormal.Cubical.BasedComplex.torus.duality m n).hom).comp
    ((d.aT hG ha).dual n (HSFormal.Cubical.BasedComplex.torus.dimLE m n) (HSFormal.Cubical.BasedComplex.torus.dimLE m n))

theorem aphia_dist {a : ℤ_[p]} (ha : a ∈ d.H) {ρ σ : (HSFormal.Cubical.BasedComplex.torus m n).X}
    (h : (d.aphia hG ha).f ρ σ ≠ 0) :
    dist (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) ≤
      2 * (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m) + d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) := by
  simp only [aphia, Hom.comp_f, Hom.dual_f] at h
  obtain ⟨κ, h₁, h₂⟩ := exists_mul_apply_ne_zero h
  obtain ⟨l₀, h₃, h₄⟩ := exists_mul_apply_ne_zero h₁
  rw [transpose_apply] at h₂
  have e₁ := d.aT_dist hG ha h₃
  have e₂ := phiT_dist h₄
  have e₃ := d.dist_hatT_le_hatModulus ha e₂
  have e₄ := d.aT_dist hG ha h₂
  linarith [dist_triangle4 (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) (d.hatT a (HSFormal.Cubical.BasedComplex.torus.center 16 m n l₀))
    (d.hatT a (HSFormal.Cubical.BasedComplex.torus.center 16 m n κ)) (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ),
    dist_comm (d.hatT a (HSFormal.Cubical.BasedComplex.torus.center 16 m n κ)) (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ)]

def UT {a : ℤ_[p]} (ha : a ∈ d.H) : HSFormal.Cubical.BasedComplex.Htpy (d.aphia hG ha) (HSFormal.Cubical.BasedComplex.torus.duality m n).hom :=
  boxHtpy (C := (HSFormal.Cubical.BasedComplex.torus m n).dual n (HSFormal.Cubical.BasedComplex.torus.dimLE m n)) _ _ (fun σ ↦ HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) d.rU
    (d.rU_lt hG)
    (fun τ σ h k ↦ by
      have hη := mesh_pos 16 m
      rw [dual_d_apply] at h
      have h' : (HSFormal.Cubical.BasedComplex.torus m n).d σ τ ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul h)
      have hdeg := (HSFormal.Cubical.BasedComplex.torus m n).d_deg σ τ h'
      have hτ := HSFormal.Cubical.BasedComplex.torus.dimLE m n τ
      have hd := HSFormal.Cubical.BasedComplex.torus.dist_center_le_of_d (L := 16) h'
      have hk := dist_le_pi_dist _ _ k |>.trans hd
      have e : d.rU σ k = d.rU τ k + 2 := by simp only [rU]; omega
      refine ⟨by omega, ?_⟩
      rw [e]; push_cast
      linarith [dist_comm (HSFormal.Cubical.BasedComplex.torus.center 16 m n τ k) (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ k)])
    (fun ρ σ h ↦ by
      have hη := mesh_pos 16 m
      refine HSFormal.Cubical.BasedComplex.torus.ballBox_of_dist (d.rU_lt hG σ) fun k ↦ ?_
      have e := dist_le_pi_dist _ _ k |>.trans (d.aphia_dist hG ha h)
      have hSU := d.SU_mul_le m
      have : (d.SU m : ℝ) ≤ d.rU σ k := by simp only [rU]; push_cast; linarith [(Nat.cast_nonneg
        ((n - (HSFormal.Cubical.BasedComplex.torus m n).deg σ) * 2) : (0 : ℝ) ≤ _)]
      have hSU' : 2 * (d.RA m * HSFormal.Cubical.BasedComplex.mesh 16 m) + d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2) + 2 * HSFormal.Cubical.BasedComplex.mesh 16 m ≤
          d.SU m * HSFormal.Cubical.BasedComplex.mesh 16 m := by
        have := le_gu_mul m (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2))
        rw [SU]; push_cast; linarith
      nlinarith)
    (fun ρ σ h ↦ by
      have hη := mesh_pos 16 m
      refine HSFormal.Cubical.BasedComplex.torus.ballBox_of_dist (d.rU_lt hG σ) fun k ↦ ?_
      have e := dist_le_pi_dist _ _ k |>.trans (phiT_dist h)
      have : (2 : ℝ) ≤ d.rU σ k := by simp only [rU, SU]; push_cast; linarith [(Nat.cast_nonneg
        ((n - (HSFormal.Cubical.BasedComplex.torus m n).deg σ) * 2) : (0 : ℝ) ≤ _), (Nat.cast_nonneg (2 * d.RA m) : (0 : ℝ) ≤ _),
        (Nat.cast_nonneg (gu m (d.hatModulus (HSFormal.Cubical.BasedComplex.mesh 16 m / 2))) : (0 : ℝ) ≤ _)]
      nlinarith)
    (fun σ _ ↦ by
      rw [HSFormal.Cubical.BasedComplex.torus.aug_duality]
      simp only [aphia, Hom.comp_f, Hom.dual_f]
      rw [sum_aug_mul _ _ (HSFormal.Cubical.BasedComplex.torus.z m n) fun κ ↦ by
        rw [sum_aug_mul _ _ _ (d.aT_aug hG ha), HSFormal.Cubical.BasedComplex.torus.aug_duality]]
      have := congrFun (d.aT_z hG ha) σ
      simp only [mulVec, dotProduct] at this
      rw [← this]
      exact Finset.sum_congr rfl fun κ _ ↦ by rw [transpose_apply, mul_comm])

theorem UT_dist {a : ℤ_[p]} (ha : a ∈ d.H) {ρ σ : (HSFormal.Cubical.BasedComplex.torus m n).X} (h : (d.UT hG ha).h ρ σ ≠ 0) :
    dist (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) ≤ (d.TU m + 1) * HSFormal.Cubical.BasedComplex.mesh 16 m := by
  have hη := mesh_pos 16 m
  unfold UT at h
  refine (dist_pi_le_iff (by positivity)).mpr fun k ↦ ?_
  have h₁ := boxHtpy_dist h k
  have : (d.rU σ k : ℝ) ≤ d.TU m := by
    simp only [rU, TU]; push_cast
    have : ((n - (HSFormal.Cubical.BasedComplex.torus m n).deg σ : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
    linarith
  nlinarith

end Torus

theorem koszul_comm_kronecker_one {C D : Cubical.BasedComplex} {N : ℕ} {u : Matrix C.X C.X ℚ}
    (hu : ∀ ρ σ, u ρ σ ≠ 0 → C.deg ρ = C.deg σ) :
    HSFormal.Cubical.BasedComplex.koszul C D N * (u ⊗ₖ (1 : Matrix D.X D.X ℚ)) = (u ⊗ₖ 1) * HSFormal.Cubical.BasedComplex.koszul C D N := by
  ext ⟨a, b⟩ ⟨c, e⟩
  rw [HSFormal.Cubical.BasedComplex.koszul, diagonal_mul, mul_diagonal, kronecker_apply]
  by_cases h : u a c = 0
  · simp [h]
  · by_cases hbe : b = e
    · subst hbe; simp only [hu a c h]; ring
    · simp [one_apply_ne hbe]

theorem transpose_kronecker_one {α β : Type*} [DecidableEq β] (u : Matrix α α ℚ) :
    (u ⊗ₖ (1 : Matrix β β ℚ))ᵀ = uᵀ ⊗ₖ (1 : Matrix β β ℚ) := by
  rw [← transpose_one (n := β), kroneckerMap_transpose, transpose_one]

section W

variable [ContinuousVAdd ℤ_[p] M] {m : ℕ} [NeZero m] (hG : d.Good m)

def aW {a : ℤ_[p]} (ha : a ∈ d.H) : HSFormal.Cubical.BasedComplex.Hom (HSFormal.Cubical.BasedComplex.torusCP m n) (HSFormal.Cubical.BasedComplex.torusCP m n) :=
  (d.aT hG ha).tensor (Hom.id HSFormal.Cubical.BasedComplex.CPcell)

theorem aW_congr {a b : ℤ_[p]} (hab : a = b) (ha : a ∈ d.H) (hb : b ∈ d.H) :
    d.aW hG ha = d.aW hG hb := by subst hab; rfl

theorem aW_zero (h0 : (0 : ℤ_[p]) ∈ d.H) : d.aW hG h0 = Hom.id (HSFormal.Cubical.BasedComplex.torusCP m n) := by
  rw [aW, aT_zero, Hom.tensor_id]

theorem aW_z {a : ℤ_[p]} (ha : a ∈ d.H) :
    (d.aW hG ha).f *ᵥ HSFormal.Cubical.BasedComplex.torusCP.z m n = HSFormal.Cubical.BasedComplex.torusCP.z m n := by
  change ((d.aT hG ha).f ⊗ₖ (1 : Matrix HSFormal.Cubical.BasedComplex.CPcell.X HSFormal.Cubical.BasedComplex.CPcell.X ℚ)) *ᵥ
    (fun q ↦ HSFormal.Cubical.BasedComplex.torus.z m n q.1 * HSFormal.Cubical.BasedComplex.CPcell.z q.2) = fun q ↦ HSFormal.Cubical.BasedComplex.torus.z m n q.1 * HSFormal.Cubical.BasedComplex.CPcell.z q.2
  rw [kronecker_mulVec_tmul, d.aT_z hG ha, one_mulVec]

theorem aW_ne_zero {a : ℤ_[p]} (ha : a ∈ d.H) {ρ σ : (HSFormal.Cubical.BasedComplex.torusCP m n).X}
    (h : (d.aW hG ha).f ρ σ ≠ 0) : (d.aT hG ha).f ρ.1 σ.1 ≠ 0 :=
  left_ne_zero_of_mul (by simpa [aW, kronecker_apply] using h)

def BW {a b c : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H) :
    HSFormal.Cubical.BasedComplex.Htpy ((d.aW hG ha).comp (d.aW hG hb)) (d.aW hG hc) :=
  ((d.BT hG ha hb hc).tensorRight (Hom.id HSFormal.Cubical.BasedComplex.CPcell)).congr
    (by rw [aW, aW, ← Hom.tensor_comp, Hom.id_comp]) rfl

theorem BW_h {a b c : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H) :
    (d.BW hG ha hb hc).h = (d.BT hG ha hb hc).h ⊗ₖ (1 : Matrix HSFormal.Cubical.BasedComplex.CPcell.X HSFormal.Cubical.BasedComplex.CPcell.X ℚ) :=
  (HSFormal.Cubical.BasedComplex.Htpy.congr_h _ _ _).trans (HSFormal.Cubical.BasedComplex.Htpy.tensorRight_h _ _)

theorem BW_ne_zero {a b c : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H)
    {ρ σ : (HSFormal.Cubical.BasedComplex.torusCP m n).X} (h : (d.BW hG ha hb hc).h ρ σ ≠ 0) :
    (d.BT hG ha hb hc).h ρ.1 σ.1 ≠ 0 :=
  left_ne_zero_of_mul (by simpa [BW_h, kronecker_apply] using h)

def aphiaW {a : ℤ_[p]} (ha : a ∈ d.H) :
    HSFormal.Cubical.BasedComplex.Hom ((HSFormal.Cubical.BasedComplex.torusCP m n).dual (n + 4) (HSFormal.Cubical.BasedComplex.torusCP.dimLE m n)) (HSFormal.Cubical.BasedComplex.torusCP m n) :=
  ((d.aW hG ha).comp (HSFormal.Cubical.BasedComplex.torusCP.duality m n).hom).comp
    ((d.aW hG ha).dual (n + 4) (HSFormal.Cubical.BasedComplex.torusCP.dimLE m n) (HSFormal.Cubical.BasedComplex.torusCP.dimLE m n))

omit [ContinuousVAdd ℤ_[p] M] in
theorem torusCP_duality_hom : (HSFormal.Cubical.BasedComplex.torusCP.duality m n).hom =
    ((HSFormal.Cubical.BasedComplex.torus.duality m n).hom.tensor HSFormal.Cubical.BasedComplex.CPcell.duality.hom).comp
      (HSFormal.Cubical.BasedComplex.dualTensor (HSFormal.Cubical.BasedComplex.torus.dimLE m n) HSFormal.Cubical.BasedComplex.CPcell.dimLE) := rfl

theorem aphiaW_eq {a : ℤ_[p]} (ha : a ∈ d.H) :
    ((d.aphia hG ha).tensor HSFormal.Cubical.BasedComplex.CPcell.duality.hom).comp (HSFormal.Cubical.BasedComplex.dualTensor (HSFormal.Cubical.BasedComplex.torus.dimLE m n) HSFormal.Cubical.BasedComplex.CPcell.dimLE) =
      d.aphiaW hG ha := by
  refine Hom.ext ?_
  have hu : ∀ ρ σ, (d.aT hG ha).fᵀ ρ σ ≠ 0 → (HSFormal.Cubical.BasedComplex.torus m n).deg ρ = (HSFormal.Cubical.BasedComplex.torus m n).deg σ :=
    fun ρ σ h ↦ by have := (d.aT hG ha).deg0 σ ρ h; omega
  simp only [aphiaW, aphia, aW, torusCP_duality_hom, Hom.comp_f, Hom.tensor_f, Hom.dual_f,
    Hom.id_f, HSFormal.Cubical.BasedComplex.dualTensor]
  rw [transpose_kronecker_one]
  simp only [Matrix.mul_assoc]
  rw [koszul_comm_kronecker_one hu]
  simp only [← Matrix.mul_assoc]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

def UW {a : ℤ_[p]} (ha : a ∈ d.H) : HSFormal.Cubical.BasedComplex.Htpy (d.aphiaW hG ha) (HSFormal.Cubical.BasedComplex.torusCP.duality m n).hom :=
  (((d.UT hG ha).tensorRight HSFormal.Cubical.BasedComplex.CPcell.duality.hom).compRight
    (HSFormal.Cubical.BasedComplex.dualTensor (HSFormal.Cubical.BasedComplex.torus.dimLE m n) HSFormal.Cubical.BasedComplex.CPcell.dimLE)).congr (d.aphiaW_eq hG ha) rfl

theorem UW_h {a : ℤ_[p]} (ha : a ∈ d.H) :
    (d.UW hG ha).h = ((d.UT hG ha).h ⊗ₖ HSFormal.Cubical.BasedComplex.CPcell.duality.hom.f) * HSFormal.Cubical.BasedComplex.koszul (HSFormal.Cubical.BasedComplex.torus m n) HSFormal.Cubical.BasedComplex.CPcell 4 := by
  exact (HSFormal.Cubical.BasedComplex.Htpy.congr_h _ _ _).trans (HSFormal.Cubical.BasedComplex.Htpy.compRight_h _ _)

theorem UW_ne_zero {a : ℤ_[p]} (ha : a ∈ d.H) {ρ σ : (HSFormal.Cubical.BasedComplex.torusCP m n).X}
    (h : (d.UW hG ha).h ρ σ ≠ 0) : (d.UT hG ha).h ρ.1 σ.1 ≠ 0 := by
  rw [UW_h, HSFormal.Cubical.BasedComplex.koszul, mul_diagonal, kronecker_apply] at h
  exact left_ne_zero_of_mul (left_ne_zero_of_mul h)

end W

end HSFormal.FixedData
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.ChainModelBounds
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Filter Metric Topology Set Matrix
open HSFormal.Cubical HSFormal.Cubical.BasedComplex
open scoped Kronecker ENNReal

namespace HSFormal.FixedData

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  (d : HSFormal.FixedData p n M)

section MeshBounds

variable [ContinuousVAdd ℤ_[p] M] {m : ℕ} [NeZero m] (hG : d.Good m)

def δB (m : ℕ) : ℝ := (d.SB m + n * d.sB m + 2) * HSFormal.Cubical.BasedComplex.mesh 16 m

theorem δB_nonneg (m : ℕ) : 0 ≤ d.δB m := mul_nonneg (by positivity) (mesh_nonneg m)

theorem BT_inner {a b c k : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H) (hk : k ∈ d.H)
    (habc : a + b = c + k) {ρ σ : (HSFormal.Cubical.BasedComplex.torus m n).X} (h : (d.BT hG ha hb hc).h ρ σ ≠ 0)
    (hσ : ‖HSFormal.Cubical.BasedComplex.liftVec 16 (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ)‖ ≤ 1 / 2) :
    dist (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) (d.hatT c (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ)) ≤
      d.hatModulus ‖d.chartAct k (HSFormal.Cubical.BasedComplex.liftVec 16 (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ)) -
        HSFormal.Cubical.BasedComplex.liftVec 16 (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ)‖ + d.δB m := by
  have hη := mesh_pos 16 m
  set x := HSFormal.Cubical.BasedComplex.torus.center 16 m n σ
  have hcomp := d.hatT_hatT_of_le ha hb hk habc hσ
  have hψ : ∀ j, d.psi a b c x j ≤ d.hatModulus ‖d.chartAct k (HSFormal.Cubical.BasedComplex.liftVec 16 x) - HSFormal.Cubical.BasedComplex.liftVec 16 x‖ :=
    fun j ↦ by
      refine (dist_le_pi_dist _ _ j).trans ?_
      rw [hcomp]
      exact d.dist_hatT_le_hatModulus hc (d.dist_toTorus_chartAct_le k x)
  refine (dist_pi_le_iff (by linarith [d.hatModulus_nonneg (norm_nonneg
    (d.chartAct k (HSFormal.Cubical.BasedComplex.liftVec 16 x) - HSFormal.Cubical.BasedComplex.liftVec 16 x)), d.δB_nonneg m])).mpr fun j ↦ ?_
  have := d.BT_dist hG ha hb hc h j
  rw [δB]
  linarith [hψ j]

theorem BT_l2 {a b c : ℤ_[p]} (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H)
    {ρ σ : (HSFormal.Cubical.BasedComplex.torus m n).X} (h : (d.BT hG ha hb hc).h ρ σ ≠ 0) :
    l2 (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) ≤ 4 * d.D + √n * d.δB m := by
  set x := HSFormal.Cubical.BasedComplex.torus.center 16 m n σ
  have h₁ : l2 (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) (d.hatT c x) ≤
      ‖(WithLp.toLp 2 (d.psi a b c x) : EuclideanSpace ℝ (Fin n))‖ + √n * d.δB m :=
    l2_le_of_coord_le (d.δB_nonneg m) fun j ↦ by
      have := d.BT_dist hG ha hb hc h j; rw [δB]; linarith
  have h₂ : ‖(WithLp.toLp 2 (d.psi a b c x) : EuclideanSpace ℝ (Fin n))‖ ≤
      l2 (d.hatT a (d.hatT b x)) (d.hatT c x) :=
    norm_toLp_le_l2 fun j ↦ ⟨d.psi_nonneg a b c x j, le_rfl⟩
  have h₃ := l2_triangle (d.hatT a (d.hatT b x)) (d.hatT b x) (d.hatT c x)
  have h₄ := l2_triangle (d.hatT b x) x (d.hatT c x)
  have h₅ := l2_triangle (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) (d.hatT c x) x
  linarith [d.l2_hatT_le ha (d.hatT b x), d.l2_hatT_le hb x, d.l2_hatT_le hc x,
    l2_comm x (d.hatT c x)]

theorem torusLabel_eq_infty {x : Fin n → AddCircle (16 : ℝ)}
    [LocallyCompactSpace M] [FirstCountableTopology M]
    (hx : d.ρ + 2 * d.D < l2 x 0) : d.torusLabel x = HSFormal.RoundSphere.infty := by
  change d.fhat (HSFormal.Cubical.BasedComplex.liftVec 16 x) = OnePoint.infty
  exact d.fhat_eq_infty (by rwa [norm_liftVec_eq])

theorem BT_outer [LocallyCompactSpace M] [FirstCountableTopology M] {a b c : ℤ_[p]}
    (ha : a ∈ d.H) (hb : b ∈ d.H) (hc : c ∈ d.H) {ρ σ : (HSFormal.Cubical.BasedComplex.torus m n).X}
    (h : (d.BT hG ha hb hc).h ρ σ ≠ 0) (hσ : 3 / 8 < l2 (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) 0)
    (hδ : √n * d.δB m < 1 / 32) :
    d.torusLabel (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) = d.torusLabel (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) := by
  have hρ := d.ρ_lt.trans d.ρplus_lt
  have hD := d.D_lt
  have h₁ := d.BT_l2 hG ha hb hc h
  have h₂ := l2_triangle (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) 0
  have h₃ := l2_comm (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ)
  rw [d.torusLabel_eq_infty (by linarith), d.torusLabel_eq_infty (by linarith)]

end MeshBounds

section Index

open scoped Classical

variable [ContinuousVAdd ℤ_[p] M]

theorem eventually_good_germ : ∀ᶠ i in atTop, d.Good (HSFormal.germMesh i) :=
  tendsto_germMesh.eventually d.eventually_good

theorem tendsto_comp_germ {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun i ↦ f (HSFormal.germMesh i)) atTop (𝓝 c) :=
  hf.comp tendsto_germMesh

abbrev W (n i : ℕ) : Cubical.BasedComplex := HSFormal.Cubical.BasedComplex.torusCP (HSFormal.germMesh i) n

def aI (i : ℕ) (g : d.G i) : HSFormal.Cubical.BasedComplex.Hom (W n i) (W n i) :=
  if hG : d.Good (HSFormal.germMesh i) then d.aW hG (d.rep i g).val_mem else Hom.id _

theorem aI_of_good {i : ℕ} (hG : d.Good (HSFormal.germMesh i)) (g : d.G i) :
    d.aI i g = d.aW hG (d.rep i g).val_mem := by
  simp only [aI, dif_pos hG]

theorem aI_of_not_good {i : ℕ} (hG : ¬d.Good (HSFormal.germMesh i)) (g : d.G i) :
    d.aI i g = Hom.id _ := by
  simp only [aI, dif_neg hG]

theorem aI_one (i : ℕ) : d.aI i 1 = Hom.id (W n i) := by
  by_cases hG : d.Good (HSFormal.germMesh i)
  · rw [aI_of_good d hG, d.aW_congr _ (by rw [rep_one, HSFormal.PadicTail.val_one]) _ (zero_mem _),
      aW_zero]
  · exact d.aI_of_not_good hG 1

theorem aI_z (i : ℕ) (g : d.G i) :
    (d.aI i g).f *ᵥ HSFormal.Cubical.BasedComplex.torusCP.z (HSFormal.germMesh i) n = HSFormal.Cubical.BasedComplex.torusCP.z (HSFormal.germMesh i) n := by
  by_cases hG : d.Good (HSFormal.germMesh i)
  · rw [aI_of_good d hG]; exact d.aW_z _ _
  · rw [aI_of_not_good d hG, Hom.id_f, one_mulVec]

def BI (i : ℕ) (q : d.G i × d.G i) :
    HSFormal.Cubical.BasedComplex.Htpy ((d.aI i q.1).comp (d.aI i q.2)) (d.aI i (q.1 * q.2)) :=
  if hG : d.Good (HSFormal.germMesh i) then
    (d.BW hG (d.rep i q.1).val_mem (d.rep i q.2).val_mem (d.rep i (q.1 * q.2)).val_mem).congr
      (by rw [aI_of_good d hG, aI_of_good d hG]) (by rw [aI_of_good d hG])
  else HSFormal.Cubical.BasedComplex.Htpy.ofEq (by rw [aI_of_not_good d hG, aI_of_not_good d hG, aI_of_not_good d hG,
    Hom.id_comp])

theorem BI_h_of_good {i : ℕ} (hG : d.Good (HSFormal.germMesh i)) (q : d.G i × d.G i) :
    (d.BI i q).h = (d.BW hG (d.rep i q.1).val_mem (d.rep i q.2).val_mem
      (d.rep i (q.1 * q.2)).val_mem).h := by
  simp only [BI, dif_pos hG, HSFormal.Cubical.BasedComplex.Htpy.congr_h]

abbrev phiI (n i : ℕ) : HSFormal.Cubical.BasedComplex.Hom ((W n i).dual (n + 4) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n)) (W n i) :=
  (HSFormal.Cubical.BasedComplex.torusCP.duality (HSFormal.germMesh i) n).hom

abbrev aphiaI (i : ℕ) (g : d.G i) : HSFormal.Cubical.BasedComplex.Hom ((W n i).dual (n + 4) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n)) (W n i) :=
  ((d.aI i g).comp (phiI n i)).comp ((d.aI i g).dual (n + 4) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n))

def UI (i : ℕ) (g : d.G i) : HSFormal.Cubical.BasedComplex.Htpy (d.aphiaI i g) (phiI n i) :=
  if hG : d.Good (HSFormal.germMesh i) then
    (d.UW hG (d.rep i g).val_mem).congr (by rw [aphiaI, aI_of_good d hG]; rfl) rfl
  else HSFormal.Cubical.BasedComplex.Htpy.ofEq (by rw [aphiaI, aI_of_not_good d hG, Hom.dual_id, Hom.comp_id, Hom.id_comp])

theorem UI_h_of_good {i : ℕ} (hG : d.Good (HSFormal.germMesh i)) (g : d.G i) :
    (d.UI i g).h = (d.UW hG (d.rep i g).val_mem).h := by
  simp only [UI, dif_pos hG, HSFormal.Cubical.BasedComplex.Htpy.congr_h]

def TI (i : ℕ) (g : d.G i) : HSFormal.Cubical.BasedComplex.Htpy ((d.aI i g⁻¹).comp (d.aI i g)) (Hom.id (W n i)) :=
  (d.BI i (g⁻¹, g)).congr rfl (by rw [inv_mul_cancel, aI_one])

theorem TI_h (i : ℕ) (g : d.G i) : (d.TI i g).h = (d.BI i (g⁻¹, g)).h := by
  simp [TI]

def VI (i : ℕ) (g : d.G i) : HSFormal.Cubical.BasedComplex.Htpy ((d.aI i g).comp (phiI n i))
    ((phiI n i).comp ((d.aI i g⁻¹).dual (n + 4) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n))) :=
  let K : HSFormal.Cubical.BasedComplex.Htpy (((d.aI i g).dual (n + 4) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n)).comp
      ((d.aI i g⁻¹).dual (n + 4) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n))) (Hom.id _) :=
    ((d.TI i g).dual (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n)).congr
      (Hom.dual_comp _ _ _ _ _) (Hom.dual_id _)
  ((K.symm.compLeft ((d.aI i g).comp (phiI n i))).congr (Hom.comp_id _)
    (Hom.comp_assoc _ _ _).symm).trans
    ((d.UI i g).compRight ((d.aI i g⁻¹).dual (n + 4) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n) (HSFormal.Cubical.BasedComplex.torusCP.dimLE _ n)))

theorem VI_h (i : ℕ) (g : d.G i) : (d.VI i g).h =
    ((d.aI i g).f * (phiI n i).f) * (-(((-(-1 : ℚ) ^ (n + 4)) •
      ((d.TI i g).hᵀ * (W n i).sgn)))) + (d.UI i g).h * ((d.aI i g⁻¹).f)ᵀ := by
  simp only [VI, HSFormal.Cubical.BasedComplex.Htpy.trans_h, HSFormal.Cubical.BasedComplex.Htpy.congr_h, HSFormal.Cubical.BasedComplex.Htpy.compLeft_h, HSFormal.Cubical.BasedComplex.Htpy.symm_h, HSFormal.Cubical.BasedComplex.Htpy.compRight_h,
    Hom.dual_f, Hom.comp_f]
  rfl

theorem rep_add_rep (i : ℕ) (g h : d.G i) :
    (d.rep i g).val + (d.rep i h).val = (d.rep i (g * h)).val + (d.cocycle i g h).val :=
  d.val_rep_add_val_rep i g h

theorem rep_inv_add_rep (i : ℕ) (g : d.G i) :
    (d.rep i g⁻¹).val + (d.rep i g).val = 0 + (d.cocycle i g⁻¹ g).val := by
  rw [d.rep_add_rep, inv_mul_cancel, rep_one, HSFormal.PadicTail.val_one]

end Index

theorem exists_real_le {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  exact ⟨r, ENNReal.ofReal_pos.mp hr1, hr2.le⟩

theorem graphTendsto_retype {J α β : ℕ → Type*} {buf : ∀ i, α i → Prop} {θ θ' : ∀ i, J i → d.Cp}
    {u : ∀ i, J i → Matrix (β i) (α i) ℚ} {a : ∀ i, α i → HSFormal.RoundSphere n}
    {b : ∀ i, β i → HSFormal.RoundSphere n} (hu : HSFormal.GraphTendsto buf θ u a b) :
    HSFormal.GraphTendsto buf θ' u a b := by
  have : HSFormal.graphErr buf θ' u a b = HSFormal.graphErr buf θ u a b :=
    funext fun i ↦ by first | rfl | (simp [HSFormal.graphErr, HSFormal.graphPropOn]; rfl)
  rwa [HSFormal.GraphTendsto, this]

section FLabels

variable [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M] [FirstCountableTopology M]

theorem uniformContinuous_torusLabel : UniformContinuous d.torusLabel :=
  CompactSpace.uniformContinuous_of_continuous d.continuous_torusLabel

theorem graphTendsto_f {J α β : ℕ → Type*} {θ : ∀ i, J i → d.Cp}
    (src : ∀ i, α i → Fin n → AddCircle (16 : ℝ)) (tgt : ∀ i, β i → Fin n → AddCircle (16 : ℝ))
    (u : ∀ i, J i → Matrix (β i) (α i) ℚ)
    (h : ∀ δ > 0, ∀ᶠ i in atTop, ∀ j y x, u i j y x ≠ 0 →
      ∃ z, dist (tgt i y) z < δ ∧ d.torusLabel z = d.torusLabel (src i x)) :
    HSFormal.GraphTendsto (fun _ _ ↦ True) θ u (fun i ↦ d.torusLabel ∘ src i)
      (fun i ↦ d.torusLabel ∘ tgt i) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := EMetric.uniformContinuous_iff.mp d.uniformContinuous_torusLabel ε hε
  obtain ⟨r, hr, hrδ⟩ := exists_real_le hδ
  filter_upwards [h r hr] with i hi
  refine graphErr_le_iff.mpr fun j y x _ hu ↦ ?_
  obtain ⟨z, hz, hlab⟩ := hi j y x hu
  change edist ((d.torusLabel ∘ tgt i) y) ((d.torusLabel ∘ src i) x) ≤ ε
  simp only [Function.comp_apply]
  rw [← hlab]
  refine (hδε ?_).le
  rw [edist_dist]
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr hz).trans_le hrδ

abbrev seqW : HSFormal.Cubical.BasedComplex.ControlledSeq (HSFormal.RoundSphere n) :=
  HSFormal.Cubical.BasedComplex.torusCP.controlledSeq 16 n HSFormal.germMesh tendsto_germMesh d.torusLabel d.continuous_torusLabel

abbrev cW (i : ℕ) (q : (W n i).X) : Fin n → AddCircle (16 : ℝ) :=
  HSFormal.Cubical.BasedComplex.torus.center 16 (HSFormal.germMesh i) n q.1

theorem seqW_label (i : ℕ) : d.seqW.label i = d.torusLabel ∘ cW i := rfl

abbrev seqWdual : HSFormal.Cubical.BasedComplex.ControlledSeq (HSFormal.RoundSphere n) :=
  d.seqW.dual (n + 4) fun i ↦ HSFormal.Cubical.BasedComplex.torusCP.dimLE (HSFormal.germMesh i) n

theorem tendsto_RA_germ :
    Tendsto (fun i ↦ (d.RA (HSFormal.germMesh i) : ℝ) * HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i)) atTop (𝓝 0) :=
  tendsto_comp_germ d.tendsto_RA_mul

theorem tendsto_δB : Tendsto (fun m ↦ d.δB m) atTop (𝓝 0) := by
  have hlim := (d.tendsto_SB.add (d.tendsto_sB.const_mul (n : ℝ))).add
    (tendsto_mesh_atTop.const_mul 2)
  simp only [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim d.δB_nonneg fun m ↦ ?_
  have h₁ := d.SB_mul_le m
  have h₂ := d.sB_mul_le m
  simp only [δB]
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem tendsto_TU_germ : Tendsto (fun i ↦ ((d.TU (HSFormal.germMesh i) : ℝ) + 1) *
    HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_comp_germ (by simpa using d.tendsto_TUbound.add tendsto_mesh_atTop))
    (fun i ↦ mul_nonneg (by positivity) (mesh_nonneg _)) fun i ↦ ?_
  have := d.TU_mul_le (HSFormal.germMesh i)
  simp only
  linarith

theorem aI_dist {i : ℕ} (hG : d.Good (HSFormal.germMesh i)) {g : d.G i} {y x : (W n i).X}
    (hu : (d.aI i g).f y x ≠ 0) :
    dist (cW i y) (d.hatT (d.rep i g).val (cW i x)) ≤ d.RA (HSFormal.germMesh i) * HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i) := by
  rw [aI_of_good d hG] at hu
  exact d.aT_dist hG (d.rep i g).val_mem (d.aW_ne_zero hG (d.rep i g).val_mem hu)

theorem graphTendsto_aI :
    HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i g ↦ d.π i g) (fun i g ↦ (d.aI i g).f)
      d.seqW.label d.seqW.label := by
  refine d.graphTendsto_f cW cW _ fun δ hδ ↦ ?_
  filter_upwards [d.tendsto_RA_germ.eventually (gt_mem_nhds hδ), d.eventually_good_germ]
    with i hi hG g y x hu
  exact ⟨_, (d.aI_dist hG hu).trans_lt hi, d.torusLabel_hatT (d.rep i g).val_mem _⟩

theorem B_entry_f {m : ℕ} [NeZero m] (hG : d.Good m) {a b c k : ℤ_[p]} (ha : a ∈ d.H)
    (hb : b ∈ d.H) (hc : c ∈ d.H) (hk : k ∈ d.H) (habc : a + b = c + k) {δ δ₁ : ℝ}
    (hδ₁ : d.hatModulus δ₁ + d.δB m < δ) (hδB : √n * d.δB m < 1 / 32)
    (hdisp : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 2 → ‖d.chartAct k v - v‖ ≤ δ₁)
    {ρ σ : (HSFormal.Cubical.BasedComplex.torus m n).X} (h : (d.BT hG ha hb hc).h ρ σ ≠ 0) :
    ∃ z, dist (HSFormal.Cubical.BasedComplex.torus.center 16 m n ρ) z < δ ∧
      d.torusLabel z = d.torusLabel (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) := by
  by_cases hσ : l2 (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ) 0 ≤ 3 / 8
  · have hσ' : ‖HSFormal.Cubical.BasedComplex.liftVec 16 (HSFormal.Cubical.BasedComplex.torus.center 16 m n σ)‖ ≤ 1 / 2 := by
      rw [norm_liftVec_eq]; linarith
    refine ⟨_, (d.BT_inner hG ha hb hc hk habc h hσ').trans_lt ?_, d.torusLabel_hatT hc _⟩
    have := d.hatModulus_mono (norm_nonneg _) (hdisp _ (by linarith))
    linarith
  · push_neg at hσ
    refine ⟨_, ?_, d.BT_outer hG ha hb hc h hσ hδB⟩
    rw [dist_self]
    linarith [d.hatModulus_nonneg (le_trans (norm_nonneg _) (hdisp 0 (by simp))), d.δB_nonneg m]

theorem eventually_B_params {δ : ℝ} (hδ : 0 < δ) : ∃ δ₁ > 0,
    ∀ᶠ i in atTop, d.Good (HSFormal.germMesh i) ∧ d.hatModulus δ₁ + d.δB (HSFormal.germMesh i) < δ ∧
      √n * d.δB (HSFormal.germMesh i) < 1 / 32 ∧
      ∀ g h : d.G i, ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 2 →
        ‖d.chartAct (d.cocycle i g h).val v - v‖ ≤ δ₁ := by
  obtain ⟨δ₁, hδ₁, hω⟩ := d.exists_hatModulus_le (half_pos hδ)
  refine ⟨δ₁, hδ₁, ?_⟩
  have hB := tendsto_comp_germ d.tendsto_δB
  filter_upwards [d.eventually_good_germ, hB.eventually (gt_mem_nhds (half_pos hδ)),
    (hB.const_mul √n).eventually (gt_mem_nhds (by simp : (√n * 0 : ℝ) < 1 / 32)),
    d.eventually_cocycle_chartAct_lt hδ₁] with i hG h₁ h₂ h₃
  exact ⟨hG, by linarith, h₂, fun g h v hv ↦ (h₃ g h v hv).le⟩

theorem BI_ne_zero {i : ℕ} (hG : d.Good (HSFormal.germMesh i)) {q : d.G i × d.G i}
    {y x : (W n i).X} (hu : (d.BI i q).h y x ≠ 0) :
    (d.BT hG (d.rep i q.1).val_mem (d.rep i q.2).val_mem (d.rep i (q.1 * q.2)).val_mem).h
      y.1 x.1 ≠ 0 := by
  rw [BI_h_of_good d hG] at hu
  exact d.BW_ne_zero _ _ _ _ hu

theorem graphTendsto_BI :
    HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i q ↦ d.π i (q.1 * q.2)) (fun i q ↦ (d.BI i q).h)
      d.seqW.label d.seqW.label := by
  refine d.graphTendsto_f cW cW _ fun δ hδ ↦ ?_
  obtain ⟨δ₁, -, hev⟩ := d.eventually_B_params hδ
  filter_upwards [hev] with i ⟨hG, h₁, h₂, h₃⟩ q y x hu
  exact d.B_entry_f hG _ _ _ (d.cocycle i q.1 q.2).val_mem (d.rep_add_rep i q.1 q.2) h₁ h₂
    (h₃ q.1 q.2) (d.BI_ne_zero hG hu)

theorem UI_dist {i : ℕ} (hG : d.Good (HSFormal.germMesh i)) {g : d.G i} {y x : (W n i).X}
    (hu : (d.UI i g).h y x ≠ 0) :
    dist (cW i y) (cW i x) ≤ (d.TU (HSFormal.germMesh i) + 1) * HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i) := by
  rw [UI_h_of_good d hG] at hu
  exact d.UT_dist _ _ (d.UW_ne_zero _ _ hu)

theorem graphTendsto_UI :
    HSFormal.GraphTendsto (fun _ _ ↦ True) (fun _ (_ : d.G _) ↦ (1 : d.Cp)) (fun i g ↦ (d.UI i g).h)
      d.seqWdual.label d.seqW.label := by
  refine d.graphTendsto_f cW cW _ fun δ hδ ↦ ?_
  filter_upwards [d.tendsto_TU_germ.eventually (gt_mem_nhds hδ), d.eventually_good_germ]
    with i hi hG g y x hu
  exact ⟨_, (d.UI_dist hG hu).trans_lt hi, rfl⟩

theorem graphTendsto_TI :
    HSFormal.GraphTendsto (fun _ _ ↦ True) (fun _ (_ : d.G _) ↦ (1 : d.Cp)) (fun i g ↦ (d.TI i g).h)
      d.seqW.label d.seqW.label := by
  refine d.graphTendsto_f cW cW _ fun δ hδ ↦ ?_
  obtain ⟨δ₁, -, hev⟩ := d.eventually_B_params hδ
  filter_upwards [hev] with i ⟨hG, h₁, h₂, h₃⟩ g y x hu
  rw [TI_h] at hu
  exact d.B_entry_f hG _ _ _ (d.cocycle i g⁻¹ g).val_mem (d.rep_add_rep i g⁻¹ g) h₁ h₂
    (h₃ g⁻¹ g) (d.BI_ne_zero (q := (g⁻¹, g)) hG hu)

theorem graphTendsto_VI :
    HSFormal.GraphTendsto (fun _ _ ↦ True) (fun _ (_ : d.G _) ↦ (1 : d.Cp)) (fun i g ↦ (d.VI i g).h)
      d.seqWdual.label d.seqW.label := by
  have hA := d.graphTendsto_retype (θ' := fun _ _ ↦ (1 : d.Cp)) d.graphTendsto_aI
  have hφ : HSFormal.PropTendstoOn (fun _ _ ↦ True) (fun i ↦ (phiI n i).f) d.seqW.label
      d.seqW.label :=
    ((HSFormal.Cubical.BasedComplex.torusCP.controlledDuality 16 n HSFormal.germMesh tendsto_germMesh d.torusLabel
      d.continuous_torusLabel).hom.tendsto).on _
  have hAφ := (hφ.graphTendsto (J := d.G) (H := d.Cp)).mul hA
    (Eventually.of_forall fun _ _ _ _ _ _ ↦ trivial)
  have hT := d.graphTendsto_TI.transpose
  have hsgn : HSFormal.PropTendstoOn (fun _ _ ↦ True) (fun i ↦ (W n i).sgn) d.seqW.label
      d.seqW.label := (Cubical.BasedComplex.PropTendsto.sgn).on _
  have hK := ((hT.mul_right hsgn (Eventually.of_forall fun _ _ _ _ _ ↦ trivial)).smul
    (fun _ _ ↦ -(-1 : ℚ) ^ (n + 4))).neg
  have h₁ := d.graphTendsto_retype (θ' := fun _ _ ↦ (1 : d.Cp))
    (hK.mul hAφ (Eventually.of_forall fun _ _ _ _ _ _ ↦ trivial))
  have hb := (hA.reindex fun i g ↦ g⁻¹).transpose
  have h₂ := d.graphTendsto_retype (θ' := fun _ _ ↦ (1 : d.Cp))
    (hb.mul d.graphTendsto_UI (Eventually.of_forall fun _ _ _ _ _ _ ↦ trivial))
  exact (h₁.add h₂).congr rfl (funext₂ fun i g ↦ (d.VI_h i g).symm)

end FLabels

end HSFormal.FixedData
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Cubical.ChainModel
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

open Filter Metric Topology Set Matrix
open HSFormal.Cubical HSFormal.Cubical.BasedComplex
open scoped Kronecker ENNReal

namespace HSFormal.FixedData

variable [hSph : Fact HSFormal.SphereSelfMapSurjective]

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  (d : HSFormal.FixedData p n M)

section Rho

variable [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M] [FirstCountableTopology M] [T2Space M]

def bufPt (x : Fin n → AddCircle (16 : ℝ)) : Prop := dist d.yS (d.torusLabel x) ≤ d.u

abbrev Kf : Set M := d.fS ⁻¹' closedBall d.yS d.u

theorem Kf_subset_Zplus : d.Kf ⊆ d.Zplus := d.label_preimage_closedBall.2.trans interior_subset

def Sset : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun q : ℤ_[p] × M ↦ d.φ (q.1 +ᵥ q.2)) '' ((d.H : Set ℤ_[p]) ×ˢ d.Kf)

theorem isCompact_Sset : IsCompact d.Sset := by
  refine ((padicPowerSubgroup_isClosed _).isCompact.prod
    d.label_preimage_closedBall.1).image_of_continuousOn fun q hq ↦ ?_
  have hmem : q.1 +ᵥ q.2 ∈ d.φ.source :=
    d.vadd_mem_source_of_mem_Ω (d.Kf_subset_Zplus hq.2).1 hq.1
  exact (ContinuousAt.comp (g := d.φ) (f := fun q : ℤ_[p] × M ↦ q.1 +ᵥ q.2)
    (d.φ.continuousAt hmem) (continuousAt_fst.vadd continuousAt_snd)).continuousWithinAt

theorem continuousAt_rhoChart {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ d.Sset) :
    ContinuousAt d.rhoChart w := by
  obtain ⟨⟨a, x⟩, ⟨ha, hx⟩, rfl⟩ := hw
  obtain ⟨U, hU, hZU, hcont, -⟩ := d.ρtilde_spec
  have hZ : a +ᵥ x ∈ d.Zplus := (d.vadd_mem_carrier_iff ha).2 (d.Kf_subset_Zplus hx)
  have hsrc : a +ᵥ x ∈ d.φ.source := d.Ω_subset_source hZ.1
  have h1 : ContinuousAt d.φ.symm (d.φ (a +ᵥ x)) := d.φ.continuousAt_symm (d.φ.map_source hsrc)
  have h2 : ContinuousAt d.ρtilde (d.φ.symm (d.φ (a +ᵥ x))) := by
    rw [d.φ.left_inv hsrc]; exact hcont.continuousAt (hU.mem_nhds (hZU hZ))
  exact h2.comp h1

theorem exists_rhoChart_close {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w ∈ d.Sset,
    ∀ w', dist w w' < δ → dist (d.rhoChart w) (d.rhoChart w') < ε := by
  have := d.isCompact_Sset.uniformContinuousAt_of_continuousAt d.rhoChart
    (fun w hw ↦ d.continuousAt_rhoChart hw) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_uniformity_dist.mp this
  exact ⟨δ, hδ, fun w hw w' hww' ↦ hsub hww' hw⟩


def basePt : sphere (0 : EuclideanSpace ℂ (Fin d.m)) 1 :=
  ⟨d.ρtilde (d.Zplus_nonempty hSph.out).some,
    d.ρtilde_mem_T (d.Zplus_nonempty hSph.out).some_mem⟩

def toT (v : EuclideanSpace ℂ (Fin d.m)) : sphere (0 : EuclideanSpace ℂ (Fin d.m)) 1 :=
  if h : v = 0 then d.basePt else ⟨‖v‖⁻¹ • v, by simp [norm_smul, norm_ne_zero_iff.mpr h]⟩

theorem toT_of_norm_eq_one {v : EuclideanSpace ℂ (Fin d.m)} (hv : ‖v‖ = 1) :
    (d.toT v : EuclideanSpace ℂ (Fin d.m)) = v := by
  have : v ≠ 0 := fun h ↦ by simp [h] at hv
  simp [toT, this, hv]

theorem dist_toT_le {v w : EuclideanSpace ℂ (Fin d.m)} (hw : ‖w‖ = 1) :
    dist (d.toT v : EuclideanSpace ℂ (Fin d.m)) w ≤ 2 * dist v w := by
  by_cases hv : v = 0
  · subst hv
    have e : d.toT 0 = d.basePt := by simp [toT]
    rw [e, dist_zero_left, hw, mul_one]
    have := d.basePt.2
    rw [mem_sphere_zero_iff_norm] at this
    rw [dist_eq_norm]
    linarith [norm_sub_le (d.basePt : EuclideanSpace ℂ (Fin d.m)) w]
  · simp only [toT, dif_neg hv]
    have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have e : ‖(‖v‖⁻¹ • v : EuclideanSpace ℂ (Fin d.m)) - v‖ = |1 - ‖v‖| := by
      rw [show (‖v‖⁻¹ • v : EuclideanSpace ℂ (Fin d.m)) - v = (‖v‖⁻¹ - 1) • v by
        rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      rw [show ‖v‖⁻¹ - 1 = (1 - ‖v‖) / ‖v‖ by field_simp, abs_div, abs_of_pos hv',
        div_mul_cancel₀ _ hv'.ne']
    have h₁ : |1 - ‖v‖| ≤ dist v w := by
      rw [← hw, dist_eq_norm, abs_sub_comm]; exact abs_norm_sub_norm_le v w
    rw [dist_eq_norm] at h₁
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖(‖v‖⁻¹ • v : EuclideanSpace ℂ (Fin d.m)) - w‖
        ≤ ‖(‖v‖⁻¹ • v : EuclideanSpace ℂ (Fin d.m)) - v‖ + ‖v - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ‖v - w‖ := by rw [e]; linarith

def labS (x : Fin n → AddCircle (16 : ℝ)) : HSFormal.LabelSpace d.m n :=
  (d.toT (d.rhoChart (HSFormal.Cubical.BasedComplex.liftVec 16 x)), d.torusLabel x)

theorem norm_liftVec_of_bufPt {x : Fin n → AddCircle (16 : ℝ)} (hx : d.bufPt x) :
    ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ ≤ d.ρ + 2 * d.D := by
  by_contra h
  push_neg at h
  have h' : d.torusLabel x = HSFormal.RoundSphere.infty := d.fhat_eq_infty h
  have hu : d.u < 2 := d.u_lt.trans_eq d.roundDist_y_infty
  rw [bufPt, h', d.dist_yS_infty] at hx
  linarith

theorem symm_mem_Kf {x : Fin n → AddCircle (16 : ℝ)} (hx : d.bufPt x) :
    d.φ.symm (HSFormal.Cubical.BasedComplex.liftVec 16 x) ∈ d.Kf := by
  have hv := d.norm_liftVec_of_bufPt hx
  have h4 : ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ ≤ 2 := by linarith [d.ρ_add_two_D_lt]
  change dist (d.fS (d.φ.symm (HSFormal.Cubical.BasedComplex.liftVec 16 x))) d.yS ≤ d.u
  rw [dist_comm]
  have e : d.fS (d.φ.symm (HSFormal.Cubical.BasedComplex.liftVec 16 x)) = d.torusLabel x := by
    change HSFormal.RoundSphere.toOnePoint.symm (d.f _) = d.fhat (HSFormal.Cubical.BasedComplex.liftVec 16 x)
    rw [d.fhat_coe_of_mem_target (d.mem_target_of_norm_lt h4 (by norm_num))]; rfl
  rw [e]; exact hx

theorem chartAct_mem_Sset {a : ℤ_[p]} (ha : a ∈ d.H) {x : Fin n → AddCircle (16 : ℝ)}
    (hx : d.bufPt x) : d.chartAct a (HSFormal.Cubical.BasedComplex.liftVec 16 x) ∈ d.Sset :=
  ⟨(a, d.φ.symm (HSFormal.Cubical.BasedComplex.liftVec 16 x)), ⟨ha, d.symm_mem_Kf hx⟩, rfl⟩

theorem norm_rhoChart_of_bufPt {x : Fin n → AddCircle (16 : ℝ)} (hx : d.bufPt x) :
    ‖d.rhoChart (HSFormal.Cubical.BasedComplex.liftVec 16 x)‖ = 1 := by
  obtain ⟨U, -, hZU, -, hnorm⟩ := d.ρtilde_spec
  exact hnorm _ (hZU (d.Kf_subset_Zplus (d.symm_mem_Kf hx)))

theorem coe_smul_labS_fst {c : HSFormal.PadicTail p d.j} {x : Fin n → AddCircle (16 : ℝ)} (hx : d.bufPt x) :
    (((d.χ c • d.labS x).1 : sphere (0 : EuclideanSpace ℂ (Fin d.m)) 1) :
      EuclideanSpace ℂ (Fin d.m)) = d.rhoChart (d.chartAct c.val (HSFormal.Cubical.BasedComplex.liftVec 16 x)) := by
  have hv := d.norm_liftVec_of_bufPt hx
  rw [d.rhoChart_chartAct c.val_mem (by linarith [d.ρ_add_two_D_lt])]
  change ((d.χ c : Circle) : ℂ) • ((d.toT (d.rhoChart (HSFormal.Cubical.BasedComplex.liftVec 16 x)) :
    sphere (0 : EuclideanSpace ℂ (Fin d.m)) 1) : EuclideanSpace ℂ (Fin d.m)) = _
  rw [d.toT_of_norm_eq_one (d.norm_rhoChart_of_bufPt hx), coe_χ]

theorem graphTendsto_buf {J α β : ℕ → Type*} (src : ∀ i, α i → Fin n → AddCircle (16 : ℝ))
    (tgt : ∀ i, β i → Fin n → AddCircle (16 : ℝ)) (u : ∀ i, J i → Matrix (β i) (α i) ℚ)
    (θ : ∀ i, J i → HSFormal.PadicTail p d.j)
    (h : ∀ δ > 0, ∀ᶠ i in atTop, ∀ j y x, d.bufPt (src i x) → u i j y x ≠ 0 →
      dist (tgt i y) (d.hatT (θ i j).val (src i x)) < δ) :
    HSFormal.GraphTendsto (fun i x ↦ d.bufPt (src i x)) (fun i j ↦ d.χ (θ i j)) u
      (fun i x ↦ d.labS (src i x)) (fun i y ↦ d.labS (tgt i y)) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨r, hr, hrε⟩ := exists_real_le hε
  obtain ⟨δf, hδf, hf⟩ := Metric.uniformContinuous_iff.mp d.uniformContinuous_torusLabel r hr
  obtain ⟨δρ, hδρ, hρ⟩ := d.exists_rhoChart_close (half_pos hr)
  have hn : 0 < √n + 1 := by positivity
  set δ := min δf (min (δρ / (√n + 1)) 1) with hδdef
  have hδ : 0 < δ := lt_min hδf (lt_min (div_pos hδρ hn) one_pos)
  filter_upwards [h δ hδ] with i hi
  refine graphErr_le_iff.mpr fun j y x hx hu ↦ ?_
  have hyx := hi j y x hx hu
  have ha : (θ i j).val ∈ d.H := (θ i j).val_mem
  have hv := d.norm_liftVec_of_bufPt hx
  have hv1 : ‖HSFormal.Cubical.BasedComplex.liftVec 16 (src i x)‖ ≤ 1 := by linarith [d.ρ_add_two_D_lt]
  have hw := d.liftVec_hatT_of_le_one ha hv1
  have hfd : dist (d.torusLabel (tgt i y)) (d.torusLabel (src i x)) < r := by
    rw [← d.torusLabel_hatT ha (src i x)]; exact hf (hyx.trans_le (min_le_left _ _))
  have hw6 : ‖HSFormal.Cubical.BasedComplex.liftVec 16 (d.hatT (θ i j).val (src i x))‖ ≤ 6 := by
    rw [hw]; linarith [d.norm_chartAct_le ha (by linarith : ‖HSFormal.Cubical.BasedComplex.liftVec 16 (src i x)‖ ≤ 2), d.D_lt]
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hδρ' : √n * δ < δρ := by
    have : δ ≤ δρ / (√n + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hn] at this
    nlinarith
  have hlift := norm_liftVec_sub_le hw6 (hyx.le.trans hδ1)
  have hρd : dist (d.rhoChart (d.chartAct (θ i j).val (HSFormal.Cubical.BasedComplex.liftVec 16 (src i x))))
      (d.rhoChart (HSFormal.Cubical.BasedComplex.liftVec 16 (tgt i y))) < r / 2 := by
    refine hρ _ (d.chartAct_mem_Sset ha hx) _ ?_
    rw [← hw, dist_eq_norm, norm_sub_rev]
    calc _ ≤ √n * dist (tgt i y) (d.hatT (θ i j).val (src i x)) := hlift
      _ ≤ √n * δ := by gcongr
      _ < δρ := hδρ'
  have hunit : ‖d.rhoChart (d.chartAct (θ i j).val (HSFormal.Cubical.BasedComplex.liftVec 16 (src i x)))‖ = 1 := by
    rw [d.rhoChart_chartAct ha (by linarith), norm_smul, Circle.norm_coe, one_mul,
      d.norm_rhoChart_of_bufPt hx]
  have hρ' : dist (d.labS (tgt i y)).1 (d.χ (θ i j) • d.labS (src i x)).1 < r := by
    rw [Subtype.dist_eq, d.coe_smul_labS_fst hx]
    refine (d.dist_toT_le hunit).trans_lt ?_
    rw [dist_comm]; linarith
  rw [Prod.edist_eq]
  refine max_le ?_ ?_
  · rw [edist_dist]
    exact (ENNReal.ofReal_le_ofReal hρ'.le).trans hrε
  · change edist (d.torusLabel (tgt i y)) (d.χ (θ i j) • d.torusLabel (src i x)) ≤ ε
    rw [HSFormal.RoundSphere.smul_eq, edist_dist]
    exact (ENNReal.ofReal_le_ofReal hfd.le).trans hrε

theorem propTendstoOn_buf {α β : ℕ → Type*} (src : ∀ i, α i → Fin n → AddCircle (16 : ℝ))
    (tgt : ∀ i, β i → Fin n → AddCircle (16 : ℝ)) (u : ∀ i, Matrix (β i) (α i) ℚ)
    (h : ∀ δ > 0, ∀ᶠ i in atTop, ∀ y x, d.bufPt (src i x) → u i y x ≠ 0 →
      dist (tgt i y) (src i x) < δ) :
    HSFormal.PropTendstoOn (fun i x ↦ d.bufPt (src i x)) u (fun i x ↦ d.labS (src i x))
      (fun i y ↦ d.labS (tgt i y)) := by
  have hG := d.graphTendsto_buf (J := fun _ ↦ Unit) src tgt (fun i _ ↦ u i) (fun _ _ ↦ 1)
    fun δ hδ ↦ (h δ hδ).mono fun i hi _ y x hx hu ↦ by
      rw [HSFormal.PadicTail.val_one, hatT_zero]; exact hi y x hx hu
  refine tendsto_zero_of_le hG fun i ↦ ?_
  refine le_trans ?_ (graphPropOn_le_graphErr (θ := fun _ _ ↦ d.χ 1) (u := fun i _ ↦ u i) i ())
  rw [map_one, graphPropOn_one]

end Rho

section Buffered

variable [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M] [FirstCountableTopology M] [T2Space M]

def rhoW (i : ℕ) (q : (W n i).X) : sphere (0 : EuclideanSpace ℂ (Fin d.m)) 1 :=
  d.toT (d.rhoChart (HSFormal.Cubical.BasedComplex.liftVec 16 (cW i q)))

def bufW (i : ℕ) (q : (W n i).X) : Prop := d.bufPt (cW i q)

abbrev labW (i : ℕ) (q : (W n i).X) : HSFormal.LabelSpace d.m n := (d.rhoW i q, d.seqW.label i q)

theorem labW_eq (i : ℕ) : d.labW i = fun q ↦ d.labS (cW i q) := rfl

theorem dist_of_prop_le {α β : Type*} {u : Matrix β α ℚ} {a : α → Fin n → AddCircle (16 : ℝ)}
    {b : β → Fin n → AddCircle (16 : ℝ)} {r : ℝ} (hr : 0 ≤ r)
    (h : HSFormal.prop u a b ≤ ENNReal.ofReal r) {y : β} {x : α} (hu : u y x ≠ 0) : dist (b y) (a x) ≤ r := by
  have := (edist_le_prop hu).trans h
  rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff hr] at this

theorem tendsto_mesh_germ : Tendsto (fun i ↦ HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i)) atTop (𝓝 0) :=
  tendsto_comp_germ tendsto_mesh_atTop

theorem propTendstoOn_bufW_of_prop {u : ∀ i, Matrix (W n i).X (W n i).X ℚ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, HSFormal.prop (u i) (cW i) (cW i) ≤ ENNReal.ofReal (r * HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i))) :
    HSFormal.PropTendstoOn d.bufW u d.labW d.labW := by
  refine d.propTendstoOn_buf (fun i ↦ cW i) (fun i ↦ cW i) u fun δ hδ ↦ ?_
  have := (tendsto_mesh_germ.const_mul r).eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [this] with i hi y x _ hu
  exact (dist_of_prop_le (mul_nonneg hr (mesh_nonneg _)) (h i) hu).trans_lt hi

theorem prop_dW (i : ℕ) : HSFormal.prop (W n i).d (cW i) (cW i) ≤
    ENNReal.ofReal ((1 / 2) * HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i)) := by
  rw [one_div_mul_eq_div]; exact HSFormal.Cubical.BasedComplex.torusCP.prop_d_le 16 (HSFormal.germMesh i) n

theorem d_buf : HSFormal.PropTendstoOn d.bufW (fun i ↦ (W n i).d) d.labW d.labW :=
  d.propTendstoOn_bufW_of_prop (by norm_num) fun i ↦ prop_dW i

theorem phi_buf : HSFormal.PropTendstoOn d.bufW (fun i ↦ (HSFormal.Cubical.BasedComplex.torusCP.duality (HSFormal.germMesh i) n).hom.f)
    d.labW d.labW :=
  d.propTendstoOn_bufW_of_prop (r := 1 / 2) (by norm_num) fun i ↦ by
    rw [one_div_mul_eq_div]; exact (HSFormal.Cubical.BasedComplex.torusCP.propLE 16 (HSFormal.germMesh i) n).hom

theorem inv_buf : HSFormal.PropTendstoOn d.bufW (fun i ↦ (HSFormal.Cubical.BasedComplex.torusCP.duality (HSFormal.germMesh i) n).inv.f)
    d.labW d.labW :=
  d.propTendstoOn_bufW_of_prop (r := 1 / 2) (by norm_num) fun i ↦ by
    rw [one_div_mul_eq_div]; exact (HSFormal.Cubical.BasedComplex.torusCP.propLE 16 (HSFormal.germMesh i) n).inv

theorem homInv_buf : HSFormal.PropTendstoOn d.bufW (fun i ↦ (HSFormal.Cubical.BasedComplex.torusCP.duality (HSFormal.germMesh i) n).homInv.h)
    d.labW d.labW :=
  d.propTendstoOn_bufW_of_prop (r := 1) (by norm_num) fun i ↦ by
    rw [one_mul]; exact (HSFormal.Cubical.BasedComplex.torusCP.propLE 16 (HSFormal.germMesh i) n).homInv

theorem invHom_buf : HSFormal.PropTendstoOn d.bufW (fun i ↦ (HSFormal.Cubical.BasedComplex.torusCP.duality (HSFormal.germMesh i) n).invHom.h)
    d.labW d.labW :=
  d.propTendstoOn_bufW_of_prop (r := 1) (by norm_num) fun i ↦ by
    rw [one_mul]; exact (HSFormal.Cubical.BasedComplex.torusCP.propLE 16 (HSFormal.germMesh i) n).invHom

theorem phiW_dist {i : ℕ} {y x : (W n i).X} (h : (HSFormal.Cubical.BasedComplex.torusCP.duality (HSFormal.germMesh i) n).hom.f y x ≠ 0) :
    dist (cW i y) (cW i x) ≤ HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i) / 2 :=
  dist_of_prop_le (by linarith [mesh_nonneg (HSFormal.germMesh i)]) (HSFormal.Cubical.BasedComplex.torusCP.propLE 16 (HSFormal.germMesh i) n).hom h

theorem a_buf : HSFormal.GraphTendsto d.bufW (fun i g ↦ d.π i g) (fun i g ↦ (d.aI i g).f) d.labW d.labW := by
  refine (d.graphTendsto_buf (fun i ↦ cW i) (fun i ↦ cW i) _ (fun i g ↦ d.rep i g)
    fun δ hδ ↦ ?_).congr (funext₂ fun i g ↦ d.χ_rep i g) rfl
  filter_upwards [d.tendsto_RA_germ.eventually (gt_mem_nhds hδ), d.eventually_good_germ]
    with i hi hG g y x _ hu
  exact (d.aI_dist hG hu).trans_lt hi

theorem hatT_rep_one_val (i : ℕ) {g : d.G i} (hg : g = 1) (x : Fin n → AddCircle (16 : ℝ)) :
    d.hatT (d.rep i g).val x = x := by
  rw [hg, rep_one, HSFormal.PadicTail.val_one, hatT_zero]

theorem norm_le_half_of_bufPt {x : Fin n → AddCircle (16 : ℝ)} (hx : d.bufPt x) :
    ‖HSFormal.Cubical.BasedComplex.liftVec 16 x‖ ≤ 1 / 2 := by
  linarith [d.norm_liftVec_of_bufPt hx, d.ρ_add_two_D_lt]

theorem B_buf : HSFormal.GraphTendsto d.bufW (fun i q ↦ d.π i (q.1 * q.2)) (fun i q ↦ (d.BI i q).h)
    d.labW d.labW := by
  refine (d.graphTendsto_buf (fun i ↦ cW i) (fun i ↦ cW i) _ (fun i q ↦ d.rep i (q.1 * q.2))
    fun δ hδ ↦ ?_).congr (funext₂ fun i q ↦ d.χ_rep i _) rfl
  obtain ⟨δ₁, -, hev⟩ := d.eventually_B_params hδ
  filter_upwards [hev] with i ⟨hG, h₁, _, h₃⟩ q y x hx hu
  have := d.BT_inner hG _ _ _ (d.cocycle i q.1 q.2).val_mem (d.rep_add_rep i q.1 q.2)
    (d.BI_ne_zero hG hu) (d.norm_le_half_of_bufPt hx)
  have := d.hatModulus_mono (norm_nonneg _) (h₃ q.1 q.2 _ (by
    linarith [d.norm_le_half_of_bufPt hx]))
  linarith

theorem U_buf : HSFormal.GraphTendsto d.bufW (fun _ (_ : d.G _) ↦ (1 : d.Cp)) (fun i g ↦ (d.UI i g).h)
    d.labW d.labW := by
  refine (d.graphTendsto_buf (fun i ↦ cW i) (fun i ↦ cW i) _ (fun _ _ ↦ 1)
    fun δ hδ ↦ ?_).congr (funext₂ fun _ _ ↦ map_one _) rfl
  filter_upwards [d.tendsto_TU_germ.eventually (gt_mem_nhds hδ), d.eventually_good_germ]
    with i hi hG g y x _ hu
  rw [HSFormal.PadicTail.val_one, hatT_zero]
  exact (d.UI_dist hG hu).trans_lt hi

theorem l2_cW_le_of_bufPt {i : ℕ} {x : (W n i).X} (hx : d.bufW i x) :
    l2 (cW i x) 0 ≤ d.ρ + 2 * d.D := by
  rw [← norm_liftVec_eq]; exact d.norm_liftVec_of_bufPt hx

theorem V_term₂_dist {i : ℕ} (hG : d.Good (HSFormal.germMesh i)) {g : d.G i} {δ δ₃ : ℝ} (hδ : 0 < δ)
    (hδB' : √n * (d.RA (HSFormal.germMesh i) * HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i)) < 1 / 32)
    (hωRAδ : d.hatModulus (d.RA (HSFormal.germMesh i) * HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i)) < δ / 4)
    (hTU : ((d.TU (HSFormal.germMesh i) : ℝ) + 1) * HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i) < δ / 4) (hδ₃ : δ₃ ≤ δ / 4)
    (hdisp : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 2 →
      ‖d.chartAct (d.cocycle i g g⁻¹).val v - v‖ < δ₃)
    {y x l : (W n i).X} (hx : d.bufW i x) (hU : (d.UI i g).h y l ≠ 0)
    (hb : (d.aI i g⁻¹).f x l ≠ 0) : dist (cW i y) (d.hatT (d.rep i g).val (cW i x)) < δ := by
  have hρ := d.ρ_lt.trans d.ρplus_lt
  have hD := d.D_lt
  have hx2 := d.l2_cW_le_of_bufPt hx
  have e₁ := d.UI_dist hG hU
  have e₂ := d.aI_dist hG hb
  have hl : ‖HSFormal.Cubical.BasedComplex.liftVec 16 (cW i l)‖ ≤ 1 / 2 := by
    rw [norm_liftVec_eq]
    have h₁ := l2_triangle (cW i l) (d.hatT (d.rep i g⁻¹).val (cW i l)) 0
    have h₂ := l2_triangle (d.hatT (d.rep i g⁻¹).val (cW i l)) (cW i x) 0
    have h₃ := d.l2_hatT_le (d.rep i g⁻¹).val_mem (cW i l)
    have h₄ := l2_le_sqrt_mul_dist (d.hatT (d.rep i g⁻¹).val (cW i l)) (cW i x)
    have h₅ : √n * dist (d.hatT (d.rep i g⁻¹).val (cW i l)) (cW i x) ≤
        √n * (d.RA (HSFormal.germMesh i) * HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i)) := by
      rw [dist_comm]; gcongr
    have h₆ := l2_comm (cW i l) (d.hatT (d.rep i g⁻¹).val (cW i l))
    linarith
  have hcomp := d.hatT_hatT_of_le (d.rep i g).val_mem (d.rep i g⁻¹).val_mem
    (d.cocycle i g g⁻¹).val_mem (d.rep_add_rep i g g⁻¹) hl
  rw [d.hatT_rep_one_val i (mul_inv_cancel g)] at hcomp
  set w := toTorus (d.chartAct (d.cocycle i g g⁻¹).val (HSFormal.Cubical.BasedComplex.liftVec 16 (cW i l)))
  have e₃ : dist w (cW i l) < δ₃ :=
    (d.dist_toTorus_chartAct_le _ (cW i l)).trans_lt (hdisp _ (by linarith))
  have e₄ := d.dist_hatT_le_hatModulus (d.rep i g).val_mem e₂
  rw [hcomp] at e₄
  have h₇ := dist_triangle4 (cW i y) (cW i l) w (d.hatT (d.rep i g).val (cW i x))
  have h₈ := dist_comm w (cW i l)
  have h₉ := dist_comm (d.hatT (d.rep i g).val (cW i x)) w
  linarith

theorem V_term₁_dist {i : ℕ} (hG : d.Good (HSFormal.germMesh i)) {g : d.G i} {δ δ₁ δ₂ : ℝ}
    (hω₂ : d.hatModulus δ₂ ≤ δ / 2) (hω₁ : d.hatModulus δ₁ ≤ δ₂ / 3)
    (hδB : d.δB (HSFormal.germMesh i) < δ₂ / 3) (hδB' : √n * d.δB (HSFormal.germMesh i) < 1 / 32)
    (hRAδ : d.RA (HSFormal.germMesh i) * HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i) < δ / 2)
    (hη : HSFormal.Cubical.BasedComplex.mesh 16 (HSFormal.germMesh i) < 2 * δ₂ / 3)
    (hdisp : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 2 →
      ‖d.chartAct (d.cocycle i g⁻¹ g).val v - v‖ < δ₁)
    {y x κ l : (W n i).X} (hx : d.bufW i x) (hT : (d.TI i g).h x κ ≠ 0)
    (ha : (d.aI i g).f y l ≠ 0) (hφ : (phiI n i).f l κ ≠ 0) :
    dist (cW i y) (d.hatT (d.rep i g).val (cW i x)) < δ := by
  have hρ := d.ρ_lt.trans d.ρplus_lt
  have hD := d.D_lt
  have hx2 := d.l2_cW_le_of_bufPt hx
  rw [TI_h] at hT
  have hBT := d.BI_ne_zero (q := (g⁻¹, g)) hG hT
  have hl2 := d.BT_l2 hG _ _ _ hBT
  have hκ : ‖HSFormal.Cubical.BasedComplex.liftVec 16 (cW i κ)‖ ≤ 1 / 2 := by
    rw [norm_liftVec_eq]
    have h₁ := l2_triangle (cW i κ) (cW i x) 0
    have h₂ := l2_comm (cW i x) (cW i κ)
    linarith
  have hin := d.BT_inner hG _ _ _ (d.cocycle i g⁻¹ g).val_mem (d.rep_add_rep i g⁻¹ g) hBT hκ
  rw [d.hatT_rep_one_val i (inv_mul_cancel g)] at hin
  have hωd := d.hatModulus_mono (norm_nonneg _) (hdisp _ (by linarith)).le
  have e₁ := d.aI_dist hG ha
  have e₂ := phiW_dist hφ
  have hlx : dist (cW i l) (cW i x) ≤ δ₂ := by
    have h₁ := dist_triangle (cW i l) (cW i κ) (cW i x)
    have h₂ := dist_comm (cW i x) (cW i κ)
    linarith
  have e₃ := d.dist_hatT_le_hatModulus (d.rep i g).val_mem hlx
  have h₄ := dist_triangle (cW i y) (d.hatT (d.rep i g).val (cW i l))
    (d.hatT (d.rep i g).val (cW i x))
  linarith

theorem TI_ne_zero_of {i : ℕ} {g : d.G i} {κ x : (W n i).X} {c : ℚ}
    (h : (-(c • ((d.TI i g).hᵀ * (W n i).sgn))) κ x ≠ 0) : (d.TI i g).h x κ ≠ 0 := by
  intro h0
  apply h
  rw [Matrix.neg_apply, Matrix.smul_apply, HSFormal.Cubical.BasedComplex.sgn, mul_diagonal, transpose_apply, h0, zero_mul, smul_zero, neg_zero]

theorem V_buf : HSFormal.GraphTendsto d.bufW (fun i g ↦ d.π i g) (fun i g ↦ (d.VI i g).h) d.labW d.labW := by
  refine (d.graphTendsto_buf (fun i ↦ cW i) (fun i ↦ cW i) _ (fun i g ↦ d.rep i g)
    fun δ hδ ↦ ?_).congr (funext₂ fun i g ↦ d.χ_rep i g) rfl
  obtain ⟨δ₂, hδ₂, hω₂⟩ := d.exists_hatModulus_le (half_pos hδ)
  obtain ⟨δ₁, hδ₁, hω₁⟩ := d.exists_hatModulus_le (show 0 < δ₂ / 3 by positivity)
  have hδ₃ : 0 < min δ₁ (δ / 4) := lt_min hδ₁ (by positivity)
  have hB := tendsto_comp_germ d.tendsto_δB
  have hRA := d.tendsto_RA_germ
  have hωRA := d.tendsto_hatModulus (fun i ↦ d.RA_mul_nonneg _) hRA
  filter_upwards [d.eventually_good_germ, hB.eventually (gt_mem_nhds (show (0 : ℝ) < δ₂ / 3 by
      positivity)),
    (hB.const_mul √n).eventually (gt_mem_nhds (by simp : (√n * 0 : ℝ) < 1 / 32)),
    (hRA.const_mul √n).eventually (gt_mem_nhds (by simp : (√n * 0 : ℝ) < 1 / 32)),
    hRA.eventually (gt_mem_nhds (half_pos hδ)),
    hωRA.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity)),
    d.tendsto_TU_germ.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity)),
    tendsto_mesh_germ.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * δ₂ / 3 by positivity)),
    d.eventually_cocycle_chartAct_lt hδ₃]
    with i hG hδB hδB' hRA' hRAδ hωRAδ hTU hη hdisp g y x hx hu
  rw [VI_h, Matrix.add_apply] at hu
  by_cases h1 : (((d.aI i g).f * (phiI n i).f) * (-(((-(-1 : ℚ) ^ (n + 4)) •
      ((d.TI i g).hᵀ * (W n i).sgn))))) y x = 0
  · rw [h1, zero_add] at hu
    obtain ⟨l, hU, hb⟩ := exists_mul_apply_ne_zero hu
    rw [transpose_apply] at hb
    exact d.V_term₂_dist hG hδ hRA' hωRAδ hTU (min_le_right _ _) (hdisp g g⁻¹) hx hU hb
  · obtain ⟨κ, haφ, hK⟩ := exists_mul_apply_ne_zero h1
    obtain ⟨l, ha, hφ⟩ := exists_mul_apply_ne_zero haφ
    exact d.V_term₁_dist hG hω₂ hω₁ hδB hδB' hRAδ hη
      (fun v hv ↦ (hdisp g⁻¹ g v hv).trans_le (min_le_left _ _)) hx (d.TI_ne_zero_of hK) ha hφ

end Buffered

section Far

variable [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M] [FirstCountableTopology M]

def farW (i : ℕ) (q : (W n i).X) : Prop :=
  (HSFormal.Cubical.BasedComplex.torus.geometry 16 (HSFormal.germMesh i) n).carrierFar {x | dist d.yS (d.torusLabel x) ≤ d.t} q.1

theorem isSub_farW (i : ℕ) : (W n i).IsSub (d.farW i) :=
  isSub_fst (HSFormal.Cubical.BasedComplex.Geometry.isSub_carrierFar _ _)

theorem farW_dist {i : ℕ} {q : (W n i).X} (h : d.farW i q) : d.t < dist d.yS (d.seqW.label i q) := by
  have := HSFormal.Cubical.BasedComplex.Geometry.center_notMem_of_carrierFar h
  rw [HSFormal.Cubical.BasedComplex.torus.geometry_center] at this
  exact not_le.mp this

theorem near_bufW : ∀ᶠ i in atTop, ∀ q, ¬d.farW i q → d.bufPt (cW i q) := by
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp d.uniformContinuous_torusLabel
    (d.u - d.t) (by linarith [d.t_lt_u])
  filter_upwards [tendsto_mesh_germ.eventually (gt_mem_nhds (show (0 : ℝ) < δ by linarith))]
    with i hi q hq
  obtain ⟨x, hx, hxK⟩ := Set.not_disjoint_iff.mp hq
  have h₁ := HSFormal.Cubical.BasedComplex.torus.dist_center_le_of_mem 16 (HSFormal.germMesh i) n hx
  have h₂ : dist (d.torusLabel (cW i q)) (d.torusLabel x) < d.u - d.t :=
    hf (by rw [dist_comm]; linarith [mesh_nonneg (HSFormal.germMesh i)])
  have h₃ := dist_triangle d.yS (d.torusLabel x) (d.torusLabel (cW i q))
  have h₄ : dist d.yS (d.torusLabel x) ≤ d.t := hxK
  change dist d.yS (d.torusLabel (cW i q)) ≤ d.u
  linarith [dist_comm (d.torusLabel (cW i q)) (d.torusLabel x)]

end Far

section Data

variable [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M] [FirstCountableTopology M]

theorem seqW_dimLE : d.seqW.DimLE (n + 4) := fun i ↦ HSFormal.Cubical.BasedComplex.torusCP.dimLE (HSFormal.germMesh i) n

def seqWDuality : d.seqW.SymDuality (n + 4) d.seqW_dimLE :=
  let e := HSFormal.Cubical.BasedComplex.torusCP.controlledDuality 16 n HSFormal.germMesh tendsto_germMesh d.torusLabel
    d.continuous_torusLabel
  HSFormal.Cubical.BasedComplex.ControlledSeq.SymDuality.ofSeq (fun i ↦ HSFormal.Cubical.BasedComplex.torusCP.duality (HSFormal.germMesh i) n) e.hom.tendsto
    e.inv.tendsto e.homInv.tendsto e.invHom.tendsto

theorem seqWDuality_hom (i : ℕ) : (d.seqWDuality.hom.f i) = (HSFormal.Cubical.BasedComplex.torusCP.duality (HSFormal.germMesh i) n).hom :=
  rfl

theorem unifProp_of_graphTendsto {J : ℕ → Type*} {θ : ∀ i, J i → d.Cp}
    {u : ∀ i, J i → Matrix (W n i).X (W n i).X ℚ}
    (h : HSFormal.GraphTendsto (fun _ _ ↦ True) θ u d.seqW.label d.seqW.label) :
    Tendsto (fun i ↦ ⨆ j, HSFormal.prop (u i j) (d.seqW.label i) (d.seqW.label i)) atTop (𝓝 0) :=
  tendsto_zero_of_le h fun i ↦ iSup_le fun j ↦ by
    have := graphPropOn_le_graphErr (buf := fun _ _ ↦ True) (θ := θ) (u := u)
      (a := d.seqW.label) (b := d.seqW.label) i j
    exact (propOn_true (u := u i j) (source := d.seqW.label i)
      (target := d.seqW.label i)).symm.le.trans this

end Data

structure ChainModelData (d : HSFormal.FixedData p n M) [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M]
    [FirstCountableTopology M] where
  
  ρ : ∀ i, (W n i).X → sphere (0 : EuclideanSpace ℂ (Fin d.m)) 1
  
  buf : ∀ i, (W n i).X → Prop
  
  far : ∀ i, (W n i).X → Prop
  [decFar : ∀ i, DecidablePred (far i)]
  isSub_far : ∀ i, (W n i).IsSub (far i)
  
  t : ℝ
  R_lt_t : d.R < t
  far_dist : ∀ i σ, far i σ → t < dist d.yS (d.seqW.label i σ)
  near_buf : ∀ᶠ i in atTop, ∀ σ, ¬far i σ → buf i σ
  d_buf : HSFormal.PropTendstoOn buf (fun i ↦ (W n i).d) (fun i σ ↦ (ρ i σ, d.seqW.label i σ))
    (fun i σ ↦ (ρ i σ, d.seqW.label i σ))
  φ_buf : HSFormal.PropTendstoOn buf (fun i ↦ (d.seqWDuality.hom.f i).f)
    (fun i σ ↦ (ρ i σ, d.seqW.label i σ)) (fun i σ ↦ (ρ i σ, d.seqW.label i σ))
  b_buf : HSFormal.PropTendstoOn buf (fun i ↦ (d.seqWDuality.inv.f i).f)
    (fun i σ ↦ (ρ i σ, d.seqW.label i σ)) (fun i σ ↦ (ρ i σ, d.seqW.label i σ))
  homInv_buf : HSFormal.PropTendstoOn buf (fun i ↦ (d.seqWDuality.homInv.h i).h)
    (fun i σ ↦ (ρ i σ, d.seqW.label i σ)) (fun i σ ↦ (ρ i σ, d.seqW.label i σ))
  invHom_buf : HSFormal.PropTendstoOn buf (fun i ↦ (d.seqWDuality.invHom.h i).h)
    (fun i σ ↦ (ρ i σ, d.seqW.label i σ)) (fun i σ ↦ (ρ i σ, d.seqW.label i σ))
  
  a : ∀ i, d.G i → HSFormal.Cubical.BasedComplex.Hom (W n i) (W n i)
  a_one : ∀ i, a i 1 = Hom.id (W n i)
  
  a_z : ∀ i g, (a i g).f *ᵥ HSFormal.Cubical.BasedComplex.torusCP.z (HSFormal.germMesh i) n = HSFormal.Cubical.BasedComplex.torusCP.z (HSFormal.germMesh i) n
  a_f : Tendsto (fun i ↦ ⨆ g, HSFormal.prop (a i g).f (d.seqW.label i) (d.seqW.label i)) atTop (𝓝 0)
  a_buf : HSFormal.GraphTendsto buf (fun i g ↦ d.π i g) (fun i g ↦ (a i g).f)
    (fun i σ ↦ (ρ i σ, d.seqW.label i σ)) (fun i σ ↦ (ρ i σ, d.seqW.label i σ))
  
  B : ∀ i (gh : d.G i × d.G i), HSFormal.Cubical.BasedComplex.Htpy ((a i gh.1).comp (a i gh.2)) (a i (gh.1 * gh.2))
  B_f : Tendsto (fun i ↦ ⨆ gh, HSFormal.prop (B i gh).h (d.seqW.label i) (d.seqW.label i)) atTop (𝓝 0)
  B_buf : HSFormal.GraphTendsto buf (fun i gh ↦ d.π i (gh.1 * gh.2)) (fun i gh ↦ (B i gh).h)
    (fun i σ ↦ (ρ i σ, d.seqW.label i σ)) (fun i σ ↦ (ρ i σ, d.seqW.label i σ))
  
  U : ∀ i (g : d.G i), HSFormal.Cubical.BasedComplex.Htpy (((a i g).comp (d.seqWDuality.hom.f i)).comp
    ((a i g).dual (n + 4) (d.seqW_dimLE i) (d.seqW_dimLE i))) (d.seqWDuality.hom.f i)
  U_f : Tendsto (fun i ↦ ⨆ g, HSFormal.prop (U i g).h (d.seqW.label i) (d.seqW.label i)) atTop (𝓝 0)
  U_buf : HSFormal.GraphTendsto buf (fun _ (_ : d.G _) ↦ (1 : d.Cp)) (fun i g ↦ (U i g).h)
    (fun i σ ↦ (ρ i σ, d.seqW.label i σ)) (fun i σ ↦ (ρ i σ, d.seqW.label i σ))
  
  V : ∀ i (g : d.G i), HSFormal.Cubical.BasedComplex.Htpy ((a i g).comp (d.seqWDuality.hom.f i))
    ((d.seqWDuality.hom.f i).comp ((a i g⁻¹).dual (n + 4) (d.seqW_dimLE i) (d.seqW_dimLE i)))
  V_f : Tendsto (fun i ↦ ⨆ g, HSFormal.prop (V i g).h (d.seqW.label i) (d.seqW.label i)) atTop (𝓝 0)
  V_buf : HSFormal.GraphTendsto buf (fun i g ↦ d.π i g) (fun i g ↦ (V i g).h)
    (fun i σ ↦ (ρ i σ, d.seqW.label i σ)) (fun i σ ↦ (ρ i σ, d.seqW.label i σ))

variable [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M] [FirstCountableTopology M] [T2Space M]

open scoped Classical in

def chainModelData : ChainModelData d where
  ρ := d.rhoW
  buf := d.bufW
  far := d.farW
  isSub_far := d.isSub_farW
  t := d.t
  R_lt_t := d.R_lt_t
  far_dist _ _ h := d.farW_dist h
  near_buf := d.near_bufW
  d_buf := d.d_buf
  φ_buf := d.phi_buf
  b_buf := d.inv_buf
  homInv_buf := d.homInv_buf
  invHom_buf := d.invHom_buf
  a := d.aI
  a_one := d.aI_one
  a_z := d.aI_z
  a_f := d.unifProp_of_graphTendsto d.graphTendsto_aI
  a_buf := d.a_buf
  B := d.BI
  B_f := d.unifProp_of_graphTendsto d.graphTendsto_BI
  B_buf := d.B_buf
  U := d.UI
  U_f := d.unifProp_of_graphTendsto d.graphTendsto_UI
  U_buf := d.U_buf
  V := d.VI
  V_f := d.unifProp_of_graphTendsto d.graphTendsto_VI
  V_buf := d.V_buf

theorem seqW_label_germ (i : ℕ) (σ : (W n i).X) :
    d.seqW.label i σ = d.fhatS (HSFormal.germCollapse n (HSFormal.Cubical.BasedComplex.torus.center 16 (HSFormal.germMesh i) n σ.1)) :=
  (d.fhatS_germCollapse _).symm

end HSFormal.FixedData
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

section -- HSFormal.Prop92
namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2

noncomputable section

namespace HSFormal.Prop92




open Filter Matrix CategoryTheory CategoryTheory.Limits Metric HSFormal.LTheory
  HSFormal.Compression HSFormal.AsymptoticObject HSFormal.Cubical HSFormal.Cubical.BasedComplex
open scoped ENNReal Topology Pointwise

section Bx

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) {X : Type} [MulAction H X] [PseudoEMetricSpace X]
  {A B B' : HSFormal.Cubical.BasedComplex.ControlledSeq X}

def IsSeq (A B : HSFormal.Cubical.BasedComplex.ControlledSeq X) (g : ∀ i, G i) (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) :
    Prop :=
  Tendsto (fun i ↦ HSFormal.graphProp (π i (g i)) (u i) (A.label i) (B.label i)) atTop (𝓝 0)

variable {π}

namespace IsSeq

variable {g g' : ∀ i, G i} {u u' : ∀ i, Matrix (B.C i).X (A.C i).X ℚ}

theorem block (hu : IsSeq π A B g u) (r r' : ℤ) :
    AsymptoticObject.IsGraphType (M := A.obj π r) (N := B.obj π r') g (fun i ↦ Cubical.BasedComplex.blockMat (u i) r r') :=
  tendsto_zero_of_le hu fun _ ↦ graphProp_submatrix_le _ _ _

theorem add (hu : IsSeq π A B g u) (hu' : IsSeq π A B g u') :
    IsSeq π A B g (fun i ↦ u i + u' i) :=
  tendsto_zero_of_le (by simpa using hu.max hu') fun _ ↦ graphProp_add_le _

theorem neg (hu : IsSeq π A B g u) : IsSeq π A B g (fun i ↦ -u i) := by
  simpa [IsSeq] using hu

theorem sub (hu : IsSeq π A B g u) (hu' : IsSeq π A B g u') :
    IsSeq π A B g (fun i ↦ u i - u' i) := by
  simpa [sub_eq_add_neg] using hu.add hu'.neg

theorem smul (c : ℚ) (hu : IsSeq π A B g u) : IsSeq π A B g (fun i ↦ c • u i) :=
  tendsto_zero_of_le hu fun _ ↦ graphProp_smul_le _ c

theorem congr (hu : IsSeq π A B g u) (hg : ∀ i, g i = g' i) (hu' : ∀ i, u i = u' i) :
    IsSeq π A B g' u' := by
  rwa [← funext hg, ← funext hu']

variable [IsIsometricSMul H X]

theorem mul {v : ∀ i, Matrix (B'.C i).X (B.C i).X ℚ} (hu : IsSeq π A B g u)
    (hv : IsSeq π B B' g' v) : IsSeq π A B' (fun i ↦ g' i * g i) (fun i ↦ v i * u i) :=
  tendsto_zero_of_le (by simpa using Filter.Tendsto.add hu hv) fun i ↦ by
    rw [map_mul]; exact graphProp_mul_le _ _ _ _ _ _ _

theorem transpose (hu : IsSeq π A B g u) :
    IsSeq π B A (fun i ↦ (g i)⁻¹) (fun i ↦ (u i)ᵀ) := by
  simpa [IsSeq] using hu

end IsSeq

theorem isSeq_one {u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ} (hu : HSFormal.Cubical.BasedComplex.PropTendsto u A.label B.label) :
    IsSeq π A B 1 u := by
  simpa [IsSeq, HSFormal.Cubical.BasedComplex.PropTendsto] using hu

theorem IsSeq.toProp {u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ} (hu : IsSeq π A B 1 u) :
    HSFormal.Cubical.BasedComplex.PropTendsto u A.label B.label := by
  simpa [IsSeq, HSFormal.Cubical.BasedComplex.PropTendsto] using hu

theorem isSeq_of_graphTendsto {J : ℕ → Type*} {τ : ∀ i, J i → G i}
    {u : ∀ i, J i → Matrix (B.C i).X (A.C i).X ℚ}
    (hu : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i j ↦ π i (τ i j)) u A.label B.label) (j : ∀ i, J i) :
    IsSeq π A B (fun i ↦ τ i (j i)) (fun i ↦ u i (j i)) :=
  tendsto_zero_of_le hu fun i ↦ (graphPropOn_true _).symm.le.trans
    (graphPropOn_le_graphErr (buf := fun _ _ ↦ True) (θ := fun i j ↦ π i (τ i j)) (u := u)
      (a := A.label) (b := B.label) i (j i))

variable [IsIsometricSMul H X] (Z : Set X)

variable (π) in

def bx (g : ∀ i, G i) (u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ) (hu : IsSeq π A B g u)
    (r r' : ℤ) : (A.extComplex π Z).X r ⟶ (B.extComplex π Z).X r' :=
  (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ (hu.block r r'))

variable {Z}
variable {g g' k : ∀ i, G i} {u u' : ∀ i, Matrix (B.C i).X (A.C i).X ℚ}

theorem bx_congr (hu : IsSeq π A B g u) (hu' : IsSeq π A B g' u') (hg : ∀ i, g i = g' i)
    (huu : ∀ i, u i = u' i) (r r' : ℤ) : bx π Z g u hu r r' = bx π Z g' u' hu' r r' := by
  obtain rfl := funext hg
  obtain rfl := funext huu
  rfl

theorem bx_comp {v : ∀ i, Matrix (B'.C i).X (B.C i).X ℚ} (hu : IsSeq π A B g u)
    (hv : IsSeq π B B' g' v) (hk : ∀ i, g' i * g i = k i) (hvu : IsSeq π A B' k fun i ↦ v i * u i)
    {r r' r'' : ℤ} (h : ∀ i κ σ, u i κ σ ≠ 0 → ((A.C i).deg σ : ℤ) = r → ((B.C i).deg κ : ℤ) = r') :
    bx π Z g u hu r r' ≫ bx π Z g' v hv r' r'' = bx π Z k (fun i ↦ v i * u i) hvu r r'' := by
  obtain rfl := funext hk
  change (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ (hu.block r r')) ≫
      (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g' _ (hv.block r' r'')) =
    (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom (fun i ↦ g' i * g i) _ (hvu.block r r''))
  rw [← Functor.map_comp, sheetHom_comp]
  congr 1
  exact HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    simp only [sheetHom_val]
    rw [Cubical.BasedComplex.blockMat_mul _ _ (h i)]

theorem bx_comp' {v : ∀ i, Matrix (B'.C i).X (B.C i).X ℚ} (hu : IsSeq π A B g u)
    (hv : IsSeq π B B' g' v) {r r' r'' : ℤ}
    (h : ∀ i κ σ, u i κ σ ≠ 0 → ((A.C i).deg σ : ℤ) = r → ((B.C i).deg κ : ℤ) = r') :
    bx π Z g u hu r r' ≫ bx π Z g' v hv r' r'' =
      bx π Z (fun i ↦ g' i * g i) (fun i ↦ v i * u i) (hu.mul hv) r r'' :=
  bx_comp hu hv (fun _ ↦ rfl) _ h

theorem bx_comp1 {v : ∀ i, Matrix (B'.C i).X (B.C i).X ℚ} (hu : IsSeq π A B 1 u)
    (hv : IsSeq π B B' 1 v) {r r' r'' : ℤ}
    (h : ∀ i κ σ, u i κ σ ≠ 0 → ((A.C i).deg σ : ℤ) = r → ((B.C i).deg κ : ℤ) = r') :
    bx π Z 1 u hu r r' ≫ bx π Z 1 v hv r' r'' =
      bx π Z 1 (fun i ↦ v i * u i) ((hu.mul hv).congr (fun _ ↦ one_mul _) fun _ ↦ rfl) r r'' :=
  bx_comp hu hv (fun _ ↦ one_mul _) _ h

theorem bx_comp_left {v : ∀ i, Matrix (B'.C i).X (B.C i).X ℚ} (hu : IsSeq π A B 1 u)
    (hv : IsSeq π B B' g' v) {r r' r'' : ℤ}
    (h : ∀ i κ σ, u i κ σ ≠ 0 → ((A.C i).deg σ : ℤ) = r → ((B.C i).deg κ : ℤ) = r') :
    bx π Z 1 u hu r r' ≫ bx π Z g' v hv r' r'' =
      bx π Z g' (fun i ↦ v i * u i) ((hu.mul hv).congr (fun _ ↦ mul_one _) fun _ ↦ rfl) r r'' :=
  bx_comp hu hv (fun _ ↦ mul_one _) _ h

theorem bx_comp_right {v : ∀ i, Matrix (B'.C i).X (B.C i).X ℚ} (hu : IsSeq π A B g u)
    (hv : IsSeq π B B' 1 v) {r r' r'' : ℤ}
    (h : ∀ i κ σ, u i κ σ ≠ 0 → ((A.C i).deg σ : ℤ) = r → ((B.C i).deg κ : ℤ) = r') :
    bx π Z g u hu r r' ≫ bx π Z 1 v hv r' r'' =
      bx π Z g (fun i ↦ v i * u i) ((hu.mul hv).congr (fun _ ↦ one_mul _) fun _ ↦ rfl) r r'' :=
  bx_comp hu hv (fun _ ↦ one_mul _) _ h

theorem bx_add (hu : IsSeq π A B g u) (hu' : IsSeq π A B g u') (r r' : ℤ) :
    bx π Z g u hu r r' + bx π Z g u' hu' r r' = bx π Z g _ (hu.add hu') r r' := by
  change (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ (hu.block r r')) +
      (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ (hu'.block r r')) =
    (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ ((hu.add hu').block r r'))
  rw [← Functor.map_add, sheetHom_add]
  rfl

theorem bx_sub (hu : IsSeq π A B g u) (hu' : IsSeq π A B g u') (r r' : ℤ) :
    bx π Z g u hu r r' - bx π Z g u' hu' r r' = bx π Z g _ (hu.sub hu') r r' := by
  change (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ (hu.block r r')) -
      (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ (hu'.block r r')) =
    (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ ((hu.sub hu').block r r'))
  rw [← Functor.map_sub, sheetHom_sub]
  rfl

theorem bx_neg (hu : IsSeq π A B g u) (r r' : ℤ) :
    -bx π Z g u hu r r' = bx π Z g _ hu.neg r r' := by
  change -(AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ (hu.block r r')) =
    (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ (hu.neg.block r r'))
  rw [← Functor.map_neg]
  congr 1
  exact HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    rw [HSFormal.AsymptoticObject.neg_val, sheetHom_val, sheetHom_val, ← sheet_neg]
    rfl

theorem bx_smul (c : ℚ) (hu : IsSeq π A B g u) (r r' : ℤ) :
    c • bx π Z g u hu r r' = bx π Z g _ (hu.smul c) r r' := by
  change c • (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ (hu.block r r')) =
    (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ ((hu.smul c).block r r'))
  rw [← Functor.map_smul, sheetHom_smul]
  rfl

theorem bx_eq_zero_of_deg (hu : IsSeq π A B g u) {r r' : ℤ}
    (h : ∀ i κ σ, ((A.C i).deg σ : ℤ) = r → ((B.C i).deg κ : ℤ) = r' → u i κ σ = 0) :
    bx π Z g u hu r r' = 0 := by
  change (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ (hu.block r r')) = 0
  rw [← (AsymptoticObject.extFunctor π Z).map_zero]
  congr 1
  exact HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    rw [sheetHom_val, Cubical.BasedComplex.blockMat_eq_zero (h i), sheet_zero, HSFormal.AsymptoticObject.zero_val]

theorem bx_one (r : ℤ) :
    bx π Z 1 (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ)) (isSeq_one HSFormal.Cubical.BasedComplex.PropTendsto.one) r r =
      𝟙 _ := by
  rw [bx]
  refine Eq.trans ?_ ((AsymptoticObject.extFunctor π Z).map_id _)
  congr 1
  exact HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    rw [sheetHom_val, Cubical.BasedComplex.blockMat_one, Pi.one_apply, sheet_one_one]
    rfl

theorem bx_congr_block (hu : IsSeq π A B g u) (hu' : IsSeq π A B g' u') (hg : ∀ i, g i = g' i)
    {r r' : ℤ}
    (h : ∀ i κ σ, ((A.C i).deg σ : ℤ) = r → ((B.C i).deg κ : ℤ) = r' → u i κ σ = u' i κ σ) :
    bx π Z g u hu r r' = bx π Z g' u' hu' r r' := by
  obtain rfl := funext hg
  rw [bx, bx]
  congr 1
  exact HSFormal.AsymptoticObject.hom_ext fun i ↦ by
    rw [sheetHom_val, sheetHom_val]
    congr 1
    ext k' k
    exact h i _ _ ((HSFormal.Cubical.BasedComplex.cellEquiv (A.C i) r).symm k).2 ((HSFormal.Cubical.BasedComplex.cellEquiv (B.C i) r').symm k').2

theorem bx_units_smul (n : ℤˣ) (hu : IsSeq π A B g u) (r r' : ℤ) :
    n • bx π Z g u hu r r' = bx π Z g _ (hu.smul ((n : ℤ) : ℚ)) r r' := by
  rw [← bx_smul, Units.smul_def, Int.cast_smul_eq_zsmul]

theorem star_bx (hu : IsSeq π A B g u) (r r' : ℤ) :
    (LTheory.exteriorInvCat π Z).inv.star (bx π Z g u hu r r') =
      bx π Z (fun i ↦ (g i)⁻¹) (fun i ↦ (u i)ᵀ) hu.transpose r' r := by
  change (AsymptoticObject.extFunctor π Z).map (HSFormal.AsymptoticObject.transpose (AsymptoticObject.sheetHom g _ (hu.block r r'))) =
    (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom (fun i ↦ (g i)⁻¹) _ (hu.transpose.block r' r))
  rw [transpose_sheetHom]
  rfl

variable (Z) in
theorem extComplex_d (A : HSFormal.Cubical.BasedComplex.ControlledSeq X) (r r' : ℤ) :
    (A.extComplex π Z).d r r' = bx π Z 1 (fun i ↦ (A.C i).d) (isSeq_one A.tendsto_d) r r' :=
  rfl

variable (π Z) in
theorem extComplex_id (A : HSFormal.Cubical.BasedComplex.ControlledSeq X) (r : ℤ) :
    𝟙 ((A.extComplex π Z).X r) =
      bx π Z 1 (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ)) (isSeq_one HSFormal.Cubical.BasedComplex.PropTendsto.one) r r :=
  (bx_one r).symm

theorem dualComplex_extComplex_d {N : ℕ} (hN : A.DimLE N) (r r' : ℤ) :
    (Compression.dualComplex (LTheory.exteriorInvCat π Z).inv N (A.extComplex π Z)).d r r' =
      bx π Z 1 (fun i ↦ ((A.C i).dual N (hN i)).d)
        (isSeq_one (A := A) (B := A) (A.dual N hN).tendsto_d) (N - r) (N - r') := by
  erw [dualComplex_d, extComplex_d, star_bx, bx_units_smul]
  refine bx_congr_block _ _ (fun i ↦ by simp) fun i κ σ hσ hκ ↦ ?_
  have hle := hN i σ
  rw [dual_d_apply, Matrix.smul_apply, transpose_apply,
    Cubical.MatRealization.negOnePow_cast_eq (k := (A.C i).deg σ) (by omega), smul_eq_mul, mul_assoc]

end Bx

section MatEd

variable {X α β : Type*} [PseudoEMetricSpace X] {Z : Set X} {u v : Matrix β α ℚ}
  {source : α → X} {target : β → X}

theorem matEd_add_le :
    HSFormal.matEd Z (u + v) source target ≤ max (HSFormal.matEd Z u source target) (HSFormal.matEd Z v source target) :=
  matEd_le_iff.mpr fun b a h ↦ by
    by_cases hu : u b a = 0
    · have hv : v b a ≠ 0 := by simpa [hu] using h
      exact (infEDist_le_matEd hv).imp (le_max_of_le_right ·) (le_max_of_le_right ·)
    · exact (infEDist_le_matEd hu).imp (le_max_of_le_left ·) (le_max_of_le_left ·)

theorem matEd_submatrix_le {α' β' : Type*} (f : α' → α) (g : β' → β) :
    HSFormal.matEd Z (u.submatrix g f) (source ∘ f) (target ∘ g) ≤ HSFormal.matEd Z u source target :=
  matEd_le_iff.mpr fun _ _ h ↦ infEDist_le_matEd (u := u) (source := source) (target := target) h

variable {α β : ℕ → Type*} {u v : ∀ i, Matrix (β i) (α i) ℚ} {source : ∀ i, α i → X}
  {target : ∀ i, β i → X}

def ExtTendsto (Z : Set X) (u : ∀ i, Matrix (β i) (α i) ℚ) (source : ∀ i, α i → X)
    (target : ∀ i, β i → X) : Prop :=
  Tendsto (fun i ↦ HSFormal.matEd Z (u i) (source i) (target i)) atTop (𝓝 0)

namespace ExtTendsto

theorem add (hu : ExtTendsto Z u source target) (hv : ExtTendsto Z v source target) :
    ExtTendsto Z (fun i ↦ u i + v i) source target :=
  tendsto_zero_of_le (by simpa using hu.max hv) fun _ ↦ matEd_add_le

theorem neg (hu : ExtTendsto Z u source target) : ExtTendsto Z (fun i ↦ -u i) source target := by
  simpa [ExtTendsto, matEd_neg] using hu

theorem sub (hu : ExtTendsto Z u source target) (hv : ExtTendsto Z v source target) :
    ExtTendsto Z (fun i ↦ u i - v i) source target := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

theorem zero : ExtTendsto Z (fun i ↦ (0 : Matrix (β i) (α i) ℚ)) source target :=
  tendsto_zero_of_forall_eq_zero fun _ ↦ le_antisymm (matEd_le_iff.mpr fun _ _ h ↦ (h rfl).elim)
    bot_le

theorem congr (hu : ExtTendsto Z u source target) (h : ∀ i, u i = v i) :
    ExtTendsto Z v source target := by
  rwa [← funext h]

end ExtTendsto

end MatEd

section BxExt

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* H} {X : Type} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  {Z : Set X} {A B : HSFormal.Cubical.BasedComplex.ControlledSeq X} {g g' : ∀ i, G i} {u u' : ∀ i, Matrix (B.C i).X (A.C i).X ℚ}

theorem bx_eq_zero (hZ : ∀ h : H, h • Z = Z) (hu : IsSeq π A B g u)
    (h : ExtTendsto Z u A.label B.label) (r r' : ℤ) : bx π Z g u hu r r' = 0 := by
  change (AsymptoticObject.extFunctor π Z).map (AsymptoticObject.sheetHom g _ (hu.block r r')) = 0
  rw [extFunctor_map_eq_zero_iff]
  exact inIdeal_sheetHom hZ _ h fun i _ _ hcb ↦
    infEDist_le_matEd (u := u i) (source := A.label i) (target := B.label i) hcb

theorem bx_eq_bx (hZ : ∀ h : H, h • Z = Z) (hu : IsSeq π A B g u) (hu' : IsSeq π A B g u')
    (h : ExtTendsto Z (fun i ↦ u i - u' i) A.label B.label) (r r' : ℤ) :
    bx π Z g u hu r r' = bx π Z g u' hu' r r' := by
  rw [← sub_eq_zero, bx_sub]
  exact bx_eq_zero hZ _ h r r'

end BxExt

section Words

theorem restrict_mul {α : Type*} [Fintype α] [DecidableEq α] (far : α → Prop)
    [DecidablePred far] (u v : Matrix α α ℚ) :
    (v * u).submatrix (Subtype.val : {a // ¬far a} → α) (Subtype.val : {a // ¬far a} → α) =
      v.submatrix (Subtype.val : {a // ¬far a} → α) (Subtype.val : {a // ¬far a} → α) *
          u.submatrix (Subtype.val : {a // ¬far a} → α) (Subtype.val : {a // ¬far a} → α) +
        (v * (HSFormal.farProj far * u)).submatrix (Subtype.val : {a // ¬far a} → α)
          (Subtype.val : {a // ¬far a} → α) := by
  have h := one_sub_nearIncl_mul_nearProj (α := α) far
  simp only [← nearProj_mul_mul_nearIncl (P := fun a ↦ ¬far a) (Q := fun a ↦ ¬far a), ← h]
  simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
  abel

theorem restrict_one {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop) :
    (1 : Matrix α α ℚ).submatrix (Subtype.val : {a // P a} → α) (Subtype.val : {a // P a} → α) =
      1 :=
  submatrix_one _ Subtype.val_injective

variable {T Y : Type*} [PseudoEMetricSpace T] [PseudoMetricSpace Y] {y : Y} {R t : ℝ}

abbrev extSet (T : Type*) (y : Y) (R : ℝ) : Set (T × Y) := Set.univ ×ˢ {z | R ≤ dist y z}

theorem dist_ge_of_word {α β γ : Type*} [Fintype β] {u : Matrix β α ℚ} {v : Matrix γ β ℚ}
    {far : β → Prop} {fa : α → Y} {fb : β → Y} {fc : γ → Y}
    (hfar : ∀ b, far b → t < dist y (fb b))
    (hu : HSFormal.prop u fa fb < ENNReal.ofReal (t - R)) (hv : HSFormal.prop v fb fc < ENNReal.ofReal (t - R))
    {c : γ} {a : α} (h : (v * (HSFormal.farProj far * u)) c a ≠ 0) :
    R ≤ dist y (fa a) ∧ R ≤ dist y (fc c) := by
  classical
  obtain ⟨b, hvb, hb⟩ := exists_mul_apply_ne_zero h
  have hfb : far b ∧ u b a ≠ 0 := by
    by_contra hn
    refine hb ?_
    rw [HSFormal.farProj, diagonal_mul]
    by_cases hf : far b
    · have : u b a = 0 := by by_contra h'; exact hn ⟨hf, h'⟩
      simp [this]
    · simp [hf]
  have h₁ := hfar b hfb.1
  have h₂ : dist (fb b) (fa a) < t - R :=
    edist_lt_ofReal.mp ((edist_le_prop hfb.2).trans_lt hu)
  have h₃ : dist (fc c) (fb b) < t - R := edist_lt_ofReal.mp ((edist_le_prop hvb).trans_lt hv)
  constructor
  · have := dist_triangle y (fa a) (fb b)
    rw [dist_comm (fa a)] at this
    linarith
  · have := dist_triangle y (fc c) (fb b)
    linarith

theorem extTendsto_word {α : ℕ → Type*} [∀ i, Fintype (α i)] {u v : ∀ i, Matrix (α i) (α i) ℚ}
    {far : ∀ i, α i → Prop} {f : ∀ i, α i → Y} {ρ : ∀ i, α i → T} (hRt : R < t)
    (hfar : ∀ i b, far i b → t < dist y (f i b))
    (hu : Tendsto (fun i ↦ HSFormal.prop (u i) (f i) (f i)) atTop (𝓝 0))
    (hv : Tendsto (fun i ↦ HSFormal.prop (v i) (f i) (f i)) atTop (𝓝 0)) :
    ExtTendsto (extSet T y R)
      (fun i ↦ (v i * (HSFormal.farProj (far i) * u i)).submatrix (Subtype.val : {a // ¬far i a} → α i)
        (Subtype.val : {a // ¬far i a} → α i))
      (fun i (σ : {a // ¬far i a}) ↦ (ρ i σ.1, f i σ.1))
      (fun i (σ : {a // ¬far i a}) ↦ (ρ i σ.1, f i σ.1)) := by
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (t - R) := ENNReal.ofReal_pos.mpr (by linarith)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_order.1 hu).2 _ hpos, (tendsto_order.1 hv).2 _ hpos] with i hui hvi
  refine (le_antisymm (matEd_le_iff.mpr fun c a h ↦ ?_) bot_le).symm
  obtain ⟨ha, hc⟩ := dist_ge_of_word (hfar i) hui hvi h
  exact ⟨(infEDist_zero_of_mem (show (ρ i c.1, f i c.1) ∈ extSet T y R from ⟨trivial, hc⟩)).le,
    (infEDist_zero_of_mem (show (ρ i a.1, f i a.1) ∈ extSet T y R from ⟨trivial, ha⟩)).le⟩

theorem matEd_farProj_mul_le {α β : Type*} [Fintype α] {far : α → Prop} {u : Matrix α β ℚ}
    {fa : α → Y} {fb : β → Y} {Z₀ : Set Y} (hfar : ∀ a, far a → fa a ∈ Z₀) :
    HSFormal.matEd Z₀ (HSFormal.farProj far * u) fb fa ≤ HSFormal.prop u fb fa := by
  classical
  refine matEd_le_iff.mpr fun κ b h ↦ ?_
  have hκ : far κ ∧ u κ b ≠ 0 := by
    rw [HSFormal.farProj, diagonal_mul] at h
    by_cases hf : far κ
    · exact ⟨hf, by simpa [hf] using h⟩
    · simp [hf] at h
  have h0 : infEDist (fa κ) Z₀ = 0 := infEDist_zero_of_mem (hfar κ hκ.1)
  refine ⟨by rw [h0]; exact zero_le, ?_⟩
  calc infEDist (fb b) Z₀ ≤ infEDist (fa κ) Z₀ + edist (fb b) (fa κ) :=
        infEDist_le_infEDist_add_edist
    _ = edist (fa κ) (fb b) := by rw [h0, zero_add, edist_comm]
    _ ≤ HSFormal.prop u fb fa := edist_le_prop hκ.2

end Words

section ExtPoincare

variable {H : Type*} [Group H] {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* H) {X : Type} [MulAction H X] [PseudoEMetricSpace X] [IsIsometricSMul H X]
  (Z : Set X)

abbrev extInv : LTheory.InvFunctor (Cubical.asymptoticObjInvolution π X) (LTheory.exteriorInvCat π Z).inv :=
  (Cubical.asymptoticQuotInv π X).comp ((LTheory.supportKaroubiFiltration π Z).proj : LTheory.InvFunctor _ _)

variable {π Z} {A : HSFormal.Cubical.BasedComplex.ControlledSeq X} {N : ℕ}

abbrev dmat (hN : A.DimLE N) (φ : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom (A.dual N hN) A) (i : ℕ) :
    Matrix (A.C i).X (A.C i).X ℚ :=
  (φ.f i).f

theorem extInv_mapDual_dualityMap_f (hN : A.DimLE N) (φ : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom (A.dual N hN) A)
    (r : ℤ) :
    ((extInv π Z).mapDual (HSFormal.Cubical.BasedComplex.ControlledSeq.dualityMap π hN φ)).f r =
      bx π Z (A := A) (B := A) 1 (dmat hN φ) (isSeq_one φ.tendsto) (N - r) r := by
  rw [LTheory.InvFunctor.mapDual_f, HSFormal.Cubical.BasedComplex.ControlledSeq.dualityMap_f]
  rfl

theorem extInv_mapC_d (r r' : ℤ) :
    ((extInv π Z).mapC (A.toComplex π)).d r r' =
      bx π Z 1 (fun i ↦ (A.C i).d) (isSeq_one A.tendsto_d) r r' :=
  rfl

theorem extInv_mapC_id (r : ℤ) :
    𝟙 (((extInv π Z).mapC (A.toComplex π)).X r) =
      bx π Z 1 (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ)) (isSeq_one HSFormal.Cubical.BasedComplex.PropTendsto.one) r r :=
  (bx_one r).symm

theorem dualComplex_extInv_mapC_d (hN : A.DimLE N) (r r' : ℤ) :
    (Compression.dualComplex (LTheory.exteriorInvCat π Z).inv N ((extInv π Z).mapC (A.toComplex π))).d r r' =
      bx π Z 1 (fun i ↦ ((A.C i).dual N (hN i)).d)
        (isSeq_one (A := A) (B := A) (A.dual N hN).tendsto_d) (N - r) (N - r') :=
  dualComplex_extComplex_d hN r r'

theorem dualComplex_extInv_mapC_id (r : ℤ) :
    𝟙 ((Compression.dualComplex (LTheory.exteriorInvCat π Z).inv N ((extInv π Z).mapC (A.toComplex π))).X r) =
      bx π Z 1 (fun i ↦ (1 : Matrix (A.C i).X (A.C i).X ℚ)) (isSeq_one HSFormal.Cubical.BasedComplex.PropTendsto.one)
        (N - r) (N - r) :=
  (bx_one _).symm

theorem deg_dmat (hN : A.DimLE N) (φ : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom (A.dual N hN) A) {i : ℕ}
    {κ σ : (A.C i).X} (h : dmat hN φ i κ σ ≠ 0) :
    ((A.C i).deg κ : ℤ) = N - (A.C i).deg σ := by
  have h₁ := (φ.f i).deg0 κ σ h
  have := hN i σ
  change ((A.C i).deg κ : ℤ) = ((N - (A.C i).deg σ : ℕ) : ℤ) + 0 at h₁
  omega

theorem deg_dual_d (hN : A.DimLE N) {i : ℕ} {κ σ : (A.C i).X}
    (h : ((A.C i).dual N (hN i)).d κ σ ≠ 0) : ((A.C i).deg κ : ℤ) = (A.C i).deg σ + 1 := by
  have h₁ := ((A.C i).dual N (hN i)).d_deg κ σ h
  have := hN i σ
  have := hN i κ
  change N - (A.C i).deg σ = N - (A.C i).deg κ + 1 at h₁
  omega

structure ExtInverse (A : HSFormal.Cubical.BasedComplex.ControlledSeq X) (N : ℕ) (hN : A.DimLE N) (Z : Set X)
    (φ : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom (A.dual N hN) A) where
  b : ∀ i, Matrix (A.C i).X (A.C i).X ℚ
  b_deg : ∀ i, HSFormal.Cubical.BasedComplex.HasDeg (A.C i) ((A.C i).dual N (hN i)) 0 (b i)
  b_tendsto : HSFormal.Cubical.BasedComplex.PropTendsto b A.label A.label
  b_comm : ExtTendsto Z (fun i ↦ ((A.C i).dual N (hN i)).d * b i - b i * (A.C i).d)
    A.label A.label
  h₁ : ∀ i, Matrix (A.C i).X (A.C i).X ℚ
  h₁_deg : ∀ i, HSFormal.Cubical.BasedComplex.HasDeg ((A.C i).dual N (hN i)) ((A.C i).dual N (hN i)) 1 (h₁ i)
  h₁_tendsto : HSFormal.Cubical.BasedComplex.PropTendsto h₁ A.label A.label
  h₁_res : ExtTendsto Z (fun i ↦ b i * dmat hN φ i - 1 -
    (((A.C i).dual N (hN i)).d * h₁ i + h₁ i * ((A.C i).dual N (hN i)).d)) A.label A.label
  h₂ : ∀ i, Matrix (A.C i).X (A.C i).X ℚ
  h₂_deg : ∀ i, HSFormal.Cubical.BasedComplex.HasDeg (A.C i) (A.C i) 1 (h₂ i)
  h₂_tendsto : HSFormal.Cubical.BasedComplex.PropTendsto h₂ A.label A.label
  h₂_res : ExtTendsto Z (fun i ↦ dmat hN φ i * b i - 1 - ((A.C i).d * h₂ i + h₂ i * (A.C i).d))
    A.label A.label

namespace ExtInverse

variable {hN : A.DimLE N} {φ : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom (A.dual N hN) A} (E : ExtInverse A N hN Z φ)

include E in
theorem deg_h₁ {i : ℕ} {κ σ : (A.C i).X} (h : E.h₁ i κ σ ≠ 0) :
    ((A.C i).deg κ : ℤ) + 1 = (A.C i).deg σ := by
  have h₁ := E.h₁_deg i κ σ h
  have := hN i κ
  have := hN i σ
  change ((N - (A.C i).deg κ : ℕ) : ℤ) = ((N - (A.C i).deg σ : ℕ) : ℤ) + 1 at h₁
  omega

include E in
theorem deg_b {i : ℕ} {κ σ : (A.C i).X} (h : E.b i κ σ ≠ 0) :
    ((A.C i).deg κ : ℤ) = N - (A.C i).deg σ := by
  have h₁ := E.b_deg i κ σ h
  have := hN i κ
  change ((N - (A.C i).deg κ : ℕ) : ℤ) = (A.C i).deg σ + 0 at h₁
  omega

variable (hZ : ∀ h : H, h • Z = Z)

include hZ in

def ψ : A.extComplex π Z ⟶ Compression.dualComplex (LTheory.exteriorInvCat π Z).inv N (A.extComplex π Z) where
  f r := bx π Z 1 E.b (isSeq_one E.b_tendsto) r (N - r)
  comm' r r' (h : r' + 1 = r) := by
    erw [dualComplex_extComplex_d hN, extComplex_d, bx_comp1, bx_comp1]
    · exact bx_eq_bx hZ _ _ E.b_comm _ _
    · intro i κ σ hne hσ; have := (A.C i).d_deg κ σ hne; omega
    · intro i κ σ hne hσ; rw [E.deg_b hne, hσ]

theorem ψ_f (r : ℤ) : (E.ψ hZ).f r = bx π Z 1 E.b (isSeq_one E.b_tendsto) r (N - r) := rfl

include hZ in

def homotopy₂ :
    Homotopy (E.ψ hZ ≫ (extInv π Z).mapDual (HSFormal.Cubical.BasedComplex.ControlledSeq.dualityMap π hN φ)) (𝟙 _) where
  hom r r' := bx π Z 1 E.h₂ (isSeq_one E.h₂_tendsto) r r'
  zero r r' hrr' := bx_eq_zero_of_deg _ fun i κ σ hσ hκ ↦ by
    by_contra hne
    have := E.h₂_deg i κ σ hne
    exact hrr' (by change r + 1 = r'; omega)
  comm r := by
    erw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp), HomologicalComplex.comp_f,
      HomologicalComplex.id_f, ψ_f, extInv_mapDual_dualityMap_f]
    simp only [extComplex_d, extInv_mapC_d, extComplex_id]
    erw [bx_comp1, bx_comp1, bx_comp1, bx_add, bx_add]
    · refine bx_eq_bx hZ _ _ (E.h₂_res.congr fun i ↦ ?_) _ _
      abel
    · intro i κ σ hne hσ; have := E.h₂_deg i κ σ hne; omega
    · intro i κ σ hne hσ; have := (A.C i).d_deg κ σ hne; omega
    · intro i κ σ hne hσ; rw [E.deg_b hne, hσ]

include hZ in

def homotopy₁ :
    Homotopy ((extInv π Z).mapDual (HSFormal.Cubical.BasedComplex.ControlledSeq.dualityMap π hN φ) ≫ E.ψ hZ) (𝟙 _) where
  hom r r' := bx π Z 1 E.h₁ (isSeq_one E.h₁_tendsto) (N - r) (N - r')
  zero r r' hrr' := bx_eq_zero_of_deg _ fun i κ σ hσ hκ ↦ by
    by_contra hne
    have h₁ := E.h₁_deg i κ σ hne
    have := hN i κ
    have := hN i σ
    change ((N - (A.C i).deg κ : ℕ) : ℤ) = ((N - (A.C i).deg σ : ℕ) : ℤ) + 1 at h₁
    exact hrr' (by change r + 1 = r'; omega)
  comm r := by
    erw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp), HomologicalComplex.comp_f,
      HomologicalComplex.id_f, ψ_f, extInv_mapDual_dualityMap_f]
    simp (config := { dsimp := false, proj := false }) only [dualComplex_extComplex_d hN,
      dualComplex_extInv_mapC_d hN, dualComplex_extInv_mapC_id]
    (try erw [dualComplex_extComplex_d hN])
    erw [bx_comp1, bx_comp1, bx_comp1, bx_add, bx_add]
    · refine bx_eq_bx hZ _ _ (E.h₁_res.congr fun i ↦ ?_) _ _
      abel
    · intro i κ σ hne hσ; have := E.deg_h₁ hne; omega
    · intro i κ σ hne hσ; have := deg_dual_d hN hne; omega
    · intro i κ σ hne hσ; rw [deg_dmat hN φ hne, hσ]; ring

include E in

def toSymPoincare (π : ∀ i, G i →* H) (hZ : ∀ h : H, h • Z = Z) (hφ : HSFormal.Cubical.BasedComplex.ControlledSeq.IsSymm hN φ) :
    LTheory.SymPoincare (LTheory.exteriorInvCat π Z).inv N where
  C := (extInv π Z).mapC (A.toComplex π)
  p := 𝟙 _
  p_idem := Category.id_comp _
  support r hr := by
    rw [HomologicalComplex.id_f, extInv_mapC_id]
    exact bx_eq_zero_of_deg _ fun i κ σ hσ _ ↦ by exfalso; have := hN i σ; omega
  φ := (extInv π Z).mapDual (HSFormal.Cubical.BasedComplex.ControlledSeq.dualityMap π hN φ)
  φ_kar := by simp
  symm := by
    rw [LTheory.IsStrictSymm, LTheory.InvFunctor.transposeHom_mapDual]
    exact congrArg _ (HSFormal.Cubical.BasedComplex.ControlledSeq.isStrictSymm_dualityMap hφ)
  poincare := ⟨E.ψ hZ, by
      rw [dualHom_id, Category.id_comp]; exact Category.comp_id _,
      ⟨E.homotopy₂ hZ⟩,
    ⟨(E.homotopy₁ hZ).trans (Homotopy.ofEq (dualHom_id (LTheory.exteriorInvCat π Z).inv N _).symm)⟩⟩

theorem toSymPoincare_C (hφ : HSFormal.Cubical.BasedComplex.ControlledSeq.IsSymm hN φ) :
    (E.toSymPoincare π hZ hφ).C = A.extComplex π Z := rfl

theorem toSymPoincare_p (hφ : HSFormal.Cubical.BasedComplex.ControlledSeq.IsSymm hN φ) :
    (E.toSymPoincare π hZ hφ).p = 𝟙 (E.toSymPoincare π hZ hφ).C :=
  rfl

theorem toSymPoincare_φ_f (hφ : HSFormal.Cubical.BasedComplex.ControlledSeq.IsSymm hN φ) (r : ℤ) :
    (E.toSymPoincare π hZ hφ).φ.f r =
      bx π Z (A := A) (B := A) 1 (dmat hN φ) (isSeq_one φ.tendsto) (N - r) r :=
  extInv_mapDual_dualityMap_f hN φ r

end ExtInverse

end ExtPoincare

section Ind

variable {p : ℕ} (cd : HSFormal.ControlData p) {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  (π : ∀ i, G i →* cd.Cp) {A B : HSFormal.Cubical.BasedComplex.ControlledSeq cd.X}

theorem ind_map_bx {u : ∀ i, Matrix (B.C i).X (A.C i).X ℚ} (hu : IsSeq (HSFormal.scalarHom cd.Cp) A B 1 u)
    (r r' : ℤ) :
    (cd.ind π).F.map (bx (HSFormal.scalarHom cd.Cp) cd.Z 1 u hu r r') =
      bx π cd.Z 1 u (isSeq_one hu.toProp) r r' := by
  change (AsymptoticObject.extFunctor π cd.Z).map ((HSFormal.AsymptoticObject.freeSheet π).map
    (HSFormal.Cubical.BasedComplex.ControlledSeq.hom (HSFormal.scalarHom cd.Cp) u hu.toProp r r')) = _
  rw [HSFormal.Cubical.BasedComplex.ControlledSeq.freeSheet_map_hom]
  rfl

end Ind

theorem smul_Z₀ {p : ℕ} (cd : HSFormal.ControlData p) (h : cd.Cp) : h • cd.Z₀ = cd.Z₀ := by
  ext z; simp [Set.mem_smul_set]

def pairLabel {α : ℕ → Type*} {T Y : Type*} (ρ : ∀ i, α i → T) (f : ∀ i, α i → Y) (i : ℕ)
    (σ : α i) : T × Y :=
  (ρ i σ, f i σ)

def UnifPropTendsto {X : Type*} [PseudoEMetricSpace X] {α : ℕ → Type*} {J : ℕ → Type*}
    (u : ∀ i, J i → Matrix (α i) (α i) ℚ) (f : ∀ i, α i → X) : Prop :=
  Tendsto (fun i ↦ ⨆ j, HSFormal.prop (u i j) (f i) (f i)) atTop (𝓝 0)

theorem UnifPropTendsto.apply {X : Type*} [PseudoEMetricSpace X] {α : ℕ → Type*}
    {J : ℕ → Type*} {u : ∀ i, J i → Matrix (α i) (α i) ℚ} {f : ∀ i, α i → X}
    (hu : UnifPropTendsto u f) (j : ∀ i, J i) :
    Tendsto (fun i ↦ HSFormal.prop (u i (j i)) (f i) (f i)) atTop (𝓝 0) :=
  tendsto_zero_of_le hu fun i ↦ le_iSup (fun j ↦ HSFormal.prop (u i j) (f i) (f i)) (j i)

structure ChainModelInput {p : ℕ} (cd : HSFormal.ControlData p) {G : ℕ → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (G i)] (π : ∀ i, G i →* cd.Cp) where
  
  D : HSFormal.Cubical.BasedComplex.ControlledSeq (HSFormal.RoundSphere cd.n)
  dimLE : D.DimLE (cd.n + 4)
  
  duality : D.SymDuality (cd.n + 4) dimLE
  
  ρ : ∀ i, (D.C i).X → sphere (0 : EuclideanSpace ℂ (Fin cd.m)) 1
  
  buf : ∀ i, (D.C i).X → Prop
  
  far : ∀ i, (D.C i).X → Prop
  [decFar : ∀ i, DecidablePred (far i)]
  isSub_far : ∀ i, (D.C i).IsSub (far i)
  
  t : ℝ
  R_lt_t : cd.R < t
  far_dist : ∀ i σ, far i σ → t < dist cd.y (D.label i σ)
  near_buf : ∀ᶠ i in atTop, ∀ σ, ¬far i σ → buf i σ
  d_buf : HSFormal.PropTendstoOn buf (fun i ↦ (D.C i).d) (pairLabel ρ D.label) (pairLabel ρ D.label)
  φ_buf : HSFormal.PropTendstoOn buf (fun i ↦ (duality.hom.f i).f) (pairLabel ρ D.label)
    (pairLabel ρ D.label)
  b_buf : HSFormal.PropTendstoOn buf (fun i ↦ (duality.inv.f i).f) (pairLabel ρ D.label)
    (pairLabel ρ D.label)
  homInv_buf : HSFormal.PropTendstoOn buf (fun i ↦ (duality.homInv.h i).h) (pairLabel ρ D.label)
    (pairLabel ρ D.label)
  invHom_buf : HSFormal.PropTendstoOn buf (fun i ↦ (duality.invHom.h i).h) (pairLabel ρ D.label)
    (pairLabel ρ D.label)
  
  a : ∀ i, G i → Cubical.BasedComplex.Hom (D.C i) (D.C i)
  a_one : ∀ i, a i 1 = Cubical.BasedComplex.Hom.id (D.C i)
  a_f : UnifPropTendsto (fun i g ↦ (a i g).f) D.label
  a_buf : HSFormal.GraphTendsto buf (fun i g ↦ (π i g : cd.Cp)) (fun i g ↦ (a i g).f) (pairLabel ρ D.label)
    (pairLabel ρ D.label)
  
  B : ∀ i (gh : G i × G i), Cubical.BasedComplex.Htpy ((a i gh.1).comp (a i gh.2)) (a i (gh.1 * gh.2))
  B_f : UnifPropTendsto (fun i gh ↦ (B i gh).h) D.label
  B_buf : HSFormal.GraphTendsto buf (fun i gh ↦ (π i (gh.1 * gh.2) : cd.Cp)) (fun i gh ↦ (B i gh).h)
    (pairLabel ρ D.label) (pairLabel ρ D.label)
  
  V : ∀ i (g : G i), Cubical.BasedComplex.Htpy ((a i g).comp (duality.hom.f i))
    ((duality.hom.f i).comp ((a i g⁻¹).dual (cd.n + 4) (dimLE i) (dimLE i)))
  V_f : UnifPropTendsto (fun i g ↦ (V i g).h) D.label
  V_buf : HSFormal.GraphTendsto buf (fun i g ↦ (π i g : cd.Cp)) (fun i g ↦ (V i g).h)
    (pairLabel ρ D.label) (pairLabel ρ D.label)

theorem restrict_dual_d {C : Cubical.BasedComplex} {Q : C.X → Prop} [DecidablePred Q]
    {hQ : C.IsLocallyClosed Q} {N : ℕ} (hN : (C.restrict Q hQ).DimLE N) (hN' : C.DimLE N) :
    ((C.restrict Q hQ).dual N hN).d =
      (C.dual N hN').d.submatrix (Subtype.val : {σ // Q σ} → C.X) Subtype.val := by
  ext σ τ
  rw [dual_d_apply, submatrix_apply, dual_d_apply]
  rfl

namespace ChainModelInput

variable {p : ℕ} {cd : HSFormal.ControlData p} {G : ℕ → Type} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {π : ∀ i, G i →* cd.Cp} (I : ChainModelInput cd π)

instance inst_decFar : {p : ℕ} → {cd : HSFormal.ControlData p} → {G : ℕ → Type} → [(i : ℕ) → Group (G i)] → [(i : ℕ) → Fintype (G i)] → {π : (i : ℕ) → G i →* ↥cd.Cp} → (self : HSFormal.Prop92.ChainModelInput cd π) → (i : ℕ) → DecidablePred (self.far i) := @HSFormal.Prop92.ChainModelInput.decFar

abbrev Nn (_ : ChainModelInput cd π) : ℕ := cd.n + 4

abbrev lab : ∀ i, (I.D.C i).X → cd.X := pairLabel I.ρ I.D.label

theorem near_buf' : ∀ᶠ i in atTop, ∀ σ : {σ // ¬I.far i σ}, I.buf i σ.1 :=
  I.near_buf.mono fun _ h σ ↦ h σ.1 σ.2

def Cq : HSFormal.Cubical.BasedComplex.ControlledSeq cd.X :=
  HSFormal.Cubical.BasedComplex.ControlledSeq.quotOfBuffer I.D.C I.lab I.buf I.far I.isSub_far I.d_buf I.near_buf

abbrev Dq : HSFormal.Cubical.BasedComplex.ControlledSeq (HSFormal.RoundSphere cd.n) := I.D.quot I.far I.isSub_far

theorem dimLE_Cq : I.Cq.DimLE I.Nn := fun i σ ↦ I.dimLE i σ.1

abbrev hat (i : ℕ) (u : Matrix (I.D.C i).X (I.D.C i).X ℚ) : Matrix (I.Cq.C i).X (I.Cq.C i).X ℚ :=
  u.submatrix Subtype.val Subtype.val

abbrev W (i : ℕ) (u v : Matrix (I.D.C i).X (I.D.C i).X ℚ) : Matrix (I.Cq.C i).X (I.Cq.C i).X ℚ :=
  (v * (HSFormal.farProj (I.far i) * u)).submatrix Subtype.val Subtype.val

theorem hat_mul (i : ℕ) (u v : Matrix (I.D.C i).X (I.D.C i).X ℚ) :
    I.hat i v * I.hat i u = I.hat i (v * u) - I.W i u v := by
  rw [eq_sub_iff_add_eq]
  exact (restrict_mul (I.far i) u v).symm

theorem hat_add (i : ℕ) (u v : Matrix (I.D.C i).X (I.D.C i).X ℚ) :
    I.hat i (u + v) = I.hat i u + I.hat i v := rfl

theorem hat_sub (i : ℕ) (u v : Matrix (I.D.C i).X (I.D.C i).X ℚ) :
    I.hat i (u - v) = I.hat i u - I.hat i v := rfl

theorem hat_one (i : ℕ) : I.hat i 1 = 1 := restrict_one _

theorem hat_transpose (i : ℕ) (u : Matrix (I.D.C i).X (I.D.C i).X ℚ) :
    I.hat i uᵀ = (I.hat i u)ᵀ := rfl

theorem Cq_d (i : ℕ) : (I.Cq.C i).d = I.hat i (I.D.C i).d := rfl

theorem Cq_dual_d (i : ℕ) :
    ((I.Cq.C i).dual I.Nn (I.dimLE_Cq i)).d = I.hat i ((I.D.C i).dual I.Nn (I.dimLE i)).d :=
  restrict_dual_d (hQ := (I.isSub_far i).isLocallyClosed_compl) _ _

theorem Cq_label : I.Cq.label = fun i σ ↦ I.lab i σ.1 := rfl

theorem Z_eq : cd.Z = extSet _ cd.y cd.R := rfl

theorem extTendsto_W {u v : ∀ i, Matrix (I.D.C i).X (I.D.C i).X ℚ}
    (hu : Tendsto (fun i ↦ HSFormal.prop (u i) (I.D.label i) (I.D.label i)) atTop (𝓝 0))
    (hv : Tendsto (fun i ↦ HSFormal.prop (v i) (I.D.label i) (I.D.label i)) atTop (𝓝 0)) :
    ExtTendsto cd.Z (fun i ↦ I.W i (u i) (v i)) I.Cq.label I.Cq.label :=
  extTendsto_word (ρ := I.ρ) I.R_lt_t I.far_dist hu hv

abbrev mD (i : ℕ) : Matrix (I.D.C i).X (I.D.C i).X ℚ := (I.D.C i).d

abbrev mδ (i : ℕ) : Matrix (I.D.C i).X (I.D.C i).X ℚ := ((I.D.C i).dual I.Nn (I.dimLE i)).d

abbrev mφ (i : ℕ) : Matrix (I.D.C i).X (I.D.C i).X ℚ := (I.duality.hom.f i).f

abbrev mb (i : ℕ) : Matrix (I.D.C i).X (I.D.C i).X ℚ := (I.duality.inv.f i).f

abbrev mH (i : ℕ) : Matrix (I.D.C i).X (I.D.C i).X ℚ := (I.duality.homInv.h i).h

abbrev mH' (i : ℕ) : Matrix (I.D.C i).X (I.D.C i).X ℚ := (I.duality.invHom.h i).h

theorem mδ_mb (i : ℕ) : I.mδ i * I.mb i = I.mb i * I.mD i := (I.duality.inv.f i).comm

theorem mb_mφ (i : ℕ) : I.mb i * I.mφ i - 1 = I.mδ i * I.mH i + I.mH i * I.mδ i :=
  (I.duality.homInv.h i).eq

theorem mφ_mb (i : ℕ) : I.mφ i * I.mb i - 1 = I.mD i * I.mH' i + I.mH' i * I.mD i :=
  (I.duality.invHom.h i).eq

theorem fprop_d : Tendsto (fun i ↦ HSFormal.prop (I.mD i) (I.D.label i) (I.D.label i)) atTop (𝓝 0) :=
  I.D.tendsto_d

theorem fprop_δ : Tendsto (fun i ↦ HSFormal.prop (I.mδ i) (I.D.label i) (I.D.label i)) atTop (𝓝 0) :=
  (I.D.dual I.Nn I.dimLE).tendsto_d

theorem fprop_φ : Tendsto (fun i ↦ HSFormal.prop (I.mφ i) (I.D.label i) (I.D.label i)) atTop (𝓝 0) :=
  I.duality.hom.tendsto

theorem fprop_b : Tendsto (fun i ↦ HSFormal.prop (I.mb i) (I.D.label i) (I.D.label i)) atTop (𝓝 0) :=
  I.duality.inv.tendsto

theorem fprop_H : Tendsto (fun i ↦ HSFormal.prop (I.mH i) (I.D.label i) (I.D.label i)) atTop (𝓝 0) :=
  I.duality.homInv.tendsto

theorem fprop_H' : Tendsto (fun i ↦ HSFormal.prop (I.mH' i) (I.D.label i) (I.D.label i)) atTop (𝓝 0) :=
  I.duality.invHom.tendsto

def φhatB (i : ℕ) : Cubical.BasedComplex.Hom ((I.Cq.C i).dual I.Nn (I.dimLE_Cq i)) (I.Cq.C i) where
  f := I.hat i (I.mφ i)
  deg0 κ σ h := (I.duality.hom.f i).deg0 κ.1 σ.1 h
  comm := by
    have := ((HSFormal.Cubical.BasedComplex.ControlledSeq.compressDuality (far := I.far) (far' := I.far) (hfar := I.isSub_far)
      (hfar' := I.isSub_far) I.dimLE I.duality.hom).f i).comm
    rwa [HSFormal.Cubical.BasedComplex.ControlledSeq.compressDuality_f] at this

def φhat : HSFormal.Cubical.BasedComplex.ControlledSeq.Hom (I.Cq.dual I.Nn I.dimLE_Cq) I.Cq :=
  ⟨I.φhatB, I.φ_buf.restrict _ _ I.near_buf'⟩

theorem dmat_φhat (i : ℕ) : dmat I.dimLE_Cq I.φhat i = I.hat i (I.mφ i) := rfl

theorem φhat_symm : HSFormal.Cubical.BasedComplex.ControlledSeq.IsSymm I.dimLE_Cq I.φhat := fun i ↦
  (isSymm_iff _).mpr fun σ τ ↦ (isSymm_iff _).mp (I.duality.symm i) σ.1 τ.1

theorem Cq_d' (i : ℕ) : (I.Cq.C i).d = I.hat i (I.mD i) := rfl

theorem Cq_dual_d' (i : ℕ) : ((I.Cq.C i).dual I.Nn (I.dimLE_Cq i)).d = I.hat i (I.mδ i) :=
  I.Cq_dual_d i

def extInverse : ExtInverse I.Cq I.Nn I.dimLE_Cq cd.Z I.φhat where
  b i := I.hat i (I.mb i)
  b_deg i κ σ h := (I.duality.inv.f i).deg0 κ.1 σ.1 h
  b_tendsto := I.b_buf.restrict _ _ I.near_buf'
  b_comm := ((I.extTendsto_W I.fprop_d I.fprop_b).sub (I.extTendsto_W I.fprop_b I.fprop_δ)).congr
    fun i ↦ by
      rw [Cq_dual_d', Cq_d', hat_mul, hat_mul, mδ_mb]
      abel
  h₁ i := I.hat i (I.mH i)
  h₁_deg i κ σ h := (I.duality.homInv.h i).deg1 κ.1 σ.1 h
  h₁_tendsto := I.homInv_buf.restrict _ _ I.near_buf'
  h₁_res := (((I.extTendsto_W I.fprop_H I.fprop_δ).add
      (I.extTendsto_W I.fprop_δ I.fprop_H)).sub (I.extTendsto_W I.fprop_φ I.fprop_b)).congr
    fun i ↦ by
      have e := congrArg (I.hat i) (I.mb_mφ i)
      rw [hat_sub, hat_one, hat_add] at e
      rw [Cq_dual_d', dmat_φhat, hat_mul, hat_mul, hat_mul, eq_add_of_sub_eq e]
      abel
  h₂ i := I.hat i (I.mH' i)
  h₂_deg i κ σ h := (I.duality.invHom.h i).deg1 κ.1 σ.1 h
  h₂_tendsto := I.invHom_buf.restrict _ _ I.near_buf'
  h₂_res := (((I.extTendsto_W I.fprop_H' I.fprop_d).add
      (I.extTendsto_W I.fprop_d I.fprop_H')).sub (I.extTendsto_W I.fprop_b I.fprop_φ)).congr
    fun i ↦ by
      have e := congrArg (I.hat i) (I.mφ_mb i)
      rw [hat_sub, hat_one, hat_add] at e
      rw [Cq_d', dmat_φhat, hat_mul, hat_mul, hat_mul, eq_add_of_sub_eq e]
      abel

def compressed : LTheory.SymPoincare cd.B1.inv cd.N :=
  I.extInverse.toSymPoincare (HSFormal.scalarHom cd.Cp) cd.smul_Z I.φhat_symm

theorem compressed_C : I.compressed.C = I.Cq.extComplex (HSFormal.scalarHom cd.Cp) cd.Z := rfl

theorem compressed_p : I.compressed.p = 𝟙 I.compressed.C := rfl

abbrev ma (i : ℕ) (g : G i) : Matrix (I.D.C i).X (I.D.C i).X ℚ := (I.a i g).f

abbrev mB (i : ℕ) (gh : G i × G i) : Matrix (I.D.C i).X (I.D.C i).X ℚ := (I.B i gh).h

abbrev mV (i : ℕ) (g : G i) : Matrix (I.D.C i).X (I.D.C i).X ℚ := (I.V i g).h

theorem graph_a : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i g ↦ (π i g : cd.Cp))
    (fun i g ↦ I.hat i (I.ma i g)) I.Cq.label I.Cq.label :=
  I.a_buf.restrict _ _ I.near_buf'

theorem graph_B : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i gh ↦ (π i (gh.1 * gh.2) : cd.Cp))
    (fun i gh ↦ I.hat i (I.mB i gh)) I.Cq.label I.Cq.label :=
  I.B_buf.restrict _ _ I.near_buf'

theorem graph_V : HSFormal.GraphTendsto (fun _ _ ↦ True) (fun i g ↦ (π i g : cd.Cp))
    (fun i g ↦ I.hat i (I.mV i g)) I.Cq.label I.Cq.label :=
  I.V_buf.restrict _ _ I.near_buf'

theorem isSeq_a (g : ∀ i, G i) : IsSeq π I.Cq I.Cq g (fun i ↦ I.hat i (I.ma i (g i))) :=
  isSeq_of_graphTendsto (τ := fun _ ↦ id) I.graph_a g

theorem isSeq_B (g h : ∀ i, G i) :
    IsSeq π I.Cq I.Cq (fun i ↦ g i * h i) (fun i ↦ I.hat i (I.mB i (g i, h i))) := by
  have := isSeq_of_graphTendsto (J := fun i ↦ G i × G i) (τ := fun _ gh ↦ gh.1 * gh.2)
    (π := π) (A := I.Cq) (B := I.Cq) (u := fun i gh ↦ I.hat i (I.mB i gh)) I.graph_B
    fun i ↦ (g i, h i)
  exact this

theorem isSeq_V (g : ∀ i, G i) : IsSeq π I.Cq I.Cq g (fun i ↦ I.hat i (I.mV i (g i))) :=
  isSeq_of_graphTendsto (τ := fun _ ↦ id) I.graph_V g

theorem fprop_a (g : ∀ i, G i) :
    Tendsto (fun i ↦ HSFormal.prop (I.ma i (g i)) (I.D.label i) (I.D.label i)) atTop (𝓝 0) :=
  I.a_f.apply g

theorem fprop_aT (g : ∀ i, G i) :
    Tendsto (fun i ↦ HSFormal.prop (I.ma i (g i))ᵀ (I.D.label i) (I.D.label i)) atTop (𝓝 0) :=
  HSFormal.Cubical.BasedComplex.PropTendsto.transpose (I.a_f.apply g)

theorem fprop_B (g h : ∀ i, G i) :
    Tendsto (fun i ↦ HSFormal.prop (I.mB i (g i, h i)) (I.D.label i) (I.D.label i)) atTop (𝓝 0) :=
  I.B_f.apply fun i ↦ (g i, h i)

theorem fprop_V (g : ∀ i, G i) :
    Tendsto (fun i ↦ HSFormal.prop (I.mV i (g i)) (I.D.label i) (I.D.label i)) atTop (𝓝 0) :=
  I.V_f.apply g

def Ablk (r : ℤ) : AsymptoticObject.GraphFamily G (I.Cq.obj π r) (I.Cq.obj π r) :=
  HSFormal.Cubical.BasedComplex.ControlledSeq.gblock π (A := I.Cq) (B := I.Cq) (fun i g ↦ I.hat i (I.ma i g)) r r

theorem hasGraphType_Ablk (r : ℤ) : AsymptoticObject.HasGraphType (fun _ ↦ id) (I.Ablk r) :=
  HSFormal.Cubical.BasedComplex.ControlledSeq.hasGraphType_gblock π (τ := fun _ ↦ id) I.graph_a r r

theorem shift_Ablk (g : ∀ i, G i) (r : ℤ) :
    cd.shift π (A := I.compressed.C.X r) (A' := I.compressed.C.X r) g (fun i ↦ I.Ablk r i (g i))
        ((I.hasGraphType_Ablk r).apply g) =
      bx π cd.Z g (fun i ↦ I.hat i (I.ma i (g i))) (I.isSeq_a g) r r :=
  rfl

theorem CG_d (r r' : ℤ) :
    ((cd.ind π).mapC I.compressed.C).d r r' =
      bx π cd.Z 1 (fun i ↦ (I.Cq.C i).d) (isSeq_one I.Cq.tendsto_d) r r' :=
  ind_map_bx cd π (isSeq_one I.Cq.tendsto_d) r r'

theorem deg_hat_ma {i : ℕ} {g : G i} {κ σ : (I.Cq.C i).X} (h : I.hat i (I.ma i g) κ σ ≠ 0) :
    ((I.Cq.C i).deg κ : ℤ) = (I.Cq.C i).deg σ := by
  have : ((I.Cq.C i).deg κ : ℤ) = (I.Cq.C i).deg σ + 0 := (I.a i g).deg0 κ.1 σ.1 h
  omega

theorem deg_Cq_d {i : ℕ} {κ σ : (I.Cq.C i).X} (h : (I.Cq.C i).d κ σ ≠ 0) :
    ((I.Cq.C i).deg σ : ℤ) = (I.Cq.C i).deg κ + 1 := by
  have := (I.Cq.C i).d_deg κ σ h
  omega

theorem comm_res (g : ∀ i, G i) :
    ExtTendsto cd.Z (fun i ↦ (I.Cq.C i).d * I.hat i (I.ma i (g i)) -
      I.hat i (I.ma i (g i)) * (I.Cq.C i).d) I.Cq.label I.Cq.label :=
  ((I.extTendsto_W I.fprop_d (I.fprop_a g)).sub (I.extTendsto_W (I.fprop_a g) I.fprop_d)).congr
    fun i ↦ by
      rw [Cq_d', hat_mul, hat_mul,
        show I.mD i * I.ma i (g i) = I.ma i (g i) * I.mD i from (I.a i (g i)).comm]
      abel

def sheetAction : cd.SheetAction π where
  C := I.compressed
  p_eq := rfl
  A := I.Ablk
  hA := I.hasGraphType_Ablk
  A_one r i := by
    change Cubical.BasedComplex.blockMat (I.hat i (I.a i 1).f) r r = 1
    rw [I.a_one, Cubical.BasedComplex.Hom.id, hat_one]
    exact Cubical.BasedComplex.blockMat_one r
  comm g r r' := by
    by_cases h : r' + 1 = r
    · erw [shift_Ablk, shift_Ablk, CG_d, bx_comp_right, bx_comp_left]
      · exact bx_eq_bx cd.smul_Z _ _ (I.comm_res g) r r'
      · intro i κ σ hne hσ; have := I.deg_Cq_d hne; omega
      · intro i κ σ hne hσ; rw [I.deg_hat_ma hne, hσ]
    · rw [((cd.ind π).mapC I.compressed.C).shape r r' h]; erw [comp_zero, zero_comp]; rfl

theorem Nn_eq : (I.Nn : ℤ) = cd.N := rfl

theorem dual_CG_d (r r' : ℤ) :
    (Compression.dualComplex (cd.BG π).inv cd.N ((cd.ind π).mapC I.compressed.C)).d r r' =
      bx π cd.Z 1 (fun i ↦ ((I.Cq.C i).dual I.Nn (I.dimLE_Cq i)).d)
        (isSeq_one (A := I.Cq) (B := I.Cq) (I.Cq.dual I.Nn I.dimLE_Cq).tendsto_d)
        (cd.N - r) (cd.N - r') := by
  erw [dualComplex_d, CG_d, star_bx, bx_units_smul]
  refine bx_congr_block _ _ (fun i ↦ by simp) fun i κ σ hσ hκ ↦ ?_
  have hle := I.dimLE_Cq i σ
  rw [dual_d_apply, Matrix.smul_apply, transpose_apply,
    Cubical.MatRealization.negOnePow_cast_eq (k := (I.Cq.C i).deg σ) (by rw [I.Nn_eq]; omega),
    smul_eq_mul, mul_assoc]

theorem φG_f (r : ℤ) :
    (cd.ind π).F.map (I.compressed.φ.f r) =
      bx π cd.Z 1 (fun i ↦ I.hat i (I.mφ i)) (isSeq_one I.φhat.tendsto) (cd.N - r) r := by
  rw [show I.compressed.φ.f r = _ from ExtInverse.toSymPoincare_φ_f _ _ _ r]
  exact ind_map_bx cd π _ _ _

theorem deg_hat_mφ {i : ℕ} {κ σ : (I.Cq.C i).X} (h : I.hat i (I.mφ i) κ σ ≠ 0) :
    ((I.Cq.C i).deg κ : ℤ) = cd.N - (I.Cq.C i).deg σ :=
  deg_dmat I.dimLE_Cq I.φhat h

theorem deg_hat_mB {i : ℕ} {gh : G i × G i} {κ σ : (I.Cq.C i).X}
    (h : I.hat i (I.mB i gh) κ σ ≠ 0) : ((I.Cq.C i).deg κ : ℤ) = (I.Cq.C i).deg σ + 1 := by
  exact (I.B i gh).deg1 κ.1 σ.1 h

theorem deg_hat_mV {i : ℕ} {g : G i} {κ σ : (I.Cq.C i).X} (h : I.hat i (I.mV i g) κ σ ≠ 0) :
    ((I.Cq.C i).deg κ : ℤ) = cd.N - (I.Cq.C i).deg σ + 1 := by
  have h₁ := (I.V i g).deg1 κ.1 σ.1 h
  have := I.dimLE i σ.1
  change ((I.D.C i).deg κ.1 : ℤ) = ((cd.n + 4 - (I.D.C i).deg σ.1 : ℕ) : ℤ) + 1 at h₁
  change ((I.D.C i).deg κ.1 : ℤ) = (cd.n : ℤ) + 4 - (I.D.C i).deg σ.1 + 1
  omega

theorem deg_dual_Cq_d {i : ℕ} {κ σ : (I.Cq.C i).X}
    (h : ((I.Cq.C i).dual I.Nn (I.dimLE_Cq i)).d κ σ ≠ 0) :
    ((I.Cq.C i).deg κ : ℤ) = (I.Cq.C i).deg σ + 1 :=
  deg_dual_d I.dimLE_Cq h

theorem mul_res (g h : ∀ i, G i) :
    ExtTendsto cd.Z (fun i ↦ I.hat i (I.ma i (g i)) * I.hat i (I.ma i (h i)) -
      (I.hat i (I.mB i (g i, h i)) * (I.Cq.C i).d + (I.Cq.C i).d * I.hat i (I.mB i (g i, h i)) +
        I.hat i (I.ma i (g i * h i)))) I.Cq.label I.Cq.label :=
  (((I.extTendsto_W I.fprop_d (I.fprop_B g h)).add (I.extTendsto_W (I.fprop_B g h) I.fprop_d)).sub
      (I.extTendsto_W (I.fprop_a h) (I.fprop_a g))).congr fun i ↦ by
    have e := congrArg (I.hat i) (I.B i (g i, h i)).eq
    change I.hat i (I.ma i (g i) * I.ma i (h i) - I.ma i (g i * h i)) =
      I.hat i (I.mD i * I.mB i (g i, h i) + I.mB i (g i, h i) * I.mD i) at e
    rw [hat_sub, hat_add] at e
    rw [Cq_d', hat_mul, hat_mul, hat_mul, sub_eq_iff_eq_add.mp e]
    abel

theorem adj_res (g : ∀ i, G i) :
    ExtTendsto cd.Z (fun i ↦ I.hat i (I.ma i (g i)) * I.hat i (I.mφ i) -
      (I.hat i (I.mV i (g i)) * ((I.Cq.C i).dual I.Nn (I.dimLE_Cq i)).d +
        (I.Cq.C i).d * I.hat i (I.mV i (g i)) +
          I.hat i (I.mφ i) * (I.hat i (I.ma i (g i)⁻¹))ᵀ)) I.Cq.label I.Cq.label :=
  ((((I.extTendsto_W I.fprop_δ (I.fprop_V g)).add (I.extTendsto_W (I.fprop_V g) I.fprop_d)).add
      (I.extTendsto_W (I.fprop_aT fun i ↦ (g i)⁻¹) I.fprop_φ)).sub
        (I.extTendsto_W I.fprop_φ (I.fprop_a g))).congr fun i ↦ by
    have e := congrArg (I.hat i) (I.V i (g i)).eq
    change I.hat i (I.ma i (g i) * I.mφ i - I.mφ i * (I.ma i (g i)⁻¹)ᵀ) =
      I.hat i (I.mD i * I.mV i (g i) + I.mV i (g i) * I.mδ i) at e
    rw [hat_sub, hat_add] at e
    rw [Cq_d', Cq_dual_d', ← hat_transpose, hat_mul, hat_mul, hat_mul, hat_mul,
      sub_eq_iff_eq_add.mp e]
    abel

theorem act_f (g : ∀ i, G i) (r : ℤ) :
    (I.sheetAction.act g).f r = bx π cd.Z g (fun i ↦ I.hat i (I.ma i (g i))) (I.isSeq_a g) r r :=
  rfl

theorem CG_d' (r r' : ℤ) :
    I.sheetAction.CG.d r r' = bx π cd.Z 1 (fun i ↦ (I.Cq.C i).d) (isSeq_one I.Cq.tendsto_d) r r' :=
  I.CG_d r r'

theorem φG_f' (r : ℤ) :
    I.sheetAction.φG.f r =
      bx π cd.Z 1 (fun i ↦ I.hat i (I.mφ i)) (isSeq_one I.φhat.tendsto) (cd.N - r) r :=
  I.φG_f r

theorem dual_CG_d' (r r' : ℤ) :
    (Compression.dualComplex (cd.BG π).inv cd.N I.sheetAction.CG).d r r' =
      bx π cd.Z 1 (fun i ↦ ((I.Cq.C i).dual I.Nn (I.dimLE_Cq i)).d)
        (isSeq_one (A := I.Cq) (B := I.Cq) (I.Cq.dual I.Nn I.dimLE_Cq).tendsto_d)
        (cd.N - r) (cd.N - r') :=
  I.dual_CG_d r r'

def Bblk (r : ℤ) : AsymptoticObject.GraphFamily (fun i ↦ G i × G i) (I.Cq.obj π r) (I.Cq.obj π (r + 1)) :=
  HSFormal.Cubical.BasedComplex.ControlledSeq.gblock π (A := I.Cq) (B := I.Cq) (fun i gh ↦ I.hat i (I.mB i gh)) r (r + 1)

theorem hasGraphType_Bblk (r : ℤ) : AsymptoticObject.HasGraphType (fun _ gh ↦ gh.1 * gh.2) (I.Bblk r) := by
  have := HSFormal.Cubical.BasedComplex.ControlledSeq.hasGraphType_gblock π (J := fun i ↦ G i × G i)
    (τ := fun _ gh ↦ gh.1 * gh.2) (A := I.Cq) (B := I.Cq)
    (u := fun i gh ↦ I.hat i (I.mB i gh)) I.graph_B r (r + 1)
  exact this

def Vblk (r : ℤ) : AsymptoticObject.GraphFamily G (I.Cq.obj π (cd.N - r)) (I.Cq.obj π (r + 1)) :=
  HSFormal.Cubical.BasedComplex.ControlledSeq.gblock π (A := I.Cq) (B := I.Cq) (fun i g ↦ I.hat i (I.mV i g)) (cd.N - r) (r + 1)

theorem hasGraphType_Vblk (r : ℤ) : AsymptoticObject.HasGraphType (fun _ ↦ id) (I.Vblk r) :=
  HSFormal.Cubical.BasedComplex.ControlledSeq.hasGraphType_gblock π (τ := fun _ ↦ id) I.graph_V (cd.N - r) (r + 1)

theorem mulHomotopy_comm_aux (g h : ∀ i, G i) (r : ℤ) :
    bx π cd.Z h (fun i ↦ I.hat i (I.ma i (h i))) (I.isSeq_a h) r r ≫
        bx π cd.Z g (fun i ↦ I.hat i (I.ma i (g i))) (I.isSeq_a g) r r =
      bx π cd.Z 1 (fun i ↦ (I.Cq.C i).d) (isSeq_one I.Cq.tendsto_d) r (r - 1) ≫
          bx π cd.Z (fun i ↦ g i * h i) (fun i ↦ I.hat i (I.mB i (g i, h i))) (I.isSeq_B g h)
            (r - 1) r +
        bx π cd.Z (fun i ↦ g i * h i) (fun i ↦ I.hat i (I.mB i (g i, h i))) (I.isSeq_B g h)
            r (r + 1) ≫
          bx π cd.Z 1 (fun i ↦ (I.Cq.C i).d) (isSeq_one I.Cq.tendsto_d) (r + 1) r +
      bx π cd.Z (g * h) (fun i ↦ I.hat i (I.ma i ((g * h) i))) (I.isSeq_a (g * h)) r r := by
  rw [bx_comp', bx_comp_left, bx_comp_right,
    bx_congr (I.isSeq_a (g * h)) (g' := fun i ↦ g i * h i)
      (u' := fun i ↦ I.hat i (I.ma i (g i * h i))) (I.isSeq_a (g * h)) (fun _ ↦ rfl)
      (fun _ ↦ rfl), bx_add, bx_add]
  · exact bx_eq_bx cd.smul_Z _ _ (I.mul_res g h) r r
  · intro i κ σ hne hσ; have := I.deg_hat_mB hne; omega
  · intro i κ σ hne hσ; have := I.deg_Cq_d hne; omega
  · intro i κ σ hne hσ; rw [I.deg_hat_ma hne, hσ]

def mulHomotopy (g h : ∀ i, G i) :
    Homotopy (I.sheetAction.act h ≫ I.sheetAction.act g) (I.sheetAction.act (g * h)) where
  hom r r' :=
    bx π cd.Z (fun i ↦ g i * h i) (fun i ↦ I.hat i (I.mB i (g i, h i))) (I.isSeq_B g h) r r'
  zero r r' hrr' := bx_eq_zero_of_deg _ fun i κ σ hσ hκ ↦ by
    by_contra hne
    have := I.deg_hat_mB hne
    exact hrr' (by change r + 1 = r'; omega)
  comm r := by
    erw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp)]
    rw [HomologicalComplex.comp_f, act_f, act_f, act_f, CG_d', CG_d']
    exact I.mulHomotopy_comm_aux g h r

theorem deg_hat_maT {i : ℕ} {g : G i} {κ σ : (I.Cq.C i).X}
    (h : (I.hat i (I.ma i g))ᵀ κ σ ≠ 0) : ((I.Cq.C i).deg κ : ℤ) = (I.Cq.C i).deg σ :=
  (I.deg_hat_ma h).symm

theorem dualAct_comp_φG (g : ∀ i, G i) (r : ℤ) :
    (Compression.dualHom (cd.BG π).inv cd.N (I.sheetAction.act g⁻¹)).f r ≫ I.sheetAction.φG.f r =
      bx π cd.Z g (fun i ↦ I.hat i (I.mφ i) * (I.hat i (I.ma i (g i)⁻¹))ᵀ)
        (((I.isSeq_a g⁻¹).transpose.mul (isSeq_one I.φhat.tendsto)).congr (fun i ↦ by simp)
          fun _ ↦ rfl) (cd.N - r) r := by
  erw [dualHom_f, act_f, star_bx, φG_f', bx_comp_right]
  · exact bx_congr _ _ (fun i ↦ by simp) (fun _ ↦ rfl) _ _
  · intro i κ σ hne hσ
    have := I.deg_hat_maT hne
    omega

theorem φG_comp_act (g : ∀ i, G i) (r : ℤ) :
    I.sheetAction.φG.f r ≫ (I.sheetAction.act g).f r =
      bx π cd.Z g (fun i ↦ I.hat i (I.ma i (g i)) * I.hat i (I.mφ i))
        ((isSeq_one I.φhat.tendsto).mul (I.isSeq_a g) |>.congr (fun _ ↦ mul_one _) fun _ ↦ rfl)
        (cd.N - r) r := by
  rw [φG_f', act_f]
  exact bx_comp_left _ _ fun i κ σ hne hσ ↦ by have := I.deg_hat_mφ hne; omega

theorem dualCG_d_comp_V (g : ∀ i, G i) (r : ℤ) :
    (Compression.dualComplex (cd.BG π).inv cd.N I.sheetAction.CG).d r (r - 1) ≫
        bx π cd.Z g (fun i ↦ I.hat i (I.mV i (g i))) (I.isSeq_V g) (cd.N - (r - 1)) r =
      bx π cd.Z g (fun i ↦ I.hat i (I.mV i (g i)) * ((I.Cq.C i).dual I.Nn (I.dimLE_Cq i)).d)
        (((isSeq_one (A := I.Cq) (B := I.Cq) (I.Cq.dual I.Nn I.dimLE_Cq).tendsto_d).mul
          (I.isSeq_V g)).congr (fun _ ↦ mul_one _) fun _ ↦ rfl) (cd.N - r) r := by
  rw [dual_CG_d']
  exact bx_comp_left _ _ fun i κ σ hne hσ ↦ by have := I.deg_dual_Cq_d hne; omega

theorem V_comp_CG_d (g : ∀ i, G i) (r : ℤ) :
    bx π cd.Z g (fun i ↦ I.hat i (I.mV i (g i))) (I.isSeq_V g) (cd.N - r) (r + 1) ≫
        I.sheetAction.CG.d (r + 1) r =
      bx π cd.Z g (fun i ↦ (I.Cq.C i).d * I.hat i (I.mV i (g i)))
        (((I.isSeq_V g).mul (isSeq_one I.Cq.tendsto_d)).congr (fun _ ↦ one_mul _) fun _ ↦ rfl)
        (cd.N - r) r := by
  rw [CG_d']
  exact bx_comp_right _ _ fun i κ σ hne hσ ↦ by have := I.deg_hat_mV hne; omega

def adjHomotopy (g : ∀ i, G i) :
    Homotopy (I.sheetAction.φG ≫ I.sheetAction.act g)
      (Compression.dualHom (cd.BG π).inv cd.N (I.sheetAction.act g⁻¹) ≫ I.sheetAction.φG) where
  hom r r' := bx π cd.Z g (fun i ↦ I.hat i (I.mV i (g i))) (I.isSeq_V g) (cd.N - r) r'
  zero r r' hrr' := bx_eq_zero_of_deg _ fun i κ σ hσ hκ ↦ by
    by_contra hne
    have := I.deg_hat_mV hne
    exact hrr' (by change r + 1 = r'; omega)
  comm r := by
    erw [dNext_eq _ (show (ComplexShape.down ℤ).Rel r (r - 1) by simp),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (r + 1) r by simp)]
    rw [HomologicalComplex.comp_f,
      HomologicalComplex.comp_f, I.dualAct_comp_φG, I.φG_comp_act]
    erw [I.dualCG_d_comp_V, I.V_comp_CG_d]
    exact (bx_eq_bx cd.smul_Z _ _ (I.adj_res g) _ r).trans
      ((congrArg (· + _) (bx_add _ _ _ _)).trans (bx_add _ _ _ _)).symm

def sheetData : cd.SheetData π where
  toAction := I.sheetAction
  B := I.Bblk
  hB := I.hasGraphType_Bblk
  mul g h := ⟨I.mulHomotopy g h, fun _ ↦ rfl⟩
  V := I.Vblk
  hV := I.hasGraphType_Vblk
  adj g := ⟨I.adjHomotopy g, fun _ ↦ rfl⟩

theorem sheetData_C : I.sheetData.toAction.C = I.compressed := rfl

def uncompressed : LTheory.SymPoincare cd.A1S.inv cd.N := I.duality.symPoincare (HSFormal.scalarHom cd.Cp)

theorem far_mem_Z₀ {i : ℕ} {σ : (I.D.C i).X} (h : I.far i σ) : I.D.label i σ ∈ cd.Z₀ :=
  (I.R_lt_t.trans (I.far_dist i σ h)).le

theorem isSeq_nearProj :
    IsSeq (HSFormal.scalarHom cd.Cp) I.D I.Dq 1 (fun i ↦ HSFormal.Cubical.BasedComplex.nearProj fun σ ↦ ¬I.far i σ) :=
  isSeq_one (I.D.toQuot I.far I.isSub_far).tendsto

theorem isSeq_nearIncl :
    IsSeq (HSFormal.scalarHom cd.Cp) I.Dq I.D 1 (fun i ↦ HSFormal.Cubical.BasedComplex.nearIncl fun σ ↦ ¬I.far i σ) :=
  isSeq_one (HSFormal.Cubical.BasedComplex.ControlledSeq.tendsto_nearIncl I.D I.far I.isSub_far)

theorem compressed_push_C :
    (I.compressed.map cd.push).C = I.Dq.extComplex (HSFormal.scalarHom cd.Cp) cd.Z₀ := rfl

theorem uncompressed_proj_C :
    (I.uncompressed.map cd.proj).C = I.D.extComplex (HSFormal.scalarHom cd.Cp) cd.Z₀ := rfl

theorem compressed_push_p : (I.compressed.map cd.push).p = 𝟙 _ := by
  simp [LTheory.SymPoincare.map, compressed_p]

theorem uncompressed_proj_p : (I.uncompressed.map cd.proj).p = 𝟙 _ := by
  simp [LTheory.SymPoincare.map, uncompressed, HSFormal.Cubical.BasedComplex.ControlledSeq.SymDuality.symPoincare,
    HSFormal.Cubical.BasedComplex.ControlledSeq.SymDuality.symPoincareObj]

theorem compressed_push_φ_f (r : ℤ) :
    (I.compressed.map cd.push).φ.f r =
      bx (HSFormal.scalarHom cd.Cp) cd.Z₀ (A := I.Dq) (B := I.Dq) 1 (fun i ↦ I.hat i (I.mφ i))
        (isSeq_one (HSFormal.Cubical.BasedComplex.ControlledSeq.PropTendsto.quot (D := I.D) (D' := I.D) (hfar := I.isSub_far)
            (hfar' := I.isSub_far) I.duality.hom.tendsto)) (cd.N - r) r := by
  rw [LTheory.SymPoincare.map_φ, LTheory.InvFunctor.mapDual_f,
    show I.compressed.φ.f r = _ from ExtInverse.toSymPoincare_φ_f _ _ _ r]
  rfl

theorem uncompressed_proj_φ_f (r : ℤ) :
    (I.uncompressed.map cd.proj).φ.f r =
      bx (HSFormal.scalarHom cd.Cp) cd.Z₀ (A := I.D) (B := I.D) 1 (fun i ↦ I.mφ i)
        (isSeq_one I.duality.hom.tendsto) (cd.N - r) r :=
  extInv_mapDual_dualityMap_f I.dimLE I.duality.hom r

abbrev mσ (i : ℕ) : Matrix (I.D.C i).X (I.Dq.C i).X ℚ := HSFormal.Cubical.BasedComplex.nearIncl fun σ ↦ ¬I.far i σ

abbrev mπ (i : ℕ) : Matrix (I.Dq.C i).X (I.D.C i).X ℚ := HSFormal.Cubical.BasedComplex.nearProj fun σ ↦ ¬I.far i σ

theorem nearProj_deg {i : ℕ} {κ : (I.Dq.C i).X} {σ : (I.D.C i).X} (h : I.mπ i κ σ ≠ 0) :
    ((I.Dq.C i).deg κ : ℤ) = (I.D.C i).deg σ := by
  obtain rfl := nearProj_ne_zero h; rfl

theorem nearIncl_deg {i : ℕ} {κ : (I.D.C i).X} {σ : (I.Dq.C i).X} (h : I.mσ i κ σ ≠ 0) :
    ((I.D.C i).deg κ : ℤ) = (I.Dq.C i).deg σ := by
  obtain rfl := nearIncl_ne_zero h; rfl

def quotMap : (I.uncompressed.map cd.proj).C ⟶ (I.compressed.map cd.push).C :=
  (extInv (HSFormal.scalarHom cd.Cp) cd.Z₀).mapH ((I.D.toQuot I.far I.isSub_far).toComplex _)

theorem quotMap_f (r : ℤ) :
    I.quotMap.f r = bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 I.mπ I.isSeq_nearProj r r := rfl

theorem mσ_res (i : ℕ) : (I.D.C i).d * I.mσ i - I.mσ i * (I.Dq.C i).d =
    (HSFormal.farProj (I.far i) * (I.D.C i).d).submatrix id Subtype.val := by
  have h1 : (I.Dq.C i).d = I.mπ i * (I.D.C i).d * I.mσ i := (nearProj_mul_mul_nearIncl _).symm
  have h2 := one_sub_nearIncl_mul_nearProj (α := (I.D.C i).X) (I.far i)
  rw [h1, ← mul_nearIncl, ← h2]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] <;> rfl

theorem sect_res :
    ExtTendsto cd.Z₀ (fun i ↦ (I.D.C i).d * I.mσ i - I.mσ i * (I.Dq.C i).d) I.Dq.label
      I.D.label := by
  refine tendsto_zero_of_le I.D.tendsto_d fun i ↦ ?_
  dsimp only
  rw [mσ_res]
  exact (matEd_submatrix_le (Z := cd.Z₀) (source := I.D.label i) (target := I.D.label i)
    Subtype.val id).trans (matEd_farProj_mul_le fun _ h ↦ I.far_mem_Z₀ h)

theorem sect_comm (r r' : ℤ) (h : r' + 1 = r) :
    bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 I.mσ I.isSeq_nearIncl r r ≫
        bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 (fun i ↦ (I.D.C i).d) (isSeq_one I.D.tendsto_d) r r' =
      bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 (fun i ↦ (I.Dq.C i).d) (isSeq_one I.Dq.tendsto_d) r r' ≫
        bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 I.mσ I.isSeq_nearIncl r' r' := by
  rw [bx_comp1, bx_comp1]
  · exact bx_eq_bx (smul_Z₀ cd) _ _ I.sect_res r r'
  · intro i κ σ hne hσ; have := (I.Dq.C i).d_deg κ σ hne; omega
  · intro i κ σ hne hσ; rw [I.nearIncl_deg hne, hσ]

def sectMap : (I.compressed.map cd.push).C ⟶ (I.uncompressed.map cd.proj).C where
  f r := bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 I.mσ I.isSeq_nearIncl r r
  comm' r r' h := I.sect_comm r r' h

theorem sectMap_f (r : ℤ) :
    I.sectMap.f r = bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 I.mσ I.isSeq_nearIncl r r := rfl

theorem quot_sect_f (r : ℤ) :
    bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 I.mπ I.isSeq_nearProj r r ≫
        bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 I.mσ I.isSeq_nearIncl r r =
      bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 (fun i ↦ (1 : Matrix (I.D.C i).X (I.D.C i).X ℚ))
        (isSeq_one HSFormal.Cubical.BasedComplex.PropTendsto.one) r r := by
  rw [bx_comp1]
  · refine bx_eq_bx (smul_Z₀ cd) _ _ ?_ r r
    refine tendsto_zero_of_le (tendsto_const_nhds (x := (0 : ℝ≥0∞))) fun i ↦ ?_
    have h2 := one_sub_nearIncl_mul_nearProj (α := (I.D.C i).X) (I.far i)
    have h3 : I.mσ i * I.mπ i - 1 = -(HSFormal.farProj (I.far i) * 1) := by
      (rw [Matrix.mul_one, ← h2, neg_sub]) <;> rfl
    dsimp only
    rw [h3, matEd_neg]
    refine (matEd_farProj_mul_le fun _ h ↦ I.far_mem_Z₀ h).trans ?_
    rw [prop_one]
  · intro i κ σ hne hσ; rw [I.nearProj_deg hne, hσ]

theorem quot_sect : I.quotMap ≫ I.sectMap = 𝟙 _ := by
  ext r
  erw [HomologicalComplex.comp_f, quotMap_f, sectMap_f, quot_sect_f, HomologicalComplex.id_f]
  exact bx_one r

theorem sect_quot_f (r : ℤ) :
    bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 I.mσ I.isSeq_nearIncl r r ≫
        bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 I.mπ I.isSeq_nearProj r r =
      bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 (fun i ↦ (1 : Matrix (I.Dq.C i).X (I.Dq.C i).X ℚ))
        (isSeq_one HSFormal.Cubical.BasedComplex.PropTendsto.one) r r := by
  rw [bx_comp1]
  · exact bx_congr _ _ (fun _ ↦ rfl) (fun i ↦ nearProj_mul_nearIncl) r r
  · intro i κ σ hne hσ; rw [I.nearIncl_deg hne, hσ]

theorem sect_quot : I.sectMap ≫ I.quotMap = 𝟙 _ := by
  ext r
  erw [HomologicalComplex.comp_f, quotMap_f, sectMap_f, sect_quot_f, HomologicalComplex.id_f]
  exact bx_one r

theorem deg_mφ {i : ℕ} {κ σ : (I.D.C i).X} (h : I.mφ i κ σ ≠ 0) :
    ((I.D.C i).deg κ : ℤ) = cd.N - (I.D.C i).deg σ :=
  deg_dmat I.dimLE I.duality.hom h

theorem conj_f (r : ℤ) :
    bx (HSFormal.scalarHom cd.Cp) cd.Z₀ (fun i ↦ ((1 : ∀ _ : ℕ, Unit) i)⁻¹) (fun i ↦ (I.mπ i)ᵀ)
        I.isSeq_nearProj.transpose (cd.N - r) (cd.N - r) ≫
      bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 I.mφ (isSeq_one I.duality.hom.tendsto) (cd.N - r) r ≫
        bx (HSFormal.scalarHom cd.Cp) cd.Z₀ 1 I.mπ I.isSeq_nearProj r r =
      bx (HSFormal.scalarHom cd.Cp) cd.Z₀ (A := I.Dq) (B := I.Dq) 1 (fun i ↦ I.hat i (I.mφ i))
        (isSeq_one (HSFormal.Cubical.BasedComplex.ControlledSeq.PropTendsto.quot (D := I.D) (D' := I.D) (hfar := I.isSub_far)
            (hfar' := I.isSub_far) I.duality.hom.tendsto)) (cd.N - r) r := by
  rw [bx_comp1, bx_comp_right]
  · refine bx_congr _ _ (fun _ ↦ rfl) (fun i ↦ ?_) _ _
    erw [HSFormal.Cubical.BasedComplex.ControlledSeq.nearProj_transpose, nearProj_mul_mul_nearIncl] <;> rfl
  · intro i κ σ hne hσ
    rw [transpose_apply] at hne
    obtain rfl := nearProj_ne_zero hne
    exact hσ
  · intro i κ σ hne hσ; rw [I.deg_mφ hne, hσ]; ring

theorem conj_eq : Compression.dualHom cd.B1S.inv cd.N I.quotMap ≫ (I.uncompressed.map cd.proj).φ ≫
    I.quotMap = (I.compressed.map cd.push).φ := by
  ext r
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, dualHom_f, quotMap_f, quotMap_f,
    star_bx, uncompressed_proj_φ_f, compressed_push_φ_f]
  exact I.conj_f r

def isometry : (I.uncompressed.map cd.proj).HomotopyIsometry (I.compressed.map cd.push) where
  f := I.quotMap
  g := I.sectMap
  f_kar := by rw [uncompressed_proj_p, compressed_push_p, Category.id_comp, Category.comp_id]
  g_kar := by rw [uncompressed_proj_p, compressed_push_p, Category.id_comp, Category.comp_id]
  fg := Homotopy.ofEq (by rw [quot_sect, uncompressed_proj_p])
  gf := Homotopy.ofEq (by rw [sect_quot, compressed_push_p])
  conj := Homotopy.ofEq I.conj_eq

theorem push_cls_compressed :
    LTheory.Lconc.map cd.push (LTheory.Lconc.cls I.compressed) = LTheory.Lconc.map cd.proj (LTheory.Lconc.cls I.uncompressed) := by
  rw [LTheory.Lconc.map_cls, LTheory.Lconc.map_cls]
  exact (LTheory.Lconc.cls_eq_of_isometry I.isometry).symm

end ChainModelInput

theorem classConstruction_of_chainModel {germ : HSFormal.ManifoldGerm}
    (h : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [LocallyCompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] [AddAction ℤ_[p] M]
      [ContinuousVAdd ℤ_[p] M] (d : HSFormal.FixedData p n M),
      ∃ (Γ : HSFormal.TailGroups p d.Cp) (I : ChainModelInput d.control Γ.π),
        LTheory.Lconc.map d.control.proj (LTheory.Lconc.cls I.uncompressed) =
          LTheory.Lconc.map d.control.proj (germ d.control d.fhatS)) :
    HSFormal.ClassConstruction germ := by
  intro p _ n M _ _ _ _ _ _ _ _ d
  obtain ⟨Γ, I, hI⟩ := h p n M d
  exact ⟨Γ, I.sheetData, I.push_cls_compressed.trans hI⟩

theorem classConstruction'_of_chainModel {germ : HSFormal.ManifoldGerm}
    (h : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [LocallyCompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M] [AddAction ℤ_[p] M]
      [ContinuousVAdd ℤ_[p] M] (d : HSFormal.FixedData p n M),
      ∃ (Γ : HSFormal.TailGroups p d.Cp) (I : ChainModelInput d.control Γ.π),
        LTheory.Lconc.map d.control.proj (LTheory.Lconc.cls I.uncompressed) =
          LTheory.Lconc.map d.control.proj (germ d.control d.fhatS)) :
    HSFormal.ClassConstruction' germ :=
  classConstruction'_of (classConstruction_of_chainModel h)

end HSFormal.Prop92

namespace HSFormal.FixedData

open HSFormal.Prop92 HSFormal.LTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {M : Type*} [TopologicalSpace M] [AddAction ℤ_[p] M]
  [ContinuousVAdd ℤ_[p] M] [LocallyCompactSpace M] [FirstCountableTopology M] [T2Space M]
  (d : HSFormal.FixedData p n M)


variable [Fact HSFormal.SphereSelfMapSurjective]

def chainModelInput : ChainModelInput d.control d.toTailGroups.π where
  D := d.seqW
  dimLE := d.seqW_dimLE
  duality := d.seqWDuality
  ρ := d.chainModelData.ρ
  buf := d.chainModelData.buf
  far := d.chainModelData.far
  decFar := d.chainModelData.decFar
  isSub_far := d.chainModelData.isSub_far
  t := d.chainModelData.t
  R_lt_t := d.chainModelData.R_lt_t
  far_dist := d.chainModelData.far_dist
  near_buf := d.chainModelData.near_buf
  d_buf := d.chainModelData.d_buf
  φ_buf := d.chainModelData.φ_buf
  b_buf := d.chainModelData.b_buf
  homInv_buf := d.chainModelData.homInv_buf
  invHom_buf := d.chainModelData.invHom_buf
  a := d.chainModelData.a
  a_one := d.chainModelData.a_one
  a_f := d.chainModelData.a_f
  a_buf := d.chainModelData.a_buf
  B := d.chainModelData.B
  B_f := d.chainModelData.B_f
  B_buf := d.chainModelData.B_buf
  V := d.chainModelData.V
  V_f := d.chainModelData.V_f
  V_buf := d.chainModelData.V_buf

theorem cls_chainModelInput_uncompressed :
    LTheory.Lconc.cls d.chainModelInput.uncompressed = HSFormal.manifoldGerm d.control d.fhatS := by
  rw [d.manifoldGerm_fhatS]
  rfl

end HSFormal.FixedData

namespace HSFormal.Prop92


variable [Fact HSFormal.SphereSelfMapSurjective]

theorem classConstruction_manifoldGerm : HSFormal.ClassConstruction HSFormal.manifoldGerm :=
  classConstruction_of_chainModel fun _ _ _ _ _ _ _ _ _ _ _ _ d ↦
    ⟨d.toTailGroups, d.chainModelInput, by rw [d.cls_chainModelInput_uncompressed]⟩

theorem classConstruction'_manifoldGerm : HSFormal.ClassConstruction' HSFormal.manifoldGerm :=
  classConstruction'_of classConstruction_manifoldGerm

end HSFormal.Prop92
end

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2
end

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := fun hSph ↦ letI : Fact OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.SphereSelfMapSurjective := ⟨hSph⟩; OMA.R_Hilbert5_hilbert_smith_padic_formulation_R2.HSFormal.Prop92.classConstruction'_manifoldGerm
