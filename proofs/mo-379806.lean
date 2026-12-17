import OMAStatements.S_mo_379806
import Mathlib

/-!
Disproof of MO 379806 (two knots with the same Dowker-Thistlethwaite code have
isomorphic knot groups).

We take the 8-crossing non-invertible knot K = 8_17 and form the two 16-crossing
planar connected-sum diagrams D = 8_17 # 8_17 and E = 8_17 # mirror(8_17).
Both are planar (18 face cycles) and have identical DT codes. Using the finite
semidirect product H = (Fin 5 → ZMod 7) ⋊ (Equiv.Perm (Fin 5) × ZMod 3), we show
  Nat.card (D.knotGroup →* H) = ∑ h : H, knotCount h * knotCount h
  Nat.card (E.knotGroup →* H) = ∑ h : H, knotCount h * knotCount h⁻¹
and exhibit h₀ ∈ H with knotCount h₀ ≥ 2 and knotCount h₀⁻¹ ≤ 1, whence
  Nat.card (E.knotGroup →* H) < Nat.card (D.knotGroup →* H),
so D.knotGroup and E.knotGroup are not isomorphic.
-/

namespace MO379806

open OMA.S_mo_379806

/-! ## Section 1: The two 16-crossing diagrams D = 8_17 # 8_17 and E = 8_17 # mirror(8_17) -/

private def ep16Fun (x : Fin 16) : Fin 16 :=
  match x.val with
  | 0 => 2
  | 1 => 3
  | 2 => 5
  | 3 => 6
  | 4 => 1
  | 5 => 7
  | 6 => 0
  | 7 => 4
  | 8 => 10
  | 9 => 11
  | 10 => 13
  | 11 => 14
  | 12 => 9
  | 13 => 15
  | 14 => 8
  | _ => 12

private def ep16Inv (x : Fin 16) : Fin 16 :=
  match x.val with
  | 0 => 6
  | 1 => 4
  | 2 => 0
  | 3 => 1
  | 4 => 7
  | 5 => 2
  | 6 => 3
  | 7 => 5
  | 8 => 14
  | 9 => 12
  | 10 => 8
  | 11 => 9
  | 12 => 15
  | 13 => 10
  | 14 => 11
  | _ => 13

private def ep16 : Equiv.Perm (Fin 16) where
  toFun := ep16Fun
  invFun := ep16Inv
  left_inv := by decide
  right_inv := by decide

private def ccwD (x : Fin 16) : Bool :=
  match x.val with
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => false
  | 4 => true
  | 5 => false
  | 6 => true
  | 7 => false
  | 8 => false
  | 9 => true
  | 10 => true
  | 11 => false
  | 12 => true
  | 13 => false
  | 14 => true
  | _ => false

private def ccwE (x : Fin 16) : Bool :=
  match x.val with
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => false
  | 4 => true
  | 5 => false
  | 6 => true
  | 7 => false
  | 8 => true
  | 9 => false
  | 10 => false
  | 11 => true
  | 12 => false
  | 13 => true
  | 14 => false
  | _ => true

private def diagD : Diagram 16 where
  evenPartner := ep16
  evenUnder := fun _ => true
  oddOutToEvenOutCCW := ccwD

private def diagE : Diagram 16 where
  evenPartner := ep16
  evenUnder := fun _ => true
  oddOutToEvenOutCCW := ccwE

private lemma diag_code_eq : diagD.code = diagE.code := by
  unfold Diagram.code diagD diagE
  rfl

private def faceIdD : Dart 16 → Fin 18
  | ((s, e), o) =>
    match 4 * s.val + 2 * e.toNat + o.toNat with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | 4 => 4
    | 5 => 5
    | 6 => 6
    | 7 => 7
    | 8 => 4
    | 9 => 0
    | 10 => 2
    | 11 => 8
    | 12 => 1
    | 13 => 5
    | 14 => 3
    | 15 => 6
    | 16 => 4
    | 17 => 5
    | 18 => 7
    | 19 => 8
    | 20 => 9
    | 21 => 0
    | 22 => 7
    | 23 => 2
    | 24 => 4
    | 25 => 1
    | 26 => 3
    | 27 => 8
    | 28 => 5
    | 29 => 9
    | 30 => 7
    | 31 => 8
    | 32 => 0
    | 33 => 10
    | 34 => 11
    | 35 => 12
    | 36 => 13
    | 37 => 14
    | 38 => 15
    | 39 => 16
    | 40 => 13
    | 41 => 0
    | 42 => 11
    | 43 => 8
    | 44 => 10
    | 45 => 14
    | 46 => 12
    | 47 => 15
    | 48 => 13
    | 49 => 14
    | 50 => 16
    | 51 => 8
    | 52 => 17
    | 53 => 0
    | 54 => 16
    | 55 => 11
    | 56 => 13
    | 57 => 10
    | 58 => 12
    | 59 => 8
    | 60 => 14
    | 61 => 17
    | 62 => 16
    | _ => 8

private def faceRepD (x : Fin 18) : Dart 16 :=
  match x.val with
  | 0 => ((0, false), false)
  | 1 => ((0, false), true)
  | 2 => ((0, true), false)
  | 3 => ((0, true), true)
  | 4 => ((1, false), false)
  | 5 => ((1, false), true)
  | 6 => ((1, true), false)
  | 7 => ((1, true), true)
  | 8 => ((2, true), true)
  | 9 => ((5, false), false)
  | 10 => ((8, false), true)
  | 11 => ((8, true), false)
  | 12 => ((8, true), true)
  | 13 => ((9, false), false)
  | 14 => ((9, false), true)
  | 15 => ((9, true), false)
  | 16 => ((9, true), true)
  | _ => ((13, false), false)

private def stepToRepD : Dart 16 → ℕ
  | ((s, e), o) =>
    match 4 * s.val + 2 * e.toNat + o.toNat with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 2
    | 9 => 1
    | 10 => 2
    | 11 => 0
    | 12 => 1
    | 13 => 1
    | 14 => 2
    | 15 => 1
    | 16 => 1
    | 17 => 3
    | 18 => 1
    | 19 => 6
    | 20 => 0
    | 21 => 2
    | 22 => 3
    | 23 => 1
    | 24 => 3
    | 25 => 2
    | 26 => 1
    | 27 => 7
    | 28 => 2
    | 29 => 1
    | 30 => 2
    | 31 => 5
    | 32 => 3
    | 33 => 0
    | 34 => 0
    | 35 => 0
    | 36 => 0
    | 37 => 0
    | 38 => 0
    | 39 => 0
    | 40 => 2
    | 41 => 4
    | 42 => 2
    | 43 => 4
    | 44 => 1
    | 45 => 1
    | 46 => 2
    | 47 => 1
    | 48 => 1
    | 49 => 3
    | 50 => 1
    | 51 => 2
    | 52 => 0
    | 53 => 5
    | 54 => 3
    | 55 => 1
    | 56 => 3
    | 57 => 2
    | 58 => 1
    | 59 => 3
    | 60 => 2
    | 61 => 1
    | 62 => 2
    | _ => 1

private def faceIdE : Dart 16 → Fin 18
  | ((s, e), o) =>
    match 4 * s.val + 2 * e.toNat + o.toNat with
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | 4 => 4
    | 5 => 5
    | 6 => 6
    | 7 => 7
    | 8 => 4
    | 9 => 0
    | 10 => 2
    | 11 => 8
    | 12 => 1
    | 13 => 5
    | 14 => 3
    | 15 => 6
    | 16 => 4
    | 17 => 5
    | 18 => 7
    | 19 => 8
    | 20 => 9
    | 21 => 0
    | 22 => 7
    | 23 => 2
    | 24 => 4
    | 25 => 1
    | 26 => 3
    | 27 => 8
    | 28 => 5
    | 29 => 9
    | 30 => 7
    | 31 => 8
    | 32 => 0
    | 33 => 10
    | 34 => 11
    | 35 => 12
    | 36 => 13
    | 37 => 14
    | 38 => 15
    | 39 => 12
    | 40 => 16
    | 41 => 10
    | 42 => 8
    | 43 => 11
    | 44 => 0
    | 45 => 13
    | 46 => 15
    | 47 => 12
    | 48 => 14
    | 49 => 16
    | 50 => 15
    | 51 => 17
    | 52 => 0
    | 53 => 16
    | 54 => 8
    | 55 => 12
    | 56 => 10
    | 57 => 13
    | 58 => 11
    | 59 => 15
    | 60 => 0
    | 61 => 16
    | 62 => 17
    | _ => 8

private def faceRepE (x : Fin 18) : Dart 16 :=
  match x.val with
  | 0 => ((0, false), false)
  | 1 => ((0, false), true)
  | 2 => ((0, true), false)
  | 3 => ((0, true), true)
  | 4 => ((1, false), false)
  | 5 => ((1, false), true)
  | 6 => ((1, true), false)
  | 7 => ((1, true), true)
  | 8 => ((2, true), true)
  | 9 => ((5, false), false)
  | 10 => ((8, false), true)
  | 11 => ((8, true), false)
  | 12 => ((8, true), true)
  | 13 => ((9, false), false)
  | 14 => ((9, false), true)
  | 15 => ((9, true), false)
  | 16 => ((10, false), false)
  | _ => ((12, true), true)

private def stepToRepE : Dart 16 → ℕ
  | ((s, e), o) =>
    match 4 * s.val + 2 * e.toNat + o.toNat with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 0
    | 5 => 0
    | 6 => 0
    | 7 => 0
    | 8 => 2
    | 9 => 1
    | 10 => 2
    | 11 => 0
    | 12 => 1
    | 13 => 1
    | 14 => 2
    | 15 => 1
    | 16 => 1
    | 17 => 3
    | 18 => 1
    | 19 => 5
    | 20 => 0
    | 21 => 2
    | 22 => 3
    | 23 => 1
    | 24 => 3
    | 25 => 2
    | 26 => 1
    | 27 => 6
    | 28 => 2
    | 29 => 1
    | 30 => 2
    | 31 => 4
    | 32 => 3
    | 33 => 0
    | 34 => 0
    | 35 => 0
    | 36 => 0
    | 37 => 0
    | 38 => 0
    | 39 => 2
    | 40 => 0
    | 41 => 1
    | 42 => 3
    | 43 => 2
    | 44 => 4
    | 45 => 1
    | 46 => 3
    | 47 => 3
    | 48 => 1
    | 49 => 3
    | 50 => 1
    | 51 => 0
    | 52 => 6
    | 53 => 1
    | 54 => 2
    | 55 => 1
    | 56 => 2
    | 57 => 2
    | 58 => 1
    | 59 => 2
    | 60 => 5
    | 61 => 2
    | 62 => 1
    | _ => 1

private lemma map_eq_of_sameCycle {α β : Type*} (f : Equiv.Perm α) (g : α → β)
    (hstep : ∀ x, g (f x) = g x) {x y : α} (h : f.SameCycle x y) : g x = g y := by
  obtain ⟨k, rfl⟩ := h
  have hinv : ∀ x, g (f⁻¹ x) = g x := fun x => by
    have := hstep (f⁻¹ x)
    simpa using this.symm
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hadd : (f ^ ((n : ℤ) + 1)) x = f ((f ^ (n : ℤ)) x) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rw [hadd, hstep]
    exact ih
  | pred n ih =>
    have hsub : (f ^ (-(n : ℤ) - 1)) x = f⁻¹ ((f ^ (-(n : ℤ))) x) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    rw [hsub, hinv]
    exact ih

private lemma sameCycle_of_iterate {α : Type*} (f : Equiv.Perm α) (k : ℕ) (x : α) :
    f.SameCycle x (f^[k] x) := by
  refine ⟨(k : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]

private lemma card_quotient_sameCycle {α : Type*} (f : Equiv.Perm α) (m : ℕ)
    (fid : α → Fin m) (rep : Fin m → α) (step : α → ℕ)
    (hinv : ∀ x, fid (f x) = fid x)
    (hrep : ∀ i, fid (rep i) = i)
    (hstep : ∀ x, f^[step x] x = rep (fid x)) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) = m := by
  let e : Quotient (Equiv.Perm.SameCycle.setoid f) ≃ Fin m :=
    { toFun := Quotient.lift fid (fun _ _ h => map_eq_of_sameCycle f fid hinv h)
      invFun := fun i => Quotient.mk _ (rep i)
      left_inv := fun q => Quotient.inductionOn q fun x => by
        apply Quotient.sound
        change f.SameCycle (rep (fid x)) x
        rw [← hstep x]
        exact (sameCycle_of_iterate f (step x) x).symm
      right_inv := fun i => hrep i }
  rw [Nat.card_congr e, Nat.card_fin]

private lemma diagD_planar : diagD.IsPlanar := by
  right
  exact card_quotient_sameCycle diagD.face 18 faceIdD faceRepD stepToRepD
    (by decide) (by decide) (by decide)

private lemma diagE_planar : diagE.IsPlanar := by
  right
  exact card_quotient_sameCycle diagE.face 18 faceIdE faceRepE stepToRepE
    (by decide) (by decide) (by decide)

/-! ## Section 2: Knot8 / Knot8Mir relations and connected-sum decomposition -/

private def IsKnot8 {G : Type*} [Group G] (x : Fin 8 → G) : Prop :=
  (x 0)⁻¹ * x 2 * x 0 = x 3 ∧
  x 1 * x 3 * (x 1)⁻¹ = x 4 ∧
  x 2 * x 5 * (x 2)⁻¹ = x 6 ∧
  (x 3)⁻¹ * x 6 * x 3 = x 7 ∧
  x 4 * x 1 * (x 4)⁻¹ = x 2 ∧
  (x 5)⁻¹ * x 7 * x 5 = x 0 ∧
  x 6 * x 0 * (x 6)⁻¹ = x 1 ∧
  (x 7)⁻¹ * x 4 * x 7 = x 5

private def IsKnot8Mir {G : Type*} [Group G] (x : Fin 8 → G) : Prop :=
  x 0 * x 2 * (x 0)⁻¹ = x 3 ∧
  (x 1)⁻¹ * x 3 * x 1 = x 4 ∧
  (x 2)⁻¹ * x 5 * x 2 = x 6 ∧
  x 3 * x 6 * (x 3)⁻¹ = x 7 ∧
  (x 4)⁻¹ * x 1 * x 4 = x 2 ∧
  x 5 * x 7 * (x 5)⁻¹ = x 0 ∧
  (x 6)⁻¹ * x 0 * x 6 = x 1 ∧
  x 7 * x 4 * (x 7)⁻¹ = x 5

private lemma inv_conj_pos {G : Type*} [Group G] {a b c : G}
    (h : a * b * a⁻¹ = c) : (a⁻¹)⁻¹ * b⁻¹ * a⁻¹ = c⁻¹ := by
  rw [inv_inv, ← h]; group

private lemma inv_conj_neg {G : Type*} [Group G] {a b c : G}
    (h : a⁻¹ * b * a = c) : a⁻¹ * b⁻¹ * (a⁻¹)⁻¹ = c⁻¹ := by
  rw [inv_inv, ← h]; group

private lemma knot8Mir_iff_inv {G : Type*} [Group G] (y : Fin 8 → G) :
    IsKnot8Mir y ↔ IsKnot8 (fun i => (y i)⁻¹) := by
  constructor
  · rintro ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := inv_conj_pos r0; simpa using this
    · have := inv_conj_neg r1; simpa using this
    · have := inv_conj_neg r2; simpa using this
    · have := inv_conj_pos r3; simpa using this
    · have := inv_conj_neg r4; simpa using this
    · have := inv_conj_pos r5; simpa using this
    · have := inv_conj_neg r6; simpa using this
    · have := inv_conj_pos r7; simpa using this
  · rintro ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := inv_conj_neg r0; simpa using this
    · have := inv_conj_pos r1; simpa using this
    · have := inv_conj_pos r2; simpa using this
    · have := inv_conj_neg r3; simpa using this
    · have := inv_conj_pos r4; simpa using this
    · have := inv_conj_neg r5; simpa using this
    · have := inv_conj_pos r6; simpa using this
    · have := inv_conj_neg r7; simpa using this

private lemma tangle_eq_x0 {G : Type*} [Group G] (x : Fin 16 → G)
    (h0 : (x 0)⁻¹ * x 2 * x 0 = x 3)
    (h1 : x 1 * x 3 * (x 1)⁻¹ = x 4)
    (h2 : x 2 * x 5 * (x 2)⁻¹ = x 6)
    (h3 : (x 3)⁻¹ * x 6 * x 3 = x 7)
    (h4 : x 4 * x 1 * (x 4)⁻¹ = x 2)
    (h5 : (x 5)⁻¹ * x 7 * x 5 = x 8)
    (h6 : x 6 * x 0 * (x 6)⁻¹ = x 1)
    (h7 : (x 7)⁻¹ * x 4 * x 7 = x 5) :
    x 0 = x 8 := by
  have r0 : x 2 * x 0 = x 0 * x 3 := by rw [← h0]; group
  have r1 : x 1 * x 3 = x 4 * x 1 := by rw [← h1]; group
  have r2 : x 2 * x 5 = x 6 * x 2 := by rw [← h2]; group
  have r3 : x 6 * x 3 = x 3 * x 7 := by rw [← h3]; group
  have r4 : x 4 * x 1 = x 2 * x 4 := by rw [← h4]; group
  have r5 : x 7 * x 5 = x 5 * x 8 := by rw [← h5]; group
  have r6 : x 6 * x 0 = x 1 * x 6 := by rw [← h6]; group
  have r7 : x 4 * x 7 = x 7 * x 5 := by rw [← h7]; group
  have hcalc : x 2 * x 5 * x 0 = x 2 * x 5 * x 8 := by
    calc x 2 * x 5 * x 0
        = x 6 * x 2 * x 0 := by rw [r2]
      _ = x 6 * (x 2 * x 0) := by rw [mul_assoc]
      _ = x 6 * (x 0 * x 3) := by rw [r0]
      _ = x 6 * x 0 * x 3 := by rw [← mul_assoc]
      _ = x 1 * x 6 * x 3 := by rw [r6]
      _ = x 1 * (x 6 * x 3) := by rw [mul_assoc]
      _ = x 1 * (x 3 * x 7) := by rw [r3]
      _ = x 1 * x 3 * x 7 := by rw [← mul_assoc]
      _ = x 4 * x 1 * x 7 := by rw [r1]
      _ = x 2 * x 4 * x 7 := by rw [r4]
      _ = x 2 * (x 4 * x 7) := by rw [mul_assoc]
      _ = x 2 * (x 7 * x 5) := by rw [r7]
      _ = x 2 * (x 5 * x 8) := by rw [r5]
      _ = x 2 * x 5 * x 8 := by rw [← mul_assoc]
  exact mul_left_cancel hcalc

private lemma rel_iff_pos {G : Type*} [Group G] (x : Fin 16 → G) (a b c : Fin 16) :
    FreeGroup.lift x (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of c)⁻¹) = 1 ↔
      x a * x b * (x a)⁻¹ = x c := by
  simp [mul_inv_eq_one]

private lemma rel_iff_neg {G : Type*} [Group G] (x : Fin 16 → G) (a b c : Fin 16) :
    FreeGroup.lift x ((FreeGroup.of a)⁻¹ * FreeGroup.of b * ((FreeGroup.of a)⁻¹)⁻¹ * (FreeGroup.of c)⁻¹) = 1 ↔
      (x a)⁻¹ * x b * x a = x c := by
  simp [mul_inv_eq_one]

private lemma diagD_rel_eval {G : Type*} [Group G] (x : Fin 16 → G) :
    (∀ i : Fin 16, FreeGroup.lift x (diagD.wirtingerRelator i) = 1) ↔
      (IsKnot8 (fun i : Fin 8 => x ⟨i.val, by omega⟩) ∧
       IsKnot8 (fun i : Fin 8 => x ⟨i.val + 8, by omega⟩) ∧
       x 0 = x 8) := by
  have hw0 : diagD.wirtingerRelator (0 : Fin 16) = (FreeGroup.of (0 : Fin 16))⁻¹ * FreeGroup.of 2 * ((FreeGroup.of 0)⁻¹)⁻¹ * (FreeGroup.of 3)⁻¹ := by decide
  have hw1 : diagD.wirtingerRelator (1 : Fin 16) = FreeGroup.of (1 : Fin 16) * FreeGroup.of 3 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 4)⁻¹ := by decide
  have hw2 : diagD.wirtingerRelator (2 : Fin 16) = FreeGroup.of (2 : Fin 16) * FreeGroup.of 5 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 6)⁻¹ := by decide
  have hw3 : diagD.wirtingerRelator (3 : Fin 16) = (FreeGroup.of (3 : Fin 16))⁻¹ * FreeGroup.of 6 * ((FreeGroup.of 3)⁻¹)⁻¹ * (FreeGroup.of 7)⁻¹ := by decide
  have hw4 : diagD.wirtingerRelator (4 : Fin 16) = FreeGroup.of (4 : Fin 16) * FreeGroup.of 1 * (FreeGroup.of 4)⁻¹ * (FreeGroup.of 2)⁻¹ := by decide
  have hw5 : diagD.wirtingerRelator (5 : Fin 16) = (FreeGroup.of (5 : Fin 16))⁻¹ * FreeGroup.of 7 * ((FreeGroup.of 5)⁻¹)⁻¹ * (FreeGroup.of 8)⁻¹ := by decide
  have hw6 : diagD.wirtingerRelator (6 : Fin 16) = FreeGroup.of (6 : Fin 16) * FreeGroup.of 0 * (FreeGroup.of 6)⁻¹ * (FreeGroup.of 1)⁻¹ := by decide
  have hw7 : diagD.wirtingerRelator (7 : Fin 16) = (FreeGroup.of (7 : Fin 16))⁻¹ * FreeGroup.of 4 * ((FreeGroup.of 7)⁻¹)⁻¹ * (FreeGroup.of 5)⁻¹ := by decide
  have hw8 : diagD.wirtingerRelator (8 : Fin 16) = (FreeGroup.of (8 : Fin 16))⁻¹ * FreeGroup.of 10 * ((FreeGroup.of 8)⁻¹)⁻¹ * (FreeGroup.of 11)⁻¹ := by decide
  have hw9 : diagD.wirtingerRelator (9 : Fin 16) = FreeGroup.of (9 : Fin 16) * FreeGroup.of 11 * (FreeGroup.of 9)⁻¹ * (FreeGroup.of 12)⁻¹ := by decide
  have hw10 : diagD.wirtingerRelator (10 : Fin 16) = FreeGroup.of (10 : Fin 16) * FreeGroup.of 13 * (FreeGroup.of 10)⁻¹ * (FreeGroup.of 14)⁻¹ := by decide
  have hw11 : diagD.wirtingerRelator (11 : Fin 16) = (FreeGroup.of (11 : Fin 16))⁻¹ * FreeGroup.of 14 * ((FreeGroup.of 11)⁻¹)⁻¹ * (FreeGroup.of 15)⁻¹ := by decide
  have hw12 : diagD.wirtingerRelator (12 : Fin 16) = FreeGroup.of (12 : Fin 16) * FreeGroup.of 9 * (FreeGroup.of 12)⁻¹ * (FreeGroup.of 10)⁻¹ := by decide
  have hw13 : diagD.wirtingerRelator (13 : Fin 16) = (FreeGroup.of (13 : Fin 16))⁻¹ * FreeGroup.of 15 * ((FreeGroup.of 13)⁻¹)⁻¹ * (FreeGroup.of 0)⁻¹ := by decide
  have hw14 : diagD.wirtingerRelator (14 : Fin 16) = FreeGroup.of (14 : Fin 16) * FreeGroup.of 8 * (FreeGroup.of 14)⁻¹ * (FreeGroup.of 9)⁻¹ := by decide
  have hw15 : diagD.wirtingerRelator (15 : Fin 16) = (FreeGroup.of (15 : Fin 16))⁻¹ * FreeGroup.of 12 * ((FreeGroup.of 15)⁻¹)⁻¹ * (FreeGroup.of 13)⁻¹ := by decide
  have h16 : (∀ i : Fin 16, FreeGroup.lift x (diagD.wirtingerRelator i) = 1) ↔
      ((x 0)⁻¹ * x 2 * x 0 = x 3 ∧
       x 1 * x 3 * (x 1)⁻¹ = x 4 ∧
       x 2 * x 5 * (x 2)⁻¹ = x 6 ∧
       (x 3)⁻¹ * x 6 * x 3 = x 7 ∧
       x 4 * x 1 * (x 4)⁻¹ = x 2 ∧
       (x 5)⁻¹ * x 7 * x 5 = x 8 ∧
       x 6 * x 0 * (x 6)⁻¹ = x 1 ∧
       (x 7)⁻¹ * x 4 * x 7 = x 5 ∧
       (x 8)⁻¹ * x 10 * x 8 = x 11 ∧
       x 9 * x 11 * (x 9)⁻¹ = x 12 ∧
       x 10 * x 13 * (x 10)⁻¹ = x 14 ∧
       (x 11)⁻¹ * x 14 * x 11 = x 15 ∧
       x 12 * x 9 * (x 12)⁻¹ = x 10 ∧
       (x 13)⁻¹ * x 15 * x 13 = x 0 ∧
       x 14 * x 8 * (x 14)⁻¹ = x 9 ∧
       (x 15)⁻¹ * x 12 * x 15 = x 13) := by
    constructor
    · intro h
      refine ⟨
        (rel_iff_neg x 0 2 3).mp (by simpa only [hw0] using h 0),
        (rel_iff_pos x 1 3 4).mp (by simpa only [hw1] using h 1),
        (rel_iff_pos x 2 5 6).mp (by simpa only [hw2] using h 2),
        (rel_iff_neg x 3 6 7).mp (by simpa only [hw3] using h 3),
        (rel_iff_pos x 4 1 2).mp (by simpa only [hw4] using h 4),
        (rel_iff_neg x 5 7 8).mp (by simpa only [hw5] using h 5),
        (rel_iff_pos x 6 0 1).mp (by simpa only [hw6] using h 6),
        (rel_iff_neg x 7 4 5).mp (by simpa only [hw7] using h 7),
        (rel_iff_neg x 8 10 11).mp (by simpa only [hw8] using h 8),
        (rel_iff_pos x 9 11 12).mp (by simpa only [hw9] using h 9),
        (rel_iff_pos x 10 13 14).mp (by simpa only [hw10] using h 10),
        (rel_iff_neg x 11 14 15).mp (by simpa only [hw11] using h 11),
        (rel_iff_pos x 12 9 10).mp (by simpa only [hw12] using h 12),
        (rel_iff_neg x 13 15 0).mp (by simpa only [hw13] using h 13),
        (rel_iff_pos x 14 8 9).mp (by simpa only [hw14] using h 14),
        (rel_iff_neg x 15 12 13).mp (by simpa only [hw15] using h 15)⟩
    · rintro ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩ i
      fin_cases i
      · change FreeGroup.lift x (diagD.wirtingerRelator 0) = 1; rw [hw0]; exact (rel_iff_neg x 0 2 3).mpr r0
      · change FreeGroup.lift x (diagD.wirtingerRelator 1) = 1; rw [hw1]; exact (rel_iff_pos x 1 3 4).mpr r1
      · change FreeGroup.lift x (diagD.wirtingerRelator 2) = 1; rw [hw2]; exact (rel_iff_pos x 2 5 6).mpr r2
      · change FreeGroup.lift x (diagD.wirtingerRelator 3) = 1; rw [hw3]; exact (rel_iff_neg x 3 6 7).mpr r3
      · change FreeGroup.lift x (diagD.wirtingerRelator 4) = 1; rw [hw4]; exact (rel_iff_pos x 4 1 2).mpr r4
      · change FreeGroup.lift x (diagD.wirtingerRelator 5) = 1; rw [hw5]; exact (rel_iff_neg x 5 7 8).mpr r5
      · change FreeGroup.lift x (diagD.wirtingerRelator 6) = 1; rw [hw6]; exact (rel_iff_pos x 6 0 1).mpr r6
      · change FreeGroup.lift x (diagD.wirtingerRelator 7) = 1; rw [hw7]; exact (rel_iff_neg x 7 4 5).mpr r7
      · change FreeGroup.lift x (diagD.wirtingerRelator 8) = 1; rw [hw8]; exact (rel_iff_neg x 8 10 11).mpr r8
      · change FreeGroup.lift x (diagD.wirtingerRelator 9) = 1; rw [hw9]; exact (rel_iff_pos x 9 11 12).mpr r9
      · change FreeGroup.lift x (diagD.wirtingerRelator 10) = 1; rw [hw10]; exact (rel_iff_pos x 10 13 14).mpr r10
      · change FreeGroup.lift x (diagD.wirtingerRelator 11) = 1; rw [hw11]; exact (rel_iff_neg x 11 14 15).mpr r11
      · change FreeGroup.lift x (diagD.wirtingerRelator 12) = 1; rw [hw12]; exact (rel_iff_pos x 12 9 10).mpr r12
      · change FreeGroup.lift x (diagD.wirtingerRelator 13) = 1; rw [hw13]; exact (rel_iff_neg x 13 15 0).mpr r13
      · change FreeGroup.lift x (diagD.wirtingerRelator 14) = 1; rw [hw14]; exact (rel_iff_pos x 14 8 9).mpr r14
      · change FreeGroup.lift x (diagD.wirtingerRelator 15) = 1; rw [hw15]; exact (rel_iff_neg x 15 12 13).mpr r15
  rw [h16]
  unfold IsKnot8
  constructor
  · rintro ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
    have h08 : x 0 = x 8 := tangle_eq_x0 x r0 r1 r2 r3 r4 r5 r6 r7
    refine ⟨⟨r0, r1, r2, r3, r4, ?_, r6, r7⟩, ⟨r8, r9, r10, r11, r12, ?_, r14, r15⟩, h08⟩
    · simpa [h08] using r5
    · simpa [h08] using r13
  · rintro ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, ⟨r8, r9, r10, r11, r12, r13, r14, r15⟩, h08⟩
    refine ⟨r0, r1, r2, r3, r4, ?_, r6, r7, r8, r9, r10, r11, r12, ?_, r14, r15⟩
    · simpa [h08] using r5
    · simpa [h08] using r13

private lemma diagE_rel_eval {G : Type*} [Group G] (x : Fin 16 → G) :
    (∀ i : Fin 16, FreeGroup.lift x (diagE.wirtingerRelator i) = 1) ↔
      (IsKnot8 (fun i : Fin 8 => x ⟨i.val, by omega⟩) ∧
       IsKnot8Mir (fun i : Fin 8 => x ⟨i.val + 8, by omega⟩) ∧
       x 0 = x 8) := by
  have hw0 : diagE.wirtingerRelator (0 : Fin 16) = (FreeGroup.of (0 : Fin 16))⁻¹ * FreeGroup.of 2 * ((FreeGroup.of 0)⁻¹)⁻¹ * (FreeGroup.of 3)⁻¹ := by decide
  have hw1 : diagE.wirtingerRelator (1 : Fin 16) = FreeGroup.of (1 : Fin 16) * FreeGroup.of 3 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 4)⁻¹ := by decide
  have hw2 : diagE.wirtingerRelator (2 : Fin 16) = FreeGroup.of (2 : Fin 16) * FreeGroup.of 5 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 6)⁻¹ := by decide
  have hw3 : diagE.wirtingerRelator (3 : Fin 16) = (FreeGroup.of (3 : Fin 16))⁻¹ * FreeGroup.of 6 * ((FreeGroup.of 3)⁻¹)⁻¹ * (FreeGroup.of 7)⁻¹ := by decide
  have hw4 : diagE.wirtingerRelator (4 : Fin 16) = FreeGroup.of (4 : Fin 16) * FreeGroup.of 1 * (FreeGroup.of 4)⁻¹ * (FreeGroup.of 2)⁻¹ := by decide
  have hw5 : diagE.wirtingerRelator (5 : Fin 16) = (FreeGroup.of (5 : Fin 16))⁻¹ * FreeGroup.of 7 * ((FreeGroup.of 5)⁻¹)⁻¹ * (FreeGroup.of 8)⁻¹ := by decide
  have hw6 : diagE.wirtingerRelator (6 : Fin 16) = FreeGroup.of (6 : Fin 16) * FreeGroup.of 0 * (FreeGroup.of 6)⁻¹ * (FreeGroup.of 1)⁻¹ := by decide
  have hw7 : diagE.wirtingerRelator (7 : Fin 16) = (FreeGroup.of (7 : Fin 16))⁻¹ * FreeGroup.of 4 * ((FreeGroup.of 7)⁻¹)⁻¹ * (FreeGroup.of 5)⁻¹ := by decide
  have hw8 : diagE.wirtingerRelator (8 : Fin 16) = FreeGroup.of (8 : Fin 16) * FreeGroup.of 10 * (FreeGroup.of 8)⁻¹ * (FreeGroup.of 11)⁻¹ := by decide
  have hw9 : diagE.wirtingerRelator (9 : Fin 16) = (FreeGroup.of (9 : Fin 16))⁻¹ * FreeGroup.of 11 * ((FreeGroup.of 9)⁻¹)⁻¹ * (FreeGroup.of 12)⁻¹ := by decide
  have hw10 : diagE.wirtingerRelator (10 : Fin 16) = (FreeGroup.of (10 : Fin 16))⁻¹ * FreeGroup.of 13 * ((FreeGroup.of 10)⁻¹)⁻¹ * (FreeGroup.of 14)⁻¹ := by decide
  have hw11 : diagE.wirtingerRelator (11 : Fin 16) = FreeGroup.of (11 : Fin 16) * FreeGroup.of 14 * (FreeGroup.of 11)⁻¹ * (FreeGroup.of 15)⁻¹ := by decide
  have hw12 : diagE.wirtingerRelator (12 : Fin 16) = (FreeGroup.of (12 : Fin 16))⁻¹ * FreeGroup.of 9 * ((FreeGroup.of 12)⁻¹)⁻¹ * (FreeGroup.of 10)⁻¹ := by decide
  have hw13 : diagE.wirtingerRelator (13 : Fin 16) = FreeGroup.of (13 : Fin 16) * FreeGroup.of 15 * (FreeGroup.of 13)⁻¹ * (FreeGroup.of 0)⁻¹ := by decide
  have hw14 : diagE.wirtingerRelator (14 : Fin 16) = (FreeGroup.of (14 : Fin 16))⁻¹ * FreeGroup.of 8 * ((FreeGroup.of 14)⁻¹)⁻¹ * (FreeGroup.of 9)⁻¹ := by decide
  have hw15 : diagE.wirtingerRelator (15 : Fin 16) = FreeGroup.of (15 : Fin 16) * FreeGroup.of 12 * (FreeGroup.of 15)⁻¹ * (FreeGroup.of 13)⁻¹ := by decide
  have h16 : (∀ i : Fin 16, FreeGroup.lift x (diagE.wirtingerRelator i) = 1) ↔
      ((x 0)⁻¹ * x 2 * x 0 = x 3 ∧
       x 1 * x 3 * (x 1)⁻¹ = x 4 ∧
       x 2 * x 5 * (x 2)⁻¹ = x 6 ∧
       (x 3)⁻¹ * x 6 * x 3 = x 7 ∧
       x 4 * x 1 * (x 4)⁻¹ = x 2 ∧
       (x 5)⁻¹ * x 7 * x 5 = x 8 ∧
       x 6 * x 0 * (x 6)⁻¹ = x 1 ∧
       (x 7)⁻¹ * x 4 * x 7 = x 5 ∧
       x 8 * x 10 * (x 8)⁻¹ = x 11 ∧
       (x 9)⁻¹ * x 11 * x 9 = x 12 ∧
       (x 10)⁻¹ * x 13 * x 10 = x 14 ∧
       x 11 * x 14 * (x 11)⁻¹ = x 15 ∧
       (x 12)⁻¹ * x 9 * x 12 = x 10 ∧
       x 13 * x 15 * (x 13)⁻¹ = x 0 ∧
       (x 14)⁻¹ * x 8 * x 14 = x 9 ∧
       x 15 * x 12 * (x 15)⁻¹ = x 13) := by
    constructor
    · intro h
      refine ⟨
        (rel_iff_neg x 0 2 3).mp (by simpa only [hw0] using h 0),
        (rel_iff_pos x 1 3 4).mp (by simpa only [hw1] using h 1),
        (rel_iff_pos x 2 5 6).mp (by simpa only [hw2] using h 2),
        (rel_iff_neg x 3 6 7).mp (by simpa only [hw3] using h 3),
        (rel_iff_pos x 4 1 2).mp (by simpa only [hw4] using h 4),
        (rel_iff_neg x 5 7 8).mp (by simpa only [hw5] using h 5),
        (rel_iff_pos x 6 0 1).mp (by simpa only [hw6] using h 6),
        (rel_iff_neg x 7 4 5).mp (by simpa only [hw7] using h 7),
        (rel_iff_pos x 8 10 11).mp (by simpa only [hw8] using h 8),
        (rel_iff_neg x 9 11 12).mp (by simpa only [hw9] using h 9),
        (rel_iff_neg x 10 13 14).mp (by simpa only [hw10] using h 10),
        (rel_iff_pos x 11 14 15).mp (by simpa only [hw11] using h 11),
        (rel_iff_neg x 12 9 10).mp (by simpa only [hw12] using h 12),
        (rel_iff_pos x 13 15 0).mp (by simpa only [hw13] using h 13),
        (rel_iff_neg x 14 8 9).mp (by simpa only [hw14] using h 14),
        (rel_iff_pos x 15 12 13).mp (by simpa only [hw15] using h 15)⟩
    · rintro ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩ i
      fin_cases i
      · change FreeGroup.lift x (diagE.wirtingerRelator 0) = 1; rw [hw0]; exact (rel_iff_neg x 0 2 3).mpr r0
      · change FreeGroup.lift x (diagE.wirtingerRelator 1) = 1; rw [hw1]; exact (rel_iff_pos x 1 3 4).mpr r1
      · change FreeGroup.lift x (diagE.wirtingerRelator 2) = 1; rw [hw2]; exact (rel_iff_pos x 2 5 6).mpr r2
      · change FreeGroup.lift x (diagE.wirtingerRelator 3) = 1; rw [hw3]; exact (rel_iff_neg x 3 6 7).mpr r3
      · change FreeGroup.lift x (diagE.wirtingerRelator 4) = 1; rw [hw4]; exact (rel_iff_pos x 4 1 2).mpr r4
      · change FreeGroup.lift x (diagE.wirtingerRelator 5) = 1; rw [hw5]; exact (rel_iff_neg x 5 7 8).mpr r5
      · change FreeGroup.lift x (diagE.wirtingerRelator 6) = 1; rw [hw6]; exact (rel_iff_pos x 6 0 1).mpr r6
      · change FreeGroup.lift x (diagE.wirtingerRelator 7) = 1; rw [hw7]; exact (rel_iff_neg x 7 4 5).mpr r7
      · change FreeGroup.lift x (diagE.wirtingerRelator 8) = 1; rw [hw8]; exact (rel_iff_pos x 8 10 11).mpr r8
      · change FreeGroup.lift x (diagE.wirtingerRelator 9) = 1; rw [hw9]; exact (rel_iff_neg x 9 11 12).mpr r9
      · change FreeGroup.lift x (diagE.wirtingerRelator 10) = 1; rw [hw10]; exact (rel_iff_neg x 10 13 14).mpr r10
      · change FreeGroup.lift x (diagE.wirtingerRelator 11) = 1; rw [hw11]; exact (rel_iff_pos x 11 14 15).mpr r11
      · change FreeGroup.lift x (diagE.wirtingerRelator 12) = 1; rw [hw12]; exact (rel_iff_neg x 12 9 10).mpr r12
      · change FreeGroup.lift x (diagE.wirtingerRelator 13) = 1; rw [hw13]; exact (rel_iff_pos x 13 15 0).mpr r13
      · change FreeGroup.lift x (diagE.wirtingerRelator 14) = 1; rw [hw14]; exact (rel_iff_neg x 14 8 9).mpr r14
      · change FreeGroup.lift x (diagE.wirtingerRelator 15) = 1; rw [hw15]; exact (rel_iff_pos x 15 12 13).mpr r15
  rw [h16]
  unfold IsKnot8 IsKnot8Mir
  constructor
  · rintro ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
    have h08 : x 0 = x 8 := tangle_eq_x0 x r0 r1 r2 r3 r4 r5 r6 r7
    refine ⟨⟨r0, r1, r2, r3, r4, ?_, r6, r7⟩, ⟨r8, r9, r10, r11, r12, ?_, r14, r15⟩, h08⟩
    · simpa [h08] using r5
    · simpa [h08] using r13
  · rintro ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7⟩, ⟨r8, r9, r10, r11, r12, r13, r14, r15⟩, h08⟩
    refine ⟨r0, r1, r2, r3, r4, ?_, r6, r7, r8, r9, r10, r11, r12, ?_, r14, r15⟩
    · simpa [h08] using r5
    · simpa [h08] using r13

private lemma freeGroup_lift_eq_comp {α G : Type*} [Group G] (rels : Set (FreeGroup α))
    (φ : PresentedGroup rels →* G) (w : FreeGroup α) :
    FreeGroup.lift (fun j => φ (PresentedGroup.of j)) w = φ (PresentedGroup.mk rels w) := by
  have h : FreeGroup.lift (fun j => φ (PresentedGroup.of j)) = φ.comp (PresentedGroup.mk rels) := by
    apply FreeGroup.ext_hom
    intro j
    simp [PresentedGroup.of]
  exact DFunLike.congr_fun h w

private def homKnotGroupEquiv (D : Diagram 16) (G : Type*) [Group G] :
    (D.knotGroup →* G) ≃ { x : Fin 16 → G // ∀ i : Fin 16, FreeGroup.lift x (D.wirtingerRelator i) = 1 } where
  toFun φ := ⟨fun j => φ (PresentedGroup.of j), fun i => by
    rw [freeGroup_lift_eq_comp]
    have hmem : D.wirtingerRelator i ∈ Set.range D.wirtingerRelator := ⟨i, rfl⟩
    rw [PresentedGroup.one_of_mem hmem, map_one]⟩
  invFun x := PresentedGroup.toGroup (by
    rintro r ⟨i, rfl⟩
    exact x.2 i)
  left_inv φ := by
    apply MonoidHom.ext
    intro g
    induction g using QuotientGroup.induction_on with
    | H w =>
      have hrel : ∀ r ∈ Set.range D.wirtingerRelator,
          FreeGroup.lift (fun j => φ (PresentedGroup.of j)) r = 1 := by
        rintro r ⟨i, rfl⟩
        rw [freeGroup_lift_eq_comp, PresentedGroup.one_of_mem (Set.mem_range_self i), map_one]
      have hcomp :
          (PresentedGroup.toGroup hrel).comp (PresentedGroup.mk (Set.range D.wirtingerRelator)) =
          φ.comp (PresentedGroup.mk (Set.range D.wirtingerRelator)) := by
        apply FreeGroup.ext_hom
        intro j
        change PresentedGroup.toGroup hrel (PresentedGroup.of j) = φ (PresentedGroup.of j)
        exact PresentedGroup.toGroup.of hrel
      exact DFunLike.congr_fun hcomp w
  right_inv x := by
    ext j
    exact PresentedGroup.toGroup.of _

/-! ## Section 3: The finite semidirect product H = (Fin 5 → ZMod 7) ⋊ (S₅ × ZMod 3) -/

private abbrev Vec5 := Fin 5 → ZMod 7

private def scale3 : ZMod 3 → ZMod 7
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4

private lemma scale3_zero : scale3 0 = 1 := rfl
private lemma scale3_add (a b : ZMod 3) : scale3 (a + b) = scale3 a * scale3 b := by
  revert a b; decide

private def actH (σ : Equiv.Perm (Fin 5)) (t : ZMod 3) (w : Vec5) : Vec5 :=
  fun i => scale3 t * w (σ⁻¹ i)

private lemma actH_one (w : Vec5) : actH 1 0 w = w := by
  ext i; simp [actH, scale3_zero]

private lemma actH_zero (σ : Equiv.Perm (Fin 5)) (t : ZMod 3) : actH σ t 0 = 0 := by
  ext i; simp [actH]

private lemma actH_add (σ : Equiv.Perm (Fin 5)) (t : ZMod 3) (u w : Vec5) :
    actH σ t (u + w) = actH σ t u + actH σ t w := by
  ext i; simp [actH, mul_add]

private lemma actH_mul (σ₁ σ₂ : Equiv.Perm (Fin 5)) (t₁ t₂ : ZMod 3) (w : Vec5) :
    actH (σ₁ * σ₂) (t₁ + t₂) w = actH σ₁ t₁ (actH σ₂ t₂ w) := by
  ext i
  simp [actH, scale3_add, mul_assoc]

private structure H where
  v : Vec5
  σ : Equiv.Perm (Fin 5)
  t : ZMod 3
  deriving DecidableEq

private lemma H.ext {a b : H} (hv : a.v = b.v) (hσ : a.σ = b.σ) (ht : a.t = b.t) : a = b := by
  cases a; cases b; simp only at hv hσ ht; subst hv hσ ht; rfl

private instance : Group H where
  mul a b := ⟨a.v + actH a.σ a.t b.v, a.σ * b.σ, a.t + b.t⟩
  one := ⟨0, 1, 0⟩
  inv a := ⟨-(actH a.σ⁻¹ (-a.t) a.v), a.σ⁻¹, -a.t⟩
  mul_assoc a b c := by
    apply H.ext
    · change a.v + actH a.σ a.t b.v + actH (a.σ * b.σ) (a.t + b.t) c.v =
        a.v + actH a.σ a.t (b.v + actH b.σ b.t c.v)
      rw [actH_add, ← actH_mul, add_assoc]
    · exact mul_assoc a.σ b.σ c.σ
    · exact add_assoc a.t b.t c.t
  one_mul a := by
    apply H.ext
    · change 0 + actH 1 0 a.v = a.v
      rw [actH_one, zero_add]
    · exact one_mul a.σ
    · exact zero_add a.t
  mul_one a := by
    apply H.ext
    · change a.v + actH a.σ a.t 0 = a.v
      rw [actH_zero, add_zero]
    · exact mul_one a.σ
    · exact add_zero a.t
  inv_mul_cancel a := by
    apply H.ext
    · change -(actH a.σ⁻¹ (-a.t) a.v) + actH a.σ⁻¹ (-a.t) a.v = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel a.σ
    · exact neg_add_cancel a.t

private def equivH : H ≃ Vec5 × Equiv.Perm (Fin 5) × ZMod 3 where
  toFun a := (a.v, a.σ, a.t)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance : Fintype H := Fintype.ofEquiv _ equivH.symm

/-! ## Section 4: Counting homomorphisms via sum-of-squares -/

private noncomputable def knotCount (h : H) : ℕ :=
  open Classical in
  Fintype.card { x : Fin 8 → H // IsKnot8 x ∧ x 0 = h }

private lemma card_hom_diagD :
    Nat.card (diagD.knotGroup →* H) = ∑ h : H, knotCount h * knotCount h := by
  classical
  let e1 := homKnotGroupEquiv diagD H
  let S1 := { x : Fin 16 → H // IsKnot8 (fun i : Fin 8 => x ⟨i.val, by omega⟩) ∧
      IsKnot8 (fun i : Fin 8 => x ⟨i.val + 8, by omega⟩) ∧ x 0 = x 8 }
  let e2 : { x : Fin 16 → H // ∀ i : Fin 16, FreeGroup.lift x (diagD.wirtingerRelator i) = 1 } ≃ S1 :=
    Equiv.subtypeEquivRight (fun x => diagD_rel_eval x)
  let e3 : S1 ≃ Σ h : H,
      { x : Fin 8 → H // IsKnot8 x ∧ x 0 = h } × { y : Fin 8 → H // IsKnot8 y ∧ y 0 = h } :=
    { toFun := fun x =>
        ⟨x.1 0,
          (⟨fun i => x.1 ⟨i.val, by omega⟩, x.2.1, rfl⟩,
           ⟨fun i => x.1 ⟨i.val + 8, by omega⟩, x.2.2.1, x.2.2.2.symm⟩)⟩
      invFun := fun ⟨h, ⟨x, hx, hx0⟩, ⟨y, hy, hy0⟩⟩ =>
        ⟨fun i => if hi : i.val < 8 then x ⟨i.val, hi⟩ else y ⟨i.val - 8, by omega⟩,
         ⟨by convert hx using 1; ext i; simp [i.isLt],
          by convert hy using 1; ext i; simp [show ¬(i.val + 8 < 8) by omega],
          by simp [hx0, hy0]⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        ext i
        by_cases hi : i.val < 8
        · simp [hi]
        · simp [hi, show i.val - 8 + 8 = i.val by omega]
      right_inv := fun ⟨h, ⟨x, hx, hx0⟩, ⟨y, hy, hy0⟩⟩ => by
        have hEq : x 0 = h := hx0
        subst hEq
        refine Sigma.ext (by simp) ?_
        simp only [heq_eq_eq]
        apply Prod.ext
        · ext i; simp [i.isLt]
        · ext i; simp [show ¬(i.val + 8 < 8) by omega] }
  rw [Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.card_prod]
  rfl

private lemma card_hom_diagE :
    Nat.card (diagE.knotGroup →* H) = ∑ h : H, knotCount h * knotCount h⁻¹ := by
  classical
  let e1 := homKnotGroupEquiv diagE H
  let S1 := { x : Fin 16 → H // IsKnot8 (fun i : Fin 8 => x ⟨i.val, by omega⟩) ∧
      IsKnot8Mir (fun i : Fin 8 => x ⟨i.val + 8, by omega⟩) ∧ x 0 = x 8 }
  let e2 : { x : Fin 16 → H // ∀ i : Fin 16, FreeGroup.lift x (diagE.wirtingerRelator i) = 1 } ≃ S1 :=
    Equiv.subtypeEquivRight (fun x => diagE_rel_eval x)
  let e3 : S1 ≃ Σ h : H,
      { x : Fin 8 → H // IsKnot8 x ∧ x 0 = h } × { y : Fin 8 → H // IsKnot8 y ∧ y 0 = h⁻¹ } :=
    { toFun := fun x =>
        ⟨x.1 0,
          (⟨fun i => x.1 ⟨i.val, by omega⟩, x.2.1, rfl⟩,
           ⟨fun i => (x.1 ⟨i.val + 8, by omega⟩)⁻¹,
            (knot8Mir_iff_inv _).mp x.2.2.1, congrArg Inv.inv x.2.2.2.symm⟩)⟩
      invFun := fun ⟨h, ⟨x, hx, hx0⟩, ⟨y, hy, hy0⟩⟩ =>
        ⟨fun i => if hi : i.val < 8 then x ⟨i.val, hi⟩ else (y ⟨i.val - 8, by omega⟩)⁻¹,
         ⟨by convert hx using 1; ext i; simp [i.isLt],
          by
            rw [knot8Mir_iff_inv]
            convert hy using 1
            ext i
            simp [show ¬(i.val + 8 < 8) by omega],
          by simp [hx0, hy0]⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        ext i
        by_cases hi : i.val < 8
        · simp [hi]
        · simp [hi, show i.val - 8 + 8 = i.val by omega]
      right_inv := fun ⟨h, ⟨x, hx, hx0⟩, ⟨y, hy, hy0⟩⟩ => by
        have hEq : x 0 = h := hx0
        subst hEq
        refine Sigma.ext (by simp) ?_
        simp only [heq_eq_eq]
        apply Prod.ext
        · ext i; simp [i.isLt]
        · ext i; simp [show ¬(i.val + 8 < 8) by omega] }
  rw [Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.card_prod]
  rfl

private lemma sum_ge_term {α : Type*} [Fintype α] (f : α → ℤ)
    (hf : ∀ x, 0 ≤ f x) (a : α) : f a ≤ ∑ x : α, f x :=
  Finset.single_le_sum (fun x _ => hf x) (Finset.mem_univ a)

private lemma card_E_lt_card_D_of_ne (h₀ : H) (hne : knotCount h₀ ≠ knotCount h₀⁻¹) :
    Nat.card (diagE.knotGroup →* H) < Nat.card (diagD.knotGroup →* H) := by
  rw [card_hom_diagD, card_hom_diagE]
  suffices hZ : (∑ h : H, (knotCount h : ℤ) * (knotCount h⁻¹ : ℤ)) <
      ∑ h : H, (knotCount h : ℤ) * (knotCount h : ℤ) by
    exact_mod_cast hZ
  have hsum_inv : (∑ h : H, (knotCount h⁻¹ : ℤ) * (knotCount h⁻¹ : ℤ)) =
      ∑ h : H, (knotCount h : ℤ) * (knotCount h : ℤ) :=
    Equiv.sum_comp (Equiv.inv H) (fun h => (knotCount h : ℤ) * (knotCount h : ℤ))
  have hsq : ∑ h : H, ((knotCount h : ℤ) - (knotCount h⁻¹ : ℤ)) ^ 2 =
      2 * (∑ h : H, (knotCount h : ℤ) * (knotCount h : ℤ)) -
      2 * (∑ h : H, (knotCount h : ℤ) * (knotCount h⁻¹ : ℤ)) := by
    have hexp : ∀ h : H, ((knotCount h : ℤ) - (knotCount h⁻¹ : ℤ)) ^ 2 =
        (knotCount h : ℤ) * (knotCount h : ℤ) +
        (knotCount h⁻¹ : ℤ) * (knotCount h⁻¹ : ℤ) -
        2 * ((knotCount h : ℤ) * (knotCount h⁻¹ : ℤ)) := fun h => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_inv]
    ring
  have hterm_pos : (0 : ℤ) < ((knotCount h₀ : ℤ) - (knotCount h₀⁻¹ : ℤ)) ^ 2 := by
    have hdiff : (knotCount h₀ : ℤ) - (knotCount h₀⁻¹ : ℤ) ≠ 0 := by
      intro hz
      exact hne (by omega)
    exact sq_pos_of_ne_zero hdiff
  have hle : ((knotCount h₀ : ℤ) - (knotCount h₀⁻¹ : ℤ)) ^ 2 ≤
      ∑ h : H, ((knotCount h : ℤ) - (knotCount h⁻¹ : ℤ)) ^ 2 :=
    sum_ge_term (fun h : H => ((knotCount h : ℤ) - (knotCount h⁻¹ : ℤ)) ^ 2)
      (fun h => sq_nonneg _) h₀
  linarith

/-! ## Section 5: Explicit element h₀ with knotCount h₀ ≥ 2 and knotCount h₀⁻¹ ≤ 1 -/

private def mkP5 (f g : Fin 5 → Fin 5) (hl : ∀ x, g (f x) = x) (hr : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 5) where
  toFun := f
  invFun := g
  left_inv := hl
  right_inv := hr

private def tcFun (i : Fin 20) : Fin 5 → Fin 5 :=
  match i.val with
  | 0 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 3 | 3 => 4 | _ => 2)
  | 1 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 4 | 3 => 2 | _ => 3)
  | 2 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 2 | 2 => 3 | 3 => 1 | _ => 4)
  | 3 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 2 | 2 => 4 | 3 => 3 | _ => 1)
  | 4 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 3 | 2 => 1 | 3 => 2 | _ => 4)
  | 5 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 3 | 2 => 2 | 3 => 4 | _ => 1)
  | 6 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 1 | 3 => 3 | _ => 2)
  | 7 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 2 | 3 => 1 | _ => 3)
  | 8 => (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 2 | 2 => 0 | 3 => 3 | _ => 4)
  | 9 => (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 3 | 2 => 2 | 3 => 0 | _ => 4)
  | 10 => (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 4 | 2 => 2 | 3 => 3 | _ => 0)
  | 11 => (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 0 | 2 => 1 | 3 => 3 | _ => 4)
  | 12 => (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 3 | 3 => 0 | _ => 4)
  | 13 => (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 4 | 3 => 3 | _ => 0)
  | 14 => (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 0 | 2 => 2 | 3 => 1 | _ => 4)
  | 15 => (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 0 | 3 => 2 | _ => 4)
  | 16 => (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 4 | _ => 0)
  | 17 => (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 0 | 2 => 2 | 3 => 3 | _ => 1)
  | 18 => (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 1 | 2 => 0 | 3 => 3 | _ => 2)
  | _ => (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 0 | _ => 3)

private def tcInv (i : Fin 20) : Fin 5 → Fin 5 :=
  match i.val with
  | 0 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 4 | 3 => 2 | _ => 3)
  | 1 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 3 | 3 => 4 | _ => 2)
  | 2 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 3 | 2 => 1 | 3 => 2 | _ => 4)
  | 3 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 1 | 3 => 3 | _ => 2)
  | 4 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 2 | 2 => 3 | 3 => 1 | _ => 4)
  | 5 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 2 | 3 => 1 | _ => 3)
  | 6 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 2 | 2 => 4 | 3 => 3 | _ => 1)
  | 7 => (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 3 | 2 => 2 | 3 => 4 | _ => 1)
  | 8 => (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 0 | 2 => 1 | 3 => 3 | _ => 4)
  | 9 => (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 0 | 2 => 2 | 3 => 1 | _ => 4)
  | 10 => (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 0 | 2 => 2 | 3 => 3 | _ => 1)
  | 11 => (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 2 | 2 => 0 | 3 => 3 | _ => 4)
  | 12 => (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 0 | 3 => 2 | _ => 4)
  | 13 => (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 1 | 2 => 0 | 3 => 3 | _ => 2)
  | 14 => (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 3 | 2 => 2 | 3 => 0 | _ => 4)
  | 15 => (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 3 | 3 => 0 | _ => 4)
  | 16 => (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 0 | _ => 3)
  | 17 => (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 4 | 2 => 2 | 3 => 3 | _ => 0)
  | 18 => (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 4 | 3 => 3 | _ => 0)
  | _ => (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 4 | _ => 0)

private def tc (i : Fin 20) : Equiv.Perm (Fin 5) :=
  match i.val with
  | 0 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 3 | 3 => 4 | _ => 2) (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 4 | 3 => 2 | _ => 3) (by decide) (by decide)
  | 1 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 4 | 3 => 2 | _ => 3) (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 1 | 2 => 3 | 3 => 4 | _ => 2) (by decide) (by decide)
  | 2 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 2 | 2 => 3 | 3 => 1 | _ => 4) (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 3 | 2 => 1 | 3 => 2 | _ => 4) (by decide) (by decide)
  | 3 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 2 | 2 => 4 | 3 => 3 | _ => 1) (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 1 | 3 => 3 | _ => 2) (by decide) (by decide)
  | 4 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 3 | 2 => 1 | 3 => 2 | _ => 4) (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 2 | 2 => 3 | 3 => 1 | _ => 4) (by decide) (by decide)
  | 5 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 3 | 2 => 2 | 3 => 4 | _ => 1) (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 2 | 3 => 1 | _ => 3) (by decide) (by decide)
  | 6 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 1 | 3 => 3 | _ => 2) (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 2 | 2 => 4 | 3 => 3 | _ => 1) (by decide) (by decide)
  | 7 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 4 | 2 => 2 | 3 => 1 | _ => 3) (fun r : Fin 5 => match r.val with | 0 => (0 : Fin 5) | 1 => 3 | 2 => 2 | 3 => 4 | _ => 1) (by decide) (by decide)
  | 8 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 2 | 2 => 0 | 3 => 3 | _ => 4) (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 0 | 2 => 1 | 3 => 3 | _ => 4) (by decide) (by decide)
  | 9 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 3 | 2 => 2 | 3 => 0 | _ => 4) (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 0 | 2 => 2 | 3 => 1 | _ => 4) (by decide) (by decide)
  | 10 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 4 | 2 => 2 | 3 => 3 | _ => 0) (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 0 | 2 => 2 | 3 => 3 | _ => 1) (by decide) (by decide)
  | 11 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 0 | 2 => 1 | 3 => 3 | _ => 4) (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 2 | 2 => 0 | 3 => 3 | _ => 4) (by decide) (by decide)
  | 12 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 3 | 3 => 0 | _ => 4) (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 0 | 3 => 2 | _ => 4) (by decide) (by decide)
  | 13 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 4 | 3 => 3 | _ => 0) (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 1 | 2 => 0 | 3 => 3 | _ => 2) (by decide) (by decide)
  | 14 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 0 | 2 => 2 | 3 => 1 | _ => 4) (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 3 | 2 => 2 | 3 => 0 | _ => 4) (by decide) (by decide)
  | 15 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 0 | 3 => 2 | _ => 4) (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 3 | 3 => 0 | _ => 4) (by decide) (by decide)
  | 16 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 4 | _ => 0) (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 0 | _ => 3) (by decide) (by decide)
  | 17 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 0 | 2 => 2 | 3 => 3 | _ => 1) (fun r : Fin 5 => match r.val with | 0 => (1 : Fin 5) | 1 => 4 | 2 => 2 | 3 => 3 | _ => 0) (by decide) (by decide)
  | 18 => mkP5 (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 1 | 2 => 0 | 3 => 3 | _ => 2) (fun r : Fin 5 => match r.val with | 0 => (2 : Fin 5) | 1 => 1 | 2 => 4 | 3 => 3 | _ => 0) (by decide) (by decide)
  | _ => mkP5 (fun r : Fin 5 => match r.val with | 0 => (4 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 0 | _ => 3) (fun r : Fin 5 => match r.val with | 0 => (3 : Fin 5) | 1 => 1 | 2 => 2 | 3 => 4 | _ => 0) (by decide) (by decide)

private lemma tc_apply_eq (i : Fin 20) (x : Fin 5) : tc i x = tcFun i x := by
  fin_cases i <;> fin_cases x <;> rfl

private lemma tc_inv_apply_eq (i : Fin 20) (x : Fin 5) : (tc i)⁻¹ x = tcInv i x := by
  fin_cases i <;> fin_cases x <;> rfl

private def cycle3Fun (a b c x : Fin 5) : Fin 5 :=
  if x = a then b else if x = b then c else if x = c then a else x

private def cycle3Idx (a b c : Fin 5) : Fin 20 :=
  match 25 * a.val + 5 * b.val + c.val with
  | 7 => 8
  | 8 => 9
  | 9 => 10
  | 11 => 11
  | 13 => 12
  | 14 => 13
  | 16 => 14
  | 17 => 15
  | 19 => 16
  | 21 => 17
  | 22 => 18
  | 23 => 19
  | 27 => 11
  | 28 => 14
  | 29 => 17
  | 35 => 8
  | 38 => 2
  | 39 => 3
  | 40 => 9
  | 42 => 4
  | 44 => 5
  | 45 => 10
  | 47 => 6
  | 48 => 7
  | 51 => 8
  | 53 => 15
  | 54 => 18
  | 55 => 11
  | 58 => 4
  | 59 => 6
  | 65 => 12
  | 66 => 2
  | 69 => 0
  | 70 => 13
  | 71 => 3
  | 73 => 1
  | 76 => 9
  | 77 => 12
  | 79 => 19
  | 80 => 14
  | 82 => 2
  | 84 => 7
  | 85 => 15
  | 86 => 4
  | 89 => 1
  | 95 => 16
  | 96 => 5
  | 97 => 0
  | 101 => 10
  | 102 => 13
  | 103 => 16
  | 105 => 17
  | 107 => 3
  | 108 => 5
  | 110 => 18
  | 111 => 6
  | 113 => 0
  | 115 => 19
  | 116 => 7
  | 117 => 1
  | _ => 0

private lemma exists_tc_eq_cycle3 (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i : Fin 20, ∀ x : Fin 5, tc i x = cycle3Fun a b c x := by
  refine ⟨cycle3Idx a b c, fun x => ?_⟩
  rw [tc_apply_eq]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact (hab rfl).elim
    | exact (hac rfl).elim
    | exact (hbc rfl).elim
    | (fin_cases x <;> rfl)

private lemma mem_tc_of_order3 (σ : Equiv.Perm (Fin 5)) (h3 : σ * σ * σ = 1) (hne : σ ≠ 1) :
    ∃ i : Fin 20, tc i = σ := by
  have h3x : ∀ x : Fin 5, σ (σ (σ x)) = x := fun x => by
    have := congrArg (fun p : Equiv.Perm (Fin 5) => p x) h3
    simpa [Equiv.Perm.mul_apply] using this
  have hmov : ∃ a : Fin 5, σ a ≠ a := by
    by_contra hall
    push Not at hall
    apply hne
    exact Equiv.ext fun x => hall x
  obtain ⟨a, ha⟩ := hmov
  let b := σ a
  let c := σ b
  have hab : a ≠ b := ha.symm
  have hbc : b ≠ c := fun h => ha (σ.injective h.symm)
  have hac : a ≠ c := by
    intro h
    have h1 : σ (σ a) = a := h.symm
    have h2 : σ a = a := by simpa [h1] using h3x a
    exact ha h2
  have hca : σ c = a := h3x a
  have hfix : ∀ x : Fin 5, x ≠ a → x ≠ b → x ≠ c → σ x = x := by
    intro x hxa hxb hxc
    by_contra hx
    have hsx_ne_a : σ x ≠ a := fun h => hxc (σ.injective (h.trans hca.symm))
    have hsx_ne_b : σ x ≠ b := fun h => hxa (σ.injective h)
    have hsx_ne_c : σ x ≠ c := fun h => hxb (σ.injective h)
    have hssx : σ (σ x) = x := by
      have hne_a : σ (σ x) ≠ a := fun h => hsx_ne_c (σ.injective (h.trans hca.symm))
      have hne_b : σ (σ x) ≠ b := fun h => hsx_ne_a (σ.injective h)
      have hne_c : σ (σ x) ≠ c := fun h => hsx_ne_b (σ.injective h)
      have hne_sx : σ (σ x) ≠ σ x := fun h => hx (σ.injective h)
      let S : Finset (Fin 5) := {a, b, c, x, σ x}
      have hScard : S.card = 5 := by
        simp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hx]
        · simp [hxc.symm, hsx_ne_c.symm]
        · simp [hbc, hxb.symm, hsx_ne_b.symm]
        · simp [hab, hac, hxa.symm, hsx_ne_a.symm]
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
      have hmem : σ (σ x) ∈ S := by rw [hSuniv]; exact Finset.mem_univ _
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h
      · exact (hne_a h).elim
      · exact (hne_b h).elim
      · exact (hne_c h).elim
      · exact h
      · exact (hne_sx h).elim
    have : σ x = x := by simpa [hssx] using h3x x
    exact hx this
  obtain ⟨i, hi⟩ := exists_tc_eq_cycle3 a b c hab hac hbc
  refine ⟨i, ?_⟩
  ext x
  rw [hi x]
  unfold cycle3Fun
  by_cases h1 : x = a
  · subst h1; simp [b]
  · by_cases h2 : x = b
    · subst h2; simp [h1, c]
    · by_cases h3' : x = c
      · subst h3'; simp [h1, h2, hca]
      · simp [h1, h2, h3', hfix x h1 h2 h3']

private def σ₀ : Equiv.Perm (Fin 5) := tc 8
private def σ₀_inv : Equiv.Perm (Fin 5) := tc 11

private lemma σ₀_inv_eq : σ₀⁻¹ = σ₀_inv := by
  ext i; fin_cases i <;> decide

private def v₀ : Vec5 := (fun r : Fin 5 => match r.val with | 0 => (1 : ZMod 7) | 1 => 0 | 2 => 0 | 3 => 0 | _ => 0)
private def w₀ : Vec5 := (fun r : Fin 5 => match r.val with | 0 => (0 : ZMod 7) | 1 => 0 | 2 => 3 | 3 => 0 | _ => 0)

private def h₀ : H := ⟨v₀, σ₀, 1⟩
private def h₀_inv : H := ⟨w₀, σ₀_inv, 2⟩

private lemma h₀_inv_eq : h₀⁻¹ = h₀_inv := by
  apply H.ext
  · ext i; fin_cases i <;> decide
  · exact σ₀_inv_eq
  · decide

private def witArc (k : Fin 8) : H :=
  match k.val with
  | 0 => ⟨(fun r : Fin 5 => match r.val with | 0 => (1 : ZMod 7) | 1 => 0 | 2 => 0 | 3 => 0 | _ => 0), tc 8, 1⟩
  | 1 => ⟨(fun r : Fin 5 => match r.val with | 0 => (6 : ZMod 7) | 1 => 0 | 2 => 2 | 3 => 2 | _ => 5), tc 10, 1⟩
  | 2 => ⟨(fun r : Fin 5 => match r.val with | 0 => (0 : ZMod 7) | 1 => 6 | 2 => 5 | 3 => 2 | _ => 2), tc 5, 1⟩
  | 3 => ⟨(fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 6 | 2 => 4 | 3 => 1 | _ => 1), tc 16, 1⟩
  | 4 => ⟨(fun r : Fin 5 => match r.val with | 0 => (4 : ZMod 7) | 1 => 1 | 2 => 6 | 3 => 4 | _ => 0), tc 9, 1⟩
  | 5 => ⟨(fun r : Fin 5 => match r.val with | 0 => (2 : ZMod 7) | 1 => 0 | 2 => 2 | 3 => 4 | _ => 0), tc 2, 1⟩
  | 6 => ⟨(fun r : Fin 5 => match r.val with | 0 => (4 : ZMod 7) | 1 => 1 | 2 => 5 | 3 => 5 | _ => 0), tc 1, 1⟩
  | _ => ⟨(fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 0 | 2 => 5 | 3 => 0 | _ => 0), tc 12, 1⟩

private lemma witArc_isKnot8 : IsKnot8 witArc := by
  unfold IsKnot8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact H.ext (funext fun i => by fin_cases i <;> decide)
      (Equiv.ext fun i => by fin_cases i <;> decide) (by decide)

private lemma const_isKnot8 (h : H) : IsKnot8 (fun _ => h) := by
  unfold IsKnot8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> group

private lemma two_le_knotCount_h₀ : 2 ≤ knotCount h₀ := by
  classical
  unfold knotCount
  let a : { x : Fin 8 → H // IsKnot8 x ∧ x 0 = h₀ } := ⟨fun _ => h₀, const_isKnot8 h₀, rfl⟩
  let b : { x : Fin 8 → H // IsKnot8 x ∧ x 0 = h₀ } := ⟨witArc, witArc_isKnot8, rfl⟩
  have hab : a ≠ b := by
    intro heq
    have h1 : (a.1 1).σ 1 = (b.1 1).σ 1 := congrArg (fun z => (z.1 1).σ 1) heq
    exact (by decide : σ₀ 1 ≠ tc 10 1) h1
  have hsub : ({a, b} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at hcard
  exact hcard

/-! ## Section 6: Proving knotCount h₀⁻¹ ≤ 1 via S₅ classification + Farkas certificates -/

private lemma t_eq_of_conj (a b c : H) (h : a * b * a⁻¹ = c) : b.t = c.t := by
  have ht := congrArg H.t h
  change a.t + b.t + (-a.t) = c.t at ht
  simpa [add_comm, add_left_comm, add_assoc] using ht

private lemma t_eq_of_conj' (a b c : H) (h : a⁻¹ * b * a = c) : b.t = c.t := by
  have ht := congrArg H.t h
  change (-a.t) + b.t + a.t = c.t at ht
  simpa [add_comm, add_left_comm, add_assoc] using ht

private lemma σ_conj_order3 {σ τ g : Equiv.Perm (Fin 5)}
    (h : g * σ * g⁻¹ = τ) (h3 : σ * σ * σ = 1) (hne : σ ≠ 1) :
    τ * τ * τ = 1 ∧ τ ≠ 1 := by
  constructor
  · subst h
    calc (g * σ * g⁻¹) * (g * σ * g⁻¹) * (g * σ * g⁻¹)
        = g * (σ * σ * σ) * g⁻¹ := by group
      _ = g * 1 * g⁻¹ := by rw [h3]
      _ = 1 := by group
  · intro h1
    apply hne
    have : g * σ * g⁻¹ = 1 := h.trans h1
    calc σ = g⁻¹ * (g * σ * g⁻¹) * g := by group
      _ = g⁻¹ * 1 * g := by rw [this]
      _ = 1 := by group

private lemma σ_conj_order3' {σ τ g : Equiv.Perm (Fin 5)}
    (h : g⁻¹ * σ * g = τ) (h3 : σ * σ * σ = 1) (hne : σ ≠ 1) :
    τ * τ * τ = 1 ∧ τ ≠ 1 := by
  have : g⁻¹ * σ * (g⁻¹)⁻¹ = τ := by simpa using h
  exact σ_conj_order3 this h3 hne

private def funEqB (p q : Fin 5 → Fin 5) : Bool :=
  (p 0 == q 0) && (p 1 == q 1) && (p 2 == q 2) && (p 3 == q 3) && (p 4 == q 4)

private lemma funEqB_of_eq {p q : Fin 5 → Fin 5} (h : p = q) : funEqB p q = true := by
  subst h; simp [funEqB]

private def sFromPair (i2 i6 : Fin 20) (k : Fin 8) : Equiv.Perm (Fin 5) :=
  let s0 := σ₀_inv
  let s2 := tc i2
  let s6 := tc i6
  let s1 := s6 * s0 * s6⁻¹
  let s3 := s0⁻¹ * s2 * s0
  let s4 := s1 * s3 * s1⁻¹
  let s5 := s2⁻¹ * s6 * s2
  let s7 := s3⁻¹ * s6 * s3
  match k.val with
  | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3
  | 4 => s4 | 5 => s5 | 6 => s6 | _ => s7

private def checkInvPair (i2 i6 : Fin 20) : Bool :=
  let s0 := tcFun 11
  let s0i := tcInv 11
  let s2 := tcFun i2
  let s2i := tcInv i2
  let s6 := tcFun i6
  let s6i := tcInv i6
  let s1 : Fin 5 → Fin 5 := fun x => s6 (s0 (s6i x))
  let s1i : Fin 5 → Fin 5 := fun x => s6 (s0i (s6i x))
  let s3 : Fin 5 → Fin 5 := fun x => s0i (s2 (s0 x))
  let s3i : Fin 5 → Fin 5 := fun x => s0i (s2i (s0 x))
  let s4 : Fin 5 → Fin 5 := fun x => s1 (s3 (s1i x))
  let s4i : Fin 5 → Fin 5 := fun x => s1 (s3i (s1i x))
  let s5 : Fin 5 → Fin 5 := fun x => s2i (s6 (s2 x))
  let s5i : Fin 5 → Fin 5 := fun x => s2i (s6i (s2 x))
  let s7 : Fin 5 → Fin 5 := fun x => s3i (s6 (s3 x))
  let s7i : Fin 5 → Fin 5 := fun x => s3i (s6i (s3 x))
  funEqB (fun x => s4 (s1 (s4i x))) s2 &&
  funEqB (fun x => s5i (s7 (s5 x))) s0 &&
  funEqB (fun x => s7i (s4 (s7 x))) s5

private lemma classify_inv_pairs (i2 i6 : Fin 20) (h : checkInvPair i2 i6 = true) :
    (i2 = 11 ∧ i6 = 11) ∨
    (i2 = 0 ∧ i6 = 7) ∨
    (i2 = 1 ∧ i6 = 5) ∨
    (i2 = 5 ∧ i6 = 19) ∨
    (i2 = 7 ∧ i6 = 16) ∨
    (i2 = 16 ∧ i6 = 1) ∨
    (i2 = 19 ∧ i6 = 0) := by
  fin_cases i2 <;> fin_cases i6 <;>
    first
    | exact False.elim (Bool.noConfusion h)
    | decide

/-! Vector Wirtinger equations at t = 2 (scale3 2 = 4) -/

private lemma vec_eq_of_pos (a b c : H) (ha : a.t = 2) (_hb : b.t = 2) (hc : c.t = 2)
    (h : a * b * a⁻¹ = c) :
    ∀ r : Fin 5, a.v r - 4 * a.v (c.σ⁻¹ r) + 4 * b.v (a.σ⁻¹ r) - c.v r = 0 := by
  have hmul : a * b = c * a := by rw [← h]; group
  have hv := congrArg H.v hmul
  intro r
  have hr := congrFun hv r
  change a.v r + scale3 a.t * b.v (a.σ⁻¹ r) = c.v r + scale3 c.t * a.v (c.σ⁻¹ r) at hr
  rw [ha, hc] at hr
  change a.v r + 4 * b.v (a.σ⁻¹ r) = c.v r + 4 * a.v (c.σ⁻¹ r) at hr
  linear_combination hr

private lemma vec_eq_of_neg (a b c : H) (ha : a.t = 2) (hb : b.t = 2) (_hc : c.t = 2)
    (h : a⁻¹ * b * a = c) :
    ∀ r : Fin 5, 4 * a.v (b.σ⁻¹ r) - a.v r + b.v r - 4 * c.v (a.σ⁻¹ r) = 0 := by
  have hmul : b * a = a * c := by rw [← h]; group
  have hv := congrArg H.v hmul
  intro r
  have hr := congrFun hv r
  change b.v r + scale3 b.t * a.v (b.σ⁻¹ r) = a.v r + scale3 a.t * c.v (a.σ⁻¹ r) at hr
  rw [ha, hb] at hr
  change b.v r + 4 * a.v (b.σ⁻¹ r) = a.v r + 4 * c.v (a.σ⁻¹ r) at hr
  linear_combination hr

private def wRes (s : Fin 8 → Equiv.Perm (Fin 5)) (v : Fin 8 → Vec5) : Fin 8 → Fin 5 → ZMod 7
  | ⟨0, _⟩, r => 4 * v 0 ((s 2)⁻¹ r) - v 0 r + v 2 r - 4 * v 3 ((s 0)⁻¹ r)
  | ⟨1, _⟩, r => v 1 r - 4 * v 1 ((s 4)⁻¹ r) + 4 * v 3 ((s 1)⁻¹ r) - v 4 r
  | ⟨2, _⟩, r => v 2 r - 4 * v 2 ((s 6)⁻¹ r) + 4 * v 5 ((s 2)⁻¹ r) - v 6 r
  | ⟨3, _⟩, r => 4 * v 3 ((s 6)⁻¹ r) - v 3 r + v 6 r - 4 * v 7 ((s 3)⁻¹ r)
  | ⟨4, _⟩, r => v 4 r - 4 * v 4 ((s 2)⁻¹ r) + 4 * v 1 ((s 4)⁻¹ r) - v 2 r
  | ⟨5, _⟩, r => 4 * v 5 ((s 7)⁻¹ r) - v 5 r + v 7 r - 4 * v 0 ((s 5)⁻¹ r)
  | ⟨6, _⟩, r => v 6 r - 4 * v 6 ((s 1)⁻¹ r) + 4 * v 0 ((s 6)⁻¹ r) - v 1 r
  | ⟨7, _⟩, r => 4 * v 7 ((s 4)⁻¹ r) - v 7 r + v 4 r - 4 * v 5 ((s 7)⁻¹ r)

private def eBasis (j : Fin 8) (q : Fin 5) : Fin 8 → Vec5 :=
  fun i r => if i = j ∧ r = q then 1 else 0

private lemma sum_eBasis_eval (v : Fin 8 → Vec5) (i₀ : Fin 8) (r₀ : Fin 5) :
    ∑ j : Fin 8, ∑ q : Fin 5, v j q * eBasis j q i₀ r₀ = v i₀ r₀ := by
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single r₀]
    · simp [eBasis]
    · intro q _ hq; simp [eBasis, Ne.symm hq]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro j _ hj
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [eBasis, Ne.symm hj]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma wRes_linear (s : Fin 8 → Equiv.Perm (Fin 5)) (v : Fin 8 → Vec5) (k : Fin 8) (r : Fin 5) :
    wRes s v k r = ∑ j : Fin 8, ∑ q : Fin 5, v j q * wRes s (eBasis j q) k r := by
  have hadd : ∀ (f g : Fin 8 → Fin 5 → ZMod 7),
      ∑ j : Fin 8, ∑ q : Fin 5, v j q * (f j q + g j q) =
      (∑ j : Fin 8, ∑ q : Fin 5, v j q * f j q) + (∑ j : Fin 8, ∑ q : Fin 5, v j q * g j q) := by
    intro f g; simp_rw [mul_add, Finset.sum_add_distrib]
  have hsub : ∀ (f g : Fin 8 → Fin 5 → ZMod 7),
      ∑ j : Fin 8, ∑ q : Fin 5, v j q * (f j q - g j q) =
      (∑ j : Fin 8, ∑ q : Fin 5, v j q * f j q) - (∑ j : Fin 8, ∑ q : Fin 5, v j q * g j q) := by
    intro f g; simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hmul : ∀ (c : ZMod 7) (f : Fin 8 → Fin 5 → ZMod 7),
      ∑ j : Fin 8, ∑ q : Fin 5, v j q * (c * f j q) =
      c * ∑ j : Fin 8, ∑ q : Fin 5, v j q * f j q := by
    intro c f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  fin_cases k <;>
    simp only [wRes, hsub, hadd, hmul, sum_eBasis_eval]

private lemma farkas_contradiction (s : Fin 8 → Equiv.Perm (Fin 5)) (cert : Fin 8 → Fin 5 → ZMod 7)
    (v : Fin 8 → Vec5) (hv0 : v 0 = w₀) (hres : ∀ k r, wRes s v k r = 0)
    (hvanish : ∀ j : Fin 8, j ≠ 0 → ∀ q : Fin 5,
      ∑ k : Fin 8, ∑ r : Fin 5, cert k r * wRes s (eBasis j q) k r = 0)
    (hnonzero : ∑ q : Fin 5, w₀ q * (∑ k : Fin 8, ∑ r : Fin 5, cert k r * wRes s (eBasis 0 q) k r) ≠ 0) :
    False := by
  have h0 : ∑ k : Fin 8, ∑ r : Fin 5, cert k r * wRes s v k r = 0 := by
    simp only [hres, mul_zero, Finset.sum_const_zero]
  have h1 : ∑ k : Fin 8, ∑ r : Fin 5, cert k r * wRes s v k r =
      ∑ j : Fin 8, ∑ q : Fin 5, v j q * (∑ k : Fin 8, ∑ r : Fin 5, cert k r * wRes s (eBasis j q) k r) := by
    let F : Fin 8 → Fin 5 → Fin 8 → Fin 5 → ZMod 7 :=
      fun k r j q => v j q * (cert k r * wRes s (eBasis j q) k r)
    have hstep : ∀ k r, cert k r * wRes s v k r = ∑ j : Fin 8, ∑ q : Fin 5, F k r j q := by
      intro k r
      rw [wRes_linear s v k r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp [F]; ring
    calc ∑ k : Fin 8, ∑ r : Fin 5, cert k r * wRes s v k r
        = ∑ k : Fin 8, ∑ r : Fin 5, ∑ j : Fin 8, ∑ q : Fin 5, F k r j q := by
            simp_rw [hstep]
      _ = ∑ k : Fin 8, ∑ j : Fin 8, ∑ r : Fin 5, ∑ q : Fin 5, F k r j q := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ j : Fin 8, ∑ k : Fin 8, ∑ r : Fin 5, ∑ q : Fin 5, F k r j q := Finset.sum_comm
      _ = ∑ j : Fin 8, ∑ k : Fin 8, ∑ q : Fin 5, ∑ r : Fin 5, F k r j q := by
            refine Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ j : Fin 8, ∑ q : Fin 5, ∑ k : Fin 8, ∑ r : Fin 5, F k r j q := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin 8, ∑ q : Fin 5, v j q * (∑ k : Fin 8, ∑ r : Fin 5, cert k r * wRes s (eBasis j q) k r) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
  rw [h1] at h0
  have h2 : ∑ j : Fin 8, ∑ q : Fin 5, v j q * (∑ k : Fin 8, ∑ r : Fin 5, cert k r * wRes s (eBasis j q) k r) =
      ∑ q : Fin 5, w₀ q * (∑ k : Fin 8, ∑ r : Fin 5, cert k r * wRes s (eBasis 0 q) k r) := by
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · simp only [hv0]
    · intro j _ hj
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [hvanish j hj q, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [h2] at h0
  exact hnonzero h0

private def cert0 (k : Fin 8) : Fin 5 → ZMod 7 :=
  match k.val with
  | 0 => (fun r : Fin 5 => match r.val with | 0 => (1 : ZMod 7) | 1 => 4 | 2 => 4 | 3 => 4 | _ => 1)
  | 1 => (fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 2 | 2 => 3 | 3 => 3 | _ => 3)
  | 2 => (fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 4 | 2 => 3 | 3 => 3 | _ => 1)
  | 3 => (fun r : Fin 5 => match r.val with | 0 => (6 : ZMod 7) | 1 => 6 | 2 => 6 | 3 => 6 | _ => 4)
  | 4 => (fun r : Fin 5 => match r.val with | 0 => (6 : ZMod 7) | 1 => 4 | 2 => 2 | 3 => 5 | _ => 4)
  | 5 => (fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 3 | 2 => 3 | 3 => 2 | _ => 3)
  | 6 => (fun r : Fin 5 => match r.val with | 0 => (6 : ZMod 7) | 1 => 3 | 2 => 4 | 3 => 1 | _ => 0)
  | _ => (fun r : Fin 5 => match r.val with | 0 => (0 : ZMod 7) | 1 => 0 | 2 => 0 | 3 => 0 | _ => 0)

private def cert1 (k : Fin 8) : Fin 5 → ZMod 7 :=
  match k.val with
  | 0 => (fun r : Fin 5 => match r.val with | 0 => (1 : ZMod 7) | 1 => 4 | 2 => 6 | 3 => 1 | _ => 2)
  | 1 => (fun r : Fin 5 => match r.val with | 0 => (6 : ZMod 7) | 1 => 5 | 2 => 0 | 3 => 6 | _ => 4)
  | 2 => (fun r : Fin 5 => match r.val with | 0 => (1 : ZMod 7) | 1 => 2 | 2 => 4 | 3 => 6 | _ => 1)
  | 3 => (fun r : Fin 5 => match r.val with | 0 => (1 : ZMod 7) | 1 => 0 | 2 => 2 | 3 => 3 | _ => 1)
  | 4 => (fun r : Fin 5 => match r.val with | 0 => (5 : ZMod 7) | 1 => 3 | 2 => 1 | 3 => 3 | _ => 2)
  | 5 => (fun r : Fin 5 => match r.val with | 0 => (4 : ZMod 7) | 1 => 0 | 2 => 1 | 3 => 4 | _ => 5)
  | 6 => (fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 4 | 2 => 6 | 3 => 1 | _ => 0)
  | _ => (fun r : Fin 5 => match r.val with | 0 => (0 : ZMod 7) | 1 => 0 | 2 => 0 | 3 => 0 | _ => 0)

private def cert2 (k : Fin 8) : Fin 5 → ZMod 7 :=
  match k.val with
  | 0 => (fun r : Fin 5 => match r.val with | 0 => (4 : ZMod 7) | 1 => 4 | 2 => 1 | 3 => 4 | _ => 1)
  | 1 => (fun r : Fin 5 => match r.val with | 0 => (2 : ZMod 7) | 1 => 3 | 2 => 3 | 3 => 3 | _ => 3)
  | 2 => (fun r : Fin 5 => match r.val with | 0 => (4 : ZMod 7) | 1 => 3 | 2 => 3 | 3 => 3 | _ => 1)
  | 3 => (fun r : Fin 5 => match r.val with | 0 => (6 : ZMod 7) | 1 => 6 | 2 => 6 | 3 => 6 | _ => 4)
  | 4 => (fun r : Fin 5 => match r.val with | 0 => (4 : ZMod 7) | 1 => 2 | 2 => 6 | 3 => 5 | _ => 4)
  | 5 => (fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 3 | 2 => 3 | 3 => 2 | _ => 3)
  | 6 => (fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 4 | 2 => 6 | 3 => 1 | _ => 0)
  | _ => (fun r : Fin 5 => match r.val with | 0 => (0 : ZMod 7) | 1 => 0 | 2 => 0 | 3 => 0 | _ => 0)

private def cert3 (k : Fin 8) : Fin 5 → ZMod 7 :=
  match k.val with
  | 0 => (fun r : Fin 5 => match r.val with | 0 => (4 : ZMod 7) | 1 => 6 | 2 => 1 | 3 => 1 | _ => 2)
  | 1 => (fun r : Fin 5 => match r.val with | 0 => (5 : ZMod 7) | 1 => 0 | 2 => 6 | 3 => 6 | _ => 4)
  | 2 => (fun r : Fin 5 => match r.val with | 0 => (2 : ZMod 7) | 1 => 4 | 2 => 1 | 3 => 6 | _ => 1)
  | 3 => (fun r : Fin 5 => match r.val with | 0 => (0 : ZMod 7) | 1 => 2 | 2 => 1 | 3 => 3 | _ => 1)
  | 4 => (fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 1 | 2 => 5 | 3 => 3 | _ => 2)
  | 5 => (fun r : Fin 5 => match r.val with | 0 => (0 : ZMod 7) | 1 => 1 | 2 => 4 | 3 => 4 | _ => 5)
  | 6 => (fun r : Fin 5 => match r.val with | 0 => (4 : ZMod 7) | 1 => 6 | 2 => 3 | 3 => 1 | _ => 0)
  | _ => (fun r : Fin 5 => match r.val with | 0 => (0 : ZMod 7) | 1 => 0 | 2 => 0 | 3 => 0 | _ => 0)

private def cert4 (k : Fin 8) : Fin 5 → ZMod 7 :=
  match k.val with
  | 0 => (fun r : Fin 5 => match r.val with | 0 => (4 : ZMod 7) | 1 => 1 | 2 => 4 | 3 => 4 | _ => 1)
  | 1 => (fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 3 | 2 => 2 | 3 => 3 | _ => 3)
  | 2 => (fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 3 | 2 => 4 | 3 => 3 | _ => 1)
  | 3 => (fun r : Fin 5 => match r.val with | 0 => (6 : ZMod 7) | 1 => 6 | 2 => 6 | 3 => 6 | _ => 4)
  | 4 => (fun r : Fin 5 => match r.val with | 0 => (2 : ZMod 7) | 1 => 6 | 2 => 4 | 3 => 5 | _ => 4)
  | 5 => (fun r : Fin 5 => match r.val with | 0 => (3 : ZMod 7) | 1 => 3 | 2 => 3 | 3 => 2 | _ => 3)
  | 6 => (fun r : Fin 5 => match r.val with | 0 => (4 : ZMod 7) | 1 => 6 | 2 => 3 | 3 => 1 | _ => 0)
  | _ => (fun r : Fin 5 => match r.val with | 0 => (0 : ZMod 7) | 1 => 0 | 2 => 0 | 3 => 0 | _ => 0)

private def cert5 (k : Fin 8) : Fin 5 → ZMod 7 :=
  match k.val with
  | 0 => (fun r : Fin 5 => match r.val with | 0 => (6 : ZMod 7) | 1 => 1 | 2 => 4 | 3 => 1 | _ => 2)
  | 1 => (fun r : Fin 5 => match r.val with | 0 => (0 : ZMod 7) | 1 => 6 | 2 => 5 | 3 => 6 | _ => 4)
  | 2 => (fun r : Fin 5 => match r.val with | 0 => (4 : ZMod 7) | 1 => 1 | 2 => 2 | 3 => 6 | _ => 1)
  | 3 => (fun r : Fin 5 => match r.val with | 0 => (2 : ZMod 7) | 1 => 1 | 2 => 0 | 3 => 3 | _ => 1)
  | 4 => (fun r : Fin 5 => match r.val with | 0 => (1 : ZMod 7) | 1 => 5 | 2 => 3 | 3 => 3 | _ => 2)
  | 5 => (fun r : Fin 5 => match r.val with | 0 => (1 : ZMod 7) | 1 => 4 | 2 => 0 | 3 => 4 | _ => 5)
  | 6 => (fun r : Fin 5 => match r.val with | 0 => (6 : ZMod 7) | 1 => 3 | 2 => 4 | 3 => 1 | _ => 0)
  | _ => (fun r : Fin 5 => match r.val with | 0 => (0 : ZMod 7) | 1 => 0 | 2 => 0 | 3 => 0 | _ => 0)

/-! Scalar uniqueness for constant permutation σ₀_inv at λ ∈ {1, 2, 4} mod 7 -/

private def L2 (i : Fin 7) : Fin 8 → ZMod 7 :=
  match i.val with
  | 0 => (fun k : Fin 8 => match k.val with | 0 => (6 : ZMod 7) | 1 => 4 | 2 => 3 | 3 => 4 | 4 => 3 | 5 => 1 | 6 => 1 | _ => 0)
  | 1 => (fun k : Fin 8 => match k.val with | 0 => (6 : ZMod 7) | 1 => 3 | 2 => 1 | 3 => 6 | 4 => 4 | 5 => 5 | 6 => 5 | _ => 0)
  | 2 => (fun k : Fin 8 => match k.val with | 0 => (6 : ZMod 7) | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 6 | 6 => 6 | _ => 0)
  | 3 => (fun k : Fin 8 => match k.val with | 0 => (6 : ZMod 7) | 1 => 5 | 2 => 5 | 3 => 2 | 4 => 1 | 5 => 4 | 6 => 4 | _ => 0)
  | 4 => (fun k : Fin 8 => match k.val with | 0 => (0 : ZMod 7) | 1 => 3 | 2 => 3 | 3 => 1 | 4 => 4 | 5 => 2 | 6 => 5 | _ => 0)
  | 5 => (fun k : Fin 8 => match k.val with | 0 => (1 : ZMod 7) | 1 => 3 | 2 => 4 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 5 | _ => 0)
  | _ => (fun k : Fin 8 => match k.val with | 0 => (0 : ZMod 7) | 1 => 4 | 2 => 4 | 3 => 6 | 4 => 3 | 5 => 6 | 6 => 2 | _ => 0)

private def L4 (i : Fin 7) : Fin 8 → ZMod 7 :=
  match i.val with
  | 0 => (fun k : Fin 8 => match k.val with | 0 => (0 : ZMod 7) | 1 => 6 | 2 => 3 | 3 => 6 | 4 => 5 | 5 => 3 | 6 => 1 | _ => 0)
  | 1 => (fun k : Fin 8 => match k.val with | 0 => (6 : ZMod 7) | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 1 | 6 => 5 | _ => 0)
  | 2 => (fun k : Fin 8 => match k.val with | 0 => (3 : ZMod 7) | 1 => 2 | 2 => 2 | 3 => 4 | 4 => 4 | 5 => 2 | 6 => 3 | _ => 0)
  | 3 => (fun k : Fin 8 => match k.val with | 0 => (5 : ZMod 7) | 1 => 3 | 2 => 6 | 3 => 5 | 4 => 1 | 5 => 6 | 6 => 2 | _ => 0)
  | 4 => (fun k : Fin 8 => match k.val with | 0 => (1 : ZMod 7) | 1 => 2 | 2 => 6 | 3 => 1 | 4 => 4 | 5 => 4 | 6 => 3 | _ => 0)
  | 5 => (fun k : Fin 8 => match k.val with | 0 => (0 : ZMod 7) | 1 => 5 | 2 => 6 | 3 => 5 | 4 => 3 | 5 => 6 | 6 => 4 | _ => 0)
  | _ => (fun k : Fin 8 => match k.val with | 0 => (4 : ZMod 7) | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 3 | 6 => 5 | _ => 0)

private def scRes (lam : ZMod 7) (u : Fin 8 → ZMod 7) : Fin 8 → ZMod 7
  | ⟨0, _⟩ => (lam - 1) * u 0 + u 2 - lam * u 3
  | ⟨1, _⟩ => (1 - lam) * u 1 + lam * u 3 - u 4
  | ⟨2, _⟩ => (1 - lam) * u 2 + lam * u 5 - u 6
  | ⟨3, _⟩ => (lam - 1) * u 3 + u 6 - lam * u 7
  | ⟨4, _⟩ => (1 - lam) * u 4 + lam * u 1 - u 2
  | ⟨5, _⟩ => (lam - 1) * u 5 + u 7 - lam * u 0
  | ⟨6, _⟩ => (1 - lam) * u 6 + lam * u 0 - u 1
  | ⟨7, _⟩ => (lam - 1) * u 7 + u 4 - lam * u 5

private lemma sc_zero_lam1 (u : Fin 8 → ZMod 7) (hu0 : u 0 = 0)
    (hres : ∀ k : Fin 8, scRes 1 u k = 0) : ∀ i : Fin 8, u i = 0 := by
  have h6 : u 0 - u 1 = 0 := by simpa [scRes] using hres 6
  have h4 : u 1 - u 2 = 0 := by simpa [scRes] using hres 4
  have h0 : u 2 - u 3 = 0 := by simpa [scRes] using hres 0
  have h1 : u 3 - u 4 = 0 := by simpa [scRes] using hres 1
  have h5 : u 7 - u 0 = 0 := by simpa [scRes] using hres 5
  have h3 : u 6 - u 7 = 0 := by simpa [scRes] using hres 3
  have h2 : u 5 - u 6 = 0 := by simpa [scRes] using hres 2
  have u1 : u 1 = 0 := by linear_combination hu0 - h6
  have u2 : u 2 = 0 := by linear_combination u1 - h4
  have u3 : u 3 = 0 := by linear_combination u2 - h0
  have u4 : u 4 = 0 := by linear_combination u3 - h1
  have u7 : u 7 = 0 := by linear_combination hu0 + h5
  have u6 : u 6 = 0 := by linear_combination u7 + h3
  have u5 : u 5 = 0 := by linear_combination u6 + h2
  intro i; fin_cases i <;> assumption

private lemma sc_zero_of_leftInv (lam : ZMod 7) (L : Fin 7 → Fin 8 → ZMod 7)
    (hL : ∀ i j : Fin 7, ∑ k : Fin 8, L i k * scRes lam (fun m => if m.val = j.val + 1 then 1 else 0) k =
      if i = j then 1 else 0)
    (u : Fin 8 → ZMod 7) (hu0 : u 0 = 0) (hres : ∀ k : Fin 8, scRes lam u k = 0) :
    ∀ i : Fin 8, u i = 0 := by
  have hlin : ∀ k : Fin 8, scRes lam u k =
      ∑ j : Fin 7, u ⟨j.val + 1, by omega⟩ * scRes lam (fun m => if m.val = j.val + 1 then 1 else 0) k := by
    intro k
    fin_cases k <;> simp [scRes, hu0, Fin.sum_univ_seven] <;> ring
  intro i
  by_cases hi : i.val = 0
  · have : i = 0 := Fin.ext hi
    rw [this, hu0]
  · let i' : Fin 7 := ⟨i.val - 1, by omega⟩
    have hi' : (⟨i'.val + 1, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp [i']; omega)
    have h0 : ∑ k : Fin 8, L i' k * scRes lam u k = 0 := by simp only [hres, mul_zero, Finset.sum_const_zero]
    have h1 : ∑ k : Fin 8, L i' k * scRes lam u k =
        ∑ j : Fin 7, u ⟨j.val + 1, by omega⟩ *
          (∑ k : Fin 8, L i' k * scRes lam (fun m => if m.val = j.val + 1 then 1 else 0) k) := by
      simp_rw [hlin, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h1] at h0
    simp_rw [hL] at h0
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    rwa [hi'] at h0

private lemma z7_f2_pos (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ZMod 7)
    (h0 : a0 - 4 * a1 + 4 * b1 - c0 = 0)
    (h1 : a1 - 4 * a2 + 4 * b2 - c1 = 0)
    (h2 : a2 - 4 * a0 + 4 * b0 - c2 = 0) :
    (1 - 2) * (a0 + 2 * a1 + 4 * a2) + 2 * (b0 + 2 * b1 + 4 * b2) - (c0 + 2 * c1 + 4 * c2) = 0 := by
  have h7 : (7 : ZMod 7) = 0 := rfl
  linear_combination h0 + 2 * h1 + 4 * h2 + (2 * a0 - 2 * b0) * h7

private lemma z7_f2_neg (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ZMod 7)
    (h0 : 4 * a1 - a0 + b0 - 4 * c1 = 0)
    (h1 : 4 * a2 - a1 + b1 - 4 * c2 = 0)
    (h2 : 4 * a0 - a2 + b2 - 4 * c0 = 0) :
    (2 - 1) * (a0 + 2 * a1 + 4 * a2) + (b0 + 2 * b1 + 4 * b2) - 2 * (c0 + 2 * c1 + 4 * c2) = 0 := by
  have h7 : (7 : ZMod 7) = 0 := rfl
  linear_combination h0 + 2 * h1 + 4 * h2 + (-2 * a0 + 2 * c0) * h7

private lemma z7_f4_pos (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ZMod 7)
    (h0 : a0 - 4 * a1 + 4 * b1 - c0 = 0)
    (h1 : a1 - 4 * a2 + 4 * b2 - c1 = 0)
    (h2 : a2 - 4 * a0 + 4 * b0 - c2 = 0) :
    (1 - 1) * (a0 + 4 * a1 + 2 * a2) + 1 * (b0 + 4 * b1 + 2 * b2) - (c0 + 4 * c1 + 2 * c2) = 0 := by
  have h7 : (7 : ZMod 7) = 0 := rfl
  linear_combination h0 + 4 * h1 + 2 * h2 + (a0 + 2 * a2 - b0 - 2 * b2) * h7

private lemma z7_f4_neg (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ZMod 7)
    (h0 : 4 * a1 - a0 + b0 - 4 * c1 = 0)
    (h1 : 4 * a2 - a1 + b1 - 4 * c2 = 0)
    (h2 : 4 * a0 - a2 + b2 - 4 * c0 = 0) :
    (1 - 1) * (a0 + 4 * a1 + 2 * a2) + (b0 + 4 * b1 + 2 * b2) - 1 * (c0 + 4 * c1 + 2 * c2) = 0 := by
  have h7 : (7 : ZMod 7) = 0 := rfl
  linear_combination h0 + 4 * h1 + 2 * h2 + (-a0 - 2 * a2 + c0 + 2 * c2) * h7

private lemma z7_solve3 (a b c : ZMod 7)
    (h1 : a + b + c = 0) (h2 : a + 2 * b + 4 * c = 0) (h4 : a + 4 * b + 2 * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  revert a b c h1 h2 h4
  decide

private lemma const_vec_unique (v : Fin 8 → Vec5) (hv0 : v 0 = w₀)
    (hres : ∀ k r, wRes (fun _ => σ₀_inv) v k r = 0) :
    ∀ i : Fin 8, v i = w₀ := by
  let u : Fin 8 → Vec5 := fun i r => v i r - w₀ r
  have hu0 : ∀ r, u 0 r = 0 := fun r => by simp [u, hv0]
  have hw_zero : ∀ k r, wRes (fun _ => σ₀_inv) (fun _ => w₀) k r = 0 := by
    intro k r; fin_cases k <;> fin_cases r <;> decide
  have hures : ∀ k r, wRes (fun _ => σ₀_inv) u k r = 0 := by
    intro k r
    have hv := hres k r
    have hw := hw_zero k r
    fin_cases k <;> simp only [wRes, u] at hv hw ⊢ <;> linear_combination hv - hw
  have hs0 : σ₀_inv⁻¹ 0 = 1 := by decide
  have hs1 : σ₀_inv⁻¹ 1 = 2 := by decide
  have hs2 : σ₀_inv⁻¹ 2 = 0 := by decide
  have hs3 : σ₀_inv⁻¹ 3 = 3 := by decide
  have hs4 : σ₀_inv⁻¹ 4 = 4 := by decide
  have hu3 : ∀ i, u i 3 = 0 := sc_zero_of_leftInv 4 L4 (by decide) (fun i => u i 3) (hu0 3) (fun k => by
    have hk := hures k 3
    fin_cases k <;> simp only [wRes, scRes, hs3] at hk ⊢ <;> linear_combination hk)
  have hu4 : ∀ i, u i 4 = 0 := sc_zero_of_leftInv 4 L4 (by decide) (fun i => u i 4) (hu0 4) (fun k => by
    have hk := hures k 4
    fin_cases k <;> simp only [wRes, scRes, hs4] at hk ⊢ <;> linear_combination hk)
  have hf1 : ∀ i, u i 0 + u i 1 + u i 2 = 0 :=
    sc_zero_of_leftInv 4 L4 (by decide) (fun i => u i 0 + u i 1 + u i 2)
      (by simp [hu0]) (fun k => by
        have h0 := hures k 0; have h1 := hures k 1; have h2 := hures k 2
        fin_cases k <;> simp only [wRes, scRes, hs0, hs1, hs2] at h0 h1 h2 ⊢ <;>
          linear_combination h0 + h1 + h2)
  have hf2 : ∀ i, u i 0 + 2 * u i 1 + 4 * u i 2 = 0 :=
    sc_zero_of_leftInv 2 L2 (by decide) (fun i => u i 0 + 2 * u i 1 + 4 * u i 2)
      (by simp [hu0]) (fun k => by
        have h0 := hures k 0; have h1 := hures k 1; have h2 := hures k 2
        fin_cases k <;> simp only [wRes, scRes, hs0, hs1, hs2] at h0 h1 h2 ⊢
        · exact z7_f2_neg _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f2_pos _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f2_pos _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f2_neg _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f2_pos _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f2_neg _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f2_pos _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f2_neg _ _ _ _ _ _ _ _ _ h0 h1 h2)
  have hf4 : ∀ i, u i 0 + 4 * u i 1 + 2 * u i 2 = 0 :=
    sc_zero_lam1 (fun i => u i 0 + 4 * u i 1 + 2 * u i 2)
      (by simp [hu0]) (fun k => by
        have h0 := hures k 0; have h1 := hures k 1; have h2 := hures k 2
        fin_cases k <;> simp only [wRes, scRes, hs0, hs1, hs2] at h0 h1 h2 ⊢
        · exact z7_f4_neg _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f4_pos _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f4_pos _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f4_neg _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f4_pos _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f4_neg _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f4_pos _ _ _ _ _ _ _ _ _ h0 h1 h2
        · exact z7_f4_neg _ _ _ _ _ _ _ _ _ h0 h1 h2)
  intro i
  ext r
  obtain ⟨h_u0, h_u1, h_u2⟩ := z7_solve3 (u i 0) (u i 1) (u i 2) (hf1 i) (hf2 i) (hf4 i)
  have h3 := hu3 i; have h5 := hu4 i
  fin_cases r
  · exact sub_eq_zero.mp h_u0
  · exact sub_eq_zero.mp h_u1
  · exact sub_eq_zero.mp h_u2
  · exact sub_eq_zero.mp h3
  · exact sub_eq_zero.mp h5

private lemma knotCount_h₀_inv_le_one : knotCount h₀⁻¹ ≤ 1 := by
  classical
  rw [h₀_inv_eq]
  unfold knotCount
  rw [Fintype.card_le_one_iff]
  rintro ⟨x, hx, hx0⟩ ⟨y, hy, hy0⟩
  suffices huniq : ∀ z : Fin 8 → H, IsKnot8 z → z 0 = h₀_inv → z = fun _ => h₀_inv by
    exact Subtype.ext ((huniq x hx hx0).trans (huniq y hy hy0).symm)
  intro z hz hz0
  rcases hz with ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
  have ht0 : (z 0).t = 2 := by rw [hz0]; rfl
  have ht1 : (z 1).t = 2 := (t_eq_of_conj _ _ _ r6).symm.trans ht0
  have ht2 : (z 2).t = 2 := (t_eq_of_conj _ _ _ r4).symm.trans ht1
  have ht3 : (z 3).t = 2 := (t_eq_of_conj' _ _ _ r0).symm.trans ht2
  have ht4 : (z 4).t = 2 := (t_eq_of_conj _ _ _ r1).symm.trans ht3
  have ht5 : (z 5).t = 2 := (t_eq_of_conj' _ _ _ r7).symm.trans ht4
  have ht6 : (z 6).t = 2 := (t_eq_of_conj _ _ _ r2).symm.trans ht5
  have ht7 : (z 7).t = 2 := (t_eq_of_conj' _ _ _ r3).symm.trans ht6
  have hs0 : (z 0).σ = σ₀_inv := by rw [hz0]; rfl
  have ho0 : (z 0).σ * (z 0).σ * (z 0).σ = 1 ∧ (z 0).σ ≠ 1 := by
    rw [hs0]
    refine ⟨by ext i; fin_cases i <;> decide, fun h => ?_⟩
    have h0 : σ₀_inv 0 = (1 : Equiv.Perm (Fin 5)) 0 := congrArg (fun p => p 0) h
    exact (by decide : σ₀_inv 0 ≠ (1 : Equiv.Perm (Fin 5)) 0) h0
  have s0_eq : (z 0).σ⁻¹ * (z 2).σ * (z 0).σ = (z 3).σ := congrArg H.σ r0
  have s1_eq : (z 1).σ * (z 3).σ * (z 1).σ⁻¹ = (z 4).σ := congrArg H.σ r1
  have s2_eq : (z 2).σ * (z 5).σ * (z 2).σ⁻¹ = (z 6).σ := congrArg H.σ r2
  have s3_eq : (z 3).σ⁻¹ * (z 6).σ * (z 3).σ = (z 7).σ := congrArg H.σ r3
  have s4_eq : (z 4).σ * (z 1).σ * (z 4).σ⁻¹ = (z 2).σ := congrArg H.σ r4
  have s5_eq : (z 5).σ⁻¹ * (z 7).σ * (z 5).σ = (z 0).σ := congrArg H.σ r5
  have s6_eq : (z 6).σ * (z 0).σ * (z 6).σ⁻¹ = (z 1).σ := congrArg H.σ r6
  have s7_eq : (z 7).σ⁻¹ * (z 4).σ * (z 7).σ = (z 5).σ := congrArg H.σ r7
  have ho1 := σ_conj_order3 s6_eq ho0.1 ho0.2
  have ho2 := σ_conj_order3 s4_eq ho1.1 ho1.2
  have ho3 := σ_conj_order3' s0_eq ho2.1 ho2.2
  have ho4 := σ_conj_order3 s1_eq ho3.1 ho3.2
  have ho5 := σ_conj_order3' s7_eq ho4.1 ho4.2
  have ho6 := σ_conj_order3 s2_eq ho5.1 ho5.2
  obtain ⟨i2, hi2⟩ := mem_tc_of_order3 (z 2).σ ho2.1 ho2.2
  obtain ⟨i6, hi6⟩ := mem_tc_of_order3 (z 6).σ ho6.1 ho6.2
  have hs_all : (fun k => (z k).σ) = sFromPair i2 i6 := by
    have h1 : (z 1).σ = tc i6 * σ₀_inv * (tc i6)⁻¹ := by rw [← s6_eq, hi6, hs0]
    have h3 : (z 3).σ = σ₀_inv⁻¹ * tc i2 * σ₀_inv := by rw [← s0_eq, hi2, hs0]
    have h4 : (z 4).σ = (tc i6 * σ₀_inv * (tc i6)⁻¹) * (σ₀_inv⁻¹ * tc i2 * σ₀_inv) *
        (tc i6 * σ₀_inv * (tc i6)⁻¹)⁻¹ := by rw [← s1_eq, h1, h3]
    have h5 : (z 5).σ = (tc i2)⁻¹ * tc i6 * tc i2 := by
      rw [hi2, hi6, ← s2_eq]; group
    have h7 : (z 7).σ = (σ₀_inv⁻¹ * tc i2 * σ₀_inv)⁻¹ * tc i6 * (σ₀_inv⁻¹ * tc i2 * σ₀_inv) := by
      rw [← s3_eq, h3, hi6]
    funext k; fin_cases k
    · exact hs0
    · exact h1
    · exact hi2.symm
    · exact h3
    · exact h4
    · exact h5
    · exact hi6.symm
    · exact h7
  have hchk : checkInvPair i2 i6 = true := by
    have hs0' : sFromPair i2 i6 0 = σ₀_inv := rfl
    have hs1' : sFromPair i2 i6 1 = tc i6 * σ₀_inv * (tc i6)⁻¹ := rfl
    have hs2' : sFromPair i2 i6 2 = tc i2 := rfl
    have hs3' : sFromPair i2 i6 3 = σ₀_inv⁻¹ * tc i2 * σ₀_inv := rfl
    have hs4' : sFromPair i2 i6 4 =
        (tc i6 * σ₀_inv * (tc i6)⁻¹) * (σ₀_inv⁻¹ * tc i2 * σ₀_inv) * (tc i6 * σ₀_inv * (tc i6)⁻¹)⁻¹ := rfl
    have hs5' : sFromPair i2 i6 5 = (tc i2)⁻¹ * tc i6 * tc i2 := rfl
    have hs7' : sFromPair i2 i6 7 = (σ₀_inv⁻¹ * tc i2 * σ₀_inv)⁻¹ * tc i6 * (σ₀_inv⁻¹ * tc i2 * σ₀_inv) := rfl
    have ha : sFromPair i2 i6 4 * sFromPair i2 i6 1 * (sFromPair i2 i6 4)⁻¹ = sFromPair i2 i6 2 := by
      rw [← hs_all]; exact s4_eq
    have hb : (sFromPair i2 i6 5)⁻¹ * sFromPair i2 i6 7 * sFromPair i2 i6 5 = sFromPair i2 i6 0 := by
      rw [← hs_all]; exact s5_eq
    have hc : (sFromPair i2 i6 7)⁻¹ * sFromPair i2 i6 4 * sFromPair i2 i6 7 = sFromPair i2 i6 5 := by
      rw [← hs_all]; exact s7_eq
    rw [hs4', hs1', hs2'] at ha
    rw [hs5', hs7', hs0'] at hb
    rw [hs7', hs4', hs5'] at hc
    have hfa : (fun x => (((tc i6 * σ₀_inv * (tc i6)⁻¹) * (σ₀_inv⁻¹ * tc i2 * σ₀_inv) *
        (tc i6 * σ₀_inv * (tc i6)⁻¹)⁻¹ * (tc i6 * σ₀_inv * (tc i6)⁻¹) *
        ((tc i6 * σ₀_inv * (tc i6)⁻¹) * (σ₀_inv⁻¹ * tc i2 * σ₀_inv) *
        (tc i6 * σ₀_inv * (tc i6)⁻¹)⁻¹)⁻¹ : Equiv.Perm (Fin 5)) x)) =
        fun x => (tc i2 : Equiv.Perm (Fin 5)) x := congrArg (fun p x => p x) ha
    have hfb : (fun x => (((tc i2)⁻¹ * tc i6 * tc i2)⁻¹ *
        ((σ₀_inv⁻¹ * tc i2 * σ₀_inv)⁻¹ * tc i6 * (σ₀_inv⁻¹ * tc i2 * σ₀_inv)) *
        ((tc i2)⁻¹ * tc i6 * tc i2) : Equiv.Perm (Fin 5)) x) =
        fun x => (σ₀_inv : Equiv.Perm (Fin 5)) x := congrArg (fun p x => p x) hb
    have hfc : (fun x => (((σ₀_inv⁻¹ * tc i2 * σ₀_inv)⁻¹ * tc i6 * (σ₀_inv⁻¹ * tc i2 * σ₀_inv))⁻¹ *
        ((tc i6 * σ₀_inv * (tc i6)⁻¹) * (σ₀_inv⁻¹ * tc i2 * σ₀_inv) * (tc i6 * σ₀_inv * (tc i6)⁻¹)⁻¹) *
        ((σ₀_inv⁻¹ * tc i2 * σ₀_inv)⁻¹ * tc i6 * (σ₀_inv⁻¹ * tc i2 * σ₀_inv)) : Equiv.Perm (Fin 5)) x) =
        fun x => (((tc i2)⁻¹ * tc i6 * tc i2 : Equiv.Perm (Fin 5)) x) := congrArg (fun p x => p x) hc
    simp only [σ₀_inv, mul_inv_rev, inv_inv, mul_assoc, Equiv.Perm.mul_apply, tc_apply_eq, tc_inv_apply_eq] at hfa hfb hfc
    unfold checkInvPair
    dsimp only
    rw [funEqB_of_eq hfa, funEqB_of_eq hfb, funEqB_of_eq hfc]
    rfl
  have hv0 : (z 0).v = w₀ := by rw [hz0]; rfl
  have hres : ∀ k r, wRes (sFromPair i2 i6) (fun j => (z j).v) k r = 0 := by
    rw [← hs_all]
    intro k r
    fin_cases k
    · exact vec_eq_of_neg _ _ _ ht0 ht2 ht3 r0 r
    · exact vec_eq_of_pos _ _ _ ht1 ht3 ht4 r1 r
    · exact vec_eq_of_pos _ _ _ ht2 ht5 ht6 r2 r
    · exact vec_eq_of_neg _ _ _ ht3 ht6 ht7 r3 r
    · exact vec_eq_of_pos _ _ _ ht4 ht1 ht2 r4 r
    · exact vec_eq_of_neg _ _ _ ht5 ht7 ht0 r5 r
    · exact vec_eq_of_pos _ _ _ ht6 ht0 ht1 r6 r
    · exact vec_eq_of_neg _ _ _ ht7 ht4 ht5 r7 r
  rcases classify_inv_pairs i2 i6 hchk with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hs_const : sFromPair 11 11 = fun _ => σ₀_inv := by
      funext k; ext r; fin_cases k <;> fin_cases r <;> decide
    rw [hs_const] at hres hs_all
    have hv_all := const_vec_unique (fun j => (z j).v) hv0 hres
    funext i
    apply H.ext
    · exact hv_all i
    · exact congrFun hs_all i
    · fin_cases i <;> assumption
  · exact (farkas_contradiction _ cert0 _ hv0 hres (by decide) (by decide)).elim
  · exact (farkas_contradiction _ cert1 _ hv0 hres (by decide) (by decide)).elim
  · exact (farkas_contradiction _ cert2 _ hv0 hres (by decide) (by decide)).elim
  · exact (farkas_contradiction _ cert3 _ hv0 hres (by decide) (by decide)).elim
  · exact (farkas_contradiction _ cert4 _ hv0 hres (by decide) (by decide)).elim
  · exact (farkas_contradiction _ cert5 _ hv0 hres (by decide) (by decide)).elim

private lemma not_iso_D_E : ¬ Nonempty (diagD.knotGroup ≃* diagE.knotGroup) := by
  rintro ⟨e⟩
  have heq : Nat.card (diagD.knotGroup →* H) = Nat.card (diagE.knotGroup →* H) := by
    refine Nat.card_congr
      { toFun := fun φ => φ.comp e.symm.toMonoidHom
        invFun := fun ψ => ψ.comp e.toMonoidHom
        left_inv := fun φ => by ext x; simp
        right_inv := fun ψ => by ext x; simp }
  have hne : knotCount h₀ ≠ knotCount h₀⁻¹ := by
    have h1 := two_le_knotCount_h₀
    have h2 := knotCount_h₀_inv_le_one
    omega
  have hlt := card_E_lt_card_D_of_ne h₀ hne
  omega

end MO379806

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379806.main) := by
  intro hmain
  exact MO379806.not_iso_D_E
    (hmain MO379806.diagD MO379806.diagE MO379806.diagD_planar MO379806.diagE_planar
      MO379806.diag_code_eq)
