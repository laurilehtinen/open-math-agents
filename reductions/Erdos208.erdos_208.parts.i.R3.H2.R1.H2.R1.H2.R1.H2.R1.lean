import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0a7d702,
path lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms, license Apache-2.0) and Max Guillabert / CRX, max-otc/crx-erdos-208 (https://github.com/max-otc/crx-erdos-208, license Apache-2.0).
This closed atomic reduction tree partitions the 636-module (~4.49 MB stripped)
proof of `Erdos208.erdos_208.parts.i` into 14 reductions and 15 leaf proofs,
each <= 450 KB and <= 250 local definitions per reduction.
(All `set_option`, `attribute`, `notation`, `scl`/`diag_bound` tactics, and
disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_apply discrepancy_mul discrepancy_blockDiagonal)
open OAI.NumberTheory.ABC.Decoder NumberField Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem Leaks.reindex {p : ℕ} [Fact p.Prime] {V : Type} {P : Packet V p}
    {x y : ι → V} {M : Matrix ι ι (ZMod p)} {ℓ : ℝ} (t : Leaks P x y M ℓ)
    (e f : κ ≃ ι) :
    Leaks P (x ∘ e) (y ∘ f) (M.submatrix f e) ℓ := by
  have eq :
      discrepancy (P.F ∘ (x ∘ e)) (P.F ∘ (y ∘ f)) (M.submatrix f e) =
        (discrepancy (P.F ∘ x) (P.F ∘ y) M).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [Leaks, Fintype.card_congr e, eq]
  exact LowRank.submatrix t _ _
namespace Good
section
variable {P : Family d s} {x y z : ι → G d A}
  {R S : Matrix ι ι (𝓞 K)} {h h' ℓ ℓ' : ℝ}
theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost K R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p))
      (g : G d (W p s (ZMod p))),
      Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
        (R.map (residue K φ)) ℓ) :
    Good K P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd
theorem mono (t : Good K P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good K P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ φ g
  apply LowRank.mono (hp φ g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
theorem trans (t : Good K P x y R h ℓ) (u : Good K P y z S h' ℓ') :
    Good K P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ φ g
  unfold Leaks
  rw [Matrix.map_mul, discrepancy_mul _ ((P p).F ∘ (fun i => g * Unitriangular.map φ (y i))),
    add_mul, add_mul]
  exact (LowRank.mul_left (ht φ g) _).add (LowRank.mul_right (hu φ g) _)
theorem reindex (t : Good K P x y R h ℓ) (e f : κ ≃ ι) :
    Good K P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · change (Matrix.reindex f.symm e.symm R).det ≠ 0
    rw [det_reindex]
    apply mul_ne_zero _ t.det_ne
    exact ((Units.isUnit _).map (Int.castRingHom _)).ne_zero
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ φ g
  exact (ht φ g).reindex e f
theorem blockDiagonal [DecidableEq κ] {B : κ → Matrix ι ι (𝓞 K)}
    {x y : ι × κ → G d A}
    (t : ∀ k, Good K P (fun i => x (i, k)) (fun i => y (i, k)) (B k) h ℓ) :
    Good K P x y (blockDiagonal B) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ φ g
  unfold Leaks
  rw [blockDiagonal_map _ _ (_root_.map_zero _), discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k φ g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)
theorem one [DecidableEq ι] (P : Family d s)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good K P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ φ g
  unfold Leaks
  rw [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)
end
theorem leftTranslate {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) (g : G d A) :
    Good K P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ φ a
  simpa only [mul_assoc, _root_.map_mul] using ht φ (a * Unitriangular.map φ g)
theorem eventually_leaks {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p)),
      Leaks (P p) (Unitriangular.map φ ∘ x) (Unitriangular.map φ ∘ y) (R.map (residue K φ)) ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _ φ
  simpa only [one_mul, Function.comp_def] using ht φ 1
end Good
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.List ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Match)
open OAI.NumberTheory.ABC.Decoder NumberField
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G d A} {h h' ℓ ℓ' : ℝ}
section
variable {P : Family d s}
namespace Trip
theorem mono (t : Trip K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip K P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩
theorem trans (t : Trip K P x y h ℓ) (u : Trip K P y z h' ℓ') :
    Trip K P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩
theorem reindex (t : Trip K P x y h ℓ) (e f : κ ≃ ι) :
    Trip K P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩
theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Trip K P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip K P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm
theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Trip K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip K P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip K P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)
end Trip
namespace Ride
theorem mono (t : Ride K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride K P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩
theorem symm (t : Ride K P x y h ℓ) : Ride K P y x h ℓ :=
  ⟨t.backward, t.forward⟩
theorem trans (t : Ride K P x y h ℓ) (u : Ride K P y z h' ℓ') :
    Ride K P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward
theorem reindex₂ (t : Ride K P x y h ℓ) (e f : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩
theorem reindex (t : Ride K P x y h ℓ) (e : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e
theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Ride K P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩
theorem refl (P : Family d s) (x : ι → G d A) : Ride K P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩
theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Ride K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩
end Ride
end
section Translation
variable {P : Family d s}
theorem Trip.leftTranslate (t : Trip K P x y h ℓ) (g : G d A) :
    Trip K P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩
theorem Ride.leftTranslate (t : Ride K P x y h ℓ) (g : G d A) :
    Ride K P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩
end Translation
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.AxisTranslation ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder AlgebraicTransport NumberField
variable {s d : ℕ} [NeZero s] {P : Family d s}
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable {r m ν : ℕ} {h ℓ : ℝ}
theorem shift_grid (g : (Fin r → R) → G d R) (t : Fin r → R)
    (lines : ∀ i base, Ride K P
      (fun j : Fin m × Fin ν ↦ g (Function.update base i (j.1.val : R)))
      (fun j ↦ g (Function.update base i (t i + j.1.val))) h ℓ) :
    Ride K P (fun j : Node r m × Fin ν ↦ g (point R j.1))
      (fun j ↦ g (t + point R j.1)) (r * h) (r * ℓ) := by
  let offset (S : Finset (Fin r)) (k) := if k ∈ S then t k else 0
  let path S (j : Node r m × Fin ν) := g (offset S + point R j.1)
  suffices ∀ S, Ride K P (path ∅) (path S) (S.card * h) (S.card * ℓ) by
    have beg : offset ∅ = 0 := funext fun _ ↦ by simp [offset]
    have last : offset Finset.univ = t := funext fun _ ↦ by simp [offset]
    simpa [path, beg, last] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact Ride.refl _ _
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul,
      one_mul, one_mul]
    refine ih.trans ?_
    let Rest := {k // k ≠ i} → Fin m
    let A := Rest × Fin m × Fin ν
    let base (f : Rest) (k) :=
      if hk : k ≠ i then offset S k + (f ⟨k, hk⟩).val else 0
    have block : Ride K P
        (fun a : A ↦ g (Function.update (base a.1) i (a.2.1.val : R)))
        (fun a ↦ g (Function.update (base a.1) i (t i + a.2.1.val))) h ℓ :=
      Ride.batch fun f ↦ lines i (base f)
    let split : Node r m ≃ Rest × Fin m :=
      (Equiv.piSplitAt i _).trans (Equiv.prodComm _ _)
    let e : Node r m × Fin ν ≃ A :=
      (Equiv.prodCongr split (.refl _)).trans (Equiv.prodAssoc _ _ _)
    have fst (j) : (e j).1 = (fun k ↦ j.1 k.val) := rfl
    have snd (j) : (e j).2.1 = j.1 i := rfl
    convert block.reindex e using 1 <;>
      funext j <;>
      simp only [path, Function.comp_apply, fst, snd] <;>
      congr 1 <;>
      funext k <;>
      by_cases hk : k = i <;>
      simp [base, offset, point, hk, hi]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Reindexing ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)
open OAI.NumberTheory.ABC.Decoder NumberField
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}
section
variable {P : Family d s}
theorem Ride.pullback {x y : ι → G d A} (t : Ride K P x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    Ride K P (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : Ride K P (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    Ride.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact u.reindex (e.trans (.prodComm _ _))
namespace Shuttle
variable {x : ι → G d A} {y : κ → G d A}
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride K P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle K P x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact (t.pullback ha).reindex₂ e d
theorem of_ride_self [Nonempty ι] {w : ι → G d A} (t : Ride K P x w h ℓ) :
    Shuttle K P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
theorem of_match [Nonempty ι] (P : Family d s) {w : ι → G d A}
    (hm : Match x w ℓ) :
    Shuttle K P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)
theorem refl [Nonempty ι] (P : Family d s) (x : ι → G d A) :
    Shuttle K P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)
theorem symm (t : Shuttle K P x y h ℓ D) : Shuttle K P y x h ℓ D :=
  ⟨t.pos, t.right, t.left, fun hd hf hg => (t.ride hd hg hf).symm⟩
theorem mono (t : Shuttle K P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle K P x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).mono hh hl⟩
theorem enlarge (t : Shuttle K P x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Shuttle K P x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩
theorem trans_same {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' D) :
    Shuttle K P x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact (t.ride hd hf ha).trans (u.ride hd ha hg)
theorem trans {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' E) :
    Shuttle K P x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))
end Shuttle
end
theorem Shuttle.leftTranslate {P : Family d s} {x : ι → G d A} {y : κ → G d A}
    (t : Shuttle K P x y h ℓ D) (a : G d A) :
    Shuttle K P (a * x ·) (a * y ·) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).leftTranslate a⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Translation ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField AlgebraicTransport OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)
variable {s d : ℕ} [NeZero s] {P : Family d s}
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable {ι C N : Type} [Fintype ι] [Fintype C] [Fintype N]
variable {h δ : ℝ}
private theorem columns {u v : C × N → G d R}
    (r : ∀ n, Ride K P (fun c ↦ u (c, n)) (fun c ↦ v (c, n)) h δ) :
    Ride K P u v h δ :=
  have swapped : Ride K P (u ∘ Prod.swap) (v ∘ Prod.swap) h δ := Ride.batch r
  swapped.reindex (.prodComm C N)
theorem diagram [Nonempty ι] [Nonempty C] [Nonempty N]
    {x : ι → G d R} {z : G d R} (comm : ∀ g, z * g = g * z)
    (u v : C × N → G d R)
    (stable : ∀ a, Match x (fun i ↦ x i * u a) δ)
    (move : ∀ c, Ride K P (fun n ↦ u (c, n)) (fun n ↦ v (c, n)) h δ)
    (turn : ∀ n, Match (fun c ↦ v (c, n)) (fun c ↦ z * v (c, n)) δ) :
    Shuttle K P x (fun i ↦ z * x i) (2 * h) (5 * δ) (Fintype.card (ι × C × N)) := by
  let X (a : ι × C × N) := x a.1
  let U a := X a * u a.2
  let V a := X a * v a.2
  have insert : Ride K P X U 0 δ :=
    columns fun a ↦ Ride.of_match P (stable a)
  have along : Ride K P U V h δ :=
    Ride.batch fun i ↦ (Ride.batch move).leftTranslate (x i)
  have vertical : Ride K P V (fun a ↦ z * V a) 0 δ := by
    have r : Ride K P v (fun b ↦ z * v b) 0 δ :=
      columns fun n ↦ Ride.of_match P (turn n)
    refine Ride.batch fun i ↦ ?_
    simpa only [V, X, ← mul_assoc, comm] using r.leftTranslate (x i)
  have top := insert.trans along
  have bottom := top.symm.leftTranslate z
  exact Shuttle.of_ride EvenFibers.fst EvenFibers.fst
    (((top.trans vertical).trans bottom).mono (le_of_eq (by ring)) (le_of_eq (by ring)))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.LargeBox ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField Filter HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Decoder
open Hermite (nodes copies)
open OAI.NumberTheory.ABC.Transport (Box)
variable {s r d : ℕ} [NeZero s] [NeZero r] [NeZero d] {a L T W : ℝ}
variable {K : Type} [Field K] [NumberField K] {y : 𝓞 K}
variable {R : Type} [CommRing R] [Algebra (𝓞 K) R]
theorem far (interpolate : Hermite.InterpolationBound) (J : JetIndex s r d)
    (p : Parameters r d a L) (C : Code s r y W R)
    (hd : 1000 ≤ d) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    (hW : 1 ≤ W) (range : p.radius * W ≤ T / 2) :
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong J.shape a q →
      ∃ D : ℕ, D ≤ q^2 ∧
        Shuttle K P (box R d T)
          (fun x ↦ central d (algebraMap (𝓞 K) R y) * box R d T x)
          (2 * (r * wireCost (nodes p.σ C.D) (copies p.σ q) C.H)) (5 * slack d L) D := by
  let m := nodes p.σ C.D
  have mn : NeZero m := ⟨(p.nodes_pos C.positive).ne'⟩
  let A := Color r m p.M
  let B := Node r m
  filter_upwards [
      interpolate J.shape (by omega) ha ha' p.pos p.small, p.copies_pos,
      eventually_ge_atTop (Fintype.card (Box d T) * Fintype.card A * Fintype.card B)]
    with q interp νpos large
  intro P str
  let ν := copies p.σ q
  have νn : NeZero ν := ⟨νpos.ne'⟩
  refine ⟨Fintype.card (Box d T × A × B × Fin ν), ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      ← mul_assoc, ← mul_assoc, sq]
    exact Nat.mul_le_mul large (p.copies_le q)
  let u (k : A × B × Fin ν) := J.motion (paint C.f k.1) (point R k.2.1)
  let v (k : A × B × Fin ν) := J.motion (paint C.f k.1) (C.t + point R k.2.1)
  refine diagram (fun _ ↦ central_comm ..) u v ?_ ?_ ?_
  · intro k
    exact p.absorb J hd hL hT hW range C.s_le C.positive C.square C.deg C.size R k.1 k.2.1
  · intro c
    refine Ride.mono (shift_grid (J.motion (paint C.f c)) C.t ?_) le_rfl p.leak
    intro i base
    have hor := J.horizontal_wire (paint C.f c) base i (NeZero.pos s) C.s_le
      ((degree_paint ..).trans C.deg)
    have along := interp P str K hor (C.t i) C.H C.nonneg (C.shift i)
    simp only [J.eval_wire] at along
    exact along
  · intro j
    exact J.motion_match C.jet j.1 p.wrap
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
open Decoder OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {G ι κ : Type} [Mul G] [Fintype ι] [Fintype κ]
public def Leaks {p : ℕ} [Fact p.Prime] (P : Packet G p) (x y : ι → G)
    (R : Matrix ι ι ℤ) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) (red p R))
public structure Good (P : PacketSys G) (x y : ι → G)
    (R : Matrix ι ι ℤ) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : R.det ≠ 0
  row : RowCost R h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G), Leaks (P p) (g * x ·) (g * y ·) R ℓ
public def Trip (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop :=
  ∃ R, Good P x y R h ℓ
public structure Ride (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop where
  forward : Trip P x y h ℓ
  backward : Trip P y x h ℓ
public structure Shuttle (P : PacketSys G) (x : ι → G) (y : κ → G) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride P (x ∘ f) (y ∘ g) h ℓ
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Coefficients ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Witt Filter NumberField
theorem cast_surjective (p s : ℕ) [Fact p.Prime] :
    Function.Surjective (Int.castRingHom (W p s (ZMod p))) := by
  intro y
  let e := (TruncatedWittVector.zmodEquivTrunc p s).trans W.mathRingEquiv.symm
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨n, (map_intCast e n).symm⟩
variable {K : Type*} [Field K]
theorem eventually_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : 𝓞 K →+* ZMod p, φ x ≠ 0 := by
  obtain ⟨n, hn, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  filter_upwards [eventually_gt_atTop n.natAbs] with p hp φ h0
  have hz : (n : ZMod p) = 0 := by simpa [h0] using map_dvd φ hd
  have hdiv : (p : ℤ) ∣ n := (CharP.intCast_eq_zero_iff _ p n).mp hz
  exact hp.not_ge <| Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)
theorem eventually_witt_isUnit {x : 𝓞 K} (hx : x ≠ 0) (s : ℕ) [NeZero s] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), IsUnit (φ x) := by
  filter_upwards [eventually_ne_zero hx] with p hp _ φ
  exact (W.isUnit_iff _).mpr (isUnit_iff_ne_zero.mpr <| hp (W.base.comp φ))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.ChangeOfRings ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open NumberField Filter HorizontalPacket OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra
variable {d s : ℕ} [NeZero s] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {P : Families d s} {h ℓ : ℝ} {D : ℕ}
section Integer
variable (K R : Type) [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d ℤ}
theorem Good.of_int {M : Matrix ι ι ℤ} (t : OAI.NumberTheory.ABC.Transport.Good P.onInt x y M h ℓ) :
    Good K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y)
      (M.map (Int.castRingHom _)) h ℓ := by
  constructor
  · intro _
    change ((Int.castRingHom (𝓞 K)).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr t.det_ne
  · intro v i
    simpa [InfinitePlace.map_intCast, Int.norm_eq_abs] using t.row i
  filter_upwards [t.leaks] with p hp _ φ g
  have he : (M.map (Int.castRingHom _)).map (residue K φ) = OAI.NumberTheory.ABC.Transport.red p M := by
    ext i j
    simp [OAI.NumberTheory.ABC.Transport.red]
  obtain ⟨z, rfl⟩ := Unitriangular.map_surjective (cast_surjective p s) g
  have hc : φ.comp (Int.castRingHom R) = Int.castRingHom _ := Subsingleton.elim _ _
  rw [he]
  simp only [Function.comp_apply, ← Unitriangular.map_comp, hc, ← map_mul]
  exact hp z
theorem Trip.of_int (t : OAI.NumberTheory.ABC.Transport.Trip P.onInt x y h ℓ) :
    Trip K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.of_int K R t⟩
theorem Ride.of_int (t : OAI.NumberTheory.ABC.Transport.Ride P.onInt x y h ℓ) :
    Ride K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ :=
  ⟨Trip.of_int K R t.forward, Trip.of_int K R t.backward⟩
theorem Shuttle.of_int {y : κ → G d ℤ} (t : OAI.NumberTheory.ABC.Transport.Shuttle P.onInt x y h ℓ D) :
    Shuttle K P (Unitriangular.map (Int.castRingHom R) ∘ x)
      (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.of_int K R (t.ride hd hf hg)⟩
end Integer
section Localization
variable {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d (𝓞 K)}
  (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]
include hu
theorem Good.delocalize {M : Matrix ι ι (𝓞 K)}
    (t : Good K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) M h ℓ) :
    Good K P x y M h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks, eventually_witt_isUnit hu s] with p hp hp' _ φ g
  obtain ⟨ψ, rfl⟩ : ∃ ψ : R →+* W p s (ZMod p), ψ.comp (algebraMap (𝓞 K) R) = φ :=
    ⟨_, IsLocalization.Away.lift_comp u (hp' φ)⟩
  exact hp ψ g
theorem Trip.delocalize
    (t : Trip K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Trip K P x y h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.delocalize u hu t⟩
theorem Ride.delocalize
    (t : Ride K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.delocalize u hu t.forward, Trip.delocalize u hu t.backward⟩
theorem Shuttle.delocalize {y : κ → G d (𝓞 K)}
    (t : Shuttle K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ D) :
    Shuttle K P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.delocalize u hu (t.ride hd hf hg)⟩
end Localization
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
variable {d s : ℕ}
namespace Shape
variable (S : Shape d s)
include S in
lemma le : s ≤ d :=
  Nat.le_of_succ_le_succ (by simpa using Fintype.card_le_of_surjective _ S.onto)
lemma jump_le (r : Root d) : S.jump r ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ (S.wt r.j).isLt)
lemma jump_add (r : Root d) (k : r.Mid) :
    S.jump (r.left k) + S.jump (r.right k) = S.jump r := by
  have := S.mono k.property.1.le
  have := S.mono k.property.2.le
  simp only [jump, Root.left_i, Root.left_j, Root.right_i, Root.right_j]
  omega
@[simp] lemma jump_top [NeZero d] : S.jump (Root.top d) = s := by
  obtain ⟨i, hi⟩ := S.onto 0
  obtain ⟨j, hj⟩ := S.onto (Fin.last s)
  have := S.mono (Fin.zero_le i)
  have := S.mono (Fin.le_last j)
  simp only [jump, Root.top_i, Root.top_j]
  have : (S.wt i).val = 0 := congrArg Fin.val hi
  have : (S.wt j).val = s := congrArg Fin.val hj
  omega
lemma jump_simple (i : Fin d) : S.jump (Root.simple i) ≤ 1 := by
  simp only [jump, Root.simple_i, Root.simple_j]
  by_contra! h
  obtain ⟨j, hj⟩ := S.onto ⟨(S.wt i.castSucc).val + 1, by omega⟩
  have : (S.wt j).val = (S.wt i.castSucc).val + 1 := congrArg Fin.val hj
  rcases le_or_gt j i.castSucc with h₀|h₀
  · have := S.mono h₀
    omega
  · have := S.mono (show i.succ ≤ j from h₀)
    omega
end Shape
variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
  {S : Shape d s} {g : G d (Polynomial R)} {D : ℕ}
lemma eval₂_map_curve (g : G d (Polynomial R)) (f : R →+* T) (h : T →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom h x) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map (eval₂RingHom (h.comp f) x) g :=
  entry_ext fun _ => eval₂_map f h x
lemma eval_map_curve (g : G d (Polynomial R)) (f : R →+* T) (x : R) :
    Unitriangular.map (evalRingHom (f x)) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map f (Unitriangular.map (evalRingHom x) g) :=
  entry_ext fun r => by simp
lemma Horizontal.map (hg : Horizontal S g D) (f : R →+* T) :
    Horizontal S (Unitriangular.map (mapRingHom f) g) D where
  pos := hg.pos
  deg r := natDegree_map_le.trans (hg.deg r)
  dvd h x z r := by
    rw [eval₂_map_curve, eval₂_map_curve]
    exact hg.dvd _ _ _ _
lemma eval₂_taylor_curve (g : G d (Polynomial R)) (f : R →+* A) (t : R) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (eval₂RingHom f (x + f t)) g :=
  entry_ext fun _ => by simp [taylor_apply, eval₂_comp]
lemma eval_taylor_curve (g : G d (Polynomial R)) (t x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (evalRingHom (x + t)) g :=
  eval₂_taylor_curve _ _ _ _
lemma Horizontal.translate (hg : Horizontal S g D) (t : R) :
    Horizontal S (Unitriangular.map (taylorAlgHom t).toRingHom g) D where
  pos := hg.pos
  deg r := (natDegree_taylor _ t).trans_le (hg.deg r)
  dvd f x z r := by
    rw [eval₂_taylor_curve, eval₂_taylor_curve, add_right_comm x z]
    exact hg.dvd _ _ _ _
lemma eval₂_C_matrix (h : G d R) (f : R →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map C h) = Unitriangular.map f h :=
  entry_ext fun _ => by simp
lemma eval_C_matrix (h : G d R) (x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map C h) = h :=
  eval₂_C_matrix h (RingHom.id _) x
lemma Horizontal.left (hg : Horizontal S g D) (h : G d R) :
    Horizontal S (Unitriangular.map C h * g) D where
  pos := hg.pos
  deg r := by
    rw [entry_mul]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact natDegree_add_le_of_degree_le (by simp) (hg.deg _)
    · exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
        (natDegree_C_mul_le ..).trans (hg.deg _)
  dvd f x z r := by
    rw [map_mul, map_mul, eval₂_C_matrix, eval₂_C_matrix, mul_inv_rev,
      mul_assoc, inv_mul_cancel_left]
    exact hg.dvd _ _ _ _
lemma horizontal_simple (S : Shape d s) (i : Fin d) :
    Horizontal S (simple i (X : Polynomial R)) 1 where
  pos := Nat.one_pos
  deg r := by rw [entry_simple]; split; exact natDegree_X_le; simp
  dvd f x z r := by
    rw [map_simple, map_simple]
    simp only [coe_eval₂RingHom, eval₂_X]
    rw [simple_add, inv_mul_cancel_left, entry_simple]
    split
    · subst r
      simpa using (pow_dvd_pow z (S.jump_simple i))
    · exact dvd_zero _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Lines ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt
theorem Families.Strong.onInt {d s : ℕ} [NeZero s] {S : Shape d s}
    {P : Families d s} {a : ℝ} {q : ℕ} (h : P.Strong S a q) :
    P.onInt.Strong a q := by
  intro p _
  refine ⟨(h p).dim, (h p).pop, ?_⟩
  intro σ hσ hσ' hq
  obtain ⟨B, hsub, hsize, hw⟩ := (h p).curve σ hσ hσ' hq
  let f := Unitriangular.map (Int.castRingHom (W p s (ZMod p))) (n := d+1)
  refine ⟨fun g => B (f g), fun g => hsub _, fun g => hsize _, fun g i t b => ?_⟩
  obtain ⟨w, wd, we, ws⟩ := hw _ _ ((horizontal_simple S i).left (f g)) (t : W p s (ZMod p)) b
  have eval_line (x : ℤ) :
      Unitriangular.map (evalRingHom (x : W p s (ZMod p))) (Unitriangular.map C (f g) * simple i X) =
        f (g * simple i x) := by simp [eval_C_matrix, f]
  exact ⟨w, by simpa only [one_mul] using! wd,
    by simpa only [map_intCast, eval_line] using! we,
    fun x h' hh => by simpa only [map_intCast, eval_line] using! ws x h' hh⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.ABC.Transport.ExpansionSpec ===
section
section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Decoder Filter
public def Spec : Prop :=
  ∀ {s : ℕ} {a R L : ℝ}, 10^6 ≤ s → 0 < a → a ≤ 1 / 4 →
    (s : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
    ∀ (j : ℕ) {L' : ℝ}, L' = (1 + 1 / (8 * (s : ℝ))) ^ j * L →
      ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
        ∃ D : ℕ, D ≤ q ^ e ∧
          Shuttle P (fun g : Box s L => g.val) (fun g : Box s L' => g.val)
            ((q : ℝ) * L' * Real.exp L) (Real.exp (-L / (64 * (s : ℝ)))) D
end OAI.NumberTheory.ABC.Transport.Expansion
end

-- === MOD: OAI.NumberTheory.ABC.Transport.HermiteSpec ===
section
section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter
public def Spec : Prop :=
  ∀ {s : ℕ} {a σ : ℝ}, 2 ≤ s → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (s : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
        (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * q ∧
        ∀ (i : Fin s) (g : G s ℤ) (t : ℤ),
          Ride P (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
            (fun j => g * simple i (t + j.1.val))
            (10 * m * ν * Real.log (2 + m + |(t : ℝ)|))
            (10 * (s : ℝ)^3 * σ / a)
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.ExpansionSchedule ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Real (exp log)
public def level (s L : ℝ) (i : ℕ) : ℝ := (1 + 1 / (8*s)) ^ i * L
public def strip (s X : ℝ) : ℝ := exp (-X / (16*s))
public def fee (s a X σ : ℝ) : ℝ :=
  strip s X + 10 * s^3 * σ / a + strip s X
public def charge (X m ν : ℝ) : ℝ :=
  10 * m * ν * log (2 + m + exp (2 * X))
public structure Funded (s a X σ h ℓ : ℝ) : Prop where
  scale : s^4 ≤ X
  pos : 0 < σ
  small : σ ≤ a / (2 * s^3)
  tiny : σ ≤ 1
  offsets : 12 * s^2 / σ^2 ≤ exp (X/4)
  height {N q m ν : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) (hq : 0 ≤ q)
      (hm : 0 ≤ m) (hν : 0 ≤ ν) (hnodes : m ≤ 12 * s^2 / σ^2)
      (hsamples : ν ≤ σ * q) : N * charge X m ν ≤ q * h
  leakage {N : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ ℓ
public def PathBudgets (s a L : ℝ) (j : ℕ) (σ h ℓ : ℕ → ℝ) : Prop :=
  (∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) ∧
  (∑ i ∈ Finset.range j, h i) ≤ level s L j * exp L ∧
  (∑ i ∈ Finset.range j, ℓ i) ≤ exp (-L / (64*s))
public def Scheduled (s a L : ℝ) (j : ℕ) : Prop :=
  ∃ σ h ℓ : ℕ → ℝ, PathBudgets s a L j σ h ℓ
public def ScheduledWithLowerBound (s a L : ℝ) (j : ℕ) : Prop :=
  ∃ σ h ℓ : ℕ → ℝ,
    (∀ i < j, strip s L * Real.sqrt (level s L i / level s L j) ≤ σ i) ∧
    PathBudgets s a L j σ h ℓ
end OAI.NumberTheory.ABC.Transport.Expansion
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Good ===
section
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {G ι κ : Type} [Fintype ι] [Fintype κ]
namespace Good
section
variable [Mul G] {P : PacketSys G} {x y z : ι → G}
  {R S : Matrix ι ι ℤ} {h h' ℓ ℓ' : ℝ}
theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G),
      Leaks (P p) (g * x ·) (g * y ·) R ℓ) :
    Good P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd
theorem mono (t : Good P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ g
  apply LowRank.mono (hp g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
theorem trans (t : Good P x y R h ℓ) (u : Good P y z S h' ℓ') :
    Good P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ g
  unfold Leaks
  rw [red_mul, discrepancy_mul _ ((P p).F ∘ (g * y ·)), add_mul, add_mul]
  exact (LowRank.mul_left (ht g) _).add (LowRank.mul_right (hu g) _)
theorem reindex (t : Good P x y R h ℓ) (e f : κ ≃ ι) :
    Good P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · rw [← abs_ne_zero, abs_det_submatrix_equiv_equiv, abs_ne_zero]
    exact t.det_ne
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ g
  unfold Leaks
  rw [Fintype.card_congr e]
  have eq :
      discrepancy ((P p).F ∘ (g * (x ∘ e) ·)) ((P p).F ∘ (g * (y ∘ f) ·))
          (red p (R.submatrix f e)) =
        (discrepancy ((P p).F ∘ (g * x ·)) ((P p).F ∘ (g * y ·)) (red p R)).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [eq]
  exact LowRank.submatrix (ht g) _ _
theorem blockDiagonal [DecidableEq κ] {A : κ → Matrix ι ι ℤ}
    {x y : ι × κ → G}
    (t : ∀ k, Good P (fun i => x (i, k)) (fun i => y (i, k)) (A k) h ℓ) :
    Good P x y (blockDiagonal A) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ g
  unfold Leaks
  rw [red_blockDiagonal, discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)
theorem one [DecidableEq ι] (P : PacketSys G)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ g
  unfold Leaks
  rw [red_one]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)
end
theorem leftTranslate [Semigroup G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) (g : G) :
    Good P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ a
  simpa only [mul_assoc] using ht (a * g)
theorem eventually_leaks [Monoid G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Leaks (P p) x y R ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _
  simpa only [one_mul] using ht 1
end Good
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Ride ===
section
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder
variable {G ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G} {h h' ℓ ℓ' : ℝ}
section
variable [Mul G] {P : PacketSys G}
namespace Trip
theorem mono (t : Trip P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩
theorem trans (t : Trip P x y h ℓ) (u : Trip P y z h' ℓ') :
    Trip P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩
theorem reindex (t : Trip P x y h ℓ) (e f : κ ≃ ι) :
    Trip P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩
theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Trip P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm
theorem batch {x y : ι × κ → G}
    (t : ∀ i, Trip P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)
end Trip
namespace Ride
theorem mono (t : Ride P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩
theorem symm (t : Ride P x y h ℓ) : Ride P y x h ℓ :=
  ⟨t.backward, t.forward⟩
theorem trans (t : Ride P x y h ℓ) (u : Ride P y z h' ℓ') :
    Ride P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward
theorem reindex₂ (t : Ride P x y h ℓ) (e f : κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩
theorem reindex (t : Ride P x y h ℓ) (e : κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e
theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Ride P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩
theorem refl (P : PacketSys G) (x : ι → G) : Ride P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩
theorem batch {x y : ι × κ → G}
    (t : ∀ i, Ride P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩
end Ride
end
section Translation
variable [Semigroup G] {P : PacketSys G}
theorem Trip.leftTranslate (t : Trip P x y h ℓ) (g : G) :
    Trip P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩
theorem Ride.leftTranslate (t : Ride P x y h ℓ) (g : G) :
    Ride P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩
end Translation
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Transport.Shuttle ===
section
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder
public structure Routing (G H : Type) [Mul G] [AddCommMonoid H] [Preorder H] where
  ride {ι : Type} [Fintype ι] (x y : ι → G) (h : H) (ℓ : ℝ) : Prop
  mono {ι : Type} [Fintype ι] {x y : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → h ≤ h' → ℓ ≤ ℓ' → ride x y h' ℓ'
  symm {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ride y x h ℓ
  trans {ι : Type} [Fintype ι] {x y z : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → ride y z h' ℓ' → ride x z (h + h') (ℓ + ℓ')
  reindex {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ∀ e f : κ ≃ ι, ride (x ∘ e) (y ∘ f) h ℓ
  of_match {ι : Type} [Fintype ι] {x y : ι → G} {ℓ : ℝ} :
    Match x y ℓ → ride x y 0 ℓ
  batch {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι × κ → G} {h : H} {ℓ : ℝ} :
    (∀ i, ride (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) → ride x y h ℓ
  leftTranslate {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    (∀ a b c : G, a * b * c = a * (b * c)) → ride x y h ℓ →
      ∀ g : G, ride (g * x ·) (g * y ·) h ℓ
public def Routing.plain {G : Type} [Mul G] (P : PacketSys G) : Routing G ℝ where
  ride := Ride P
  mono := Ride.mono
  symm := Ride.symm
  trans := Ride.trans
  reindex := Ride.reindex₂
  of_match := Ride.of_match P
  batch := Ride.batch
  leftTranslate assoc := by
    let : Semigroup G := { mul := (· * ·), mul_assoc := assoc }
    exact Ride.leftTranslate
section General
variable {G H ι κ τ : Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h' : H} {ℓ ℓ' : ℝ} {D E : ℕ}
public structure Routing.Shuttle (R : Routing G H) (x : ι → G) (y : κ → G) (h : H) (ℓ : ℝ) (D : ℕ) :
    Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      R.ride (x ∘ f) (y ∘ g) h ℓ
variable {R : Routing G H}
theorem Routing.refl (R : Routing G H) (x : ι → G) : R.ride x x 0 0 :=
  R.of_match ⟨.refl _, by simp⟩
theorem Routing.pullback (R : Routing G H) {x y : ι → G} (t : R.ride x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    R.ride (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : R.ride (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    R.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact R.reindex u (e.trans (.prodComm _ _)) (e.trans (.prodComm _ _))
namespace Routing.Shuttle
variable {x : ι → G} {y : κ → G}
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : R.ride (x ∘ f) (y ∘ g) h ℓ) :
    Routing.Shuttle R x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact R.reindex (R.pullback t ha) e d
theorem of_ride_self [Nonempty ι] {w : ι → G} (t : R.ride x w h ℓ) :
    Routing.Shuttle R x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
theorem of_match [Nonempty ι] (R : Routing G H) {w : ι → G}
    (hm : Match x w ℓ) :
    Routing.Shuttle R x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (R.of_match hm)
theorem refl [Nonempty ι] (R : Routing G H) (x : ι → G) :
    Routing.Shuttle R x x 0 0 (Fintype.card ι) :=
  of_ride_self (R.refl x)
theorem symm (t : Routing.Shuttle R x y h ℓ D) : Routing.Shuttle R y x h ℓ D :=
  ⟨t.pos, t.right, t.left, fun hd hf hg => R.symm (t.ride hd hg hf)⟩
theorem mono (t : Routing.Shuttle R x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Routing.Shuttle R x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.mono (t.ride hd hf hg) hh hl⟩
theorem enlarge (t : Routing.Shuttle R x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Routing.Shuttle R x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩
theorem trans_same {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' D) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact R.trans (t.ride hd hf ha) (u.ride hd ha hg)
theorem trans {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' E) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))
end Routing.Shuttle
end General
theorem Routing.Shuttle.leftTranslate {G H ι κ : Type} [Semigroup G]
    [AddCommMonoid H] [Preorder H] [Fintype ι] [Fintype κ]
    {R : Routing G H} {x : ι → G} {y : κ → G} {h : H} {ℓ : ℝ} {D : ℕ}
    (t : Routing.Shuttle R x y h ℓ D) (a : G) :
    Routing.Shuttle R (a * x ·) (a * y ·) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.leftTranslate mul_assoc (t.ride hd hf hg) a⟩
variable {G ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}
section
variable [Mul G] {P : PacketSys G}
theorem Shuttle.toRouting {x : ι → G} {y : κ → G} (t : Shuttle P x y h ℓ D) :
    Routing.Shuttle (Routing.plain P) x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩
theorem Routing.Shuttle.toShuttle {x : ι → G} {y : κ → G}
    (t : Routing.Shuttle (Routing.plain P) x y h ℓ D) :
    Transport.Shuttle P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩
theorem Ride.pullback {x y : ι → G} (t : Ride P x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    Ride P (x ∘ f) (y ∘ f) h ℓ :=
  (Routing.plain P).pullback t hf
namespace Shuttle
variable {x : ι → G} {y : κ → G}
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle P x y h ℓ (Fintype.card τ) :=
  (Routing.Shuttle.of_ride (R := Routing.plain P) hf hg t).toShuttle
theorem of_ride_self [Nonempty ι] {w : ι → G} (t : Ride P x w h ℓ) :
    Shuttle P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
theorem of_match [Nonempty ι] (P : PacketSys G) {w : ι → G}
    (hm : Match x w ℓ) :
    Shuttle P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)
theorem refl [Nonempty ι] (P : PacketSys G) (x : ι → G) :
    Shuttle P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)
theorem symm (t : Shuttle P x y h ℓ D) : Shuttle P y x h ℓ D :=
  t.toRouting.symm.toShuttle
theorem mono (t : Shuttle P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle P x y h' ℓ' D :=
  (t.toRouting.mono hh hl).toShuttle
theorem enlarge (t : Shuttle P x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Shuttle P x y h ℓ E :=
  (t.toRouting.enlarge hE hd).toShuttle
theorem trans_same {z : τ → G} (t : Shuttle P x y h ℓ D)
    (u : Shuttle P y z h' ℓ' D) :
    Shuttle P x z (h + h') (ℓ + ℓ') D :=
  (t.toRouting.trans_same u.toRouting).toShuttle
theorem trans {z : τ → G} (t : Shuttle P x y h ℓ D)
    (u : Shuttle P y z h' ℓ' E) :
    Shuttle P x z (h + h') (ℓ + ℓ') (D * E) :=
  (t.toRouting.trans u.toRouting).toShuttle
end Shuttle
end
theorem Shuttle.leftTranslate [Semigroup G] {P : PacketSys G} {x : ι → G} {y : κ → G}
    (t : Shuttle P x y h ℓ D) (a : G) :
    Shuttle P (a * x ·) (a * y ·) h ℓ D :=
  (t.toRouting.leftTranslate a).toShuttle
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Real (exp log sqrt)
lemma level_succ (s L : ℝ) (i : ℕ) :
    level s L (i+1) = (1 + 1 / (8*s)) * level s L i := by
  unfold level
  rw [pow_succ', mul_assoc]
private def overhead (s L : ℝ) : ℝ := exp (L / (128*s))
private structure Large (s R L : ℝ) : Prop where
  s_min : 10^6 ≤ s
  bound : s ≤ R
  initial : R^8 ≤ L
namespace Large
variable {s R L : ℝ} (H : Large s R L)
include H
private lemma s_one : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 10^6).trans H.s_min
private lemma s_pos : 0 < s := zero_lt_one.trans_le H.s_one
private lemma R_one : 1 ≤ R := H.s_one.trans H.bound
private lemma R_pos : 0 < R := H.s_pos.trans_le H.bound
private lemma log_overhead_large :
    1000 * R^4 ≤ L / (128*s) := by
  have hs := H.s_pos
  have hR := H.R_pos
  have h : 128000 ≤ R^3 := calc
    _ ≤ 10^6 := by norm_num
    _ ≤ R := H.s_min.trans H.bound
    _ ≤ R^3 := le_self_pow₀ H.R_one (by decide)
  rw [le_div_iff₀ (by positivity)]
  calc
    1000 * R^4 * (128*s) = 128000 * R^4 * s := by ring
    _ ≤ R^3 * R^4 * R := by gcongr; exact H.bound
    _ = R^8 := by ring
    _ ≤ L := H.initial
private lemma base_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ L / (128*s) := by
  refine le_trans ?_ H.log_overhead_large
  gcongr
  exact (pow_le_pow_right₀ H.s_one hk).trans (pow_le_pow_left₀ H.s_pos.le H.bound _)
private lemma overhead_large :
    1000 * R^4 ≤ overhead s L :=
  H.log_overhead_large.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
private lemma overhead_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ overhead s L :=
  (H.base_bound hk).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
private lemma overhead_one : 1 ≤ overhead s L := by
  have := H.overhead_bound (show 0 ≤ 4 by decide)
  norm_num at this
  exact (by norm_num : (1:ℝ) ≤ 1000).trans this
private lemma word_bound : exp (s^2) ≤ overhead s L := by
  rw [overhead, Real.exp_le_exp]
  exact (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 1000)).trans
    (H.base_bound (by decide))
private lemma L_min : 2 ≤ L := calc
  (2:ℝ) ≤ s := (by norm_num : (2:ℝ) ≤ 10^6).trans H.s_min
  _ ≤ R := H.bound
  _ ≤ R^8 := le_self_pow₀ H.R_one (by decide)
  _ ≤ L := H.initial
private lemma L_pos : 0 < L := zero_lt_two.trans_le H.L_min
private lemma strip_suppresses :
    strip s L * overhead s L ≤ 1 := by
  rw [strip, overhead, ← Real.exp_add, Real.exp_le_one_iff]
  have hs := H.s_pos
  field_simp
  linarith [H.L_pos]
private lemma leak_budget :
    overhead s L ^ 3 * strip s L ≤ exp (-L / (64*s)) := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  linarith [H.L_pos]
private lemma charge_budget :
    overhead s L ^ 3 / strip s L ≤ exp L := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  nlinarith [H.L_pos, H.s_one]
private lemma sigma_small {a σ : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : σ ≤ 2 * strip s L) : σ ≤ a / (2 * s^3) := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have hd : 0 < strip s L := Real.exp_pos _
  rw [le_div_iff₀ (by positivity), ← div_le_one apos]
  calc
    σ * (2 * s^3) / a = σ * (2 * s^3) * (1 / a) := by ring
    _ ≤ 2 * strip s L * (2 * s^3) * (1 / a) := by gcongr
    _ ≤ 2 * strip s L * (2 * R^3) * R := by gcongr
    _ = strip s L * (4 * R^4) := by ring
    _ ≤ strip s L * (1000 * R^4) := by gcongr; norm_num
    _ ≤ strip s L * overhead s L :=
        mul_le_mul_of_nonneg_left H.overhead_large hd.le
    _ ≤ 1 := H.strip_suppresses
private lemma offsets {X σ : ℝ} (hX : L ≤ X) (hσ : strip s X ≤ σ) :
    12 * s^2 / σ^2 ≤ exp (X/4) := by
  have hs := H.s_pos
  have hd : 0 < strip s X := Real.exp_pos _
  calc
    12 * s^2 / σ^2 ≤ 1000 * s^2 / strip s X ^ 2 := by gcongr; norm_num
    _ ≤ overhead s L / strip s X ^ 2 := by
        gcongr
        exact H.overhead_bound (by decide)
    _ ≤ exp (X/4) := by
        rw [overhead, strip, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
        push_cast
        field_simp
        nlinarith [H.s_one, H.L_pos.trans_le hX]
private lemma leakage_es {a X σ N : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : strip s X ≤ σ) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ overhead s L ^ 2 * σ := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have dpos : 0 < strip s X := Real.exp_pos _
  have spos := dpos.trans_le hσ
  have fpos : 0 < fee s a X σ := by unfold fee; positivity
  have opos : 0 < overhead s L := Real.exp_pos _
  have he : 3 + 10 * R^4 ≤ overhead s L := by
    refine le_trans ?_ H.overhead_large
    linarith [one_le_pow₀ H.R_one (n := 4)]
  calc
    _ ≤ overhead s L * fee s a X σ + overhead s L * strip s X :=
      add_le_add (mul_le_mul_of_nonneg_right (hcap.trans H.word_bound) fpos.le)
        (le_mul_of_one_le_left dpos.le H.overhead_one)
    _ = overhead s L * (3 * strip s X + 10 * s^3 * σ * (1 / a)) := by
        unfold fee
        ring
    _ ≤ overhead s L * (3 * σ + 10 * R^3 * σ * R) := by gcongr
    _ = overhead s L * (3 + 10 * R^4) * σ := by ring
    _ ≤ overhead s L * overhead s L * σ := by gcongr
    _ = overhead s L ^ 2 * σ := by rw [sq]
private lemma charge_le {X σ q m ν : ℝ}
    (hX : L ≤ X) (hσ : strip s X ≤ σ) (hq : 0 ≤ q) (hm : 0 ≤ m) (hν : 0 ≤ ν)
    (hnodes : m ≤ 12 * s^2 / σ^2) (hsamples : ν ≤ σ * q) :
    charge X m ν ≤ overhead s L * q * (X / σ) := by
  have hx := H.L_min.trans hX
  have xpos := zero_lt_two.trans_le hx
  have hm' : m ≤ exp (2*X) := by
    refine (hnodes.trans (H.offsets hX hσ)).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hlog : log (2 + m + exp (2 * X)) ≤ 3 * X := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ 3 * exp (2 * X) := by linarith [Real.add_one_le_exp (2*X)]
      _ ≤ exp X * exp (2 * X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
      _ = exp (3 * X) := by rw [← Real.exp_add]; ring_nf
  have spos : 0 < σ := (show 0 < strip s X from Real.exp_pos _).trans_le hσ
  have bound : 360 * s^2 ≤ overhead s L :=
    (mul_le_mul_of_nonneg_right (by norm_num : (360:ℝ) ≤ 1000) (sq_nonneg _)).trans
      (H.overhead_bound (by decide))
  calc
    charge X m ν ≤ 10 * m * ν * (3 * X) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 10 * (12 * s^2 / σ^2) * (σ * q) * (3 * X) := by gcongr
    _ = 360 * s^2 * q * (X / σ) := by field_simp; ring
    _ ≤ overhead s L * q * (X / σ) := by gcongr
private lemma funded {a X Y w : ℝ}
    (apos : 0 < a) (ha : 1 / a ≤ R)
    (hX : L ≤ X) (hY : X ≤ Y) (hw : w = sqrt (X / Y)) :
    Funded s a X (strip s X + strip s L * w)
      (overhead s L ^ 2 * (Y / strip s L) * w)
      (overhead s L ^ 2 * (strip s X + strip s L * w)) := by
  let σ := strip s X + strip s L * w
  have xs := H.L_pos.trans_le hX
  have ys := xs.trans_le hY
  have ds : 0 < strip s L := Real.exp_pos _
  have dx : 0 < strip s X := Real.exp_pos _
  have wp : 0 < w := hw.symm ▸ Real.sqrt_pos.2 (by positivity)
  have wu : w ≤ 1 := by rw [hw, Real.sqrt_le_one]; exact (div_le_one ys).mpr hY
  have hs := H.s_pos
  have hσ : strip s X ≤ σ := le_add_of_nonneg_right (by positivity)
  have sp := dx.trans_le hσ
  have σu : σ ≤ 2 * strip s L := by
    rw [two_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right ds.le wu)
    unfold strip
    gcongr
  refine ⟨?_, sp, H.sigma_small apos ha σu, ?_, H.offsets hX hσ, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hs.le H.bound 4).trans
      ((pow_le_pow_right₀ H.R_one (show 4 ≤ 8 by decide)).trans (H.initial.trans hX))
  · have ov : 2 ≤ overhead s L := by
      have := H.overhead_bound (show 0 ≤ 4 by decide)
      norm_num at this
      linarith
    refine σu.trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ov ds.le).trans H.strip_suppresses
  · intro N q m ν hN hcap hq hm hν hnodes hsamples
    have rat : X / σ ≤ Y / strip s L * w := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ sp ds]
      have ws : w^2 = X / Y := hw.symm ▸ Real.sq_sqrt (by positivity)
      have eq : Y * w^2 = X := by rw [ws]; field_simp
      calc
        X * strip s L = Y * w * (strip s L * w) := by linear_combination -strip s L * eq
        _ ≤ Y * w * σ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dx.le) (by positivity)
    have op : 0 < overhead s L := Real.exp_pos _
    have cap := hcap.trans H.word_bound
    calc
      _ ≤ N * (overhead s L * q * (X / σ)) :=
        mul_le_mul_of_nonneg_left (H.charge_le hX hσ hq hm hν hnodes hsamples) hN
      _ ≤ overhead s L * (overhead s L * q * (Y / strip s L * w)) := by gcongr
      _ = _ := by ring
  · intro N _ hcap
    exact H.leakage_es apos ha hσ hcap
private lemma level_mono : Monotone (level s L) := by
  have hs := H.s_pos
  intro i j hij
  unfold level
  apply mul_le_mul_of_nonneg_right _ H.L_pos.le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hij
private lemma le_level (i : ℕ) : L ≤ level s L i := by
  have := H.level_mono (Nat.zero_le i)
  simpa only [level, pow_zero, one_mul] using this
private lemma strip_step (i : ℕ) :
    2 * strip s (level s L (i+1)) ≤ strip s (level s L i) := by
  have hs := H.s_pos
  have h : 128 * s^2 ≤ level s L i := by
    refine (le_trans ?_ (H.base_bound (show 2 ≤ 4 by decide))).trans ?_
    · gcongr; norm_num
    · exact (div_le_self H.L_pos.le
        (one_le_mul_of_one_le_of_one_le (by norm_num) H.s_one)).trans (H.le_level i)
  rw [level_succ]
  calc
    _ ≤ exp 1 * strip s ((1 + 1 / (8*s)) * level s L i) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [strip, strip, ← Real.exp_add, Real.exp_le_exp]
      field_simp
      linarith
private lemma sum_strip (j : ℕ) :
    (∑ i ∈ Finset.range j, strip s (level s L i)) ≤ 2 * strip s L := by
  let f (i : ℕ) := 2 * strip s (level s L i)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f i - f (i+1)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold f
      linarith [H.strip_step i]
    _ = f 0 - f j := Finset.sum_range_sub' f j
    _ ≤ _ := by
      unfold f
      rw [show level s L 0 = L from by simp [level]]
      exact sub_le_self _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)
private lemma sqrt_step (Y : ℝ) (i : ℕ) :
    sqrt (level s L i / Y) ≤
      32*s * sqrt (level s L (i+1) / Y) - 32*s * sqrt (level s L i / Y) := by
  have hs := H.s_pos
  have a : 1 + 1 / (32*s) ≤ sqrt (1 + 1 / (8*s)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    field_simp
    linarith [H.s_one]
  have b : 1 ≤ 32*s * sqrt (1 + 1 / (8*s)) - 32*s := by
    rw [← le_sub_iff_add_le'] at a
    rw [div_le_iff₀ (by positivity)] at a
    linarith
  rw [level_succ, mul_div_assoc, Real.sqrt_mul (by positivity)]
  rw [← mul_assoc, ← sub_mul]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) b
private lemma sum_sqrt (j : ℕ) :
    (∑ i ∈ Finset.range j, sqrt (level s L i / level s L j)) ≤ 32*s := by
  have hs := H.s_pos
  let f (i : ℕ) := 32*s * sqrt (level s L i / level s L j)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f (i+1) - f i) :=
      Finset.sum_le_sum (fun i _ => H.sqrt_step _ i)
    _ = f j - f 0 := Finset.sum_range_sub f j
    _ ≤ 32*s := by
      unfold f
      rw [div_self (H.L_pos.trans_le (H.le_level j)).ne', Real.sqrt_one, mul_one]
      exact sub_le_self _ (by positivity)
private lemma schedule {a : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R) (j : ℕ) :
    ScheduledWithLowerBound s a L j := by
  let Y := level s L j
  let w (i : ℕ) := sqrt (level s L i / Y)
  let σ (i : ℕ) := strip s (level s L i) + strip s L * w i
  have yp : 0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp : 0 < strip s L := Real.exp_pos _
  have wo : (∑ i ∈ Finset.range j, w i) + 2 ≤ overhead s L := by
    refine le_trans ?_ (H.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have hw : (∑ i ∈ Finset.range j, w i) ≤ 32*s := H.sum_sqrt j
    linarith [H.s_one]
  refine ⟨σ, fun i => overhead s L ^ 2 * (Y / strip s L) * w i,
    fun i => overhead s L ^ 2 * σ i, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_add_of_nonneg_left (Real.exp_pos _).le
  · intro i hi
    exact H.funded apos ha (H.le_level i) (H.level_mono hi.le) rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ overhead s L ^ 2 * (Y / strip s L) * overhead s L := by
        gcongr; linarith
      _ = Y * (overhead s L ^ 3 / strip s L) := by ring
      _ ≤ Y * exp L := mul_le_mul_of_nonneg_left H.charge_budget yp.le
  · rw [← Finset.mul_sum]
    have hσ : (∑ i ∈ Finset.range j, σ i) ≤ overhead s L * strip s L := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * strip s L + strip s L * ∑ i ∈ Finset.range j, w i := by
          gcongr
          exact H.sum_strip j
        _ = ((∑ i ∈ Finset.range j, w i) + 2) * strip s L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right wo dp.le
    refine le_trans ?_ H.leak_budget
    rw [pow_succ _ 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ (sq_nonneg _)
end Large
theorem scheduled_with_lower_bound {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    ScheduledWithLowerBound s a L j :=
  Large.schedule ⟨hs, hsR, hL⟩ apos ha j
theorem scheduled {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    Scheduled s a L j := by
  obtain ⟨σ, h, ℓ, _, budgets⟩ := scheduled_with_lower_bound hs apos hsR ha hL j
  exact ⟨σ, h, ℓ, budgets⟩
end OAI.NumberTheory.ABC.Transport.Expansion
end

-- === MOD: OAI.NumberTheory.ABC.Transport.ExpansionPath ===
section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Decoder Filter
open Real (exp log)
section Word
variable {C : Type} [AddCommMonoid C] [Preorder C]
private lemma batch_right {H : Type} [Group H] {R : Routing H C}
    {A B : Type} [Fintype A] [Fintype B]
    {x y : A × B → H} {h : C} {ℓ : ℝ}
    (hb : ∀ b, R.ride (fun a => x (a,b)) (fun a => y (a,b)) h ℓ) :
    R.ride x y h ℓ := by
  have r : R.ride (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    R.batch hb
  exact R.reindex r (Equiv.prodComm A B) (Equiv.prodComm A B)
variable (boxes : BoxTheorems)
variable {s : ℕ} {R : Routing (G s ℤ) C}
variable {J : Type} [Fintype J]
public structure Lines (R : Routing (G s ℤ) C) (node : J → ℤ) (X : ℝ)
    (h : C) (ℓ : ℝ) : Prop where
  small (j : J) : |(node j : ℝ)| ≤ exp (X/4)
  ride (i : Fin s) (x : G s ℤ) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X)) :
    R.ride (fun j => x * simple i (node j))
      (fun j => x * simple i t * simple i (node j)) h ℓ
variable {node : J → ℤ} {X : ℝ} {h : C} {ℓ : ℝ}
private lemma letter
    (lines : Lines R node X h ℓ)
    (i : Fin s) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X))
    (x y : Box s X → G s ℤ)
    (hxy : ∀ g, y g = x g * simple i t)
    (hx : ∀ j, Match x (fun g => x g * simple i (node j)) (strip s X))
    (hy : ∀ j, Match y (fun g => y g * simple i (node j)) (strip s X)) :
    R.ride (fun gj : Box s X × J => x gj.1) (fun gj => y gj.1)
      h (strip s X + ℓ + strip s X) := by
  let withOffset (z : Box s X → G s ℤ) (gj : Box s X × J) :=
    z gj.1 * simple i (node gj.2)
  have into : R.ride (fun gj => x gj.1) (withOffset x) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hx j))
  have along : R.ride (withOffset x) (withOffset y) h ℓ := by
    apply R.batch
    intro g
    change R.ride (fun j => x g * simple i (node j)) (fun j => y g * simple i (node j)) h ℓ
    rw [hxy]
    exact lines.ride i (x g) t ht
  have out : R.ride (withOffset y) (fun gj => y gj.1) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hy j).symm)
  simpa only [zero_add, add_zero] using R.trans (R.trans into along) out
include boxes
variable {Y : ℝ}
private lemma word (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ)
    (u : Box s Y) :
    R.ride (fun gj : Box s X × J => gj.1.val)
      (fun gj => gj.1.val * u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X)) := by
  obtain ⟨F, h0, hend, steps, stable⟩ := boxes.exists_word hs hX hY u
  rw [← hend]
  generalize wordLength s = k
  induction k with
  | zero =>
    simp only [h0, mul_one, Nat.cast_zero, zero_mul, zero_smul]
    exact R.refl _
  | succ k ih =>
    obtain ⟨i, t, ht, step⟩ := steps k
    simp only [Nat.cast_succ, add_mul, one_mul, succ_nsmul]
    refine R.trans ih ?_
    exact letter lines i t ht
      (fun g => g.val * F k) (fun g => g.val * F (k+1))
      (fun g => by rw [step, mul_assoc])
      (fun j => stable k i _ (lines.small j))
      (fun j => stable (k+1) i _ (lines.small j))
lemma word_shuttle [Nonempty J] (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ) :
    Routing.Shuttle R (fun g : Box s X => g.val) (fun u : Box s Y => u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X) + strip s X)
      (Fintype.card (Box s Y × Box s X × J)) := by
  let start (ugj : Box s Y × Box s X × J) := ugj.2.1.val
  let mid (ugj : Box s Y × Box s X × J) := ugj.2.1.val * ugj.1.val
  let stop (ugj : Box s Y × Box s X × J) := ugj.1.val
  have follow : R.ride start mid
      (wordLength s • h) (wordLength s * (strip s X + ℓ + strip s X)) :=
    R.batch (word boxes hs hX hY lines)
  have matchEnd : R.ride mid stop 0 (strip s X) :=
    batch_right (fun gj => R.of_match (boxes.match_mul hs hX hY gj.1))
  apply Routing.Shuttle.of_ride
    (f := Prod.fst ∘ Prod.snd) (g := Prod.fst)
    (EvenFibers.comp EvenFibers.fst EvenFibers.snd) EvenFibers.fst
  simpa only [add_zero] using! R.trans follow matchEnd
end Word
section Path
variable (boxes : BoxTheorems) (lines : Hermite.Spec)
variable {s : ℕ} (hs : 1000 ≤ s) {a : ℝ} (apos : 0 < a) (amax : a ≤ 1 / 4)
include boxes lines hs apos amax
private lemma step {X Y σ h ℓ : ℝ}
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X)
    (budget : Funded s a X σ h ℓ) :
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ D : ℕ, D ≤ q^2 ∧
        Shuttle P (fun g : Box s X => g.val) (fun u : Box s Y => u.val)
          (q * h) ℓ D := by
  have room : ∀ᶠ q : ℕ in atTop,
      (Fintype.card (Box s Y) : ℝ) * (Fintype.card (Box s X) * exp (X/4)) ≤ q :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [lines (by omega : 2 ≤ s) apos amax budget.pos budget.small, room]
    with q hermite hq
  intro P hP
  obtain ⟨m, ν, mp, νp, nodes, samples, moves⟩ := hermite P hP
  have : Nonempty (Fin m) := ⟨⟨0, mp⟩⟩
  have : Nonempty (Fin ν) := ⟨⟨0, νp⟩⟩
  have mb := nodes.trans budget.offsets
  have hlines : Lines (Routing.plain P) (fun j : Fin m × Fin ν => (j.1.val : ℤ))
      X (charge X m ν) (10 * (s : ℝ)^3 * σ / a) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (Nat.cast_le.mpr j.1.isLt.le) mb
    · intro i x t ht
      have r := moves i x t
      simp only [simple_add, ← mul_assoc] at r
      refine Ride.mono r ?_ le_rfl
      unfold charge
      gcongr
  have ride := word_shuttle boxes hs budget.scale hY hlines
  refine ⟨_, ?_, Shuttle.mono ride.toShuttle ?_ ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have νb : (ν : ℝ) ≤ q :=
      samples.trans (mul_le_of_le_one_left (by positivity) budget.tiny)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ Fintype.card (Box s Y) * (Fintype.card (Box s X) * (exp (X/4) * q)) := by
        gcongr
      _ ≤ (q : ℝ)^2 := by
        rw [← mul_assoc (Fintype.card (Box s X) : ℝ), ← mul_assoc, sq]
        gcongr
  · rw [nsmul_eq_mul]
    exact budget.height (by positivity) (boxes.wordLength_le hs)
      (by positivity) (by positivity) (by positivity) nodes samples
  · exact budget.leakage (by positivity) (boxes.wordLength_le hs)
private lemma path {L : ℝ} {σ h ℓ : ℕ → ℝ} (j : ℕ)
    (budget : ∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) :
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ D : ℕ, D ≤ q^(1+2*j) ∧
        Shuttle P (fun g : Box s L => g.val) (fun u : Box s (level s L j) => u.val)
          (q * ∑ i ∈ Finset.range j, h i) (∑ i ∈ Finset.range j, ℓ i) D := by
  induction j with
  | zero =>
    rw [show level (s : ℝ) L 0 = L from by simp [level]]
    simp only [Nat.add_zero, pow_one, Finset.range_zero, Finset.sum_empty, mul_zero]
    filter_upwards [eventually_ge_atTop (Fintype.card (Box s L))] with q hq
    exact fun P _ => ⟨_, hq, Shuttle.refl _ _⟩
  | succ j ih =>
    have last := step boxes lines hs apos amax (level_succ (s : ℝ) L j)
      (budget j (Nat.lt_succ_self _))
    filter_upwards [ih (fun i hi => budget i (Nat.lt_succ_of_lt hi)), last] with q pre post
    intro P hP
    obtain ⟨_, size₁, ride₁⟩ := pre P hP
    obtain ⟨_, size₂, ride₂⟩ := post P hP
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add (q : ℝ)]
    refine ⟨_, ?_, Shuttle.trans ride₁ ride₂⟩
    rw [Nat.mul_succ, ← add_assoc, pow_add]
    exact Nat.mul_le_mul size₁ size₂
end Path
theorem of_geometry_hermite (boxes : BoxTheorems) (lines : Hermite.Spec) :
    Spec := by
  intro s a R L hs apos amax hsR ha hL j L' hL'
  change L' = level s L j at hL'
  subst L'
  have hs' : (10:ℝ)^6 ≤ s := by exact_mod_cast hs
  obtain ⟨σ, h, ℓ, pointwise, height, leak⟩ := scheduled hs' apos hsR ha hL j
  refine ⟨1 + 2*j, ?_⟩
  filter_upwards [path boxes lines (by omega) apos amax j pointwise] with q path_q
  intro P hP
  obtain ⟨_, size, ride⟩ := path_q P hP
  refine ⟨_, size, Shuttle.mono ride ?_ leak⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left height (by positivity)
end OAI.NumberTheory.ABC.Transport.Expansion
end

-- === MOD: OAI.NumberTheory.ABC.Transport.BoxWord ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux
open scoped Pointwise
open Decoder OAI.LinearAlgebra
variable {s : ℕ}
section
variable {R : Type*} [CommRing R]
theorem elem_commutator (r : Root s) (k : r.Mid) (x y : R) :
    (r.left k).elem x * (r.right k).elem y *
      ((r.left k).elem x)⁻¹ * ((r.right k).elem y)⁻¹ =
    r.elem (x * y) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Unitriangular.toMatrix_injective
  simp only [Unitriangular.toMatrix_mul, Root.mat_elem, Matrix.transvection,
    Root.left_i, Root.left_j,
    Root.right_i, Root.right_j, mul_add, mul_one, add_mul, one_mul,
    Matrix.single_mul_single_same, ne_eq, k.property.2.ne', not_false_eq_true,
    Matrix.single_mul_single_of_ne, add_zero, r.lt.ne']
  ac_rfl
theorem mem_pow_card_root (S : Set (G s R)) (g : G s R)
    (h : ∀ r : Root s, r.elem (Decoder.entry g r) ∈ S) :
    g ∈ S ^ Fintype.card (Root s) := by
  let part (t : Finset (Root s)) : G s R :=
    G.ofEntry fun r => if r ∈ t then Decoder.entry g r else 0
  suffices hall : ∀ t, part t ∈ S ^ t.card by
    simpa [part] using hall Finset.univ
  intro t
  induction t using Finset.induction_on_max_value Root.i with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Set.mem_one]
    apply entry_ext
    intro r
    simp [part]
  | insert r t hr hmax ih =>
    rw [Finset.card_insert_of_notMem hr, pow_succ']
    refine ⟨_, h r, _, ih, entry_ext ?_⟩
    intro q
    rw [entry_mul, Finset.sum_eq_zero, add_zero]
    · by_cases he : r = q
      · subst q; simp [part, Root.entry_elem, hr]
      · simp [part, Root.entry_elem, he, Ne.symm he]
    · intro k _
      rw [Root.entry_elem]
      split
      · subst r
        have hn : q.right k ∉ t := fun ht => k.property.1.not_ge (hmax _ ht)
        simp [part, hn]
      · exact zero_mul _
end
private theorem simple_of_step_one (r : Root s) (h : r.step = 1) :
    ∃ i, r = Root.simple i := by
  unfold Root.step at h
  refine ⟨⟨r.i.val, by omega⟩, Root.ext (Fin.ext rfl) (Fin.ext ?_)⟩
  change _ = r.i.val + 1
  omega
private theorem split_right (r : Root s) (h : 1 < r.step) :
    ∃ k : r.Mid, (r.right k).step = 1 := by
  unfold Root.step at h
  refine ⟨⟨⟨r.j.val - 1, by omega⟩, ?_, ?_⟩, ?_⟩
  · change r.i.val < r.j.val - 1
    omega
  · change r.j.val - 1 < r.j.val
    omega
  · change r.j.val - (r.j.val - 1) = 1
    omega
public def letters (s M : ℕ) : Set (G s ℤ) :=
  {z | ∃ (i : Fin s) (t : ℤ), t.natAbs ≤ M ∧ z = simple i t}
theorem one_letters (s M : ℕ) [NeZero s] : 1 ∈ letters s M :=
  ⟨0, 0, Nat.zero_le _, (simple_zero _).symm⟩
theorem inv_letters_pow {M n : ℕ} {z : G s ℤ} (h : z ∈ letters s M ^ n) :
    z⁻¹ ∈ letters s M ^ n := by
  have hs : (letters s M)⁻¹ ⊆ letters s M := by
    rintro x ⟨i, t, ht, hz⟩
    exact ⟨i, -t, by simpa using ht, by rw [simple_neg, ← hz, inv_inv]⟩
  refine Set.pow_subset_pow_left hs ?_
  simpa only [inv_pow, Set.inv_mem_inv] using h
private theorem comm_cost (r : Root s) (k : r.Mid) {M m : ℕ} {x y : ℤ}
    (hx : (r.left k).elem x ∈ letters s M ^ m)
    (hy : (r.right k).elem y ∈ letters s M ^ m) :
    r.elem (x * y) ∈ letters s M ^ (4 * m) := by
  rw [← elem_commutator r k, show 4 * m = m + m + m + m by omega,
    pow_add, pow_add, pow_add]
  exact Set.mul_mem_mul
    (Set.mul_mem_mul (Set.mul_mem_mul hx hy) (inv_letters_pow hx)) (inv_letters_pow hy)
theorem elem_cost [NeZero s] {M : ℕ} (hM : 0 < M)
    (w : ℕ) (r : Root s) (hw : r.step ≤ w) (n : ℕ) (hn : n ≤ M ^ r.step) :
    r.elem (n : ℤ) ∈ letters s M ^ (8 ^ w : ℕ) := by
  induction w generalizing r n with
  | zero => have := r.step_pos; omega
  | succ w ih =>
    rcases (Nat.succ_le_of_lt r.step_pos).eq_or_lt with he | he
    · obtain ⟨i, rfl⟩ := simple_of_step_one r he.symm
      apply Set.subset_pow (one_letters ..) (pow_ne_zero _ (by decide))
      exact ⟨i, n, by simpa using hn, rfl⟩
    obtain ⟨k, hright⟩ := split_right r he
    have hpair (x y : ℕ) (hx : x ≤ M ^ (r.left k).step) (hy : y ≤ M) :
        r.elem ((x * y : ℕ) : ℤ) ∈ letters s M ^ (4 * 8 ^ w : ℕ) := by
      rw [Nat.cast_mul]
      exact comm_cost r k
        (ih _ (by have := r.step_left_lt k; omega) _ hx)
        (ih _ (by omega) _ (by simpa only [hright, pow_one] using hy))
    have hq : n / M ≤ M ^ (r.left k).step := Nat.div_le_of_le_mul (by
      rw [← pow_succ', ← hright, r.step_add]
      exact hn)
    rw [show n = n / M * M + 1 * (n % M) by rw [one_mul, Nat.div_add_mod'],
      Nat.cast_add, Root.elem_add,
      show (8 : ℕ) ^ (w + 1) = 4 * 8 ^ w + 4 * 8 ^ w by rw [pow_succ]; omega,
      pow_add]
    exact Set.mul_mem_mul (hpair _ _ hq le_rfl)
      (hpair 1 _ (Nat.one_le_pow _ _ hM) (Nat.mod_lt _ hM).le)
theorem prefixes {α : Type*} [Monoid α] (S : Set α) (hone : 1 ∈ S)
    {x : α} {n : ℕ} (h : x ∈ S ^ n) :
    ∃ F : ℕ → α, F 0 = 1 ∧ F n = x ∧
      (∀ k, F k ∈ S ^ n) ∧ ∀ k, ∃ z ∈ S, F (k + 1) = F k * z := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Set.mem_one] at h
    refine ⟨fun _ => 1, rfl, h.symm, fun _ => Set.one_mem_pow hone, fun _ => ?_⟩
    exact ⟨1, hone, (one_mul _).symm⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨F, h0, hn, he, hs⟩ := ih hb
    let F' : ℕ → α
      | 0 => 1
      | k + 1 => a * F k
    refine ⟨F', rfl, congrArg (a * ·) hn, ?_, ?_⟩
    · rintro (_ | k)
      · exact Set.one_mem_pow hone
      rw [pow_succ']
      exact Set.mul_mem_mul ha (he k)
    · rintro (_ | k)
      · exact ⟨a, ha, by simp [F', h0]⟩
      obtain ⟨z, hz, hF⟩ := hs k
      exact ⟨z, hz, by simp [F', hF, mul_assoc]⟩
end OAI.NumberTheory.ABC.Transport.BoxAux
end

-- === MOD: OAI.NumberTheory.ABC.Transport.BoxMain ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
open scoped Pointwise
open Real Decoder BoxAux
variable {s : ℕ} {L d : ℝ}
private theorem length_bound (hs : (1000 : ℝ) ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2) := by
  simpa [wordLength] using budget_length hs
private theorem mask_cost [NeZero s] (u : Box s L) :
    u.val ∈ letters s ⌈exp L⌉₊ ^ wordLength s := by
  have hm : 0 < ⌈exp L⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  unfold wordLength
  rw [mul_comm, pow_mul]
  apply Set.pow_subset_pow_right (Set.one_mem_pow (one_letters ..)) (Box.root_card_aux s)
  apply mem_pow_card_root
  intro r
  rw [Box.entry_val]
  apply elem_cost hm s r r.step_le
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
  apply (u.coord_lt r).le.trans
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _
private theorem bound_elem (hL : 0 ≤ L) {t : ℤ} {E : ℝ}
    (h : |(t : ℝ)| ≤ exp (E + L)) (r : Root s) :
    Bound (dil L (r.elem t) - 1) E := by
  apply bound_dil_sub
  intro q
  rw [Root.entry_elem]
  split
  · apply h.trans
    have : (1 : ℝ) ≤ q.step := by exact_mod_cast q.step_pos
    gcongr
    exact le_mul_of_one_le_left hL this
  · simp only [Int.cast_zero, abs_zero]
    positivity
private theorem size_letter (sc : Scales s L d) {t : ℤ}
    (h : t.natAbs ≤ ⌈exp (L + d)⌉₊) :
    |(t : ℝ)| ≤ exp (1 + (L + d)) :=
  le_trans (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr h)
    (ceil_exp_le (add_nonneg sc.L_nonneg sc.d_nonneg))
private theorem bound_prefix (sc : Scales s L d) {g : G s ℤ}
    (h : g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s) :
    Bound (dil L g) (L / 4) := by
  apply bound_pow sc _ (length_bound sc.s_ge) h
  rintro _ ⟨i, t, ht, rfl⟩
  apply Bound.of_sub _ (add_nonneg zero_le_one sc.d_nonneg)
  apply bound_elem sc.L_nonneg
  rw [add_assoc, add_comm d]
  exact size_letter sc ht
private theorem node_match (sc : Scales s L d) {g : G s ℤ}
    (h : g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s)
    (i : Fin s) (j : ℤ) (hj : |(j : ℝ)| ≤ exp (L / 4)) :
    Match (fun x : Box s L => x.val * g) (fun x => x.val * g * simple i j)
      (exp (-(d / 2))) := by
  have hb : Bound (dil L (g * simple i j * g⁻¹) - 1) (-d) := by
    apply bound_conj sc _ (bound_prefix sc h)
      (bound_prefix sc (inv_letters_pow h))
    apply bound_elem sc.L_nonneg
    rwa [show -L + L / 4 + L = L / 4 by ring]
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using
    ((Box.match_right sc hb).symm.map (· * g))
private theorem leak_eq : -L / (16 * s) = -(L / (8 * s) / 2) := by
  ring
private theorem step_eq :
    (1 + 1 / (8 * (s : ℝ))) * L = L + L / (8 * s) := by ring
theorem boxTheorems : BoxTheorems where
  wordLength_le hs := length_bound (by exact_mod_cast hs)
  log_card hs hL := Box.card_bound (Scales.of_ge hs hL)
  match_central hs hL y hy := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Match.symm
    apply Box.match_left sc
    apply bound_elem sc.L_nonneg
    exact hy.trans (exp_le_exp.mpr (by linarith only [sc.large_gap, sc.d_nonneg]))
  match_mul {s L L'} hs hL hL' g := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Box.match_left sc
    rw [hL', step_eq]
    simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using
      g.bound_box_sub (le_add_of_nonneg_right sc.d_nonneg)
  exists_word {s L L'} hs hL hL' u := by
    have : NeZero s := ⟨by omega⟩
    have sc := Scales.of_ge hs hL
    rw [step_eq] at hL'
    subst L'
    obtain ⟨F, h0, hend, hmem, hstep⟩ :=
      prefixes _ (one_letters ..) (mask_cost u)
    refine ⟨F, h0, hend, ?_, ?_⟩
    · intro k
      obtain ⟨_, ⟨i, t, ht, rfl⟩, he⟩ := hstep k
      exact ⟨i, t, (size_letter sc ht).trans (exp_le_exp.mpr sc.gap_size), he⟩
    · intro k i j hj
      rw [leak_eq]
      exact node_match sc (hmem k) i j hj
end OAI.NumberTheory.ABC.Transport
end

-- === MOD: OAI.NumberTheory.Transcendence.Hermite ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Hermite
open Polynomial
variable {K ι : Type*} [Field K] [Fintype ι]
theorem sum_multiplicity_le (p : K[X]) {x : ι → K} (hx : Function.Injective x) :
    ∑ i, p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset, p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _
variable {x : ι → K} {m : ι → ℕ}
theorem zero_of_high_multiplicity [CharZero K] (hx : Function.Injective x)
    (p : K[X]) (hd : p.degree < ↑(∑ i, m i : ℕ))
    (h : ∀ i n, n < m i → (derivative^[n] p).eval (x i) = 0) :
    p = 0 := by
  by_contra hp
  rw [degree_eq_natDegree hp, Nat.cast_lt] at hd
  refine (lt_of_le_of_lt (sum_multiplicity_le p hx) hd).not_ge
    (Finset.sum_le_sum fun i _ => ?_)
  by_contra! hi
  exact (lt_rootMultiplicity_of_isRoot_iterate_derivative hp
    (fun n hn => h i n (hn.trans_lt hi))).false
variable (x m) (N : ℕ)
public def jets : (Fin N → K) →ₗ[K] (i : ι) → Fin (m i) → K where
  toFun a i n := ∑ r : Fin N, a r *
    (r.val.descFactorial n.val * x i ^ (r.val - n.val))
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum]
variable {x m N} [CharZero K]
theorem jets_injective (hx : Function.Injective x) (hm : N ≤ ∑ i, m i) :
    Function.Injective (jets x m N) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h : ∑ r : Fin N, C (a r) * X ^ r.val = 0 := by
    refine zero_of_high_multiplicity (m := m) hx _ ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro n hn
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [coeff_C_mul, coeff_X_pow, if_neg (r.isLt.trans_le (hm.trans hn)).ne', mul_zero]
    · intro i n hn
      simp only [iterate_derivative_sum, iterate_derivative_C_mul,
        iterate_derivative_X_pow_eq_C_mul, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact congrFun (congrFun ha i) ⟨n, hn⟩
  funext r
  have := congrArg (fun p => coeff p r.val) h
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_injective.eq_iff] using this
theorem jets_bijective (hx : Function.Injective x) (hm : N = ∑ i, m i) :
    Function.Bijective (jets x m N) := by
  have h := jets_injective hx hm.le
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, hm])).mp h⟩
end OAI.NumberTheory.Transcendence.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.HermiteMatrix ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
public abbrev Slot (m ν : ℕ) := Fin m × Fin ν
variable {R : Type*} [CommRing R] {m ν : ℕ}
public def sample (x : R) : R[X] →ₗ[R] (Slot m ν → R) :=
  LinearMap.pi fun j => (lcoeff R j.2.val).comp (taylor (x + j.1.val))
public def fundamental (R : Type*) [CommRing R] (j : Slot m ν) : R[X] :=
  (X - C (j.1.val : R)) ^ j.2.val *
    ∏ k ∈ Finset.univ.erase j.1, (X - C (k.val : R)) ^ ν
public def matrix (x : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => sample x (fundamental R j) i
lemma sample_apply (x : R) (f : R[X]) (j : Slot m ν) :
    sample x f j = (taylor (x + j.1.val) f).coeff j.2.val := rfl
variable {K : Type*} [Field K]
lemma zero_of_sample_zero
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (x : K) (f : K[X]) (hd : f.degree < (↑(m * ν) : WithBot ℕ))
    (hf : sample (m := m) (ν := ν) x f = 0) :
    f = 0 := by
  by_contra hn
  rw [degree_eq_natDegree hn, Nat.cast_lt] at hd
  have hinj' : Function.Injective (fun j : Fin m => x + (j.val : K)) :=
    fun _ _ e => hinj (add_left_cancel e)
  have ha := OAI.NumberTheory.Transcendence.Hermite.sum_multiplicity_le f hinj'
  refine (ha.trans_lt hd).not_ge ?_
  calc
    m * ν = ∑ _j : Fin m, ν := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      by_contra! hc
      have hz := congrFun hf (j, ⟨_, hc⟩)
      exact hn ((taylor_eq_zero _ _).mp (trailingCoeff_eq_zero.mp hz))
lemma matrix_map {S : Type*} [CommRing S] (x : R) (φ : R →+* S) :
    (matrix (m := m) (ν := ν) x).map φ = matrix (φ x) := by
  ext i j
  simp only [matrix, Matrix.map_apply, Matrix.of_apply, sample_apply, ← coeff_map,
    map_taylor, fundamental, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_prod, map_X, _root_.map_add, map_natCast φ, map_C]
lemma slot_bound (j : Slot m ν) : j.2.val + (m - 1) * ν < m * ν := by
  have hm : 0 < m := j.1.pos
  calc
    _ < ν + (m - 1) * ν := Nat.add_lt_add_right j.2.isLt _
    _ = _ := by rw [← one_add_mul, show 1 + (m - 1) = m by omega]
lemma fundamental_degree (j : Slot m ν) :
    (fundamental R j).degree < ↑(m * ν) := by
  have hx (i h : ℕ) : ((X - C (i : R)) ^ h).natDegree ≤ h :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left h (natDegree_X_sub_C_le (i : R)))
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  refine lt_of_le_of_lt ?_ (slot_bound j)
  exact natDegree_mul_le.trans (Nat.add_le_add (hx ..)
    ((natDegree_prod_le ..).trans <| (Finset.sum_le_sum fun i _ => hx i.val ν).trans (by simp)))
lemma fundamental_off (i j : Slot m ν) (h : i.1 ≠ j.1) :
    sample (0 : R) (fundamental R j) i = 0 := by
  have hi : i.1 ∈ Finset.univ.erase j.1 := by simpa using h
  obtain ⟨g, hg⟩ : (X - C (i.1.val : R)) ^ ν ∣ fundamental R j :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  rw [sample_apply, zero_add, hg, taylor_mul, taylor_pow, map_sub, taylor_X,
    taylor_C, add_sub_cancel_right, coeff_X_pow_mul', if_neg i.2.isLt.not_ge]
lemma independent_triangle {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module K M]
    {v : ι → M} (w : ι → ℕ) (d : ι → M →ₗ[K] K)
    (diag : ∀ i, d i (v i) ≠ 0) (off : ∀ i j, i ≠ j → w i ≤ w j → d i (v j) = 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  induction i using (measure w).wf.induction with
  | h i ih =>
    have hi := congrArg (d i) h
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_] at hi
    · exact (mul_eq_zero.mp hi).resolve_right (diag i)
    · intro j _ hj
      rcases lt_or_ge (w j) (w i) with hj' | hj'
      · rw [ih j hj', zero_mul]
      · rw [off i j (Ne.symm hj) hj', mul_zero]
public def sampleLT (x : R) : degreeLT R (m * ν) →ₗ[R] (Slot m ν → R) :=
  (sample x).comp (degreeLT R (m * ν)).subtype
lemma ker_sampleLT (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (sampleLT (ν := ν) (m := m) x).ker = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun f h =>
    Subtype.ext (zero_of_sample_zero hinj x _ (mem_degreeLT.mp f.2) h)
lemma det_ne_zero (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (matrix (m := m) (ν := ν) x).det ≠ 0 := by
  let v : Slot m ν → degreeLT K (m * ν) :=
    fun j => ⟨fundamental K j, mem_degreeLT.mpr (fundamental_degree j)⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  change LinearIndependent K (sampleLT x ∘ v)
  refine LinearIndependent.map' ?_ _ (ker_sampleLT hinj x)
  refine independent_triangle (fun j => j.2.val)
    (fun j => (LinearMap.proj j).comp (sampleLT 0)) ?_ ?_
  · intro j
    change sample (0 : K) (fundamental K j) j ≠ 0
    rw [sample_apply, zero_add, fundamental, taylor_mul, taylor_pow, map_sub, taylor_X,
      taylor_C, add_sub_cancel_right, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      taylor_coeff_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hi).1.symm))
  · intro i j h hj
    change sample (0 : K) (fundamental K j) i = 0
    by_cases hi : i.1 = j.1
    · rw [sample_apply, zero_add, hi, fundamental, taylor_mul, taylor_pow, map_sub,
        taylor_X, taylor_C, add_sub_cancel_right, coeff_X_pow_mul', if_neg]
      exact fun h' => h (Prod.ext hi (Fin.ext (le_antisymm hj h')))
    exact fundamental_off _ _ hi
lemma det_ne_zero_int (t : ℤ) : (matrix (m := m) (ν := ν) t).det ≠ 0 := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  intro h
  apply det_ne_zero (m := m) (ν := ν)
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) (φ t)
  rw [← matrix_map]
  change (φ.mapMatrix _).det = 0
  rw [← φ.map_det, h, map_zero]
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.HermiteHeight ===
section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
variable {m ν : ℕ}
private def Bound (x : ℝ) (p : ℝ[X]) (B : ℝ) : Prop :=
  ∀ k : ℕ, |(taylor x p).coeff k| ≤ B
private lemma factor {x A B k : ℝ} {p : ℝ[X]} (hp : Bound x p B)
    (h : 1 + |x - k| ≤ A) :
    Bound x ((X - C k) * p) (A * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  intro d
  rw [taylor_mul, map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub,
    add_mul, coeff_add, coeff_C_mul]
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [add_mul, one_mul, abs_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
  cases d with
  | zero => simpa using hB
  | succ d => simpa only [coeff_X_mul] using hp d
private lemma factor_pow {x A k : ℝ} {p : ℝ[X]} {b : ℕ} (hp : Bound x p (A ^ b))
    (h : 1 + |x - k| ≤ A) (r : ℕ) :
    Bound x ((X - C k) ^ r * p) (A ^ (r + b)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, pow_succ']
    exact factor ih h
private lemma fundamental_bound {x A : ℝ} (h : ∀ i : Fin m, 1 + |x - i.val| ≤ A)
    (j : Slot m ν) :
    Bound x (fundamental ℝ j) (A ^ (m * ν)) := by
  have prod (s : Finset (Fin m)) :
      Bound x (∏ i ∈ s, (X - C (i.val : ℝ)) ^ ν) (A ^ (s.card * ν)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero]
      intro d
      rw [taylor_one, coeff_C]
      split <;> simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
      exact factor_pow ih (h i) ν
  intro d
  refine (factor_pow (prod _) (h j.1) j.2.val d).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_right₀ ((le_add_of_nonneg_right (abs_nonneg _)).trans (h j.1))
    (slot_bound j).le
lemma matrix_height (t : ℤ) (i : Slot m ν) :
    ∑ j : Slot m ν, |((matrix t i j : ℤ) : ℝ)| ≤
      Real.exp (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) := by
  let A := 2 + (m : ℝ) + |(t : ℝ)|
  have hA : 2 ≤ A :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  have h (k : Fin m) : 1 + |(t : ℝ) + i.1.val - k.val| ≤ A := by
    have bd (j : Fin m) : (j.val : ℝ) < m := Nat.cast_lt.mpr j.isLt
    dsimp [A]
    rw [← le_sub_iff_add_le', abs_le]
    constructor
    · linarith only [bd k, Nat.cast_nonneg (α := ℝ) i.1.val, neg_le_abs (t : ℝ)]
    · linarith only [bd i.1, Nat.cast_nonneg (α := ℝ) k.val, le_abs_self (t : ℝ)]
  have unit (j : Slot m ν) : |((matrix t i j : ℤ) : ℝ)| ≤ A ^ (m * ν) := by
    change |(matrix t).map (Int.castRingHom ℝ) i j| ≤ _
    rw [matrix_map]
    exact fundamental_bound h j _
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hA _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  refine (mul_le_mul_of_nonneg_right size (pow_nonneg hpos.le _)).trans ?_
  rw [← pow_add, show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log hpos]
  exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hA) (by omega)
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.HermiteLeakage ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
open Module (finrank)
public structure Line (K V B : Type) [Field K] [Fintype V]
    [Fintype B] [DecidableEq B] (ν D : ℕ) (η : ℝ) where
  F : ℤ → Matrix V B K
  π : Matrix B V K
  left_inv (z) : π * F z = 1
  plus : ℤ → Submodule K (V → K)
  sub (z) : LinearMap.range (F z).mulVecLin ≤ plus z
  size (z) : (finrank K (plus z) : ℝ) ≤ (1 + η) * Fintype.card B
  w : B → V → K[X]
  degree (b v) : (w b v).natDegree ≤ D
  constantCoeff (b v) : (w b v).coeff 0 = F 0 v b
  samples (b) (z : ℤ) (h : ℕ) : h < ν →
    (fun v => (taylor (z : K) (w b v)).coeff h) ∈ plus z
namespace Line
variable {K V B : Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D : ℕ} {η : ℝ} (L : Line K V B ν D η)
private lemma col_mem (z : ℤ) (b : B) : (L.F z).col b ∈ L.plus z :=
  L.sub z ⟨_, (L.F z).mulVec_single_one b⟩
private lemma project_col (z : ℤ) (b : B) :
    L.π.mulVecLin ((L.F z).col b) = Pi.single b 1 := by
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, L.left_inv,
    Matrix.one_mulVec]
variable (m : ℕ)
private def stack (t : ℤ) :
    (V → degreeLT K (m * ν)) →ₗ[K] (Slot m ν → V → K) :=
  LinearMap.pi fun i => LinearMap.pi fun v =>
    (LinearMap.proj i).comp ((sampleLT (t : K)).comp (LinearMap.proj v))
omit [Fintype V] in
private lemma stack_apply (t : ℤ) (f : V → degreeLT K (m * ν)) (i : Slot m ν) (v : V) :
    stack m t f i v = sample (t : K) (f v) i := rfl
omit [Fintype V] in
private lemma stack_ker (t : ℤ) (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (stack (ν := ν) (K := K) (V := V) m t).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  funext v
  exact LinearMap.ker_eq_bot'.mp (ker_sampleLT hinj (t : K)) (f v)
    (funext fun i => congrFun (congrFun hf i) v)
private def plusSpace (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  Submodule.pi Set.univ fun i => L.plus (t + i.1.val)
private def transported (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  ((L.plusSpace m 0).comap (stack m 0)).map (stack m t)
private lemma plusSpace_size (t : ℤ) :
    (finrank K (L.plusSpace m t) : ℝ) ≤ ↑(m * ν) * ((1 + η) * Fintype.card B) := by
  let f : (L.plusSpace m t) →ₗ[K] ((i : Slot m ν) → L.plus (t + i.1.val)) :=
    LinearMap.pi fun i =>
      ((LinearMap.proj i).comp (L.plusSpace m t).subtype).codRestrict _ fun x =>
        Submodule.mem_pi.mp x.2 i (Set.mem_univ _)
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  refine (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hi)).trans ?_
  rw [Module.finrank_pi_fintype, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _ => L.size _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Slot]
private lemma transported_size (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    finrank K (L.transported m t) ≤ finrank K (L.plusSpace m 0) := by
  have := Module.Finite.equiv (degreeLTEquiv K (m * ν)).symm
  refine (Submodule.finrank_map_le ..).trans (LinearMap.finrank_le_finrank_of_injective
    (f := (stack m 0).restrict (fun _ h => h)) ?_)
  intro _ _ h
  exact Subtype.ext (LinearMap.ker_eq_bot.mp (stack_ker m 0 hinj) (congrArg Subtype.val h))
private def family (j : Fin (m * ν - D) × B) (v : V) : degreeLT K (m * ν) :=
  ⟨X ^ j.1.val * L.w j.2 v, mem_degreeLT.mpr <|
    degree_le_natDegree.trans_lt <| Nat.cast_lt.mpr <| natDegree_mul_le.trans_lt <| by
      rw [natDegree_X_pow]
      exact (Nat.add_le_add_left (L.degree _ _) _).trans_lt (by have := j.1.isLt; omega)⟩
private lemma family_mem (t : ℤ) (j : Fin (m * ν - D) × B) :
    stack m t (L.family m j) ∈ L.plusSpace m t := by
  refine Submodule.mem_pi.mpr fun i _ => ?_
  let z : ℤ := t + i.1.val
  have eq : stack m t (L.family m j) i =
      ∑ d ∈ Finset.HasAntidiagonal.antidiagonal i.2.val, (taylor (z : K) (X ^ j.1.val)).coeff d.1 •
        (fun v => (taylor (z : K) (L.w j.2 v)).coeff d.2) := by
    funext v
    simp only [stack_apply, sample_apply, family, taylor_mul, coeff_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, z, Int.cast_add, Int.cast_natCast]
  rw [eq]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (L.samples _ _ _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  exact lt_of_le_of_lt ((Nat.le_add_left _ _).trans_eq this) i.2.isLt
private lemma family_independent : LinearIndependent K (L.family m) := by
  let c (h : ℕ) : (V → degreeLT K (m * ν)) →ₗ[K] (V → K) :=
    ((lcoeff K h).comp (degreeLT K _).subtype).compLeft V
  have lead (j : Fin (m * ν - D) × B) : c j.1.val (L.family m j) = (L.F 0).col j.2 := by
    funext v
    change (X ^ _ * L.w _ v).coeff _ = _
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, L.constantCoeff]
    rfl
  refine independent_triangle (fun j => j.1.val)
    (fun j => LinearMap.proj j.2 ∘ₗ L.π.mulVecLin ∘ₗ c j.1.val) ?_ ?_
  · intro j
    change L.π.mulVecLin (c _ _) _ ≠ 0
    rw [lead, L.project_col, Pi.single_eq_same]
    exact one_ne_zero
  · intro i j hij h
    change L.π.mulVecLin (c _ _) _ = 0
    rcases h.eq_or_lt with h | h
    · rw [h, lead, L.project_col, Pi.single_eq_of_ne]
      exact fun e => hij (Prod.ext (Fin.ext h) e)
    · have hz : c i.1.val (L.family m j) = 0 := by
        funext v
        exact (coeff_X_pow_mul' _ _ _).trans (if_neg h.not_ge)
      rw [hz, map_zero, Pi.zero_apply]
private lemma intersection_lower (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (m * ν - D) * Fintype.card B ≤ finrank K ↥(L.transported m t ⊓ L.plusSpace m t) := by
  have h := (L.family_independent m).map' (stack m t) (stack_ker m t hinj)
  have eq := finrank_span_eq_card h
  rw [Fintype.card_prod, Fintype.card_fin] at eq
  rw [← eq]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨_, L.family_mem m 0 j, rfl⟩, L.family_mem m t j⟩
private def joint (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  L.transported m t ⊔ L.plusSpace m t
private def project : (Slot m ν → V → K) →ₗ[K] (Slot m ν → B → K) :=
  L.π.mulVecLin.compLeft _
private lemma project_joint (t : ℤ) : (L.joint m t).map (L.project m) = ⊤ := by
  apply top_unique
  intro y _
  refine ⟨(fun i => (L.F (t + i.1.val)).mulVec (y i)),
    Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ => L.sub _ ⟨_, rfl⟩), ?_⟩
  funext i
  change L.π.mulVec ((L.F _).mulVec (y i)) = y i
  rw [Matrix.mulVec_mulVec, L.left_inv, Matrix.one_mulVec]
private lemma in_transported (t : ℤ) (j : Slot m ν) (b : B) :
    (fun i => matrix (t : K) i j • (L.F j.1.val).col b) ∈ L.transported m t := by
  let f : V → degreeLT K (m * ν) := fun v =>
    ⟨(L.F j.1.val) v b • fundamental K j,
      (degreeLT K _).smul_mem _ (mem_degreeLT.mpr (fundamental_degree _))⟩
  have entry (u : ℤ) (i : Slot m ν) :
      stack m u f i = matrix (u : K) i j • (L.F j.1.val).col b := by
    funext v
    rw [stack_apply]
    change sample _ (L.F _ v b • fundamental K j) i = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  refine ⟨f, Submodule.mem_comap.mpr (Submodule.mem_pi.mpr ?_), funext (entry t)⟩
  intro i _
  rw [entry, Int.cast_zero, zero_add]
  by_cases hi : i.1 = j.1
  · rw [hi]
    exact Submodule.smul_mem _ _ (L.col_mem _ _)
  · have hz : matrix (0 : K) i j = 0 := fundamental_off i j hi
    rw [hz, zero_smul]
    exact Submodule.zero_mem _
private def delta (t : ℤ) : Matrix (Slot m ν × V) (Slot m ν × B) K :=
  discrepancy (fun j => L.F j.1.val) (fun i => L.F (t + i.1.val)) (matrix (t : K))
private lemma col_delta (t : ℤ) (j : Slot m ν) (b : B) :
    LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) ∈
      L.joint m t ⊓ (L.project m).ker := by
  have eq : LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) =
      (fun i => matrix (t : K) i j • (L.F j.1.val).col b) -
      (fun i => matrix (t : K) i j • (L.F (t + i.1.val)).col b) := by
    funext i v
    exact mul_sub _ _ _
  rw [eq]
  constructor
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (L.in_transported m t j b))
      (Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ =>
        Submodule.smul_mem _ _ (L.col_mem _ _)))
  · apply LinearMap.mem_ker.mpr
    funext i
    change L.π.mulVecLin (_ • _ - _ • _) = 0
    rw [map_sub, map_smul, map_smul, L.project_col, L.project_col, sub_self]
private lemma rank_joint (t : ℤ) :
    (m * ν) * Fintype.card B + (L.delta m t).rank ≤ finrank K (L.joint m t) := by
  let e := LinearEquiv.curry K K (Slot m ν) V
  have h : (L.delta m t).rank ≤ finrank K ↥(L.joint m t ⊓ (L.project m).ker) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← e.finrank_map_eq]
    refine Submodule.finrank_mono
      (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    rintro _ ⟨⟨j, b⟩, rfl⟩
    exact L.col_delta m t j b
  have eq := ((L.project m).domRestrict (L.joint m t)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, L.project_joint, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    finrank_top, Module.finrank_pi_fintype] at eq
  simp only [Module.finrank_pi, Finset.sum_const, Finset.card_univ, Slot,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at eq
  exact eq ▸ Nat.add_le_add_left h _
private lemma rank_count (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    m * ν * Fintype.card B + (L.delta m t).rank + m * ν * Fintype.card B ≤
      finrank K (L.plusSpace m 0) + finrank K (L.plusSpace m t) + D * Fintype.card B := by
  have h := L.intersection_lower m t hinj
  rw [Nat.sub_mul] at h
  have h' := L.rank_joint m t
  unfold joint at h'
  have h'' := L.transported_size m t hinj
  have eq := (L.transported m t).finrank_sup_add_finrank_inf_eq (L.plusSpace m t)
  omega
private lemma rank_estimate (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((L.delta m t).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (L.rank_count m t hinj)
  have h₁ := L.plusSpace_size m 0
  have h₂ := L.plusSpace_size m t
  push_cast at h h₁ h₂
  linarith only [h, h₁, h₂]
lemma rank_bound (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((discrepancy (fun j : Slot m ν => L.F j.1.val) (fun i => L.F (t + i.1.val))
      (matrix (t : K))).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B :=
  L.rank_estimate m t hinj
end Line
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.HermiteMain ===
section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter
variable {s m ν q : ℕ} {a σ : ℝ}
public structure Fits (s : ℕ) (a σ : ℝ) (q m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (s : ℝ)^3)
  large : (s : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : 4 * (s : ℝ)^2 * q ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν)
lemma choose_parameters (hs : 2 ≤ s) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) (hq' : (s : ℝ)^3 ≤ σ * q) :
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ Fits s a σ q m ν := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := (by norm_num : (1 : ℝ) ≤ 2).trans hs2
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have hσ1 : σ ≤ 1 := hσ'.trans ((div_le_self ha.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs1))).trans ha1)
  have hq := hs2.trans ((le_self_pow₀ hs1 (by decide)).trans hq')
  let m := ⌈2 / σ^2⌉₊
  let ν := ⌊σ * q⌋₊
  have hm : 2 / σ^2 ≤ (m : ℝ) := Nat.le_ceil _
  have hν : σ * q / 2 ≤ (ν : ℝ) := by
    have hl : σ * q < (ν : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hq, hl]
  refine ⟨m, ν, Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm),
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hq]) hν),
    ?_, hσ, hσ', hq', Nat.floor_le (by positivity), ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [div_add_one (by positivity : σ^2 ≠ 0)]
    exact div_le_div_of_nonneg_right
      (by linarith only [pow_le_one₀ hσ.le hσ1 (n := 2), one_le_pow₀ hs1 (n := 2)])
      (by positivity)
  · calc
      4 * (s : ℝ)^2 * q = 2 * 2 * (s : ℝ)^2 * q := by norm_num
      _ ≤ 2 * s * (s : ℝ)^2 * q := by gcongr
      _ = (2 * (s : ℝ)^3 * σ / 1) * (2 / σ^2 * (σ * q / 2)) := by
        field_simp
      _ ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν) := by gcongr
private lemma leakage {p : ℕ} [Fact p.Prime] (fit : Fits s a σ q m ν)
    (P : Packet (G s ℤ) p) (str : P.Strong a q) (large : m ≤ p)
    (i : Fin s) (g : G s ℤ) (t : ℤ) :
    Leaks P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * (s : ℝ)^3 * σ / a) := by
  obtain ⟨B, hsub, hsize, hw⟩ := str.line σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g i 0
  let L : Line (ZMod p) P.V P.B ν (4 * s^2 * q) (4 * (s : ℝ)^3 * σ / a) :=
    { F := fun z => P.F (g * simple i z)
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := fun z => B (g * simple i z)
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Int.cast_zero] using we b v
      samples := fun b z h lh => ws b z h
        ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) := by
    intro j k e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le large),
        ZMod.val_natCast_of_lt (k.isLt.trans_le large)] at hv
    exact Fin.ext hv
  unfold Leaks OAI.NumberTheory.Transcendence.MatrixApprox.LowRank red
  rw [matrix_map]
  refine (L.rank_bound m t hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (Slot m ν) = m * ν by simp [Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))
lemma Fits.good (fit : Fits s a σ q m ν) (P : PacketSys (G s ℤ))
    (str : P.Strong a q) (i : Fin s) (g : G s ℤ) (t : ℤ) :
    Good P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) (10 * (s : ℝ)^3 * σ / a) := by
  refine ⟨?_, matrix_height t, ?_⟩
  · let d₀ : DecidableEq (Slot m ν) := inferInstance
    intro d
    have hd : d = d₀ := Subsingleton.elim _ _
    subst d
    exact det_ne_zero_int t
  · filter_upwards [eventually_ge_atTop m] with p hp
    intro _ k
    simpa only [mul_assoc] using leakage fit (P p) (str p) hp i (k * g) t
theorem established : Spec := by
  intro s a σ hs ha ha' hσ hσ'
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop ((s : ℝ)^3))] with q hq
  intro P str
  obtain ⟨m, ν, hm, hν, hcard, fit⟩ := choose_parameters hs ha ha' hσ hσ' hq
  refine ⟨m, ν, hm, hν, hcard, fit.many, fun i g t => ⟨⟨_, fit.good P str i g t⟩,
    ⟨matrix (-t), ?_⟩⟩⟩
  simpa only [mul_assoc, ← simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg]
    using fit.good P str i (g * simple i t) (-t)
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD: OAI.NumberTheory.ABC.Transport.ExpansionMain ===
section
namespace OAI.NumberTheory.ABC.Transport.Expansion
theorem proved : Spec :=
  of_geometry_hermite boxTheorems Hermite.established
end OAI.NumberTheory.ABC.Transport.Expansion
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Construction ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open AlgebraicTransport HorizontalPacket NumberField Filter Real OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
private theorem descend {d s : ℕ} [NeZero s] [NeZero d] {P : Families d s}
    {K : Type} [Field K] {y : 𝓞 K}
    {R : Type} [CommRing R] [Algebra (𝓞 K) R]
    (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]
    {T h ℓ : ℝ} {D : ℕ}
    (ride : Shuttle K P (box R d T)
      (fun x ↦ central d (algebraMap (𝓞 K) R y) * box R d T x) h ℓ D) :
    Shuttle K P (box (𝓞 K) d T)
      (fun x ↦ central d y * box (𝓞 K) d T x) h ℓ D := by
  refine Shuttle.delocalize (R := R) u hu ?_
  have cast (x) : Unitriangular.map (algebraMap (𝓞 K) R) (box (𝓞 K) d T x) = box R d T x := by
    unfold box
    rw [← Unitriangular.map_comp, Subsingleton.elim ((algebraMap (𝓞 K) R).comp _) (Int.castRingHom R)]
  simpa only [Function.comp_def, map_mul, map_central, cast] using ride
private theorem combine {d s : ℕ} [NeZero s] [NeZero d] {P : Families d s}
    {K : Type} [Field K] {y : 𝓞 K}
    {L T h k δ H : ℝ} {D E : ℕ}
    (expand : Shuttle K P (box (𝓞 K) d L) (box (𝓞 K) d T) h δ D)
    (center : Shuttle K P (box (𝓞 K) d T)
      (fun x ↦ central d y * box (𝓞 K) d T x) (2 * k) (5 * δ) E)
    (cost : 2 * (h + k) ≤ H) (pos : 0 < δ) :
    Shuttle K P (box (𝓞 K) d L)
      (fun x ↦ box (𝓞 K) d L x * central d y) H (8 * δ) (D * E * D) := by
  simp_rw [← central_comm]
  exact ((expand.trans center).trans (expand.symm.leftTranslate (central d y))).mono
    (by linarith only [cost]) (by linarith only [pos])
theorem of_hermite (interpolate : Hermite.InterpolationBound) : ShiftBound := by
  intro s r _ hs hr
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨d, ⟨J⟩⟩ := jetIndex_exists s r
  refine ⟨d, J.le, J.shape, ?_⟩
  intro _ a B L ha ha' hdB haB hL
  have hd := hs.trans J.le
  have one : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le (n := d))
  have hL' : (d : ℝ)^4 ≤ L := calc
    _ ≤ (d : ℝ)^8 := by gcongr; norm_num
    _ ≤ B^8 := by gcongr
    _ ≤ _ := hL
  obtain ⟨p⟩ := Parameters.exists_parameters hr (NeZero.pos d) ha L
  obtain ⟨M, hM, budget⟩ := p.budgets one (lt_of_lt_of_le (by positivity) hL')
  refine ⟨M, hM, ?_⟩
  intro K _ _ y j cost hj hc enc
  have hW : 1 ≤ j + cost := hc.trans (le_add_of_nonneg_left hj)
  obtain ⟨u, R, hu, loc, ⟨C⟩⟩ := exists_code hj enc
  obtain ⟨T, hT, ⟨t, grid⟩, range, bound⟩ := budget C.positive C.D_le C.budget hW
  obtain ⟨e, path⟩ := OAI.NumberTheory.ABC.Transport.Expansion.proved hd ha ha' hdB haB hL t grid
  refine ⟨e + 2 + e, ?_⟩
  filter_upwards [path, far interpolate J p C (by omega) ha ha' hL' hT hW range]
    with q expand center
  intro P str
  obtain ⟨D, hD, step⟩ := expand P.onInt str.onInt
  obtain ⟨E, hE, middle⟩ := center P str
  refine ⟨D * E * D, ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hD hE) hD
  · have first : Shuttle K P (box (𝓞 K) d L) (box (𝓞 K) d T)
        (q * T * exp L) (slack d L) D := Shuttle.of_int K _ step
    exact combine first (descend u hu middle) (bound q) (slack_pos ..)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Polynomial Finset
section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]
public def splitPower (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j
lemma coeff_prod_affine [DecidableEq I] (s : Finset I) (a b : I → R) (j : ℕ) :
    (∏ k ∈ s, (C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j, (∏ k ∈ t, b k) * ∏ k ∈ s \ t, a k := by
  have h : s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card) := by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add, finsetSum_coeff, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_const, mul_assoc, ← _root_.map_prod C, ← _root_.map_prod C,
    ← _root_.map_mul C, mul_comm, coeff_C_mul_X_pow]
lemma splitPower_sum (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, (∏ k ∈ s, b (i k)) * ∏ k ∈ univ \ s, a (i k) :=
  coeff_prod_affine univ (a ∘ i) (b ∘ i) j
lemma splitPower_sum_ite (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, ∏ k, if k ∈ s then b (i k) else a (i k) := by
  have h (s : Finset (Fin n)) : univ \ s = univ.filter (· ∉ s) := by ext; simp
  simp [splitPower_sum, Finset.prod_ite, h]
lemma map_splitPower (φ : R →+* S) (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    φ (splitPower n j a b i) = splitPower n j (φ ∘ a) (φ ∘ b) i := by
  unfold splitPower
  rw [← coeff_map, Polynomial.map_prod]
  simp
lemma splitPower_perm (n j : ℕ) (a b : I → R) (i : Fin n → I) (e : Equiv.Perm (Fin n)) :
    splitPower n j a b (i ∘ e) = splitPower n j a b i := by
  unfold splitPower
  rw [← Equiv.prod_comp e (fun k ↦ C (a (i k)) + X * C (b (i k)))]
  rfl
lemma splitPower_zero (n : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n 0 a b i = ∏ k, a (i k) := by
  simp [splitPower_sum]
lemma splitPower_of_lt {n j : ℕ} (h : n < j) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i = 0 := by
  rw [splitPower_sum, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]
lemma splitPower_smul_right (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j a (z • b) i = z ^ j * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, (mem_powersetCard.mp hs).2, mul_assoc]
lemma splitPower_smul_left (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j (z • a) b i = z ^ (n - j) * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, Finset.card_sdiff_of_subset, (mem_powersetCard.mp hs).2]
  exact mul_left_comm _ _ _
end SplitPower
section SplitDot
variable {I R S : Type*} [Finite I] [CommRing R] [CommRing S] {n : ℕ}
public def splitDot (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  letI := Fintype.ofFinite (Fin n → I)
  ∑ i, (f i : R) * splitPower n j a b i
lemma splitDot_sum [inst : Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b = ∑ i, (f i : R) * splitPower n j a b i := by
  rw [show inst = Fintype.ofFinite _ from Subsingleton.elim _ _]
  rfl
lemma map_splitDot (φ : R →+* S) (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    φ (splitDot f j a b) = splitDot f j (φ ∘ a) (φ ∘ b) := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, map_sum, map_mul, map_intCast, map_splitPower]
lemma splitDot_zero [Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 a b = ∑ i, (f i : R) * ∏ k, a (i k) := by
  simp [splitDot_sum, splitPower_zero]
lemma splitDot_of_lt (f : (Fin n → I) → ℤ) {j : ℕ} (h : n < j) (a b : I → R) :
    splitDot f j a b = 0 := by
  let := Fintype.ofFinite I
  simp [splitDot_sum, splitPower_of_lt h]
lemma splitDot_smul_left (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j (z • a) b = z ^ (n - j) * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
lemma splitDot_smul_right (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j a (z • b) = z ^ j * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
public def PairVanishes (f : (Fin n → I) → ℤ) (θ : ℝ) (a b : I → R) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ θ * n → splitDot f j a b = 0
namespace PairVanishes
variable {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
lemma mono (h : PairVanishes f θ a b) {θ' : ℝ} (h' : θ' ≤ θ) :
    PairVanishes f θ' a b :=
  fun j hj ↦ h j (hj.trans <| mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))
lemma of_le_degree (h : ∀ j : ℕ, (j : ℝ) ≤ θ * n → j ≤ n → splitDot f j a b = 0) :
    PairVanishes f θ a b := by
  intro j hj
  exact (le_or_gt j n).elim (h j hj) (fun h' ↦ splitDot_of_lt f h' a b)
lemma map (h : PairVanishes f θ a b) (φ : R →+* S) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) := by
  intro j hj
  rw [← map_splitDot, h j hj, map_zero]
lemma map_iff (φ : R →+* S) (hi : Function.Injective φ) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) ↔ PairVanishes f θ a b := by
  refine ⟨fun h j hj ↦ hi ?_, fun h ↦ h.map _⟩
  rw [map_splitDot, h j hj, map_zero]
lemma smul_left (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ (z • a) b := by
  intro j hj
  rw [splitDot_smul_left, h j hj, mul_zero]
lemma smul_right (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ a (z • b) := by
  intro j hj
  rw [splitDot_smul_right, h j hj, mul_zero]
end PairVanishes
end SplitDot
end OAI.NumberTheory.Transcendence.Tensor.Dual
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.ZariskiCurve ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {K ι : Type*} [Field K]
public def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}
theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx
@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)
theorem mapsTo_zcl_of_mul (s : ι → K) {S : Set (ι → K)}
    (hs : Set.MapsTo (fun x i ↦ s i * x i) S S) :
    Set.MapsTo (fun x i ↦ s i * x i) (zcl S) (zcl S) := by
  let f (i : ι) : MvPolynomial ι K := MvPolynomial.C (s i) * MvPolynomial.X i
  have heval (x : ι → K) (i : ι) : MvPolynomial.eval x (f i) = s i * x i := by simp [f]
  simpa only [heval] using mapsTo_zcl_of_polynomial f (S := S) (T := S)
    (by simpa only [heval] using hs)
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]
open MvPolynomial
theorem zcl_eq_zeroLocus (S : Set (ι → K)) :
    zcl S = zeroLocus K (vanishingIdeal K S) :=
  rfl
theorem zcl_mono {S T : Set (ι → K)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  fun _ hx p hp ↦ hx p fun _ hy ↦ hp _ (h hy)
theorem mem_zcl_iff {S : Set (ι → K)} {x : ι → K} :
    x ∈ zcl S ↔ ∀ p : MvPolynomial ι K, (∀ y ∈ S, eval y p = 0) → eval x p = 0 :=
  Iff.rfl
theorem zcl_subset_zcl {S T : Set (ι → K)} (h : S ⊆ zcl T) : zcl S ⊆ zcl T := by
  simpa using zcl_mono h
@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)
@[simp] theorem zcl_empty : zcl (∅ : Set (ι → K)) = ∅ := by
  simp [zcl_eq_zeroLocus, vanishingIdeal_empty]
theorem isClosed_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (S : Set (ι → K)) :
    IsClosed (zcl S) := by
  simp only [zcl, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval p)
theorem closure_subset_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (S : Set (ι → K)) : closure S ⊆ zcl S :=
  closure_minimal (subset_zcl _) (isClosed_zcl _)
theorem zcl_pi (s : ι → Set K) (hs : ∀ i, (s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ := by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp), map_zero]
theorem mem_zcl_of_grid {σ : Type*} {S : Set (ι → K)} (P : ι → MvPolynomial σ K)
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → (eval x ∘ P) ∈ S) (y : σ → K) :
    (eval y ∘ P) ∈ zcl S := by
  apply mapsTo_zcl_of_polynomial P (S := Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]
theorem mem_zcl_of_map_grid {k σ : Type*} [Field k] {S : Set (ι → K)} (φ : k →+* K)
    (P : ι → MvPolynomial σ k) (s : σ → Set k) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → k, (∀ i, x i ∈ s i) → (φ ∘ eval x ∘ P) ∈ S) (y : σ → K) :
    (eval₂Hom φ y ∘ P) ∈ zcl S := by
  have he : eval₂Hom φ y ∘ P = eval y ∘ (map φ ∘ P) :=
    funext fun i ↦ (eval_map φ y (P i)).symm
  rw [he]
  refine mem_zcl_of_grid _ (fun i ↦ φ '' s i)
    (fun i ↦ (hs i).image φ.injective.injOn) ?_ _
  rintro z hz
  choose x hx hxz using hz
  rw [← show φ ∘ x = z from funext hxz,
    ← show φ ∘ eval x ∘ P = eval (φ ∘ x) ∘ (map φ ∘ P) from
      funext fun i ↦ map_eval φ x (P i)]
  exact h x hx
variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x : K | IsOfFinOrder x} := by
  intro hc
  let := hc.fintype
  let S := {x : K | IsOfFinOrder x}
  let f (x : S) : S := ⟨x.val ^ 2, IsOfFinOrder.pow x.property⟩
  have hf : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x, IsOfFinOrder.of_pow hy (by decide)⟩, rfl⟩
  have hneg : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h : f ⟨-1, hneg⟩ = f ⟨1, IsOfFinOrder.one⟩ := by simp [f]
  have hn : (-1 : K) = 1 := congrArg Subtype.val (hf h)
  exact (by norm_num : (-1 : K) ≠ 1) hn
lemma isIntegral_root {x : K} (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  obtain ⟨n, hn, h⟩ := hx.exists_pow_eq_one
  exact IsIntegral.of_pow hn (h.symm ▸ isIntegral_one)
end OAI.NumberTheory.Transcendence
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I : Type*} {n : ℕ}
namespace PairVanishes
variable [Finite I] {f : (Fin n → I) → ℤ} {θ : ℝ} {σ K : Type*} [Field K]
open MvPolynomial
lemma of_zcl (a b : I → MvPolynomial σ K) {S : Set (σ → K)}
    (h : ∀ y ∈ S, PairVanishes f θ (eval y ∘ a) (eval y ∘ b))
    {x : σ → K} (hx : x ∈ zcl S) :
    PairVanishes f θ (eval x ∘ a) (eval x ∘ b) := by
  intro j hj
  rw [← map_splitDot]
  apply hx
  intro y hy
  rw [map_splitDot]
  exact h y hy j hj
lemma of_zcl_left {a b : I → K} {S : Set (I → K)}
    (ha : a ∈ zcl S) (h : ∀ x ∈ S, PairVanishes f θ x b) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) X (C ∘ b)
    (by simpa [Function.comp_def] using h) ha
lemma of_zcl_right {a b : I → K} {S : Set (I → K)}
    (hb : b ∈ zcl S) (h : ∀ y ∈ S, PairVanishes f θ a y) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) (C ∘ a) X
    (by simpa [Function.comp_def] using h) hb
lemma of_grid {a b : I → MvPolynomial σ K} (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b := by
  intro j hj
  apply funext_set s hs
  intro y hy
  rw [map_splitDot, map_zero]
  exact h y (fun i ↦ hy i (Set.mem_univ _)) j hj
lemma of_roots [CharZero K] [IsAlgClosed K] {a b : I → MvPolynomial σ K}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b :=
  of_grid _ (fun _ ↦ infinite_roots K) h
lemma of_roots_map [CharZero K] [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : R →+* K) (hi : Function.Injective φ) {a b : I → MvPolynomial σ R}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) →
      PairVanishes f θ (eval₂Hom φ x ∘ a) (eval₂Hom φ x ∘ b)) :
    PairVanishes f θ a b := by
  apply (map_iff _ (map_injective φ hi)).mp
  apply of_roots
  intro x hx
  simpa [Function.comp_def, eval_map] using h x hx
end PairVanishes
open Finset
lemma isIntegral_splitPower {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a b : I → A} (ha : ∀ x, IsIntegral R (a x)) (hb : ∀ x, IsIntegral R (b x))
    (j : ℕ) (i : Fin n → I) :
    IsIntegral R (splitPower n j a b i) := by
  rw [splitPower_sum]
  exact IsIntegral.sum _ fun _ _ ↦ (IsIntegral.prod _ fun _ _ ↦ hb _).mul
    (IsIntegral.prod _ fun _ _ ↦ ha _)
lemma norm_splitPower_le_bits {K : Type*} [NormedField K] {a b : I → K} {B : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ (2 : ℝ)^B) (hb : ∀ x, ‖b x‖ ≤ (2 : ℝ)^B)
    (j : ℕ) (i : Fin n → I) :
    ‖splitPower n j a b i‖ ≤ (2 : ℝ)^((B+1)*n) := by
  rw [splitPower_sum_ite, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one, mul_pow, mul_comm]
  apply (norm_sum_le_of_le _ (n := fun _ ↦ ((2 : ℝ)^B)^n) ?_).trans
  · simpa using mul_le_mul_of_nonneg_right
      (show (n.choose j : ℝ) ≤ 2^n by exact_mod_cast Nat.choose_le_two_pow n j)
      (show 0 ≤ ((2 : ℝ)^B)^n by positivity)
  · intro s _
    rw [norm_prod]
    have h : (∏ _k : Fin n, (2 : ℝ)^B) = ((2 : ℝ)^B)^n := by simp
    rw [← h]
    apply prod_le_prod (fun _ _ ↦ norm_nonneg _)
    intro k _
    split
    · exact hb _
    · exact ha _
open Polynomial
variable [Finite I]
section
variable {R : Type*} [CommRing R]
lemma splitDot_eq_coeff (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b =
      (splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0).coeff j := by
  let := Fintype.ofFinite I
  rw [splitDot_zero, finsetSum_coeff, splitDot_sum]
  simp [splitPower]
lemma splitDot_add (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 (a + b) 0 = ∑ k ∈ range (n+1), splitDot f k a b := by
  let P := splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0
  have hcoeff (j) : P.coeff j = splitDot f j a b := (splitDot_eq_coeff ..).symm
  have hd : P.natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff, splitDot_of_lt f hj]
  have heval : (evalRingHom 1) P = splitDot f 0 (a + b) 0 := by
    dsimp only [P]
    rw [map_splitDot]
    congr 1 <;> ext <;> simp
  rw [← heval, coe_evalRingHom, eval_eq_sum_range' hd]
  simp [hcoeff]
lemma splitDot_translate (f : (Fin n → I) → ℤ) (j : ℕ) (a e b : I → R) :
    splitDot f j (a + e) b = ∑ k ∈ range (n+1),
      (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j := by
  have h : C ∘ (a + e) = C ∘ a + C ∘ e := by funext; simp
  rw [splitDot_eq_coeff, h, add_assoc, splitDot_add, finsetSum_coeff]
lemma PairVanishes.add_base {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
    (h : PairVanishes f θ a b) (t : R) :
    PairVanishes f θ a (b + t • a) := by
  intro j hj
  have hf : C ∘ a + (X : R[X]) • (C ∘ (b + t • a)) =
      (1 + X * C t) • (C ∘ a) + (X : R[X]) • (C ∘ b) := by
    funext
    simp
    ring
  rw [splitDot_eq_coeff, hf, splitDot_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [splitDot_smul_right, splitDot_smul_left, ← map_splitDot, coeff_X_pow_mul']
  split_ifs with hk
  · rw [h k ((Nat.cast_le.mpr hk).trans hj)]
    simp
  · rfl
lemma coeff_splitDot (f : (Fin n → I) → ℤ) (k j : ℕ) (a e b : I → R)
    [Fintype (Fin n → I)] :
    (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j =
      ∑ i, (f i : R) * ∑ s ∈ univ.powersetCard k,
        (∑ t ∈ s.powersetCard j, (∏ l ∈ t, b (i l)) * ∏ l ∈ s \ t, e (i l)) *
          ∏ l ∈ univ \ s, a (i l) := by
  simp only [splitDot_sum, splitPower_sum, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, finsetSum_coeff, coeff_intCast_mul, ← _root_.map_prod C, coeff_mul_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((f i : R) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [coeff_prod_affine s (fun l ↦ e (i l)) (fun l ↦ b (i l))]
end
lemma PairVanishes.rev_dir {K : Type*} [Field K] [Infinite K] {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a b e : I → K} (h : ∀ t : K, PairVanishes f θ a (b + t • e)) :
    PairVanishes f θ (C ∘ a) (C ∘ e + (X : K[X]) • (C ∘ b)) := by
  intro j hj
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.finite_singleton (0 : K)).infinite_compl.mono
  intro z hz
  change z ≠ 0 at hz
  have h' : PairVanishes f θ a (e + z • b) := by
    simpa [smul_add, smul_smul, hz, add_comm] using (h z⁻¹).smul_right z
  change (evalRingHom z) _ = 0
  rw [map_splitDot]
  convert h' j hj using 2 <;> funext <;> simp
  exact mul_comm _ _
end OAI.NumberTheory.Transcendence.Tensor.Dual
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteMatrix ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial OAI.NumberTheory.ABC.Transport.Hermite OAI.NumberTheory.Transcendence.Tensor.Dual
variable {m ν : ℕ} {R T : Type*} [CommRing R] [CommRing T]
private def baseFactor (R : Type*) [CommRing R] (j k : Slot m ν) : R[X] :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then X - C (k.1.val : R) else 1
private lemma fundamental_eq (j : Slot m ν) :
    fundamental R j = ∏ k, baseFactor R j k := by
  rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j.1)]
  unfold fundamental
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun k hk => ?_)
  · have h : Finset.univ.filter (· < j.2) = Finset.Iio j.2 := by ext; simp
    simp [baseFactor, ← Finset.prod_filter, h]
  · simp [baseFactor, (Finset.mem_erase.mp hk).1]
private def intercept (x y : R) (i j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then x + y * (i.1.val - (k.1.val : R)) else y
private def slope (y : R) (j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then y else 0
private lemma factor (i j k : Slot m ν) (y t : R) :
    C (intercept (y * t) y i j k) + X * C (slope y j k) =
      C y * taylorAlgHom (t + i.1.val) (baseFactor R j k) := by
  unfold intercept slope baseFactor
  split
  · rw [taylorAlgHom_apply, _root_.map_sub, taylor_X, taylor_C]
    simp only [_root_.map_add, _root_.map_sub, _root_.map_mul]
    ring
  · simp
public def cleared (x y : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => splitPower (m * ν) i.2.val (intercept x y i j)
    (slope y j) finProdFinEquiv.symm
lemma map_cleared (f : R →+* T) (x y : R) :
    (cleared (m := m) (ν := ν) x y).map f = cleared (f x) (f y) := by
  ext i j
  have hl : f ∘ intercept x y i j = intercept (f x) (f y) i j := by
    funext k
    simp [intercept, apply_ite f]
  have hr : f ∘ slope y j = slope (f y) j := by
    funext k
    simp [slope, apply_ite f]
  rw [Matrix.map_apply, cleared, cleared, Matrix.of_apply, Matrix.of_apply, map_splitPower,
    hl, hr]
lemma cleared_eq {x y t : R} (h : y * t = x) :
    cleared (m := m) (ν := ν) x y = (y ^ (m * ν)) • matrix t := by
  subst x
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, matrix, Matrix.of_apply, sample_apply, cleared,
    Matrix.of_apply, splitPower,
    Equiv.prod_comp _ (fun k => C (intercept (y * t) y i j k) + X * C (slope y j k))]
  simp_rw [factor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← _root_.map_prod, ← fundamental_eq,
    taylorAlgHom_apply, ← _root_.map_pow, coeff_C_mul]
  simp [Slot]
open NumberField
variable {K : Type} [Field K]
lemma det_cleared_ne [CharZero K] (x y : 𝓞 K) (hy : y ≠ 0) :
    (cleared (m := m) (ν := ν) x y).det ≠ 0 := by
  let f := algebraMap (𝓞 K) K
  have hn : f y ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hy
  have h : f y * (f x / f y) = f x := mul_div_cancel₀ _ hn
  intro he
  have hz := congrArg f he
  rw [f.map_det, map_zero] at hz
  change ((cleared (m := m) (ν := ν) x y).map f).det = 0 at hz
  rw [map_cleared, cleared_eq h, Matrix.det_smul] at hz
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hn))
    (det_ne_zero (fun _ _ e => Fin.ext (Nat.cast_injective e)) _) hz
variable {H : ℝ}
private lemma node_bound (i j : Fin m) :
    ‖(i.val : ℂ) - j.val‖ ≤ (m : ℝ) := by
  have b (k : Fin m) : (k.val : ℝ) < m := by exact_mod_cast k.isLt
  have n (k : Fin m) : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [n i, b j], by linarith only [n j, b i]⟩
private lemma entry_bound (x y : ℂ) (hx : ‖x‖ ≤ Real.exp H) (hy : ‖y‖ ≤ Real.exp H)
    (i j : Slot m ν) :
    ‖cleared x y i j‖ ≤ ((2 + m) * Real.exp H * 2) ^ (m * ν) := by
  let A := (2 + m) * Real.exp H
  have ha : 0 < A := by unfold A; positivity
  let B := Real.logb 2 A
  have e : (2 : ℝ)^B = A := Real.rpow_logb (by norm_num) (by norm_num) ha
  have by' : ‖y‖ ≤ A :=
    hy.trans (le_mul_of_one_le_left (by positivity)
      (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  refine (norm_splitPower_le_bits (a := intercept x y i j) (b := slope y j) (B := B)
    ?_ ?_ _ _).trans ?_
  · intro k
    rw [e, intercept]
    split
    · refine (norm_add_le ..).trans ?_
      rw [norm_mul]
      refine (add_le_add hx
        (mul_le_mul hy (node_bound ..) (norm_nonneg _) (by positivity))).trans ?_
      dsimp [A]
      linarith only [Real.exp_pos H]
    · exact by'
  · intro k
    rw [e, slope]
    split
    · exact by'
    · simpa using ha.le
  · rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one, e]
lemma row_cleared (x y : 𝓞 K) (hH : 0 ≤ H)
    (h : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    RowCost K (cleared (m := m) (ν := ν) x y) (10 * m * ν * (Real.log (2 + m) + H)) := by
  intro v i
  let A := (2 + m) * Real.exp H
  have ha : 2 ≤ A :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hH))
  have unit (j : Slot m ν) : v (cleared x y i j : 𝓞 K) ≤ (A * 2) ^ (m * ν) := by
    let f := v.embedding.comp (algebraMap (𝓞 K) K)
    rw [← v.norm_embedding_eq]
    change ‖(cleared x y).map f i j‖ ≤ _
    rw [map_cleared]
    apply entry_bound
    · exact (v.norm_embedding_eq _).trans_le (h v).1
    · exact (v.norm_embedding_eq _).trans_le (h v).2
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) ha _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) ha
  calc
    _ ≤ A ^ (m * ν) * (A * A) ^ (m * ν) := by gcongr
    _ ≤ _ := by
      rw [mul_pow A A, ← pow_add, ← pow_add,
        show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans ha) (by omega)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteBounds ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Transport.Hermite HorizontalPacket OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (discrepancy)
variable {d s D m ν q : ℕ} [NeZero s] {a σ : ℝ}
private structure Fits (d : ℕ) (a σ : ℝ) (q D m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  large : (d : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : D * (4 * (d : ℝ)^2 * q) ≤ (2 * (d : ℝ)^3 * σ / a) * (m * ν)
private lemma parameters_fit (hd : 2 ≤ d) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (d : ℝ)^3)) :
    ∀ᶠ q : ℕ in atTop, ∀ D : ℕ, Fits d a σ q D (nodes σ D) (copies σ q) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((d : ℝ)^3))] with q hq hq' D
  have hm : 2 * D / σ^2 ≤ nodes σ D := Nat.le_ceil _
  have hν : σ * q / 2 ≤ copies σ q := (Nat.div_two_lt_floor hq).le
  refine ⟨hσ, hσ', hq', Nat.floor_le (by positivity), ?_⟩
  calc
    _ = D * (2 * 2 * (d : ℝ)^2 * q) := by norm_num
    _ ≤ D * (2 * d * (d : ℝ)^2 * q) := by gcongr
    _ = (2 * (d : ℝ)^3 * σ / 1) * (2 * D / σ^2 * (σ * q / 2)) := by field_simp
    _ ≤ _ := by gcongr
variable {p : ℕ} [Fact p.Prime] {S : Shape d s}
private lemma leaks_smul {ι V : Type} [Fintype ι] {P : Packet V p} {x y : ι → V}
    {M : Matrix ι ι (ZMod p)} {ℓ : ℝ} (h : Leaks P x y M ℓ) (c : ZMod p) :
    Leaks P x y (c • M) ℓ := by
  unfold Leaks
  have e : discrepancy (P.F ∘ x) (P.F ∘ y) (c • M) =
      c • discrepancy (P.F ∘ x) (P.F ∘ y) M :=
    Matrix.ext fun _ _ => mul_assoc _ _ _
  rw [e]
  exact LowRank.smul h c
private lemma leakage (fit : Fits d a σ q D m ν)
    (P : Packet (Reduct d s p) p) (str : Supports S P a q) (large : m ≤ p)
    {g : G d (Polynomial (W p s (ZMod p)))} (curve : Horizontal S g D) (t : (W p s (ZMod p))) :
    Leaks P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : (W p s (ZMod p)))) g)
      (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g) (matrix (W.base t))
      (10 * (d : ℝ)^3 * σ / a) := by
  obtain ⟨B, hsub, hsize, hw⟩ := str.curve σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g D curve 0
  let evalAt (z : ℤ) := Unitriangular.map (evalRingHom (z : (W p s (ZMod p)))) g
  let L : Line (ZMod p) P.V P.B ν (D * (4 * d^2 * q)) (4 * (d : ℝ)^3 * σ / a) :=
    { F := P.F ∘ evalAt
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := B ∘ evalAt
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Function.comp_apply, evalAt, Int.cast_zero, map_zero] using we b v
      samples := fun b z h lh => by
        simpa only [Function.comp_apply, evalAt, map_intCast] using ws b (z : (W p s (ZMod p))) h
          ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) :=
    fun j k e => Fin.ext (CharP.natCast_injOn_Iio _ p
      (j.isLt.trans_le large) (k.isLt.trans_le large) e)
  obtain ⟨u, he⟩ := cast_surjective p s t
  change (u : (W p s (ZMod p))) = t at he
  subst t
  rw [map_intCast]
  suffices h : Leaks P (fun j : Slot m ν => evalAt j.1.val)
      (fun j => evalAt (u + j.1.val)) (matrix (u : ZMod p))
      (10 * (d : ℝ)^3 * σ / a) by
    simpa only [evalAt, Int.cast_natCast, Int.cast_add] using h
  refine (L.rank_bound m u hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (Slot m ν) = m * ν by simp [Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R] {H : ℝ}
private lemma trip (fit : Fits d a σ q D m ν)
    (P : Families d s) (str : P.Strong S a q)
    {g : G d (Polynomial R)} (curve : Horizontal S g D)
    (t : R) (hH : 0 ≤ H) (x y : 𝓞 K) (hy : y ≠ 0)
    (he : algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x)
    (hxy : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    Trip K P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
      (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
      (10 * m * ν * (Real.log (2 + m) + H)) (10 * (d : ℝ)^3 * σ / a) := by
  refine ⟨cleared x y, Good.mk' (det_cleared_ne x y hy) (row_cleared x y hH hxy) ?_⟩
  filter_upwards [eventually_ge_atTop m] with p hp _ φ k
  have hi : residue K φ y * W.base (φ t) = residue K φ x :=
    (_root_.map_mul (W.base.comp φ) _ _).symm.trans (congrArg _ he)
  rw [map_cleared, cleared_eq hi]
  apply leaks_smul
  simpa only [← eval_map_curve, map_natCast, _root_.map_add, _root_.map_mul, eval_C_matrix]
    using leakage fit _ (str p) hp ((curve.map φ).left k) (φ t)
theorem interpolationBound : InterpolationBound := by
  intro d s _ S a σ hd ha ha' hσ hσ'
  filter_upwards [parameters_fit hd ha ha' hσ hσ'] with q hq
  rintro P str K _ _ R _ _ D g curve t H hH ⟨x, y, hy, he, hxy⟩
  refine ⟨trip (hq D) P str curve t hH x y hy he hxy, ?_⟩
  have back := trip (hq D) P str (curve.translate t) (-t) hH (-x) y hy
    (by rw [mul_neg, he, map_neg]) (fun v => by
      simpa [← v.norm_embedding_eq] using hxy v)
  simpa only [eval_taylor_curve, ← add_comm t, add_neg_cancel_left] using back
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Transport ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
theorem shiftBound : ShiftBound :=
  of_hermite AlgebraicTransport.Hermite.interpolationBound
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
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

-- === MOD: OAI.NumberTheory.ABC.Polar.Moments ===
section
section
namespace OAI.NumberTheory.ABC.Polar
open Fintype
public structure Moments {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℤ) : Prop where
  second (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 2 = card I * ∑ j, v j ^ 2
  fourth (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j, v j ^ 2) ^ 2
public def SignsStatement : Prop :=
  ∀ Q : ℕ, 2 ≤ Q → (∃ b : ℕ, Q = 2 ^ b) → ∀ (J : Type) [Fintype J] (n : ℕ),
    card J ≤ Q → Q ^ 2 ∣ n →
    ∃ A : Fin n → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.ABC.Polar.Statement ===
section
section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt Filter
public structure Polarization {I J : Type} [Fintype J] [DecidableEq I]
    (A : I → J → ℤ) (p s : ℕ) [Fact p.Prime] (D d : ℝ) where
  T : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p)
  one : T 1 = 1
  deg (f) (i : I) : Deg (fun x => if x.1 = i then wt p x else 0) d (T f)
  jet {f g z r} : Deg (wt p) D f → Deg (wt p) D g → Jet z r f g →
    Jet (fun i => ∑ j, (A i j : W p s (ZMod p)) * z j) r (T f) (T g)
public def PolarStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I]
    {A : I → J → ℤ} {s q : ℕ},
    Moments A → 0 < s → 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nonempty (Polarization A p s
        ((Fintype.card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000)
        ((s : ℝ) * q * (p : ℝ) ^ (s - 1)))
end OAI.NumberTheory.ABC.Polar
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Robustness ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar OAI.NumberTheory.ABC.Decoder Filter
public def Robust {d s p : ℕ} [NeZero d] [Fact p.Prime]
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → W p s (ZMod p)} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert z S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)))
public def RobustPacketExistence : Prop :=
  ∀ {d s : ℕ} [NeZero d] [NeZero s] (S : Shape d s), 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ᶠ q : ℕ in atTop, ∃ P : Families d s,
        P.Strong S a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Coordinates ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Decoder (Root)
variable {d s : ℕ} {B : Shape d s}
public structure Slot (B : Shape d s) where
  root : Root d
  idx : Fin s
  lt : idx.val < B.jump root
  deriving DecidableEq
lemma Slot.ext {a b : Slot B} (h1 : a.root = b.root) (h2 : a.idx = b.idx) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl
public instance : Fintype (Slot B) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
public def Slot.central (B : Shape d s) [NeZero d] (j : Fin s) : Slot B :=
  ⟨Root.top d, j, by simp⟩
public def smallWt (p : ℕ) (v : Slot B) : ℝ :=
  (p : ℝ)^v.idx.val
public def carnot (p : ℕ) (v : Slot B) : ℝ :=
  v.root.step * smallWt p v
public abbrev Ambient (p : ℕ) (B : Shape d s) (q : ℕ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (d:ℝ)^2 * q * (p:ℝ)^(s-1)}
public abbrev Aperture (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder (G central)
variable {d s : ℕ}
public def centerVar (p : ℕ) (B : Shape d s) [NeZero d] :
    W p s (MvPolynomial (Slot B) (ZMod p)) :=
  W.mk fun j => X (Slot.central B j)
public structure Orbit (p : ℕ) (B : Shape d s) [NeZero d] [Fact p.Prime] [NeZero s] where
  point : Reduct d s p → Slot B → MvPolynomial (Slot B) (ZMod p)
  tri g (n m : Slot B →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0
  center (g : Reduct d s p) : ∃ θ : W p s (MvPolynomial (Slot B) (ZMod p)),
    WDeg (carnot p) d θ ∧ ∀ y : W p s (ZMod p),
      W.map (aeval (point (g * central d y))) θ
        = W.map C y + centerVar p B
  curve (g : G d (Polynomial (W p s (ZMod p)))) (D : ℕ) (hg : Horizontal B g D)
      (t : W p s (ZMod p)) :
    ∃ path : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (D * carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (W.base t)) X) (path v) =
        point (Unitriangular.map (Polynomial.evalRingHom t) g) v) ∧
      ∀ x : W p s (ZMod p), ∃ change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (W.base x) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (Unitriangular.map (Polynomial.evalRingHom x) g) v)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.SlotDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
variable {s : ℕ}
 public structure Slot (s : ℕ) where
  root : Root s
  idx : Fin s
  lt : idx.val < root.step
  deriving DecidableEq
theorem Slot.ext {x y : Slot s} (h1 : x.root = y.root) (h2 : x.idx = y.idx) : x = y := by cases x; cases y; cases h1; cases h2; rfl
public instance : Fintype (Slot s) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
public def Slot.central [NeZero s] (j : Fin s) : Slot s :=
  ⟨Root.top s, j, by simp [Root.step, Root.top]⟩
public def smallWt (p : ℕ) (v : Slot s) : ℝ :=
  (p : ℝ)^v.idx.val
public def carnot (p : ℕ) (v : Slot s) : ℝ :=
  v.root.step * smallWt p v
public abbrev Ambient (p s q : ℕ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (s:ℝ)^2 * q * (p:ℝ)^(s-1)}
public abbrev Aperture (p s q : ℕ) (a : ℝ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.OrbitNormal ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.NormalForm
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
variable {p s : ℕ} [Fact p.Prime]
  {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
variable {l h : G s (W p s R)}
section
public def IsL (l : G s (W p s R)) : Prop :=
  ∀ (r : Root s) (j : Fin s), r.step ≤ j.val → (entry l r).slot j = 0
public def IsH (h : G s (W p s R)) : Prop :=
  ∀ r : Root s, W.Starts r.step (entry h r)
theorem IsL.one : IsL (1 : G s (W p s R)) := by
  intro r j _
  rw [entry_one, W.slot_zero]
theorem IsH.one : IsH (1 : G s (W p s R)) := by
  intro r
  rw [entry_one]
  exact W.Starts.zero
theorem IsL.map (hl : IsL l) (f : F) : IsL (Unitriangular.map (W.map f) l) := by
  intro r j hj
  rw [entry_map, W.slot_map, hl r j hj, map_zero]
theorem IsH.map (hh : IsH h) (f : F) : IsH (Unitriangular.map (W.map f) h) := by
  intro r j hj
  rw [entry_map, W.slot_map, hh r j hj, map_zero]
theorem IsL.central_mul [NeZero s] (hl : IsL l) (y : W p s R) :
    IsL (central s y * l) := by
  intro r j hj
  have h : Root.top s ≠ r := by
    rintro rfl
    rw [Root.step_top] at hj
    exact j.isLt.not_ge hj
  rw [entry_central_mul, if_neg h, zero_add, hl r j hj]
theorem isH_simple [NeZero s] (i : Fin s) {x : W p s R} (hx : W.base x = 0) :
    IsH (simple i x) := by
  intro r
  rw [entry_simple]
  split
  · next e => rw [← e, Root.step_simple, W.starts_one_iff, hx]
  · exact W.Starts.zero
theorem IsH.mul [CharP R p] {h₁ h₂ : G s (W p s R)}
    (hh₁ : IsH h₁) (hh₂ : IsH h₂) : IsH (h₁ * h₂) := by
  intro r
  rw [entry_mul]
  refine ((hh₁ r).add (hh₂ r)).add (W.Starts.sum fun k _ => ?_)
  rw [← r.step_add k]
  exact (hh₁ _).mul (hh₂ _)
public def lo (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then x.slot j else 0
public def hi (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then 0 else x.slot j
omit [Fact p.Prime] in
@[simp] theorem slot_lo (n : ℕ) (x : W p s R) (j : Fin s) :
    (lo n x).slot j = if j.val < n then x.slot j else 0 := rfl
omit [Fact p.Prime] in
@[simp] theorem slot_hi (n : ℕ) (x : W p s R) (j : Fin s) :
    (hi n x).slot j = if j.val < n then 0 else x.slot j := rfl
theorem lo_add_hi (n : ℕ) (x : W p s R) : lo n x + hi n x = x := by
  apply W.ext; intro j
  rw [W.slot_add_of_disjoint, slot_lo, slot_hi]
  · split
    · exact add_zero _
    · exact zero_add _
  · intro j
    rw [slot_lo, slot_hi]
    split
    · exact .inr rfl
    · exact .inl rfl
theorem lo_hi_add {n : ℕ} {x y : W p s R}
    (hx : ∀ j : Fin s, n ≤ j.val → x.slot j = 0)
    (hy : W.Starts n y) :
    lo n (x + y) = x ∧ hi n (x + y) = y := by
  have hd : ∀ j, x.slot j = 0 ∨ y.slot j = 0 := by
    intro j
    rcases lt_or_ge j.val n with h | h
    · exact .inr (hy j h)
    · exact .inl (hx j h)
  constructor
  · apply W.ext; intro j
    rw [slot_lo, W.slot_add_of_disjoint _ _ hd]
    split
    · next h => rw [hy j h, add_zero]
    · next h => rw [hx j (not_lt.mp h)]
  · apply W.ext; intro j
    rw [slot_hi, W.slot_add_of_disjoint _ _ hd]
    split
    · next h => rw [hy j h]
    · next h => rw [hx j (not_lt.mp h), zero_add]
end
public def splice (g : G s (W p s R)) (r : Root s) : W p s R :=
  entry g r - ∑ k, lo (r.left k).step (splice g (r.left k)) *
    hi (r.right k).step (splice g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k
theorem splice_eq (g : G s (W p s R)) (r : Root s) :
    splice g r = entry g r - ∑ k, lo (r.left k).step (splice g (r.left k)) *
      hi (r.right k).step (splice g (r.right k)) := by
  rw [splice]
public def N (g : G s (W p s R)) : G s (W p s R) :=
  G.ofEntry fun r => lo r.step (splice g r)
public def tail (g : G s (W p s R)) : G s (W p s R) :=
  G.ofEntry fun r => hi r.step (splice g r)
theorem entry_N (g : G s (W p s R)) (r : Root s) :
    entry (N g) r = lo r.step (splice g r) :=
  entry_ofEntry _ _
theorem entry_tail (g : G s (W p s R)) (r : Root s) :
    entry (tail g) r = hi r.step (splice g r) :=
  entry_ofEntry _ _
theorem isL_N (g : G s (W p s R)) : IsL (N g) := by
  intro r j hj
  rw [entry_N, slot_lo, if_neg hj.not_gt]
theorem isH_tail (g : G s (W p s R)) : IsH (tail g) := by
  intro r j hj
  rw [entry_tail, slot_hi, if_pos hj]
theorem factor (g : G s (W p s R)) : N g * tail g = g := by
  apply entry_ext
  intro r
  rw [entry_mul]
  simp only [entry_N, entry_tail]
  rw [lo_add_hi, splice_eq, sub_add_cancel]
theorem splice_mul (hl : IsL l) (hh : IsH h) (r : Root s) :
    splice (l * h) r = entry l r + entry h r := by
  induction r using (measure Root.step).wf.induction with
  | h r ih =>
    rw [splice_eq, entry_mul, add_sub_assoc, add_eq_left, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih _ (r.step_left_lt k), ih _ (r.step_right_lt k),
      (lo_hi_add (hl _) (hh _)).1, (lo_hi_add (hl _) (hh _)).2]
theorem N_unique (hl : IsL l) (hh : IsH h) : N (l * h) = l := by
  apply entry_ext
  intro r
  rw [entry_N, splice_mul hl hh, (lo_hi_add (hl _) (hh _)).1]
theorem tail_unique (hl : IsL l) (hh : IsH h) : tail (l * h) = h := by
  have hf := factor (l * h)
  rw [N_unique hl hh] at hf
  exact mul_left_cancel hf
theorem map_N (f : F) (g : G s (W p s R)) :
    Unitriangular.map (W.map f) (N g) = N (Unitriangular.map (W.map f) g) := by
  have hf := N_unique ((isL_N g).map f) ((isH_tail g).map f)
  rw [← map_mul, factor] at hf
  exact hf.symm
theorem IsL.N_eq_self (hl : IsL l) : N l = l := by
  simpa only [mul_one] using N_unique hl .one
@[simp] theorem N_one : N (1 : G s (W p s R)) = 1 :=
  IsL.one.N_eq_self
theorem isH_of_N_eq_one {g : G s (W p s R)} (h : N g = 1) : IsH g := by
  rw [← factor g, h, one_mul]
  exact isH_tail g
section
variable [CharP R p]
theorem N_mul_right (g : G s (W p s R)) (hh : IsH h) : N (g * h) = N g := by
  have hf := N_unique (isL_N g) ((isH_tail g).mul hh)
  rw [← mul_assoc, factor] at hf
  exact hf
@[simp] theorem N_mul_N (g g' : G s (W p s R)) : N (g * N g') = N (g * g') := by
  rw [← N_mul_right _ (isH_tail g'), mul_assoc, factor]
theorem IsH.inv (hh : IsH h) : IsH h⁻¹ := by
  apply isH_of_N_eq_one
  rw [← N_mul_right _ hh, inv_mul_cancel, N_one]
end
public def coords (g : G s (W p s R)) (v : Slot s) : R :=
  (entry g v.root).slot v.idx
public def cell (p : ℕ) [Fact p.Prime] (x : Slot s → R) : G s (W p s R) :=
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < r.step then x ⟨r, j, h⟩ else 0
theorem slot_cell (x : Slot s → R) (r : Root s) (j : Fin s) :
    (entry (cell p x) r).slot j = if h : j.val < r.step then x ⟨r, j, h⟩ else 0 := by
  rw [cell, entry_ofEntry]
theorem isL_cell (x : Slot s → R) : IsL (cell p x) := by
  intro r j hj
  rw [slot_cell, dif_neg hj.not_gt]
@[simp] theorem coords_cell (x : Slot s → R) : coords (cell p x) = x := by
  funext v
  rw [coords, slot_cell, dif_pos v.lt]
theorem IsL.cell_coords (hl : IsL l) : cell p (coords l) = l := by
  apply entry_ext
  intro r
  apply W.ext; intro j
  rw [slot_cell]
  split
  · rfl
  · next h => exact (hl _ _ (not_lt.mp h)).symm
@[simp] theorem N_cell (x : Slot s → R) : N (cell p x) = cell p x :=
  (isL_cell x).N_eq_self
@[simp] theorem cell_coords_N (g : G s (W p s R)) :
    cell p (coords (N g)) = N g :=
  (isL_N _).cell_coords
theorem map_coords (f : F) (g : G s (W p s R)) (v : Slot s) :
    f (coords g v) = coords (Unitriangular.map (W.map f) g) v := rfl
theorem map_cell (f : F) (x : Slot s → R) :
    Unitriangular.map (W.map f) (cell p x) = cell p (fun v => f (x v)) := by
  apply entry_ext
  intro r
  apply W.ext; intro j
  rw [entry_map, W.slot_map, slot_cell, slot_cell]
  split
  · rfl
  · rw [map_zero]
end OAI.NumberTheory.ABC.Decoder.NormalForm
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Cosets ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
open OAI.NumberTheory.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi lo_add_hi lo_hi_add)
variable {p d s : ℕ} [Fact p.Prime]
  {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
variable {B : Shape d s} {l h : G d (W p s R)}
section
public def IsL (B : Shape d s) (l : G d (W p s R)) : Prop :=
  ∀ (r : Root d) (j : Fin s), B.jump r ≤ j.val → (entry l r).slot j = 0
public def IsH (B : Shape d s) (h : G d (W p s R)) : Prop :=
  ∀ r : Root d, W.Starts (B.jump r) (entry h r)
theorem IsH.one : IsH B (1 : G d (W p s R)) := by
  intro r
  rw [entry_one]
  exact W.Starts.zero
theorem IsL.map (hl : IsL B l) (f : F) : IsL B (Unitriangular.map (W.map f) l) := by
  intro r j hj
  rw [entry_map, W.slot_map, hl r j hj, map_zero]
theorem IsH.map (hh : IsH B h) (f : F) : IsH B (Unitriangular.map (W.map f) h) := by
  intro r j hj
  rw [entry_map, W.slot_map, hh r j hj, map_zero]
theorem IsL.central_mul [NeZero d] (hl : IsL B l) (y : W p s R) :
    IsL B (central d y * l) := by
  intro r j hj
  have h : Root.top d ≠ r := by
    rintro rfl
    rw [B.jump_top] at hj
    exact j.isLt.not_ge hj
  rw [entry_central_mul, if_neg h, zero_add, hl r j hj]
theorem IsH.mul [CharP R p] {h₁ h₂ : G d (W p s R)}
    (hh₁ : IsH B h₁) (hh₂ : IsH B h₂) : IsH B (h₁ * h₂) := by
  intro r
  rw [entry_mul]
  refine ((hh₁ r).add (hh₂ r)).add (W.Starts.sum fun k _ => ?_)
  rw [← B.jump_add r k]
  exact (hh₁ _).mul (hh₂ _)
end
public def splice (B : Shape d s) (g : G d (W p s R)) (r : Root d) : W p s R :=
  entry g r - ∑ k, lo (B.jump (r.left k)) (splice B g (r.left k)) *
    hi (B.jump (r.right k)) (splice B g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k
theorem splice_eq (g : G d (W p s R)) (r : Root d) :
    splice B g r = entry g r - ∑ k, lo (B.jump (r.left k)) (splice B g (r.left k)) *
      hi (B.jump (r.right k)) (splice B g (r.right k)) := by
  rw [splice]
public def N (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => lo (B.jump r) (splice B g r)
public def tail (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => hi (B.jump r) (splice B g r)
theorem entry_N (g : G d (W p s R)) (r : Root d) :
    entry (N B g) r = lo (B.jump r) (splice B g r) :=
  entry_ofEntry _ _
theorem entry_tail (g : G d (W p s R)) (r : Root d) :
    entry (tail B g) r = hi (B.jump r) (splice B g r) :=
  entry_ofEntry _ _
theorem isL_N (B : Shape d s) (g : G d (W p s R)) : IsL B (N B g) := by
  intro r j hj
  rw [entry_N, slot_lo, if_neg hj.not_gt]
theorem isH_tail (B : Shape d s) (g : G d (W p s R)) : IsH B (tail B g) := by
  intro r j hj
  rw [entry_tail, slot_hi, if_pos hj]
theorem factor (B : Shape d s) (g : G d (W p s R)) : N B g * tail B g = g := by
  apply entry_ext
  intro r
  rw [entry_mul]
  simp only [entry_N, entry_tail]
  rw [lo_add_hi, splice_eq, sub_add_cancel]
theorem splice_mul (hl : IsL B l) (hh : IsH B h) (r : Root d) :
    splice B (l * h) r = entry l r + entry h r := by
  induction r using (measure Root.step).wf.induction with
  | h r ih =>
    rw [splice_eq, entry_mul, add_sub_assoc, add_eq_left, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih _ (r.step_left_lt k), ih _ (r.step_right_lt k),
      (lo_hi_add (hl _) (hh _)).1, (lo_hi_add (hl _) (hh _)).2]
theorem N_unique (hl : IsL B l) (hh : IsH B h) : N B (l * h) = l := by
  apply entry_ext
  intro r
  rw [entry_N, splice_mul hl hh, (lo_hi_add (hl _) (hh _)).1]
theorem tail_unique (hl : IsL B l) (hh : IsH B h) : tail B (l * h) = h := by
  have hf := factor B (l * h)
  rw [N_unique hl hh] at hf
  exact mul_left_cancel hf
theorem map_N (f : F) (g : G d (W p s R)) :
    Unitriangular.map (W.map f) (N B g) = N B (Unitriangular.map (W.map f) g) := by
  have hf := N_unique ((isL_N B g).map f) ((isH_tail B g).map f)
  rw [← map_mul, factor] at hf
  exact hf.symm
theorem IsL.N_eq_self (hl : IsL B l) : N B l = l := by
  simpa only [mul_one] using N_unique hl .one
section
variable [CharP R p]
theorem N_mul_right (g : G d (W p s R)) (hh : IsH B h) : N B (g * h) = N B g := by
  have hf := N_unique (isL_N B g) ((isH_tail B g).mul hh)
  rw [← mul_assoc, factor] at hf
  exact hf
@[simp] theorem N_mul_N (g g' : G d (W p s R)) : N B (g * N B g') = N B (g * g') := by
  rw [← N_mul_right _ (isH_tail B g'), mul_assoc, factor]
end
public def coords (B : Shape d s) (g : G d (W p s R)) (v : Slot B) : R :=
  (entry g v.root).slot v.idx
public def cell (p : ℕ) [Fact p.Prime] (x : Slot B → R) : G d (W p s R) :=
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < B.jump r then x ⟨r, j, h⟩ else 0
theorem slot_cell (x : Slot B → R) (r : Root d) (j : Fin s) :
    (entry (cell p x) r).slot j = if h : j.val < B.jump r then x ⟨r, j, h⟩ else 0 := by
  rw [cell, entry_ofEntry]
theorem isL_cell (x : Slot B → R) : IsL B (cell p x) := by
  intro r j hj
  rw [slot_cell, dif_neg hj.not_gt]
@[simp] theorem coords_cell (x : Slot B → R) : coords B (cell p x) = x := by
  funext v
  rw [coords, slot_cell, dif_pos v.lt]
theorem IsL.cell_coords (hl : IsL B l) : cell p (coords B l) = l := by
  apply entry_ext
  intro r
  apply W.ext
  intro j
  rw [slot_cell]
  split
  · rfl
  · next h => exact (hl _ _ (not_lt.mp h)).symm
@[simp] theorem N_cell (x : Slot B → R) : N B (cell p x) = cell p x :=
  (isL_cell x).N_eq_self
@[simp] theorem cell_coords_N (g : G d (W p s R)) :
    cell p (coords B (N B g)) = N B g :=
  (isL_N B _).cell_coords
theorem map_coords (f : F) (g : G d (W p s R)) (v : Slot B) :
    f (coords B g v) = coords B (Unitriangular.map (W.map f) g) v := rfl
theorem map_cell (f : F) (x : Slot B → R) :
    Unitriangular.map (W.map f) (cell p x) = cell p (fun v => f (x v)) := by
  apply entry_ext
  intro r
  apply W.ext
  intro j
  rw [entry_map, W.slot_map, slot_cell, slot_cell]
  split
  · rfl
  · rw [map_zero]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Weights ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
open OAI.NumberTheory.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi)
variable {σ R : Type*} [CommRing R]
variable {p d s : ℕ} [Fact p.Prime]
public def HasDegree (w : σ → ℝ) (D : ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WDeg w (D * r.step) (entry g r)
public def IsSmall (w : σ → ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WLow w 1 (entry g r)
variable {B : Shape d s} {D : ℝ} {w : σ → ℝ} {g h : G d (W p s (MvPolynomial σ R))}
theorem degree_N {e : Root d → ℝ}
    (hg : ∀ r, WDeg w (e r) (entry g r))
    (hd : ∀ (r : Root d) k, e (r.left k) + e (r.right k) ≤ e r) :
    ∀ r, WDeg w (e r) (entry (N B g) r) := by
  have hlo {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (lo n x) := by
    intro j; rw [slot_lo]
    split
    · exact hx j
    · exact Deg.zero
  have hhi {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (hi n x) := by
    intro j; rw [slot_hi]
    split
    · exact Deg.zero
    · exact hx j
  have bound (r) : WDeg w (e r) (splice B g r) := by
    induction r using (measure Root.step).wf.induction with
    | h r ih =>
      rw [splice_eq]
      refine (hg r).sub (WDeg.sum fun k _ => ?_)
      exact ((hlo (ih _ (r.step_left_lt k)) _).mul
        (hhi (ih _ (r.step_right_lt k)) _)).mono (hd r k)
  intro r
  rw [entry_N]
  exact hlo (bound r) _
theorem HasDegree.normal (hg : HasDegree w D g) : HasDegree w D (N B g) := by
  apply degree_N hg
  intro r k
  rw [← mul_add, ← Nat.cast_add, r.step_add]
theorem IsSmall.normal (hg : IsSmall w g) : IsSmall w (N B g) := by
  simp only [IsSmall, wlow_iff_wdeg_neg] at *
  apply degree_N hg
  intros
  norm_num
variable {x : Slot B → MvPolynomial σ R}
theorem HasDegree.mul (hg : HasDegree w D g) (hh : HasDegree w D h) :
    HasDegree w D (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WDeg.sum fun k _ => ?_)
  rw [← r.step_add k, Nat.cast_add, mul_add]
  exact (hg _).mul (hh _)
theorem HasDegree.onSlot (hg : HasDegree w D g) (v : Slot B) :
    Deg w (D * carnot p v) (coords B g v) := by
  simpa only [mul_assoc, carnot, coords, smallWt] using hg v.root v.idx
theorem hasDegree_cell (hx : ∀ v, Deg w (D * carnot p v) (x v)) :
    HasDegree w D (cell p x) := by
  intro r j
  rw [slot_cell]
  split
  next h => simpa only [mul_assoc, carnot, smallWt] using hx ⟨r, j, h⟩
  · exact Deg.zero
theorem IsSmall.mul (hg : IsSmall w g) (hh : IsSmall w h) :
    IsSmall w (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WLow.sum fun k _ => ?_)
  exact ((hg _).mul (hh _)).mono (by norm_num)
theorem IsSmall.onSlot (hg : IsSmall w g) (v : Slot B) :
    Low w (smallWt p v) (coords B g v) := by
  simpa only [one_mul, smallWt, coords] using hg v.root v.idx
theorem isSmall_cell (hx : ∀ v, Low w (smallWt p v) (x v)) :
    IsSmall w (cell p x) := by
  intro r j
  rw [slot_cell, one_mul]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Low.zero
public def smallIdeal (hw : ∀ i, 0 ≤ w i) : Ideal (W p s (MvPolynomial σ R)) where
  carrier := {y | WLow w 1 y}
  add_mem' := WLow.add
  zero_mem' := WLow.zero
  smul_mem' := by
    intro x y hy
    change WLow w 1 (x * y)
    rw [← zero_add (1 : ℝ)]
    exact (WLow.any hw).mul hy
theorem small_iff (hw : ∀ i, 0 ≤ w i) :
    IsSmall w g ↔ Unitriangular.map (Ideal.Quotient.mk (smallIdeal hw)) g = 1 := by
  constructor
  · intro ha
    apply entry_ext
    intro r
    rw [entry_map, entry_one, Ideal.Quotient.eq_zero_iff_mem]
    exact ha r
  · intro ha r
    change entry g r ∈ smallIdeal hw
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← entry_map, ha, entry_one]
theorem IsSmall.conj (hg : IsSmall w g) (hw : ∀ i, 0 ≤ w i)
    (h : G d (W p s (MvPolynomial σ R))) :
    IsSmall w (h * g * h⁻¹) := by
  rw [small_iff hw, map_mul, map_mul, map_inv, (small_iff hw).mp hg, mul_one, mul_inv_cancel]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Slot ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {s : ℕ} (p : ℕ)
@[simp] theorem Slot.central_root [NeZero s] (i : Fin s) :
    (Slot.central i).root = Root.top s := rfl
@[simp] theorem Slot.central_idx [NeZero s] (i : Fin s) :
    (Slot.central i).idx = i := rfl
theorem Slot.card_le (s : ℕ) : Fintype.card (Slot s) ≤ s^3 := by
  calc
    _ ≤ Fintype.card (Root s × Fin s) := Fintype.card_le_of_injective
      (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    _ ≤ _ := by
      rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
      exact Nat.mul_le_mul_right _ (Root.card_le s)
theorem smallWt_nonneg (v : Slot s) : 0 ≤ smallWt p v := by unfold smallWt; positivity
theorem smallWt_le_carnot (v : Slot s) : smallWt p v ≤ carnot p v :=
  le_mul_of_one_le_left (smallWt_nonneg ..) (by exact_mod_cast show 1 ≤ _ from v.root.step_pos)
theorem carnot_le (v : Slot s) : carnot p v ≤ s * smallWt p v :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast v.root.step_le) (smallWt_nonneg ..)
theorem weight_smallWt_le (m : Slot s →₀ ℕ) :
    weight (smallWt p) m ≤ weight (carnot p) m :=
  Witt.weight_mono (smallWt_le_carnot p) m
theorem weight_carnot_le (m : Slot s →₀ ℕ) :
    weight (carnot p) m ≤ s * weight (smallWt p) m := by
  rw [← Witt.weight_smul]
  exact Witt.weight_mono (fun v => carnot_le p v) m
variable {p} {q : ℕ} {a : ℝ}
theorem Aperture.carnot_le (ha : a ≤ 1) (m : Aperture p s q a) :
    weight (carnot p) m.val ≤ (s:ℝ)^2 * q * (p:ℝ)^(s-1) := by
  refine (weight_carnot_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left m.property (Nat.cast_nonneg s)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  have hs : (s:ℝ) ≤ s^2 := by exact_mod_cast show s ≤ s^2 by nlinarith
  gcongr
  exact (mul_le_of_le_one_right (by positivity) ha).trans hs
public def Aperture.embed (ha : a ≤ 1) : Aperture p s q a ↪ Ambient p s q where
  toFun m := ⟨m.val, by
    refine (m.carnot_le ha).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Ambient p s q => v.val) h)
@[simp] theorem Aperture.val_embed (ha : a ≤ 1) (m : Aperture p s q a) :
    (Aperture.embed ha m).val = m.val := rfl
public instance : Nonempty (Ambient p s q) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
theorem Aperture.nonempty (ha : 0 ≤ a) : Nonempty (Aperture p s q a) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
variable (p) [Fact p.Prime]
theorem one_le_smallWt (v : Slot s) : 1 ≤ smallWt p v :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
theorem smallWt_le (v : Slot s) : smallWt p v ≤ (p:ℝ)^(s-1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (Nat.le_pred_of_lt v.idx.isLt)
theorem one_le_carnot (v : Slot s) : 1 ≤ carnot p v :=
  (one_le_smallWt ..).trans (smallWt_le_carnot ..)
public noncomputable def degreeBox {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (d : ℝ) :
    {m : ι →₀ ℕ // weight w m ≤ d} ↪ (ι → Fin (⌊d⌋₊ + 1)) where
  toFun m i := ⟨m.val i, by
    apply Nat.lt_succ_of_le
    refine (le_degree _ _).trans ?_
    apply Nat.le_floor
    rw [← Witt.weight_one]
    exact (Witt.weight_mono (v := w) hw m.val).trans m.property⟩
  inj' _ _ h := Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
public instance : Fintype (Ambient p s q) :=
  Fintype.ofInjective _ (degreeBox (one_le_carnot p) _).injective
public instance : Fintype (Aperture p s q a) :=
  Fintype.ofInjective _ (degreeBox (one_le_smallWt p) _).injective
theorem Ambient.card_le :
    Fintype.card (Ambient p s q) ≤ (4 * s^2 * q * p^(s-1) + 1)^(s^3) := by
  refine le_trans (Fintype.card_le_of_injective _
    (degreeBox (one_le_carnot p) _).injective) ?_
  rw [Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_pow,
    ← Nat.cast_mul, Nat.floor_natCast]
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Slot.card_le s)
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.WeightComparison ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Finsupp OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder (Root degreeBox)
variable {d s : ℕ} {B : Shape d s} (p : ℕ)
theorem Slot.card_le (B : Shape d s) : Fintype.card (Slot B) ≤ d^3 := by
  calc
    _ ≤ Fintype.card (Root d × Fin s) := Fintype.card_le_of_injective
      (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    _ ≤ _ := by
      rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
      exact Nat.mul_le_mul (Root.card_le d) B.le
theorem smallWt_nonneg (v : Slot B) : 0 ≤ smallWt p v := by unfold smallWt; positivity
theorem smallWt_le_carnot (v : Slot B) : smallWt p v ≤ carnot p v :=
  le_mul_of_one_le_left (smallWt_nonneg ..) (by exact_mod_cast show 1 ≤ _ from v.root.step_pos)
theorem carnot_le (v : Slot B) : carnot p v ≤ d * smallWt p v :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast v.root.step_le) (smallWt_nonneg ..)
theorem weight_smallWt_le (m : Slot B →₀ ℕ) :
    weight (smallWt p) m ≤ weight (carnot p) m :=
  weight_mono (smallWt_le_carnot p) m
theorem weight_carnot_le (m : Slot B →₀ ℕ) :
    weight (carnot p) m ≤ d * weight (smallWt p) m := by
  rw [← weight_smul]
  exact weight_mono (fun v => carnot_le p v) m
variable {p} {q : ℕ} {a : ℝ}
theorem Aperture.carnot_le (ha : a ≤ 1) (m : Aperture p B q a) :
    weight (carnot p) m.val ≤ (d:ℝ)^2 * q * (p:ℝ)^(s-1) := by
  refine (weight_carnot_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left m.property (Nat.cast_nonneg d)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  have hs : (d:ℝ) ≤ d^2 := by exact_mod_cast show d ≤ d^2 by nlinarith
  gcongr
  exact (mul_le_of_le_one_right (by positivity) ha).trans hs
public def Aperture.embed (ha : a ≤ 1) : Aperture p B q a ↪ Ambient p B q where
  toFun m := ⟨m.val, by
    refine (m.carnot_le ha).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Ambient p B q => v.val) h)
@[simp] theorem Aperture.val_embed (ha : a ≤ 1) (m : Aperture p B q a) :
    (Aperture.embed ha m).val = m.val := rfl
public instance : Nonempty (Ambient p B q) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
theorem Aperture.nonempty (ha : 0 ≤ a) : Nonempty (Aperture p B q a) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
variable (p) [Fact p.Prime]
theorem one_le_smallWt (v : Slot B) : 1 ≤ smallWt p v :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
theorem smallWt_le (v : Slot B) : smallWt p v ≤ (p:ℝ)^(s-1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (Nat.le_pred_of_lt v.idx.isLt)
theorem one_le_carnot (v : Slot B) : 1 ≤ carnot p v :=
  (one_le_smallWt ..).trans (smallWt_le_carnot ..)
public instance : Fintype (Ambient p B q) :=
  Fintype.ofInjective _ (degreeBox (one_le_carnot p) _).injective
public instance : Fintype (Aperture p B q a) :=
  Fintype.ofInjective _ (degreeBox (one_le_smallWt p) _).injective
theorem Ambient.card_le :
    Fintype.card (Ambient p B q) ≤ (4 * d^2 * q * p^(s-1) + 1)^(d^3) := by
  refine le_trans (Fintype.card_le_of_injective _
    (degreeBox (one_le_carnot p) _).injective) ?_
  rw [Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_pow,
    ← Nat.cast_mul, Nat.floor_natCast]
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Slot.card_le B)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketOption ===
section
section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem optionEquivRight_monomial (m : Option σ →₀ ℕ) (a : R) :
    optionEquivRight R σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply, aeval_monomial, Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none, Option.elim_some, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_eq,
      map_mul, map_pow, mul_assoc]
  · simp
  · intros; rw [pow_add]
theorem optionEquivRight_coeff_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (n : ℕ) :
    ((optionEquivRight R σ f).coeff m).coeff n = f.coeff (Finsupp.optionElim n m) := by
  classical
  rw [← optionEquivLeft_coeff_coeff]
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [optionEquivRight_monomial, optionEquivLeft_monomial]
    by_cases h : j.some = m <;> by_cases h' : j none = n <;>
      simp [coeff_monomial, Polynomial.coeff_monomial, h, h']
  | add f g hf hg =>
    simp only [map_add, coeff_add, Polynomial.coeff_add, hf, hg]
theorem optionEquivRight_eval_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    ((optionEquivRight R σ f).coeff m).eval x =
      (aeval (fun i => Option.elim i (C x) X) f).coeff m := by
  have e : (mapAlgHom (Polynomial.aeval x)).comp (optionEquivRight R σ).toAlgHom =
      aeval (fun i => Option.elim i (C x) X) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply]
  rw [← e, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  simp
theorem optionEquivRight_taylor_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    Polynomial.taylor x ((optionEquivRight R σ f).coeff m) =
      (optionEquivRight R σ
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j))) f)).coeff m := by
  have e : (mapAlgHom (Polynomial.taylorAlgHom x)).comp (optionEquivRight R σ).toAlgHom =
      (optionEquivRight R σ).toAlgHom.comp
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j)))) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply, add_comm]
  apply_fun fun g => (g f).coeff m at e
  rw [AlgHom.comp_apply, mapAlgHom_apply, coeff_map] at e
  exact e
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Parameter ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R : Type*} [CommSemiring R]
theorem weight_option (w : σ → ℝ) (m : σ →₀ ℕ) (n : ℕ) :
    Finsupp.weight (fun i => Option.elim i 1 w) (Finsupp.optionElim n m) =
      n + Finsupp.weight w m := by
  rw [Finsupp.weight_apply, Finsupp.sum_option_index, Finsupp.weight_apply]
  · simp
  · simp
  · intros; exact add_smul _ _ _
variable {w : σ → ℝ} {f : MvPolynomial (Option σ) R}
theorem option_degree_le {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} {k : ℕ} (h : d ≤ k + Finsupp.weight w m) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [optionEquivRight_coeff_coeff]
  apply hf.coeff_eq_zero
  rw [weight_option]
  refine h.trans_lt ?_
  gcongr
theorem option_degree_coarse {d : ℕ} (hw : ∀ i, 0 ≤ w i)
    (hf : Deg (fun i => Option.elim i 1 w) (d : ℝ) f) (m : σ →₀ ℕ) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ d :=
  option_degree_le hf (le_add_of_nonneg_right (Witt.weight_nonneg hw m))
theorem option_leading {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} (hm : d ≤ Finsupp.weight w m) (x y : R) :
    (aeval (fun i => Option.elim i (C x) X) f).coeff m =
      (aeval (fun i => Option.elim i (C y) X) f).coeff m := by
  have h := option_degree_le hf (k := 0) (m := m) (by simpa)
  rw [← optionEquivRight_eval_coeff, ← optionEquivRight_eval_coeff,
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),
    Polynomial.eval_C, Polynomial.eval_C]
theorem option_tri [DecidableEq σ]
    {y : σ → MvPolynomial σ R} (z : σ → MvPolynomial (Option σ) R)
    (hz : ∀ i, Deg (fun j => Option.elim j 1 w) (w i) (z i))
    (h0 : ∀ i, aeval (fun j => Option.elim j (0 : MvPolynomial σ R) X) (z i) = X i)
    (h1 : ∀ i, aeval (fun j => Option.elim j 1 X) (z i) = y i)
    (n m : σ →₀ ℕ) (h : Finsupp.weight w n ≤ Finsupp.weight w m) :
    (aeval y (monomial n (1 : R))).coeff m = if n = m then 1 else 0 := by
  have hf : Deg w (Finsupp.weight w n) (monomial n (1 : R)) := Deg.monomial le_rfl
  have he := option_leading (hf.aeval hz) h 1 0
  simpa only [map_one, map_zero, ← AlgHom.comp_apply, comp_aeval, h1, h0,
    aeval_X_left_apply, coeff_monomial] using he
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.PolynomialTranslates ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
namespace NormalForm
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
variable {p d s : ℕ} [Fact p.Prime] (B : Shape d s)
variable {σ τ : Type} {w : σ → ℝ}
private theorem aeval_map_C (x : σ → MvPolynomial τ (ZMod p)) (y : W p s (ZMod p)) :
    W.map (aeval x) (W.map C y) = W.map C y := by
  apply W.ext
  intro j
  simp
private theorem aeval_const (x : σ → MvPolynomial τ (ZMod p)) (g : Reduct d s p) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (Unitriangular.map (W.map C) g) = Unitriangular.map (W.map C) g :=
  entry_ext fun _ => aeval_map_C ..
private theorem hasDegree_const (g : Reduct d s p) :
    HasDegree w 1 (Unitriangular.map (W.map C) g) := by
  intro r
  rw [entry_map, one_mul]
  exact WDeg.map_C.mono (Nat.cast_nonneg _)
private theorem hasDegree_scaled (g : Reduct d s p)
    {z : W p s (MvPolynomial σ (ZMod p))} (hz : WDeg w 1 z) :
    HasDegree w 1 (Unitriangular.scale z (Unitriangular.map (W.map C) g)) := by
  intro r
  change WDeg _ _ (z ^ r.step * W.map C (entry g r))
  refine ((hz.pow r.step).mul WDeg.map_C).mono ?_
  rw [one_mul, mul_one, add_zero]
private def translate (g : Reduct d s p) : G d (W p s (MvPolynomial (Slot B) (ZMod p))) :=
  N B (Unitriangular.map (W.map C) g * cell (B := B) p X)
private def point (g : Reduct d s p) : Slot B → MvPolynomial (Slot B) (ZMod p) :=
  coords B (translate B g)
private theorem hasDegree_translate (g : Reduct d s p) :
    HasDegree (carnot p) 1 (translate B g) :=
  ((hasDegree_const g).mul (hasDegree_cell (fun _ => Deg.X (by simp)))).normal
private theorem aeval_translate
    (g : Reduct d s p) (x : Slot B → MvPolynomial σ (ZMod p)) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (translate B g) =
      N B (Unitriangular.map (W.map C) g * cell p x) := by
  simp only [translate, map_N, map_mul, aeval_const, map_cell, aeval_X]
private theorem center [NeZero d] (g : Reduct d s p) :
    ∃ θ : W p s (MvPolynomial (Slot B) (ZMod p)),
      WDeg (carnot p) d θ ∧ ∀ y : W p s (ZMod p),
        W.map (aeval (point B (g * central d y))) θ = W.map C y + centerVar p B := by
  refine ⟨entry (translate B g⁻¹) (Root.top d), ?_, ?_⟩
  · simpa only [one_mul, Root.step_top] using hasDegree_translate B g⁻¹ (Root.top d)
  intro y
  rw [← entry_map, aeval_translate, point, translate, cell_coords_N, N_mul_N,
    map_inv, map_mul, map_central, mul_assoc, inv_mul_cancel_left,
    ((isL_cell _).central_mul _).N_eq_self, entry_central_mul, if_pos rfl]
  congr 1
  apply W.ext
  intro j
  have hj : j.val < B.jump (Root.top d) := by rw [B.jump_top]; exact j.isLt
  rw [slot_cell, dif_pos hj]
  rfl
private theorem tri (g : Reduct d s p) (n m : Slot B →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point B g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0 := by
  apply option_tri (coords B (N B (Unitriangular.scale (W.teich (X none)) (Unitriangular.map (W.map C) g) *
    cell p (fun v : Slot B => X (some v)))))
  · intro i
    rw [← one_mul (carnot p i)]
    apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · exact hasDegree_scaled g (WDeg.teich (Deg.X le_rfl))
    · exact hasDegree_cell fun _ => Deg.X (by simp)
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_zero, Unitriangular.scale_zero, one_mul,
      map_cell, Option.elim_some, N_cell, coords_cell]
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_one, Unitriangular.scale_one, aeval_const,
      map_cell, Option.elim_some, point, translate]
open Polynomial (eval₂RingHom evalRingHom)
private def run (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :=
  Unitriangular.map (eval₂RingHom (W.map C) z) g
private theorem run_const (g : G d (Polynomial (W p s (ZMod p)))) (t : W p s (ZMod p)) :
    run g (W.map C t : W p s (MvPolynomial σ (ZMod p))) =
      Unitriangular.map (W.map C) (Unitriangular.map (evalRingHom t) g) :=
  entry_ext fun _ => Polynomial.eval₂_hom ..
private theorem map_run {T : Type} [CommRing T] (f : W p s (MvPolynomial σ (ZMod p)) →+* T)
    (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :
    Unitriangular.map f (run g z) = Unitriangular.map (eval₂RingHom (f.comp (W.map C)) (f z)) g :=
  entry_ext fun _ => Polynomial.hom_eval₂ ..
private theorem aeval_run (x : σ → MvPolynomial τ (ZMod p))
    (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (run g z) = run g (W.map (aeval x) z) := by
  have h : (W.map (aeval (R := ZMod p) x)).comp (W.map C) =
      W.map (p := p) (s := s) C :=
    RingHom.ext (aeval_map_C x)
  rw [map_run, h]
  rfl
private theorem small_run (hw : ∀ i, 0 ≤ w i)
    (g : G d (Polynomial (W p s (ZMod p)))) (x : W p s (MvPolynomial σ (ZMod p)))
    {u : W p s (MvPolynomial σ (ZMod p))} (hu : WLow w 1 u) :
    IsSmall w ((run g x)⁻¹ * run g (x + u)) := by
  have h : (Ideal.Quotient.mk (smallIdeal hw)) u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
  rw [small_iff hw, map_mul, map_inv, map_run, map_run, map_add, h, add_zero, inv_mul_cancel]
variable {B} {g : G d (Polynomial (W p s (ZMod p)))} {D : ℕ}
private theorem degree_run (hg : Horizontal B g D)
    {z : W p s (MvPolynomial σ (ZMod p))} (hz : WDeg w 1 z) : HasDegree w D (run g z) := by
  intro r
  rw [run, entry_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  refine WDeg.sum fun i hi => (WDeg.map_C.mul (hz.pow i)).mono ?_
  rw [zero_add, mul_one]
  exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans
    ((hg.deg r).trans (Nat.le_mul_of_pos_right D r.step_pos))
variable [NeZero s]
private theorem hidden_run (hg : Horizontal B g D)
    {x z : W p s (MvPolynomial σ (ZMod p))} (hz : W.base z = W.base x) :
    IsH B ((run g x)⁻¹ * run g z) := by
  intro r
  have hs : W.Starts 1 (z - x) := by rw [W.starts_one_iff, map_sub, hz, sub_self]
  have hd := hg.dvd (W.map C) x (z - x) r
  rw [add_sub_cancel] at hd
  obtain ⟨y, hy⟩ := hd
  rw [run, run, hy]
  simpa only [mul_one] using (hs.pow (B.jump r)).mul_right y
private theorem exists_change (hg : Horizontal B g D) (x : W p s (ZMod p))
    (hw : ∀ i, 0 ≤ w i) {Δ : G d (W p s (MvPolynomial σ (ZMod p)))} (hΔ : IsSmall w Δ)
    {u z : W p s (MvPolynomial σ (ZMod p))} (hu : WLow w 1 u)
    (hz : W.base z = W.base (W.map C x + u)) :
    ∃ change : Slot B → MvPolynomial σ (ZMod p),
      (∀ v, Low w (smallWt p v) (change v)) ∧
      ∀ v, coords B (N B (run g z * Δ)) v =
        aeval change (point B (Unitriangular.map (evalRingHom x) g) v) := by
  let h := (run g (W.map C x + u))⁻¹ * run g z
  have hh : IsH B h := hidden_run hg hz
  let δ := ((run g (W.map C x))⁻¹ * run g (W.map C x + u)) * (h * Δ * h⁻¹)
  have hδ : IsSmall w δ := (small_run hw g _ hu).mul (hΔ.conj hw h)
  have he : run g z * Δ = run g (W.map C x) * δ * h := by
    simp [δ, h, mul_assoc]
  refine ⟨coords B (N B δ), hδ.normal.onSlot, ?_⟩
  intro v
  rw [he, N_mul_right _ hh, run_const, point, map_coords, aeval_translate,
    cell_coords_N, N_mul_N]
theorem nonempty_orbit (p : ℕ) [Fact p.Prime] [NeZero d] (B : Shape d s) :
    Nonempty (Orbit p B) := by
  refine ⟨⟨point B, tri B, center B, ?_⟩⟩
  intro g D hg t
  let z : W p s (MvPolynomial (Option (Slot B)) (ZMod p)) :=
    W.map C t + W.teich (X none - C (W.base t))
  refine ⟨coords B (N B (run g z * cell p (fun v : Slot B => X (some v)))), ?_, ?_, ?_⟩
  · apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · apply degree_run hg
      exact (WDeg.map_C.mono zero_le_one).add
        (WDeg.teich ((Deg.X le_rfl).sub (Deg.C zero_le_one)))
    · exact hasDegree_cell fun _ => Deg.X <| le_mul_of_one_le_left
        (zero_le_one.trans <| one_le_carnot ..) (by exact_mod_cast hg.pos)
  · intro v
    simp only [z, map_coords, map_N, map_mul, aeval_run, map_add, aeval_map_C, W.map_teich,
      map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some, aeval_C, algebraMap_eq,
      sub_self, map_zero, add_zero, run_const, point, translate]
  · intro x
    simp only [z, map_coords, map_N, map_mul, aeval_run, map_add, aeval_map_C, W.map_teich,
      map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some, aeval_C]
    refine exists_change hg x (u := W.teich (X none)) ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact zero_le_one
      · exact smallWt_nonneg ..
    · exact isSmall_cell fun _ => Low.X le_rfl
    · exact WLow.teich (Low.X le_rfl)
    · simp
end NormalForm
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.OrbitFrame ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC MvPolynomial
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s]
public def Orbit.pointMat (o : Orbit p B) (q : ℕ) (g : Reduct d s p) :
    Matrix (Ambient p B q) (Ambient p B q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val
public def testProj (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :
    Matrix (Aperture p B q a) (Ambient p B q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0
omit [NeZero d] [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p B q a) (v : Ambient p B q) :
    testProj p B q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl
public structure FrameData (o : Orbit p B) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p B q a)
  frame : Reduct d s p → Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)
  left_inv (g : Reduct d s p) : testProj p B q a * frame g = 1
  liftAmbient (g : Reduct d s p)
      (P : Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)) :
    ∃ Q : Matrix (Ambient p B q) (Aperture p B q a) (ZMod p), P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p B q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)
public def FrameData.packet {o : Orbit p B} {q : ℕ} {a : ℝ}
    (fr : FrameData o q a) : Decoder.Packet (Reduct d s p) p where
  V := Ambient p B q
  B := Aperture p B q a
  inhB := fr.nonempty
  π := testProj p B q a
  F := fr.frame
  left_inv := fr.left_inv
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Ratio ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {ι X : Type*} [Fintype ι] {w : ι → ℝ} {f : X → ι →₀ ℕ} {a : ℝ}
private theorem subdivide
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    {m n : ℕ} [NeZero m] [NeZero n]
    (h : ∀ x, (weight w (f x) + ∑ i, w i) * n ≤ a * m) :
    Nonempty ((X × (ι → Fin n)) ↪ ({t : ι →₀ ℕ // weight w t ≤ a} × (ι → Fin m))) := by
  let e : (ℕ × Fin n) ≃ (ℕ × Fin m) :=
    (Nat.divModEquiv n).symm.trans (Nat.divModEquiv m)
  let g (p : X × (ι → Fin n)) : ι →₀ ℕ :=
    equivFunOnFinite.symm fun i => (e (f p.1 i, p.2 i)).1
  have hval (p : X × (ι → Fin n)) (i) :
      g p i * m ≤ (f p.1 i + 1) * n := by
    exact (Nat.div_mul_le_self (f p.1 i * n + (p.2 i).val) m).trans (by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (p.2 i).isLt.le _)
  have hg (p : X × (ι → Fin n)) : weight w (g p) ≤ a := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (m:ℝ) by exact_mod_cast NeZero.pos m)
    refine le_trans ?_ (h p.1)
    rw [weight_apply, weight_apply, sum_fintype _ _ (by simp), sum_fintype _ _ (by simp),
      ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [nsmul_eq_mul, ← add_one_mul]
    rw [mul_right_comm, mul_right_comm _ (w i) (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hval p i) (hw i)
  refine ⟨⟨fun p => (⟨g p, hg p⟩, fun i => (e (f p.1 i, p.2 i)).2), ?_⟩⟩
  intro p q hpq
  have hp (i) : (f p.1 i, p.2 i) = (f q.1 i, q.2 i) :=
    e.injective (Prod.ext
      (congrArg (fun t => t.1.val i) hpq)
      (congrArg (fun t => t.2 i) hpq))
  exact Prod.ext (hf (Finsupp.ext fun i => congrArg Prod.fst (hp i)))
    (funext fun i => congrArg Prod.snd (hp i))
open Filter in
theorem count_ratio [Fintype X] [Fintype {t : ι →₀ ℕ // weight w t ≤ a}]
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    (ha : 0 ≤ a) {C : ℝ} (hC : 0 < C)
    (h : ∀ x, weight w (f x) + ∑ i, w i ≤ a * C) :
    (Fintype.card X : ℝ) ≤ C ^ Fintype.card ι * Fintype.card {t : ι →₀ ℕ // weight w t ≤ a} := by
  classical
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((((tendsto_nat_ceil_mul_div_atTop hC.le).comp tendsto_natCast_atTop_atTop).pow _).mul_const _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let m := ⌈C * (n:ℝ)⌉₊
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨(Nat.ceil_pos.mpr (by positivity)).ne'⟩
  obtain ⟨e⟩ := subdivide hw hf (a := a) (m := m) (n := n) fun x =>
    (mul_le_mul_of_nonneg_right (h x) (Nat.cast_nonneg n)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha)
  simp only [Function.comp_apply]
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((m:ℝ)^_)]
  norm_cast
  simpa using Fintype.card_le_of_embedding e
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Count ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {s q : ℕ} (p : ℕ) [Fact p.Prime] {a : ℝ}
theorem Ambient.pop :
    Fintype.card (Ambient p s q) ≤ (4 * s^2 * q * p^s + 1)^(s^3) := by
  apply (Ambient.card_le _).trans
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  gcongr
  omega
theorem ratio
    {I : Type*} [Fintype I]
    (ha : 0 < a) {C : ℝ} (hC : 1 ≤ C)
    {f : I → (Slot s →₀ ℕ)} (hf : Function.Injective f)
    {d : ℝ} (hd : ∀ i, weight (smallWt p) (f i) ≤ d * (p:ℝ)^(s-1))
    (hcost : d + (s:ℝ)^3 ≤ a * q * C) :
    (Fintype.card I : ℝ) ≤ C^(s^3 : ℕ) * Fintype.card (Aperture p s q a) := by
  apply le_trans (b := C^Fintype.card (Slot s) * Fintype.card (Aperture p s q a)) _ (by
    gcongr
    exact Slot.card_le s)
  refine count_ratio (smallWt_nonneg p) hf (by positivity) (zero_lt_one.trans_le hC) ?_
  intro i
  calc
    _ ≤ d * (p:ℝ)^(s-1) + Fintype.card (Slot s) * (p:ℝ)^(s-1) :=
      add_le_add (hd i) (by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun (v : Slot s) _ => smallWt_le p v)
    _ ≤ (a * q * C) * (p:ℝ)^(s-1) := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ((add_le_add le_rfl ?_).trans hcost) (by positivity)
      exact_mod_cast Slot.card_le s
    _ = _ := mul_right_comm _ _ _
variable [NeZero s]
theorem Ambient.dim (ha : 0 < a) (ha' : a ≤ 1) (hq : s^3 ≤ q) :
    (Fintype.card (Ambient p s q) : ℝ) ≤
      (8 * (s:ℝ)^2 / a)^(s^3 : ℕ) * Fintype.card (Aperture p s q a) := by
  have h1 : 1 ≤ (s:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.pos s)
  refine ratio p ha ((le_div_iff₀ ha).2 (by linarith))
    (f := Subtype.val) Subtype.val_injective (d := 4 * (s:ℝ)^2 * q)
    (fun m => (weight_smallWt_le ..).trans m.property) ?_
  calc
    _ ≤ 4 * (s:ℝ)^2 * q + 4 * s^2 * q :=
      add_le_add le_rfl ((show (s:ℝ)^3 ≤ q by exact_mod_cast hq).trans
        (le_mul_of_one_le_left (by positivity) (by linarith)))
    _ = _ := by field_simp; ring
theorem pow_small {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : n * x ≤ 1) :
    (1+x)^n ≤ 1 + 2 * (n * x) := by
  have h0 : 0 ≤ n * x := by positivity
  calc
    _ ≤ Real.exp x ^ n := pow_le_pow_left₀ (by positivity) (by
      rw [add_comm]
      exact Real.add_one_le_exp x) n
    _ = Real.exp (n * x) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := (Real.exp_le_two_add_div_two_sub h0 (by linarith)).trans (by
      rw [div_le_iff₀ (by linarith)]
      nlinarith)
theorem Aperture.grow {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (s:ℝ)^3)) (hq : (s:ℝ)^3 ≤ σ * q) :
    (Fintype.card (Aperture p s q (a + σ)) : ℝ) ≤
      (1 + 4 * (s:ℝ)^3 * σ / a) * Fintype.card (Aperture p s q a) := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  rw [le_div_iff₀ (by positivity)] at hσ'
  have h1 : 1 ≤ 1 + 2 * σ / a := le_add_of_nonneg_right (by positivity)
  have hcost : (a + σ) * q + (s:ℝ)^3 ≤ a * q * (1 + 2 * σ / a) := by
    exact (add_le_add le_rfl hq).trans_eq (by field_simp; ring)
  refine (ratio p ha h1 (f := Subtype.val) Subtype.val_injective
    (fun (m : Aperture p s q (a + σ)) => m.property) hcost).trans ?_
  refine mul_le_mul_of_nonneg_right ((pow_small (by positivity) ?_).trans_eq ?_) (by positivity)
  · push_cast
    rwa [← mul_div_assoc, div_le_one ha, ← mul_assoc,
      mul_comm _ σ, mul_comm _ 2]
  · push_cast
    ring
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Dimensions ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Finsupp
variable {d s q : ℕ} {B : Shape d s} (p : ℕ) [Fact p.Prime] {a : ℝ}
theorem Ambient.pop :
    Fintype.card (Ambient p B q) ≤ (4 * d^2 * q * p^d + 1)^(d^3) := by
  apply (Ambient.card_le _).trans
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  gcongr
  exact (Nat.sub_le ..).trans B.le
private theorem ratio
    {I : Type*} [Fintype I]
    (ha : 0 < a) {C : ℝ} (hC : 1 ≤ C)
    {f : I → (Slot B →₀ ℕ)} (hf : Function.Injective f)
    {r : ℝ} (hd : ∀ i, weight (smallWt p) (f i) ≤ r * (p:ℝ)^(s-1))
    (hcost : r + (d:ℝ)^3 ≤ a * q * C) :
    (Fintype.card I : ℝ) ≤ C^(d^3 : ℕ) * Fintype.card (Aperture p B q a) := by
  apply le_trans (b := C^Fintype.card (Slot B) * Fintype.card (Aperture p B q a)) _ (by
    gcongr
    exact Slot.card_le B)
  refine OAI.NumberTheory.ABC.Decoder.count_ratio (smallWt_nonneg p) hf (by positivity) (zero_lt_one.trans_le hC) ?_
  intro i
  calc
    _ ≤ r * (p:ℝ)^(s-1) + Fintype.card (Slot B) * (p:ℝ)^(s-1) :=
      add_le_add (hd i) (by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun (v : Slot B) _ => smallWt_le p v)
    _ ≤ (a * q * C) * (p:ℝ)^(s-1) := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ((add_le_add le_rfl ?_).trans hcost) (by positivity)
      exact_mod_cast Slot.card_le B
    _ = _ := mul_right_comm _ _ _
variable [NeZero d]
theorem Ambient.dim (ha : 0 < a) (ha' : a ≤ 1) (hq : d^3 ≤ q) :
    (Fintype.card (Ambient p B q) : ℝ) ≤
      (8 * (d:ℝ)^2 / a)^(d^3 : ℕ) * Fintype.card (Aperture p B q a) := by
  have h1 : 1 ≤ (d:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.pos d)
  refine ratio p ha ((le_div_iff₀ ha).2 (by linarith))
    (f := Subtype.val) Subtype.val_injective (r := 4 * (d:ℝ)^2 * q)
    (fun m => (weight_smallWt_le ..).trans m.property) ?_
  calc
    _ ≤ 4 * (d:ℝ)^2 * q + 4 * d^2 * q :=
      add_le_add le_rfl ((show (d:ℝ)^3 ≤ q by exact_mod_cast hq).trans
        (le_mul_of_one_le_left (by positivity) (by linarith)))
    _ = _ := by field_simp; ring
theorem Aperture.grow {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (d:ℝ)^3)) (hq : (d:ℝ)^3 ≤ σ * q) :
    (Fintype.card (Aperture p B q (a + σ)) : ℝ) ≤
      (1 + 4 * (d:ℝ)^3 * σ / a) * Fintype.card (Aperture p B q a) := by
  have hs : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [le_div_iff₀ (by positivity)] at hσ'
  have h1 : 1 ≤ 1 + 2 * σ / a := le_add_of_nonneg_right (by positivity)
  have hcost : (a + σ) * q + (d:ℝ)^3 ≤ a * q * (1 + 2 * σ / a) := by
    exact (add_le_add le_rfl hq).trans_eq (by field_simp; ring)
  refine (ratio p ha h1 (f := Subtype.val) Subtype.val_injective
    (fun (m : Aperture p B q (a + σ)) => m.property) hcost).trans ?_
  refine mul_le_mul_of_nonneg_right
    ((OAI.NumberTheory.ABC.Decoder.pow_small (by positivity) ?_).trans_eq ?_) (by positivity)
  · push_cast
    rwa [← mul_div_assoc, div_le_one ha, ← mul_assoc,
      mul_comm _ σ, mul_comm _ 2]
  · push_cast
    ring
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Frames ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
open MvPolynomial
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)
  (q : ℕ) (a : ℝ) (g : Reduct d s p)
public def gen (m : Slot B →₀ ℕ) (v : Ambient p B q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m
public def packetSpan : Submodule (ZMod p) (Ambient p B q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p B q a => o.gen q g b.val)
theorem finrank_packetSpan_le :
    Module.finrank (ZMod p) (o.packetSpan q a g) ≤ Fintype.card (Aperture p B q a) :=
  finrank_range_le_card (R := ZMod p) _
theorem gen_mem (m : Slot B →₀ ℕ)
    (hm : Finsupp.weight (smallWt p) m ≤ a * q * (p : ℝ)^(s-1)) :
    o.gen q g m ∈ o.packetSpan q a g :=
  Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
theorem packetSpan_mono {a a' : ℝ} (ha : a ≤ a') :
    o.packetSpan q a g ≤ o.packetSpan q a' g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact o.gen_mem _ _ _ _ (b.property.trans (by gcongr))
theorem frame_col_mem (fr : FrameData o q a) (b : Aperture p B q a) :
    (fr.frame g).col b ∈ o.packetSpan q a g := by
  obtain ⟨Q, hQ, hz⟩ := fr.liftAmbient g (fr.frame g)
  have : (fr.frame g).col b = ∑ v, Q v b • o.gen q g v.val := by
    funext u
    rw [hQ, Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun v _ => mul_comm ((o.pointMat q g) u v) _
  rw [this]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases h : Finsupp.weight (smallWt p) v.val ≤ a * q * (p : ℝ)^(s-1)
  · exact Submodule.smul_mem _ _ (o.gen_mem q a g v.val h)
  · rw [hz rfl v (lt_of_not_ge h) b, zero_smul]
    exact Submodule.zero_mem _
private theorem triangular :
    Matrix.BlockUnitriangular (o.pointMat q g)
      (fun v => OrderDual.toDual (Finsupp.weight (carnot p) v.val)) := by
  intro u v h
  have huv : Finsupp.weight (carnot p) u.val ≤ Finsupp.weight (carnot p) v.val :=
    le_of_not_gt h
  rw [pointMat, Matrix.of_apply, o.tri g _ _ huv, Matrix.one_apply]
  exact if_congr Subtype.coe_inj rfl rfl
open Matrix
private theorem compressed_mul_inv (ha : a ≤ 1) :
    let C := testProj p B q a * o.pointMat q g * (testProj p B q a)ᵀ
    C * C⁻¹ = 1 := by
  intro C
  have e : C = (o.pointMat q g).submatrix (Aperture.embed ha) (Aperture.embed ha) := by
    ext
    simp [C, mul_apply, testProj_apply ha]
  rw [e]
  exact ((triangular o q g).submatrix (Aperture.embed ha).injective).mul_inv
theorem exists_frameData (ha₀ : 0 ≤ a) (ha : a ≤ 1) : Nonempty (FrameData o q a) := by
  let M := o.pointMat q
  let S := testProj p B q a
  let C (g : Reduct d s p) := S * M g * Sᵀ
  let L (g : Reduct d s p) := Sᵀ * (C g)⁻¹
  refine ⟨{
    nonempty := Aperture.nonempty ha₀
    frame g := M g * L g
    left_inv := ?_
    liftAmbient := ?_
  }⟩
  · intro g
    rw [← Matrix.mul_assoc]
    unfold L
    rw [← Matrix.mul_assoc]
    exact compressed_mul_inv o q a g ha
  · intro g P
    by_cases h : P = M g * L g
    · refine ⟨L g, h, ?_⟩
      intro _ v hv b
      have z (i : Aperture p B q a) : Sᵀ v i = 0 := by
        have : i.val ≠ v.val := by
          intro e
          rw [← e] at hv
          exact hv.not_ge i.property
        simp only [S, transpose_apply, testProj, of_apply, if_neg this]
      simp only [L, mul_apply, z, zero_mul, Finset.sum_const_zero]
    · refine ⟨(o.pointMat q g)⁻¹ * P, ?_, fun he => (h he).elim⟩
      rw [← Matrix.mul_assoc, (triangular o q g).mul_inv, Matrix.one_mul]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketCartier ===
section
section
namespace OAI.NumberTheory.ABC.Decoder.Cartier
noncomputable section
open Polynomial
section
variable {R : Type*} [CommSemiring R] {P : ℕ}
public def top (P : ℕ) (f : R[X]) : R[X] := (contract P (X * f)).divX
theorem coeff_top (hP : 0 < P) (f : R[X]) (h : ℕ) :
    (top P f).coeff h = f.coeff (h * P + (P - 1)) := by
  rw [top, coeff_divX, coeff_contract hP.ne', Nat.add_mul, Nat.one_mul,
      show h * P + P = h * P + (P - 1) + 1 by omega, coeff_X_mul]
theorem top_add (hP : 0 < P) (f g : R[X]) : top P (f + g) = top P f + top P g := by
  ext
  simp only [coeff_top hP, coeff_add]
theorem top_mul_C (hP : 0 < P) (f : R[X]) (a : R) : top P (f * C a) = top P f * C a := by
  ext
  simp only [coeff_top hP, coeff_mul_C]
theorem top_mul_X_pow (hP : 0 < P) (f : R[X]) :
    top P (f * X ^ P) = top P f * X := by
  ext n
  cases n with
  | zero =>
    rw [coeff_top hP, coeff_mul_X_pow', Nat.zero_mul, Nat.zero_add,
      if_neg (by omega : ¬ P ≤ P - 1)]
    simp
  | succ n =>
    rw [coeff_top hP, coeff_mul_X, coeff_top hP, Nat.succ_mul, Nat.add_right_comm,
      coeff_mul_X_pow]
theorem top_eq_C (hP : 0 < P) {f : R[X]} (hf : f.natDegree < P) :
    top P f = C (f.coeff (P - 1)) := by
  ext n
  rw [coeff_top hP]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_mul, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
private theorem top_taylor_small (hP : 0 < P) {f : R[X]} (hf : f.natDegree < P) (x y : R) :
    top P (taylor x f) = taylor y (top P f) := by
  rw [top_eq_C hP (show (taylor x f).natDegree < P by simpa),
    top_eq_C hP hf, taylor_C]
  rcases (show f.natDegree ≤ P - 1 by omega).eq_or_lt with he | he
  · rw [← he, coeff_taylor_natDegree, coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt he, coeff_eq_zero_of_natDegree_lt (by simpa)]
theorem top_taylor (hP : 0 < P) {x y : R}
    (hxy : (X + C x)^P = X^P + C y) (f : R[X]) :
    top P (taylor x f) = taylor y (top P f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, top_add hP, hf, hg, top_add hP, map_add]
  | monomial n a =>
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases lt_or_ge n P with hn|hn
      · exact top_taylor_small hP ((natDegree_monomial_le a).trans_lt hn) x y
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [← C_mul_X_pow_eq_monomial, pow_add, ← mul_assoc,
        C_mul_X_pow_eq_monomial, taylor_mul, taylor_pow, taylor_X, hxy,
        mul_add, top_add hP, top_mul_X_pow hP, top_mul_C hP,
        ih m (by omega), top_mul_X_pow hP, taylor_mul, taylor_X, mul_add]
end
section
variable {R : Type*} [CommRing R] {P : ℕ}
public def lower (P : ℕ) (t : R) (f : R[X]) : R[X] := top P ((X - C t)^(P - 1) * f)
theorem natDegree_lower_le (hP : 0 < P) (t : R) {f : R[X]} {d : ℕ}
    (hd : f.natDegree ≤ d * P) : (lower P t f).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [lower, coeff_top hP]
  apply coeff_eq_zero_of_natDegree_lt
  have h : ((X - C t)^(P-1)).natDegree ≤ P-1 :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (P-1) (natDegree_X_sub_C_le t))
  have := Nat.mul_lt_mul_of_pos_right hn hP
  exact lt_of_le_of_lt natDegree_mul_le (by omega)
variable (p : ℕ) [Fact p.Prime] [CharP R p]
theorem top_taylor_int (s : ℕ) (x : ℤ) (f : R[X]) :
    top (p^s) (taylor (x : R) f) = taylor (x : R) (top (p^s) f) := by
  apply top_taylor (pow_pos (Fact.out : p.Prime).pos _)
  rw [add_pow_char_pow, ← map_pow]
  have : (x : R)^(p^s) = (x : R) := by
    simpa only [iterateFrobenius_def] using map_intCast (iterateFrobenius R p s) x
  rw [this]
theorem eval_lower (s : ℕ) (t : ℤ) (f : R[X]) :
    (lower (p^s) (t : R) f).eval (t : R) = f.eval (t : R) := by
  rw [← taylor_coeff_zero, lower, ← top_taylor_int,
    coeff_top (pow_pos (Fact.out : p.Prime).pos _), taylor_mul, taylor_pow,
    map_sub, taylor_X, taylor_C, add_sub_cancel_right, Nat.zero_mul,
    mul_comm, coeff_mul_X_pow, taylor_coeff_zero]
theorem taylor_coeff_lower_mem {V : Type*} (s : ℕ) (t : R) (x : ℤ) (h : ℕ)
    (B : Submodule R (V → R)) (f : V → R[X])
    (hf : ∀ d < (h+1) * p^s, (fun v => (taylor (x : R) (f v)).coeff d) ∈ B) :
    (fun v => (taylor (x : R) (lower (p^s) t (f v))).coeff h) ∈ B := by
  have hP := pow_pos (Fact.out : p.Prime).pos s
  suffices (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (h * p^s + (p^s - 1)),
      (taylor (x : R) ((X - C t) ^ (p^s - 1))).coeff ij.1 •
        (fun v => (taylor (x : R) (f v)).coeff ij.2)) ∈ B by
    refine Set.mem_of_eq_of_mem ?_ this
    funext v
    simp only [lower, ← top_taylor_int, coeff_top hP, taylor_mul, coeff_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine B.sum_mem fun ij hij => B.smul_mem _ (hf _ ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [Nat.succ_mul]
  omega
end
end
end OAI.NumberTheory.ABC.Decoder.Cartier
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Orbit ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial OAI.NumberTheory.ABC.Witt
public def centerVar (p s : ℕ) [NeZero s] :
    W p s (MvPolynomial (Slot s) (ZMod p)) :=
  W.mk fun j => X (Slot.central j)
public structure Orbit (p s : ℕ) [Fact p.Prime] [NeZero s] where
  point : G s ℤ → Slot s → MvPolynomial (Slot s) (ZMod p)
  deg g v : Deg (carnot p) (carnot p v) (point g v)
  tri g (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      coeff m (aeval (point g) (monomial n (1 : ZMod p))) = if n = m then 1 else 0
  center (g : G s ℤ) : ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
    WDeg (carnot p) s θ ∧ ∀ y : ℤ,
      W.map (aeval (point (g * central s y))) θ = y + centerVar p s
  line (g : G s ℤ) (i : Fin s) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point (g * simple i t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (g * simple i x) v)
public def OrbitStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s], Nonempty (Orbit p s)
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketFrame ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
public def Orbit.pointMat (o : Orbit p s) (q : ℕ) (g : G s ℤ) :
    Matrix (Ambient p s q) (Ambient p s q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val
public def testProj (p s q : ℕ) (a : ℝ) :
    Matrix (Aperture p s q a) (Ambient p s q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0
omit [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p s q a) (v : Ambient p s q) :
    testProj p s q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl
public structure FrameData (o : Orbit p s) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p s q a)
  frame : G s ℤ → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)
  left_inv (g : G s ℤ) : testProj p s q a * frame g = 1
  liftAmbient (g : G s ℤ)
      (P : Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p s q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)
public def FrameData.packet {o : Orbit p s} {q : ℕ} {a : ℝ}
    (d : FrameData o q a) : Packet (G s ℤ) p where
  V := Ambient p s q
  B := Aperture p s q a
  inhB := d.nonempty
  π := testProj p s q a
  F := d.frame
  left_inv := d.left_inv
public def FrameStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s] (o : Orbit p s)
    (q : ℕ) (a : ℝ), 2 ≤ s → s^3 ≤ q → 0 < a → a ≤ 1/4 →
    ∃ d : FrameData o q a, d.packet.Strong a q
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketConstruct ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit
open Matrix (BlockUnitriangular)
open MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)
  (q : ℕ) (a : ℝ) (g : G s ℤ)
public def gen (m : Slot s →₀ ℕ) (v : Ambient p s q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m
public def packetSpan : Submodule (ZMod p) (Ambient p s q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p s q a => o.gen q g b.val)
theorem finrank_packetSpan_le :
    Module.finrank (ZMod p) (o.packetSpan q a g) ≤ Fintype.card (Aperture p s q a) :=
  finrank_range_le_card (R := ZMod p) _
theorem gen_mem (m : Slot s →₀ ℕ)
    (hm : Finsupp.weight (smallWt p) m ≤ a * q * (p : ℝ)^(s-1)) :
    o.gen q g m ∈ o.packetSpan q a g :=
  Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
theorem packetSpan_mono {a a' : ℝ} (ha : a ≤ a') :
    o.packetSpan q a g ≤ o.packetSpan q a' g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact o.gen_mem _ _ _ _ (b.property.trans (by gcongr))
theorem frame_col_mem (d : FrameData o q a) (b : Aperture p s q a) :
    (d.frame g).col b ∈ o.packetSpan q a g := by
  obtain ⟨Q, hQ, hz⟩ := d.liftAmbient g (d.frame g)
  have : (d.frame g).col b = ∑ v, Q v b • o.gen q g v.val := by
    funext u
    rw [hQ, Matrix.col_apply, Finset.sum_apply]; change ∑ v, (o.pointMat q g) u v * Q v b = _
    exact Finset.sum_congr rfl fun v _ => mul_comm ((o.pointMat q g) u v) _
  rw [this]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases h : Finsupp.weight (smallWt p) v.val ≤ a * q * (p : ℝ)^(s-1)
  · exact Submodule.smul_mem _ _ (o.gen_mem q a g v.val h)
  · rw [hz rfl v (lt_of_not_ge h) b, zero_smul]
    exact Submodule.zero_mem _
private theorem triangular :
    BlockUnitriangular (o.pointMat q g)
      (fun v => OrderDual.toDual (Finsupp.weight (carnot p) v.val)) := by
  intro u v h
  have huv : Finsupp.weight (carnot p) u.val ≤ Finsupp.weight (carnot p) v.val :=
    le_of_not_gt h
  rw [pointMat, Matrix.of_apply, o.tri g _ _ huv, Matrix.one_apply]
  exact if_congr Subtype.coe_inj rfl rfl
open Matrix
private theorem compressed_mul_inv (ha : a ≤ 1) :
    let C := testProj p s q a * o.pointMat q g * (testProj p s q a)ᵀ
    C * C⁻¹ = 1 := by
  intro C
  have e : C = (o.pointMat q g).submatrix (Aperture.embed ha) (Aperture.embed ha) := by
    ext
    simp [C, mul_apply, testProj_apply ha]
  rw [e]
  exact ((triangular o q g).submatrix (Aperture.embed ha).injective).mul_inv
theorem exists_frameData (ha₀ : 0 ≤ a) (ha : a ≤ 1) : Nonempty (FrameData o q a) := by
  let M := o.pointMat q
  let S := testProj p s q a
  let C (g : G s ℤ) := S * M g * Sᵀ
  let L (g : G s ℤ) := Sᵀ * (C g)⁻¹
  refine ⟨{
    nonempty := Aperture.nonempty ha₀
    frame g := M g * L g
    left_inv := ?_
    liftAmbient := ?_
  }⟩
  · intro g
    rw [← Matrix.mul_assoc]
    unfold L
    rw [← Matrix.mul_assoc]
    exact compressed_mul_inv o q a g ha
  · intro g P
    by_cases h : P = M g * L g
    · refine ⟨L g, h, ?_⟩
      intro _ v hv b
      have z (i : Aperture p s q a) : Sᵀ v i = 0 := by
        have : i.val ≠ v.val := by
          intro e
          rw [← e] at hv
          exact hv.not_ge i.property
        simp only [S, transpose_apply, testProj, of_apply, if_neg this]
      simp only [L, mul_apply, z, zero_mul, Finset.sum_const_zero]
    · refine ⟨(o.pointMat q g)⁻¹ * P, ?_, fun he => (h he).elim⟩
      have hinv : o.pointMat q g * (o.pointMat q g)⁻¹ = 1 := (triangular o q g).mul_inv
      calc
        P = 1 * P := (Matrix.one_mul P).symm
        _ = (o.pointMat q g * (o.pointMat q g)⁻¹) * P := congrArg (· * P) hinv.symm
        _ = o.pointMat q g * ((o.pointMat q g)⁻¹ * P) := by
          ext i j
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
end OAI.NumberTheory.ABC.Decoder.Orbit
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.PacketLine ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit
open MvPolynomial OAI.NumberTheory.ABC.Witt
theorem combine_mem {ι σ R : Type*} [Fintype ι] [CommSemiring R]
    (f : ι → MvPolynomial σ R) (ψ : MvPolynomial σ R →ₗ[R] R)
    (B : Submodule R (ι → R))
    (h : ∀ n, ψ (monomial n 1) ≠ 0 → (fun i => (f i).coeff n) ∈ B) :
    (fun i => ψ (f i)) ∈ B := by
  classical
  let S := Finset.univ.biUnion fun i => (f i).support
  have hf i : f i = ∑ n ∈ S, (f i).coeff n • monomial n (1 : R) := by
    simp only [← map_smul, smul_eq_mul, mul_one]
    refine (as_sum (f i)).trans (Finset.sum_subset ?_ ?_)
    · intro n hn
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hn⟩
    · intro n _ hn
      rw [notMem_support_iff.mp hn, map_zero]
  have he : (fun i => ψ (f i)) =
      ∑ n ∈ S, ψ (monomial n 1) • (fun i => (f i).coeff n) := by
    funext i
    calc
      _ = ψ (∑ n ∈ S, (f i).coeff n • monomial n 1) := congrArg ψ (hf i)
      _ = _ := by simp [Finset.sum_apply, mul_comm]
  rw [he]
  refine B.sum_mem fun n _ => ?_
  by_cases hz : ψ (monomial n 1) = 0
  · rw [hz, zero_smul]; exact B.zero_mem
  · exact B.smul_mem _ (h _ hz)
variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)
theorem change_mem (q : ℕ) (a : ℝ) (g : G s ℤ)
    (change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p))
    (hc : ∀ v, Low (fun i => Option.elim i 1 (smallWt p)) (smallWt p v) (change v))
    (m : Option (Slot s) →₀ ℕ)
    (hm : Finsupp.weight (fun i => Option.elim i 1 (smallWt p)) m ≤
      a * q * (p : ℝ)^(s-1)) :
    (fun v : Ambient p s q =>
      (aeval change (aeval (o.point g) (monomial v.val (1 : ZMod p)))).coeff m)
      ∈ o.packetSpan q a g := by
  refine combine_mem (fun v : Ambient p s q =>
    aeval (o.point g) (monomial v.val (1 : ZMod p)))
    ((lcoeff (ZMod p) m).comp (aeval change).toLinearMap) (o.packetSpan q a g) ?_
  intro n hn
  have low : Low (smallWt p) (Finsupp.weight (smallWt p) n)
      (monomial n (1 : ZMod p)) := Low.monomial le_rfl
  exact o.gen_mem q a g n (((low.aeval hc) m (mem_support_iff.mpr hn)).trans hm)
variable (q : ℕ) (a σ : ℝ) (g : G s ℤ) (i : Fin s) (t : ℤ)
public def Interpolates (z : Ambient p s q → ZMod p) : Prop :=
  ∃ w : Ambient p s q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
    (∀ v, (w v).eval (t : ZMod p) = z v) ∧
    ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (g * simple i x)
theorem gen_interpolates (m : Aperture p s q a) :
    o.Interpolates q a σ g i t (o.gen q (g * simple i t) m.val) := by
  obtain ⟨path, hd, ht, hx⟩ := o.line g i t
  let M (v : Ambient p s q) := monomial v.val (1 : ZMod p)
  let f (v : Ambient p s q) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval path (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Cartier.lower (p^(s-1)) (t : ZMod p) (f v), ?_, ?_, ?_⟩
  · intro v
    apply Cartier.natDegree_lower_le hP
    have hMv : Deg (carnot p) ((4*s^2*q*p^(s-1) : ℕ) : ℝ) (M v) := by
      push_cast
      exact Deg.monomial v.property
    exact option_degree_coarse (fun i => zero_le_one.trans (one_le_carnot _ i)) (hMv.aeval hd) _
  · intro v
    rw [Cartier.eval_lower]
    unfold f
    rw [optionEquivRight_eval_coeff, ← AlgHom.comp_apply, comp_aeval,
      show (fun v => aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v)) = _
        from funext ht]
    rfl
  · intro x h hh
    apply Cartier.taylor_coeff_lower_mem
    intro d hd
    obtain ⟨change, hc, he⟩ := hx x
    simp only [f, optionEquivRight_taylor_coeff, optionEquivRight_coeff_coeff]
    have he' (u : MvPolynomial (Slot s) (ZMod p)) :
        aeval (fun j => Option.elim j (C (x : ZMod p) + X none) (fun v => X (some v)))
            (aeval path u) =
          aeval change (aeval (o.point (g * simple i x)) u) := by
      simp only [← AlgHom.comp_apply, comp_aeval, he]
    simp only [he']
    refine o.change_mem q _ _ change hc _ ?_
    rw [weight_option, add_mul, add_mul, add_comm (_ * _ * _)]
    apply add_le_add _ m.property
    calc
      (d : ℝ) ≤ ((h : ℝ) + 1) * (p : ℝ)^(s-1) := by exact_mod_cast hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
theorem packetSpan_interpolate (z : Ambient p s q → ZMod p)
    (hz : z ∈ o.packetSpan q a (g * simple i t)) :
    ∃ w : Ambient p s q → Polynomial (ZMod p),
      (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
      (∀ v, (w v).eval (t : ZMod p) = z v) ∧
      ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
        (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
        ∈ o.packetSpan q (a + σ) (g * simple i x) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact o.gen_interpolates q a σ g i t m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x h _ => ?_⟩
    simp only [map_zero, Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w, hd, he, hw⟩ := ih
    obtain ⟨w', hd', he', hw'⟩ := ih'
    refine ⟨fun v => w v + w' v, fun v => ?_, by simp [he, he'], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x h hh) (hw' x h hh)
  | smul r y _ ih =>
    obtain ⟨w, hd, he, hw⟩ := ih
    refine ⟨fun v => r • w v, fun v => ?_, by simp [Polynomial.eval_smul, he], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul, Polynomial.coeff_smul]
      exact Submodule.smul_mem _ r (hw x h hh)
end OAI.NumberTheory.ABC.Decoder.Orbit
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Interpolation ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
open OAI.NumberTheory.ABC MvPolynomial Witt
open OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Decoder (G weight_option option_degree_coarse)
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)
private theorem change_mem (q : ℕ) (a : ℝ) (g : Reduct d s p)
    (change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p))
    (hc : ∀ v, Low (fun i => Option.elim i 1 (smallWt p)) (smallWt p v) (change v))
    (m : Option (Slot B) →₀ ℕ)
    (hm : Finsupp.weight (fun i => Option.elim i 1 (smallWt p)) m ≤
      a * q * (p : ℝ)^(s-1)) :
    (fun v : Ambient p B q =>
      (aeval change (aeval (o.point g) (monomial v.val (1 : ZMod p)))).coeff m)
      ∈ o.packetSpan q a g := by
  refine Decoder.Orbit.combine_mem (fun v : Ambient p B q =>
    aeval (o.point g) (monomial v.val (1 : ZMod p)))
    ((lcoeff (ZMod p) m).comp (aeval change).toLinearMap) (o.packetSpan q a g) ?_
  intro n hn
  have low : Low (smallWt p) (Finsupp.weight (smallWt p) n)
      (monomial n (1 : ZMod p)) := Low.monomial le_rfl
  exact o.gen_mem q a g n (((low.aeval hc) m (mem_support_iff.mpr hn)).trans hm)
variable (q : ℕ) (a σ : ℝ) (g : G d (Polynomial (OAI.NumberTheory.ABC.Witt.W p s (ZMod p))))
  (D : ℕ) (t : OAI.NumberTheory.ABC.Witt.W p s (ZMod p))
private def Interpolates (z : Ambient p B q → ZMod p) : Prop :=
  ∃ w : Ambient p B q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
    (∀ v, (w v).eval (W.base t) = z v) ∧
    ∀ (x : OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (W.base x) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (Unitriangular.map (Polynomial.evalRingHom x) g)
private theorem gen_interpolates (hg : Horizontal B g D) (m : Aperture p B q a) :
    o.Interpolates q a σ g D t (o.gen q (Unitriangular.map (Polynomial.evalRingHom t) g) m.val) := by
  obtain ⟨path, hd, ht, hx⟩ := o.curve g D hg t
  let M (v : Ambient p B q) := monomial v.val (1 : ZMod p)
  let f (v : Ambient p B q) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval path (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Decoder.Cartier.lower (p^(s-1)) (W.base t) (f v), ?_, ?_, ?_⟩
  · intro v
    apply Decoder.Cartier.natDegree_lower_le hP
    have hMv : Deg (carnot p) ((4*d^2*q*p^(s-1) : ℕ) : ℝ) (M v) := by
      push_cast
      exact Deg.monomial v.property
    refine option_degree_coarse (fun i => zero_le_one.trans (one_le_carnot p i)) ?_ _
    exact ((hMv.scaled (Nat.cast_nonneg D)).aeval hd).mono (by push_cast; exact le_of_eq (by ring))
  · intro v
    obtain ⟨t0, ht0⟩ := ZMod.intCast_surjective (W.base t)
    rw [← ht0, Decoder.Cartier.eval_lower, ht0]
    unfold f
    rw [Decoder.optionEquivRight_eval_coeff, ← AlgHom.comp_apply, comp_aeval,
      show (fun v => aeval (fun j => Option.elim j (C (W.base t)) X) (path v)) = _
        from funext ht]
    rfl
  · intro x h hh
    obtain ⟨x0, hx0⟩ := ZMod.intCast_surjective (W.base x)
    rw [← hx0]
    apply Decoder.Cartier.taylor_coeff_lower_mem
    intro e0 hd
    rw [hx0]
    obtain ⟨change, hc, he⟩ := hx x
    simp only [f, Decoder.optionEquivRight_taylor_coeff, Decoder.optionEquivRight_coeff_coeff]
    have he' (u : MvPolynomial (Slot B) (ZMod p)) :
        aeval (fun j => Option.elim j (C (W.base x) + X none) (fun v => X (some v)))
            (aeval path u) =
          aeval change (aeval (o.point (Unitriangular.map (Polynomial.evalRingHom x) g)) u) := by
      simp only [← AlgHom.comp_apply, comp_aeval, he]
    simp only [he']
    refine o.change_mem q _ _ change hc _ ?_
    rw [weight_option, add_mul, add_mul, add_comm (_ * _ * _)]
    apply add_le_add _ m.property
    calc
      (e0 : ℝ) ≤ ((h : ℝ) + 1) * (p : ℝ)^(s-1) := by exact_mod_cast hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
theorem packetSpan_interpolate (hg : Horizontal B g D) (z : Ambient p B q → ZMod p)
    (hz : z ∈ o.packetSpan q a (Unitriangular.map (Polynomial.evalRingHom t) g)) :
    ∃ w : Ambient p B q → Polynomial (ZMod p),
      (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
      (∀ v, (w v).eval (W.base t) = z v) ∧
      ∀ (x : OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
        (fun v => (Polynomial.taylor (W.base x) (w v)).coeff h)
        ∈ o.packetSpan q (a + σ) (Unitriangular.map (Polynomial.evalRingHom x) g) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact o.gen_interpolates q a σ g D t hg m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x h _ => ?_⟩
    simp only [map_zero, Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w, hd, he, hw⟩ := ih
    obtain ⟨w', hd', he', hw'⟩ := ih'
    refine ⟨fun v => w v + w' v, fun v => ?_, by simp [he, he'], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x h hh) (hw' x h hh)
  | smul r y _ ih =>
    obtain ⟨w, hd, he, hw⟩ := ih
    refine ⟨fun v => r • w v, fun v => ?_, by simp [Polynomial.eval_smul, he], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul, Polynomial.coeff_smul]
      exact Submodule.smul_mem _ r (hw x h hh)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Realization ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
theorem frame_realize {d s p : ℕ} [Fact p.Prime] [NeZero d] [NeZero s]
    {B : Shape d s} (o : Orbit p B) (q : ℕ) (a : ℝ) (hq : d^3 ≤ q)
    (ha : 0 < a) (ha' : a ≤ 1/4) :
    ∃ fr : FrameData o q a, Supports B fr.packet a q := by
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  obtain ⟨fr⟩ := o.exists_frameData q a ha.le ha1
  refine ⟨fr, {
    dim := Ambient.dim p ha ha1 hq
    pop := Ambient.pop p
    curve := ?_
  }⟩
  intro σ hσ hσ' hq'
  refine ⟨o.packetSpan q (a + σ), ?_, ?_, ?_⟩
  · intro g
    change LinearMap.range (fr.frame g).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact o.packetSpan_mono q g (le_add_of_nonneg_right hσ.le)
      (o.frame_col_mem q a g fr b)
  · intro g
    exact (Nat.cast_le.mpr (o.finrank_packetSpan_le q (a + σ) g)).trans
      (Aperture.grow p ha hσ hσ' hq')
  · intro g D hg t b
    exact o.packetSpan_interpolate q a σ g D t hg _ (o.frame_col_mem q a _ fr b)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Block ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
section
open Finsupp
variable {ι σ M N : Type*}
section
variable [Finite ι] [AddCommMonoid M]
public def joinAddEquiv : (ι → σ →₀ M) ≃+ ((ι × σ) →₀ M) :=
  addEquivFunOnFinite.symm.trans curryAddEquiv.symm
@[simp] theorem joinAddEquiv_apply (f : ι → σ →₀ M) (x : ι × σ) :
    joinAddEquiv f x = f x.1 x.2 := rfl
@[simp] theorem curry_joinAddEquiv (f : ι → σ →₀ M) (i : ι) :
    (joinAddEquiv f).curry i = f i := by
  ext; rfl
@[simp] theorem joinAddEquiv_curry (f : (ι × σ) →₀ M) :
    joinAddEquiv f.curry = f := by
  ext; rfl
end
variable [Fintype ι]
theorem sum_mapDomain_mk [AddCommMonoid M] (f : ι → σ →₀ M) :
    ∑ i, mapDomain (Prod.mk i) (f i) = joinAddEquiv f := by
  ext ⟨i, j⟩
  rw [finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact mapDomain_apply (Prod.mk_right_injective i) _ _
  · rintro k _ h
    apply mapDomain_of_notMem_range
    rintro ⟨_, he⟩
    exact h (congrArg Prod.fst he)
theorem weight_eq_sum_curry [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : (ι × σ) →₀ M) :
    weight w f = ∑ i, weight (fun x => w (i, x)) (f.curry i) := by
  have h := f.sum_curry_index (fun i x c => c • w (i, x))
  rw [sum_fintype _ _ (by simp)] at h
  simpa only [Prod.mk.eta, weight_apply] using h.symm
theorem weight_joinAddEquiv [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : ι → σ →₀ M) :
    weight w (joinAddEquiv f) = ∑ i, weight (fun x => w (i, x)) (f i) := by
  rw [weight_eq_sum_curry]
  simp
end
open MvPolynomial
variable {ι σ R : Type*} [CommSemiring R]
variable [Fintype ι]
theorem prod_rename_monomial (d : ι → σ →₀ ℕ) (a : ι → R) :
    ∏ i, rename (Prod.mk i) (monomial (d i) (a i)) =
      monomial (joinAddEquiv d) (∏ i, a i) := by
  simp only [rename_monomial, ← monomial_sum_prod, sum_mapDomain_mk]
theorem coeff_prod_rename (f : ι → MvPolynomial σ R) (d : ι → σ →₀ ℕ) :
    (∏ i, rename (Prod.mk i) (f i)).coeff (joinAddEquiv d) = ∏ i, (f i).coeff (d i) := by
  classical
  have expand (i : ι) : rename (Prod.mk i) (f i) =
      ∑ m ∈ (f i).support, rename (Prod.mk i) (monomial m ((f i).coeff m)) := by
    conv_lhs => rw [(f i).as_sum, map_sum]
  simp only [expand, Finset.prod_univ_sum, prod_rename_monomial, coeff_sum,
    coeff_monomial, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, mem_support_iff, not_forall, not_not] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix Function
variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}
public def piKVec [CommMonoid R] (v : ∀ i, μ i → R) (x : ∀ i, μ i) : R :=
  ∏ i, v i (x i)
section
variable [CommMonoid R]
theorem piKVec_apply (v : ∀ i, μ i → R) (x : ∀ i, μ i) :
    piKVec v x = ∏ i, v i (x i) := rfl
theorem piKVec_mul (v w : ∀ i, μ i → R) :
    piKVec (fun i => v i * w i) = piKVec v * piKVec w := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_row (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).row x = piKVec (fun i => (A i).row (x i)) := rfl
theorem piKronecker_col (A : ∀ i, Matrix (μ i) (ν i) R) (x) :
    (piKronecker A).col x = piKVec (fun i => (A i).col (x i)) := rfl
theorem piKronecker_transpose (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᵀ) = (piKronecker A)ᵀ := rfl
theorem piKronecker_vecMulVec (v : ∀ i, μ i → R) (w : ∀ i, ν i → R) :
    piKronecker (fun i => vecMulVec (v i) (w i)) = vecMulVec (piKVec v) (piKVec w) := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul (c : ι → R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c i • v i) = (∏ i, c i) • piKVec v := by
  funext
  exact Finset.prod_mul_distrib
theorem piKronecker_smul (c : ι → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c i • A i) = (∏ i, c i) • piKronecker A := by
  ext
  exact Finset.prod_mul_distrib
theorem piKVec_smul_const (c : R) (v : ∀ i, μ i → R) :
    piKVec (fun i => c • v i) = (c ^ Fintype.card ι) • piKVec v := by
  rw [piKVec_smul, Finset.prod_const, Finset.card_univ]
theorem piKronecker_smul_const (c : R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => c • A i) = (c ^ Fintype.card ι) • piKronecker A := by
  rw [piKronecker_smul, Finset.prod_const, Finset.card_univ]
theorem piKVec_star [StarMul R] (v : ∀ i, μ i → R) :
    piKVec (fun i => star (v i)) = star (piKVec v) := by
  funext
  exact (star_prod _ _).symm
theorem piKronecker_conjTranspose [StarMul R] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker (fun i => (A i)ᴴ) = (piKronecker A)ᴴ := by
  ext
  exact (star_prod _ _).symm
theorem piKVec_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (v : ∀ i, μ i → R) (f : F) :
    piKVec (fun i => f ∘ v i) = f ∘ piKVec v := by
  funext
  exact (map_prod f _ _).symm
theorem piKronecker_map [CommMonoid S] {F : Type*} [FunLike F R S] [MonoidHomClass F R S]
    (A : ∀ i, Matrix (μ i) (ν i) R) (f : F) :
    piKronecker (fun i => (A i).map f) = (piKronecker A).map f := by
  ext
  exact (map_prod f _ _).symm
theorem piKVec_comp (v : ∀ i, μ i → R) (f : ∀ i, ν i → μ i) :
    piKVec (fun i => v i ∘ f i) = (piKVec v) ∘ (fun x i => f i (x i)) := rfl
theorem piKronecker_submatrix {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (f : ∀ i, μ' i → μ i) (g : ∀ i, ν' i → ν i) :
    piKronecker (fun i => (A i).submatrix (f i) (g i)) =
      (piKronecker A).submatrix (fun x i => f i (x i)) (fun x i => g i (x i)) := rfl
theorem piKronecker_reindex {μ' ν' : ι → Type*} (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ∀ i, μ i ≃ μ' i) (e' : ∀ i, ν i ≃ ν' i) :
    piKronecker (fun i => reindex (e i) (e' i) (A i)) =
      reindex (Equiv.piCongrRight e) (Equiv.piCongrRight e') (piKronecker A) := rfl
theorem piKVec_equiv {ι' : Type*} [Fintype ι'] (v : ∀ i, μ i → R) (e : ι' ≃ ι) :
    piKVec (fun i => v (e i)) = (piKVec v) ∘ e.piCongrLeft μ := by
  funext x
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  rw [Function.comp_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => v i (x i))
theorem piKronecker_equiv {ι' : Type*} [Fintype ι'] (A : ∀ i, Matrix (μ i) (ν i) R)
    (e : ι' ≃ ι) :
    piKronecker (fun i => A (e i)) =
      (piKronecker A).submatrix (e.piCongrLeft μ) (e.piCongrLeft ν) := by
  ext x y
  obtain ⟨x, rfl⟩ := (e.piCongrLeft μ).symm.surjective x
  obtain ⟨y, rfl⟩ := (e.piCongrLeft ν).symm.surjective y
  rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact e.prod_comp (fun i => A i (x i) (y i))
theorem piKVec_unique [Unique ι] (v : ∀ i, μ i → R) :
    piKVec v = v default ∘ Equiv.piUnique μ := by
  funext
  exact Fintype.prod_unique _
theorem piKronecker_unique [Unique ι] (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A = (A default).submatrix (Equiv.piUnique μ) (Equiv.piUnique ν) := by
  ext
  exact Fintype.prod_unique _
theorem piKVec_sum_type {ι' : Type*} [Fintype ι'] {μ : ι ⊕ ι' → Type*}
    (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i => v (.inl i)) (fun i => x (.inl i)) *
      piKVec (fun i => v (.inr i)) (fun i => x (.inr i)) :=
  Fintype.prod_sum_type _
theorem piKronecker_sum_type {ι' : Type*} [Fintype ι'] {μ ν : ι ⊕ ι' → Type*}
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i => A (.inl i)))
        (piKronecker (fun i => A (.inr i)))).submatrix
          (Equiv.sumPiEquivProdPi μ) (Equiv.sumPiEquivProdPi ν) := by
  ext
  exact Fintype.prod_sum_type _
theorem piKVec_subtype (p : ι → Prop) [DecidablePred p] (v : ∀ i, μ i → R) (x) :
    piKVec v x =
      piKVec (fun i : {i // p i} => v i) (fun i => x i) *
      piKVec (fun i : {i // ¬ p i} => v i) (fun i => x i) :=
  (Fintype.prod_subtype_mul_prod_subtype p _).symm
theorem piKronecker_subtype (p : ι → Prop) [DecidablePred p]
    (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKronecker A =
      (kronecker (piKronecker (fun i : {i // p i} => A i))
        (piKronecker (fun i : {i // ¬ p i} => A i))).submatrix
          (Equiv.piEquivPiSubtypeProd p μ) (Equiv.piEquivPiSubtypeProd p ν) := by
  ext
  exact (Fintype.prod_subtype_mul_prod_subtype p _).symm
variable [DecidableEq ι]
theorem piKVec_split (v : ∀ i, μ i → R) (i) (x) :
    piKVec v x = v i (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKronecker_split (A : ∀ i, Matrix (μ i) (ν i) R) (i) :
    piKronecker A =
      (kronecker (A i) (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  ext
  exact Fintype.prod_eq_mul_prod_subtype_ne _ i
theorem piKVec_update (v : ∀ i, μ i → R) (i w) (x) :
    piKVec (update v i w) x = w (x i) * piKVec (fun j : {j // j ≠ i} => v j) (fun j => x j) := by
  rw [piKVec_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update v i w j) = (fun j : {j // j ≠ i} => v j) from
      funext fun j => update_of_ne j.prop ..]
theorem piKronecker_update (A : ∀ i, Matrix (μ i) (ν i) R) (i B) :
    piKronecker (update A i B) =
      (kronecker B (piKronecker (fun j : {j // j ≠ i} => A j))).submatrix
        (Equiv.piSplitAt i μ) (Equiv.piSplitAt i ν) := by
  rw [piKronecker_split _ i, update_self,
    show (fun j : {j // j ≠ i} => update A i B j) = (fun j : {j // j ≠ i} => A j) from
      funext fun j => update_of_ne j.prop ..]
end
section
variable [CommMonoidWithZero R]
theorem piKVec_eq_zero (v : ∀ i, μ i → R) {i} (h : v i = 0) : piKVec v = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrFun h (x i))
theorem piKronecker_eq_zero (A : ∀ i, Matrix (μ i) (ν i) R) {i} (h : A i = 0) :
    piKronecker A = 0 := by
  ext x y
  exact Finset.prod_eq_zero (Finset.mem_univ i) (congrArg (fun M => M (x i) (y i)) h)
theorem piKVec_single [∀ i, DecidableEq (μ i)] (x : ∀ i, μ i) (c : ι → R) :
    piKVec (μ := μ) (fun i => Pi.single (x i) (c i)) = Pi.single x (∏ i, c i) := by
  funext
  simp only [piKVec_apply, Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff]
@[simp] theorem piKVec_one : piKVec (fun _ => 1 : ∀ i, μ i → R) = 1 := by
  funext
  exact Finset.prod_const_one
theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]
@[simp] theorem piKronecker_one [∀ i, DecidableEq (μ i)] :
    piKronecker (fun i => (1 : Matrix (μ i) (μ i) R)) = 1 := by
  ext
  simp only [piKronecker_apply, Matrix.one_apply, Fintype.prod_ite_zero, ← funext_iff,
    Finset.prod_const_one]
end
section
variable [CommSemiring R]
public def piKVecMulti : MultilinearMap R (fun i => μ i → R) ((∀ i, μ i) → R) where
  toFun := piKVec
  map_update_add' _ _ _ _ := by
    funext
    simp only [Pi.add_apply, piKVec_update, add_mul]
  map_update_smul' _ _ _ _ := by
    funext
    simp only [Pi.smul_apply, piKVec_update, smul_mul_assoc]
theorem piKVecMulti_apply (v : ∀ i, μ i → R) : piKVecMulti v = piKVec v := rfl
public def piKroneckerMulti : MultilinearMap R (fun i => Matrix (μ i) (ν i) R)
    (Matrix (∀ i, μ i) (∀ i, ν i) R) where
  toFun := piKronecker
  map_update_add' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact add_mul _ _ _
  map_update_smul' _ _ _ _ := by
    simp only [piKronecker_update]
    ext
    exact mul_assoc _ _ _
theorem piKroneckerMulti_apply (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKroneckerMulti A = piKronecker A := rfl
variable [DecidableEq ι]
theorem piKVec_dotProduct [∀ i, Fintype (μ i)] (v w : ∀ i, μ i → R) :
    piKVec v ⬝ᵥ piKVec w = ∏ i, v i ⬝ᵥ w i := by
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib, piKVec_apply]
theorem piKronecker_mulVec [∀ i, Fintype (ν i)]
    (A : ∀ i, Matrix (μ i) (ν i) R) (v : ∀ i, ν i → R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i) := by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v
theorem piKronecker_vecMul [∀ i, Fintype (μ i)]
    (v : ∀ i, μ i → R) (A : ∀ i, Matrix (μ i) (ν i) R) :
    piKVec v ᵥ* piKronecker A = piKVec (fun i => v i ᵥ* A i) := by
  funext x
  exact piKVec_dotProduct v (fun i j => A i j (x i))
theorem piKronecker_mul [∀ i, Fintype (ν i)] (A : ∀ i, Matrix (μ i) (ν i) R)
    (B : ∀ i, Matrix (ν i) (κ i) R) :
    piKronecker (fun i => A i * B i) = piKronecker A * piKronecker B := by
  ext x y
  exact (piKVec_dotProduct (fun i => A i (x i)) (fun i j => B i j (y i))).symm
variable [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
public def piKroneckerHom : (∀ i, Matrix (μ i) (μ i) R) →*
    Matrix (∀ i, μ i) (∀ i, μ i) R where
  toFun := piKronecker
  map_one' := piKronecker_one
  map_mul' := piKronecker_mul
theorem piKroneckerHom_apply (A : ∀ i, Matrix (μ i) (μ i) R) :
    piKroneckerHom A = piKronecker A := rfl
theorem piKronecker_pow (A : ∀ i, Matrix (μ i) (μ i) R) (n : ℕ) :
    piKronecker (fun i => A i ^ n) = piKronecker A ^ n :=
  map_pow piKroneckerHom A n
theorem isUnit_piKronecker {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    IsUnit (piKronecker A) :=
  (show IsUnit A from Pi.isUnit_iff.mpr hA).map piKroneckerHom
end
theorem piKronecker_inv [CommRing R] [DecidableEq ι] [∀ i, Fintype (μ i)]
    [∀ i, DecidableEq (μ i)] {A : ∀ i, Matrix (μ i) (μ i) R} (hA : ∀ i, IsUnit (A i)) :
    piKronecker (fun i => (A i)⁻¹) = (piKronecker A)⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← piKronecker_mul, ← piKronecker_one]
  congr 1
  funext i
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hA i))
section Tensor
open Module PiTensorProduct
variable [CommSemiring R]
variable {M N : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (N i)]
  [∀ i, Module R (M i)] [∀ i, Module R (N i)]
theorem piKVec_repr (b : ∀ i, Basis (μ i) R (M i)) (x : ∀ i, M i) :
    piKVec (fun i => ⇑((b i).repr (x i))) =
      (Basis.piTensorProduct b).repr (PiTensorProduct.tprod R x) := by
  funext
  exact (Basis.piTensorProduct_repr_tprod_apply b x _).symm
theorem piKronecker_toMatrix [DecidableEq ι] [∀ i, Fintype (μ i)] [∀ i, DecidableEq (μ i)]
    [∀ i, Finite (ν i)] (b : ∀ i, Basis (μ i) R (M i)) (c : ∀ i, Basis (ν i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    piKronecker (fun i => LinearMap.toMatrix (b i) (c i) (f i)) =
      LinearMap.toMatrix (Basis.piTensorProduct b) (Basis.piTensorProduct c)
        (PiTensorProduct.map f) := by
  ext
  simp only [piKronecker_apply, LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
variable [∀ i, Finite (μ i)]
public def piKVecEquiv :
    (PiTensorProduct R (fun i => μ i → R)) ≃ₗ[R] ((∀ i, μ i) → R) :=
  (Basis.piTensorProduct (fun i => Pi.basisFun R (μ i))).equivFun
theorem piKVecEquiv_tprod (v : ∀ i, μ i → R) :
    piKVecEquiv (PiTensorProduct.tprod R v) = piKVec v := by
  rw [piKVecEquiv, Basis.equivFun_apply]
  funext
  simp only [Basis.piTensorProduct_repr_tprod_apply, Pi.basisFun_repr, piKVec_apply]
theorem piKVecEquiv_symm_piKVec (v : ∀ i, μ i → R) :
    piKVecEquiv.symm (piKVec v) = PiTensorProduct.tprod R v := by
  rw [← piKVecEquiv_tprod, LinearEquiv.symm_apply_apply]
variable {E : Type*} [AddCommMonoid E] [Module R E]
public def piKVecLift : MultilinearMap R (fun i => μ i → R) E ≃ₗ[R] (((∀ i, μ i) → R) →ₗ[R] E) :=
  PiTensorProduct.lift.trans (piKVecEquiv.arrowCongr (LinearEquiv.refl _ _))
theorem piKVecLift_piKVec (f : MultilinearMap R (fun i => μ i → R) E) (v : ∀ i, μ i → R) :
    piKVecLift f (piKVec v) = f v := by
  change PiTensorProduct.lift f (piKVecEquiv.symm _) = _
  rw [piKVecEquiv_symm_piKVec, PiTensorProduct.lift.tprod]
theorem piKVecLift_symm_apply (f : ((∀ i, μ i) → R) →ₗ[R] E) (v : ∀ i, μ i → R) :
    piKVecLift.symm f v = f (piKVec v) := by
  rw [← piKVecLift_piKVec, LinearEquiv.apply_symm_apply]
theorem piKVec_ext {f g : ((∀ i, μ i) → R) →ₗ[R] E}
    (h : ∀ v, f (piKVec v) = g (piKVec v)) : f = g := by
  apply piKVecLift.symm.injective
  exact MultilinearMap.ext fun v => by rw [piKVecLift_symm_apply, piKVecLift_symm_apply, h]
theorem piKVec_basisFun (x : ∀ i, μ i) :
    piKVec (fun i => Pi.basisFun R _ (x i)) = Pi.basisFun R _ x := by
  classical
  simp [Pi.basisFun_apply, piKVec_single]
theorem span_piKVec :
    Submodule.span R (Set.range (piKVec (μ := μ) (R := R))) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun R _).span_eq]
  exact Submodule.span_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, piKVec_basisFun x⟩)
theorem piKVec_induction {motive : ((∀ i, μ i) → R) → Prop} (x : (∀ i, μ i) → R)
    (pure : ∀ v, motive (piKVec v))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x)) :
    motive x :=
  Submodule.span_induction (p := fun x _ => motive x)
    (by rintro _ ⟨v, rfl⟩; exact pure v)
    zero (fun x y _ _ => add x y) (fun c x _ => smul c x)
    (show x ∈ Submodule.span R (Set.range piKVec) by rw [span_piKVec]; trivial)
end Tensor
end OAI.NumberTheory.Transcendence.MatrixApprox
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Inflate ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Matrix Kronecker
variable {ι V σ k : Type*} [CommRing k]
public def inBlocks (f : ι → σ → MvPolynomial σ k) :
    MvPolynomial (ι × σ) k →ₐ[k] MvPolynomial (ι × σ) k :=
  aeval fun x => rename (Prod.mk x.1) (f x.1 x.2)
theorem inBlocks_rename (f : ι → σ → MvPolynomial σ k) (i : ι) (g : MvPolynomial σ k) :
    inBlocks f (rename (Prod.mk i) g) = rename (Prod.mk i) (aeval (f i) g) := by
  rw [inBlocks, aeval_rename, ← AlgHom.comp_apply, comp_aeval]
  rfl
public def substMatrix (addr : V → σ →₀ ℕ) (f : σ → MvPolynomial σ k) : Matrix V V k :=
  Matrix.of fun v w => (aeval f (monomial (addr v) (1 : k))).coeff (addr w)
variable [Fintype ι]
public def joint (addr : V → σ →₀ ℕ) (v : ι → V) : (ι × σ) →₀ ℕ :=
  joinAddEquiv (addr ∘ v)
theorem joint_injective {addr : V → σ →₀ ℕ} (ha : Function.Injective addr) :
    Function.Injective (joint (ι := ι) addr) :=
  joinAddEquiv.injective.comp (Function.Injective.comp_left ha)
theorem jointAction (addr : V → σ →₀ ℕ) (f : ι → σ → MvPolynomial σ k)
    (v w : ι → V) :
    (inBlocks f (monomial (joint addr v) 1)).coeff (joint addr w) =
      piKronecker (fun i => substMatrix addr (f i)) v w := by
  have h := prod_rename_monomial (addr ∘ v) (fun _ => (1:k))
  rw [Finset.prod_const_one] at h
  simp only [joint, ← h, map_prod, inBlocks_rename, coeff_prod_rename]
  rfl
public def coeffRow (addr : V → σ →₀ ℕ) (g : MvPolynomial (ι × σ) k) (v : ι → V) : k :=
  g.coeff (joint addr v)
private theorem coeffRow_sub (addr : V → σ →₀ ℕ) (g h : MvPolynomial (ι × σ) k) :
    coeffRow addr (g - h) = coeffRow addr g - coeffRow addr h := by
  funext v
  simp [coeffRow]
variable [DecidableEq ι] [Fintype V]
private theorem sum_joint {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr)) :
    g = ∑ v, C (coeffRow addr g v) * monomial (joint addr v) 1 := by
  classical
  conv_lhs => rw [g.as_sum]
  have sub : g.support ⊆ Finset.univ.image (joint addr) := by
    intro m hm
    obtain ⟨v, rfl⟩ := hg m hm
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_subset sub, Finset.sum_image (joint_injective ha).injOn]
  · simp only [coeffRow, C_mul_monomial, mul_one]
  · intro m _ hm
    simp [MvPolynomial.notMem_support_iff.mp hm]
theorem coeffRow_translate {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (f : ι → σ → MvPolynomial σ k)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr)) :
    coeffRow addr (inBlocks f g) =
      coeffRow addr g ᵥ* piKronecker (fun i => substMatrix addr (f i)) := by
  conv_lhs => rw [sum_joint ha g hg]
  funext w
  simp only [coeffRow, map_sum, map_mul, algHom_C, MvPolynomial.algebraMap_eq,
    coeff_sum, coeff_C_mul, jointAction]
  rfl
variable {B R D : Type*}
private theorem pairing_zero {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (f : ι → σ → MvPolynomial σ k) (P Q : ι → Matrix V B k)
    (hP : ∀ i, P i = substMatrix addr (f i) * Q i)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr))
    (hzero : ∀ v b, piKronecker Q v b ≠ 0 →
      (inBlocks f g).coeff (joint addr v) = 0) :
    coeffRow addr g ᵥ* piKronecker P = 0 := by
  rw [funext hP, piKronecker_mul, ← Matrix.vecMul_vecMul, ← coeffRow_translate ha f g hg]
  funext b
  refine Finset.sum_eq_zero fun v _ => ?_
  change coeff _ _ * piKronecker Q v b = 0
  by_cases h : piKronecker Q v b = 0
  · rw [h, mul_zero]
  · rw [hzero v b h, zero_mul]
public def testMonomial (addr : V → σ →₀ ℕ) (incl : B → V) (b : ι → B) :
    MvPolynomial (ι × σ) k :=
  monomial (joint addr (incl ∘ b)) 1
public def inflate (addr : V → σ →₀ ℕ) (incl : B → V)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) :
    Matrix ((ι → B) × D) ((ι → V) × R) k :=
  Matrix.of fun x y => coeffRow addr (testMonomial addr incl x.1 * F x.2 y.2) y.1
private theorem pairing_test [DecidableEq V] {addr : V → σ →₀ ℕ}
    (ha : Function.Injective addr) (incl : B → V) (proj : Matrix B V k)
    (hp : ∀ b v, proj b v = if incl b = v then 1 else 0)
    (P : ι → Matrix V B k) (b c : ι → B) (t : k) :
    (coeffRow addr (testMonomial addr incl b * C t) ᵥ* piKronecker P) c =
      piKronecker (fun i => proj * P i) b c * t := by
  classical
  rw [mul_comm _ (C t), testMonomial, C_mul_monomial, mul_one]
  simp [Matrix.vecMul, dotProduct, coeffRow, coeff_monomial, (joint_injective (ι := ι) ha).eq_iff,
    piKronecker_apply, Matrix.mul_apply, hp, mul_comm t]
variable [Fintype R]
private theorem pairing_product (addr : V → σ →₀ ℕ) (incl : B → V)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) (S : Matrix R D k) (P : ι → Matrix V B k)
    (b c : ι → B) (d d' : D) :
    (coeffRow addr (testMonomial addr incl b * (F * S.map (C (σ := ι × σ))) d d')
      ᵥ* piKronecker P) c =
      (inflate addr incl F * (piKronecker P ⊗ₖ S)) (b, d) (c, d') := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum, Fintype.sum_prod_type,
    Matrix.vecMul, dotProduct, inflate, Matrix.of_apply, coeffRow, coeff_sum, Finset.sum_mul,
    Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_assoc, mul_comm _ (C (S r d')), coeff_C_mul]
  ac_rfl
theorem inflate_correct [DecidableEq V] {addr : V → σ →₀ ℕ}
    (ha : Function.Injective addr) (incl : B → V) (proj : Matrix B V k)
    (hp : ∀ b v, proj b v = if incl b = v then 1 else 0)
    (f : ι → σ → MvPolynomial σ k)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) (S : Matrix R D k) (target : Matrix D D k)
    (P Q : ι → Matrix V B k)
    (hP : ∀ i, P i = substMatrix addr (f i) * Q i)
    (h : ∀ (b : ι → B) (d d' : D),
      let g := testMonomial addr incl b *
        ((F * S.map (C (σ := ι × σ))) d d' - C (target d d'))
      (∀ m ∈ g.support, m ∈ Set.range (joint addr)) ∧
      ∀ v c, piKronecker Q v c ≠ 0 → (inBlocks f g).coeff (joint addr v) = 0) :
    inflate addr incl F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun i => proj * P i) ⊗ₖ target := by
  ext ⟨b, d⟩ ⟨c, d'⟩
  rw [← pairing_product, Matrix.kronecker_apply, ← pairing_test ha incl proj hp]
  obtain ⟨hs, hz⟩ := h b d d'
  have H := pairing_zero ha f P Q hP _ hs hz
  rw [mul_sub, coeffRow_sub, Matrix.sub_vecMul, sub_eq_zero] at H
  exact congrFun H c
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.ProbeIdentities ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Decoder (inflate testMonomial joint inBlocks inflate_correct)
open OAI.NumberTheory.ABC.Decoder
  (weight_eq_sum_curry curry_joinAddEquiv joinAddEquiv_curry weight_joinAddEquiv)
open OAI.NumberTheory.ABC Witt Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {d s p q n : ℕ} {B : Shape d s} {a : ℝ}
public def channelWt (p : ℕ) (i : Fin n) (x : Fin n × Slot B) : ℝ :=
  if x.1 = i then carnot p x.2 else 0
theorem weight_channelWt (i : Fin n) (m : (Fin n × Slot B) →₀ ℕ) :
    weight (channelWt p i) m = weight (carnot p) (m.curry i) := by
  rw [weight_eq_sum_curry, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [channelWt]
  · intro j _ hj
    simp [channelWt, hj, weight_apply]
private theorem test_deg (ha : a ≤ 1) (b : Fin n → Aperture p B q a) (i : Fin n) :
    Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1))
      (testMonomial (k := ZMod p) Subtype.val (Aperture.embed ha) b) := by
  apply Deg.monomial
  rw [weight_channelWt, joint, curry_joinAddEquiv]
  exact (b i).carnot_le ha
private theorem support_tested (ha : a ≤ 1) (b : Fin n → Aperture p B q a)
    {f : MvPolynomial (Fin n × Slot B) (ZMod p)}
    (hf : ∀ i, Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1)) f) :
    ∀ m ∈ (testMonomial Subtype.val (Aperture.embed ha) b * f).support,
      m ∈ Set.range (joint (Subtype.val : Ambient p B q → _)) := by
  intro m hm
  refine ⟨fun i => ⟨m.curry i, ?_⟩, joinAddEquiv_curry _⟩
  rw [← weight_channelWt i m]
  refine ((test_deg ha b i).mul (hf i) m hm).trans ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  gcongr
  norm_num
private theorem joint_budget (ha : 0 ≤ a) {β : ℝ}
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (v : Fin n → Ambient p B q)
    (hv : ∀ j ∉ J, weight (smallWt p) (v j).val ≤ a * q * (p : ℝ)^(s-1)) :
    weight (fun x => smallWt p x.2) (joint Subtype.val v) ≤
      (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ)^(s-1) := by
  let aperture := a * q * (p : ℝ)^(s-1)
  let cutoff := 4 * (d : ℝ)^2 * q * (p : ℝ)^(s-1)
  have ha' : 0 ≤ aperture := by dsimp [aperture]; positivity
  rw [joint, weight_joinAddEquiv]
  calc
    _ ≤ ∑ j, (aperture + if j ∈ J then cutoff else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · exact (weight_smallWt_le p (v j).val).trans
          ((v j).property.trans (le_add_of_nonneg_left ha'))
      · rw [add_zero]
        exact hv j ‹_›
    _ = n * aperture + J.card * cutoff := by
      simp [Finset.sum_add_distrib]
    _ ≤ n * aperture + β * n * cutoff := by
      have : 0 ≤ cutoff := by dsimp [cutoff]; positivity
      gcongr
    _ = _ := by dsimp [aperture, cutoff]; ring
variable [Fact p.Prime] [NeZero d] [NeZero s] {o : Orbit p B}
variable {Row Col : Type*} [Fintype Row] {β radius : ℝ}
public def Residual (q : ℕ) (o : Orbit p B) (g : Fin n → Reduct d s p) (radius : ℝ)
    (f : MvPolynomial (Fin n × Slot B) (ZMod p)) : Prop :=
  (∀ i, Deg (channelWt p i) ((d : ℝ)^2 * q * (p : ℝ)^(s-1)) f) ∧
  High (fun x => smallWt p x.2) radius
    (inBlocks (fun j => o.point (g j)) f)
theorem readJets (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hr : (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ)^(s-1) ≤ radius)
    (g : Fin n → Reduct d s p)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot B) (ZMod p)))
    (S : Matrix Row Col (ZMod p)) (target : Matrix Col Col (ZMod p))
    (P : Fin n → Matrix (Ambient p B q) (Aperture p B q a) (ZMod p))
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (hP : ∀ j ∉ J, P j = fr.frame (g j))
    (h : ∀ e0 e0', Residual q o g radius
      ((F * S.map (C (σ := Fin n × Slot B))) e0 e0' - C (target e0 e0'))) :
    inflate Subtype.val (Aperture.embed (p := p) (B := B) (q := q) ha') F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun j => testProj p B q a * P j) ⊗ₖ target := by
  choose Q hQ hgood using fun j => fr.liftAmbient (g j) (P j)
  refine inflate_correct Subtype.val_injective _ _ (testProj_apply ha')
    (fun j => o.point (g j)) F S target P Q ?_ ?_
  · exact hQ
  intro b e0 e0'
  refine ⟨support_tested ha' b (h e0 e0').1, ?_⟩
  intro v c nz
  rw [piKronecker_apply, Finset.prod_ne_zero_iff] at nz
  rw [map_mul]
  apply ((h e0 e0').2.mul_left (fun x => smallWt_nonneg ..)).coeff_eq_zero
  refine (joint_budget ha J hJ v ?_).trans hr
  intro j hj
  exact le_of_not_gt fun hx =>
    nz j (Finset.mem_univ j) (hgood j (hP j hj) (v j) hx (c j))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Polarization ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Decoder (central inBlocks inBlocks_rename)
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar
variable {d n p s q : ℕ} {B : Shape d s} [Fact p.Prime]
private def combine (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p)))) (i : Fin n) : W p s (MvPolynomial (Fin n × Slot B) (ZMod p)) :=
  W.map (rename (Prod.mk i)) (θ i)
private theorem combine_deg (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p)))) (hθ : ∀ i, WDeg (carnot p) d (θ i))
    (f : WP (Fin n) s (ZMod p)) (i : Fin n) {e0 : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) e0 f) :
    Deg (channelWt p i) (d * e0) (waeval (combine θ) f) := by
  refine (hf.scaled (Nat.cast_nonneg d)).aeval ?_
  rintro ⟨j, r⟩
  simp only [combine, W.slot_map, Pi.smul_apply, smul_eq_mul]
  split
  next h =>
    subst i
    exact (hθ j r).rename (by simp [channelWt])
  next h =>
    have hx := (hθ j r).scaled (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [zero_mul] at hx
    rw [mul_zero]
    exact hx.rename (by simp [channelWt, h])
private theorem combine_subst (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p))))
    (c : Fin n → Slot B → MvPolynomial (Slot B) (ZMod p)) (i : Fin n) :
    W.map (inBlocks c) (combine θ i) =
      combine (fun j => W.map (aeval (c j)) (θ j)) i := by
  apply W.ext; intro r
  simp only [combine, W.slot_map, inBlocks_rename]
variable [NeZero d] [NeZero s]
private theorem combine_high (o : Orbit p B) (g : Fin n → Reduct d s p)
    (θ : Fin n → (W p s (MvPolynomial (Slot B) (ZMod p)))) (y : Fin n → W p s (ZMod p))
    (hθ : ∀ i, W.map (aeval (o.point (g i))) (θ i) = W.map C (y i) + centerVar p B)
    (f : WP (Fin n) s (ZMod p)) {r : ℝ}
    (hf : Jet y r f 0) :
    High (fun x => smallWt p x.2) r
      (inBlocks (fun i => o.point (g i)) (waeval (combine θ) f)) := by
  let center := combine (fun _ : Fin n => centerVar p B)
  have eq : inBlocks (fun i => o.point (g i)) (waeval (combine θ) f) =
      waeval center (shift y f) := by
    rw [algHom_waeval, waeval_shift]
    apply waeval_congr
    intro i
    rw [combine_subst]
    simp only [center, combine, hθ, map_add]
    congr 1
    apply W.ext; intro j
    simp only [W.slot_map, rename_C, MvPolynomial.algebraMap_eq]
  rw [eq]
  rw [Jet, sub_zero] at hf
  refine hf.aeval ?_
  rintro ⟨i, j⟩
  simp only [center, combine, W.slot_map, centerVar, rename_X]
  exact Low.X le_rfl
variable {σ : Type} [Fintype σ] {D : ℝ}
theorem exists_transfer
    (o : Orbit p B) (mask : Fin n → Reduct d s p)
    (A : Fin n → σ → ℤ) (pol : Polarization A p s D (s * q * (p : ℝ)^(s-1))) :
    ∃ T : WP σ s (ZMod p) →ₗ[ZMod p] (MvPolynomial (Fin n × Slot B) (ZMod p)), T 1 = 1 ∧
      ∀ (z : σ → W p s (ZMod p)) (r : ℝ) (f),
        Deg (wt p) D f →
        Jet z r f 0 →
        Residual q o
          (fun i => mask i * central d (∑ x, (A i x : W p s (ZMod p)) * z x)) r (T f) := by
  choose θ hdeg hcenter using fun i => o.center (mask i)
  refine ⟨(waeval (combine θ)).toLinearMap.comp pol.T, by simp [pol.one], ?_⟩
  intro z r f hD hf
  change Residual _ _ _ _ (waeval (combine θ) (pol.T f))
  constructor
  · intro i
    refine (combine_deg θ hdeg (pol.T f) i (pol.deg f i)).mono ?_
    rw [← mul_assoc, ← mul_assoc, pow_two]
    gcongr
    exact B.le
  · refine combine_high _ _ θ (fun i => ∑ x, (A i x : W p s (ZMod p)) * z x)
      (fun i => hcenter i _) _ ?_
    simpa using (pol.jet hD Deg.zero hf)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Spec ===
section
section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt Polar Filter
public def Packet.Robust {s p : ℕ} [NeZero s] [Fact p.Prime]
    (P : Packet (G s ℤ) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → ℤ} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central s (∑ x, A j x * z i x)))
public def Spec : Prop :=
  ∀ (s : ℕ) [NeZero s], 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ q : ℕ, s^3 ≤ q → ∃ P : PacketSys (G s ℤ),
        P.Strong a q ∧ ∀ (p : ℕ) [Fact p.Prime], (P p).Robust a q
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.JetDecode ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {s p q n : ℕ} {a : ℝ}
public def channelWt (p : ℕ) (i : Fin n) (x : Fin n × Slot s) : ℝ :=
  if x.1 = i then carnot p x.2 else 0
theorem weight_channelWt (i : Fin n) (m : (Fin n × Slot s) →₀ ℕ) :
    weight (channelWt p i) m = weight (carnot p) (m.curry i) := by
  rw [weight_eq_sum_curry, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [channelWt]
  · intro j _ hj
    simp [channelWt, hj, weight_apply]
private theorem test_deg (ha : a ≤ 1) (b : Fin n → Aperture p s q a) (i : Fin n) :
    Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1))
      (testMonomial (k := ZMod p) Subtype.val (Aperture.embed ha) b) := by
  apply Deg.monomial
  rw [weight_channelWt, joint, curry_joinAddEquiv]
  exact (b i).carnot_le ha
private theorem support_tested (ha : a ≤ 1) (b : Fin n → Aperture p s q a)
    {f : MvPolynomial (Fin n × Slot s) (ZMod p)}
    (hf : ∀ i, Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1)) f) :
    ∀ m ∈ (testMonomial Subtype.val (Aperture.embed ha) b * f).support,
      m ∈ Set.range (joint (Subtype.val : Ambient p s q → _)) := by
  intro m hm
  refine ⟨fun i => ⟨m.curry i, ?_⟩, joinAddEquiv_curry _⟩
  rw [← weight_channelWt i m]
  refine ((test_deg ha b i).mul (hf i) m hm).trans ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  gcongr
  norm_num
private theorem joint_budget (ha : 0 ≤ a) {β : ℝ}
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (v : Fin n → Ambient p s q)
    (hv : ∀ j ∉ J, weight (smallWt p) (v j).val ≤ a * q * (p : ℝ)^(s-1)) :
    weight (fun x => smallWt p x.2) (joint Subtype.val v) ≤
      (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ)^(s-1) := by
  let aperture := a * q * (p : ℝ)^(s-1)
  let cutoff := 4 * (s : ℝ)^2 * q * (p : ℝ)^(s-1)
  have ha' : 0 ≤ aperture := by dsimp [aperture]; positivity
  rw [joint, weight_joinAddEquiv]
  calc
    _ ≤ ∑ j, (aperture + if j ∈ J then cutoff else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · exact (weight_smallWt_le p (v j).val).trans
          ((v j).property.trans (le_add_of_nonneg_left ha'))
      · rw [add_zero]
        exact hv j ‹_›
    _ = n * aperture + J.card * cutoff := by
      simp [Finset.sum_add_distrib]
    _ ≤ n * aperture + β * n * cutoff := by
      have : 0 ≤ cutoff := by dsimp [cutoff]; positivity
      gcongr
    _ = _ := by dsimp [aperture, cutoff]; ring
variable [Fact p.Prime] [NeZero s] {o : Orbit p s}
variable {Row Col : Type*} [Fintype Row] {β radius : ℝ}
public def Residual (q : ℕ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (f : MvPolynomial (Fin n × Slot s) (ZMod p)) : Prop :=
  (∀ i, Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1)) f) ∧
  High (fun x => smallWt p x.2) radius
    (inBlocks (fun j => o.point (g j)) f)
theorem readJets (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hr : (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ)^(s-1) ≤ radius)
    (g : Fin n → G s ℤ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p)))
    (S : Matrix Row Col (ZMod p)) (target : Matrix Col Col (ZMod p))
    (P : Fin n → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p))
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (hP : ∀ j ∉ J, P j = fr.frame (g j))
    (h : ∀ d d', Residual q o g radius
      ((F * S.map (C (σ := Fin n × Slot s))) d d' - C (target d d'))) :
    inflate Subtype.val (Aperture.embed (p := p) (s := s) (q := q) ha') F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun j => testProj p s q a * P j) ⊗ₖ target := by
  choose Q hQ hgood using fun j => fr.liftAmbient (g j) (P j)
  refine inflate_correct Subtype.val_injective _ _ (testProj_apply ha')
    (fun j => o.point (g j)) F S target P Q ?_ ?_
  · exact hQ
  intro b d d'
  refine ⟨support_tested ha' b (h d d').1, ?_⟩
  intro v c nz
  change ∏ j, Q j (v j) (c j) ≠ 0 at nz
  rw [Finset.prod_ne_zero_iff] at nz
  rw [map_mul]
  apply ((h d d').2.mul_left (fun x => smallWt_nonneg ..)).coeff_eq_zero
  refine (joint_budget ha J hJ v ?_).trans hr
  intro j hj
  exact le_of_not_gt fun hx =>
    nz j (Finset.mem_univ j) (hgood j (hP j hj) (v j) hx (c j))
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt MvPolynomial Polar
variable {n p s q : ℕ} [Fact p.Prime]
private def combine (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (i : Fin n) : W p s (MvPolynomial (Fin n × Slot s) (ZMod p)) :=
  W.map (rename (Prod.mk i)) (θ i)
private theorem combine_deg (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (hθ : ∀ i, WDeg (carnot p) s (θ i))
    (f : WP (Fin n) s (ZMod p)) (i : Fin n) {d : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) d f) :
    Deg (channelWt p i) (s * d) (waeval (combine θ) f) := by
  refine (hf.scaled (Nat.cast_nonneg s)).aeval ?_
  rintro ⟨j, r⟩
  simp only [combine, W.slot_map, Pi.smul_apply, smul_eq_mul]
  split
  next h =>
    subst i
    exact (hθ j r).rename (by simp [channelWt])
  next h =>
    have hx := (hθ j r).scaled (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [zero_mul] at hx
    rw [mul_zero]
    exact hx.rename (by simp [channelWt, h])
private theorem combine_subst (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p))))
    (c : Fin n → Slot s → MvPolynomial (Slot s) (ZMod p)) (i : Fin n) :
    W.map (inBlocks c) (combine θ i) =
      combine (fun j => W.map (aeval (c j)) (θ j)) i := by
  apply W.ext; intro r
  simp only [combine, W.slot_map, inBlocks_rename]
variable [NeZero s]
private theorem combine_high (o : Orbit p s) (g : Fin n → G s ℤ)
    (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (y : Fin n → ℤ)
    (hθ : ∀ i, W.map (aeval (o.point (g i))) (θ i) = y i + centerVar p s)
    (f : WP (Fin n) s (ZMod p)) {r : ℝ}
    (hf : Jet (fun i => (y i : W p s (ZMod p))) r f 0) :
    High (fun x => smallWt p x.2) r
      (inBlocks (fun i => o.point (g i)) (waeval (combine θ) f)) := by
  let center := combine (fun _ : Fin n => centerVar p s)
  have eq : inBlocks (fun i => o.point (g i)) (waeval (combine θ) f) =
      waeval center (shift (fun i => (y i : W p s (ZMod p))) f) := by
    rw [algHom_waeval, waeval_shift]
    apply waeval_congr
    intro i
    rw [combine_subst]
    simp only [center, combine, hθ, map_add, map_intCast]
  rw [eq]
  rw [Jet, sub_zero] at hf
  refine hf.aeval ?_
  rintro ⟨i, j⟩
  simp only [center, combine, W.slot_map, centerVar, rename_X]
  exact Low.X le_rfl
variable {σ : Type} [Fintype σ] {D : ℝ}
theorem exists_transfer
    (o : Orbit p s) (mask : Fin n → G s ℤ)
    (A : Fin n → σ → ℤ) (pol : Polarization A p s D (s * q * (p : ℝ)^(s-1))) :
    ∃ T : WP σ s (ZMod p) →ₗ[ZMod p] (MvPolynomial (Fin n × Slot s) (ZMod p)), T 1 = 1 ∧
      ∀ (z : σ → ℤ) (r : ℝ) (f),
        Deg (wt p) D f →
        Jet (fun i => (z i : W p s (ZMod p))) r f 0 →
        Residual q o (fun i => mask i * central s (∑ x, A i x * z x)) r (T f) := by
  choose θ hdeg hcenter using fun i => o.center (mask i)
  refine ⟨(waeval (combine θ)).toLinearMap.comp pol.T, by simp [pol.one], ?_⟩
  intro z r f hD hf
  change Residual _ _ _ _ (waeval (combine θ) (pol.T f))
  constructor
  · intro i
    exact (combine_deg θ hdeg (pol.T f) i (pol.deg f i)).mono (le_of_eq (by ring))
  · refine combine_high _ _ θ (fun i => ∑ x, A i x * z x) (fun i => hcenter i _) _ ?_
    simpa using (pol.jet hD Deg.zero hf)
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.ABC.Decoder.Robust ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Witt MvPolynomial Polar OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {Row Col : Type} [Fintype Row]
section
variable {α β k : Type} [CommRing k]
  {T : MvPolynomial α k →ₗ[k] MvPolynomial β k}
theorem transfer_C (hT : T 1 = 1) (c : k) : T (C c) = C c := by
  have : C c = c • (1 : MvPolynomial α k) := by
    rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
  rw [this, map_smul, hT, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
theorem transfer_mul_C (f : MvPolynomial α k) (c : k) :
    T (f * C c) = T f * C c := by
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_comm (C c)] using map_smul T c f
theorem transfer_entry (hT : T 1 = 1)
    (F : Matrix Col Row (MvPolynomial α k)) (S : Matrix Row Col k) (d e : Col) (t : k) :
    T ((F * S.map (C (σ := α))) d e - C t) =
      (F.map T * S.map (C (σ := β))) d e - C t := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sub, transfer_C hT, map_sum, transfer_mul_C]
theorem deg_entry {w : α → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (F : Matrix Col Row (MvPolynomial α k)) (hF : ∀ d r, Deg w D (F d r))
    (S : Matrix Row Col k) (d e : Col) (t : k) :
    Deg w D ((F * S.map (C (σ := α))) d e - C t) := by
  rw [Matrix.mul_apply]
  refine Deg.sub (Deg.sum fun r _ => ?_) (Deg.C hD)
  rw [Matrix.map_apply, mul_comm]
  exact (hF d r).C_mul _
theorem sub_probe (F : Matrix Col Row (MvPolynomial α k)) (S S' : Matrix Row Col k) :
    F * (S - S').map (C (σ := α)) =
      F * S.map (C (σ := α)) - F * S'.map (C (σ := α)) := by
  rw [← Matrix.mul_sub]
  congr 1
  ext; simp
end
variable {s p n q : ℕ} [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → ℤ}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a : ℝ}
public def Reads (q : ℕ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p))) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ d e, Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot s))) d e - C (Y d e))
public def centers (s : ℕ) [NeZero s] (A : Fin n → σ → ℤ) (z : L → σ → ℤ)
    (mask : Fin n → G s ℤ) (i : L) (j : Fin n) : G s ℤ :=
  mask j * central s (∑ x, A j x * z i x)
theorem reads_certificate
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D) (target : L)
    (hcert : HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius)
    (o : Orbit p s) (mask : Fin n → G s ℤ) :
    ∃ F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p)),
      (∀ i alt, Reads q o (centers s A z mask i) radius F (S i first - S i alt) 0) ∧
      Reads q o (centers s A z mask target) radius F (S target first) 1 := by
  obtain ⟨T, hT, ht⟩ := exists_transfer o mask A pol
  obtain ⟨F, hdeg, hdiff, hid⟩ := hcert
  have hdeg' := fun d r => (hdeg d r).mono hd
  refine ⟨F.map T, ?_, ?_⟩
  · intro i alt d e
    rw [← transfer_entry hT]
    refine ht (z i) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    rw [Matrix.zero_apply, map_zero, sub_zero, sub_probe, Matrix.sub_apply, Jet, sub_zero]
    exact hdiff i alt d e
  · intro d e
    rw [← transfer_entry hT]
    refine ht (z target) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    simpa only [Jet, sub_zero, Matrix.one_apply, apply_ite C, map_zero, map_one] using hid d e
variable {o : Orbit p s}
theorem hasDecode_frame
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hcert : ∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius)
    (hD : 0 ≤ D) (hd : degree ≤ D)
    (hr : (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius) :
    HasDecode β S first (testProj p s q a)
      (fun i j mask => fr.frame (mask * central s (∑ x, A j x * z i x))) := by
  intro target mask
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol hD hd target (hcert target) o mask
  refine ⟨inflate Subtype.val (Aperture.embed ha') F, ?_⟩
  intro i P J hJ hP
  constructor
  · intro alt
    rw [readJets fr ha ha' hr (centers s A z mask i) F _ 0 P J hJ hP (hdiff i alt)]
    simp
  · rintro rfl
    exact readJets fr ha ha' hr _ F _ _ P J hJ hP hid
theorem FrameData.robust
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    fr.packet.Robust a q := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pol hcert hD hd _ hr
  exact hasDecode_frame fr ha ha' pol hcert hD hd hr
theorem spec_of_orbit_frame (ho : OrbitStatement) (hf : FrameStatement) : Spec := by
  intro s _ hs a ha ha' q hq
  have both (p : ℕ) [Fact p.Prime] :
      ∃ P : Packet (G s ℤ) p, P.Strong a q ∧ P.Robust a q := by
    obtain ⟨o⟩ := ho p s
    obtain ⟨fr, hfr⟩ := hf p s o q a hs hq ha ha'
    exact ⟨fr.packet, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  choose P hP hd using both
  exact ⟨P, hP, hd⟩
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Decoding ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC (HasCert)
open OAI.NumberTheory.ABC.Decoder (central HasDecode inflate)
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {Row Col : Type} [Fintype Row]
variable {d s p n q : ℕ} {B : Shape d s} [NeZero d] [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → W p s (ZMod p)}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a : ℝ}
private def Reads (q : ℕ) (o : Orbit p B) (g : Fin n → Reduct d s p) (radius : ℝ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot B) (ZMod p))) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ e0 e, Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot B))) e0 e - C (Y e0 e))
private def centers (A : Fin n → σ → ℤ) (z : L → σ → W p s (ZMod p))
    (mask : Fin n → Reduct d s p) (i : L) (j : Fin n) : Reduct d s p :=
  mask j * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)
private theorem reads_certificate
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D) (target : L)
    (hcert : HasCert z S first target degree radius)
    (o : Orbit p B) (mask : Fin n → Reduct d s p) :
    ∃ F : Matrix Col Row (MvPolynomial (Fin n × Slot B) (ZMod p)),
      (∀ i alt, Reads q o (centers A z mask i) radius F (S i first - S i alt) 0) ∧
      Reads q o (centers A z mask target) radius F (S target first) 1 := by
  obtain ⟨T, hT, ht⟩ := exists_transfer o mask A pol
  obtain ⟨F, hdeg, hdiff, hid⟩ := hcert
  have hdeg' := fun e0 r => (hdeg e0 r).mono hd
  refine ⟨F.map T, ?_, ?_⟩
  · intro i alt e0 e
    rw [← OAI.NumberTheory.ABC.Decoder.transfer_entry hT]
    refine ht (z i) _ _ (OAI.NumberTheory.ABC.Decoder.deg_entry hD F hdeg' _ _ _ _) ?_
    rw [Matrix.zero_apply, map_zero, sub_zero, OAI.NumberTheory.ABC.Decoder.sub_probe, Matrix.sub_apply,
      Jet, sub_zero]
    exact hdiff i alt e0 e
  · intro e0 e
    rw [← OAI.NumberTheory.ABC.Decoder.transfer_entry hT]
    refine ht (z target) _ _ (OAI.NumberTheory.ABC.Decoder.deg_entry hD F hdeg' _ _ _ _) ?_
    simpa only [Jet, sub_zero, Matrix.one_apply, apply_ite C, map_zero, map_one] using hid e0 e
variable {o : Orbit p B}
private theorem hasDecode_frame
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hcert : ∀ target, HasCert z S first target degree radius)
    (hD : 0 ≤ D) (hd : degree ≤ D)
    (hr : (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius) :
    HasDecode β S first (testProj p B q a)
      (fun i j mask => fr.frame (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x))) := by
  intro target mask
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol hD hd target (hcert target) o mask
  refine ⟨inflate Subtype.val (Aperture.embed ha') F, ?_⟩
  intro i P J hJ hP
  constructor
  · intro alt
    rw [readJets fr ha ha' hr (centers A z mask i) F _ 0 P J hJ hP (hdiff i alt)]
    simp
  · rintro rfl
    exact readJets fr ha ha' hr _ F _ _ P J hJ hP hid
theorem FrameData.robust
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Robust fr.packet a q := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pol hcert hD hd _ hr
  exact hasDecode_frame fr ha ha' pol hcert hD hd hr
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Existence ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Filter
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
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

-- === MOD: OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open NumberField Filter
open Fintype (card)
open Real (exp log)
public structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) extends ProbeData K σ where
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
  R : Fin σ.N → Fin σ.n → Matrix D D (𝓞 K)
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) (v : InfinitePlace K) : v (R i j y x) ≤ exp (σ.zeta * h i / (4 * σ.n))
namespace Data
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ) : Fintype d.D := d.finD
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ) : DecidableEq d.D := d.decD
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ) : Nonempty d.D := d.inhD
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ) : Fintype d.Minus := d.finMinus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ) : DecidableEq d.Minus := d.decMinus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ) : Nonempty d.Minus := d.inhMinus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ) : Fintype d.Plus := d.finPlus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ) : DecidableEq d.Plus := d.decPlus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ) : Nonempty d.Plus := d.inhPlus
variable {K : Type} [Field K] [NumberField K] {σ : Scale}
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
      ((d.R i j).map red))
  decode : Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : Fintype r.V := r.finV
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : Fintype r.B := r.finB
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : DecidableEq r.V := r.decV
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : DecidableEq r.B := r.decB
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : Nonempty r.V := r.inhV
public instance {K : Type} [Field K] [NumberField K] {σ : Scale} {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : Nonempty r.B := r.inhB
variable (d : Data K σ)
public def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e
public def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i
end Data
public def NoTransport : Prop :=
  ∀ σ, ∃ h₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (d : Data K σ), d.Tall h₀ → ¬d.Decodable
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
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

namespace OAI.JR
public def _milestoneProp_5 : Prop := OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.RobustPacketExistence
end OAI.JR
namespace OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.JR._milestoneProp_5
def H2 : Prop := OAI.JR._milestoneProp_1 → OAI.JR._milestoneProp_2 → OAI.JR._milestoneProp_3 → OAI.JR._milestoneProp_4 → OAI.JR._milestoneProp_5 → ∀ ε > (0 : ℝ), Asymptotics.IsBigO Filter.atTop (fun n => ((Erdos208.erdos208.s (n + 1) : ℝ) - (Erdos208.erdos208.s n : ℝ))) (fun n => (Erdos208.erdos208.s n : ℝ) ^ ε)
theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 => h2 hm1 hm2 hm3 hm4 h1
end OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1
