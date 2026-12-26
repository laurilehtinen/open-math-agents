import OMAReductions.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 0a7d702,
path lean/OAI/NumberTheory/Transcendence/MixedTate, license Apache-2.0) with a brief bridge to FormalConjectures.Wikipedia.RiemannZetaValues.
This closed atomic reduction tree partitions the 649-module (~6.9 MB stripped)
proof of `RiemannZetaValues.irrational_odd` into 19 reductions and 20 leaf proofs,
each <= 460 KB and <= 290 local definitions per reduction.
(All `set_option`, `attribute`, `notation`, `scl`/`GenericPoint`, and
disallowed `@[...]` directives were replaced with plain Lean 4.33.1 proofs.)
-/

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Period ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Matrix
section
variable (K : Type*) [CommRing K] {Ω : Type*} [CommRing Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
public def matrixAlg (p : GL n Ω) : Subalgebra K Ω :=
  Algebra.adjoin K (Set.range (fun i : n × n => p i.1 i.2) ∪
    Set.range (fun i : n × n => (p⁻¹) i.1 i.2))
variable {K} {p : GL n Ω} {A : Subalgebra K Ω}
theorem matrixAlg_le_iff :
    matrixAlg K p ≤ A ↔ (∀ i j, p i j ∈ A) ∧ (∀ i j, (p⁻¹) i j ∈ A) := by
  simp [matrixAlg, Algebra.adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff]
variable (K) (p)
theorem matrixAlg_mem (i j : n) : p i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).1 _ _
theorem matrixAlg_inv_mem (i j : n) : (p⁻¹) i j ∈ matrixAlg K p :=
  (matrixAlg_le_iff.mp le_rfl).2 _ _
@[simp]
theorem matrixAlg_inv : matrixAlg K p⁻¹ = matrixAlg K p := by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff, matrixAlg_le_iff, inv_inv, and_comm]
@[simp]
theorem matrixAlg_one : matrixAlg K (1 : GL n Ω) = ⊥ := by
  apply bot_unique
  rw [matrixAlg_le_iff, inv_one, and_self]
  intro i j
  change (1 : Matrix n n Ω) i j ∈ _
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _
variable {K p}
public def overAlg (hp : matrixAlg K p ≤ A) : GL n A where
  val := of fun i j => ⟨p i j, hp (matrixAlg_mem K p i j)⟩
  inv := of fun i j => ⟨(p⁻¹) i j, hp (matrixAlg_inv_mem K p i j)⟩
  val_inv := by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m := n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one, map_mul]
    exact p.mul_inv
  inv_val := by
    apply (show Function.Injective (A.val.toRingHom.mapMatrix (m := n)) from
      Matrix.map_injective Subtype.val_injective)
    rw [map_one, map_mul]
    exact p.inv_mul
@[simp]
theorem map_overAlg (hp : matrixAlg K p ≤ A) :
    GeneralLinearGroup.map A.val.toRingHom (overAlg hp) = p :=
  Units.ext rfl
theorem matrixAlg_le_iff_mem_range :
    matrixAlg K p ≤ A ↔ p ∈ (GeneralLinearGroup.map A.val.toRingHom).range := by
  refine ⟨fun h => ⟨_, map_overAlg h⟩, ?_⟩
  rintro ⟨q,rfl⟩
  rw [matrixAlg_le_iff, ← map_inv]
  exact ⟨fun i j => (q i j).2, fun i j => ((q⁻¹) i j).2⟩
theorem matrixAlg_mul_le {q : GL n Ω} (hp : matrixAlg K p ≤ A) (hq : matrixAlg K q ≤ A) :
    matrixAlg K (p * q) ≤ A := by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  exact mul_mem hp hq
variable (K) (p)
@[simp]
theorem matrixAlg_glSum (q : GL m Ω) :
    matrixAlg K (glSum (p, q)) = matrixAlg K p ⊔ matrixAlg K q := by
  apply eq_of_forall_ge_iff
  intro A
  rw [sup_le_iff]
  constructor
  · simp only [matrixAlg_le_iff]
    rintro ⟨h,k⟩
    exact ⟨⟨fun i j => h (.inl i) (.inl j), fun i j => k (.inl i) (.inl j)⟩,
      ⟨fun i j => h (.inr i) (.inr j), fun i j => k (.inr i) (.inr j)⟩⟩
  · simp only [matrixAlg_le_iff_mem_range]
    rintro ⟨⟨x,rfl⟩, ⟨y,rfl⟩⟩
    exact ⟨_, map_glSum _ x y⟩
@[simp]
theorem matrixAlg_glDual : matrixAlg K (glDual p) = matrixAlg K p := by
  apply eq_of_forall_ge_iff
  intro A
  rw [matrixAlg_le_iff, matrixAlg_le_iff]
  exact ⟨fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩,
    fun h => ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩⟩
variable {K p}
theorem matrixAlg_glTens_le {q : GL m Ω}
    (hp : matrixAlg K p ≤ A) (hq : matrixAlg K q ≤ A) :
    matrixAlg K (glTens (p, q)) ≤ A := by
  rw [matrixAlg_le_iff_mem_range] at hp hq ⊢
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,rfl⟩ := hq
  exact ⟨_, map_glTens _ x y⟩
end
section
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
theorem matrixAlg_le_toSubalgebra {p : GL n Ω} {F : IntermediateField K Ω} :
    matrixAlg K p ≤ F.toSubalgebra ↔ matrixField K p ≤ F := by
  rw [matrixAlg_le_iff_mem_range, matrixField_le_iff_mem_range]
  rfl
theorem matrixField_le_of_matrixAlg_le {p : GL n Ω} {q : GL m Ω}
    (h : matrixAlg K p ≤ matrixAlg K q) : matrixField K p ≤ matrixField K q :=
  matrixAlg_le_toSubalgebra.mp (h.trans (matrixAlg_le_toSubalgebra.mpr le_rfl))
variable (K)
theorem adjoin_matrixAlg (p : GL n Ω) :
    IntermediateField.adjoin K (matrixAlg K p : Set Ω) = matrixField K p := by
  apply eq_of_forall_ge_iff
  intro F
  rw [IntermediateField.adjoin_le_iff, ← matrixAlg_le_toSubalgebra]
  rfl
@[simp]
theorem matrixField_glSum (p : GL n Ω) (q : GL m Ω) :
    matrixField K (glSum (p, q)) = matrixField K p ⊔ matrixField K q := by
  apply eq_of_forall_ge_iff
  intro F
  rw [← matrixAlg_le_toSubalgebra, matrixAlg_glSum, sup_le_iff, sup_le_iff,
    matrixAlg_le_toSubalgebra, matrixAlg_le_toSubalgebra]
@[simp]
theorem matrixField_glDual (p : GL n Ω) :
    matrixField K (glDual p) = matrixField K p := by
  rw [← adjoin_matrixAlg, matrixAlg_glDual, adjoin_matrixAlg]
end
namespace RSys
variable {K : IntermediateField ℚ ℂ} {I : Type*}
section morphism
variable {l m n : Type} {A : Subalgebra K ℂ}
private theorem entries_mul [Fintype m] {f : Matrix l m ℂ} {g : Matrix m n ℂ}
    (hf : ∀ i j, f i j ∈ A) (hg : ∀ i j, g i j ∈ A) :
    ∀ i j, (f * g) i j ∈ A := by
  intro i j
  rw [Matrix.mul_apply]
  exact sum_mem fun _ _ => mul_mem (hf _ _) (hg _ _)
private theorem entries_mem {f : Matrix m n ℂ}
    (h : IsRationalPoint K f) (i j) : f i j ∈ A := by
  obtain ⟨z,hz⟩ := isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp h i j)
  rw [← hz]
  exact A.algebraMap_mem _
variable [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {X : RSys K I n} {Y : RSys K I m} {f : Matrix m n ℂ}
private theorem cmp_fwd (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f := by
  rw [dR, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
private theorem cmp_bwd (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f := by
  rw [dR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
private theorem cmp_vec (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    (X.dR Y f).mulVec = glLinear Y.P ∘ f.mulVec ∘ glLinear X.P⁻¹ := by
  funext v
  simp only [Function.comp_apply, glLinear_apply, mulVec_mulVec, dR, Matrix.mul_assoc]
theorem IsHom.matrixAlg_le_of_injective (h : X.IsHom Y f)
    (hi : Function.Injective f.mulVec) : matrixAlg K X.P ≤ matrixAlg K Y.P := by
  have hg : Function.Injective (X.dR Y f).mulVec := by
    rw [cmp_vec]
    exact (glLinear _).injective.comp (hi.comp (glLinear _).injective)
  have hf := h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩ := h.rat_dR.exists_leftInverse hg
    change ∀ i j, X.P.val i j ∈ _
    rw [← Matrix.one_mul X.P.val, ← eu, Matrix.mul_assoc, cmp_fwd]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_mem _ _) (entries_mem hf))
  · obtain ⟨u,hu,eu⟩ := hf.exists_leftInverse hi
    change ∀ i j, (X.P⁻¹).val i j ∈ _
    rw [← Matrix.one_mul (X.P⁻¹).val, ← eu, Matrix.mul_assoc, cmp_bwd X Y]
    exact entries_mul (entries_mem hu) (entries_mul (matrixAlg_inv_mem _ _) (entries_mem h.rat_dR))
theorem IsHom.matrixAlg_le_of_surjective (h : X.IsHom Y f)
    (hi : Function.Surjective f.mulVec) : matrixAlg K Y.P ≤ matrixAlg K X.P := by
  have hg : Function.Surjective (X.dR Y f).mulVec := by
    rw [cmp_vec]
    exact (glLinear _).surjective.comp (hi.comp (glLinear _).surjective)
  have hf := h.rat.of_rat K
  rw [matrixAlg_le_iff]
  constructor
  · obtain ⟨u,hu,eu⟩ := hf.exists_rightInverse hi
    change ∀ i j, Y.P.val i j ∈ _
    rw [← Matrix.mul_one Y.P.val, ← eu, ← Matrix.mul_assoc, ← cmp_fwd X]
    exact entries_mul (entries_mul (entries_mem h.rat_dR) (matrixAlg_mem _ _)) (entries_mem hu)
  · obtain ⟨u,hu,eu⟩ := h.rat_dR.exists_rightInverse hg
    change ∀ i j, (Y.P⁻¹).val i j ∈ _
    rw [← Matrix.mul_one (Y.P⁻¹).val, ← eu, ← Matrix.mul_assoc, ← cmp_bwd]
    exact entries_mul (entries_mul (entries_mem hf) (matrixAlg_inv_mem _ _)) (entries_mem hu)
theorem IsHom.matrixAlg_eq (h : X.IsHom Y f) (hi : Function.Bijective f.mulVec) :
    matrixAlg K X.P = matrixAlg K Y.P :=
  le_antisymm (h.matrixAlg_le_of_injective hi.1) (h.matrixAlg_le_of_surjective hi.2)
theorem Subquotient.matrixAlg_le (h : X.Subquotient Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P := by
  obtain ⟨_,_,_,_, hi, hinj, hp, hsurj⟩ := h
  exact (hp.matrixAlg_le_of_surjective hsurj).trans (hi.matrixAlg_le_of_injective hinj)
theorem Subquotient.matrixField_le (h : X.Subquotient Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
theorem tensorClosed_matrixAlg_le (A : Subalgebra K ℂ) :
    Pred.TensorClosed (K := K) (I := I) (fun _ _ _ X => matrixAlg K X.P ≤ A) where
  unit := by change matrixAlg K 1 ≤ A; simp
  sum := by
    rintro a b _ _ _ _ X Y hx hy
    change matrixAlg K (glSum _) ≤ A
    rw [matrixAlg_glSum]
    exact sup_le hx hy
  tens := fun _ _ _ _ _ _ _ _ hx hy => matrixAlg_glTens_le hx hy
  dual := by
    intro a _ _ X hx
    change matrixAlg K (glDual _) ≤ A
    rwa [matrixAlg_glDual]
  subquotient := fun _ _ _ _ _ _ _ _ hx h => h.matrixAlg_le.trans hx
theorem GeneratedBy.matrixAlg_le (h : X.GeneratedBy Y) :
    matrixAlg K X.P ≤ matrixAlg K Y.P :=
  (tensorClosed_matrixAlg_le _).generatedBy le_rfl h
theorem GeneratedBy.matrixField_le (h : X.GeneratedBy Y) :
    matrixField K X.P ≤ matrixField K Y.P :=
  matrixField_le_of_matrixAlg_le h.matrixAlg_le
end morphism
theorem tensorClosed_matrixField_le (F : IntermediateField K ℂ) :
    Pred.TensorClosed (K := K) (I := I) (fun _ _ _ X => matrixField K X.P ≤ F) := by
  simp_rw [← matrixAlg_le_toSubalgebra]
  exact tensorClosed_matrixAlg_le _
namespace Pred
public def periodRing (p : Pred K I) : Subalgebra K ℂ :=
  ⨆ (n : FI) (X : RSys K I n) (_ : p X), matrixAlg K X.P
theorem periodRing_le_iff {p : Pred K I} {A : Subalgebra K ℂ} :
    periodRing p ≤ A ↔ ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄,
      p X → matrixAlg K X.P ≤ A := by
  simp only [periodRing, iSup_le_iff]
  exact ⟨fun h n _ _ X => h (.of n) X, fun h _ _ hx => h hx⟩
variable {p q : Pred K I} {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n}
theorem matrixAlg_le_periodRing (h : p X) :
    matrixAlg K X.P ≤ periodRing p :=
  periodRing_le_iff.mp le_rfl h
theorem mem_periodRing (h : p X) (i j) : X.P i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_mem K X.P i j)
theorem inv_mem_periodRing (h : p X) (i j) : (X.P⁻¹) i j ∈ periodRing p :=
  matrixAlg_le_periodRing h (matrixAlg_inv_mem K X.P i j)
theorem periodRing_mono (h : p ≤ q) : periodRing p ≤ periodRing q :=
  periodRing_le_iff.mpr fun _ _ _ _ hx => matrixAlg_le_periodRing (h _ _ _ _ hx)
@[simp]
theorem periodRing_generate (p : Pred K I) :
    periodRing (Generate p) = periodRing p := by
  refine le_antisymm ?_ (periodRing_mono (le_generate p))
  rw [periodRing_le_iff]
  have h := generate_le (p := p) (fun _ _ _ _ hx => matrixAlg_le_periodRing hx)
    (tensorClosed_matrixAlg_le (periodRing p))
  exact h
theorem periodRing_eq_adjoin
    (h : ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃X : RSys K I a⦄, p X → p X.dual) :
    periodRing p = Algebra.adjoin K {z | ∃ (n : FI) (X : RSys K I n), p X ∧ ∃ i j, X.P i j = z} := by
  apply le_antisymm
  · rw [periodRing_le_iff]
    intro n _ _ X hx
    rw [matrixAlg_le_iff]
    exact ⟨fun i j => Algebra.subset_adjoin ⟨.of n, X, hx, i, j, rfl⟩,
      fun i j => Algebra.subset_adjoin ⟨.of n, X.dual, h hx, j, i, rfl⟩⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_,_,hx,i,j,rfl⟩
    exact mem_periodRing hx i j
public def periodField (p : Pred K I) : IntermediateField K ℂ :=
  IntermediateField.adjoin K (periodRing p : Set ℂ)
theorem periodRing_le_periodField (p : Pred K I) :
    periodRing p ≤ (periodField p).toSubalgebra :=
  IntermediateField.subset_adjoin K _
theorem periodField_le_iff {F : IntermediateField K ℂ} :
    periodField p ≤ F ↔ ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] ⦃X : RSys K I n⦄,
      p X → matrixField K X.P ≤ F := by
  rw [periodField, IntermediateField.adjoin_le_iff]
  change periodRing p ≤ F.toSubalgebra ↔ _
  simp only [periodRing_le_iff, matrixAlg_le_toSubalgebra]
theorem matrixField_le_periodField (h : p X) :
    matrixField K X.P ≤ periodField p :=
  periodField_le_iff.mp le_rfl h
theorem mem_periodField (h : p X) (i j) : X.P i j ∈ periodField p :=
  periodRing_le_periodField p (mem_periodRing h i j)
theorem periodField_mono (h : p ≤ q) : periodField p ≤ periodField q :=
  IntermediateField.adjoin.mono _ _ _ (periodRing_mono h)
@[simp]
theorem periodField_generate (p : Pred K I) :
    periodField (Generate p) = periodField p := by
  rw [periodField, periodRing_generate, periodField]
theorem TensorClosed.capture_periodField
    (hp : TensorClosed p) {ι : Type*} [Finite ι] (x : ι → ℂ)
    (hx : ∀ i, x i ∈ periodField p) :
    ∃ (n : FI) (X : RSys K I n), p X ∧ ∀ i, x i ∈ matrixField K X.P := by
  classical
  let J := Σ n : FI, {X : RSys K I n // p X}
  let f (j : J) := matrixField K j.2.1.P
  have : Nonempty J := ⟨⟨.of Unit, _, hp.unit⟩⟩
  have d : Directed (· ≤ ·) f := by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b), _, hp.sum hX hY⟩, ?_⟩
    simp [f]
  have h : periodField p ≤ iSup f :=
    periodField_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i : ι) : x i ∈ (↑(iSup f) : Set ℂ) := h (hx i)
  simp only [IntermediateField.coe_iSup_of_directed d, Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩ := d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
theorem TensorClosed.capture_periodRing
    (hp : TensorClosed p) {ι : Type*} [Finite ι] (x : ι → ℂ)
    (hx : ∀ i, x i ∈ periodRing p) :
    ∃ (n : FI) (X : RSys K I n), p X ∧ ∀ i, x i ∈ matrixAlg K X.P := by
  classical
  let J := Σ n : FI, {X : RSys K I n // p X}
  let f (j : J) := matrixAlg K j.2.1.P
  have : Nonempty J := ⟨⟨.of Unit, _, hp.unit⟩⟩
  have d : Directed (· ≤ ·) f := by
    rintro ⟨a,X,hX⟩ ⟨b,Y,hY⟩
    refine ⟨⟨.of (a ⊕ b), _, hp.sum hX hY⟩, ?_⟩
    simp [f]
  have h : periodRing p ≤ iSup f :=
    periodRing_le_iff.mpr fun n _ _ X hX => le_iSup f ⟨.of n,X,hX⟩
  have mem (i : ι) : x i ∈ (↑(iSup f) : Set ℂ) := h (hx i)
  simp only [Subalgebra.coe_iSup_of_directed d, Set.mem_iUnion] at mem
  choose g hg using mem
  obtain ⟨j,hj⟩ := d.finset_le (Set.finite_range g).toFinset
  exact ⟨j.1,j.2.1,j.2.2,fun i => hj (g i) (by simp) (hg i)⟩
end Pred
end RSys
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Systems ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Matrix Groups Drive
variable {K L : IntermediateField ℚ ℂ} {S T : Set Nat.Primes}
  {ι : Type} [DecidableEq ι] [Fintype ι] {A : Type} [CommRing A] [Algebra K A] {α : Type}
namespace PathFrame
theorem connected (F : PathFrame K A α) : ConnectedSpace (Sol (algebraMap K ℂ) A) :=
  F.b.connectedOfPt F.xc
theorem exists_frame [SmoothCurve K A] [ConnectedSpace (Sol (algebraMap K ℂ) A)]
    [FreeCurve] [Perfect] (x y : Sol (RingHom.id K) A) :
    ∃ α : Type, Finite α ∧ ∃ F : PathFrame K A α, F.x = x ∧ F.y = y := by
  obtain ⟨α, _, ⟨b⟩⟩ := FreeCurve.exists_basis A (algebraMap K ℂ)
  obtain ⟨ω, hω⟩ := b.exists_isFormBasis
  exact ⟨α, inferInstance, ⟨x, y, b, ω, hω⟩, rfl, rfl⟩
open scoped TensorProduct
open KaehlerDifferential
public def baseChange (F : PathFrame K A α) (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    PathFrame L (L ⊗[K] A) α :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  { x := Sol.extendTensor (σ := .id L) (F.x.extend (algebraMap K L))
    y := Sol.extendTensor (σ := .id L) (F.y.extend (algebraMap K L))
    b := F.b.comapHomeo (Sol.tensorHomeomorph (σ := algebraMap L ℂ) (R := K) (A := A))
    ω := _
    basis := F.basis.tensor L }
private theorem point_eq (h : K ≤ L) (x : Sol (RingHom.id K) A) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let y : Sol (RingHom.id L) (L ⊗[K] A) :=
      Sol.extendTensor (σ := .id L) (x.extend (algebraMap K L))
    Sol.tensorHomeomorph (y.extend (algebraMap L ℂ)) =
      x.extend ((algebraMap L ℂ).comp (algebraMap K L)) := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  dsimp only
  apply Sol.ext; intro a
  change algebraMap L ℂ (Sol.extendTensor (R := K) (A := A) (σ := .id L)
    (x.extend (algebraMap K L)) (1 ⊗ₜ[K] a)) = _
  rw [Sol.extendTensor_tmul, map_one, one_mul]
  rfl
variable [Finite α] [DecidableEq α] (F : PathFrame K A α)
variable [NumberField K] [SmoothCurve K A]
theorem continuous_gal [ProGalois] (j : ℕ) : Continuous (F.vertex j).gal :=
  F.b.continuous_gal ..
open Series
private theorem vertex_eq [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] [Algebra K L] {B : Type} [CommRing B]
    [Algebra K B] [Algebra L B] [IsScalarTower K L B] [SmoothCurve L B]
    (h : K ≤ L) (G : PathFrame L B α)
    (f : A →ₐ[K] B) (e : Sol (algebraMap L ℂ) B ≃ₜ Sol (algebraMap K ℂ) A)
    (he : ∀ x a, e x a = x (f a))
    (hb : G.b = F.b.comapHomeo e) (hw : G.ω = fun i => omegaMapTo L f (F.ω i))
    (hx : e G.xc = F.xc) (hy : e G.yc = F.yc)
    (j : ℕ) :
    G.vertex j = (F.vertex j).baseChange h := by
  apply Vertex.ext
  · rw [vertex_P, hb, hw, F.b.compGL_comapHomeo F.basis f e he, hx, hy]
    rfl
  · apply MonoidHom.ext; intro τ
    let τ' := Subgroup.inclusion (GK_antitone h) τ
    have hp : G.b.push ZHat j F.b e G.xc G.yc = LinearMap.id := by
      rw [hb, F.b.comapHomeo_push]
    have := G.b.gal_natural j G.x G.y F.b F.x F.y f.toRingHom
      (f := (e : C(_, _))) he hx hy τ τ' rfl
    rw [hp, toMatrix_id, one_mul, mul_one] at this
    exact Units.ext this.symm
theorem vertex_baseChange [Perfect] [CurveTopo] [ProGalois]
    [NumberField L] (h : K ≤ L) (j : ℕ) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    (F.baseChange h).vertex j = (F.vertex j).baseChange h := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let G : PathFrame L (L ⊗[K] A) α := F.baseChange h
  let e : Sol (algebraMap L ℂ) (L ⊗[K] A) ≃ₜ Sol (algebraMap K ℂ) A :=
    Sol.tensorHomeomorph
  let f : A →ₐ[K] (L ⊗[K] A) := Algebra.TensorProduct.includeRight
  refine F.vertex_eq h G f e (fun _ _ => rfl) rfl ?_
    (point_eq h F.x) (point_eq h F.y) j
  dsimp only [G, baseChange, f]
variable {B β : Type} [Finite β] [DecidableEq β] [CommRing B] [Algebra K B]
  [SmoothCurve K B] (G : PathFrame K B β)
theorem isHom_push [CurveTopo] [Perfect] [ProGalois]
    (f : B →ₐ[K] A)
    (g : C(Sol (algebraMap K ℂ) A, Sol (algebraMap K ℂ) B))
    (hg : ∀ x b, g x b = x (f b))
    (hx : g F.xc = G.xc) (hy : g F.yc = G.yc)
    (j : ℕ) (S : Set Nat.Primes) :
    (F.sys j S).IsHom (G.sys j S) (toMatrix (F.b.push ℂ j G.b g F.xc F.yc)) := by
  have P {R : Type} [CommRing R] (φ : R →+* ℂ) :
      (toMatrix (F.b.push R j G.b g F.xc F.yc)).map φ =
        toMatrix (F.b.push ℂ j G.b g F.xc F.yc) := by
    rw [toMatrix_map_iff]
    exact F.b.map_push G.b g φ _ _
  constructor
  · exact isRationalPoint_matrix_iff_range.mpr ⟨_, P (algebraMap ℚ ℂ)⟩
  · obtain ⟨D, hD⟩ := F.b.compGL_push (x := F.xc) (y := F.yc) G.b F.basis G.basis j f g hg
      (fun a => ⟨F.x a, rfl⟩) (fun a => ⟨F.y a, rfl⟩)
    rw [hx, hy] at hD
    rw [RSys.dR, sys, sys, Vertex.sys_P, Vertex.sys_P,
      vertex_P, vertex_P, ← hD, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    exact (isRationalPoint_matrix_iff_range.mpr ⟨D, rfl⟩).weaken (nf_le_qbar K)
  · intro i
    have : Fact (Nat.Prime (((i.1 : Nat.Primes) : ℕ))) := ⟨(i.1 : Nat.Primes).2⟩
    let σ := (@Arith.Local.stdEmbInt _ ⟨(i.1 : Nat.Primes).2⟩).comp (ZHat.proj i.1)
    have := congrArg (fun M => M.map σ) (F.b.gal_natural j F.x F.y G.b G.x G.y f.toRingHom
      (f := g) hg hx hy i.2 i.2 rfl)
    rw [Matrix.map_mul, Matrix.map_mul, P] at this
    exact this.symm
end PathFrame
variable {X : RSys qbar (↥S × ↥(GK K)) ι}
variable [NumberField K] [CurveTopo] [Perfect]
theorem PathGenerated.matrixField_le [IteratedComparison] (h : PathGenerated X) :
    matrixField qbar X.P ≤ periodField :=
  RSys.Pred.generate_le (by
    rintro _ _ _ _ ⟨F, j⟩
    rw [matrixField_le_iff]
    exact F.b.compGL_period F.basis j (F.x.algebraic_extend _) (F.y.algebraic_extend _))
    (RSys.tensorClosed_matrixField_le periodField) _ _ _ X h
variable [ProGalois]
theorem PathGenerated.restrict [NumberField L] (p : PathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PathGenerated (sysRestrict h t X) := by
  refine RSys.Pred.Generate.restrict p le_rfl _ ?_
  rintro _ _ _ _ ⟨F, j⟩
  rw [PathFrame.sys, ← Vertex.baseChange_sys, ← PathFrame.vertex_baseChange]
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact (F.baseChange h).pathGenerated _ _
theorem PathGenerated.base [NumberField L] (p : PathGenerated X) (h : K ≤ L) :
    PathGenerated (sysBase h X) :=
  p.restrict _ _
section
variable [Shrinking] [FreeCurve]
theorem PathFrame.subquotient_cover [SmoothCurve K A] [Finite α] [DecidableEq α]
    (F : PathFrame K A α) :
    ∃ (D : Line K) (B : Cover D) (β : Type) (_ : Finite β) (_ : DecidableEq β)
      (G : PathFrame K B β), ∀ j S, (F.sys j S).Subquotient (G.sys j S) := by
  classical
  obtain ⟨P, hP⟩ := Shrinking.rational {F.x, F.y}
  have hx : IsUnit (F.x P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have hy : IsUnit (F.y P.s) := (P.ne_zero_of_z (hP _ (by simp))).isUnit
  have := (P.connected_iff _).mpr F.connected
  obtain ⟨β, _, G, hGx, hGy⟩ := exists_frame
    (F.x.liftAway P.B P.s hx) (F.y.liftAway P.B P.s hy)
  refine ⟨P.L, P.B, β, inferInstance, inferInstance, G, fun j S => ?_⟩
  refine .of_epi (G.isHom_push F (IsScalarTower.toAlgHom K A P.B)
    (Sol.restrictC A) (fun _ _ => rfl) ?_ ?_ j S) ?_
  · change ((G.x.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGx, Sol.restrict_liftAway]
  · change ((G.y.restrict A).extend (algebraMap K ℂ)) = _
    rw [hGy, Sol.restrict_liftAway]
  · rintro v
    obtain ⟨w, rfl⟩ := Series.coeffEquiv.surjective v
    obtain ⟨u, rfl⟩ := G.b.push_surjective F.b _ G.xc G.yc (P.surjective_path _ _ _) w
    exact ⟨u.coeff, Series.toMatrix_mulVec ..⟩
theorem pathGenerated_le (p : RSys.Pred qbar (↥S × ↥(GK K))) (hp : p.TensorClosed)
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, p (G.sys j S)) :
    PathGenerated ≤ p := by
  apply RSys.Pred.generate_le _ hp
  rintro _ _ _ _ ⟨F, j⟩
  obtain ⟨D, B, β, _, _, G, h⟩ := F.subquotient_cover
  exact hp.subquotient (hcov ..) (h j S)
theorem PathGenerated.exists_vertex (h : PathGenerated X)
    (W : ∀ {n : Type} [DecidableEq n] [Fintype n], Vertex K n → Prop)
    (h0 : ∃ (n : FI) (V : Vertex K n), W V)
    (hs : ∀ {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {V : Vertex K n} {U : Vertex K m}, W V → W U → W (V.sum U))
    (hcov : ∀ (D : Line K) (B : Cover D) (β : Type) [Finite β] [DecidableEq β]
      (G : PathFrame K B β) j, W (G.vertex j)) :
    ∃ (n : FI) (V : Vertex K n), W V ∧ X.GeneratedBy (V.sys S) := by
  let I := Σ n : FI, {V : Vertex K n // W V}
  let u (i : I) := (i.2.val.sys S).Principal
  have : Nonempty I := by obtain ⟨n, V, hV⟩ := h0; exact ⟨⟨n, V, hV⟩⟩
  have cl : (⨆ i, u i).TensorClosed := by
    apply RSys.Pred.tensorClosed_iSup_of_directed (fun _ => RSys.tensorClosed_principal _)
    rintro ⟨n, V, hV⟩ ⟨m, U, hU⟩
    use ⟨⟨_⟩, V.sum U, hs hV hU⟩
    change (V.sys S).Principal ≤ ((V.sum U).sys S).Principal ∧
      (U.sys S).Principal ≤ ((V.sum U).sys S).Principal
    rw [Vertex.sum_sys]
    obtain ⟨a, b⟩ := (RSys.sum_generatedBy_iff (V.sys S) (U.sys S) _).mp (.refl _)
    exact ⟨a.principal_le, b.principal_le⟩
  have cov : PathGenerated ≤ ⨆ i, u i := by
    refine pathGenerated_le _ cl ?_
    intro D B β _ _ G j
    rw [RSys.Pred.iSup_iff]
    exact ⟨⟨⟨_⟩, G.vertex j, hcov ..⟩, RSys.GeneratedBy.refl _⟩
  obtain ⟨⟨n, V, hV⟩, e⟩ := (RSys.Pred.iSup_iff _ _).mp (cov _ _ _ X h)
  exact ⟨n, V, hV, e⟩
theorem PathGenerated.exists_ready (h : PathGenerated X)
    (Q : Prop) [CoverReady Q] [Closure] (hK : Dense (K : Set ℂ)) :
    ∃ (n : FI) (V : Vertex K n),
      Continuous V.gal ∧ V.Ready Q ∧ X.GeneratedBy (V.sys S) := by
  simp only [← and_assoc]
  refine h.exists_vertex (fun V => Continuous V.gal ∧ V.Ready Q) ?_ ?_ ?_
  · exact ⟨⟨Empty⟩, Vertex.unit K _, continuous_const, Closure.empty _⟩
  · rintro n m _ _ _ _ _ _ ⟨hV, h⟩ ⟨hU, g⟩
    exact ⟨Vertex.continuous_gal_sum hV hU, h.sum g⟩
  · intro D B β _ _ G j
    exact ⟨G.continuous_gal _, CoverReady.ready hK B G _⟩
end
theorem tensorClosed_potentialPathGenerated :
    RSys.Pred.TensorClosed (PotentialPathGenerated (K := K) (S := S)) where
  unit := PathGenerated.potential .unit
  sum := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).sum (q.base le_sup_right)⟩
  tens := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ ⟨L', _, g, q⟩
    exact ⟨L ⊔ L', inferInstance, h.trans le_sup_left,
      (p.base le_sup_left).tens (q.base le_sup_right)⟩
  dual := by
    rintro _ _ _ _ ⟨L, _, h, p⟩
    exact ⟨L, inferInstance, h, p.dual⟩
  subquotient := by
    rintro _ _ _ _ _ _ X Y ⟨L, _, h, p⟩ g
    exact ⟨L, inferInstance, h, p.subquotient (g.restrict le_rfl _)⟩
omit [NumberField K] in
theorem PotentialPathGenerated.restrict [NumberField L] (p : PotentialPathGenerated X)
    (h : K ≤ L) (t : T ⊆ S) :
    PotentialPathGenerated (sysRestrict h t X) := by
  obtain ⟨M, _, g, p⟩ := p
  exact ⟨L ⊔ M, inferInstance, le_sup_left, PathGenerated.restrict p le_sup_right t⟩
theorem PotentialPathGenerated.of_span (h : ∀ W : Submodule ℂ (ι → ℂ), W ≠ ⊤ →
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
      (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y ∧ Y.IsHom (sysBase h X) f ∧ ¬ f.mulVecLin.range ≤ W) :
    PotentialPathGenerated X := by
  suffices hh : ∀ W : Submodule ℂ (ι → ℂ),
      ∀ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (h : K ≤ M) (n : FI)
        (Y : RSys qbar (↥S × ↥(GK M)) n) (f : Matrix ι n ℂ),
        PathGenerated Y → Y.IsHom (sysBase h X) f → f.mulVecLin.range = W →
        PotentialPathGenerated X from
    hh _ K inferInstance le_rfl ⟨_⟩ _ 0 .unit (RSys.isHom_zero ..) rfl
  intro W
  induction W using (show WellFounded (fun a b : Submodule ℂ (ι → ℂ) => b < a) from wellFounded_gt).induction with
  | h W ih =>
    rintro M _ p n Y f hY hf rfl
    by_cases e : f.mulVecLin.range = ⊤
    · exact ⟨M, inferInstance, p, hY.subquotient (.of_epi hf (LinearMap.range_eq_top.mp e))⟩
    obtain ⟨N, _, q, m, Z, g, hZ, hg, hg'⟩ := h _ e
    let a : M ≤ M ⊔ N := le_sup_left
    let b : N ≤ M ⊔ N := le_sup_right
    have hf' : (sysBase a Y).IsHom (sysBase (p.trans a) X) f :=
      hf.restrict le_rfl _
    have hg'' : (sysBase b Z).IsHom (sysBase (p.trans a) X) g :=
      hg.restrict le_rfl _
    refine ih _ ?_ (M ⊔ N) inferInstance (p.trans a) ⟨n ⊕ m⟩
      ((sysBase a Y).sum (sysBase b Z)) (fromCols f g)
      ((hY.base a).sum (hZ.base b)) (hf'.fromCols hg'') rfl
    change f.mulVecLin.range < (fromCols f g).mulVecLin.range
    rw [lt_iff_le_not_ge]
    constructor
    · rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim x 0, by simp⟩
    · intro e
      refine hg' (le_trans ?_ e)
      rintro _ ⟨x, rfl⟩
      exact ⟨Sum.elim 0 x, by simp⟩
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Actor.Reflection ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open scoped ComplexConjugate
namespace Curves
public abbrev barGal : Gal(ℂ/ℚ) := Complex.conjAe.restrictScalars ℚ
theorem bar_apply (z : ℂ) : barGal z = conj z := rfl
section
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {ι κ : k →+* ℂ} (e : ∀ a, conj (ι a) = κ a)
public def reflectSol (e : ∀ a, conj (ι a) = κ a) : C(Sol ι A, Sol κ A) :=
  ⟨Sol.conj barGal e, (Sol.continuous_iff _).mpr fun a =>
    Complex.continuous_conj.comp (Sol.continuous_apply a)⟩
@[simp] theorem reflectSol_apply (x : Sol ι A) (a) :
    reflectSol e x a = conj (x a) := rfl
variable {x y : Sol ι A}
theorem ProPath.GalRel.reflect (p : ProPath x y) :
    ProPath.GalRel barGal p (p.map (reflectSol e)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun B u u' h => ?_⟩
  let v : B.Fiber (reflectSol e y) :=
    Sol.conj barGal (fun _ => rfl) (B.tr p u)
  suffices k : B.tr (p.map (reflectSol e)) u' = v from k.symm ▸ fun _ => rfl
  obtain ⟨q, hq⟩ := (B.tr_eq_iff p u _).mp rfl
  refine (B.tr_eq_iff ..).mpr ⟨(q.map (reflectSol e)).cast (Sol.ext fun a => (h a).symm)
    (Sol.ext fun _ => rfl), ?_⟩
  erw [ProPath.map_cast, ← ProPath.map_comp, ProPath.map_congr q
    (f := (B.proj κ).comp (reflectSol e))
    (g := (reflectSol e).comp (B.proj ι)) (fun z => Sol.ext fun _ => rfl),
    ProPath.map_comp, hq, ProPath.map_cast, ProPath.cast_cast, ProPath.cast_cast]
open Analytic KaehlerDifferential
variable {p : ℂ → Sol ι A} {z : ℂ}
open Filter Topology in
theorem reflect_hol (hp : HolAt p z) :
    HolAt (fun w => reflectSol e (p (conj w))) (conj z) := by
  apply Sol.regAt_iff.mpr
  have h : ∀ᶠ y in 𝓝 (conj z), HolAt p (conj y) :=
    (show Tendsto conj (𝓝 (conj z)) (𝓝 z) by
      simpa using Complex.continuous_conj.tendsto (conj z)).eventually hp.eventually
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy a
  apply holAt_of_analyticAt
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hy] with w hw
  simpa only [starRingEnd_self_apply] using! (analytic_eval hw a).differentiableAt.conj_conj
theorem reflect_eval (hp : HolAt p z) (ω : Ω[A⁄k]) :
    (oneForm κ ω).eval (fun w => reflectSol e (p (conj w))) (conj z) =
    conj ((oneForm ι ω).eval p z) := by
  induction ω using differential_induction with
  | d a =>
    rw [oneForm_eval_D _ (reflect_hol e hp), oneForm_eval_D _ hp]
    exact (analytic_eval hp a).differentiableAt.hasDerivAt.conj_conj.deriv
  | add _ _ ih jh => simp [ih, jh]
  | smul a _ ih => simp [oneForm_eval_smul, ih]
variable [IsAnalyticCurve (Sol ι A)] [IsAnalyticCurve (Sol κ A)]
theorem reflect_integral (l : List Ω[A⁄k]) (γ : πpath x y) :
    conj (iteratedIntegral (γ.map (reflectSol e)) (l.map (oneForm κ))) =
    iteratedIntegral γ (l.map (oneForm ι)) := by
  induction l generalizing y with
  | nil => simp
  | cons ω l ih =>
    rw [List.map_cons, List.map_cons]
    refine PathFn.unique
      (fun _ δ => conj (iteratedIntegral (δ.map (reflectSol e))
        (oneForm κ ω :: l.map (oneForm κ))))
      (fun _ δ => iteratedIntegral δ (oneForm ι ω :: l.map (oneForm ι)))
      (by simp) ?_ γ
    intro y δ
    refine ⟨_, ?_, iteratedIntegral_deriv_cons ..⟩
    obtain ⟨g, ⟨U, hU, h⟩, hd⟩ :=
      iteratedIntegral_deriv_cons (δ.map (reflectSol e)) (oneForm κ ω) (l.map (oneForm κ))
    refine ⟨fun z => conj (g (reflectSol e z)), ⟨_, (reflectSol e).continuous.continuousAt.preimage_mem_nhds hU, ?_⟩, ?_⟩
    · intro z p hp
      beta_reduce
      rw [πpath.map_trans]
      exact congrArg conj (h (p.map (reflectSol e).continuous) hp)
    · intro p z hy hp
      have h' := (hd (by simp [hy]) (reflect_hol e hp)).conj_conj
      simpa [Function.comp_def, reflect_eval e hp, ih] using h'
end
open KaehlerDifferential Matrix Series
local instance _mtInst_107 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
theorem reflect_matrix
    [CurveTopo] [Perfect] [ProGalois]
    {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι κ : k →+* ℂ}
    {α : Type} [Finite α] [DecidableEq α]
    (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol κ A) α)
    {ω : α → Ω[A⁄k]} (h : IsFormBasis ω)
    {x y : Sol ι A} {x' y' : Sol κ A}
    (hx : Sol.Conj barGal x x') (hy : Sol.Conj barGal y y') (n : ℕ) :
    ∃ Z : Matrix (Word α n) (Word α n) ℤ,
      (b.galMatrix n b' x y x' y' barGal).val = Z.map (Int.castRingHom _) ∧
      (b.compGL ω n x y).val.map conj = (b'.compGL ω n x' y').val * Z.map (Int.castRingHom _) := by
  have e : ∀ a, conj (ι a) = κ a := hx.base
  have ex : reflectSol e x = x' := Sol.ext hx
  have ey : reflectSol e y = y' := Sol.ext hy
  subst x' y'
  let Z := toMatrix (b.push ℤ n b' (reflectSol e) x y)
  have mapZ (R : Type) [CommRing R] :
      Z.map (Int.castRingHom R) = toMatrix (b.push R n b' (reflectSol e) x y) :=
    (toMatrix_map_iff ..).mpr (fun _ => b.map_push ..)
  refine ⟨Z, ?_, ?_⟩ <;> rw [mapZ] <;> apply b.matrix_ext x y
  · intro p
    rw [toMatrix_mulVec, b.push_betti]
    simpa using b.galMatrix_proBetti n b' (.reflect e (ProPath.of p))
  · intro p
    have he : conj ∘ (b.betti ℂ n p).coeff = (b.betti ℂ n p).coeff :=
      by rw [show conj ∘ _ = (Series.map conj (b.betti ℂ n p)).coeff from
          funext (fun i => by simp only [Function.comp_apply, coeff_eq, Series.map_apply]), b.map_betti]
    funext w
    rw [←mulVec_mulVec, toMatrix_mulVec, b.push_betti, b'.compGL_betti h,
      ←he, ←RingHom.map_mulVec, b.compGL_betti h,
      regularHolonomy_coeff, regularHolonomy_coeff,
      regularWord, regularWord, ←reflect_integral e _ p, starRingEnd_self_apply]
end Curves
namespace MixedTate.Hoffman.Arithmetic
open Curves Drive Matrix
public abbrev Q : IntermediateField ℚ ℂ := ⊥
open Arith.Local
public abbrev Gamma := ↥(GK Q)
public def gamma (s : GQ) : Gamma := ⟨s, by simp [Q, GK_bot]⟩
public def bar : Gamma := gamma (galRes barGal)
public def two : Nat.Primes := ⟨2, Nat.prime_two⟩
public def emb : ℤ_[2] →+* ℂ := stdEmbInt two
variable {K : IntermediateField ℚ ℂ}
variable {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
public def Arrows (V : Vertex K ι) (s : GK K) (G : Graph) : Prop :=
  ∀ i j, G.edge (V.P.val i j) ((V.P * V.galC two s).val i j)
theorem arrows_joint [NumberField K] [Drive.Closure]
    (V : Vertex K ι) (V' : Vertex K ι')
    (h : V.Ready False) (h' : V'.Ready False)
    (hc : Continuous V.gal) (hc' : Continuous V'.gal)
    (d : LoopD.DQual) (s : GK K) :
    ∃ G, Arrows V s G ∧ Arrows V' s G := by
  obtain ⟨G, hG⟩ := Graph.exists_of_rel (fun p hp => d.rat (V.sum V') (h.sum h')
    (Vertex.continuous_gal_sum hc hc') p hp two emb s)
  have ha : Arrows (V.sum V') s G := fun i j => hG (i, j)
  unfold Arrows at ha
  rw [Vertex.sum_P, Vertex.sum_galC, ←map_mul] at ha
  exact ⟨G, fun i j => ha (.inl i) (.inl j), fun i j => ha (.inr i) (.inr j)⟩
public def Reflects (V : Vertex Q ι) : Prop :=
  Arrows V bar Graph.starGraph ∧
    ∀ i j, ∃ z : ℤ, (V.galC two bar).val i j = z
theorem Reflects.bar_right {V : Vertex Q ι} (r : Reflects V)
    {s : Gamma} {G : Graph} (h : Arrows V s G) :
    Arrows V (s * bar) G.preStar := by
  intro i j
  rw [map_mul, ←mul_assoc]
  change G.edge (conj _) _
  rw [show conj _ = _ from r.1 i j]
  rw [Units.val_mul, Units.val_mul]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine G.sum _ fun k => G.mul (h i k) ?_
  obtain ⟨z, hz⟩ := r.2 k j
  rw [hz]
  exact G.int z
theorem reflects_frame [CurveTopo] [Perfect] [ProGalois]
    {A : Type} [CommRing A] [Algebra Q A] [SmoothCurve Q A]
    {α : Type} [Finite α] [DecidableEq α] (F : PathFrame Q A α) (n : ℕ) :
    Reflects (F.vertex n) := by
  obtain ⟨Z, hg, hp⟩ := reflect_matrix F.b F.b F.basis
    (F.x.conj_extend_fixed bar.property) (F.y.conj_extend_fixed bar.property) n
  have h : ((F.vertex n).galC two bar).val = Z.map (Int.castRingHom _) := by
    ext
    rw [Vertex.galC_apply, GeneralLinearGroup.map_apply, PathFrame.vertex_gal,
      PathBasis.gal_apply (σ := barGal) _ _ _ _ _ rfl, hg]
    simp
  refine ⟨fun i j => ?_, fun i j => ⟨Z i j, by rw [h]; rfl⟩⟩
  rw [Units.val_mul, h]
  exact congrFun (congrFun hp i) j
public structure Primed (V : Vertex Q ι) : Prop where
  reflection : Reflects V
  cont : Continuous V.gal
  dense_ready (K : IntermediateField ℚ ℂ) [NumberField K] (hK : Dense (K : Set ℂ)) :
    (V.baseChange (show Q ≤ K from bot_le)).Ready False
theorem primed_cover [CurveTopo] [Perfect] [ProGalois] [CoverReady False]
    {L : Line Q} (A : Cover L) {α : Type} [Finite α] [DecidableEq α]
    (F : PathFrame Q A α) (n : ℕ) :
    Primed (F.vertex n) where
  reflection := reflects_frame F n
  cont := F.continuous_gal n
  dense_ready K _ hK := by
    have h : Q ≤ K := bot_le
    let := (IntermediateField.inclusion h).toRingHom.toAlgebra
    rw [←PathFrame.vertex_baseChange]
    exact CoverReady.ready hK (A.tensor K) (F.baseChange h) n
private theorem primed_dense [Drive.Closure] [NumberField K] (hK : Dense (K : Set ℂ))
    {V : Vertex Q ι} {V' : Vertex Q ι'} (h : Primed V) (h' : Primed V')
    (d : LoopD.DQual) {s : Gamma} (hs : s.val ∈ GK K) :
    ∃ G, Arrows V s G ∧ Arrows V' s G :=
  arrows_joint _ _ (h.dense_ready K hK) (h'.dense_ready K hK)
    (Vertex.continuous_gal_baseChange h.cont _) (Vertex.continuous_gal_baseChange h'.cont _)
    d ⟨s.val, hs⟩
open IntermediateField Complex in
theorem primed_transfer [Drive.Closure]
    {V : Vertex Q ι} {V' : Vertex Q ι'} (h : Primed V) (h' : Primed V')
    (d : LoopD.DQual) (s : Gamma) :
    ∃ G, Arrows V s G ∧ Arrows V' s G ∧ (s = bar → G.Conjugates) := by
  by_cases e : s = bar
  · subst s
    exact ⟨_, h.reflection.1, h'.reflection.1, fun _ _ => rfl⟩
  suffices ∃ G, Arrows V s G ∧ Arrows V' s G by simpa [e]
  obtain ⟨u, hu⟩ := galRes_surjective s.val
  let L := ℚ⟮I⟯
  have : NumberField L := by
    have : FiniteDimensional ℚ L := adjoin.finiteDimensional (by
      apply IsIntegral.of_pow (n := 2) (by decide)
      rw [I_sq]
      exact isIntegral_one.neg)
    exact NumberField.of_module_finite ℚ _
  have hd : Dense (L : Set ℂ) := dense_of_I_mem (mem_adjoin_simple_self _ _)
  have mem (v : Gal(ℂ/ℚ)) (hv : v I = I) : galRes v ∈ GK L := by
    have ev : v.toAlgHom.comp L.val = L.val := by
      apply adjoin_algHom_ext
      simpa using hv
    rw [galRes_mem_GK]
    exact fun x hx => DFunLike.congr_fun ev ⟨x, hx⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show u I ^ 2 = I ^ 2 by rw [←map_pow, I_sq]; simp)
    with eu|eu
  · exact primed_dense hd h h' d (hu ▸ mem u eu)
  · have he : (s*bar⁻¹ : Gamma).val ∈ GK L := by
      change s.val * (galRes barGal)⁻¹ ∈ _
      rw [← hu, ← map_inv, ← map_mul]
      apply mem
      have ei : barGal⁻¹ I = -I := by
        apply barGal.injective
        rw [show barGal (barGal⁻¹ I) = I from barGal.apply_symm_apply _, bar_apply, map_neg, conj_I, neg_neg]
      change u (barGal⁻¹ I) = I
      rw [ei, map_neg, eu, neg_neg]
    obtain ⟨G, hG, hG'⟩ := primed_dense hd h h' d he
    rw [← inv_mul_cancel_right s bar]
    exact ⟨_, h.reflection.bar_right hG, h'.reflection.bar_right hG'⟩
public structure Scaling where
  char : Gamma →* ℤ_[2]
  cont : Continuous char
  neg : char bar = -1
  five : ∃ s, char s = 5
  transfer {ι : Type} [DecidableEq ι] [Fintype ι] (V : Vertex Q ι)
      (h : Primed V) (s : Gamma) :
      ∃ G, Arrows V s G ∧ G.edge period (emb (char s) * period) ∧
        (s = bar → G.Conjugates)
private def cyclo : Gamma →* ℤ_[2] :=
  (Units.coeHom _).comp ((cycQ 2).comp (GK Q).subtype)
variable [CurveTopo] [Perfect] [ProGalois] [FreeLine] [Drive.Closure] [CoverReady False]
omit [Drive.Closure] in
private theorem tate_vertex [Fact OAI.MT.M7] :
    ∃ V : Vertex Q (Word Unit 1), Primed V ∧
      ∀ (s : Gamma) (G : Graph), Arrows V s G →
        G.edge period (emb (cyclo s) * period) := by
  let L : PadicLogarithms.LogData Q Unit := {
    alpha := fun _ => 1
    mem := fun _ => Q.one_mem
    ell := fun _ => 0
    exp_ell := by simp
  }
  obtain ⟨F, -, -, -, hp, hg⟩ := (Fact.out (p := OAI.MT.M7)) L () (by intro; rfl)
  refine ⟨F.vertex 1, primed_cover (Cover.unit (GM.line Q)) F 1, ?_⟩
  intro s G h
  have cyc : ZHat.proj two (((F.vertex 1).gal s).val GM.letter GM.letter) = cyclo s := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change _ = PadicInt.toZModPow n (cycQ 2 s.val).val
    erw [← RingHom.comp_apply, ZHat.eq_mod (2^n) ((PadicInt.toZModPow n).comp (ZHat.proj two)), cycQ_toZModPow]
    erw [← GeneralLinearGroup.map_apply, hg]
    simp
  have edge := h GM.letter GM.letter
  rw [hp, Units.val_mul, mul_apply, Finset.sum_eq_single GM.letter] at edge
  · rw [GM.matrix_apply, Vertex.galC_apply, GeneralLinearGroup.map_apply, RingHom.comp_apply, cyc,
      mul_comm] at edge
    exact edge
  · intro i _ hi
    cases i using GM.casesWord
    · exact absurd rfl hi
    · simp [GM.matrix_apply, L]
  · simp
omit [CurveTopo] [Perfect] [ProGalois] [FreeLine] [Drive.Closure] [CoverReady False] in
theorem emb_injective : Function.Injective emb := stdEmbInt_injective _
theorem scaling [Fact OAI.MT.M7] (d : LoopD.DQual) : Nonempty Scaling := by
  obtain ⟨T, p, tate⟩ := tate_vertex
  refine ⟨⟨cyclo, ?_, ?_, ?_, ?_⟩⟩
  · exact Units.continuous_val.comp ((continuous_cycQ 2).comp continuous_subtype_val)
  · have e : conj period = emb (cyclo bar) * period :=
      tate bar Graph.starGraph p.reflection.1
    apply emb_injective
    apply mul_right_cancel₀ (show period ≠ 0 from tatePeriod_ne_zero)
    rw [← e]
    simp [period, map_ofNat]
  ·
    have h : IsUnit ((5 : ℕ) : ℤ_[2]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
    obtain ⟨s, hs⟩ := cycQ_surjective 2 h.unit
    refine ⟨gamma s, ?_⟩
    change (cycQ 2 s).val = 5
    rw [hs, h.unit_spec]
    norm_num
  · intro ι _ _ V h s
    obtain ⟨G, hv, ht, hc⟩ := primed_transfer h p d s
    exact ⟨G, hv, tate s G ht, hc⟩
end MixedTate.Hoffman.Arithmetic
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Actor.Proof ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Arithmetic
open Curves Series Function Matrix
local instance _mtInst_106 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
public abbrev inc := algebraMap Q ℂ
public structure Chart (A : Type) [CommRing A] [Algebra Q A] where
  point : Sol (RingHom.id Q) A
  b : PathBasis (Sol inc A) Bool
  ω : Bool → KaehlerDifferential Q A
  basis : IsFormBasis ω
namespace Chart
variable {A : Type} [CommRing A] [Algebra Q A] (F : Chart A)
public abbrev o := F.point.extend inc
public def frame : PathFrame Q A Bool := ⟨F.point, F.point, F.b, F.ω, F.basis⟩
public abbrev Ω := ProPath F.o F.o
theorem bound {n : ℕ} : Bound.fin n ≤ Bound.top := by simp
public def series (p : F.Ω) : PowS (ℤ_[2]) := ofTrunc fun n _ => F.b.proBetti (ℤ_[2]) n p
theorem trunc_series (n) (p : F.Ω) :
    trunc (bound (n := n)) (F.series p) = F.b.proBetti (ℤ_[2]) n p :=
  trunc_ofTrunc _ (fun _ _ _ _ => F.b.trunc_proBetti ..) _ _
public def mag : F.Ω →* U (ℤ_[2]) :=
  MonoidHom.mk' (fun p => ⟨F.series p, by
    change aug _ = 1
    rw [← aug_trunc (bound (n := 0)), trunc_series, PathBasis.aug_proBetti]⟩) fun p q =>
  Subtype.ext (show F.series (q.trans p) = _ * _ from trunc_ext fun n _ => by
    rw [map_mul, trunc_series, trunc_series, trunc_series, PathBasis.proBetti_trans])
theorem trunc_mag (n) (p : F.Ω) :
    trunc (bound (n := n)) (F.mag p).val = F.b.proBetti (ℤ_[2]) n p :=
  F.trunc_series n p
theorem continuous_mag : Continuous F.mag := by
  apply continuous_induced_rng.mpr
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp only [Function.comp_apply, trunc_mag]
  exact F.b.continuous_proBetti
theorem mag_gen (i) : F.mag (.of (F.b.gen F.o i)) = x i :=
  Subtype.ext (trunc_ext fun n _ => by rw [trunc_mag]; simp [x_val])
theorem mag_universal (f : F.Ω →* U (ℤ_[2])) (hf : Continuous f) :
    ∃ a, ∀ p, runU a (F.mag p) = f p := by
  let a := fun i => f (.of (F.b.gen F.o i))
  refine ⟨a, fun p => ?_⟩
  induction p using ProPath.induction with
  | closed => exact isClosed_eq ((continuous_runU _).comp F.continuous_mag) hf
  | of p =>
    suffices e : ((runU a).comp F.mag).comp (ProPath.ofLoop _) = f.comp (ProPath.ofLoop _)
      from DFunLike.congr_fun e p
    apply F.b.hom_ext
    intro i
    change runU _ (F.mag (.of _)) = a i
    rw [mag_gen, runU_x]
theorem normalize (ell : Bool → F.Ω)
    (bij : Bijective (runU (F.mag ∘ ell))) :
    ∃ n : F.Ω →* U (ℤ_[2]), Continuous n ∧
      (∀ p, runU (F.mag ∘ ell) (n p) = F.mag p) ∧
      (∀ i, n (ell i) = x i) ∧
      (∀ f : F.Ω →* U (ℤ_[2]), Continuous f → ∀ p, runU (f ∘ ell) (n p) = f p) := by
  let e := MulEquiv.ofBijective _ bij
  refine ⟨e.symm.toMonoidHom.comp F.mag, ?_, fun _ => e.apply_symm_apply _,
    fun i => e.injective (Eq.trans (e.apply_symm_apply _) (runU_x (F.mag ∘ ell) i).symm), ?_⟩
  · have he : Continuous e.symm :=
      (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) (continuous_runU _)).symm.continuous
    exact he.comp F.continuous_mag
  intro f hf p
  obtain ⟨a, ha⟩ := F.mag_universal f hf
  rw [show f ∘ ell = fun i => runU a ((F.mag ∘ ell) i) from funext fun i => (ha _).symm,
    ← runU_runU]
  change runU a (e (e.symm _)) = _
  rw [e.apply_symm_apply, ha]
variable [SmoothCurve Q A] [CurveTopo]
public def hol (p : πpath F.o F.o) : U ℂ :=
  ⟨regularHolonomy F.ω .top p, by simp⟩
public def C : Bool → U ℂ := fun i => F.hol (F.b.gen F.o i)
theorem trunc_compare (f : U ℂ) (n) :
    trunc (bound (n := n)) (runU F.C f).val =
    F.b.comparison n (oneForm inc ∘ F.ω) F.o F.o (trunc bound f.val) := by
  rw [val_runU, send, trunc_subst, PathBasis.comparison, PathBasis.lift_self]
  simp [C, hol, regularHolonomy, PathBasis.liftLoop]
public def realize (p : F.Ω) : U ℂ := runU F.C (carry emb (F.mag p))
theorem realize_of (p : πpath F.o F.o) :
    F.realize (.of p) = F.hol p :=
  Subtype.ext (trunc_ext fun n _ => by
    rw [realize, trunc_compare, val_carry, trunc_map, trunc_mag,
      PathBasis.proBetti_of, PathBasis.map_betti, PathBasis.comparison_betti]
    simp [hol, regularHolonomy])
theorem change_bijective (m : LoopModel) (ell : Bool → πpath F.o F.o)
    (he : ∀ i, F.hol (ell i) = m.L i)
    (hl : Leading F.C m.t) :
    Bijective (runU (F.mag ∘ (fun i => .of (ell i)))) := by
  apply Leading.bijective _ isUnit_one
  intro i j
  have h := m.leading i j
  rw [← he, ← realize_of, realize, hl.run, val_carry, Series.map_apply] at h
  apply emb_injective
  apply mul_left_cancel₀ m.nz
  rw [Function.comp_apply, h]
  split <;> simp
variable [Curves.Perfect]
theorem realize_coeff (n : ℕ) (p : F.Ω) :
    (trunc bound (F.realize p).val).coeff =
      (F.frame.vertex n).P.val *ᵥ (Series.map emb (F.b.proBetti (ℤ_[2]) n p)).coeff := by
  rw [realize, trunc_compare, val_carry, trunc_map, trunc_mag, PathFrame.vertex_P]
  change _ = (F.b.compGL F.ω n F.o F.o).val *ᵥ _
  rw [F.b.compGL_val F.basis, toMatrix_mulVec]
variable [ProGalois]
public abbrev gal (s : Gamma) : F.Ω ≃ₜ F.Ω :=
  ProPath.galK F.point F.point s
omit [Curves.Perfect] [CurveTopo] in
theorem gal_vector (n : ℕ) (p : πpath F.o F.o) (s : Gamma) :
    (Series.map emb (F.b.proBetti (ℤ_[2]) n (F.gal s (.of p)))).coeff =
      ((F.frame.vertex n).galC two s).val *ᵥ (F.b.betti ℂ n p).coeff := by
  have h := F.b.map_gal_proBetti n F.point F.point (ZHat.continuous_proj two) s (.of p)
  rw [PathBasis.proBetti_of] at h
  rw [← F.b.map_betti emb]
  funext w
  have coeff_map (u : TWords (ℤ_[2]) Bool n) :
      (Series.map emb u).coeff = emb ∘ u.coeff := by ext; simp
  simp only [coeff_map]
  rw [Function.comp_apply, gal]
  erw [← h, RingHom.map_mulVec]
  rfl
theorem arrows_loop (n : ℕ) (p : πpath F.o F.o) (s : Gamma)
    (G : Graph) (h : Arrows (F.frame.vertex n) s G)
    (w : List Bool) (hw : w.length ≤ n) :
    G.edge ((F.hol p).val w) ((F.realize (F.gal s (.of p))).val w) := by
  let v : Word Bool n := ⟨w, hw⟩
  have e (q : F.Ω) :
      (F.realize q).val w =
        (trunc bound (F.realize q).val).coeff v :=
    by rw [coeff_eq, trunc_apply _ _ v.isLe]
  rw [← realize_of, e, e, realize_coeff, realize_coeff, PathBasis.proBetti_of,
    PathBasis.map_betti, gal_vector, mulVec_mulVec]
  refine G.sum _ fun j => G.mul (h _ _) ?_
  rw [← F.b.map_betti (Int.castRingHom ℂ)]
  simpa only [coeff_eq, Series.map_apply, Int.coe_castRingHom] using G.int ((F.b.betti ℤ n p).coeff j)
open scoped ComplexConjugate
open Filter
theorem actor (m : LoopModel) (period_m : m.t = period)
    (kz : IsKZ m.A.val)
    (real : ∀ w, conj (m.A.val w) = m.A.val w)
    (ell : Bool → πpath F.o F.o)
    (he : ∀ i, F.hol (ell i) = m.L i)
    (hl : Leading F.C m.t)
    (T : Scaling)
    (hp : ∀ n, Primed (F.frame.vertex n)) :
    ActorAssembly := by
  let p : Bool → F.Ω := fun i => .of (ell i)
  obtain ⟨u, cont, norm, xu, univ⟩ :=
    F.normalize p (F.change_bijective m ell he hl)
  have eq (q : F.Ω) : runU m.L (carry emb (u q)) = F.realize q := by
    rw [realize, ← norm, carry_runU, runU_runU]
    congr 2
    funext i
    rw [← he, ← realize_of]; rfl
  obtain ⟨g, hg⟩ := T.five
  refine m.actor period_m kz real emb T.char T.cont bar g T.neg hg
    (fun s i => u (F.gal s (p i))) ?_ ?_ ?_ ?_
  · exact continuous_pi fun i => cont.comp
      (ProPath.continuous_galK _ _ continuous_id continuous_const)
  · simpa [gal] using funext xu
  · intro s t
    let f : F.Ω →* U (ℤ_[2]) := u.comp (MonoidHom.mk' (F.gal s)
      fun a b => ProPath.galK_trans _ _ _ _ b a)
    funext i
    conv => lhs; rw [gal, ProPath.galK_mul]
    exact (univ f (cont.comp (F.gal s).continuous) (F.gal t (p i))).symm
  intro s
  choose G arrows t barG using fun n => T.transfer _ (hp n) s
  let H := Graph.eventual G
  have ht : H.edge m.t (emb (T.char s) * m.t) := period_m.symm ▸ Eventually.of_forall t
  have unit : IsUnit (T.char s) := (Group.isUnit s).map T.char
  refine ⟨H.frac, ⟨emb_injective, unit, H.to_frac ht,
    H.inv_frac ht m.nz (mul_ne_zero (unit.map emb).ne_zero m.nz), ?_⟩,
    fun hs z => H.to_frac (Eventually.of_forall fun n => barG n hs z)⟩
  intro i
  rw [eq, ← he]
  exact fun w => H.to_frac <| (eventually_ge_atTop w.length).mono fun n hw =>
    F.arrows_loop n (ell i) s _ (arrows n) w hw
end Chart
open Curves.Tangent
namespace Middle
open scoped ComplexConjugate
theorem real [Fact OAI.MT.M3] (w) : conj (associator w) = associator w := by
  have h : associator w ∈ hoffSpan ℝ w.length := by
    rw [← (Fact.out (p := OAI.MT.M3)).spanning ℝ]; exact coeff_mem rfl
  unfold hoffSpan at h
  generalize associator w = z at *
  induction h using Submodule.span_induction with
  | mem _ hx => obtain ⟨_, rfl⟩ := hx; simp [hoffman]
  | zero => simp
  | add => simp_all
  | smul => simp_all
public abbrev half : ℝ := 1/2
theorem hhalf : half ∈ Set.Ioo 0 1 := by norm_num [half, Set.mem_Ioo]
public abbrev mid : poleDomain (liPole 1) := ⟨half, clear_one half hhalf⟩
theorem slit_mid (i) : (mid : ℂ) ∈ slit (liPole 1) (liPole 1 i) := by
  cases i
  · simpa [mid] using clear_one.slit_zero hhalf
  · simpa [mid] using clear_one.slit_one hhalf
public def B (i : Bool) : U ℂ :=
  ⟨frame (liPole 1) (liPole 1 i) mid (Real.log half), aug_frame _ _ (slit_mid i) _⟩
theorem B_A : ((B true)⁻¹ * B false).val = associator := by
  rw [associator, straight, backward, show 1 - (1:ℝ)/2 = 1/2 by norm_num]
  simp [forward, B, half]
public def model [Fact OAI.MT.M3] : LoopModel where
  t := period
  nz := tatePeriod_ne_zero
  L i := B i * circ period i * (B i)⁻¹
  B := B
  inter i := by rw [inv_mul_cancel_right]
  norm i j k := by
    have h : axis i ((B true)⁻¹ * B false) = axis i 1 := by
      apply axis_eq
      intro n
      cases n with
      | zero =>
        have nil (u : U ℂ) : u.val [] = 1 := u.property
        exact (nil _).trans (nil _).symm
      | succ n => rw [B_A, (Fact.out (p := OAI.MT.M3)).replicate i (by omega)]; simp [List.replicate_succ]
    rw [map_one, map_mul, map_inv, inv_mul_eq_one] at h
    cases j <;> cases k <;> simp [h]
theorem mid_loop [Fact OAI.MT.M3] (p : Bool ↪ ℂ) (hp : p = liPole 1)
    (z : poleDomain p) (hz : (z : ℂ) = half) (i) :
    ∃ γ : πpath z z, poleHolonomy p .top γ = (model.L i).val := by
  subst p
  obtain rfl : z = mid := Subtype.ext hz
  let p := liPole (1 : ℂˣ)
  let t : Endpoint ℂ := (p i, if i then -1 else 1)
  let w : ℂ := Real.log half
  have he : (mid:ℂ) - t.1 = Complex.exp w * t.2 := by
    rw [show Complex.exp w = half by rw [← Complex.ofReal_exp, Real.exp_log hhalf.1]]
    cases i <;> norm_num [mid, t, p, half]
  let a : Anchor p t := ⟨mid, w, slit_mid i, .inr he⟩
  let b : Anchor p t := ⟨mid, w + period, slit_mid i,
    .inr (by rwa [Complex.exp_add, period, Complex.exp_two_pi_mul_I, mul_one])⟩
  obtain ⟨γ, hγ⟩ := a.transport b
  refine ⟨γ, a.unit.mul_right_cancel ?_⟩
  erw [← hγ]
  change frame p (p i) mid (w + period) = (model.L i * model.B i).val
  rw [frame_add, residue_eq_X _ _ i rfl, ← model.inter]
  rfl
public def poles : Bool ↪ Q :=
  ⟨fun i => if i then 1 else 0, by intro i j; cases i <;> cases j <;> simp⟩
public abbrev line := poleLine poles
theorem poles_ok : poleMap poles inc = liPole 1 := by
  ext i
  cases i
  · change inc (0 : Q) = 0
    exact map_zero inc
  · change inc (1 : Q) = ((1 : ℂˣ) : ℂ)⁻¹
    simp
variable [CurveTopo] [Curves.Perfect] [FreeLine] [ProGalois]
    [Drive.Closure] [CoverReady False]
theorem build [Fact OAI.MT.M3] [Fact OAI.MT.M7] (d : LoopD.DQual) : ActorAssembly := by
  obtain ⟨T⟩ := scaling d
  obtain ⟨b, hb⟩ := poleLine_normal poles inc
  let z : poleDomain (poleMap poles inc) := ⟨half, poles_ok.symm ▸ mid.property⟩
  obtain ⟨point, hpoint⟩ := exists_polePt poles (z := z)
    ⟨1/2, by rw [map_div₀, map_one, map_ofNat]; simp [z, half]⟩
  let F : Chart line.R := ⟨point, b, poleDlog poles, poleDlog_basis poles inc⟩
  have hmid : ((poleEquiv poles inc F.o) : ℂ) = half :=
    congrArg Subtype.val hpoint
  have loop (i) : ∃ p : πpath F.o F.o, F.hol p = model.L i := by
    obtain ⟨γ, hγ⟩ := mid_loop _ poles_ok _ hmid i
    obtain ⟨p, rfl⟩ := (PathBasis.viaHomeo (poleEquiv poles inc) F.o F.o).surjective γ
    exact ⟨p, Subtype.ext ((poleHolonomy_map poles p .top).symm.trans hγ)⟩
  choose ell hell using loop
  have hA : model.A.val = associator := B_A
  refine F.actor model rfl (hA.symm ▸ (Fact.out (p := OAI.MT.M3))) (hA.symm ▸ real) ell hell ?_ T
    (primed_cover (Cover.unit line) F.frame)
  intro i j
  change regularHolonomy (poleDlog poles) .top (b.gen F.o i) [j] = _
  rw [regularHolonomy_apply _ _ (by trivial)]
  simp only [@eq_comm _ i j]
  exact hb F.o j i
end Middle
end Arithmetic
open Curves
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Action ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor
variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}
variable {R : Type*} [CommRing R]
public abbrev NC (R : Type*) := Words R Bool
public abbrev Change (R : Type*) [CommRing R] := NC R →ₐ[R] NC R
section filtration
public structure Probe where
  sees : List Bool → Prop
  factor {u v} : sees (u ++ v) → sees u ∧ sees v
  rank : List Bool → ℕ
  rank_add (u v) : rank (u ++ v) = rank u + rank v
public def High (P : Probe) (n : ℕ) (f : NC R) : Prop :=
  ∀ w, P.sees w → P.rank w < n → f w = 0
variable {P : Probe} {f g : NC R}
namespace High
theorem mono (hf : High P n f) (hm : m ≤ n) : High P m f :=
  fun _ hw hl => hf _ hw (hl.trans_le hm)
@[simp] theorem bot : High P 0 f := fun _ _ hl => (Nat.not_lt_zero _ hl).elim
@[simp] theorem zero : High P n (0 : NC R) := fun _ _ _ => zero_apply _
theorem add (hf : High P n f) (hg : High P n g) : High P n (f+g) :=
  fun _ hw hl => by rw [Series.add_apply,hf _ hw hl,hg _ hw hl,add_zero]
theorem sub (hf : High P n f) (hg : High P n g) : High P n (f-g) :=
  fun _ hw hl => by rw [Series.sub_apply,hf _ hw hl,hg _ hw hl,sub_zero]
theorem mul (hf : High P m f) (hg : High P n g) : High P (m+n) (f*g) := by
  intro w hw hl
  rw [Series.mul_apply _ _ Bound.top_allows]
  refine Finset.sum_eq_zero fun ⟨u,v⟩ huv => ?_
  obtain rfl := mem_splits.mp huv
  rw [P.rank_add] at hl
  obtain ⟨hu,hv⟩ := P.factor hw
  by_cases h : P.rank (u,v).1 < m
  · rw [hf _ hu h, zero_mul]
  rw [hg _ hv (by omega),mul_zero]
theorem left (hf : High P n f) (g) : High P n (g*f) :=
  (bot.mul hf).mono (by omega)
theorem right (hf : High P n f) (g) : High P n (f*g) := hf.mul bot
theorem cancel {g : NC R} (hg : aug g = 1) (h : High P n (g*f)) :
    High P n f := by
  simpa [← mul_assoc,Ring.inverse_mul_cancel _ (isUnit_of_aug_one hg)] using
    h.left (Ring.inverse g)
end High
public def allWords : Probe where
  sees _ := True
  factor := fun _ => ⟨trivial,trivial⟩
  rank := List.length
  rank_add _ _ := List.length_append
theorem high_iff : High allWords n f ↔ f.OrderGE n :=
  ⟨fun h _ => h _ trivial, fun h _ _ => h _⟩
public def SeesLength (P : Probe) : Prop := P.rank = List.length
theorem sees_all : SeesLength allWords := rfl
theorem SeesLength.high (hp : SeesLength P) (h : f.OrderGE n) :
    High P n f := by intro w _; rw [hp]; exact h w
public def Aug (F : Change R) := ∀ i, aug (F (X i)) = 0
theorem aug_id : Aug (AlgHom.id R (NC R)) := fun _ => aug_X _
theorem Aug.eq {F : Change R} (h : Aug F) :
    F = Series.subst (fun i => F (X i)) h :=
  alg_ext_aug (fun i => (Series.subst_X (fun j => F (X j)) h i).symm) h
private theorem Aug.coeff {F : Change R} (h : Aug F) (f : NC R) (w : List Bool) :
    F f w = ∑ v : Word Bool w.length, f v • F (W v) w := by
  erw [h.eq, subst_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  exact congrArg (fun s : NC R => s w) (Series.subst_W (fun i => F (X i)) h v.val).symm
theorem difference {F G : Change R} (hF : Aug F) (hG : Aug G) (b : ℕ)
    (hg : ∀ i, High P b (G (X i)))
    (h : ∀ i, High P (d+b) (F (X i) - G (X i)))
    (hf : f.OrderGE n) :
    High P (d+n*b) (F f - G f) := by
  have ord (i) : High P b (F (X i)) := by
    simpa using ((h i).mono (by omega : b ≤ _)).add (hg i)
  have ordW (v : List Bool) : High P (v.length*b) (G (W v)) := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,W_cons,map_mul]
      exact (hg i).mul ih
  have step (v : List Bool) :
      High P (d+v.length*b) (F (W v) - G (W v)) := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.length_cons,Nat.succ_mul,W_cons,map_mul,map_mul,show _ - _ =
        F (X i)*(F (W v)-G (W v)) + (F (X i)-G (X i))*G (W v) from ?_]
      · exact (((ord i).mul ih).mono (by omega)).add (((h i).mul (ordW v)).mono (by omega))
      noncomm_ring
  intro w hw hl
  rw [Series.sub_apply,hF.coeff,hG.coeff,← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← smul_sub, ← Series.sub_apply]
  by_cases hv : v.val.length < n
  · rw [hf _ hv,zero_smul]
  rw [step _ _ hw (hl.trans_le (by gcongr; omega)),smul_zero]
theorem difference_length (hp : SeesLength P) {F G : Change R} (hF : Aug F) (hG : Aug G)
    (h : ∀ i, High P (d+1) (F (X i) - G (X i)))
    (hf : f.OrderGE n) :
    High P (d+n) (F f - G f) := by
  simpa using difference hF hG 1 (fun i => hp.high (orderGE_one.mpr (hG i))) h hf
theorem difference_const {F G : Change R} (hF : Aug F) (hG : Aug G)
    (h : ∀ i, High P d (F (X i) - G (X i))) (f) :
    High P d (F f - G f) :=
  difference hF hG 0 (fun _ => High.bot) h (orderGE_zero f)
theorem next (hf : f.OrderGE n) (h : ∀ w : List Bool, w.length = n → f w = 0) :
    f.OrderGE (n+1) := by
  intro w hw
  rcases (Nat.lt_succ_iff.mp hw).lt_or_eq with hl|hl
  · exact hf w hl
  exact h w hl
theorem agree (h : (f-g).OrderGE n) {w : List Bool} (hw : w.length < n) :
    f w = g w := by simpa [sub_eq_zero] using h w hw
theorem extend_order (h : (f-g).OrderGE n) (hg : g.OrderGE n) :
    f.OrderGE n := by simpa using h.add hg
theorem extend_order' (h : (f-g).OrderGE n) (hf : f.OrderGE n) :
    g.OrderGE n := by simpa using hf.sub h
end filtration
section change
variable (ρ : ℤ_[2] →+* R)
public def Δ (s : Γ) : NC R := Series.map ρ (a.h s) - 1
public abbrev delta (s : Γ) : NC ℤ_[2] := a.Δ (.id _) s
@[simp] theorem aug_Δ (s) : aug (a.Δ ρ s) = 0 := by simp [Δ,a.aug_h]
theorem order_one (s) : (a.Δ ρ s).OrderGE 1 := orderGE_one.mpr (a.aug_Δ ..)
theorem map_h (s) : Series.map ρ (a.h s) = 1 + a.Δ ρ s := by simp [Δ]
@[simp] theorem Δ_one : a.Δ ρ 1 = 0 := by simp [Δ,a.h_one]
@[simp] theorem Δ_c : a.Δ ρ a.c = 0 := by simp [Δ,a.h_c]
@[simp] theorem map_delta (s) : Series.map ρ (a.delta s) = a.Δ ρ s := by
  simp [delta,Δ]
theorem Δ_apply (s w) : a.Δ ρ s w = ρ (a.delta s w) := by
  rw [← map_delta, map_apply]
public def act (s : Γ) : Change R :=
  Series.subst (fun i => Series.map ρ (a.φ s (X i))) (by simp [a.aug_φ])
theorem augAct (s) : Aug (a.act ρ s) := by intro i; simp [act,a.aug_φ]
theorem map_φ (s f) : Series.map ρ (a.φ s f) = a.act ρ s (Series.map ρ f) := by
  have h : Aug (a.φ s) := by intro i; rw [a.aug_φ,aug_X]
  erw [h.eq,map_subst]; rfl
theorem cocycle (s t) :
    1 + a.Δ ρ (s*t) = (1 + a.Δ ρ s) * a.act ρ s (1 + a.Δ ρ t) := by
  simp only [← map_h,a.h_mul,map_mul,map_φ]
theorem extend_right (s t) :
    a.Δ ρ (s*t) - a.Δ ρ s = (1 + a.Δ ρ s) * a.act ρ s (a.Δ ρ t) := by
  have h := a.cocycle ρ s t
  rw [map_add,map_one,mul_add,mul_one,add_assoc,add_right_inj] at h
  rw [h]; abel
theorem act_c (i) : (1 + X i) * a.act ρ a.c (1 + X i) = 1 := by
  have h := congrArg (Series.map ρ) (a.φ_c i)
  rw [map_mul,map_φ,map_add,map_one,map_X] at h
  exact h
public def Inertia (s : Γ) (P : Bool → NC R) : Prop :=
  a.act ρ s (1 + X false) = P false ∧
  (1 + a.Δ ρ s) * a.act ρ s (1 + X true) = P true * (1 + a.Δ ρ s)
theorem inertia_one (h : a.χ s = 1) :
    a.Inertia ρ s (fun i => 1 + X i) := by
  obtain ⟨hx,hy⟩ := a.φ_ker h
  apply_fun Series.map ρ at hx hy
  simp only [map_mul,map_φ,map_h,map_add (Series.map ρ),map_one,map_X] at hx hy
  exact ⟨hx,hy⟩
theorem inertia_g : a.Inertia ρ a.g (fun i => (1 + X i)^5) := by
  obtain ⟨hx,hy⟩ := a.φ_g
  apply_fun Series.map ρ at hx hy
  simp only [map_mul,map_pow,map_φ,map_h,map_add (Series.map ρ),map_one,map_X] at hx hy
  exact ⟨hx,hy⟩
variable {a ρ} {P : Probe}
theorem conjugate {u p q v : NC R} (hu : aug u = 1)
    (eq : u * (1+v) = p * u)
    (hp : High P n (p-(1+q)))
    (hc : High P n (q*(u-1)-(u-1)*q)) :
    High P n (v-q) := by
  refine High.cancel hu ?_
  rw [show u*(v-q) = u*(1+v)-u-u*q from by noncomm_ring,eq,
    show p*u-u-u*q = (p-(1+q))*u + (q*(u-1)-(u-1)*q) from by noncomm_ring]
  exact (hp.right _).add hc
theorem Inertia.approx {p q : Bool → NC R} (h : a.Inertia ρ s p)
    (hp : ∀ i, High P n (p i - (1 + q i)))
    (hc : High P n (q true * a.Δ ρ s - a.Δ ρ s * q true)) (i) :
    High P n (a.act ρ s (X i) - q i) := by
  cases i with
  | false => simpa [← h.1] using hp false
  | true =>
    have eq := h.2
    rw [map_add,map_one] at eq
    exact conjugate (by simp) eq (hp true) (by simpa)
variable (a ρ) in
public def Near (s : Γ) (P : Probe) (d : ℕ) : Prop :=
  ∀ i, High P (d+1) (a.act ρ s (X i) - X i)
theorem commY_high (hs : (a.Δ ρ s).OrderGE d) :
    High allWords (d+1) (X true * a.Δ ρ s - a.Δ ρ s * X true) := by
  rw [high_iff]
  refine OrderGE.sub ?_ (hs.mul (orderGE_X _))
  rw [Nat.add_comm]
  exact (orderGE_X _).mul hs
theorem near (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d) :
    a.Near ρ s allWords d :=
  (a.inertia_one ρ h).approx (q := X) (by simp) (commY_high hs)
theorem Near.err (h : a.Near ρ s P d) (hp : SeesLength P) (ht : (a.Δ ρ t).OrderGE e) :
    High P (d+e) (a.Δ ρ (s*t) - a.Δ ρ s - a.Δ ρ t - a.Δ ρ s * a.Δ ρ t) := by
  have high : High P (d+e) (a.act ρ s (a.Δ ρ t) - a.Δ ρ t) :=
    difference_length hp (a.augAct ρ s) aug_id h ht
  rw [extend_right,sub_sub,← one_add_mul,← mul_sub]
  exact high.left _
theorem translate (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d)
    (ht : (a.Δ ρ t).OrderGE e) :
    (a.Δ ρ (s*t) - a.Δ ρ t - a.Δ ρ s).OrderGE (d+e) := by
  rw [sub_right_comm]
  exact extend_order (high_iff.mp ((near h hs).err sees_all ht)) (hs.mul ht)
theorem translate_top (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d)
    (t) :
    (a.Δ ρ (s*t) - a.Δ ρ t - a.Δ ρ s).OrderGE (d+1) :=
  translate h hs (a.order_one ρ t)
theorem translate_order (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d) (t) :
    (a.Δ ρ (s*t) - a.Δ ρ t).OrderGE d :=
  extend_order ((translate_top h hs t).mono (by omega)) hs
theorem χ_div (h : a.χ s = a.χ t) : a.χ (s/t) = 1 := by
  rw [div_eq_mul_inv,map_mul,h,←map_mul,mul_inv_cancel,map_one]
theorem reflect (h : a.χ s = a.χ t)
    (hd : (a.Δ ρ s - a.Δ ρ t).OrderGE d) :
    (a.Δ ρ (s/t)).OrderGE d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hl := translate_top (χ_div h) (ih (hd.mono (by omega))) t
    rw [div_mul_cancel] at hl
    exact extend_order' hl hd
theorem reflect_top (h : a.χ s = a.χ t)
    (hd : (a.Δ ρ (s/t)).OrderGE d) :
    (a.Δ ρ s - a.Δ ρ t - a.Δ ρ (s/t)).OrderGE (d+1) := by
  simpa using translate_top (χ_div h) hd t
theorem χ_swap (a : Actor A Γ) (s t) : a.χ (s*t) = a.χ (t*s) := by
  simp [mul_comm]
end change
section commutator
public def comm (s t : Γ) : Γ := (s*t)/(t*s)
@[simp] theorem χ_comm (s t) : a.χ (comm s t) = 1 := χ_div (a.χ_swap s t)
variable {a} {ρ : ℤ_[2] →+* R}
theorem swap_est {P : Probe} (hp : SeesLength P)
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e) {k : ℕ}
    (ns : a.Near ρ s P (d+k)) (nt : a.Near ρ t P (e+k)) :
    High P (d+e+k)
      (a.Δ ρ (s*t) - a.Δ ρ (t*s) - (a.Δ ρ s * a.Δ ρ t - a.Δ ρ t * a.Δ ρ s)) := by
  have h := ns.err hp ht
  have h' := nt.err hp hs
  rw [show d+k+e=d+e+k by omega] at h
  rw [show e+k+d=d+e+k by omega] at h'
  convert h.sub h' using 1; abel
theorem comm_order
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e)
    (ns : a.Near ρ s allWords d) (nt : a.Near ρ t allWords e) :
    (a.Δ ρ (comm s t)).OrderGE (d+e) := by
  apply reflect (a.χ_swap ..)
  apply extend_order (high_iff.mp (swap_est sees_all hs ht (k:=0) ns nt))
  exact (hs.mul ht).sub ((ht.mul hs).mono (by omega))
theorem comm_approx {P : Probe} (hp : SeesLength P)
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e)
    (hc : (a.Δ ρ (comm s t)).OrderGE (d+e))
    (ns : a.Near ρ s P (d+1)) (nt : a.Near ρ t P (e+1)) :
    High P (d+e+1) (a.Δ ρ (comm s t) - (a.Δ ρ s * a.Δ ρ t - a.Δ ρ t * a.Δ ρ s)) := by
  have h := hp.high (reflect_top (a.χ_swap s t) hc)
  simpa [comm] using (swap_est hp hs ht ns nt).sub h
end commutator
public structure IA (d : ℕ) (s : Γ) : Prop where
  ker : a.χ s = 1
  ord : (a.delta s).OrderGE d
@[simp] theorem ia_one : a.IA d 1 := ⟨by simp, by simp [delta]⟩
theorem continuous_delta (w : List Bool) : Continuous (fun s => a.delta s w) := by
  simp only [delta,Δ,map_id,Series.sub_apply]
  exact (a.continuous_h w).sub continuous_const
theorem compact_ia (d) : IsCompact {s | a.IA d s} := by
  let := a.compact
  rw [show {s | a.IA d s} =
    {s | a.χ s = 1} ∩ ⋂ (w : List Bool) (_ : w.length < d), {s | a.delta s w = 0} from ?_]
  · exact ((isClosed_eq a.continuous_χ continuous_const).inter
      (isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_eq (a.continuous_delta w) continuous_const)).isCompact
  · ext
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨h.ker,h.ord⟩, fun h => ⟨h.1,h.2⟩⟩
namespace IA
variable {a}
theorem map (hs : a.IA d s) (ρ : ℤ_[2] →+* R) :
    (a.Δ ρ s).OrderGE d := by
  rw [← map_delta]; exact hs.ord.map ρ
theorem mono (hs : a.IA d s) (he : e ≤ d) : a.IA e s :=
  ⟨hs.ker, hs.ord.mono he⟩
theorem mul (hs : a.IA d s) (ht : a.IA d t) : a.IA d (s*t) :=
  ⟨by simp [hs.ker,ht.ker], extend_order (translate_order hs.ker hs.ord t) ht.ord⟩
theorem pow (hs : a.IA d s) (k : ℕ) : a.IA d (s^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact ih.mul hs
theorem mul_apply (hs : a.IA d s) (t) {w : List Bool} (hw : w.length ≤ d) :
    a.delta (s*t) w = a.delta t w + a.delta s w := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← Series.sub_apply]
  exact agree (translate_top hs.ker hs.ord t) (by omega)
theorem pow_apply (hs : a.IA d s) (k : ℕ) {w : List Bool} (hw : w.length ≤ d) :
    a.delta (s^k) w = k * a.delta s w := by
  induction k with
  | zero => simp [delta]
  | succ k ih =>
    rw [pow_succ', hs.mul_apply _ hw, ih,Nat.cast_succ,add_mul,one_mul]
theorem comm_normal (hs : a.IA d s) (t) : a.IA d (comm s t) := by
  have h : (a.delta (t*s) - a.delta t).OrderGE d := by
    rw [extend_right]
    exact (hs.ord.alg _ (a.augAct _ t)).mul_left _
  exact ⟨a.χ_comm .., reflect (a.χ_swap ..) (by
    simpa using (translate_order hs.ker hs.ord t).sub h)⟩
theorem comm_add (hs : a.IA d s) (ht : a.IA e t) : a.IA (d+e) (comm s t) :=
  ⟨a.χ_comm .., comm_order hs.ord ht.ord (near hs.ker hs.ord) (near ht.ker ht.ord)⟩
end IA
section scale
public def scale (r : R) : Change R :=
  Series.subst (fun i => r • X i) (by simp)
@[simp] theorem scale_X (r : R) (i) : scale r (X i) = r • X i := subst_X ..
theorem augScale (r : R) : Aug (scale r) := by intro; simp
theorem scale_W (r : R) (w : List Bool) :
    scale r (W w) = r ^ w.length • W w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [W_cons,map_mul,scale_X,ih,smul_mul_assoc,mul_smul_comm,List.length_cons,
      pow_succ',mul_smul]
theorem scale_apply (r : R) (f) (w : List Bool) :
    scale r f w = r ^ w.length * f w := by
  rw [(augScale r).coeff,Finset.sum_eq_single_of_mem (⟨w,le_refl _⟩ : Word _ w.length) (by simp)]
  · simp [scale_W,mul_comm]
  · intro v _ hv
    have : v.val ≠ w := fun h => hv (BWord.ext h)
    simp [scale_W,this]
theorem leading_scale {F : Change R} (hF : Aug F) (r : R)
    (hx : ∀ i, (F (X i) - r • X i).OrderGE 2)
    {f : NC R} (hf : f.OrderGE d) :
    (F f - scale r f).OrderGE (d+1) := by
  rw [← high_iff,Nat.add_comm]
  exact difference_length sees_all hF (augScale r) (fun i => by rw [scale_X,high_iff]; exact hx i) hf
theorem leading_apply {F : Change R} (hF : Aug F) (r : R)
    (hx : ∀ i, (F (X i) - r • X i).OrderGE 2)
    {f g : NC R} (hf : f.OrderGE d) (hg : aug g = 1)
    {w : List Bool} (hw : w.length ≤ d) :
    (g * F f) w = r ^ w.length * f w := by
  have high := ((orderGE_one.mpr (by simp [hg] : aug (g-1) = 0)).mul (hf.alg F hF))
  rw [sub_mul,one_mul] at high
  rw [agree high (by omega), agree (leading_scale hF r hx hf) (by omega),scale_apply]
theorem one_plus_power {f : NC R} (hf : f.OrderGE 1) (k : ℕ) :
    ((1 + f)^k - (1 + (k:R) • f)).OrderGE 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul]
    convert! (ih.mul_right (1+f)).add ((hf.smul (k:R)).mul hf) using 1
    noncomm_ring
theorem act_g_leading (ρ : ℤ_[2] →+* R) (i) :
    (a.act ρ a.g (X i) - (5:R) • X i).OrderGE 2 := by
  rw [← high_iff]
  refine (a.inertia_g ρ).approx (q := fun i => (5:R) • X i) (fun j => ?_) ?_ i
  · rw [high_iff]; simpa using one_plus_power (R:=R) (orderGE_X j) 5
  · rw [smul_mul_assoc,mul_smul_comm,← smul_sub,high_iff]
    exact (high_iff.mp (commY_high (a.order_one ρ a.g))).smul _
theorem IA.raise {a : Actor A Γ} (hs : a.IA d s) :
    a.IA (d+1) ((a.g*s) / (s^(5^d) * a.g)) := by
  let t := s^(5^d)
  have ht : a.IA d t := hs.pow _
  have h : a.χ (a.g*s) = a.χ (t*a.g) := by simp [hs.ker,ht.ker]
  refine ⟨χ_div h, reflect h ?_⟩
  intro w hw
  rw [Series.sub_apply,ht.mul_apply _ (by omega), ← sub_sub, ← Series.sub_apply,
    extend_right, leading_apply (a.augAct _ _) 5 (a.act_g_leading _) hs.ord (by simp) (by omega),
    hs.pow_apply (5^d) (by omega)]
  rcases (Nat.lt_succ_iff.mp hw).lt_or_eq with h|h
  · simp [hs.ord w h]
  · simp [h]
end scale
end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Orbit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor
variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}
theorem period_ne : period ≠ 0 := by simp [period,Real.pi_ne_zero]
public def Z (s : Γ) := A * a.ψ (1 + a.Δ a.ι s)
theorem transfer_point (s : Γ) (p : MvPolynomial (Option (List Bool)) ℚ)
    (h : MvPolynomial.aeval (tuple A period) p = 0) :
    MvPolynomial.aeval (tuple (a.Z s) (a.ι (a.χ s) * period)) p = 0 := by
  rw [Z,← map_h]; exact a.transfer s p h
theorem transfer_zero {w : List Bool} (h : A w = 0) (s : Γ) : a.Z s w = 0 := by
  simpa [tuple] using a.transfer_point s (MvPolynomial.X (some w)) (by simpa [tuple])
@[simp] theorem Z_one : a.Z 1 = A := by simp [Z]
@[simp] theorem Z_c : a.Z a.c = A := by simp [Z]
@[simp] theorem Z_mul_c (s : Γ) : a.Z (s*a.c) = a.Z s := by
  rw [Z,cocycle]; simp [Z]
include a in
theorem aug_assoc : aug A = 1 := a.kz.nil
@[simp] theorem aug_Z (s) : aug (a.Z s) = 1 := by simp [Z,a.aug_assoc,a.aug_ψ]
theorem Z_diff (s t) :
    a.Z s - a.Z t = A * a.ψ (a.Δ a.ι s - a.Δ a.ι t) := by
  rw [Z,Z,←mul_sub,←map_sub]; simp
theorem Z_base (s) :
    a.Z s - A = A * a.ψ (a.Δ a.ι s) := by simpa using a.Z_diff s 1
theorem Z_extend (s t) :
    a.Z (s*t) - a.Z s = a.Z s * a.ψ (a.act a.ι s (a.Δ a.ι t)) := by
  rw [Z_diff,extend_right,map_mul,← mul_assoc,Z]
theorem augPsi : Aug a.ψ := by intro i; rw [a.aug_ψ,aug_X]
theorem ψ_leading (i : Bool) :
    (a.ψ (X i) - period • X i).OrderGE 2 := by
  rw [← high_iff]
  have hx : High allWords 2
      (exp (period • X i) - (1 + period • X i) : NC ℂ) := by
    rw [high_iff]
    refine next (by simp : OrderGE _ 1) ?_
    intro w hw
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp hw; simp
  cases i with
  | false => simpa [← a.ψ_X] using hx
  | true =>
    have eq := a.ψ_Y
    rw [map_add,map_one] at eq
    refine conjugate a.aug_assoc eq hx ?_
    have h : (A - 1).OrderGE 1 := by simp [a.aug_assoc]
    have hp : (period • X true : NC ℂ).OrderGE 1 := by simp
    rw [high_iff]
    exact (hp.mul h).sub (h.mul hp)
theorem displacement (hs : (a.delta s).OrderGE d) {w : List Bool} (hw : w.length ≤ d) :
    a.Z s w - A w = period ^ w.length * a.ι (a.delta s w) := by
  rw [← Series.sub_apply,Z_base,← map_delta,leading_apply a.augPsi period a.ψ_leading
    (hs.map _) a.aug_assoc hw,map_apply]
theorem delta_zero (hs : (a.delta s).OrderGE d)
    {w : List Bool} (hw : w.length ≤ d) (h : a.Z s w = A w) :
    a.delta s w = 0 := by
  have e := a.displacement hs hw
  rw [h,sub_self] at e
  apply a.injective; rw [map_zero]
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ period_ne)
theorem IA.translate_Z {a : Actor A Γ} (hs : a.IA d s) (t)
    {w : List Bool} (hw : w.length ≤ d) :
    a.Z (s*t) w = a.Z t w + period ^ w.length * a.ι (a.delta s w) := by
  rw [add_comm,← sub_eq_iff_eq_add,← Series.sub_apply,Z_diff,
    leading_apply a.augPsi period a.ψ_leading (translate_order hs.ker (hs.map _) _)
      a.aug_assoc hw,
    agree (translate_top hs.ker (hs.map _) _) (by omega), Δ_apply]
theorem IA.fixed {a : Actor A Γ} (hs : a.IA d s) (t)
    {w : List Bool} (hw : w.length < d) :
    a.Z (s*t) w = a.Z t w := by
  rw [hs.translate_Z t hw.le, hs.ord w hw]; simp
theorem delta_two (s) : (a.delta s).OrderGE 2 := by
  refine next (a.order_one _ _) ?_
  intro w hw
  refine a.delta_zero (a.order_one _ _) hw.le ?_
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hw
  rw [a.transfer_zero (a.kz.letter i),a.kz.letter]
public def bracketXY (R : Type*) [CommRing R] : NC R :=
  W [false,true] - W [true,false]
theorem bracket_order (R : Type*) [CommRing R] : (bracketXY R).OrderGE 2 :=
  (orderGE_W _).sub (orderGE_W _)
@[simp] theorem map_bracket {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) :
    Series.map ρ (bracketXY R) = bracketXY S := by simp [bracketXY]
include a in
theorem first_value {w : List Bool} (hw : w.length = 2) :
    24 * A w = period^2 * bracketXY ℂ w := by
  have he : 24 * A [false,true] = period^2 := by
    rw [a.kz.digit_two,period,mul_pow,Complex.I_sq]; ring
  have hs := a.kz.shuffle [true] [false]
  rw [a.kz.letter,zero_mul,shuffleSum_cons_cons] at hs
  rcases w with _|⟨i,w⟩
  · simp at hw
  obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (show w.length=1 by simpa using hw)
  by_cases e : i = j
  · subst j
    have hz : A [i,i] = 0 := a.kz.replicate i (by decide : 2 ≠ 0)
    cases i <;> simp [bracketXY,hz]
  simp at hs
  cases i <;> cases j <;> simp_all [bracketXY]
  linear_combination 24 * hs - he
theorem Z_first (s : Γ) {w : List Bool} (hw : w.length = 2) :
    24 * a.Z s w = (a.ι (a.χ s) * period)^2 * bracketXY ℂ w := by
  have hb : algebraMap ℚ ℂ (bracketXY ℚ w) = bracketXY ℂ w := by
    rw [← map_apply,map_bracket]
  have h := a.transfer_point s
    (24 * MvPolynomial.X (some w) - MvPolynomial.X none ^2 * MvPolynomial.C (bracketXY ℚ w))
  simp only [map_sub,map_mul,map_ofNat,map_pow,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
    tuple,hb,sub_eq_zero] at h
  exact h (a.first_value hw)
theorem Z_xy (s : Γ) :
    a.Z s [false,true] = (a.ι (a.χ s) * period)^2/24 := by
  have h := a.Z_first s (w := [false,true]) rfl
  simp [bracketXY] at h
  linear_combination h/24
theorem ker_ia (h : a.χ s = 1) : a.IA 3 s := by
  refine ⟨h,next (a.delta_two s) (fun w hw => a.delta_zero (a.delta_two s) hw.le ?_)⟩
  apply mul_left_cancel₀ (by norm_num : (24 : ℂ) ≠ 0)
  rw [a.Z_first s hw,h,map_one,one_mul,a.first_value hw]
theorem delta_g :
    (a.delta a.g - bracketXY ℤ_[2]).OrderGE 3 := by
  refine next ((a.delta_two _).sub (bracket_order _)) ?_
  intro w hw
  rw [Series.sub_apply,sub_eq_zero]
  apply a.injective
  rw [← map_apply a.ι (bracketXY _),map_bracket]
  apply mul_left_cancel₀ (pow_ne_zero w.length period_ne)
  rw [← a.displacement (a.delta_two _) hw.le,hw]
  have h := a.Z_first a.g hw
  rw [a.χ_g,map_ofNat] at h
  linear_combination h/24 - a.first_value hw/24
theorem Δ_g {R : Type*} [CommRing R] (ρ : ℤ_[2] →+* R) :
    (a.Δ ρ a.g - bracketXY R).OrderGE 3 := by
  simpa using a.delta_g.map ρ
public def depth : Probe where
  sees _ := True
  factor := fun _ => ⟨trivial,trivial⟩
  rank := List.count true
  rank_add _ _ := List.count_append
theorem Z_depth (s) : High depth 1 (a.Z s - 1) := by
  intro w _ hw
  change w.count true < 1 at hw
  rw [Series.sub_apply]
  by_cases h : w = []
  · rw [h,← aug_apply,aug_Z]; simp
  have e : w = List.replicate w.length false := by
    rw [List.eq_replicate_length]
    rintro (_|_) hi
    · rfl
    · have := List.count_pos_iff.mpr hi; omega
  rw [a.transfer_zero (by rw [e,a.kz.replicate false (by simpa)])]
  simp [h]
public structure Twist (L : ℂ) (B : NC ℂ) (F : Change ℂ) : Prop where
  augFn : Aug F
  one : aug B = 1
  dep : High depth 1 (B - 1)
  x : F (1 + X false) = exp (L • X false)
  y : B * F (1 + X true) = exp (L • X true) * B
section twist
variable {L : ℂ} {B C : NC ℂ} {F G : Change ℂ}
theorem expY_depth (L : ℂ) :
    High depth 1 (exp (L • X true) - 1 : NC ℂ) := by
  intro w _ hw
  change w.count true < 1 at hw
  by_cases h : w = []
  · rw [h,←aug_apply]; simp
  rw [Series.sub_apply,exp,univariate_smul_X_apply,if_neg]
  · simp [h]
  · rintro ⟨e,_⟩
    apply_fun List.count true at e
    simp at e
    have := List.length_pos_iff.mpr h
    omega
theorem Twist.no_conjugation (h : Twist L B F) :
    High depth 2 (F (X true) - (exp (L • X true)-1)) := by
  have eq := h.y
  rw [map_add,map_one] at eq
  exact conjugate h.one eq (by simp) (((expY_depth L).mul h.dep).sub (h.dep.mul (expY_depth L)))
theorem Twist.diff (h : Twist L B F) (h' : Twist L C G) (f) :
    High depth 2 (F f - G f) := by
  refine difference_const h.augFn h'.augFn ?_ _
  rintro (_|_)
  · have e := h.x.trans h'.x.symm
    simp at e
    simp [e]
  · simpa using h.no_conjugation.sub h'.no_conjugation
theorem scale_exp (k : ℂ) (i) :
    scale k (exp (L • X i)) = exp ((k*L) • X i) := by
  rw [scale,subst_exp,map_smul,subst_X,← mul_smul,mul_comm]
theorem aug_scale (k : ℂ) (f) : aug (scale k f) = aug f :=
  aug_subst _ _ _
theorem Twist.scaled (h : Twist L B F) (k : ℂ) :
    Twist (k*L) (scale k B) ((scale k).comp F) where
  augFn i := by rw [AlgHom.comp_apply,aug_scale,h.augFn i]
  one := by rw [aug_scale,h.one]
  dep := by
    rw [← map_one (scale k),← map_sub]
    intro w hw hl
    rw [scale_apply,h.dep _ hw hl,mul_zero]
  x := by rw [AlgHom.comp_apply,h.x,scale_exp]
  y := by rw [AlgHom.comp_apply,← map_mul,h.y,map_mul,scale_exp]
end twist
theorem twistBase : Twist period A a.ψ where
  augFn := a.augPsi
  one := a.aug_assoc
  dep := by simpa using a.Z_depth 1
  x := a.ψ_X
  y := a.ψ_Y
public def Acts (s : Γ) (k : ℂ) : Prop :=
  Twist (k * period) (a.Z s) (a.ψ.comp (a.act a.ι s))
theorem aug_comp (s) : Aug (a.ψ.comp (a.act a.ι s)) := by
  intro i; rw [AlgHom.comp_apply,a.aug_ψ,a.augAct]
theorem loop_pow (k : ℕ) (i) :
    (exp (period • X i) : NC ℂ)^k = exp (((k:ℂ)*period) • X i) := by
  rw [← exp_nsmul,mul_smul,Nat.cast_smul_eq_nsmul]
theorem acts_nat {k : ℕ} (h : a.Inertia a.ι s (fun i => (1 + X i)^k)) :
    a.Acts s k where
  augFn := a.aug_comp s
  one := a.aug_Z s
  dep := a.Z_depth s
  x := by rw [AlgHom.comp_apply,h.1,map_pow,a.ψ_X,loop_pow]
  y := by
    have hs : SemiconjBy A (a.ψ (1 + X true)) (exp (period • X true)) := a.ψ_Y
    rw [AlgHom.comp_apply,Z,mul_assoc,←map_mul,h.2,map_mul,map_pow,←mul_assoc,
      hs.pow_right k,loop_pow,mul_assoc]
theorem acts_ker (h : a.χ s = 1) : a.Acts s 1 := by
  rw [← Nat.cast_one (R:=ℂ)]
  exact a.acts_nat (by simpa using a.inertia_one a.ι h)
theorem acts_g : a.Acts a.g 5 := by simpa using a.acts_nat (a.inertia_g a.ι)
theorem loop_inv (i) :
    (exp ((-1*period) • X i) : NC ℂ) * exp (period • X i) = 1 := by
  rw [neg_one_mul,neg_smul,← exp_add ((Commute.refl (period • X i : NC ℂ)).neg_left)]
  simp
theorem acts_c : a.Acts a.c (-1) where
  augFn := a.aug_comp a.c
  one := a.aug_Z a.c
  dep := a.Z_depth a.c
  x := by
    rw [AlgHom.comp_apply]
    symm
    refine left_inv_eq_right_inv (loop_inv false) ?_
    rw [←a.ψ_X,←map_mul,a.act_c,map_one]
  y := by
    rw [AlgHom.comp_apply,Z_c]
    have e : exp ((-1*period) • X true) * A * a.ψ (1 + X true) = A := by
      rw [mul_assoc,a.ψ_Y,← mul_assoc,loop_inv,one_mul]
    conv => lhs; lhs; rw [← e]
    rw [mul_assoc,← map_mul,a.act_c,map_one,mul_one]
variable {a}
theorem Acts.compare {k : ℂ} (h : a.Acts s k) (t : Γ) :
    High depth 2 (a.Z (s*t) - a.Z s - scale k (a.Z t - A)) := by
  have hz : High depth 1 (a.Z (s*t) - a.Z s) := by
    simpa using (a.Z_depth (s*t)).sub (a.Z_depth s)
  have hs := a.twistBase.scaled k
  have hg : High depth 1 (a.Z s - scale k A) := by
    simpa using h.dep.sub hs.dep
  rw [Z_extend] at hz ⊢
  rw [Z_base,map_mul]
  have hd := h.diff hs (a.Δ a.ι t)
  rw [AlgHom.comp_apply,AlgHom.comp_apply] at hd
  convert! (hg.mul (hz.cancel h.one)).add (hd.left (scale k A)) using 1
  rw [sub_mul,mul_sub]; abel
section displacement
public def move (a : Actor A Γ) (w : List Bool) (s : Γ) := a.Z s w - A w
variable {w : List Bool} (hw : w.count true = 1)
include hw
theorem Acts.move {k : ℂ} (h : a.Acts s k) (t : Γ) :
    a.move w (s*t) = a.move w s + k ^ w.length * a.move w t := by
  have e := h.compare t w trivial (show w.count true < 2 by omega)
  rw [Series.sub_apply,Series.sub_apply,scale_apply,Series.sub_apply] at e
  unfold Actor.move
  linear_combination e
theorem move_add (hs : a.χ s = 1) (t) :
    a.move w (s*t) = a.move w s + a.move w t := by
  rw [(a.acts_ker hs).move hw,one_pow,one_mul]
theorem move_div (h : a.χ s = a.χ t) :
    a.move w (s/t) = a.move w s - a.move w t := by
  rw [eq_sub_iff_add_eq, ← move_add hw (χ_div h), div_mul_cancel]
theorem move_pow (hs : a.χ s = 1) (k : ℕ) :
    a.move w (s^k) = k * a.move w s := by
  induction k with
  | zero => simp [move]
  | succ k ih =>
    rw [pow_succ',move_add hw hs,ih,Nat.cast_succ]; ring
theorem move_comm (hs : a.χ s = 1) (ht : a.χ t = 1) :
    a.move w (comm s t) = 0 := by
  rw [comm,move_div hw (a.χ_swap ..),move_add hw hs,move_add hw ht]; abel
theorem exists_move_ia (ho : Odd w.length) (h : ∃ s, a.move w s ≠ 0) :
    ∃ s, a.IA w.length s ∧ a.move w s ≠ 0 := by
  suffices ∀ d ≤ w.length, ∃ s, a.IA d s ∧ a.move w s ≠ 0 from this _ le_rfl
  intro d hd
  induction d with
  | zero =>
    obtain ⟨s,hs⟩ := h
    refine ⟨comm a.c s, ⟨a.χ_comm ..,orderGE_zero _⟩, ?_⟩
    have hc : a.move w a.c = 0 := by simp [move]
    have he : a.move w (s*a.c) = a.move w s := by simp [move]
    rw [comm,move_div hw (a.χ_swap ..),a.acts_c.move hw,hc,ho.neg_one_pow,he,
        zero_add,neg_one_mul,← neg_add',← two_mul]
    simp [hs]
  | succ d ih =>
    obtain ⟨s,hs,hne⟩ := ih (by omega)
    refine ⟨_,hs.raise,?_⟩
    have hk := hs.pow (5^d)
    have ne : (5:ℂ)^w.length - 5^d ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (pow_lt_pow_right₀ (by decide : 1 < 5) hd).ne'
    rw [move_div hw (by rw [map_mul,map_mul,hs.ker,hk.ker,mul_one,one_mul]),
      a.acts_g.move hw,move_add hw hk.ker,move_pow hw hs.ker,
      Nat.cast_pow,Nat.cast_ofNat,add_comm,add_sub_add_right_eq_sub,← sub_mul]
    exact mul_ne_zero ne hne
end displacement
end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Lead ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor
variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}
public abbrev F := ZMod 2
public abbrev SF := NC F
public def red : ℤ_[2] →+* F := PadicInt.toZMod
public abbrev shadow (s : Γ) : SF := a.Δ red s
public def visible : Probe where
  sees := Gap true
  factor h := ⟨h.left,h.right⟩
  rank := List.length
  rank_add _ _ := List.length_append
theorem sees_visible : SeesLength visible := rfl
theorem self_add_f (f : SF) : f+f = 0 := by
  apply Series.ext; intro l _
  simp [CharTwo.add_self_eq_zero]
theorem neg_f (f : SF) : -f = f :=
  neg_eq_of_add_eq_zero_left (self_add_f f)
theorem sub_f (f g : SF) : f-g = f+g := by rw [sub_eq_add_neg,neg_f]
public def adY (f : SF) := ((X true : SF)) * f - f * ((X true : SF))
public structure Tri (f : SF) (u : List Bool) : Prop where
  ord : f.OrderGE (weight u)
  central : High visible (weight u + 1 + 1) (adY f)
  pivot : f (symbol u) = 1
  lower {v} (hw : weight v = weight u) (lt : v < u) : f (symbol v) = 0
namespace Tri
variable {f g : SF} {u v w : List Bool}
theorem gap_symbol (u : List Bool) : visible.sees (symbol u) :=
  (Gap.cons_iff.mp (symbol_spaced u)).1
theorem adY_sub : adY (f-g) = adY f - adY g := by
  unfold adY; rw [mul_sub,sub_mul]; abel
theorem congr (hf : Tri f u) (hg : g.OrderGE (weight u))
    (he : High visible (weight u+1) (g-f)) :
    Tri g u := by
  have eq (v) (h : weight v = weight u) : g (symbol v) = f (symbol v) := by
    have l : visible.rank (symbol v) < weight u + 1 := by
      show (symbol v).length < weight u + 1
      simp [h]
    simpa [sub_eq_zero] using he _ (gap_symbol v) l
  refine ⟨hg,?_,(eq _ rfl).trans hf.pivot, fun hw lt => (eq _ hw).trans (hf.lower hw lt)⟩
  have hy := sees_visible.high (orderGE_X (R:=F) (b:=.top) true)
  have h : High visible (weight u+1+1) (adY (g-f)) :=
    ((hy.mul he).mono (by omega)).sub (he.mul hy)
  rw [adY_sub] at h
  simpa using h.add hf.central
theorem congr_order (hf : Tri f u) (he : (g-f).OrderGE (weight u+1)) : Tri g u :=
  hf.congr (extend_order (he.mono (by omega)) hf.ord) (sees_visible.high he)
theorem split_coeff (hf : f.OrderGE m) (hg : g.OrderGE n)
    {p q : List Bool} (hm : p.length = m) (hn : q.length = n) :
    (f*g) (p ++ q) = f p * g q := by
  rw [Series.mul_apply _ _ Bound.top_allows,sum_splits]
  rw [Finset.sum_eq_single_of_mem p.length (by simp)]
  · simp
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · rw [hf _ (by rw [List.length_take]; omega),zero_mul]
    ·
      rename_i hi
      simp at hi
      rw [hg _ (by rw [List.length_drop,List.length_append]; omega),mul_zero]
theorem must_end (hf : Tri f u) {p : List Bool} (hl : p.length = weight u)
    (hp : Spaced p) (hn : f p ≠ 0) :
    p.getLast? ≠ some false := by
  intro he
  obtain ⟨q,rfl⟩ := List.getLast?_eq_some_iff.mp he
  have h := hf.central (true :: (q ++ [false])) hp
    (show (true :: _).length < _ by rw [List.length_cons,hl]; omega)
  apply hn
  rw [adY, Series.sub_apply, X_mul_apply_cons _ _ _ Bound.top_allows,
    ← List.cons_append, split_coeff hf.ord (orderGE_X _)
      (by simpa using hl) (by simp)] at h
  simpa using h
theorem symbol_cons (b : Bool) (w : List Bool) :
    symbol (b :: w) = symbol w ++ symbol [b] := symbol_append [b] w
private theorem block_split {x y : List Bool} (b : Bool)
    (h : symbol [b] = x ++ y) (hx : x.getLast? = some true) : y = [] := by
  obtain ⟨p,rfl⟩ := List.getLast?_eq_some_iff.mp hx
  rw [List.append_assoc,List.singleton_append] at h
  cases b
  · change [false,false,true] = _ at h
    rcases p with _|⟨_,_|⟨_,_|⟨_,p⟩⟩⟩ <;> simp at h
    exact h.2.2
  · change [false,true] = _ at h
    rcases p with _|⟨_,_|⟨_,p⟩⟩ <;> simp at h
    exact h.2
theorem split_symbol {x y : List Bool}
    (h : x ++ y = symbol w) (hx : x.getLast? ≠ some false) :
    ∃ r s, w = r ++ s ∧ x = symbol s ∧ y = symbol r := by
  induction w generalizing y with
  | nil =>
    simp at h
    exact ⟨[],[],rfl,h⟩
  | cons b w ih =>
    rw [symbol_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨p,e,rfl⟩|⟨p,rfl,e⟩
    · obtain ⟨r,s,rfl,rfl,rfl⟩ := ih e.symm
      exact ⟨b :: r,s,rfl,rfl,(symbol_cons ..).symm⟩
    cases he : p.getLast? with
    | none =>
      simp at he; subst p
      exact ⟨[b],w,rfl,by simp,e.symm⟩
    | some c =>
      cases c
      · exact (hx (by simp [he])).elim
      · obtain rfl := block_split b e he
        exact ⟨[],_,rfl,by rw [symbol_cons]; simpa using h, rfl⟩
theorem lower_mul (hf : Tri f u) (hg : Tri g v)
    (hw : weight w = weight (v ++ u)) (lt : w < v ++ u) :
    (f*g) (symbol w) = 0 := by
  rw [weight_append] at hw
  rw [Series.mul_apply _ _ Bound.top_allows]
  refine Finset.sum_eq_zero fun ⟨p,q⟩ hpq => ?_
  have e : p ++ q = symbol w := mem_splits.mp hpq
  have hl := congrArg List.length e
  rw [List.length_append,symbol_length] at hl
  by_cases h : f p = 0
  · rw [h,zero_mul]
  rcases lt_trichotomy p.length (weight u) with hm|hm|hm
  · exact (h (hf.ord _ hm)).elim
  · have hp : Spaced p := by
      have hg := symbol_spaced w
      rw [← e,Spaced,← List.cons_append] at hg
      exact hg.left
    obtain ⟨r,s,rfl,rfl,rfl⟩ := split_symbol e (hf.must_end hm hp h)
    simp only [symbol_length] at hm hl
    have hr : weight r = weight v := by omega
    rcases lt_trichotomy r v with lt'|rfl|gt
    · rw [hg.lower hr lt',mul_zero]
    · exact (h (hf.lower hm ((lt_after_prefix _).mp lt))).elim
    · exact ((lt.trans (lt_append_left_of_not_prefix gt
        (not_prefix_of_wt hr.symm gt.ne) u)).not_ge (le_append r s)).elim
  · rw [hg.ord q (by omega),mul_zero]
theorem mul (hf : Tri f u) (hg : Tri g v) : Tri (f*g) (v ++ u) where
  ord := by rw [weight_append,Nat.add_comm]; exact hf.ord.mul hg.ord
  central := by
    rw [show adY (f*g) = adY f * g + f * adY g by
      simp only [adY,mul_sub,sub_mul,mul_assoc]; abel, weight_append]
    exact ((hf.central.mul (sees_visible.high hg.ord)).mono (by omega)).add
      (((sees_visible.high hf.ord).mul hg.central).mono (by omega))
  pivot := by
    rw [symbol_append,split_coeff hf.ord hg.ord (symbol_length _) (symbol_length _),
      hf.pivot,hg.pivot,mul_one]
  lower := hf.lower_mul hg
theorem sub_left (hf : Tri f u) (hg : Tri g v) (lt : v < u) (hw : weight v = weight u) :
    Tri (f-g) v where
  ord := (hw.symm ▸ hf.ord : f.OrderGE (weight v)).sub hg.ord
  central := by
    rw [adY_sub]
    apply High.sub _ hg.central
    rw [hw]; exact hf.central
  pivot := by rw [sub_f,Series.add_apply,hf.lower hw lt,hg.pivot,zero_add]
  lower hw' lt' := by rw [Series.sub_apply,hf.lower (hw'.trans hw) (lt'.trans lt),
    hg.lower hw' lt',sub_zero]
theorem bracket (hf : Tri f u) (hg : Tri g v) (lt : u ++ v < v ++ u) :
    Tri (f*g - g*f) (u ++ v) :=
  (hf.mul hg).sub_left (hg.mul hf) lt (by simp [add_comm])
theorem invisible_yy (n : ℕ) : High visible n (((X true : SF)) * ((X true : SF))) := by
  intro w h _
  have ne : [true,true] ≠ w := by
    rintro rfl
    exact (Gap.cons_iff.mp h).2 rfl rfl
  simp [X,ne]
theorem invisible_double (f : SF) (n : ℕ) : High visible n (adY (adY f)) := by
  rw [show adY (adY f) = ((X true : SF)) * ((X true : SF)) * f + f * (((X true : SF)) * ((X true : SF))) by
    unfold adY
    simp only [sub_f,mul_add,add_mul,mul_assoc]
    rw [add_assoc, ← add_assoc (((X true : SF)) * (f * ((X true : SF)))),self_add_f,zero_add]]
  exact ((invisible_yy n).right f).add ((invisible_yy n).left f)
theorem eq_singleton {b : Bool} (h : weight v = weight [b]) : v = [b] := by
  rcases v with _|⟨c,_|⟨b',v⟩⟩
  · cases b <;> simp at h
  · cases c <;> cases b <;> simp_all
  · have := digit_ge c
    have := digit_ge b'
    cases b <;> simp at h <;> omega
theorem basis (b : Bool) :
    Tri (adY (W (List.replicate (digit b - 1) false))) [b] where
  ord := by
    have h := orderGE_W (R:=F) (b:=.top) (List.replicate (digit b - 1) false)
    have y := orderGE_X (R:=F) (b:=.top) true
    rw [List.length_replicate] at h
    have := digit_ge b
    rw [weight_cons,weight_nil]
    exact ((y.mul h).mono (by omega)).sub ((h.mul y).mono (by omega))
  central := invisible_double _ _
  pivot := by
    rw [show symbol [b] = List.replicate (digit b - 1) false ++ [true] by cases b <;> rfl,
      adY, sub_f]
    cases b <;> simp [X,List.replicate_succ]
  lower hw lt := (lt.ne (eq_singleton hw)).elim
end Tri
theorem bracket_xy : bracketXY F = adY ((X false : SF)) := by
  rw [bracketXY,adY,sub_f,sub_f,add_comm]
  simp [X]
theorem tri_g : Tri (a.shadow a.g) [true] := by
  have h : Tri (adY ((X false : SF))) [true] := Tri.basis true
  rw [← bracket_xy] at h
  exact h.congr_order (a.Δ_g red)
section three
private def err_c (i : Bool) : SF := a.act red a.c (X i) - X i
private theorem err_c_eq (i : Bool) :
    a.err_c i = X i * a.act red a.c (X i) := by
  have h := a.act_c red i
  rw [map_add,map_one,add_mul,one_mul,mul_add,mul_one,add_assoc,
      add_eq_left,← add_assoc] at h
  rw [err_c,sub_f,eq_neg_of_add_eq_zero_left h,neg_f]
private theorem err_order (i) : (a.err_c i).OrderGE 2 := by
  rw [err_c_eq]
  exact (orderGE_X _).mul (orderGE_one.mpr (a.augAct ..))
private theorem err_top (i) : (a.err_c i - X i * X i).OrderGE 3 := by
  rw [err_c_eq,← mul_sub]
  exact (orderGE_X _).mul (a.err_order i)
private theorem act_c_diff {f : SF} (h : f.OrderGE d) :
    (a.act red a.c f - f).OrderGE (1+d) := by
  rw [← high_iff]
  exact difference_length sees_all (a.augAct _ _) aug_id
    (fun i => high_iff.mpr (a.err_order i)) h
private theorem err_y : High visible 3 (a.err_c true) := by
  simpa using (sees_visible.high (a.err_top true)).add (Tri.invisible_yy 3)
private theorem act_c_bracket :
    Tri (a.act red a.c (bracketXY F) - bracketXY F) [false] := by
  have b : Tri (adY (((X false : SF))*((X false : SF)))) [false] := by
    rw [X,W_mul_W]
    exact Tri.basis false
  refine b.congr (a.act_c_diff (bracket_order _)) ?_
  let x := a.act red a.c ((X false : SF))
  rw [bracket_xy,show _ - _ = (a.err_c true * x - x * a.err_c true)
    + adY (a.err_c false - ((X false : SF))*((X false : SF))) from ?_]
  · have hx : High visible 1 x :=
      sees_visible.high (orderGE_one.mpr (a.augAct ..))
    have he := sees_visible.high (a.err_top false)
    have hy := sees_visible.high (orderGE_X (R:=F) (b:=.top) true)
    exact ((a.err_y.mul hx).sub (hx.mul a.err_y)).add ((hy.mul he).sub (he.mul hy))
  · simp only [adY,x,err_c,map_sub,map_mul,mul_sub,sub_mul]; abel
theorem tri_three : Tri (a.shadow (comm a.c a.g)) [false] := by
  have h : Tri (a.shadow (a.c * a.g) - a.shadow (a.g * a.c)) [false] := by
    have e₁ := a.extend_right red a.c a.g
    have e₂ := a.extend_right red a.g a.c
    simp [sub_eq_zero] at e₁ e₂
    apply a.act_c_bracket.congr_order
    unfold shadow
    rw [e₁,e₂,sub_sub_sub_comm,← map_sub]
    exact a.act_c_diff (a.Δ_g red)
  apply h.congr_order
  simpa [comm] using (reflect_top (a.χ_swap ..) (reflect (a.χ_swap ..) h.ord)).neg
end three
section bracket
private theorem fifth (i : Bool) : ((1 + X i : SF)^5 - (1 + X i)).OrderGE 4 := by
  have frob (f : SF) : (1 + f)^2 = 1 + f^2 := by
    rw [sq,sq,add_mul,one_mul,mul_add,mul_one,add_assoc,
      ← add_assoc f,self_add_f,zero_add]
  rw [pow_succ,show 4=2*2 by rfl,pow_mul,frob,frob,add_mul,one_mul,add_sub_cancel_left,
    ← pow_mul]
  exact ((orderGE_X _).pow 4).mul_right _
variable {a} {u v : List Bool}
private theorem two_estimates (hs : Tri (a.shadow s) u)
    (hχ : a.χ s = 1 ∨ (s = a.g ∧ u = [true])) :
    a.Near red s allWords (weight u) ∧
      a.Near red s visible (weight u + 1) := by
  rcases hχ with h | ⟨rfl,rfl⟩
  · exact ⟨near h hs.ord, (a.inertia_one red h).approx (q:=X) (by simp) hs.central⟩
  · exact ⟨(a.inertia_g red).approx (q:=X)
      (fun i => high_iff.mpr ((fifth i).mono (by simp))) (commY_high hs.ord),
      (a.inertia_g red).approx (q:=X)
        (fun i => sees_visible.high (fifth i)) hs.central⟩
theorem triangular_comm
    (hs : Tri (a.shadow s) u) (ht : Tri (a.shadow t) v)
    (hχ : a.χ s = 1) (hτ : a.χ t = 1 ∨ (t = a.g ∧ v = [true]))
    (lt : u ++ v < v ++ u) :
    Tri (a.shadow (comm s t)) (u ++ v) := by
  obtain ⟨ns,ms⟩ := two_estimates hs (.inl hχ)
  obtain ⟨nt,mt⟩ := two_estimates ht hτ
  have hc := comm_order hs.ord ht.ord ns nt
  apply (hs.bracket ht lt).congr
  · rw [weight_append]; exact hc
  · rw [weight_append]; exact comm_approx sees_visible hs.ord ht.ord hc ms mt
theorem IA.square (hs : a.IA d s) :
    (a.shadow (s^2)).OrderGE (d+d) := by
  have h := translate hs.ker (hs.map red) (hs.map red)
  rw [sub_sub,self_add_f,sub_zero] at h
  rw [sq]
  exact h
theorem Tri.correct (hs : Tri (a.shadow s) u) (ht : a.IA d t) (h : weight u < d+d) :
    Tri (a.shadow (t^2 * s)) u :=
  hs.congr_order ((translate_order (ht.pow 2).ker ht.square s).mono (by omega))
end bracket
private theorem closed_full {I : Type*} [Finite I] [LinearOrder I]
    {S : Set (I → ℤ_[2])} (hc : IsClosed S)
    (hz : 0 ∈ S) (ha : ∀ x y, x ∈ S → y ∈ S → x+y ∈ S)
    (ht : ∀ i, ∃ v ∈ S, red (v i) = 1 ∧ ∀ j < i, red (v j) = 0)
    (x : I → ℤ_[2]) : x ∈ S := by
  have sm (v) (hv : v ∈ S) (r : ℤ_[2]) : r • v ∈ S := by
    induction r using PadicInt.denseRange_natCast.induction_on with
    | hp => exact hc.preimage (continuous_id.smul continuous_const)
    | ih n =>
      induction n with
      | zero => simpa
      | succ n ih => rw [Nat.cast_succ,add_smul,one_smul]; exact ha _ _ ih hv
  choose v hv diag lower using ht
  let := Fintype.ofFinite I
  let M : Matrix I I ℤ_[2] := Matrix.of (fun i j => v j i)
  have eq : red M.det = 1 := by
    rw [RingHom.map_det, Matrix.det_of_isLowerTriangular]
    · exact Finset.prod_eq_one fun i _ => diag i
    · intro i j h; exact lower j i h
  have sur : Function.Surjective M.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
    exact ne_zero_of_eq_one eq
  obtain ⟨y,rfl⟩ := sur x
  rw [show M.mulVec y = ∑ i, y i • v i by
    ext; simp [Matrix.mulVec,M,dotProduct,mul_comm]]
  exact Finset.sum_induction _ _ ha hz (fun i _ => sm _ (hv i) _)
public def ordinary (l : Ly) : List Bool := symbol l.1
theorem ordinary_length (l : Ly) : (ordinary l).length = degLy l := symbol_length l.1
theorem z_length (hn : 1 ≤ n) : (code [n]).length = n := code_length (by simpa)
public def Flat (n : ℕ) (s : Γ) : Prop := a.delta s (code [n]) = 0
public def Tests (n : ℕ) : Prop := ∀ l : Ly, degLy l = n →
  ∃ s, a.IA n s ∧ Tri (a.shadow s) l.1 ∧ (Several l → a.Flat n s)
public def Detection (n : ℕ) : Prop := ∀ s, a.IA n s →
  (∀ l, degLy l = n → a.delta s (ordinary l) = 0) →
  a.IA (n+1) s
variable {a}
private theorem lift_cond (ht : a.Tests n) (hn : 3 ≤ n) (flat : Prop) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ (flat → a.Flat n s) ∧
      ∀ l, degLy l = n → (flat → Several l) → a.delta s (ordinary l) = x l := by
  let I := {l // degLy l = n ∧ (flat → Several l)}
  let f (s : Γ) (i : I) := a.delta s (ordinary i.1)
  let S := {s | a.IA n s} ∩ {s | flat → a.Flat n s}
  suffices (fun i => x i.1) ∈ f '' S by
    obtain ⟨s,⟨hi,hf⟩,e⟩ := this
    exact ⟨s,hi,hf,fun l hl hm => congrFun e ⟨l,hl,hm⟩⟩
  have : Finite I := Finite.of_injective (fun i => (⟨i.1.1,i.2.1⟩ : HWords n)) (by
    intro i j h
    exact Subtype.ext (Subtype.ext (congrArg (fun w : HWords n => w.1) h)))
  apply closed_full
  · have hf : Continuous f := continuous_pi fun _ => a.continuous_delta _
    refine (((a.compact_ia n).inter_right ?_).image hf).isClosed
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_eq (a.continuous_delta _) continuous_const)
  · exact ⟨1,by simp [S,Flat,delta],by ext; simp [f,delta]⟩
  · rintro _ _ ⟨s,⟨hi,hf⟩,rfl⟩ ⟨t,⟨hj,hg⟩,rfl⟩
    change a.IA n t at hj
    refine ⟨t*s, ⟨hj.mul hi,?_⟩, ?_⟩
    · intro h
      rw [Flat,hj.mul_apply _ (z_length (by omega)).le,hf h,hg h,add_zero]
    · funext i
      exact hj.mul_apply s ((ordinary_length _).trans i.2.1).le
  · intro i
    obtain ⟨s,hi,hp,hf⟩ := ht i.1 i.2.1
    refine ⟨f s, ⟨s,⟨hi, fun h => hf (i.2.2 h)⟩,rfl⟩, ?_, fun j h => ?_⟩
    · dsimp [f]; rw [← Δ_apply]
      exact hp.pivot
    · dsimp [f]; rw [← Δ_apply]
      exact hp.lower (j.2.1.trans i.2.1.symm) h
theorem Tests.lift (ht : a.Tests n) (hn : 3 ≤ n) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ ∀ l, degLy l = n → a.delta s (ordinary l) = x l := by
  simpa using lift_cond ht hn False x
theorem Tests.liftSeveral (ht : a.Tests n) (hn : 3 ≤ n) (x : Ly → ℤ_[2]) :
    ∃ s, a.IA n s ∧ a.Flat n s ∧
      ∀ l, degLy l = n → Several l → a.delta s (ordinary l) = x l := by
  simpa using lift_cond ht hn True x
private theorem correct_step {u : List Bool}
    (ht : a.Tests d) (hd : a.Detection d)
    (h : 3 ≤ d) (hw : d < weight u) (hw' : weight u < d+d)
    (hex : ∃ s, a.IA d s ∧ Tri (a.shadow s) u) :
    ∃ s, a.IA (d+1) s ∧ Tri (a.shadow s) u := by
  obtain ⟨s,hs,hp⟩ := hex
  have ex (l : Ly) : ∃ x, degLy l = d → -a.delta s (ordinary l) = 2*x := by
    by_cases hl : degLy l = d
    · have dv : 2 ∣ -a.delta s (ordinary l) := by
        have e : red (-a.delta s (ordinary l)) = 0 := by
          rw [map_neg,←Δ_apply]
          have hz : a.shadow s (ordinary l) = 0 := hp.ord _ (by rwa [ordinary_length,hl])
          rw [show a.Δ red s = a.shadow s from rfl,hz,neg_zero]
        change _ ∈ RingHom.ker PadicInt.toZMod at e
        rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
          Ideal.mem_span_singleton,Nat.cast_ofNat] at e
      obtain ⟨x,e⟩ := dv
      exact ⟨x,fun _ => e⟩
    exact ⟨0,fun h => (hl h).elim⟩
  choose x hx using ex
  obtain ⟨t,it,eq⟩ := ht.lift h x
  refine ⟨_, hd _ ((it.pow 2).mul hs) ?_, hp.correct it hw'⟩
  intro l hl
  have hll := ((ordinary_length l).trans hl).le
  rw [(it.pow 2).mul_apply _ hll,it.pow_apply _ hll,eq l hl,Nat.cast_ofNat,
    ← hx _ hl,add_neg_cancel]
theorem ge_three {w : List Bool} (h : Lyndon w) (hne : w ≠ [true]) :
    3 ≤ weight w := by
  obtain ⟨_,rfl⟩ := h.starts_three hne
  simp
theorem tests_step (hn : 3 ≤ n) (ih : ∀ d, 3 ≤ d → d < n → a.Tests d ∧ a.Detection d) :
    a.Tests n := by
  rintro ⟨w,hw⟩ h
  change weight w = n at h
  subst n
  rcases hw.cases with rfl | ⟨k,rfl⟩ | hm
  · simp at hn
  · suffices ∃ s, a.IA (weight (singleThree k)) s ∧ Tri (a.shadow s) (singleThree k) by
      obtain ⟨s,hi,hp⟩ := this
      exact ⟨s,hi,hp,fun h => (not_several_oneThree k h).elim⟩
    cases k with
    | zero => exact ⟨_, a.ker_ia (a.χ_comm ..), a.tri_three⟩
    | succ k =>
      let d := weight (singleThree k)
      have hd : 3 ≤ d := by simp [d]
      have he : weight (singleThree (k+1)) = d+1+1 := by simp [d]; omega
      obtain ⟨ht,hdet⟩ := ih d hd (by omega)
      obtain ⟨ht',hdet'⟩ := ih (d+1) (by omega) (by omega)
      rw [he]
      refine correct_step ht' hdet' (by omega) (by omega) (by omega)
        (correct_step ht hdet hd (by omega) (by omega) ?_)
      obtain ⟨s,hi,hp,-⟩ := ht (oneThree k) rfl
      rw [singleThree_succ]
      exact ⟨comm s a.g, hi.comm_normal _, triangular_comm hp a.tri_g hi.ker
        (.inr ⟨rfl,rfl⟩) (List.cons_lt_cons_iff.mpr (.inl (by decide)))⟩
  · obtain ⟨u,v,rfl,hu,hv,hun,hvn,lt⟩ := hw.split hm
    rw [weight_append] at hn ih ⊢
    have h1 := ge_three hu hun
    have h2 := ge_three hv hvn
    obtain ⟨s,hs,hp,-⟩ := (ih _ h1 (by omega)).1 ⟨u,hu⟩ rfl
    obtain ⟨t,ht,hq,-⟩ := (ih _ h2 (by omega)).1 ⟨v,hv⟩ rfl
    have hc := hs.comm_add ht
    refine ⟨_,hc,triangular_comm hp hq hs.ker (.inl ht.ker) lt,fun _ => ?_⟩
    exact a.delta_zero hc.ord (z_length (by omega)).le
      (sub_eq_zero.mp (move_comm (by simp [code_count_true]) hs.ker ht.ker))
end Actor
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Independence ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.Curves
namespace Actor
open MvPolynomial
variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {I : Type*} {n : ℕ}
private theorem release [DecidableEq I] (p : MvPolynomial I ℚ) (x : I → ℂ) (i : I) (z : ℂ)
    (h : {t | aeval (Function.update x i t) p = z}.Infinite) :
    aeval x p = z := by
  let y := Function.update (fun j => Polynomial.C (x j)) i Polynomial.X
  have ev (t : ℂ) : (aeval y p).eval t = aeval (Function.update x i t) p := by
    let F : Polynomial ℂ →ₐ[ℚ] ℂ := (Polynomial.aeval t).restrictScalars ℚ
    change F (aeval y p) = _
    rw [comp_aeval_apply]
    have : (fun j => F (y j)) = Function.update x i t := by
      funext j
      by_cases hj : j = i
      · subst j; simp [y,F]
      · simp [y,F,hj]
    rw [this]
  have e : aeval y p = Polynomial.C z := by
    apply Polynomial.eq_of_infinite_eval_eq
    simpa only [ev,Polynomial.eval_C]
  have := ev (x i)
  rwa [e,Polynomial.eval_C,Function.update_eq_self,eq_comm] at this
public def Rich (L : Ly → List Bool) (l : Ly) : Prop :=
  ∀ s, {z | ∃ t, a.Z t (L l) = z ∧
    ∀ j, degLy j ≤ degLy l → j ≠ l → a.Z t (L j) = a.Z s (L j)}.Infinite
variable {L : Ly → List Bool}
theorem constant_all (π : I → Ly) (hi : Function.Injective π)
    (hr : ∀ i, a.Rich L (π i))
    (p : MvPolynomial I ℚ) (z : ℂ)
    (h : ∀ s : Γ, aeval (fun i => a.Z s (L (π i))) p = z)
    (x : I → ℂ) :
    aeval x p = z := by
  classical
  let Forced (S : Finset I) : Prop :=
    ∀ (y : I → ℂ) (s : Γ), (∀ i ∈ S, y i = a.Z s (L (π i))) → aeval y p = z
  suffices ∀ S, Forced S → aeval x p = z by
    apply this p.vars
    intro y s hs
    rw [← h s]
    exact eval₂Hom_congr' rfl (fun i hi _ => hs i hi) rfl
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hf
    rcases S.eq_empty_or_nonempty with e|he
    · exact hf x 1 (by simp [e])
    obtain ⟨i,hiS,hm⟩ := S.exists_max_image (degLy ∘ π) he
    apply ih (S.erase i) (Finset.erase_ssubset hiS)
    intro y s hs
    apply release p y i
    refine (hr i s).mono ?_
    rintro u ⟨t,rfl,ht⟩
    refine hf _ t fun j hj => ?_
    by_cases e : j = i
    · subst j; simp
    · rw [Function.update_of_ne e, hs j (Finset.mem_erase.mpr ⟨e,hj⟩),
        ht (π j) (hm j hj) (hi.ne e)]
theorem independent (π : I → Ly) (hi : Function.Injective π)
    (hr : ∀ i, a.Rich L (π i)) :
    AlgebraicIndependent ℚ (fun i => A (L (π i))) := by
  rw [algebraicIndependent_iff]
  intro p hp
  have h (s : Γ) : aeval (fun i => a.Z s (L (π i))) p = 0 := by
    have e := a.transfer_point s (rename (fun i => some (L (π i))) p)
    rw [aeval_rename,aeval_rename] at e
    exact e hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero, ← aeval_eq_eval]
  let F := Algebra.ofId ℚ ℂ
  apply (show Function.Injective F from F.injective)
  rw [comp_aeval_apply,map_zero]
  exact a.constant_all π hi hr p 0 h _
theorem transfer_value (s : Γ) (v : I → List Bool) (p : MvPolynomial I ℚ)
    (w : List Bool) (h : A w = aeval (fun i => A (v i)) p) :
    a.Z s w = aeval (fun i => a.Z s (v i)) p := by
  have e := a.transfer_point s (X (some w) - rename (fun i => some (v i)) p)
  simp only [map_sub,aeval_X,aeval_rename,sub_eq_zero] at e
  exact e h
theorem exists_poly {E : Type*} [Field E] [Algebra E ℂ] {z : ℂ}
    {g : I → ℂ} {d : I → ℕ} (hn : n ≠ 0)
    (hz : z ∈ Submodule.span E (Set.range (fun b : Exponents d n => Hoffman.monomial g b.1))) :
    ∃ p : MvPolynomial I E, z = aeval g p ∧ constantCoeff p = 0 := by
  classical
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b,hb⟩,rfl⟩ := hx
    have hne : b ≠ 0 := by rintro rfl; exact hn (by simpa using hb.symm)
    exact ⟨MvPolynomial.monomial b 1, by simp [aeval_monomial,Hoffman.monomial],
      by rw [constantCoeff_monomial,if_neg hne]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨p,rfl,hp⟩ := ih
    obtain ⟨q,rfl,hq⟩ := jh
    exact ⟨p+q,by simp [hp,hq]⟩
  | smul k x _ ih =>
    obtain ⟨p,rfl,hp⟩ := ih
    exact ⟨C k * p,by simp [hp,Algebra.smul_def]⟩
public abbrev Through (n : ℕ) := {l // degLy l ≤ n}
theorem expression (hn : n ≠ 0)
    (len : ∀ l, (L l).length = degLy l) (hr : ∀ i : Through n, a.Rich L i.1)
    {w : List Bool} (h : w.length = n) :
    ∃ p : MvPolynomial (Through n) ℚ,
      (∀ s, a.Z s w = aeval (fun i => a.Z s (L i.1)) p) ∧ constantCoeff p = 0 := by
  let g (i : Through n) := A (L i.1)
  have hg (i) : g i ∈ hoffSpan ℚ (degLy i.1) := by
    rw [← a.kz.spanning ℚ]
    exact coeff_mem (len _)
  have eq := span_monomials (a.kz.hoffSpans ℚ).toHoffMul n hg
    (a.independent Subtype.val Subtype.val_injective hr) Subtype.val (fun _ => rfl)
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  rw [← a.kz.spanning ℚ] at eq
  obtain ⟨p,hp,hc⟩ := exists_poly hn (eq.le (coeff_mem h))
  exact ⟨p,fun s => a.transfer_value s (fun i : Through n => L i.1) p w hp,hc⟩
theorem detection (hn : n ≠ 0) (hr : ∀ i : Through n, a.Rich ordinary i.1) :
    a.Detection n := by
  intro s hs he
  have zero (i : Through n) : a.delta s (ordinary i.1) = 0 := by
    rcases i.2.lt_or_eq with h|h
    · exact hs.ord _ (by rwa [ordinary_length])
    · exact he _ h
  have same : (fun i : Through n => a.Z s (ordinary i.1)) = fun i => a.Z 1 (ordinary i.1) := by
    funext i
    rw [Z_one,← sub_eq_zero,
      a.displacement hs.ord ((ordinary_length _).trans_le i.2),zero,
      map_zero,mul_zero]
  refine ⟨hs.ker,next hs.ord ?_⟩
  intro w hw
  apply a.delta_zero hs.ord hw.le
  obtain ⟨p,hp,-⟩ := a.expression hn ordinary_length hr hw
  calc
    a.Z s w = a.Z 1 w := by rw [hp s,same,← hp 1]
    _ = A w := by rw [Z_one]
theorem two_unique {l : Ly} (h : degLy l ≤ 2) : l = twoLetter := by
  by_contra hne
  exact Nat.not_lt.mpr h (ge_three l.2 (fun e => hne (Subtype.ext e)))
theorem rich_two (h : L twoLetter = [false,true]) : a.Rich L twoLetter := by
  let f (k : ℕ) := a.Z (a.g^k) (L twoLetter)
  have hi : Function.Injective f := by
    intro k m he
    simp only [f,h,Z_xy,map_pow,a.χ_g,map_ofNat,mul_pow,
      div_left_inj' (by norm_num : (24:ℂ) ≠ 0)] at he
    replace he := mul_right_cancel₀ (pow_ne_zero _ period_ne) he
    rw [pow_right_comm, pow_right_comm (5:ℂ) m] at he
    have he' : ((5:ℕ)^2)^k = ((5:ℕ)^2)^m := by exact_mod_cast he
    exact (pow_right_strictMono₀ (by decide)).injective he'
  intro s
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨k,rfl⟩
  exact ⟨_,rfl,fun j hj ne => (ne (two_unique hj)).elim⟩
theorem rich_shift {l : Ly} (len : ∀ j, (L j).length = degLy j)
    {s : Γ} (hs : a.IA (degLy l) s)
    (hne : a.delta s (L l) ≠ 0)
    (hz : ∀ j, degLy j = degLy l → j ≠ l → a.delta s (L j) = 0) :
    a.Rich L l := by
  intro t
  let f (k : ℕ) := a.Z (s^k * t) (L l)
  have hi : Function.Injective f := by
    intro k m h
    unfold f at h
    rw [(hs.pow k).translate_Z t (len l).le,(hs.pow m).translate_Z t (len l).le,
        add_right_inj, mul_right_inj' (pow_ne_zero _ period_ne),
        hs.pow_apply k (len l).le,hs.pow_apply m (len l).le] at h
    exact_mod_cast mul_right_cancel₀ hne (a.injective h)
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨k,rfl⟩
  refine ⟨_,rfl,fun j hj hjl => ?_⟩
  rcases hj.lt_or_eq with lt|eq
  · exact (hs.pow k).fixed t ((len j).trans_lt lt)
  · have hw := ((len j).trans eq).le
    rw [(hs.pow k).translate_Z t hw,hs.pow_apply k hw,hz j eq hjl]
    simp
theorem ordinary_step (l : Ly) (ht : 3 ≤ degLy l → a.Tests (degLy l)) :
    a.Rich ordinary l := by
  rcases le_or_gt (degLy l) 2 with h|h
  · rw [two_unique h]; exact a.rich_two rfl
  obtain ⟨s,hs,he⟩ := (ht h).lift h (fun j => if j = l then 1 else 0)
  exact a.rich_shift ordinary_length hs (by simp [he l rfl])
    (fun j hj hne => by rw [he j hj,if_neg hne])
theorem layer (n : ℕ) (hn : 3 ≤ n) : a.Tests n ∧ a.Detection n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ht : a.Tests n := tests_step hn (fun d hd hdn => ih d hdn hd)
    refine ⟨ht, a.detection (by omega) (fun i => a.ordinary_step i.1 (fun hi => ?_))⟩
    rcases i.2.lt_or_eq with h|h
    · exact (ih _ h hi).1
    · rwa [h]
theorem ordinary_rich (l : Ly) : a.Rich ordinary l :=
  a.ordinary_step l fun h => (a.layer _ h).1
include a in
theorem ordinary_independent :
    AlgebraicIndependent ℚ (fun l => A (ordinary l)) :=
  a.independent id Function.injective_id a.ordinary_rich
theorem exists_move {w : List Bool} (hw : w.length ≠ 0) (hne : A w ≠ 0) :
    ∃ s, a.move w s ≠ 0 := by
  by_contra! hf
  obtain ⟨p,hp,hc⟩ := a.expression hw ordinary_length (fun i => a.ordinary_rich _) rfl
  have h (s : Γ) : aeval (fun i => a.Z s (ordinary i.1)) p = A w :=
    (hp s).symm.trans (sub_eq_zero.mp (hf s))
  have := a.constant_all Subtype.val Subtype.val_injective (fun i => a.ordinary_rich _)
    p (A w) h 0
  rw [aeval_eq_constantCoeff_of_vars (by intros; rfl),hc,map_zero] at this
  exact hne this.symm
private theorem not_several {l : Ly} (h : ¬Several l) (hl : 3 ≤ degLy l) :
    ∃ k, l = oneThree k := by
  rcases l.2.cases with he|⟨k,he⟩|he
  · simp [degLy,he] at hl
  · exact ⟨k,Subtype.ext he⟩
  · exact (h he).elim
private theorem few_unique {l j : Ly} (he : degLy j = degLy l) (h : 3 ≤ degLy l)
    (hj : ¬Several j) (hl : ¬Several l) :
    j = l := by
  obtain ⟨k,rfl⟩ := not_several hl h
  obtain ⟨m,rfl⟩ := not_several hj (by rwa [he])
  simp at he; rw [he]
theorem nonflat (hn : 2 ≤ n) (ho : Odd n) :
    ∃ s, a.IA n s ∧ a.delta s (code [n]) ≠ 0 := by
  have hl := z_length (n:=n) (by omega)
  have ha := admissible_singleton.mpr hn
  have hne : A (code [n]) ≠ 0 := by simp [a.kz.mzv ha,ha.mzv_pos.ne']
  have e := exists_move_ia (w := code [n]) (by simp [code_count_true]) (by rwa [hl])
    (a.exists_move (by omega) hne)
  rw [hl] at e
  obtain ⟨s,hs,h⟩ := e
  rw [move,a.displacement hs.ord hl.le] at h
  exact ⟨s,hs,fun hz => h (by rw [hz,map_zero,mul_zero])⟩
private theorem rich_several {l : Ly} (hl : 3 ≤ degLy l) (hm : Several l) :
    a.Rich modified l := by
  obtain ⟨s,hs,hf,he⟩ := (a.layer _ hl).1.liftSeveral hl (fun j => if j = l then 1 else 0)
  apply a.rich_shift modified_length hs
  · rw [modified_several hm]
    change a.delta s (ordinary l) ≠ 0
    rw [he l rfl hm, if_pos rfl]
    exact one_ne_zero
  · intro j hj hne
    by_cases h : Several j
    · rw [modified_several h]
      exact (he j hj h).trans (if_neg hne)
    · rw [modified_single h,hj]
      exact hf
private theorem rich_one {l : Ly} (hl : 3 ≤ degLy l) (hm : ¬Several l) :
    a.Rich modified l := by
  have ho : Odd (degLy l) := by
    obtain ⟨k,e⟩ := not_several hm hl
    rw [e,degLy_oneThree]; exact ⟨k+1,by omega⟩
  obtain ⟨s,hs,hmoves⟩ := a.nonflat (by omega) ho
  obtain ⟨t,ht,hf,he⟩ := (a.layer _ hl).1.liftSeveral hl (fun j => -a.delta s (ordinary j))
  apply a.rich_shift modified_length (ht.mul hs)
  · rw [ht.mul_apply s (modified_length _).le,modified_single hm,hf,add_zero]
    exact hmoves
  · intro j hj hne
    have hjm : Several j := by
      by_contra h; exact hne (few_unique hj hl h hm)
    rw [ht.mul_apply s ((modified_length _).trans hj).le,
      modified_several hjm]
    change a.delta s (ordinary j) + a.delta t (ordinary j) = _
    rw [he j hj hjm,add_neg_cancel]
theorem modified_rich (l : Ly) : a.Rich modified l := by
  rcases le_or_gt (degLy l) 2 with h|h
  · rw [two_unique h]; exact a.rich_two modified_two
  by_cases hm : Several l
  · exact a.rich_several h hm
  exact a.rich_one h hm
include a in
theorem modified_independent :
    AlgebraicIndependent ℚ (fun l => A (modified l)) :=
  a.independent id Function.injective_id a.modified_rich
include a
open IntermediateField in
theorem generators_Q : AlgebraicIndependent ℚ generators := by
  apply (a.modified_independent.comp _ generatorLy_bijective.1).replace_singletons
  intro i
  obtain ⟨c,hc,he⟩ := a.kz.generator_eq i
  apply mem_acl.mp
  apply le_acl
  change A (modified (generatorLy i)) ∈ _
  have eq : A (modified (generatorLy i)) = (c : ℂ)⁻¹ * generators i := by
    rw [he,zsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hc),one_mul]
  rw [eq]
  exact mul_mem (inv_mem (intCast_mem _ _)) (mem_adjoin_simple_self ℚ (generators i))
theorem generators_qbar : AlgebraicIndependent qbar generators :=
  a.generators_Q.algebraicClosure
theorem basis : HoffmanBasis :=
  ⟨(a.kz.hoffSpans ℚ).basis a.generators_Q, (a.kz.hoffSpans qbar).basis a.generators_qbar⟩
theorem free : FreeGenerators :=
  ⟨(a.kz.hoffSpans ℚ).free a.generators_Q, (a.kz.hoffSpans qbar).free a.generators_qbar⟩
end Actor
open IntermediateField
theorem HoffmanBasis.assemblyStep : ActorAssembly → HoffmanBasis := by
  rintro ⟨_,_,_,_,⟨a⟩⟩
  exact a.basis
theorem FreeGenerators.assemblyStep : ActorAssembly → FreeGenerators := by
  rintro ⟨_,_,_,_,⟨a⟩⟩
  exact a.free
theorem PiOddIndependent.assemblyStep : FreeGenerators → PiOddIndependent := by
  intro h
  have hi : Function.Injective (Option.map (Sum.inl : ℕ → ℕ ⊕ Multi)) := by
    rintro (_|_) (_|_) <;> simp
  unfold PiOddIndependent
  apply (h.2.1.comp _ hi).replace_singletons
  intro i
  apply mem_acl.mp
  apply le_acl
  cases i with
  | none => exact pow_mem (mem_adjoin_simple_self (↥qbar) (Real.pi : ℂ)) 2
  | some n => exact mem_adjoin_simple_self (↥qbar) _
theorem mzvSpace_transcendental (h : HoffmanBasis) {n : ℕ} (hn : n ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (hmem : z ∈ mzvSpace qbar n) :
    Transcendental qbar z := by
  intro ha
  have hd : Disjoint (mzvSpace qbar n) (mzvSpace qbar 0) := by
    rw [(h.2.2.2 n).1, (h.2.2.2 0).1]
    exact h.2.1.disjoint_span_image (Set.disjoint_left.mpr (fun _ hw h0 =>
      hn ((Eq.symm hw).trans h0)))
  have hone : (1:ℂ) ∈ mzvSpace qbar 0 := by
    simpa using mzv_mem_space (E:=qbar) [] (admissible_digits [])
  have hc := isAlgebraic_iff_mem.mp ha
  have hz0 : z ∈ mzvSpace qbar 0 := by
    rw [← mul_one z]
    exact (mzvSpace qbar 0).smul_mem (⟨z,hc⟩ : qbar) hone
  exact hz (Submodule.disjoint_def.mp hd z hmem hz0)
theorem MZVTranscendence.assemblyStep : HoffmanBasis → MZVTranscendence := by
  intro h s hs hn
  exact mzvSpace_transcendental h (List.sum_pos s hs.1 hn).ne'
    (by exact_mod_cast hs.mzv_pos.ne') (mzv_mem_space s hs)
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Scales ===
section
namespace OAI.NumberTheory.Transcendence.LoopD
open Mobile PolyAction MixedTate.Kalman Filter Real
private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith
private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
private lemma log_le_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]
private lemma two_pow_ge_exp_half (n : ℕ) : Real.exp ((n : ℝ) / 2) ≤ (2 : ℝ) ^ n := by
  have h : (n : ℝ) / 2 ≤ (n : ℝ) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left log_two_ge_half (Nat.cast_nonneg n)
    linarith
  calc Real.exp ((n : ℝ) / 2) ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h
    _ = (2 : ℝ) ^ n := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  calc (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (n : ℝ) := Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg n); linarith)
private lemma two_pow_pow_le_exp (s k : ℕ) : (2 : ℝ) ^ (s ^ k) ≤ Real.exp ((s : ℝ) ^ k) := by
  simpa [Nat.cast_pow] using two_pow_le_exp (s ^ k)
private lemma two_pow_pow_ge_exp_half (s k : ℕ) : Real.exp ((s : ℝ) ^ k / 2) ≤ (2 : ℝ) ^ (s ^ k) := by
  simpa [Nat.cast_pow] using two_pow_ge_exp_half (s ^ k)
private lemma s_pow_mul_le {s : ℕ} (hs : 100 ≤ s) {a b : ℕ} (hab : a + 1 ≤ b) (c : ℝ) (hc : c ≤ s) :
    c * (s : ℝ) ^ a ≤ (s : ℝ) ^ b := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have h1 : c * (s : ℝ) ^ a ≤ (s : ℝ) * (s : ℝ) ^ a :=
    mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg s) a)
  rw [← pow_succ'] at h1
  exact h1.trans (pow_le_pow_right₀ hs1 hab)
private lemma s_pow_mul_le_half {s : ℕ} (hs : 100 ≤ s) {a b : ℕ} (hab : a + 1 ≤ b) (c : ℝ) (hc : 2 * c ≤ s) :
    c * (s : ℝ) ^ a ≤ (s : ℝ) ^ b / 2 := by
  have h := s_pow_mul_le hs hab (2 * c) hc
  linarith
private lemma s_pow_le_half {s : ℕ} (hs : 100 ≤ s) {a b : ℕ} (hab : a + 1 ≤ b) :
    (s : ℝ) ^ a ≤ (s : ℝ) ^ b / 2 := by
  have hsR : (100 : ℝ) ≤ s := by exact_mod_cast hs
  simpa using s_pow_mul_le_half hs hab 1 (by linarith)
private lemma level_le_exp_s21000 {s : ℕ} (hs : 100 ≤ s) {p : Nat.Primes} (hp : p.val ≤ s) :
    (level s p : ℝ) ≤ Real.exp ((s : ℝ) ^ 21000) := by
  rw [level, primary, digits_def, extra_def]
  push_cast
  have hsR : (100 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hpR : (p.val : ℝ) ≤ s := by exact_mod_cast hp
  have h1 : (p.val : ℝ) ^ (s ^ 20000) ≤ Real.exp ((s : ℝ) ^ 20001) := by
    have hlogp : Real.log (p.val : ℝ) ≤ s := (log_le_self hp_pos).trans hpR
    have heq : (p.val : ℝ) ^ (s ^ 20000) = Real.exp (((s ^ 20000 : ℕ) : ℝ) * Real.log (p.val : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hp_pos]
    rw [heq]
    apply Real.exp_le_exp.mpr
    push_cast
    have hmul : (s : ℝ) ^ 20000 * Real.log (p.val : ℝ) ≤ (s : ℝ) ^ 20000 * (s : ℝ) :=
      mul_le_mul_of_nonneg_left hlogp (pow_nonneg (Nat.cast_nonneg s) 20000)
    have hpow : (s : ℝ) ^ 20000 * (s : ℝ) ≤ (s : ℝ) ^ 20001 := by
      rw [mul_comm]; exact s_pow_mul_le hs (by omega) s le_rfl
    linarith
  have h2 : (2 : ℝ) ^ (s ^ 5000) + 1 ≤ Real.exp (2 * (s : ℝ) ^ 5000) := by
    have h2e : (2 : ℝ) ^ (s ^ 5000) ≤ Real.exp ((s : ℝ) ^ 5000) := two_pow_pow_le_exp s 5000
    have h1e : (1 : ℝ) ≤ Real.exp ((s : ℝ) ^ 5000) := Real.one_le_exp (pow_nonneg (Nat.cast_nonneg s) _)
    have h2s : (2 : ℝ) ≤ Real.exp ((s : ℝ) ^ 5000) := by
      have : (2 : ℝ) ≤ (s : ℝ) ^ 5000 := by
        have := pow_le_pow_right₀ hs1 (show 1 ≤ 5000 by omega); linarith
      linarith [Real.add_one_le_exp ((s : ℝ) ^ 5000)]
    have he : Real.exp (2 * (s : ℝ) ^ 5000) = Real.exp ((s : ℝ) ^ 5000) * Real.exp ((s : ℝ) ^ 5000) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul : Real.exp ((s : ℝ) ^ 5000) + 1 ≤ Real.exp ((s : ℝ) ^ 5000) * 2 := by linarith
    have hmul2 : Real.exp ((s : ℝ) ^ 5000) * 2 ≤ Real.exp ((s : ℝ) ^ 5000) * Real.exp ((s : ℝ) ^ 5000) :=
      mul_le_mul_of_nonneg_left h2s (Real.exp_nonneg _)
    linarith
  refine (mul_le_mul h1 h2 (by positivity) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ha : (s : ℝ) ^ 20001 ≤ (s : ℝ) ^ 21000 / 2 := s_pow_le_half hs (by omega)
  have hb : 2 * (s : ℝ) ^ 5000 ≤ (s : ℝ) ^ 21000 / 2 := s_pow_mul_le_half hs (by omega) 2 (by linarith)
  linarith
private lemma level_ge_two_pow_s20000 {s : ℕ} {p : Nat.Primes} :
    (2 : ℝ) ^ (s ^ 20000) ≤ (level s p : ℝ) := by
  rw [level, primary, digits_def, extra_def]
  push_cast
  have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  have h1 : (2 : ℝ) ^ (s ^ 20000) ≤ (p.val : ℝ) ^ (s ^ 20000) :=
    pow_le_pow_left₀ (by norm_num) hp2 _
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (s ^ 5000) + 1 := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (s ^ 5000) := pow_nonneg (by norm_num) _
    linarith
  calc (2 : ℝ) ^ (s ^ 20000) = (2 : ℝ) ^ (s ^ 20000) * 1 := (mul_one _).symm
    _ ≤ (p.val : ℝ) ^ (s ^ 20000) * ((2 : ℝ) ^ (s ^ 5000) + 1) :=
      mul_le_mul h1 h2 (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)
private lemma alphabet_le_exp {s : ℕ} :
    (alphabet s : ℝ) ≤ Real.exp ((s : ℝ) ^ 10000) := by
  rw [alphabet_def]; push_cast
  exact two_pow_pow_le_exp s 10000
private lemma alphabet_ge_exp_half {s : ℕ} :
    Real.exp ((s : ℝ) ^ 10000 / 2) ≤ (alphabet s : ℝ) := by
  rw [alphabet_def]; push_cast
  exact two_pow_pow_ge_exp_half s 10000
theorem WorldScales.assemblyStep : WorldScales := by
  unfold WorldScales
  rw [Filter.eventually_atTop]
  refine ⟨1000000, fun s hs p hp B hB b _ _ hb => ?_⟩
  have hsR : (1000000 : ℝ) ≤ s := by exact_mod_cast hs
  have hs100 : 100 ≤ s := by omega
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hB_pos : (0 : ℝ) < B := by linarith
  have hb' : 0 < Fintype.card b := Fintype.card_pos
  have hbR : (Fintype.card b : ℝ) ≤ s := by exact_mod_cast hb
  have h21000_exp : (s : ℝ) ^ 21000 ≤ Real.exp (s : ℝ) := by
    have hlog : Real.log (s : ℝ) ≤ (s : ℝ) / 65536 + 16 := by
      have hdiv : (s : ℝ) = ((s : ℝ) / (2 : ℝ) ^ 16) * (2 : ℝ) ^ 16 := by ring
      rw [hdiv, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log ((s : ℝ) / (2 : ℝ) ^ 16) ≤ (s : ℝ) / (2 : ℝ) ^ 16 := log_le_self (by positivity)
      have h2 : (16 : ℕ) * Real.log 2 ≤ 16 := by push_cast; linarith [log_two_le_one]
      norm_num at h1 h2 ⊢
      linarith
    have hmul : (21000 : ℝ) * Real.log (s : ℝ) ≤ s := by linarith
    have heq : (s : ℝ) ^ 21000 = Real.exp ((21000 : ℝ) * Real.log (s : ℝ)) := by
      rw [show (21000 : ℝ) = ((21000 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hs_pos]
    rw [heq]
    exact Real.exp_le_exp.mpr hmul
  have hlev_le : (level s p : ℝ) ≤ Real.exp ((s : ℝ) ^ 21000) := level_le_exp_s21000 hs100 hp
  have hlev_ge : (2 : ℝ) ^ (s ^ 20000) ≤ (level s p : ℝ) := level_ge_two_pow_s20000
  have hlev_ge_exp : Real.exp ((s : ℝ) ^ 20000 / 2) ≤ (level s p : ℝ) :=
    (two_pow_pow_ge_exp_half s 20000).trans hlev_ge
  have halb_le : (alphabet s : ℝ) ≤ Real.exp ((s : ℝ) ^ 10000) := alphabet_le_exp
  have halb_ge : Real.exp ((s : ℝ) ^ 10000 / 2) ≤ (alphabet s : ℝ) := alphabet_ge_exp_half
  have hover : overhead s B = Real.exp ((s : ℝ) ^ 25000) * B := overhead_def s B
  have hprec : precision s = Real.exp ((s : ℝ) ^ 30000) := precision_def s
  have hhcap : hcap s B = precision s * B / Real.exp ((s : ℝ) ^ 90) := hcap_def s B
  have hampF : ampFrame s = (s : ℝ) ^ 12000 := ampFrame_def s
  refine ⟨⟨hb', hb, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    change Real.exp ((s : ℝ) ^ 1000) ≤ (alphabet s : ℝ)
    exact (Real.exp_le_exp.mpr (s_pow_le_half hs100 (by omega))).trans halb_ge
  ·
    change Real.exp ((s : ℝ) ^ 250) ≤ (level s p : ℝ)
    exact (Real.exp_le_exp.mpr (s_pow_le_half hs100 (by omega))).trans hlev_ge_exp
  ·
    change (level s p : ℝ) ≤ Real.exp (overhead s B)
    rw [hover]
    refine hlev_le.trans (Real.exp_le_exp.mpr ?_)
    have h1 : (s : ℝ) ^ 21000 ≤ Real.exp ((s : ℝ) ^ 25000) := by
      have : (s : ℝ) ^ 21000 ≤ (s : ℝ) ^ 25000 := pow_le_pow_right₀ hs1 (by omega)
      linarith [Real.add_one_le_exp ((s : ℝ) ^ 25000)]
    exact h1.trans (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
  ·
    change (alphabet s : ℝ) ^ (Fintype.card b + 10) ≤ overhead s B
    rw [hover]
    have h1 : (alphabet s : ℝ) ^ (Fintype.card b + 10) ≤ Real.exp (((Fintype.card b + 10 : ℕ) : ℝ) * (s : ℝ) ^ 10000) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le _
    refine h1.trans ((Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_right (Real.exp_nonneg _) hB))
    push_cast
    have h2 : (Fintype.card b : ℝ) + 10 ≤ 2 * s := by linarith
    have h3 : ((Fintype.card b : ℝ) + 10) * (s : ℝ) ^ 10000 ≤ 2 * ((s : ℝ) * (s : ℝ) ^ 10000) := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg hs_pos.le 10000)
      linarith
    have h4 : (s : ℝ) * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 10001 := s_pow_mul_le hs100 (by omega) s le_rfl
    have h5 : 2 * (s : ℝ) ^ 10001 ≤ (s : ℝ) ^ 25000 := s_pow_mul_le hs100 (by omega) 2 (by linarith)
    linarith
  ·
    rw [hampF]
    exact pow_le_pow_right₀ hs1 (by omega)
  ·
    change Real.exp (100 * ampFrame s) ≤ (level s p : ℝ)
    rw [hampF]
    exact (Real.exp_le_exp.mpr (s_pow_mul_le_half hs100 (by omega) 100 (by linarith))).trans hlev_ge_exp
  ·
    change (alphabet s : ℝ) ^ 1000 * overhead s B ≤ 2 * (precision s * B)
    rw [hover, hprec]
    have h1 : (alphabet s : ℝ) ^ 1000 ≤ Real.exp ((1000 : ℝ) * (s : ℝ) ^ 10000) := by
      rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 1000
    have h2 : (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) ≤ Real.exp ((s : ℝ) ^ 30000) := by
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (1000 : ℝ) * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 30000 / 2 := s_pow_mul_le_half hs100 (by omega) 1000 (by linarith)
      have hb' : (s : ℝ) ^ 25000 ≤ (s : ℝ) ^ 30000 / 2 := s_pow_le_half hs100 (by omega)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hB_pos.le
    have h4 : 0 ≤ Real.exp ((s : ℝ) ^ 30000) * B := mul_nonneg (Real.exp_nonneg _) hB_pos.le
    linarith
  ·
    change Real.exp ((s : ℝ) ^ 40) * ((alphabet s : ℝ) ^ 1000 * overhead s B) ≤ hcap s B
    rw [hover, hhcap, hprec, le_div_iff₀ (Real.exp_pos _)]
    have h1 : (alphabet s : ℝ) ^ 1000 ≤ Real.exp ((1000 : ℝ) * (s : ℝ) ^ 10000) := by
      rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 1000
    have h2 : Real.exp ((s : ℝ) ^ 40) * (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 90) ≤
        Real.exp ((s : ℝ) ^ 30000) := by
      have hmul : Real.exp ((s : ℝ) ^ 40) * (alphabet s : ℝ) ^ 1000 ≤
          Real.exp ((s : ℝ) ^ 40) * Real.exp ((1000 : ℝ) * (s : ℝ) ^ 10000) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      have hmul2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg ((s : ℝ) ^ 25000))) (Real.exp_nonneg ((s : ℝ) ^ 90))
      refine hmul2.trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (s : ℝ) ^ 40 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hb' : (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hc : (s : ℝ) ^ 25000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hd : (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have he : (1003 : ℝ) * (s : ℝ) ^ 29999 ≤ (s : ℝ) ^ 30000 := s_pow_mul_le hs100 (by omega) 1003 (by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hB_pos.le
    have heq : Real.exp ((s : ℝ) ^ 40) * ((alphabet s : ℝ) ^ 1000 * (Real.exp ((s : ℝ) ^ 25000) * B)) * Real.exp ((s : ℝ) ^ 90) =
        Real.exp ((s : ℝ) ^ 40) * (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 90) * B := by ring
    linarith
  ·
    have hpos : (0 : ℝ) < alphabet s := lt_of_lt_of_le (Real.exp_pos _) halb_ge
    have h1 : Real.log (alphabet s) ≤ (s : ℝ) ^ 10000 := by
      simpa [Real.log_exp] using Real.log_le_log hpos halb_le
    exact h1.trans ((pow_le_pow_right₀ hs1 (by omega)).trans h21000_exp)
  ·
    have hpos : (0 : ℝ) < level s p := lt_of_lt_of_le (Real.exp_pos _) hlev_ge_exp
    have h1 : Real.log (level s p) ≤ (s : ℝ) ^ 21000 := by
      simpa [Real.log_exp] using Real.log_le_log hpos hlev_le
    exact h1.trans h21000_exp
  ·
    have h1 : (2 : ℝ) ^ s * (alphabet s : ℝ) ^ 100 ≤ Real.exp (s : ℝ) * Real.exp ((100 : ℝ) * (s : ℝ) ^ 10000) := by
      have ha : (alphabet s : ℝ) ^ 100 ≤ Real.exp ((100 : ℝ) * (s : ℝ) ^ 10000) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 100
      exact mul_le_mul (two_pow_le_exp s) ha (pow_nonneg (Nat.cast_nonneg _) 100) (Real.exp_nonneg _)
    refine h1.trans ?_
    rw [← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans hlev_ge_exp
    have ha : (s : ℝ) ≤ (s : ℝ) ^ 10000 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 10000 by omega)
    have hb' : (101 : ℝ) * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 20000 / 2 := s_pow_mul_le_half hs100 (by omega) 101 (by linarith)
    linarith
  ·
    unfold bits
    rw [hover]
    have hpos : (0 : ℝ) < level s p := lt_of_lt_of_le (Real.exp_pos _) hlev_ge_exp
    have hl : Real.log (level s p) ≤ (s : ℝ) ^ 21000 := by
      simpa [Real.log_exp] using Real.log_le_log hpos hlev_le
    have h1 : 10 * (2 : ℝ) ^ s ≤ Real.exp ((s : ℝ) ^ 25000) / 2 := by
      have h2s : (2 : ℝ) ^ s ≤ Real.exp (s : ℝ) := two_pow_le_exp s
      have h20 : (20 : ℝ) ≤ Real.exp (s : ℝ) := by linarith [Real.add_one_le_exp (s : ℝ)]
      have hprod : 20 * (2 : ℝ) ^ s ≤ Real.exp (2 * (s : ℝ)) := by
        rw [show 2 * (s : ℝ) = (s : ℝ) + (s : ℝ) by ring, Real.exp_add]
        exact mul_le_mul h20 h2s (pow_nonneg (by norm_num) _) (Real.exp_nonneg _)
      have h2s_le : 2 * (s : ℝ) ≤ (s : ℝ) ^ 25000 := by
        simpa using s_pow_mul_le hs100 (show 1 + 1 ≤ 25000 by omega) 2 (by linarith)
      linarith [hprod.trans (Real.exp_le_exp.mpr h2s_le)]
    have h2 : (s : ℝ) ^ 21000 ≤ Real.exp ((s : ℝ) ^ 25000) / 2 := by
      have h21 : (s : ℝ) ^ 21000 ≤ (s : ℝ) ^ 25000 / 2 := s_pow_le_half hs100 (by omega)
      linarith [Real.add_one_le_exp ((s : ℝ) ^ 25000)]
    have hm1 := mul_le_mul_of_nonneg_right h1 hB_pos.le
    have hm2 := h2.trans (le_mul_of_one_le_right (by positivity) hB)
    linarith
  ·
    rw [hover, hprec]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by omega))) hB_pos.le
  ·
    change (lastWidth s : ℝ) ≤ (alphabet s : ℝ) ^ (1 - (s : ℝ)⁻¹)
    rw [lastWidth_def, alphabet_def]
    push_cast
    have h1 : (2 : ℝ) ^ (s ^ 6000) = (2 : ℝ) ^ (((s ^ 6000 : ℕ) : ℝ)) := (Real.rpow_natCast 2 _).symm
    have h2 : ((2 : ℝ) ^ (s ^ 10000)) ^ (1 - (s : ℝ)⁻¹) = (2 : ℝ) ^ (((s ^ 10000 : ℕ) : ℝ) * (1 - (s : ℝ)⁻¹)) := by
      rw [← Real.rpow_natCast 2, ← Real.rpow_mul (by norm_num)]
    rw [h1, h2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have hinv : (s : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hs_pos (by norm_num)]; linarith
    have hhalf : (s : ℝ) ^ 6000 ≤ (s : ℝ) ^ 10000 / 2 := s_pow_le_half hs100 (by omega)
    have hmul : (s : ℝ) ^ 10000 * (1 / 2 : ℝ) ≤ (s : ℝ) ^ 10000 * (1 - (s : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hs_pos.le 10000)
    linarith
  ·
    change (primary s p : ℝ) * 2 ^ s / (level s p : ℝ) ≤ Real.exp (-(s : ℝ) ^ 250)
    rw [level]
    push_cast
    have hprim_pos : (0 : ℝ) < primary s p := by
      rw [primary]; exact_mod_cast Nat.pow_pos p.prop.pos
    have heq : (primary s p : ℝ) * 2 ^ s / ((primary s p : ℝ) * (extra s : ℝ)) = 2 ^ s / (extra s : ℝ) := by
      field_simp [hprim_pos.ne']
    rw [heq, extra_def]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ s * Real.exp ((s : ℝ) ^ 250) ≤ Real.exp ((s : ℝ) ^ 5000 / 2) := by
      refine (mul_le_mul_of_nonneg_right (two_pow_le_exp s) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (s : ℝ) ≤ (s : ℝ) ^ 250 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 250 by omega)
      have hb' : 2 * (s : ℝ) ^ 250 ≤ (s : ℝ) ^ 5000 / 2 := s_pow_mul_le_half hs100 (by omega) 2 (by linarith)
      linarith
    have h2 : Real.exp ((s : ℝ) ^ 5000 / 2) ≤ (2 : ℝ) ^ (s ^ 5000) := two_pow_pow_ge_exp_half s 5000
    have h3 : (2 : ℝ) ^ s ≤ ((2 : ℝ) ^ (s ^ 5000) + 1) * Real.exp (-(s : ℝ) ^ 250) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    simpa [mul_comm] using h3
  ·
    change Real.exp ((s : ℝ) ^ 10) * hcap s B + bits s B ≤ precision s * B
    rw [hhcap, hprec]; unfold bits
    have h1 : Real.exp ((s : ℝ) ^ 10) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 90)) ≤
        Real.exp ((s : ℝ) ^ 30000) * B / 2 := by
      have hdiv : Real.exp ((s : ℝ) ^ 10) / Real.exp ((s : ℝ) ^ 90) ≤ 1 / 2 := by
        rw [div_le_iff₀ (Real.exp_pos _)]
        have : Real.exp ((s : ℝ) ^ 10) * 2 ≤ Real.exp ((s : ℝ) ^ 90) := by
          have h2 : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
          refine (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)).trans ?_
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have ha : (s : ℝ) ^ 10 ≤ (s : ℝ) ^ 90 / 2 := s_pow_le_half hs100 (by omega)
          have hb' : (1 : ℝ) ≤ (s : ℝ) ^ 90 / 2 := by
            have := pow_le_pow_right₀ hs1 (show 1 ≤ 90 by omega); linarith
          linarith
        linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv (mul_nonneg (Real.exp_nonneg ((s : ℝ) ^ 30000)) hB_pos.le)
      have heq1 : Real.exp ((s : ℝ) ^ 10) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 90)) =
          Real.exp ((s : ℝ) ^ 10) / Real.exp ((s : ℝ) ^ 90) * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
      linarith
    have h2 : (2 : ℝ) ^ s * B ≤ Real.exp ((s : ℝ) ^ 30000) * B / 2 := by
      have h2s : (2 : ℝ) ^ s * 2 ≤ Real.exp ((s : ℝ) ^ 30000) := by
        have h2e : (2 : ℝ) ^ s ≤ Real.exp (s : ℝ) := two_pow_le_exp s
        have h21 : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
        refine (mul_le_mul h2e h21 (by norm_num) (Real.exp_nonneg _)).trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have ha : (s : ℝ) ≤ (s : ℝ) ^ 30000 / 2 := by simpa using s_pow_le_half hs100 (show 1 + 1 ≤ 30000 by omega)
        have hb' : (1 : ℝ) ≤ (s : ℝ) ^ 30000 / 2 := by
          have := pow_le_pow_right₀ hs1 (show 1 ≤ 30000 by omega); linarith
        linarith
      have := mul_le_mul_of_nonneg_right h2s hB_pos.le
      linarith
    linarith
  ·
    change ((200 * Fintype.card b * alphabet s : ℕ) : ℝ) ≤ (alphabet s : ℝ) ^ 100
    push_cast
    have ha1 : (1 : ℝ) ≤ alphabet s := (Real.one_le_exp (by positivity)).trans halb_ge
    have h200 : 200 * (Fintype.card b : ℝ) ≤ alphabet s := by
      have h1 : 200 * (Fintype.card b : ℝ) ≤ 200 * (s : ℝ) := by linarith
      have h2 : 200 * (s : ℝ) ≤ (s : ℝ) ^ 10000 / 2 := by
        simpa using s_pow_mul_le_half hs100 (show 1 + 1 ≤ 10000 by omega) 200 (by linarith)
      have h3 : (s : ℝ) ^ 10000 / 2 ≤ Real.exp ((s : ℝ) ^ 10000 / 2) := by
        linarith [Real.add_one_le_exp ((s : ℝ) ^ 10000 / 2)]
      exact ((h1.trans h2).trans h3).trans halb_ge
    have h2 : 200 * (Fintype.card b : ℝ) * (alphabet s : ℝ) ≤ (alphabet s : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right h200 (Nat.cast_nonneg _)
    exact h2.trans (pow_le_pow_right₀ ha1 (by omega))
  ·
    change ((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * 2 ^ s / (level s p : ℝ) ≤
      Real.exp (-100 * ampFrame s)
    rw [hampF]
    have hlev_pos : (0 : ℝ) < level s p := lt_of_lt_of_le (Real.exp_pos _) hlev_ge_exp
    rw [div_le_iff₀ hlev_pos, show (-100 : ℝ) * (s : ℝ) ^ 12000 = -(100 * (s : ℝ) ^ 12000) by ring,
        mul_comm (Real.exp _), Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    push_cast
    have h1 : 200 * (Fintype.card b : ℝ) * (alphabet s : ℝ) * (2 : ℝ) ^ s * Real.exp (100 * (s : ℝ) ^ 12000) ≤
        Real.exp (2 * (s : ℝ) ^ 12000 + 100 * (s : ℝ) ^ 12000) := by
      have h200 : 200 * (Fintype.card b : ℝ) ≤ Real.exp (s : ℝ) := by
        have h1' : 200 * (Fintype.card b : ℝ) ≤ 200 * (s : ℝ) := by linarith
        have h2' : 200 * (s : ℝ) ≤ (s : ℝ) ^ 2 := by
          simpa using s_pow_mul_le hs100 (show 1 + 1 ≤ 2 by omega) 200 (by linarith)
        have hsq : (s : ℝ) ^ 2 ≤ Real.exp (s : ℝ) := (pow_le_pow_right₀ hs1 (by omega)).trans h21000_exp
        exact (h1'.trans h2').trans hsq
      have hprod : 200 * (Fintype.card b : ℝ) * (alphabet s : ℝ) * (2 : ℝ) ^ s ≤
          Real.exp (s : ℝ) * Real.exp ((s : ℝ) ^ 10000) * Real.exp (s : ℝ) := by
        exact mul_le_mul (mul_le_mul h200 halb_le (Nat.cast_nonneg _) (Real.exp_nonneg _))
          (two_pow_le_exp s) (pow_nonneg (by norm_num) _) (by positivity)
      refine (mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (s : ℝ) ≤ (s : ℝ) ^ 12000 / 2 := by simpa using s_pow_le_half hs100 (show 1 + 1 ≤ 12000 by omega)
      have hb' : (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 12000 := pow_le_pow_right₀ hs1 (by omega)
      linarith
    refine h1.trans ((Real.exp_le_exp.mpr ?_).trans hlev_ge_exp)
    have ha : (102 : ℝ) * (s : ℝ) ^ 12000 ≤ (s : ℝ) ^ 20000 / 2 := s_pow_mul_le_half hs100 (by omega) 102 (by linarith)
    linarith
namespace Engine
set_option maxHeartbeats 800000 in
theorem EngineScales.assemblyStep : EngineScales := by
  intro ι _ C c S
  refine ⟨20 * (Fintype.card ι + 1) + C + c + S + 2000, fun d s hs => ?_⟩
  set k := 20 * (Fintype.card ι + 1) + C + c + S + 2000
  have h2k : 2 ^ k ≤ s := (Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) k).trans hs
  have hks : k ≤ s := (Nat.lt_two_pow_self (n := k)).le.trans h2k
  have hs100 : 100 ≤ s := by omega
  have hs2000 : 2000 ≤ s := by omega
  have hsR : (2000 : ℝ) ≤ s := by exact_mod_cast hs2000
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  have hS : S ≤ s := by omega
  have hC : C ≤ s := by omega
  have hc : c ≤ s := by omega
  have hi : Fintype.card ι ≤ s := by omega
  have hdk : (d + 2) ^ (20 * (Fintype.card ι + 1)) ≤ s :=
    (Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hs
  have hm := Mon.card_le ι d
  have hm_le_d2 : Fintype.card (Mon ι d) ≤ (d + 2) ^ Fintype.card ι :=
    hm.trans (Nat.pow_le_pow_left (by omega) _)
  have hm10 : (Fintype.card (Mon ι d)) ^ 10 ≤ s := by
    have h1 : (Fintype.card (Mon ι d)) ^ 10 ≤ ((d + 2) ^ Fintype.card ι) ^ 10 :=
      Nat.pow_le_pow_left hm_le_d2 10
    rw [← pow_mul] at h1
    exact h1.trans ((Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hdk)
  have hd10 : (d + 2) ^ 10 ≤ s :=
    (Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hdk
  have hds : d ≤ s := by
    have : d + 2 ≤ (d + 2) ^ 10 := Nat.le_self_pow (by omega) _
    omega
  have hm_pos : 0 < Fintype.card (Mon ι d) := Fintype.card_pos
  have hms : Fintype.card (Mon ι d) ≤ s := by
    have : Fintype.card (Mon ι d) ≤ (Fintype.card (Mon ι d)) ^ 10 := Nat.le_self_pow (by omega) _
    omega
  have hmsR : (Fintype.card (Mon ι d) : ℝ) ≤ s := by exact_mod_cast hms
  have hdR : (d : ℝ) ≤ s := by exact_mod_cast hds
  have hCR : (C : ℝ) ≤ s := by exact_mod_cast hC
  have hcR : (c : ℝ) ≤ s := by exact_mod_cast hc
  have hiR : (Fintype.card ι : ℝ) ≤ s := by exact_mod_cast hi
  refine ⟨hS, fun p hp B hB => ?_⟩
  have hB_pos : (0 : ℝ) < B := by linarith
  have hlev_le : (level s p : ℝ) ≤ Real.exp ((s : ℝ) ^ 21000) := level_le_exp_s21000 hs100 hp
  have hlev_ge : (2 : ℝ) ^ (s ^ 20000) ≤ (level s p : ℝ) := level_ge_two_pow_s20000
  have hlev_ge_exp : Real.exp ((s : ℝ) ^ 20000 / 2) ≤ (level s p : ℝ) :=
    (two_pow_pow_ge_exp_half s 20000).trans hlev_ge
  have halb_le : (alphabet s : ℝ) ≤ Real.exp ((s : ℝ) ^ 10000) := alphabet_le_exp
  have hsm_def : small s = 2 ^ (s ^ 120) := small_def s
  have hlg_def : large s = 2 ^ (s ^ 11000) := large_def s
  have hjt_def : jets s B = ⌈precision s * B / Real.exp ((s : ℝ) ^ 100)⌉₊ := jets_def s B
  have hover : overhead s B = Real.exp ((s : ℝ) ^ 25000) * B := overhead_def s B
  have hprec : precision s = Real.exp ((s : ℝ) ^ 30000) := precision_def s
  have hhcap : hcap s B = precision s * B / Real.exp ((s : ℝ) ^ 90) := hcap_def s B
  have hampF : ampFrame s = (s : ℝ) ^ 12000 := ampFrame_def s
  have hlg_ge_exp : Real.exp ((s : ℝ) ^ 11000 / 2) ≤ (large s : ℝ) := by
    rw [hlg_def]; push_cast; exact two_pow_pow_ge_exp_half s 11000
  have hlg_le_exp : (large s : ℝ) ≤ Real.exp ((s : ℝ) ^ 11000) := by
    rw [hlg_def]; push_cast; exact two_pow_pow_le_exp s 11000
  have hsm_ge_exp : Real.exp ((s : ℝ) ^ 120 / 2) ≤ (small s : ℝ) := by
    rw [hsm_def]; push_cast; exact two_pow_pow_ge_exp_half s 120
  have hsm_le_exp : (small s : ℝ) ≤ Real.exp ((s : ℝ) ^ 120) := by
    rw [hsm_def]; push_cast; exact two_pow_pow_le_exp s 120
  have hjt_ge : precision s * B / Real.exp ((s : ℝ) ^ 100) ≤ (jets s B : ℝ) := by
    rw [hjt_def]; exact Nat.le_ceil _
  have hjt_le : (jets s B : ℝ) ≤ 2 * (precision s * B / Real.exp ((s : ℝ) ^ 100)) := by
    rw [hjt_def]
    have hlt : (⌈precision s * B / Real.exp ((s : ℝ) ^ 100)⌉₊ : ℝ) <
        precision s * B / Real.exp ((s : ℝ) ^ 100) + 1 := Nat.ceil_lt_add_one (by rw [hprec]; positivity)
    have hge1 : (1 : ℝ) ≤ precision s * B / Real.exp ((s : ℝ) ^ 100) := by
      rw [hprec, one_le_div (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by omega))).trans
        (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
    linarith
  have hC2 : Fintype.card ι + C ≤ 2 ^ (Fintype.card ι + C + 1) := by
    have := Nat.lt_two_pow_self (n := Fintype.card ι + C + 1); omega
  have hcost_C : cost ι d C ≤ s := by
    unfold cost
    have h1 : d * (Fintype.card ι + C) ≤ (d + 2) * (Fintype.card ι + C) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (d + 2) * (Fintype.card ι + C) ≤ (d + 2) ^ 1 * (d + 2) ^ (Fintype.card ι + C + 1) := by
      rw [pow_one]
      exact Nat.mul_le_mul_left _ (hC2.trans (Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) _))
    rw [← pow_add] at h2
    have h3 : (d + 2) ^ (1 + (Fintype.card ι + C + 1)) ≤ s :=
      (Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hs
    exact_mod_cast h1.trans (h2.trans h3)
  have hcost_d : cost ι d d ≤ s := by
    unfold cost
    have h1 : d * (Fintype.card ι + d) ≤ (d + 2) ^ 2 * (Fintype.card ι + 1) := by
      have hd_le : d ≤ (d + 2) * (d + 2) :=
        (show d ≤ (d + 2) * 1 by omega).trans (Nat.mul_le_mul_left _ (by omega))
      have ha : d * Fintype.card ι ≤ (d + 2) * (d + 2) * Fintype.card ι :=
        Nat.mul_le_mul_right _ hd_le
      have hb : d * d ≤ (d + 2) * (d + 2) * 1 := by
        rw [mul_one]; exact Nat.mul_le_mul (by omega) (by omega)
      rw [mul_add, sq, mul_add]; omega
    have h2 : Fintype.card ι + 1 ≤ 2 ^ (Fintype.card ι + 1) := (Nat.lt_two_pow_self).le
    have h3 : (d + 2) ^ 2 * (Fintype.card ι + 1) ≤ (d + 2) ^ 2 * (d + 2) ^ (Fintype.card ι + 1) :=
      Nat.mul_le_mul_left _ (h2.trans (Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) _))
    rw [← pow_add] at h3
    have h4 : (d + 2) ^ (2 + (Fintype.card ι + 1)) ≤ s :=
      (Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hs
    exact_mod_cast h1.trans (h3.trans h4)
  have hreads : (Fintype.card (Mon ι d) : ℝ) * (Real.log (Fintype.card (Mon ι d)) + cost ι d d) ≤ s := by
    have hlogm : Real.log (Fintype.card (Mon ι d)) ≤ Fintype.card (Mon ι d) :=
      log_le_self (by exact_mod_cast hm_pos)
    have h1 : (Fintype.card (Mon ι d) : ℝ) * (Real.log (Fintype.card (Mon ι d)) + cost ι d d) ≤
        ((Fintype.card (Mon ι d) * (Fintype.card (Mon ι d) + d * (Fintype.card ι + d)) : ℕ) : ℝ) := by
      unfold cost; push_cast; gcongr
    refine h1.trans ?_
    exact_mod_cast (show Fintype.card (Mon ι d) * (Fintype.card (Mon ι d) + d * (Fintype.card ι + d)) ≤ s by
      have ha : Fintype.card (Mon ι d) ≤ (d + 2) ^ Fintype.card ι := hm_le_d2
      have hb1 : d * (Fintype.card ι + d) ≤ (d + 2) ^ (Fintype.card ι + 3) := by
        have h1' : d * (Fintype.card ι + d) ≤ (d + 2) ^ 2 * (Fintype.card ι + 1) := by
          have hd_le : d ≤ (d + 2) * (d + 2) :=
            (show d ≤ (d + 2) * 1 by omega).trans (Nat.mul_le_mul_left _ (by omega))
          have ha : d * Fintype.card ι ≤ (d + 2) * (d + 2) * Fintype.card ι :=
            Nat.mul_le_mul_right _ hd_le
          have hb : d * d ≤ (d + 2) * (d + 2) * 1 := by
            rw [mul_one]; exact Nat.mul_le_mul (by omega) (by omega)
          rw [mul_add, sq, mul_add]; omega
        have h2' : Fintype.card ι + 1 ≤ (d + 2) ^ (Fintype.card ι + 1) :=
          (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) _)
        exact h1'.trans ((Nat.mul_le_mul_left _ h2').trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)))
      have hb2 : Fintype.card (Mon ι d) + d * (Fintype.card ι + d) ≤ 2 * (d + 2) ^ (Fintype.card ι + 3) := by
        have := ha.trans (Nat.pow_le_pow_right (by omega : 0 < d + 2) (show Fintype.card ι ≤ Fintype.card ι + 3 by omega))
        omega
      have hc' : Fintype.card (Mon ι d) * (Fintype.card (Mon ι d) + d * (Fintype.card ι + d)) ≤
          (d + 2) ^ Fintype.card ι * ((d + 2) * (d + 2) ^ (Fintype.card ι + 3)) := by
        refine Nat.mul_le_mul ha (hb2.trans (Nat.mul_le_mul_right _ (by omega)))
      rw [← pow_succ', ← pow_add] at hc'
      exact hc'.trans ((Nat.pow_le_pow_right (by omega : 0 < d + 2) (by omega)).trans hs))
  constructor
  ·
    rw [level, primary, digits_def, extra_def]
    have h1 : 1 ≤ p.val ^ (s ^ 20000) := Nat.one_le_pow _ _ p.prop.pos
    have h2 : 2 ≤ 2 ^ (s ^ 5000) + 1 := by
      have : 1 ≤ 2 ^ (s ^ 5000) := Nat.one_le_pow _ _ (by omega)
      omega
    exact (Nat.le_mul_of_pos_left 2 (by omega)).trans (Nat.mul_le_mul h1 h2)
  ·
    rw [hsm_def]
    have h1 : 1 ≤ s ^ 120 := Nat.one_le_pow _ _ (by omega)
    exact (show 2 = 2 ^ 1 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) h1)
  ·
    rw [hsm_def]
    have h1 : s ≤ 2 ^ s := (Nat.lt_two_pow_self).le
    have h2 : s ≤ s ^ 120 := Nat.le_self_pow (by omega) _
    exact hds.trans (h1.trans (Nat.pow_le_pow_right (by omega) h2))
  ·
    rw [hsm_def, hlg_def]
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  · exact hcost_C
  · exact hcost_d
  · exact hreads
  ·
    change 200 * Fintype.card (Mon ι d) * alphabet s * d ≤ large s
    suffices hR : ((200 * Fintype.card (Mon ι d) * alphabet s * d : ℕ) : ℝ) ≤ (large s : ℝ) by exact_mod_cast hR
    push_cast
    have h1 : 200 * (Fintype.card (Mon ι d) : ℝ) * (d : ℝ) ≤ Real.exp ((s : ℝ) ^ 10000) := by
      have h2 : 200 * (Fintype.card (Mon ι d) : ℝ) * (d : ℝ) ≤ 200 * (s : ℝ) ^ 2 := by
        have hmul := mul_le_mul hmsR hdR (Nat.cast_nonneg _) hs_pos.le
        have hsq : (s : ℝ) * (s : ℝ) = (s : ℝ) ^ 2 := (sq _).symm
        linarith
      have h3 : 200 * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 10000 := s_pow_mul_le hs100 (by omega) 200 (by linarith)
      linarith [Real.add_one_le_exp ((s : ℝ) ^ 10000)]
    have h2 : 200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ) * (d : ℝ) ≤
        Real.exp (2 * (s : ℝ) ^ 10000) := by
      have heq : 200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ) * (d : ℝ) =
          (200 * (Fintype.card (Mon ι d) : ℝ) * (d : ℝ)) * (alphabet s : ℝ) := by ring
      rw [heq, show 2 * (s : ℝ) ^ 10000 = (s : ℝ) ^ 10000 + (s : ℝ) ^ 10000 by ring, Real.exp_add]
      exact mul_le_mul h1 halb_le (Nat.cast_nonneg _) (Real.exp_nonneg _)
    exact h2.trans ((Real.exp_le_exp.mpr (s_pow_mul_le_half hs100 (by omega) 2 (by linarith))).trans hlg_ge_exp)
  ·
    unfold regCost cost Config.D
    simp only [Fintype.card_sum, cfg_k, Nat.cast_add, add_zero]
    push_cast
    have h1 : (200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ)) *
        ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
          (d : ℝ) * (Fintype.card ι : ℝ)) ≤
        Real.exp ((s : ℝ) ^ 10000) * Real.exp ((s : ℝ) ^ 10000) := by
      have hfac1 : 200 * (Fintype.card (Mon ι d) : ℝ) *
          (3 * (Fintype.card (Mon ι d) : ℝ) + (d : ℝ) * (Fintype.card ι : ℝ)) ≤
          Real.exp ((s : ℝ) ^ 10000) := by
        have ha : 3 * (Fintype.card (Mon ι d) : ℝ) + (d : ℝ) * (Fintype.card ι : ℝ) ≤ 4 * (s : ℝ) ^ 2 := by
          have hdi : (d : ℝ) * (Fintype.card ι : ℝ) ≤ (s : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul hdR hiR (Nat.cast_nonneg _) hs_pos.le
          have hs_sq : (s : ℝ) ≤ (s : ℝ) ^ 2 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 2 by omega)
          linarith
        have hb' : 200 * (Fintype.card (Mon ι d) : ℝ) ≤ 200 * s := by linarith
        have hmul := mul_le_mul hb' ha (by positivity) (by positivity)
        have h3 : 800 * (s : ℝ) ^ 3 ≤ (s : ℝ) ^ 10000 := s_pow_mul_le hs100 (by omega) 800 (by linarith)
        have heq3 : 200 * (s : ℝ) * (4 * (s : ℝ) ^ 2) = 800 * (s : ℝ) ^ 3 := by ring
        linarith [Real.add_one_le_exp ((s : ℝ) ^ 10000)]
      have heq : 200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ) *
          ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
            (d : ℝ) * (Fintype.card ι : ℝ)) =
          (200 * (Fintype.card (Mon ι d) : ℝ) *
            (3 * (Fintype.card (Mon ι d) : ℝ) + (d : ℝ) * (Fintype.card ι : ℝ))) * (alphabet s : ℝ) := by ring
      rw [heq]
      exact mul_le_mul hfac1 halb_le (Nat.cast_nonneg _) (Real.exp_nonneg _)
    refine h1.trans ?_
    rw [← Real.exp_add]
    have h2 : (s : ℝ) ^ 10000 + (s : ℝ) ^ 10000 = 2 * (s : ℝ) ^ 10000 := by ring
    rw [h2]
    exact (Real.exp_le_exp.mpr (s_pow_mul_le_half hs100 (by omega) 2 (by linarith))).trans hlg_ge_exp
  ·
    refine le_trans ?_ hjt_ge
    rw [hprec, le_div_iff₀ (Real.exp_pos _)]
    have h1 : Real.exp ((s : ℝ) ^ 100) ≤ Real.exp ((s : ℝ) ^ 30000) :=
      Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by omega))
    have h2 := mul_le_mul_of_nonneg_right h1 hB_pos.le
    linarith
  ·
    suffices hR : (((level s p * large s * large s) ^ c : ℕ) : ℝ) ≤ (jets s B : ℝ) by exact_mod_cast hR
    push_cast
    have hbase : (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) ≤ Real.exp (3 * (s : ℝ) ^ 21000) := by
      have h1 : (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) ≤
          Real.exp ((s : ℝ) ^ 21000) * Real.exp ((s : ℝ) ^ 11000) * Real.exp ((s : ℝ) ^ 11000) :=
        mul_le_mul (mul_le_mul hlev_le hlg_le_exp (Nat.cast_nonneg _) (Real.exp_nonneg _))
          hlg_le_exp (Nat.cast_nonneg _) (by positivity)
      refine h1.trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : (s : ℝ) ^ 11000 ≤ (s : ℝ) ^ 21000 := pow_le_pow_right₀ hs1 (by omega)
      linarith
    have hpow : ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) ^ c ≤
        Real.exp ((c : ℝ) * (3 * (s : ℝ) ^ 21000)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hbase c
    refine hpow.trans (le_trans ?_ hjt_ge)
    rw [hprec, le_div_iff₀ (Real.exp_pos _)]
    have h1 : Real.exp ((c : ℝ) * (3 * (s : ℝ) ^ 21000)) * Real.exp ((s : ℝ) ^ 100) ≤
        Real.exp ((s : ℝ) ^ 30000) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc1 : (c : ℝ) * (3 * (s : ℝ) ^ 21000) ≤ 3 * ((s : ℝ) * (s : ℝ) ^ 21000) := by
        have := mul_le_mul_of_nonneg_right hcR (by positivity : (0 : ℝ) ≤ 3 * (s : ℝ) ^ 21000)
        linarith
      have hc2 : (s : ℝ) * (s : ℝ) ^ 21000 ≤ (s : ℝ) ^ 21001 := s_pow_mul_le hs100 (by omega) s le_rfl
      have ha : 3 * (s : ℝ) ^ 21001 ≤ (s : ℝ) ^ 30000 / 2 := s_pow_mul_le_half hs100 (by omega) 3 (by linarith)
      have hb' : (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 30000 / 2 := s_pow_le_half hs100 (by omega)
      linarith
    exact h1.trans (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
  ·
    rw [hover]
    have hbase : (level s p : ℝ) * (large s : ℝ) ≤ Real.exp (2 * (s : ℝ) ^ 21000) := by
      refine (mul_le_mul hlev_le hlg_le_exp (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : (s : ℝ) ^ 11000 ≤ (s : ℝ) ^ 21000 := pow_le_pow_right₀ hs1 (by omega)
      linarith
    have hpow : ((level s p : ℝ) * (large s : ℝ)) ^ c ≤ Real.exp ((c : ℝ) * (2 * (s : ℝ) ^ 21000)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hbase c
    have hj : (jets s B : ℝ) ≤ 2 * (Real.exp ((s : ℝ) ^ 30000) * B) := by
      refine hjt_le.trans ?_
      rw [hprec]
      have h1 : Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100) ≤ Real.exp ((s : ℝ) ^ 30000) * B :=
        div_le_self (by positivity) (Real.one_le_exp (by positivity))
      linarith
    have hBexp : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
    have h2exp : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hprod : ((level s p : ℝ) * (large s : ℝ)) ^ c * (jets s B : ℝ) ≤
        Real.exp ((c : ℝ) * (2 * (s : ℝ) ^ 21000)) * (Real.exp (1 : ℝ) * (Real.exp ((s : ℝ) ^ 30000) * Real.exp B)) := by
      refine mul_le_mul hpow (hj.trans ?_) (Nat.cast_nonneg _) (Real.exp_nonneg _)
      exact mul_le_mul h2exp (mul_le_mul_of_nonneg_left hBexp (Real.exp_nonneg _)) (by positivity) (Real.exp_nonneg _)
    refine hprod.trans ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hint : (s : ℝ) ^ 30001 ≤ Real.exp ((s : ℝ) ^ 25000) := by
      have hsq := Real.pow_div_factorial_le_exp ((s : ℝ) ^ 25000) (pow_nonneg hs_pos.le 25000) 2
      norm_num [Nat.factorial] at hsq
      rw [← pow_mul] at hsq
      have ha : (s : ℝ) ^ 30001 ≤ (s : ℝ) ^ 50000 / 2 := s_pow_le_half hs100 (by omega)
      linarith
    have hc1 : (c : ℝ) * (2 * (s : ℝ) ^ 21000) ≤ 2 * ((s : ℝ) * (s : ℝ) ^ 21000) := by
      have := mul_le_mul_of_nonneg_right hcR (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ) ^ 21000)
      linarith
    have hc2 : (s : ℝ) * (s : ℝ) ^ 21000 ≤ (s : ℝ) ^ 21001 := s_pow_mul_le hs100 (by omega) s le_rfl
    have hsum : (c : ℝ) * (2 * (s : ℝ) ^ 21000) + (1 + (s : ℝ) ^ 30000) ≤ (s : ℝ) ^ 30001 / 2 := by
      have ha : (s : ℝ) ^ 21001 ≤ (s : ℝ) ^ 30000 := pow_le_pow_right₀ hs1 (by omega)
      have hb' : (1 : ℝ) ≤ (s : ℝ) ^ 30000 := one_le_pow₀ hs1
      have hc' : 4 * (s : ℝ) ^ 30000 ≤ (s : ℝ) ^ 30001 / 2 := s_pow_mul_le_half hs100 (by omega) 4 (by linarith)
      linarith
    have hge2 : (2 : ℝ) ≤ (s : ℝ) ^ 30001 / 2 := by
      have : (4 : ℝ) ≤ (s : ℝ) ^ 30001 := by
        have := pow_le_pow_right₀ hs1 (show 1 ≤ 30001 by omega); linarith
      linarith
    have hB1 : B ≤ (Real.exp ((s : ℝ) ^ 25000) / 2) * B := by
      have h1' : (1 : ℝ) ≤ Real.exp ((s : ℝ) ^ 25000) / 2 := by linarith
      have := mul_le_mul_of_nonneg_right h1' hB_pos.le
      linarith
    have hB2 : (s : ℝ) ^ 30001 / 2 ≤ (Real.exp ((s : ℝ) ^ 25000) / 2) * B := by
      have : (s : ℝ) ^ 30001 / 2 ≤ Real.exp ((s : ℝ) ^ 25000) / 2 := by linarith
      exact this.trans (le_mul_of_one_le_right (by positivity) hB)
    linarith
  ·
    change (alphabet s : ℝ) ^ 1000 * overhead s B ≤ hcap s B
    rw [hover, hhcap, hprec, le_div_iff₀ (Real.exp_pos _)]
    have h1 : (alphabet s : ℝ) ^ 1000 ≤ Real.exp ((1000 : ℝ) * (s : ℝ) ^ 10000) := by
      rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 1000
    have h2 : (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 90) ≤
        Real.exp ((s : ℝ) ^ 30000) := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg ((s : ℝ) ^ 25000))) (Real.exp_nonneg ((s : ℝ) ^ 90))
      refine hmul.trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hb' : (s : ℝ) ^ 25000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hc' : (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hd' : (1002 : ℝ) * (s : ℝ) ^ 29999 ≤ (s : ℝ) ^ 30000 := s_pow_mul_le hs100 (by omega) 1002 (by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hB_pos.le
    have heq : (alphabet s : ℝ) ^ 1000 * (Real.exp ((s : ℝ) ^ 25000) * B) * Real.exp ((s : ℝ) ^ 90) =
        (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 90) * B := by ring
    linarith
  ·
    rw [hhcap, hprec]
    have hbase : (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) ≤ Real.exp (3 * (s : ℝ) ^ 21000) := by
      have h1 : (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) ≤
          Real.exp ((s : ℝ) ^ 21000) * Real.exp ((s : ℝ) ^ 11000) * Real.exp ((s : ℝ) ^ 11000) :=
        mul_le_mul (mul_le_mul hlev_le hlg_le_exp (Nat.cast_nonneg _) (Real.exp_nonneg _))
          hlg_le_exp (Nat.cast_nonneg _) (by positivity)
      refine h1.trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : (s : ℝ) ^ 11000 ≤ (s : ℝ) ^ 21000 := pow_le_pow_right₀ hs1 (by omega)
      linarith
    have hpos_prod : 0 < (level s p : ℝ) * (large s : ℝ) * (large s : ℝ) := by
      have h1 : (0 : ℝ) < level s p := lt_of_lt_of_le (Real.exp_pos _) hlev_ge_exp
      have h2 : (0 : ℝ) < large s := lt_of_lt_of_le (Real.exp_pos _) hlg_ge_exp
      positivity
    have hlog : Real.log ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) ≤ 3 * (s : ℝ) ^ 21000 := by
      simpa [Real.log_exp] using Real.log_le_log hpos_prod hbase
    have hlog_nn : 0 ≤ Real.log ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ level s p := (Real.one_le_exp (by positivity)).trans hlev_ge_exp
      have h2 : (1 : ℝ) ≤ large s := (Real.one_le_exp (by positivity)).trans hlg_ge_exp
      have h3 : (1 : ℝ) ≤ (level s p : ℝ) * (large s : ℝ) := by
        simpa using mul_le_mul h1 h2 (by norm_num) (by linarith)
      simpa using mul_le_mul h3 h2 (by norm_num) (by linarith)
    have h1 : (c : ℝ) * (jets s B : ℝ) * Real.log ((level s p : ℝ) * (large s : ℝ) * (large s : ℝ)) ≤
        (s : ℝ) * (2 * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100))) * (3 * (s : ℝ) ^ 21000) := by
      rw [hprec] at hjt_le
      have h1' := mul_le_mul hcR hjt_le (Nat.cast_nonneg _) hs_pos.le
      exact mul_le_mul h1' hlog hlog_nn (by positivity)
    refine h1.trans ?_
    have hcoeff : (s : ℝ) * 2 * (3 * (s : ℝ) ^ 21000) * Real.exp ((s : ℝ) ^ 90) ≤ Real.exp ((s : ℝ) ^ 100) := by
      have hpoly : (s : ℝ) * 2 * (3 * (s : ℝ) ^ 21000) ≤ Real.exp ((s : ℝ) ^ 90) := by
        have h21a : (s : ℝ) * (s : ℝ) ^ 21000 ≤ (s : ℝ) ^ 21001 := s_pow_mul_le hs100 (by omega) s le_rfl
        have h21b : 6 * (s : ℝ) ^ 21001 ≤ (s : ℝ) ^ 21002 := s_pow_mul_le hs100 (by omega) 6 (by linarith)
        have h21 : (s : ℝ) * 2 * (3 * (s : ℝ) ^ 21000) ≤ (s : ℝ) ^ 21002 := by linarith
        have hlog' : (21002 : ℝ) * Real.log (s : ℝ) ≤ (s : ℝ) ^ 90 := by
          have hls := log_le_self hs_pos
          have h1' : (21002 : ℝ) * Real.log (s : ℝ) ≤ 21002 * (s : ℝ) := by linarith
          have h2' : 21002 * (s : ℝ) ≤ (s : ℝ) ^ 90 := by
            have h89 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 2 by omega)
            have h3' : 21002 * (s : ℝ) ≤ 1000 * (s : ℝ) ^ 2 := by
              have : (21002 : ℝ) ≤ 1000 * (s : ℝ) := by linarith
              have := mul_le_mul_of_nonneg_right this hs_pos.le
              linarith [show (1000 : ℝ) * (s : ℝ) * (s : ℝ) = 1000 * (s : ℝ) ^ 2 by ring]
            exact h3'.trans (s_pow_mul_le hs100 (by omega) 1000 (by linarith))
          linarith
        have hpow' : (s : ℝ) ^ 21002 = Real.exp ((21002 : ℝ) * Real.log (s : ℝ)) := by
          rw [show (21002 : ℝ) = ((21002 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hs_pos]
        exact h21.trans (by rw [hpow']; exact Real.exp_le_exp.mpr hlog')
      refine (mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : 2 * (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 100 := s_pow_mul_le hs100 (by omega) 2 (by linarith)
      linarith
    have hdiv : (s : ℝ) * 2 * (3 * (s : ℝ) ^ 21000) / Real.exp ((s : ℝ) ^ 100) ≤ 1 / Real.exp ((s : ℝ) ^ 90) := by
      rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), one_mul]
      exact hcoeff
    have hmul := mul_le_mul_of_nonneg_right hdiv (mul_nonneg (Real.exp_nonneg ((s : ℝ) ^ 30000)) hB_pos.le)
    have heq1 : (s : ℝ) * (2 * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100))) * (3 * (s : ℝ) ^ 21000) =
        (s : ℝ) * 2 * (3 * (s : ℝ) ^ 21000) / Real.exp ((s : ℝ) ^ 100) * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
    have heq2 : 1 / Real.exp ((s : ℝ) ^ 90) * (Real.exp ((s : ℝ) ^ 30000) * B) =
        Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 90) := by ring
    linarith
  ·
    change (alphabet s : ℝ) ^ 1000 * overhead s B ≤ (jets s B : ℝ)
    refine le_trans ?_ hjt_ge
    rw [hover, hprec, le_div_iff₀ (Real.exp_pos _)]
    have h1 : (alphabet s : ℝ) ^ 1000 ≤ Real.exp ((1000 : ℝ) * (s : ℝ) ^ 10000) := by
      rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 1000
    have h2 : (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 100) ≤
        Real.exp ((s : ℝ) ^ 30000) := by
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg ((s : ℝ) ^ 25000))) (Real.exp_nonneg ((s : ℝ) ^ 100))
      refine hmul.trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have ha : (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hb' : (s : ℝ) ^ 25000 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hc' : (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 29999 := pow_le_pow_right₀ hs1 (by omega)
      have hd' : (1002 : ℝ) * (s : ℝ) ^ 29999 ≤ (s : ℝ) ^ 30000 := s_pow_mul_le hs100 (by omega) 1002 (by linarith)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hB_pos.le
    have heq : (alphabet s : ℝ) ^ 1000 * (Real.exp ((s : ℝ) ^ 25000) * B) * Real.exp ((s : ℝ) ^ 100) =
        (alphabet s : ℝ) ^ 1000 * Real.exp ((s : ℝ) ^ 25000) * Real.exp ((s : ℝ) ^ 100) * B := by ring
    linarith
  ·
    unfold regCost cost actionCost ampU Config.D
    simp only [Fintype.card_sum, cfg_k, Nat.cast_add]
    rw [hprec]
    push_cast
    have hlogm : Real.log (Fintype.card (Mon ι d)) ≤ s := (log_le_self (by exact_mod_cast hm_pos)).trans hmsR
    have hinner : ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
        ((s : ℝ) + s + Real.log (Fintype.card (Mon ι d)) + s + Real.log (Fintype.card (Mon ι d)))) ≤ 8 * s := by
      linarith
    have hfac : 200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ) *
        ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
          ((s : ℝ) + s + Real.log (Fintype.card (Mon ι d)) + s + Real.log (Fintype.card (Mon ι d)))) ≤
        (1600 * (s : ℝ) ^ 2) * Real.exp ((s : ℝ) ^ 10000) := by
      have h1 : 200 * (Fintype.card (Mon ι d) : ℝ) *
          ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
            ((s : ℝ) + s + Real.log (Fintype.card (Mon ι d)) + s + Real.log (Fintype.card (Mon ι d)))) ≤
          (200 * s) * (8 * s) :=
        mul_le_mul (by linarith) hinner (by have := Real.log_natCast_nonneg (Fintype.card (Mon ι d)); positivity) (by positivity)
      have heq : 200 * (Fintype.card (Mon ι d) : ℝ) * (alphabet s : ℝ) *
          ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
            ((s : ℝ) + s + Real.log (Fintype.card (Mon ι d)) + s + Real.log (Fintype.card (Mon ι d)))) =
          (200 * (Fintype.card (Mon ι d) : ℝ) *
            ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + (Fintype.card (Mon ι d) : ℝ)) +
              ((s : ℝ) + s + Real.log (Fintype.card (Mon ι d)) + s + Real.log (Fintype.card (Mon ι d))))) * (alphabet s : ℝ) := by ring
      rw [heq]
      have h2 := mul_le_mul h1 halb_le (Nat.cast_nonneg _) (by positivity)
      have heq2 : (200 * (s : ℝ)) * (8 * s) = 1600 * (s : ℝ) ^ 2 := by ring
      linarith
    have hbound : 1600 * (s : ℝ) ^ 2 * Real.exp ((s : ℝ) ^ 10000) + 1 ≤ Real.exp ((s : ℝ) ^ 30000) := by
      have h1 : 1600 * (s : ℝ) ^ 2 ≤ Real.exp ((s : ℝ) ^ 10000) := by
        have h2b : 1600 * (s : ℝ) ^ 2 ≤ 2 * (s : ℝ) ^ 3 := by
          have h1600 : (1600 : ℝ) ≤ 2 * (s : ℝ) := by linarith
          have := mul_le_mul_of_nonneg_right h1600 (pow_nonneg hs_pos.le 2)
          linarith [show 2 * (s : ℝ) * (s : ℝ) ^ 2 = 2 * (s : ℝ) ^ 3 by ring]
        have h2 : 1600 * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 10000 :=
          h2b.trans (s_pow_mul_le hs100 (by omega) 2 (by linarith))
        linarith [Real.add_one_le_exp ((s : ℝ) ^ 10000)]
      have h2 : 1600 * (s : ℝ) ^ 2 * Real.exp ((s : ℝ) ^ 10000) ≤ Real.exp (2 * (s : ℝ) ^ 10000) := by
        rw [show 2 * (s : ℝ) ^ 10000 = (s : ℝ) ^ 10000 + (s : ℝ) ^ 10000 by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      have h3 : Real.exp (2 * (s : ℝ) ^ 10000) + 1 ≤ Real.exp ((s : ℝ) ^ 30000) := by
        have ha : 2 * (s : ℝ) ^ 10000 + 1 ≤ (s : ℝ) ^ 30000 := by
          have h1' : 2 * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 30000 / 2 := s_pow_mul_le_half hs100 (by omega) 2 (by linarith)
          have h2' : (1 : ℝ) ≤ (s : ℝ) ^ 30000 / 2 := by
            have := pow_le_pow_right₀ hs1 (show 1 ≤ 30000 by omega); linarith
          linarith
        have he1 : (1 : ℝ) ≤ Real.exp (2 * (s : ℝ) ^ 10000) := Real.one_le_exp (by positivity)
        have h2e : Real.exp (2 * (s : ℝ) ^ 10000) * 2 ≤ Real.exp (2 * (s : ℝ) ^ 10000 + 1) := by
          rw [Real.exp_add]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
        linarith [Real.exp_le_exp.mpr ha]
      linarith
    have hB1 : Real.exp ((s : ℝ) ^ 30000) ≤ 2 * (Real.exp ((s : ℝ) ^ 30000) * B) := by
      have := le_mul_of_one_le_right (Real.exp_nonneg ((s : ℝ) ^ 30000)) hB
      linarith [Real.exp_pos ((s : ℝ) ^ 30000)]
    linarith
  ·
    change (small s : ℝ)⁻¹ ≤ Real.exp (-(s : ℝ) ^ 50)
    rw [Real.exp_neg, inv_le_inv₀ (lt_of_lt_of_le (Real.exp_pos _) hsm_ge_exp) (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (s_pow_le_half hs100 (by omega))).trans hsm_ge_exp
  ·
    change (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * Real.log (small s)) ≤ (s : ℝ) ^ 200
    have hlog : Real.log (small s) ≤ (s : ℝ) ^ 120 := by
      have hpos : (0 : ℝ) < small s := lt_of_lt_of_le (Real.exp_pos _) hsm_ge_exp
      simpa [Real.log_exp] using Real.log_le_log hpos hsm_le_exp
    have h1 : (Fintype.card ι : ℝ) + (c : ℝ) * Real.log (small s) ≤ 2 * (s : ℝ) ^ 121 := by
      have hmul : (c : ℝ) * Real.log (small s) ≤ (s : ℝ) * (s : ℝ) ^ 120 :=
        mul_le_mul hcR hlog (Real.log_natCast_nonneg _) hs_pos.le
      have hpow : (s : ℝ) * (s : ℝ) ^ 120 ≤ (s : ℝ) ^ 121 := s_pow_mul_le hs100 (by omega) s le_rfl
      have hi1 : (Fintype.card ι : ℝ) ≤ (s : ℝ) ^ 121 := hiR.trans (by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 121 by omega))
      linarith
    have h2 : (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * Real.log (small s)) ≤ (s : ℝ) * (2 * (s : ℝ) ^ 121) :=
      mul_le_mul hdR h1 (by have := Real.log_natCast_nonneg (small s); positivity) hs_pos.le
    have h3 : (s : ℝ) * (s : ℝ) ^ 121 ≤ (s : ℝ) ^ 122 := s_pow_mul_le hs100 (by omega) s le_rfl
    have h4 : 2 * (s : ℝ) ^ 122 ≤ (s : ℝ) ^ 200 := s_pow_mul_le hs100 (by omega) 2 (by linarith)
    linarith
  ·
    change Real.exp ((s : ℝ) ^ 10) * hcap s B ≤ (small s : ℝ) * (jets s B : ℝ)
    rw [hhcap, hprec]
    have h1 : Real.exp ((s : ℝ) ^ 10) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 90)) ≤
        Real.exp ((s : ℝ) ^ 120 / 2) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100)) := by
      have hfac : Real.exp ((s : ℝ) ^ 10) / Real.exp ((s : ℝ) ^ 90) ≤
          Real.exp ((s : ℝ) ^ 120 / 2) / Real.exp ((s : ℝ) ^ 100) := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have ha : (s : ℝ) ^ 10 ≤ (s : ℝ) ^ 100 := pow_le_pow_right₀ hs1 (by omega)
        have hb' : 2 * (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 120 / 2 := s_pow_mul_le_half hs100 (by omega) 2 (by linarith)
        have hc' : (0 : ℝ) ≤ (s : ℝ) ^ 90 := pow_nonneg hs_pos.le 90
        linarith
      have hmul := mul_le_mul_of_nonneg_right hfac (mul_nonneg (Real.exp_nonneg ((s : ℝ) ^ 30000)) hB_pos.le)
      have heq1 : Real.exp ((s : ℝ) ^ 10) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 90)) =
          Real.exp ((s : ℝ) ^ 10) / Real.exp ((s : ℝ) ^ 90) * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
      have heq2 : Real.exp ((s : ℝ) ^ 120 / 2) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100)) =
          Real.exp ((s : ℝ) ^ 120 / 2) / Real.exp ((s : ℝ) ^ 100) * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
      linarith
    rw [hprec] at hjt_ge
    exact h1.trans (mul_le_mul hsm_ge_exp hjt_ge (by positivity) (Nat.cast_nonneg _))
  ·
    change (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * Real.log (large s)) ≤ ampFrame s
    rw [hampF]
    have hlog : Real.log (large s) ≤ (s : ℝ) ^ 11000 := by
      have hpos : (0 : ℝ) < large s := lt_of_lt_of_le (Real.exp_pos _) hlg_ge_exp
      simpa [Real.log_exp] using Real.log_le_log hpos hlg_le_exp
    have h1 : (Fintype.card ι : ℝ) + (c : ℝ) * Real.log (large s) ≤ 2 * (s : ℝ) ^ 11001 := by
      have hmul : (c : ℝ) * Real.log (large s) ≤ (s : ℝ) * (s : ℝ) ^ 11000 :=
        mul_le_mul hcR hlog (Real.log_natCast_nonneg _) hs_pos.le
      have hpow : (s : ℝ) * (s : ℝ) ^ 11000 ≤ (s : ℝ) ^ 11001 := s_pow_mul_le hs100 (by omega) s le_rfl
      have hi1 : (Fintype.card ι : ℝ) ≤ (s : ℝ) ^ 11001 := hiR.trans (by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 11001 by omega))
      linarith
    have h2 : (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * Real.log (large s)) ≤ (s : ℝ) * (2 * (s : ℝ) ^ 11001) :=
      mul_le_mul hdR h1 (by have := Real.log_natCast_nonneg (large s); positivity) hs_pos.le
    have h3 : (s : ℝ) * (s : ℝ) ^ 11001 ≤ (s : ℝ) ^ 11002 := s_pow_mul_le hs100 (by omega) s le_rfl
    have h4 : 2 * (s : ℝ) ^ 11002 ≤ (s : ℝ) ^ 12000 := s_pow_mul_le hs100 (by omega) 2 (by linarith)
    linarith
  ·
    unfold ampU
    rw [hprec]
    have h1 : (alphabet s : ℝ) ^ 100 * (2 * (Real.exp ((s : ℝ) ^ 30000) * B)) ≤
        Real.exp ((s : ℝ) ^ 11000 / 2) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100)) := by
      have ha100 : (alphabet s : ℝ) ^ 100 ≤ Real.exp ((100 : ℝ) * (s : ℝ) ^ 10000) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) halb_le 100
      have hfac : (alphabet s : ℝ) ^ 100 * 2 * Real.exp ((s : ℝ) ^ 100) ≤ Real.exp ((s : ℝ) ^ 11000 / 2) := by
        have h2 : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul ha100 h2 (by norm_num) (Real.exp_nonneg _)) (Real.exp_nonneg ((s : ℝ) ^ 100))
        refine hmul.trans ?_
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have ha : (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 10000 := pow_le_pow_right₀ hs1 (by omega)
        have hb' : (1 : ℝ) ≤ (s : ℝ) ^ 10000 := one_le_pow₀ hs1
        have hc' : (102 : ℝ) * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 11000 / 2 := s_pow_mul_le_half hs100 (by omega) 102 (by linarith)
        linarith
      have hdiv : (alphabet s : ℝ) ^ 100 * 2 ≤ Real.exp ((s : ℝ) ^ 11000 / 2) / Real.exp ((s : ℝ) ^ 100) := by
        rw [le_div_iff₀ (Real.exp_pos _)]; exact hfac
      have hmul := mul_le_mul_of_nonneg_right hdiv (mul_nonneg (Real.exp_nonneg ((s : ℝ) ^ 30000)) hB_pos.le)
      have heq1 : (alphabet s : ℝ) ^ 100 * (2 * (Real.exp ((s : ℝ) ^ 30000) * B)) =
          (alphabet s : ℝ) ^ 100 * 2 * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
      have heq2 : Real.exp ((s : ℝ) ^ 11000 / 2) * (Real.exp ((s : ℝ) ^ 30000) * B / Real.exp ((s : ℝ) ^ 100)) =
          Real.exp ((s : ℝ) ^ 11000 / 2) / Real.exp ((s : ℝ) ^ 100) * (Real.exp ((s : ℝ) ^ 30000) * B) := by ring
      linarith
    rw [hprec] at hjt_ge
    exact h1.trans (mul_le_mul hlg_ge_exp hjt_ge (by positivity) (Nat.cast_nonneg _))
end Engine
end OAI.NumberTheory.Transcendence.LoopD
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.CurveDrive ===
section
section
namespace OAI.NumberTheory.Transcendence.MixedTate
public def CurveDriveSpec : Prop :=
  ∀ (α : Type) [Finite α] (x : α → ℂ), (∀ i, x i ∈ Curves.periodField) →
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
    (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι) (V : Drive.Vertex K ι),
    V.Ready True ∧ Continuous V.gal ∧ ∀ i, x i ∈ Groups.matrixField qbar V.P
end OAI.NumberTheory.Transcendence.MixedTate
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Diophantine.Defs ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial
section Fixed
variable {K : Type*} [NormedField K] [CharZero K]
public def HasFiniteMeasure {ι : Type*} (x : ι → K) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
    f.totalDegree ≤ d → jointDegree f.coeff ≤ d → aeval x f ≠ 0 →
    (2:ℝ) ^ (-C * (1 + affineHeight f.coeff / Real.log 2)) ≤ ‖aeval x f‖
public def FiniteDiophantineType (s : Set K) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → K), (∀ i, x i ∈ s) → HasFiniteMeasure x
end Fixed
variable {ι : Type*}
public def HasQuasiMeasure (x : ι → ℂ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 2 ≤ C ∧ ∀ f : MvPolynomial ι qbar,
    f.totalDegree ≤ d → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (C *
      Real.logb 2 (2 + (jointDegree f.coeff : ℝ) + affineHeight f.coeff / Real.log 2) ^ C))) ≤
      ‖aeval x f‖
public def QuasiDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasQuasiMeasure x
public def HasGrowingMeasure (x : ι → ℂ) : Prop :=
  ∃ C : ℝ, ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι ℤ,
    (f.totalDegree : ℝ) ≤ J → (∀ i, ‖f.coeff i‖ ≤ (2:ℝ)^J) → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (J ^ C))) ≤ ‖aeval x f‖
public def GrowingDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasGrowingMeasure x
public def HasHybridMeasure (x : ι → ℂ) : Prop :=
  ∃ C : ℝ, ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι qbar,
    (f.totalDegree : ℝ) ≤ J → (jointDegree f.coeff : ℝ) ≤ (2:ℝ)^J →
    affineHeight f.coeff ≤ (2:ℝ)^J → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (J ^ C))) ≤ ‖aeval x f‖
public def HybridDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasHybridMeasure x
public def HasLinearHybridMeasure (x : ι → ℂ) : Prop :=
  ∃ C : ℝ, ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι qbar,
    (f.totalDegree : ℝ) ≤ J → (jointDegree f.coeff : ℝ) ≤ (2:ℝ)^J → aeval x f ≠ 0 →
    (2:ℝ) ^ (-((2:ℝ) ^ (J ^ C)) * (1 + affineHeight f.coeff)) ≤ ‖aeval x f‖
public def LinearHybridDiophantineType (s : Set ℂ) : Prop :=
  ∀ (ι : Type) [Finite ι] (x : ι → ℂ), (∀ i, x i ∈ s) → HasLinearHybridMeasure x
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.CurveType ===
section
section
namespace OAI.NumberTheory.Transcendence.MixedTate
public def CurveType : Prop := Arith.LinearHybridDiophantineType Curves.periodField
end OAI.NumberTheory.Transcendence.MixedTate
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Diophantine.Bounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial
variable {ι : Type*}
public def evalLast (x : ι → ℂ) (f : MvPolynomial (Option ι) qbar) : Polynomial ℂ :=
  aeval (fun i ↦ Option.elim i Polynomial.X (fun j ↦ Polynomial.C (x j))) f
public def RootChoice (x : ι → ℂ) (f : MvPolynomial (Option ι) qbar) (y : ℂ) : Prop :=
  evalLast x f ≠ 0 ∧ (evalLast x f).IsRoot y
public def HasFiniteIntMeasure {K : Type*} [NormedField K] [Algebra ℤ K] (x : ι → K) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, ((2 : ℕ) : ℝ) ≤ H → ∀ f : MvPolynomial ι ℤ,
    f.totalDegree ≤ d → (∀ i, ‖f.coeff i‖ ≤ H) → aeval x f ≠ 0 →
    H ^ (-C) ≤ ‖aeval x f‖
public def InBox (d e : ℕ) (B : ℝ) (f : MvPolynomial ι qbar) : Prop :=
  f.totalDegree ≤ d ∧
    ∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ e ∧ height (f.coeff i) ≤ B
public def BoxBound (x : ι → ℂ) (d e : ℕ) (B C : ℝ) : Prop :=
  ∀ f : MvPolynomial ι qbar, InBox d e B f → aeval x f ≠ 0 →
    Real.exp (-C * B) ≤ ‖aeval x f‖ ∧ ‖aeval x f‖ ≤ Real.exp (C * B)
public def HasFiniteBoxMeasure (x : ι → ℂ) : Prop :=
  ∀ d e : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → BoxBound x d e B C
public def HasFiniteBranchMeasure (x : ι → ℂ) : Prop :=
  ∀ d e s : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    ∀ y : Fin s → ℂ,
      (∀ i : Fin s, ∃ f : MvPolynomial (Option (ι ⊕ Fin i.val)) qbar, InBox d e B f ∧
        RootChoice (Sum.elim x (fun j : Fin i.val ↦ y (Fin.castLE i.isLt.le j))) f (y i)) →
      BoxBound (Sum.elim x y) d e B C
public def HasQuasiUnivariateMeasure (x : ℂ) : Prop :=
  ∃ C : ℝ, 2 ≤ C ∧ ∀ f : Polynomial qbar, Polynomial.aeval x f ≠ 0 →
    -Real.logb 2 ‖Polynomial.aeval x f‖ ≤
      (2 : ℝ) ^ (C * Real.logb 2
        (2 + (f.natDegree : ℝ) + (jointDegree f.coeff : ℝ) +
          affineHeight f.coeff / Real.log 2) ^ C)
public def HasBranchSize (B : ℝ) (f : MvPolynomial ι qbar) : Prop :=
  (f.totalDegree : ℝ) ≤ B ∧ (jointDegree f.coeff : ℝ) ≤ B ∧
    affineHeight f.coeff / Real.log 2 ≤ B
public def HasGrowingBranchMeasure (x : ι → ℂ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ b : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 2 ≤ J →
    ∀ (f : MvPolynomial (ι ⊕ Fin b) qbar), HasBranchSize (J ^ a) f →
      ∀ u : Fin b → ℂ, (∀ i, ∃ g, HasBranchSize (J ^ a) g ∧ RootChoice x g (u i)) →
        aeval (Sum.elim x u) f ≠ 0 →
          (2 : ℝ) ^ (-((2 : ℝ) ^ (J ^ C))) ≤ ‖aeval (Sum.elim x u) f‖
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial
public class FiniteTransfer : Prop where
  hasFiniteMeasure_iff_int {K : Type} [NormedField K] [CharZero K] [Algebra ℤ K]
    {ι : Type} [Finite ι] (x : ι → K) : HasFiniteMeasure x ↔ HasFiniteIntMeasure x
  individual {K : Type} [NormedField K] [CharZero K] {ι : Type} [Finite ι] {x : ι → K}
    (hx : HasFiniteMeasure x) (d e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 2 ≤ H → ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
      f.totalDegree ≤ d →
      (∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ e ∧ Real.exp (height (f.coeff i)) ≤ H) →
      aeval x f ≠ 0 → H ^ (-C) ≤ ‖aeval x f‖
  boxes {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasFiniteMeasure x → HasFiniteBoxMeasure x
  finiteBranches {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasFiniteMeasure x → HasFiniteBranchMeasure x
  of_algebraic {K : Type} [NormedField K] [CharZero K]
    {ι κ : Type} [Finite ι] [Finite κ] {x : ι → K} {y : κ → K}
    (hx : HasFiniteMeasure x)
    (h : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y j)) :
    HasFiniteMeasure y
  adjoin {K : Type} [NormedField K] [CharZero K] {s : Set K} :
    FiniteDiophantineType s → FiniteDiophantineType (IntermediateField.adjoin ℚ s : Set K)
  algebraicClosure {B K : Type} [Field B] [NormedField K] [CharZero K] [Algebra B K]
    {F : IntermediateField B K} :
    FiniteDiophantineType (F : Set K) →
    FiniteDiophantineType (algebraicClosure F K : Set K)
export FiniteTransfer (hasFiniteMeasure_iff_int)
section
variable {K : Type} [NormedField K] [CharZero K]
namespace HasFiniteMeasure
export FiniteTransfer (individual boxes finiteBranches of_algebraic)
lemma fdt_adjoin [FiniteTransfer] {ι : Type} [Finite ι] {x : ι → K}
    (hx : HasFiniteMeasure x) :
    FiniteDiophantineType (IntermediateField.adjoin ℚ (Set.range x) : Set K) := by
  intro κ _ y hy
  exact hx.of_algebraic fun j ↦ isAlgebraic_algebraMap (⟨y j, hy j⟩ : IntermediateField.adjoin ℚ _)
end HasFiniteMeasure
namespace FiniteDiophantineType
export FiniteTransfer (adjoin algebraicClosure)
lemma mono {s t : Set K} (hs : FiniteDiophantineType s) (h : t ⊆ s) :
    FiniteDiophantineType t :=
  fun ι _ x hx ↦ hs ι x (fun i ↦ h (hx i))
end FiniteDiophantineType
end
public class HybridTransfer : Prop where
  of_algebraic {ι κ : Type} [Finite ι] [Finite κ] {x : ι → ℂ} {y : κ → ℂ}
    (hx : HasLinearHybridMeasure x)
    (h : ∀ j, IsAlgebraic (IntermediateField.adjoin qbar (Set.range x)) (y j)) :
    HasLinearHybridMeasure y
  adjoin {s : Set ℂ} : LinearHybridDiophantineType s →
    LinearHybridDiophantineType (IntermediateField.adjoin qbar s : Set ℂ)
  algebraicClosure {F : IntermediateField qbar ℂ} : LinearHybridDiophantineType (F : Set ℂ) →
    LinearHybridDiophantineType (algebraicClosure F ℂ : Set ℂ)
  hasFiniteMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasLinearHybridMeasure x → HasFiniteMeasure x
  hasHybridMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasLinearHybridMeasure x → HasHybridMeasure x
  hasQuasiMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasHybridMeasure x → HasQuasiMeasure x
  hasGrowingMeasure {ι : Type} [Finite ι] {x : ι → ℂ} :
    HasHybridMeasure x → HasGrowingMeasure x
  univariate {x : ℂ} : HasQuasiMeasure (fun _ : Unit ↦ x) → HasQuasiUnivariateMeasure x
namespace HasHybridMeasure
export HybridTransfer (hasQuasiMeasure hasGrowingMeasure)
end HasHybridMeasure
namespace HasQuasiMeasure
export HybridTransfer (univariate)
end HasQuasiMeasure
namespace HasLinearHybridMeasure
export HybridTransfer (of_algebraic hasFiniteMeasure hasHybridMeasure)
variable [HybridTransfer] {ι : Type} [Finite ι] {x : ι → ℂ}
lemma hasGrowingMeasure (hx : HasLinearHybridMeasure x) : HasGrowingMeasure x :=
  hx.hasHybridMeasure.hasGrowingMeasure
lemma hasQuasiMeasure (hx : HasLinearHybridMeasure x) : HasQuasiMeasure x :=
  hx.hasHybridMeasure.hasQuasiMeasure
lemma type_adjoin (hx : HasLinearHybridMeasure x) :
    LinearHybridDiophantineType (IntermediateField.adjoin qbar (Set.range x) : Set ℂ) := by
  intro κ _ y hy
  exact hx.of_algebraic fun j ↦
    isAlgebraic_algebraMap (⟨y j, hy j⟩ : IntermediateField.adjoin qbar _)
end HasLinearHybridMeasure
namespace LinearHybridDiophantineType
export HybridTransfer (adjoin algebraicClosure)
variable {s t : Set ℂ}
lemma mono (hs : LinearHybridDiophantineType s) (h : t ⊆ s) : LinearHybridDiophantineType t :=
  fun ι _ x hx ↦ hs ι x (fun i ↦ h (hx i))
variable [HybridTransfer]
lemma finite (hs : LinearHybridDiophantineType s) : FiniteDiophantineType s :=
  fun ι _ x hx ↦ (hs ι x hx).hasFiniteMeasure
lemma quasi (hs : LinearHybridDiophantineType s) : QuasiDiophantineType s :=
  fun ι _ x hx ↦ (hs ι x hx).hasQuasiMeasure
lemma growing (hs : LinearHybridDiophantineType s) : GrowingDiophantineType s :=
  fun ι _ x hx ↦ (hs ι x hx).hasGrowingMeasure
end LinearHybridDiophantineType
lemma hasGrowingMeasure_iff_pos {ι : Type*} (x : ι → ℂ) :
    HasGrowingMeasure x ↔
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 2 ≤ J → ∀ f : MvPolynomial ι ℤ,
      (f.totalDegree : ℝ) ≤ J → (∀ i, ‖f.coeff i‖ ≤ (2 : ℝ)^J) → aeval x f ≠ 0 →
      (2 : ℝ) ^ (-((2 : ℝ) ^ (J ^ C))) ≤ ‖aeval x f‖ := by
  refine ⟨?_, fun ⟨C, _, h⟩ ↦ ⟨C, h⟩⟩
  rintro ⟨C, h⟩
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right ..), fun J hJ f hd hb hf ↦
    le_trans ?_ (h J hJ f hd hb hf)⟩
  have : 1 ≤ J := le_trans (by norm_num) hJ
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le this (le_max_left ..))))
public def GrowingTransfer : Prop :=
  ∀ {ι : Type} [Finite ι] {x : ι → ℂ}, HasGrowingMeasure x → HasGrowingBranchMeasure x
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Kalman.Exact ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Matrix Filter Arith
variable {ι : Type} [Fintype ι]
lemma short {q d : ℕ} [NeZero q] (hd : 0 < d) (a : ι → ZMod q) :
    ∃ m : ℕ, 0 < m ∧ m ≤ d ^ Fintype.card ι ∧
      ∃ v : ι → ℤ, (∀ i, ‖v i‖ * d ≤ (q:ℝ)) ∧ (fun i => (v i : ZMod q)) = m • a := by
  classical
  let color (z : ZMod q) : Fin d :=
    ⟨(d * z.val) / q, (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
      (Nat.mul_lt_mul_of_pos_left z.val_lt hd)⟩
  have close {x y} (h : color x = color y) :
      ‖(x.val : ℤ) - y.val‖ * d ≤ (q:ℝ) := by
    have hdiv : (d * x.val) / q = (d * y.val) / q := congrArg Fin.val h
    rw [Int.norm_eq_abs, mul_comm, ← abs_of_nonneg (a := (d:ℝ)) (by positivity),
      ← abs_mul]
    have h₁ := Nat.mod_add_div (d * x.val) q
    rw [hdiv] at h₁
    have h₂ := Nat.mod_add_div (d * y.val) q
    have hx := Nat.mod_lt (d * x.val) (NeZero.pos q)
    have hy := Nat.mod_lt (d * y.val) (NeZero.pos q)
    have : |(d:ℤ) * ((x.val : ℤ) - y.val)| ≤ q := by
      rw [mul_sub, ← Int.natCast_mul, ← Int.natCast_mul, abs_le]
      omega
    exact_mod_cast this
  let f (t : Fin (d ^ Fintype.card ι + 1)) (i : ι) := color (t.val • a i)
  obtain ⟨x, y, lt, eq⟩ : ∃ x y, x < y ∧ f x = f y := by
    obtain ⟨x, y, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    exact (lt_or_gt_of_ne ne).elim (fun h => ⟨x, y, h, eq⟩) (fun h => ⟨y, x, h, eq.symm⟩)
  refine ⟨y.val - x.val, by omega, by omega,
    fun i => (y.val • a i).val - ((x.val • a i).val:ℤ),
    fun i => close (congrFun eq.symm i), ?_⟩
  rw [sub_nsmul _ (show x.val ≤ y.val from lt.le)]
  ext
  simp [sub_eq_add_neg]
lemma vanishes {p : ℕ} [Fact p.Prime] [Module ℤ_[p] ℂ]
    (a : ι → ℤ_[p]) (t : (ι → ℤ_[p]) →ₗ[ℤ_[p]] ℂ)
    (h : ∀ k : ℕ, ∃ N ≥ k, ∃ m : ℕ, 0 < m ∧ m < p^(N-k) ∧ ∃ v,
      t v = 0 ∧ ∀ i, PadicInt.toZModPow N (v i) = m • PadicInt.toZModPow N (a i)) :
    t a = 0 := by
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  have hp : (p : ℤ_[p]) ∈ I := by
    rw [show I = _ from PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  suffices hmem : t.rangeRestrict a ∈ ⨅ k : ℕ, I ^ k • (⊤ : Submodule ℤ_[p] t.range) by
    rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I (Ideal.IsPrime.ne_top inferInstance),
      Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  rw [Submodule.mem_iInf]
  intro k
  obtain ⟨N, hN, m, hm, hm', v, hv, eq⟩ := h k
  have hmdiv : (m : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (N-k) := by
    apply (ValuationRing.dvd_total _ _).resolve_right
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_natCast, ZMod.natCast_eq_zero_iff]
    exact fun d => (Nat.le_of_dvd hm d).not_gt hm'
  obtain ⟨r, hr⟩ := hmdiv
  have hdiv (i) : (p : ℤ_[p]) ^ N ∣ (m • a - v) i := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      Pi.sub_apply, Pi.smul_apply, map_sub, map_nsmul, eq, sub_self]
  choose b hb using hdiv
  have hb' : t (m • a - v) = t (((p : ℤ_[p]) ^ N) • b) := congrArg t (funext hb)
  rw [map_sub, map_nsmul, hv, sub_zero, map_smul] at hb'
  have he : t.rangeRestrict a = ((p : ℤ_[p]) ^ k) • (r • t.rangeRestrict b) := by
    apply Subtype.ext
    change t a = _ • (_ • t b)
    apply (nsmul_right_inj hm.ne').mp
    rw [hb', ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, smul_smul, mul_right_comm,
      ← hr, ← pow_add, Nat.sub_add_cancel hN]
  rw [he]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp _) Submodule.mem_top
variable [DecidableEq ι] (p : Nat.Primes) {K : IntermediateField ℚ ℂ} (P : GL ι ℂ)
    (gal : GK K →* GL ι ZHat)
variable (rigid : ∀ᶠ s : ℕ in atTop, ∀ᶠ B : ℝ in atTop,
      Rigid s p K P ((GeneralLinearGroup.map (ZHat.mod (level s p))).comp gal) B)
    (f : ι → qbar) (hf : ∀ i, (f i : ℂ) ∈ K) (e : ι → ℤ)
include rigid hf in
lemma kills_short (he : ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ)))) = 0) :
    ∀ᶠ s in atTop, ∀ v : ι → ℤ,
      (∀ i, ‖v i‖ * (alphabet s : ℝ) ^ 100 ≤ level s p) →
      (fun i => (v i : ZMod (primary s p))) ∈ reachable s p K ((MonoidHom.comp (GeneralLinearGroup.map (ZHat.mod (level s p))) gal)) e →
      ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (v i : ℂ)))) = 0 := by
  have small : ∀ᶠ s in atTop, ∀ i, ‖e i‖ ≤ 2 ^ s := by
    exact eventually_all.mpr fun i =>
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2) |>.eventually
        (eventually_ge_atTop _)
  filter_upwards [rigid, small, eventually_ge_atTop p.val,
    eventually_ge_atTop (Fintype.card ι ^ 2), eventually_ge_atTop (Module.finrank ℚ K)]
    with s hr se sp si sk
  intro v hv reach
  by_contra nz
  let z := ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (v i : ℂ))))
  obtain ⟨B, rigidB, b1, b2, b3⟩ := (hr.and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (affineHeight f)).and (eventually_ge_atTop (-Real.log ‖z‖))))).exists
  refine rigidB f e v ?_ reach
  refine ⟨si, sp, sk.trans (Nat.lt_two_pow_self.le), b1, hf, b2, se, ?_, hv, ?_⟩
  · rw [he, norm_zero]
    positivity
  · exact (Real.le_log_iff_exp_le (norm_pos_iff.mpr nz)).mp (neg_le.mp b3)
lemma room (k b : ℕ) :
    ∀ᶠ s in atTop, k ≤ digits s ∧
      (alphabet s ^ 100) ^ b < p.val ^ (digits s - k) := by
  filter_upwards [eventually_ge_atTop (k + 100*b + 2)] with s hs
  suffices h : k + s ^ 10000 * (100 * b) < digits s by
    refine ⟨(Nat.le_add_right ..).trans h.le, ?_⟩
    rw [alphabet_def, ← pow_mul, ← pow_mul]
    exact lt_of_lt_of_le
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_sub_iff_add_lt'.mpr h))
      (Nat.pow_le_pow_left p.2.two_le _)
  rw [digits_def]
  have h : 10000 + 1 ≤ (20000 : ℕ) := by decide
  generalize 10000 = a at h ⊢
  generalize 20000 = d at h ⊢
  have sp : 0 < s := by omega
  have sap : 0 < s ^ a := pow_pos sp _
  calc
    _ ≤ s ^ a * (k + 100*b) := by
      rw [mul_add]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ sap) _
    _ < s ^ a * s := Nat.mul_lt_mul_of_pos_left (by omega) sap
    _ ≤ _ := by rw [← pow_succ]; exact Nat.pow_le_pow_right sp h
lemma reduced_mem (s : ℕ) (σ : GK K) :
    (fun i => ZHat.mod (primary s p)
      (((gal σ).val *ᵥ (fun i => (e i : ZHat))) i)) ∈ reachable s p K ((MonoidHom.comp (GeneralLinearGroup.map (ZHat.mod (level s p))) gal)) e := by
  apply Submodule.subset_span
  refine ⟨σ, ?_⟩
  have hh :
      ((((MonoidHom.comp (GeneralLinearGroup.map (ZHat.mod (level s p))) gal)) σ).val.map (project s p)) =
      (gal σ).val.map (ZHat.mod (primary s p)) := by
    ext i j
    exact ZHat.cast_mod (primary_dvd_level s p) _
  funext i
  beta_reduce
  rw [hh]
  rw [RingHom.map_mulVec]
  simp [Function.comp_def]
include rigid hf in
theorem rigid_exact
    (he : (fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => (e i : ℂ))) = 0)
    (φ : ℤ_[p.val] →+* ℂ) (σ : GK K) :
    (fun i => (f i : ℂ)) ⬝ᵥ
      ((P * GeneralLinearGroup.map (φ.comp (ZHat.proj p)) (gal σ)).val *ᵥ
        (fun i => (e i : ℂ))) = 0 := by
  let y := (gal σ).val *ᵥ (fun i => (e i : ZHat))
  let a (i) := y i p
  let := φ.toAlgebra
  let t : (ι → ℤ_[p.val]) →ₗ[ℤ_[p.val]] ℂ :=
    { toFun := fun x => ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => φ (x i))))
      map_add' := by
        intro x y
        rw [show (fun i => φ ((x+y) i)) = (fun i => φ (x i)) + (fun i => φ (y i)) from
          funext fun _ => map_add _ _ _, mulVec_add, dotProduct_add]
      map_smul' := by
        intro c x
        rw [show (fun i => φ ((c • x) i)) = c • (fun i => φ (x i)) from
          funext fun _ => map_mul _ _ _, mulVec_smul, dotProduct_smul]
        rfl }
  have ha :
      (GeneralLinearGroup.map (φ.comp (ZHat.proj p)) (gal σ)).val *ᵥ
        (fun i => (e i : ℂ)) = fun i => φ (a i) := by
    funext i
    change _ = φ.comp (ZHat.proj p) (((gal σ).val *ᵥ _) i)
    rw [RingHom.map_mulVec]
    simp [Function.comp_def]
  rw [Units.val_mul, ← mulVec_mulVec, ha]
  change t a = 0
  apply vanishes
  intro k
  obtain ⟨s, kill, hN, big⟩ :=
    ((kills_short p P gal rigid f hf e he).and (room p k (Fintype.card ι))).exists
  obtain ⟨m, hm, hm', v, hv, eq⟩ :=
    short (pow_pos (NeZero.pos (alphabet s)) 100) (fun i => ZHat.mod (primary s p) (y i))
  refine ⟨digits s, hN, m, hm, hm'.trans_lt big, fun i => (v i : ℤ_[p.val]), ?_, ?_⟩
  · change ((fun i => (f i : ℂ)) ⬝ᵥ (P.val *ᵥ (fun i => φ (v i : ℤ_[p.val])))) = 0
    simp only [map_intCast]
    apply kill
    · intro i
      have h := hv i
      rw [Nat.cast_pow] at h
      exact h.trans (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) (primary_dvd_level s p)))
    · rw [eq]
      exact Submodule.smul_of_tower_mem _ _ (reduced_mem p gal e s σ)
  · intro i
    rw [map_intCast]
    change _ = m • PadicInt.toZModPow (digits s) (y i p)
    rw [← ZHat.mod_prime_pow]
    exact congrFun eq i
end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.LoopD.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.LoopD
open Matrix Groups MvPolynomial PolyAction Arith
open Real (exp log)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
namespace Trace
public def weight {σ : Type} (m : Mon σ d) : ℕ := m.val.multinomial
public def seed (ι : Type) [DecidableEq ι] (d : ℕ) : Mon (ι × ι) d → ℤ :=
  fun m => weight m * evalVec d (fun i => if i.1 = i.2 then 1 else 0) m
public def test (d : ℕ) (p : MvPolynomial (ι × ι) qbar) (m : Mon (ι × ι) d) : qbar :=
  p.coeff m.val / weight m
variable {σ : Type}
lemma weight_dvd (m : Mon σ d) : weight m ∣ d.factorial := by
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial m.le)
  rw [Finsupp.degree_apply, ← Nat.multinomial_spec, weight, Finsupp.multinomial_eq]
  exact dvd_mul_left ..
lemma weight_ne (m : Mon σ d) : weight m ≠ 0 :=
  ne_zero_of_dvd_ne_zero d.factorial_ne_zero (weight_dvd m)
section
variable [Fintype σ]
public def series (d : ℕ) (x : σ → ℂ) : MvPolynomial σ ℂ :=
  ∑ n ∈ Finset.range (d + 1), (∑ i, x i • X i)^n
lemma degree_series (d : ℕ) (x : σ → ℂ) : (series d x).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun n hn => (totalDegree_pow ..).trans ?_
  exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    (totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans (totalDegree_X ..).le)).trans
      (mul_one d).le
lemma coeffVec_series (x : σ → ℂ) (m : Mon σ d) :
    coeffVec d (series d x) m = weight m * evalVec d x m := by
  simp [series, coeffVec_apply, coeff_sum, coeff_linearCombination_X_pow_of_fintype,
    show m.val.sum (fun _ n => n) = m.val.degree from rfl, m.le, weight, evalVec]
end
lemma bind_series (g : GL ι ℂ) :
    bind₁ (affine (glCopies ι g).val 0)
      (series d (fun i => if i.1 = i.2 then 1 else 0)) =
    series d (fun i => g.val i.1 i.2) := by
  have tr : bind₁ (affine (glCopies ι g).val 0)
      (∑ i : ι × ι, (if i.1 = i.2 then (1:ℂ) else 0) • X i)
      = ∑ i : ι × ι, g.val i.1 i.2 • X i := by
    simp [Fintype.sum_prod_type, ite_smul]
    simp [affine, Fintype.sum_prod_type, glCopies_val_apply, smul_eq_C_mul, apply_ite C,
      ite_mul]
  simp_rw [series, map_sum, map_pow, tr]
lemma rho_seed (g : GL ι ℂ) (m : Mon (ι × ι) d) :
    ((rho d g).val *ᵥ (fun k => (seed ι d k : ℂ))) m =
      weight m * evalVec d (fun i => g⁻¹.val i.1 i.2) m := by
  have h : (fun k => (seed ι d k : ℂ)) =
      coeffVec d (series d (fun i => if i.1 = i.2 then 1 else 0)) := by
    funext k
    rw [coeffVec_series, seed, Int.cast_mul, Int.cast_natCast]
    change _ * Int.castRingHom ℂ (evalVec ..) = _
    rw [map_evalVec]
    simp
  rw [h, rho_mulVec_coeffVec _ _ (degree_series ..), bind_series, coeffVec_series]
lemma reading_seed (p : MvPolynomial (ι × ι) qbar) (hp : p.totalDegree ≤ d)
    (g : GL ι ℂ) :
    reading (rho d g) (test d p) (seed ι d) = aeval (fun i => g⁻¹.val i.1 i.2) p := by
  refine Eq.trans ?_ (map_coeffVec_dotProduct (algebraMap qbar ℂ) _ hp)
  apply Finset.sum_congr rfl
  intro m _
  change algebraMap qbar ℂ (test d p m) * _ = _
  rw [rho_seed, test, map_div₀, map_natCast, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (weight_ne m))]
  rfl
omit [Fintype ι] [DecidableEq ι] in
lemma test_mem (K : IntermediateField ℚ ℂ) (p : MvPolynomial (ι × ι) qbar)
    (hp : ∀ m, (↑(p.coeff m : qbar) : ℂ) ∈ K) (m : Mon (ι × ι) d) :
    (test d p m : ℂ) ∈ K := by
  change algebraMap qbar ℂ (test d p m) ∈ K
  rw [test, map_div₀, map_natCast]
  exact K.div_mem (hp _) (K.natCast_mem _)
private lemma factorial_le (n : ℕ) : (n.factorial : ℝ) ≤ 2 ^ (n ^ 2) := by
  have : n.factorial ≤ (2 ^ n)^n :=
    n.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  rw [sq, pow_mul]
  exact_mod_cast this
lemma norm_seed (m : Mon (ι × ι) d) : ‖seed ι d m‖ ≤ 2 ^ (d ^ 2) := by
  rw [seed, norm_mul, evalVec_prod, norm_prod]
  have w : ‖(weight m : ℤ)‖ ≤ d.factorial := by
    rw [Int.norm_eq_abs, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast Nat.le_of_dvd d.factorial_pos (weight_dvd m)
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (w.trans (factorial_le _))
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (by split <;> simp)
omit [DecidableEq ι] in
lemma height_test (d : ℕ) (p : MvPolynomial (ι × ι) qbar) :
    affineHeight (test d p) ≤ affineHeight p.coeff + d^2 := by
  have hp : (Set.range p.coeff).Finite := (AddMonoidAlgebra.coeff p).finite_range
  let N : qbar := d.factorial
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  let charge (v : Emb qbar) :=
    v.logsAff p.coeff + v.arch (d^2) - log (v.abv N)
  have total : (Emb.mean qbar) charge = affineHeight p.coeff + d^2 := by
    unfold charge
    rw [Emb.mean_sub, Emb.mean_add, Emb.mean_logsAff hp, Emb.mean_arch,
      Emb.product_formula, sub_zero]
  have cast (v : Emb qbar) (n : ℕ) (hn : n ≤ d.factorial) :
      v.abv (n : qbar) ≤ exp (v.arch (d^2)) := by
    rw [← Int.cast_natCast]
    apply v.abv_intCast_le
    rw [Int.cast_natCast, Nat.abs_cast, ← Nat.cast_pow,
      ← mul_one (↑(d^2) : ℝ), Real.exp_nat_mul]
    exact (Nat.cast_le.mpr hn).trans ((factorial_le _).trans
      (pow_le_pow_left₀ (by norm_num) (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) _))
  rw [← total]
  apply Emb.affineHeight_le (Set.finite_range _)
  · exact ((Emb.light_logsAff hp).add (Emb.light_arch _)).sub (Emb.light_log _)
  · intro v
    exact sub_nonneg.mpr (((Real.log_le_iff_le_exp (v.abv.pos hN)).mpr
      (cast v d.factorial le_rfl)).trans (le_add_of_nonneg_left (v.logsAff_nonneg hp)))
  · intro v m
    obtain ⟨n, hn⟩ := weight_dvd m
    have le : n ≤ d.factorial :=
      Nat.le_of_dvd d.factorial_pos (dvd_of_mul_left_eq _ hn.symm)
    have prod : N = weight m * (n : qbar) := by simp [N, hn]
    have rwtest : test d p m = p.coeff m.val * n / N := by
      rw [test, div_eq_div_iff (Nat.cast_ne_zero.mpr (weight_ne m)) hN, prod,
        mul_assoc, mul_comm (n : qbar)]
    rw [rwtest]
    exact v.abv_div_le
      (v.abv_mul_le (v.abv_le_exp_logsAff hp m.val) (cast v n le)) N
end Trace
variable {K : IntermediateField ℚ ℂ}
private abbrev ent (g : GL ι ℂ) : ι × ι → ℂ := fun i => g.val i.1 i.2
private lemma clear_inverse (p : MvPolynomial (ι × ι) K) :
    ∃ (n : ℕ) (q : MvPolynomial (ι × ι) K), ∀ g : GL ι ℂ,
      aeval (ent g) q = g.val.det ^ n * aeval (ent g⁻¹) p := by
  let Xmat : Matrix ι ι (MvPolynomial (ι × ι) K) := .of fun i j => X (i, j)
  have val (g : GL ι ℂ) : (aeval (ent g)).mapMatrix Xmat = g.val :=
    Matrix.ext fun i j => aeval_X (ent g) (i, j)
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨n,q,h⟩ := hp
    obtain ⟨n',q',h'⟩ := hp'
    refine ⟨n+n', q * Xmat.det ^ n' + q' * Xmat.det ^ n, fun g => ?_⟩
    simp only [map_add, map_mul, map_pow, AlgHom.map_det, val, h, h', pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨n,q,h⟩ := hp
    refine ⟨n+1, q * Xmat.adjugate i.1 i.2, fun g => ?_⟩
    have adj : (aeval (ent g)).mapMatrix Xmat.adjugate = g.val.det • g⁻¹.val := by
      rw [AlgHom.map_adjugate, val]
      simpa [_root_.mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
    have adj' : aeval (ent g) (Xmat.adjugate i.1 i.2) = g.val.det * ent g⁻¹ i :=
      congrArg (fun M => M i.1 i.2) adj
    rw [map_mul, h, map_mul, adj', aeval_X, pow_succ]
    exact mul_mul_mul_comm ..
variable [NumberField K]
private lemma realize (p : MvPolynomial (ι × ι) K) :
    ∃ (d : ℕ) (f : Mon (ι × ι) d → qbar) (e : Mon (ι × ι) d → ℤ),
      (∀ m, (f m : ℂ) ∈ K) ∧ ∀ g : GL ι ℂ,
        (reading (rho d g) f e = 0 ↔ aeval (ent g) p = 0) := by
  obtain ⟨n, q, hq⟩ := clear_inverse p
  let ιK := (IntermediateField.inclusion (show K ≤ qbar from le_algebraicClosure _ _ _)).toRingHom
  let r := MvPolynomial.map ιK q
  refine ⟨_, Trace.test r.totalDegree r, Trace.seed ι r.totalDegree,
    Trace.test_mem K _ (fun m => ?_), fun g => ?_⟩
  · unfold r
    rw [coeff_map_apply]
    exact (q.coeff m).property
  · have val : aeval (ent g⁻¹) r = aeval (ent g⁻¹) q :=
      eval₂Hom_map_hom ιK _ (algebraMap qbar ℂ) _
    rw [Trace.reading_seed _ le_rfl, show (fun i => g⁻¹.val i.1 i.2) = ent g⁻¹ from rfl,
      val, hq, inv_inv, mul_eq_zero_iff_left (pow_ne_zero n (g⁻¹).det_ne_zero)]
open MixedTate.Kalman
theorem DQual.assemblyStep (h : DRigid) : DQual := by
  intro K _ ι _ _ V hv hc q hq p φ σ
  obtain ⟨d, f, e, hf, van⟩ := realize q
  have gal_eq (n : ℕ) [NeZero n] :
      (GeneralLinearGroup.map (ZHat.mod n)).comp ((rho d).comp V.gal)
      = (rho d).comp (V.galMod n) :=
    MonoidHom.ext fun _ => map_rho ..
  apply (van _).mp
  rw [map_mul, ← map_rho]
  exact rigid_exact p _ ((rho d).comp V.gal)
    (by simpa only [gal_eq] using h K ι V hv hc d p)
    f hf e ((van V.P).mpr hq) φ σ
omit [DecidableEq ι] [NumberField K] in
private lemma exponent (b c : ℕ) :
    ∃ a : ℕ, ∀ d : ℕ,
      let s := (d+2)^a
      (d+2)^c ≤ s ∧ Fintype.card (Mon (ι × ι) d) ^ 2 ≤ s ∧
      b * 2 ^ d ≤ 2 ^ s ∧ (d+2)^2 ≤ s := by
  refine ⟨c + Fintype.card (ι × ι) * 2 + b + 2, fun d => ?_⟩
  intro s
  refine ⟨Nat.pow_le_pow_right (by omega) (by omega), ?_, ?_,
    Nat.pow_le_pow_right (by omega) (by omega)⟩
  · refine (Nat.pow_le_pow_left (Mon.card_le ..) 2).trans ?_
    rw [← pow_mul]
    unfold s
    gcongr <;> omega
  · calc
      _ ≤ 2 ^ b * 2 ^ d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ ≤ _ := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by omega)
        calc
          _ ≤ (b+1) * (d+2) := by nlinarith
          _ ≤ (d+2)^b * (d+2) := Nat.mul_le_mul_right _
            (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) b))
          _ ≤ s := by
            rw [← pow_succ]
            exact Nat.pow_le_pow_right (by omega) (by omega)
omit [Fintype ι] [DecidableEq ι] in
private lemma field_budget (p : MvPolynomial (ι × ι) qbar) :
    ∃ L : IntermediateField ℚ ℂ,
      NumberField L ∧ K ≤ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ K * jointDegree p.coeff ∧
      (∀ m, algebraMap qbar ℂ (p.coeff m) ∈ L) := by
  let x m := algebraMap qbar ℂ (p.coeff m)
  have eq : jointDegree x = jointDegree p.coeff := jointDegree_map _ _
  have : NumberField (jointField x) :=
    jointDegree_pos_iff.mp (eq.symm ▸ jointDegree_pos (AddMonoidAlgebra.coeff p).finite_range)
  refine ⟨K ⊔ jointField x, ?_, le_sup_left, ?_,
    fun m => (le_sup_right (a := K)) (mem_jointField x m)⟩
  · exact @NumberField.mk _ _ _ inferInstance
  · rw [← eq]
    exact IntermediateField.finrank_sup_le _ _
private lemma precision_budget (a : ℕ) :
    ∃ C : ℝ, ∀ (J : ℝ), 2 ≤ J →
      let s := (⌈J⌉₊+2)^a
      precision s * s ≤ log 2 * 2 ^ (J ^ C) := by
  simp -zeta only [precision_def]
  have hn : 1 ≤ (30000 : ℕ) := by decide
  generalize 30000 = n at *
  refine ⟨↑(3 + 3*a*n : ℕ), fun J hJ => ?_⟩
  intro s
  rw [Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  have j0 : 0 ≤ J := by linarith
  have u : 1 ≤ (s : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have bound : (s : ℝ) ≤ J ^ (3*a) := by
    rw [pow_mul]
    unfold s
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    have : 2^2 ≤ J^2 := by gcongr
    nlinarith [Nat.ceil_lt_add_one j0]
  have l : (1/2:ℝ) ≤ log 2 :=
    (show (1/2:ℝ) = 1 - 2⁻¹ by norm_num).trans_le (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have L : (s : ℝ) ≤ log 2 * exp (2*s) :=
    calc
      (s : ℝ) ≤ (1/2) * exp (2*s) := by linarith [Real.add_one_le_exp (2*s)]
      _ ≤ _ := mul_le_mul_of_nonneg_right l (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left L (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.exp_le_exp.mpr
  rw [pow_add, pow_mul _ (3*a), ← mul_assoc]
  have w : (3:ℝ) ≤ log 2 * J^3 :=
    (show (3:ℝ) ≤ (1/2) * 2^3 by norm_num).trans (by gcongr)
  have v : (s : ℝ) ≤ (s : ℝ)^n := le_self_pow₀ u (by omega)
  calc
    _ ≤ 3 * (s : ℝ)^n := by linarith
    _ ≤ _ := mul_le_mul w (pow_le_pow_left₀ (by positivity) bound _) (by positivity)
      ((show (0:ℝ) ≤ 3 by norm_num).trans w)
theorem DAmp.measure (h : DAmp) (V : Drive.Vertex K ι)
    (hv : V.Ready True) (hc : Continuous V.gal) :
    HasLinearHybridMeasure (fun i : ι × ι => V.P⁻¹.val i.1 i.2) := by
  obtain ⟨c, hc⟩ := h K ι V True hv hc
  obtain ⟨a, ha⟩ := exponent (ι := ι) (Module.finrank ℚ K) c
  obtain ⟨C, hC⟩ := precision_budget a
  refine ⟨C, fun J hJ p hp hj hne => ?_⟩
  let d := ⌈J⌉₊
  let s := (d+2)^a
  have jd : J ≤ d := Nat.le_ceil _
  have hdeg : p.totalDegree ≤ d := Nat.cast_le.mp (hp.trans jd)
  have hfield : jointDegree p.coeff ≤ 2 ^ d := by
    have : (jointDegree p.coeff : ℝ) ≤ 2 ^ d := hj.trans (by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) jd)
    exact_mod_cast this
  obtain ⟨hcost, hdim, hcap, hs⟩ := ha d
  have hds : d^2 ≤ s := (Nat.pow_le_pow_left (Nat.le_add_right ..) _).trans hs
  obtain ⟨L, hL, kle, ldeg, mem⟩ := field_budget (K := K) p
  let H := 1 + affineHeight p.coeff
  have hH : 1 ≤ H := le_add_of_nonneg_right (affineHeight_nonneg _)
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast (Nat.one_le_pow _ _ (by omega)).trans hs
  have adm : Admissible s L (s * H) (Trace.test d p) (Trace.seed ι d) := by
    refine ⟨hdim, ldeg.trans ((Nat.mul_le_mul_left _ hfield).trans hcap),
      one_le_mul_of_one_le_of_one_le s1 hH, Trace.test_mem L p mem, ?_, fun m => ?_⟩
    · refine (Trace.height_test d p).trans ?_
      rw [add_comm, show H = 1 + _ from rfl, mul_add, mul_one]
      exact add_le_add (by exact_mod_cast hds) (le_mul_of_one_le_left (affineHeight_nonneg _) s1)
    · exact (Trace.norm_seed m).trans (pow_le_pow_right₀ (by norm_num) hds)
  obtain ⟨B, _, hB, lower⟩ := hc d s hcost
  rw [← Trace.reading_seed p hdeg] at hne ⊢
  refine le_trans ?_ (lower _ ((hB trivial).le.trans adm.height_ge) L kle _ _ adm hne).le
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp, neg_mul, mul_neg,
    neg_le_neg_iff, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC J hJ) (zero_le_one.trans hH)
theorem DAmp.matrixField [HybridTransfer] (h : DAmp) (V : Drive.Vertex K ι)
    (hv : V.Ready True) (hc : Continuous V.gal) :
    LinearHybridDiophantineType (matrixField qbar V.P) := by
  rw [← matrixField_inv]
  exact (h.measure V hv hc).type_adjoin
end OAI.NumberTheory.Transcendence.LoopD
namespace OAI.NumberTheory.Transcendence.MixedTate
theorem CurveType.assemblyStep [Arith.HybridTransfer]
    (h : LoopD.DAmp) (hw : CurveDriveSpec) : CurveType := by
  intro α _ x hx
  obtain ⟨_, _, _, _, _, V, hv, hc, mem⟩ := hw α x hx
  exact h.matrixField V hv hc α x mem
end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Polynomial
section Normed
variable {K : Type*} [NormedField K] {P : K[X]} {x : K}
lemma norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, ‖P.coeff i‖ ≤ a * ‖P.leadingCoeff‖) :
    ‖x‖ ≤ 2 * a := by
  have hl : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  have hc : ‖x‖ < (P.cauchyBound : ℝ) := hx.norm_lt_cauchyBound hp
  refine hc.le.trans ?_
  rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, two_mul]
  refine add_le_add ((div_le_iff₀ hl).mpr ?_) ha
  have hnn := mul_nonneg (zero_le_one.trans ha) hl.le
  exact (NNReal.coe_le_coe (r₂ := ⟨_, hnn⟩)).mpr
    (Finset.sup_le (fun i _ ↦ h i))
private lemma log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    log ‖x‖ ≤ 2 * a + log 2 := by
  rw [log_le_iff_le_exp (norm_pos_iff.mpr hx0), add_comm, exp_add, exp_log (by norm_num)]
  refine norm_root_le hp hx fun i ↦ ?_
  have hl := leadingCoeff_ne_zero.mpr hp
  rw [← exp_log (norm_pos_iff.mpr hl), ← exp_add]
  by_cases hi : P.coeff i = 0
  · simp [hi, (exp_pos _).le]
  · rw [← log_le_iff_le_exp (norm_pos_iff.mpr hi)]
    refine (abs_le.mp (h i hi)).2.trans ?_
    have h' : -a ≤ log ‖P.leadingCoeff‖ := (abs_le.mp (h _ hl)).1
    linarith
lemma abs_log_norm_root_le (hp : P ≠ 0) (hx : P.IsRoot x) (hx0 : x ≠ 0) {a : ℝ}
    (h : ∀ i, P.coeff i ≠ 0 → |log ‖P.coeff i‖| ≤ a) :
    |log ‖x‖| ≤ 2 * a + log 2 := by
  refine abs_le.mpr ⟨?_, log_norm_root_le hp hx hx0 h⟩
  rw [neg_le, ← log_inv, ← norm_inv]
  refine log_norm_root_le (mt reverse_eq_zero.mp hp) ?_ (inv_ne_zero hx0) ?_
  · let := invertibleOfNonzero hx0
    rw [← invOf_eq_inv]
    exact (eval₂_reverse_eq_zero_iff (RingHom.id K) x P).mpr hx
  · simp_rw [coeff_reverse]
    exact fun i ↦ h _
end Normed
variable {K ι : Type*} [Field K] {P : K[X]}
lemma abv_root_le (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) {a : ℝ}
    (h : ∀ i, v (P.coeff i) ≤ a * v P.leadingCoeff) :
    v x ≤ a := by
  have hl := v.pos (leadingCoeff_ne_zero.mpr hp)
  have ha : 1 ≤ a := (mul_le_mul_iff_left₀ hl).mp (by
    rw [one_mul]; exact h P.natDegree)
  by_contra! hxgt
  have hxone := ha.trans hxgt.le
  have hxpos := zero_lt_one.trans_le hxone
  have he : v (P.eval x) = v (P.leadingCoeff * x ^ P.natDegree) := by
    rw [eval_eq_sum_range]
    refine hv.apply_sum_eq_of_lt (fun a => (v.map_neg a).symm)
      (k := P.natDegree) (by simp) ?_
    intro i hi hne
    simp only [map_mul, map_pow]
    calc
      _ < (v x * v P.leadingCoeff) * v x ^ i :=
        (mul_lt_mul_iff_left₀ (pow_pos hxpos _)).mpr
          ((h i).trans_lt ((mul_lt_mul_iff_left₀ hl).mpr hxgt))
      _ = v P.leadingCoeff * v x ^ (i + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hxone (by rw [Finset.mem_range] at hi; omega)) hl.le
  rw [show P.eval x = 0 from hx, map_zero, map_mul, map_pow] at he
  exact (mul_pos hl (pow_pos hxpos _)).ne he
lemma Emb.abv_root_le (v : Emb K) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x)
    {a : ℝ} (h : ∀ i, v.abv (P.coeff i) ≤ exp a * v.abv P.leadingCoeff) :
    v.abv x ≤ exp (v.arch (log 2) + a) := by
  unfold Emb.arch
  split
  · rw [exp_add, exp_log (by norm_num), ← v.norm_hom]
    refine norm_root_le (P := P.map v.hom) (by simpa using hp) hx.map (fun i ↦ ?_)
    rw [coeff_map, leadingCoeff_map]
    exact h i
  · rename_i hv
    rw [zero_add]
    exact Arith.abv_root_le _ (v.isNonarchimedean hv) hp hx h
variable [CharZero K]
section Height
open Emb
variable [Algebra.IsAlgebraic ℚ K]
lemma affineHeight_roots_le (hp : P ≠ 0) {x : ι → K} (hx : ∀ i, P.IsRoot (x i)) :
    affineHeight x ≤ log 2 + projectiveHeight P.coeff := by
  have hl := leadingCoeff_ne_zero.mpr hp
  have h := finiteRange_map P.finite_range_coeff (· / P.leadingCoeff)
  rw [← affineHeight_ratios P.finite_range_coeff (i := P.natDegree) hl]
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add (budget_logsAff h)).aff
    (fun v i ↦ v.abv_root_le hp (hx i) (fun j ↦ ?_))
  rw [← div_le_iff₀ (v.abv.pos hl), ← map_div₀]
  exact v.abv_le_exp_logsAff h j
lemma height_root_le (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    height x ≤ log 2 + projectiveHeight P.coeff :=
  affineHeight_roots_le hp (fun _ ↦ hx)
end Height
open IntermediateField
private lemma via_field (E F : Type*) [Field E] [Field F] [CharZero E] [CharZero F]
    [Algebra E F] : Module.finrank ℚ E * Module.finrank E F = Module.finrank ℚ F :=
  Module.finrank_mul_finrank ℚ E F
lemma exists_numberField_root (E : IntermediateField ℚ K) [NumberField E]
    (h : ∀ i, P.coeff i ∈ E) (hp : P ≠ 0) {x : K} (hx : P.IsRoot x) :
    ∃ F : IntermediateField ℚ K, NumberField F ∧ E ≤ F ∧ x ∈ F ∧
      Module.finrank ℚ F ≤ Module.finrank ℚ E * P.natDegree := by
  obtain ⟨Q, rfl⟩ : ∃ Q : Polynomial E, Q.map (algebraMap E K) = P :=
    (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
      fun i ↦ ⟨⟨_, h i⟩, rfl⟩)
  have hQ : Q ≠ 0 := by simpa using hp
  have hx' : aeval x Q = 0 := by rw [aeval_def, ← eval_map]; exact hx
  have hxalg : IsAlgebraic E x := ⟨Q, hQ, hx'⟩
  let F := E⟮x⟯
  have : FiniteDimensional E F := adjoin.finiteDimensional hxalg.isIntegral
  have : NumberField F := NumberField.of_module_finite E F
  refine ⟨F.restrictScalars ℚ, this,
    fun y hy ↦ F.algebraMap_mem (⟨y, hy⟩ : E), mem_adjoin_simple_self E x, ?_⟩
  change Module.finrank ℚ F ≤ _
  refine (via_field E F).ge.trans ?_
  rw [natDegree_map,
    show Module.finrank E F = _ from adjoin.finrank hxalg.isIntegral]
  exact Nat.mul_le_mul_left _ (natDegree_le_of_dvd (minpoly.dvd _ _ hx') hQ)
lemma root_bounds (hp : P ≠ 0) (h : ∀ i, IsAlgebraic ℚ (P.coeff i))
    {x : K} (hx : P.IsRoot x) :
    IsAlgebraic ℚ x ∧
      (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree ∧
      height x ≤ log 2 + projectiveHeight P.coeff := by
  have hE := jointDegree_pos_iff.mp ((jointDegree_pos_iff_of_finite P.finite_range_coeff).mpr h)
  obtain ⟨F, _, hF, hxF, hd⟩ := exists_numberField_root _ (mem_jointField P.coeff) hp hx
  let y : F := ⟨x, hxF⟩
  have hy := (Algebra.IsAlgebraic.isAlgebraic y).algHom F.val
  refine ⟨hy, ?_, ?_⟩
  · rw [← jointDegree_const_of_isAlgebraic (ι := Unit) (show IsAlgebraic ℚ x from hy)]
    exact (jointDegree_le_of_mem F (fun _ ↦ hxF)).trans hd
  · obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial F, Q.map (algebraMap F K) = P :=
      (Polynomial.mem_lifts _).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
        fun i ↦ ⟨⟨_, hF (mem_jointField P.coeff i)⟩, rfl⟩)
    have he : Q.IsRoot y := by
      unfold Polynomial.IsRoot
      apply (algebraMap F K).injective
      rw [map_zero, ← eval_map_apply, hQ]
      exact hx
    have hc : P.coeff = fun i ↦ algebraMap F K (Q.coeff i) := by
      rw [← hQ]
      exact funext fun _ ↦ coeff_map ..
    have hQne : Q ≠ 0 := by
      rw [← hQ] at hp
      simpa using hp
    rw [show x = algebraMap F K y from rfl, height_map, hc, projectiveHeight_map]
    exact height_root_le hQne he
lemma minpoly_degree_root_le [Algebra.IsAlgebraic ℚ K] (hp : P ≠ 0)
    {x : K} (hx : P.IsRoot x) :
    (minpoly ℚ x).natDegree ≤ jointDegree P.coeff * P.natDegree :=
  (root_bounds hp (fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) hx).2.1
section
variable [Algebra.IsAlgebraic ℚ K]
open Emb
lemma affineHeight_coeff_one : affineHeight (1 : K[X]).coeff = 0 := by
  refine le_antisymm ((budget_arch (le_refl (0 : ℝ))).aff ?_) (affineHeight_nonneg _)
  rintro v (_|n) <;> simp [coeff_one]
lemma affineHeight_coeff_mul_X_sub_C_le (P : K[X]) (x : K) :
    affineHeight (P * (X - C x)).coeff ≤ log 2 + (affineHeight P.coeff + height x) := by
  have hp := P.finite_range_coeff
  have hx := Set.finite_range (fun _ : Unit ↦ x)
  refine ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hp).add (budget_logsAff hx))).aff fun v i ↦ ?_
  rw [mul_sub, coeff_sub, coeff_mul_C]
  refine v.abv_sub_le ?_ (v.abv_mul_le (v.abv_le_exp_logsAff hp i) (v.abv_le_exp_logsAff hx ()))
  cases i with
  | zero =>
    rw [coeff_mul_X_zero, map_zero]
    exact (exp_pos _).le
  | succ j =>
    rw [coeff_mul_X]
    exact (v.abv_le_exp_logsAff hp j).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (v.logsAff_nonneg hx)))
lemma affineHeight_coeff_prod_X_sub_C_le (s : Multiset K) :
    affineHeight ((s.map (fun x ↦ X - C x)).prod).coeff ≤
      s.card * log 2 + (s.map height).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [affineHeight_coeff_one]
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, mul_comm (X - C x)]
    exact (affineHeight_coeff_mul_X_sub_C_le _ x).trans (by linarith)
lemma affineHeight_coeff_le_of_splits (hs : P.Splits) (hm : P.Monic) :
    affineHeight P.coeff ≤ P.natDegree * log 2 + (P.roots.map height).sum := by
  rw [hs.natDegree_eq_card_roots]
  conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
  exact affineHeight_coeff_prod_X_sub_C_le _
end
lemma affineHeight_coeff_map {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (P : K[X]) :
    affineHeight (P.map f).coeff = affineHeight P.coeff := by
  rw [show (P.map f).coeff = fun i ↦ f (P.coeff i) from funext (fun _ ↦ coeff_map ..)]
  exact affineHeight_map ..
lemma affineHeight_minpoly_le [Normal ℚ K] (x : K) :
    affineHeight (minpoly ℚ x).coeff ≤
      (minpoly ℚ x).natDegree * (log 2 + height x) := by
  have hx := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral
  let P := (minpoly ℚ x).map (algebraMap ℚ K)
  have hs : P.Splits := Normal.splits' x
  have he : P.roots.map height = P.roots.map (fun _ ↦ height x) := by
    refine Multiset.map_congr rfl fun y hy ↦ ?_
    obtain ⟨g, hg⟩ := ((isConjRoot_iff_mem_minpoly_aroots hx).mpr hy).exists_algEquiv
    exact (height_map g y).symm.trans (congrArg height hg)
  rw [← affineHeight_coeff_map (algebraMap ℚ K), ← natDegree_map (algebraMap ℚ K)]
  refine (affineHeight_coeff_le_of_splits hs ((minpoly.monic hx).map _)).trans_eq ?_
  change _ = (P.natDegree : ℝ) * _
  rw [he, hs.natDegree_eq_card_roots, mul_add]
  simp
lemma finrank_iSup_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    (s : Finset ι) (f : ι → IntermediateField F L) :
    Module.finrank F ↥(⨆ i ∈ s, f i) ≤ ∏ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have he : ⨆ i ∈ (∅ : Finset ι), f i = ⊥ :=
      bot_unique (iSup₂_le fun i hi ↦ (Finset.notMem_empty i hi).elim)
    rw [he]
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.iSup_insert]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)
lemma jointDegree_le_prod_of_mem {κ : Type*} {x : κ → K} (s : Finset ι)
    (f : ι → IntermediateField ℚ K) (hf : ∀ i ∈ s, NumberField (f i))
    (h : ∀ j, x j ∈ ⨆ i ∈ s, f i) :
    jointDegree x ≤ ∏ i ∈ s, Module.finrank ℚ (f i) := by
  have : NumberField ↥(⨆ i ∈ s, f i) := by
    have : FiniteDimensional ℚ ↥(⨆ i ∈ s, f i) :=
      finiteDimensional_iSup_of_finset' (fun i hi ↦ by have := hf i hi; infer_instance)
    exact NumberField.of_module_finite ℚ _
  exact (jointDegree_le_of_mem _ h).trans (finrank_iSup_le _ _)
variable [Algebra.IsAlgebraic ℚ K]
lemma jointDegree_le_prod [Fintype ι] (x : ι → K) :
    jointDegree x ≤ ∏ i, (minpoly ℚ (x i)).natDegree := by
  simp_rw [← jointDegree_const (ι := Unit), jointDegree_eq]
  refine jointDegree_le_prod_of_mem _ _
    (fun _ _ ↦ numberField_jointField Set.finite_range_const) (fun j ↦ ?_)
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun _ : Unit ↦ x i))
    j (Finset.mem_univ j)) (mem_jointField _ ())
lemma jointDegree_sigma_le [Fintype ι] {J : ι → Type*} {x : (Σ i, J i) → K}
    (hx : (Set.range x).Finite) :
    jointDegree x ≤ ∏ i, jointDegree (fun j ↦ x ⟨i, j⟩) := by
  refine jointDegree_le_prod_of_mem _ (fun i ↦ jointField (fun j ↦ x ⟨i, j⟩))
    (fun i _ ↦ numberField_jointField (finiteRange_comp hx (Sigma.mk i))) ?_
  rintro ⟨i, j⟩
  exact (le_iSup₂ (f := fun i _ ↦ jointField (fun j ↦ x ⟨i, j⟩))
    i (Finset.mem_univ i)) (mem_jointField _ j)
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real NumberField
variable {ι : Type*}
private theorem logHeight_intCast {F : Type*} [Field F] [NumberField F]
    (x : ι → ℤ) (i : ι) (hi : x i = 1) :
    Height.logHeight (fun j => (x j : F)) =
      Module.finrank ℚ F * log (⨆ j, ‖x j‖) := by
  have hx : (fun j => (x j : F)) ≠ 0 := by intro h; simpa [hi] using congrFun h i
  have : Nonempty ι := ⟨i⟩
  have hna (v : FinitePlace F) : (⨆ j, v (x j : F)) = 1 := by
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    have hb (j : ι) : v (x j : F) ≤ 1 := hv.apply_intCast_le_one
    refine le_antisymm (ciSup_le hb) ?_
    have H : BddAbove (Set.range (fun j => v (x j : F))) :=
      ⟨1, by rintro _ ⟨j, rfl⟩; exact hb j⟩
    simpa [hi] using le_ciSup H i
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rw [finprod_eq_one_of_forall_eq_one hna, mul_one]
  simp only [InfinitePlace.map_intCast, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, Real.log_pow]
variable (K : Type*) [Field K] [CharZero K]
private lemma adjoin_intCast (x : ι → ℤ) :
    IntermediateField.adjoin ℚ (Set.range fun j => (x j : K)) = ⊥ := by
  rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact IntermediateField.intCast_mem _ _
theorem jointDegree_intCast (x : ι → ℤ) : jointDegree (fun j => (x j : K)) = 1 := by
  rw [jointDegree, adjoin_intCast, IntermediateField.finrank_bot]
theorem projectiveHeight_intCast_of_one {x : ι → ℤ} (hx : (Set.range x).Finite)
    (i : ι) (hi : x i = 1) :
    projectiveHeight (fun j => (x j : K)) = log (⨆ j, ‖x j‖) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun j => (x j : K))
  have fd : FiniteDimensional ℚ F := by unfold F; rw [adjoin_intCast]; infer_instance
  have : NumberField F := @NumberField.mk _ _ _ fd
  rw [projectiveHeight]
  have hx' : (Set.range fun j => (x j : K)).Finite := by
    simpa [← Set.range_comp] using! hx.image (Int.cast : ℤ → K)
  rw [dif_pos ⟨hx', this⟩, jointDegree_intCast]
  change Height.logHeight (fun j => (x j : F)) / _ = _
  have hf : Module.finrank ℚ F = 1 := jointDegree_intCast K x
  rw [logHeight_intCast x i hi, hf, Nat.cast_one, div_one, one_mul]
theorem affineHeight_intCast {x : ι → ℤ} (hx : (Set.range x).Finite) :
    affineHeight (fun i => (x i : K)) = log (max 1 (⨆ i, ‖x i‖)) := by
  let y (i : Option ι) := i.elim 1 x
  have hy : (Set.range y).Finite :=
    (hx.insert 1).subset (by rintro _ ⟨(_|i), rfl⟩; exact .inl rfl; exact .inr ⟨_, rfl⟩)
  rw [affineHeight, show (fun i : Option ι => i.elim 1 (fun j => (x j : K))) =
    (fun i => (y i : K)) by ext (_|i) <;> simp [y]]
  rw [projectiveHeight_intCast_of_one K hy none rfl]
  congr 1
  have hx' : BddAbove (Set.range fun i => ‖x i‖) := by
    simpa only [← Set.range_comp] using! (hx.image norm).bddAbove
  have hy' : BddAbove (Set.range fun i => ‖y i‖) := by
    simpa only [← Set.range_comp] using! (hy.image norm).bddAbove
  have h1 : (1 : ℝ) ≤ ⨆ i, ‖y i‖ := by simpa [y] using le_ciSup hy' none
  refine le_antisymm (ciSup_le ?_)
    (max_le h1 (Real.iSup_le (fun i => le_ciSup hy' (some i)) (zero_le_one.trans h1)))
  rintro (_|i)
  · simp [y]
  exact (le_ciSup hx' i).trans (le_max_right ..)
theorem affineHeight_intCast_le {x : ι → ℤ} {H : ℝ} (hH : 0 ≤ H)
    (hx : ∀ i, ‖x i‖ ≤ exp H) : affineHeight (fun i => (x i : K)) ≤ H := by
  have hf : (Set.range x).Finite :=
    (isCompact_closedBall (0 : ℤ) (exp H)).finite_of_discrete.subset (by
      rintro _ ⟨i, rfl⟩; simpa using hx i)
  rw [affineHeight_intCast K hf, Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hH) (Real.iSup_le hx (exp_pos _).le)
theorem height_intCast (x : ℤ) :
    height (x : K) = log (max 1 ‖x‖) := by
  simpa [height] using affineHeight_intCast K (Set.finite_range (fun _ : Unit => x))
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring ===
section
section
noncomputable section
namespace MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]
public def coeffsSubring (σ : Type*) (s : Subring R) : Subring (MvPolynomial σ R) where
  carrier := {p | ∀ d, coeff d p ∈ s}
  zero_mem' d := by simp
  add_mem' hp hq d := by rw [coeff_add_apply]; exact s.add_mem (hp _) (hq _)
  neg_mem' hp d := by rw [coeff_neg_apply]; exact s.neg_mem (hp _)
  one_mem' d := by
    classical
    rw [coeff_one_apply]
    split <;> simp
  mul_mem' hp hq d := by
    classical
    rw [coeff_mul_apply]
    exact s.sum_mem fun _ _ => s.mul_mem (hp _) (hq _)
variable {σ τ : Type*} {s : Subring R} {t : Subring S} {p : MvPolynomial σ R}
lemma mem_coeffsSubring : p ∈ coeffsSubring σ s ↔ ∀ d, coeff d p ∈ s := Iff.rfl
@[simp]
lemma monomial_mem_coeffsSubring {d : σ →₀ ℕ} {a : R} :
    monomial d a ∈ coeffsSubring σ s ↔ a ∈ s := by
  classical
  rw [mem_coeffsSubring]
  constructor
  · intro h; simpa using h d
  · intro h e
    rw [coeff_monomial_apply]
    split <;> simp [h]
@[simp]
lemma C_mem_coeffsSubring {a : R} : C a ∈ coeffsSubring σ s ↔ a ∈ s :=
  monomial_mem_coeffsSubring (d := 0)
@[simp]
lemma X_mem_coeffsSubring (i : σ) : X i ∈ coeffsSubring σ s :=
  monomial_mem_coeffsSubring.mpr s.one_mem
lemma mem_coeffsSubring_iff_coeffs_subset :
    p ∈ coeffsSubring σ s ↔ (p.coeffs : Set R) ⊆ s :=
  mem_coeffsIn_iff_coeffs_subset (M := s.toAddSubgroup.toIntSubmodule)
lemma range_map_eq_coeffsSubring (φ : R →+* S) : (map (σ := σ) φ).range = coeffsSubring σ φ.range := by
  ext q
  rw [mem_coeffsSubring_iff_coeffs_subset]
  exact mem_range_map_iff_coeffs_subset
lemma range_map_subtype (s : Subring R) :
    (map (σ := σ) s.subtype).range = coeffsSubring σ s := by
  rw [range_map_eq_coeffsSubring, Subring.range_subtype]
lemma coeffsSubring_bot :
    coeffsSubring σ (⊥ : Subring R) = (map (Int.castRingHom R)).range :=
  (range_map_eq_coeffsSubring (Int.castRingHom R)).symm
lemma map_mem_coeffsSubring {φ : R →+* S} (hp : p ∈ coeffsSubring σ s)
    (hφ : ∀ a ∈ s, φ a ∈ t) : map φ p ∈ coeffsSubring σ t := by
  intro d
  rw [coeff_map_apply]
  exact hφ _ (hp d)
lemma eval₂Hom_mem_of_coeffsSubring {φ : R →+* S} {x : σ → S}
    (hp : p ∈ coeffsSubring σ s) (hφ : ∀ a ∈ s, φ a ∈ t) (hx : ∀ i, x i ∈ t) :
    eval₂Hom φ x p ∈ t := by
  change eval₂ φ x p ∈ t
  rw [← eval_map]
  exact eval_mem (fun d _ => map_mem_coeffsSubring hp hφ d) hx
lemma bind₁_mem_coeffsSubring {x : σ → MvPolynomial τ R}
    (hp : p ∈ coeffsSubring σ s) (hx : ∀ i, x i ∈ coeffsSubring τ s) :
    bind₁ x p ∈ coeffsSubring τ s :=
  eval₂Hom_mem_of_coeffsSubring (φ := C) hp (fun _ => C_mem_coeffsSubring.mpr) hx
end MvPolynomial
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial Real
variable {ι κ τ : Type*}
lemma finiteRange_mvCoeff {R : Type*} [CommSemiring R] (f : MvPolynomial ι R) :
    (Set.range f.coeff).Finite :=
  (AddMonoidAlgebra.coeff f).finite_range
lemma totalDegree_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : R →+* S} (hσ : Function.Injective σ) (f : MvPolynomial ι R) :
    (map σ f).totalDegree = f.totalDegree := by
  rw [totalDegree, totalDegree, support_map_of_injective _ hσ]
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
public structure MvSize (d e h : ℝ) (f : MvPolynomial ι K) : Prop where
  deg : f.totalDegree ≤ d
  extDeg : jointDegree f.coeff ≤ e
  height : affineHeight f.coeff ≤ h
lemma mvSize_iff {d e h : ℝ} {f : MvPolynomial ι K} :
    MvSize d e h f ↔ f.totalDegree ≤ d ∧ jointDegree f.coeff ≤ e ∧ affineHeight f.coeff ≤ h :=
  ⟨fun h => ⟨h.deg, h.extDeg, h.height⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
lemma MvSize.mono {d e h d' e' h' : ℝ} {f : MvPolynomial ι K}
    (hf : MvSize d e h f) (hd : d ≤ d') (he : e ≤ e') (hh : h ≤ h') :
    MvSize d' e' h' f :=
  ⟨hf.deg.trans hd, hf.extDeg.trans he, hf.height.trans hh⟩
variable [Algebra.IsAlgebraic ℚ K]
lemma affineHeight_le_allow_zero {x : κ → K} {y : ι → K} (hx : (Set.range x).Finite)
    (h : ∀ i, y i ∈ insert 0 (Set.range x)) :
    affineHeight y ≤ affineHeight x := by
  refine (Emb.budget_logsAff hx).aff ?_
  intro v i
  rcases h i with h | ⟨j, h⟩
  · rw [h, map_zero]; exact (exp_pos _).le
  · rw [← h]
    exact v.abv_le_exp_logsAff hx j
lemma jointDegree_le_allow_zero {x : κ → K} {y : ι → K} (hx : (Set.range x).Finite)
    (h : ∀ i, y i ∈ insert 0 (Set.range x)) :
    jointDegree y ≤ jointDegree x := by
  refine jointDegree_mono hx fun i ↦ ?_
  rcases h i with h | ⟨j, h⟩
  · rw [h]
    exact zero_mem _
  · rw [← h]
    exact mem_jointField x j
namespace MvSize
variable {d e h : ℝ} {f : MvPolynomial ι K}
lemma select (hf : MvSize d e h f) {g : MvPolynomial κ K}
    (hd : g.totalDegree ≤ d) (hs : ∀ i, coeff i g ∈ insert 0 (Set.range f.coeff)) :
    MvSize d e h g :=
  ⟨hd, (Nat.cast_le.mpr (jointDegree_le_allow_zero (finiteRange_mvCoeff f) hs)).trans hf.extDeg,
    (affineHeight_le_allow_zero (finiteRange_mvCoeff f) hs).trans hf.height⟩
lemma rename (hf : MvSize d e h f) {s : ι → κ} (hs : Function.Injective s) :
    MvSize d e h (rename s f) := by
  refine hf.select ((Nat.cast_le.mpr (totalDegree_rename_le s f)).trans hf.deg) ?_
  intro i
  by_cases hi : i ∈ Set.range (Finsupp.mapDomain s)
  · obtain ⟨j, rfl⟩ := hi
    exact .inr ⟨_, (coeff_rename_mapDomain _ hs ..).symm⟩
  · exact .inl (coeff_rename_eq_zero s f i (fun j h ↦ (hi ⟨j, h⟩).elim))
lemma optionCoeff {f : MvPolynomial (Option ι) K} (hf : MvSize d e h f) (j : ℕ) :
    MvSize d e h ((optionEquivLeft K ι f).coeff j) :=
  hf.select ((Nat.cast_le.mpr (totalDegree_coeff_optionEquivLeft_le ..)).trans hf.deg)
    (fun _ ↦ .inr ⟨_, (optionEquivLeft_coeff_coeff ..).symm⟩)
lemma var (i : ι) : MvSize 1 1 0 (X i : MvPolynomial ι K) := by
  classical
  let y : Unit → K := 1
  have h (j : ι →₀ ℕ) : coeff j (X i : MvPolynomial ι K) ∈ insert 0 (Set.range y) := by
    rw [coeff_X]
    split
    · exact .inr ⟨(), rfl⟩
    · exact .inl rfl
  exact ⟨by simp, (Nat.cast_le.mpr (jointDegree_le_allow_zero (Set.finite_range y) h)).trans
    (by simp [y]),
    (affineHeight_le_allow_zero (Set.finite_range y) h).trans (by simp [y])⟩
end MvSize
lemma jointDegree_sub_le {x y : ι → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    jointDegree (fun i ↦ x i - y i) ≤ jointDegree x * jointDegree y := by
  refine le_trans (jointDegree_mono (finiteRange_sumElim hx hy) ?_) (jointDegree_sumElim_le ..)
  intro i
  exact sub_mem (mem_jointField (Sum.elim x y) (.inl i)) (mem_jointField (Sum.elim x y) (.inr i))
lemma MvSize.sub {d e e' h h' : ℝ} {f g : MvPolynomial ι K}
    (hf : MvSize d e h f) (hg : MvSize d e' h' g) :
    MvSize d (e * e') (log 2 + (h + h')) (f - g) := by
  have p := finiteRange_mvCoeff f
  have q := finiteRange_mvCoeff g
  have he : 0 ≤ e := (Nat.cast_nonneg _).trans hf.extDeg
  constructor
  · refine (Nat.cast_le.mpr (totalDegree_sub ..)).trans ?_
    rw [Nat.cast_max]
    exact max_le hf.deg hg.deg
  · change (jointDegree (fun i => AddMonoidAlgebra.coeff (f - g) i) : ℝ) ≤ _
    simp_rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    refine (Nat.cast_le.mpr (jointDegree_sub_le p q)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hf.extDeg hg.extDeg (Nat.cast_nonneg _) he
  · change affineHeight (fun i => AddMonoidAlgebra.coeff (f - g) i) ≤ _
    simp_rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    exact (affineHeight_sub_le p q).trans (add_le_add le_rfl (add_le_add hf.height hg.height))
omit [Algebra.IsAlgebraic ℚ K] in
lemma mvSize_map_iff {d e h : ℝ} {f : MvPolynomial ι K}
    (σ : K →+* L) : MvSize d e h (map σ f) ↔ MvSize d e h f := by
  have h : (fun x => (map σ f).coeff x) = σ ∘ fun x => f.coeff x := funext (coeff_map σ f)
  simp_rw [mvSize_iff, totalDegree_map_of_injective σ.injective, h, Function.comp_def,
    jointDegree_map, affineHeight_map]
lemma card_support_exp [Finite ι] {R : Type*} [CommSemiring R] {d : ℝ} {f : MvPolynomial ι R}
    (hd : f.totalDegree ≤ d) :
    f.support.card ≤ exp (Nat.card ι * d) := by
  cases nonempty_fintype ι
  rw [exp_nat_mul, Nat.card_eq_fintype_card]
  refine (Nat.cast_le.mpr f.card_support_le).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity)
    ((add_le_add hd le_rfl).trans (add_one_le_exp d)) _
lemma cast_totalDegree_prod_le {R : Type*} [CommSemiring R] {d : ℝ}
    {s : Finset κ} {f : κ → MvPolynomial ι R} (hd : ∀ j ∈ s, (f j).totalDegree ≤ d) :
    (∏ j ∈ s, f j).totalDegree ≤ s.card * d := by
  refine (Nat.cast_le.mpr (totalDegree_finsetProd ..)).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ hd
namespace Emb
omit [CharZero K] [Algebra.IsAlgebraic ℚ K]
lemma abv_mvCoeff_mul_le (v : Emb K) {f g : MvPolynomial ι K} {c a b : ℝ}
    (hc : f.support.card ≤ exp c)
    (hf : ∀ i, v.abv (coeff i f) ≤ exp a)
    (hg : ∀ i, v.abv (coeff i g) ≤ exp b)
    (i : ι →₀ ℕ) :
    v.abv (coeff i (f * g)) ≤ exp (v.arch c + (a + b)) := by
  classical
  rw [f.as_sum, Finset.sum_mul, coeff_sum_apply]
  refine v.abv_sum_le_of_card hc fun j _ ↦ ?_
  change v.abv (coeff i (monomial j (f.coeff j) * g)) ≤ _
  rw [coeff_monomial_mul']
  split
  · exact v.abv_mul_le (hf _) (hg _)
  · rw [map_zero]
    exact (exp_pos _).le
lemma abv_mvCoeff_prod_le (v : Emb K) {s : Finset κ} {f : κ → MvPolynomial ι K}
    {c a : κ → ℝ}
    (hc : ∀ j ∈ s, (f j).support.card ≤ exp (c j))
    (hf : ∀ j ∈ s, ∀ i, v.abv (coeff i (f j)) ≤ exp (a j))
    (i : ι →₀ ℕ) :
    v.abv (coeff i (∏ j ∈ s, f j)) ≤ exp (∑ j ∈ s, (v.arch (c j) + a j)) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, exp_zero, coeff_one_apply]
    split <;> simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, add_assoc]
    rw [Finset.forall_mem_insert] at hc hf
    exact v.abv_mvCoeff_mul_le hc.1 hf.1 (ih hc.2 hf.2) i
end Emb
lemma affineHeight_mvCoeff_prod_le {s : Finset κ} {f : κ → MvPolynomial ι K}
    {c : κ → ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j)
    (hs : ∀ j ∈ s, (f j).support.card ≤ exp (c j)) :
    affineHeight (∏ j ∈ s, f j).coeff ≤ ∑ j ∈ s, (c j + affineHeight (f j).coeff) :=
  (Emb.Budget.sum fun j hj ↦
    (Emb.budget_arch (hc j hj)).add (Emb.budget_logsAff (finiteRange_mvCoeff (f j)))).aff
      fun v ↦ v.abv_mvCoeff_prod_le hs
        (fun j _ ↦ v.abv_le_exp_logsAff (finiteRange_mvCoeff (f j)))
lemma affineHeight_mvCoeff_prod_le' [Finite ι] {s : Finset κ} {f : κ → MvPolynomial ι K}
    {d h : ℝ} (hd : ∀ j ∈ s, (f j).totalDegree ≤ d)
    (hh : ∀ j ∈ s, affineHeight (f j).coeff ≤ h) :
    affineHeight (∏ j ∈ s, f j).coeff ≤ s.card * (Nat.card ι * d + h) := by
  refine (affineHeight_mvCoeff_prod_le (fun j hj ↦ mul_nonneg (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (hd j hj))) (fun j hj ↦ card_support_exp (hd j hj))).trans ?_
  conv_rhs => rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ (fun j hj ↦ add_le_add le_rfl (hh j hj))
section
variable [Fintype κ] [DecidableEq κ]
lemma cast_totalDegree_det_le {R : Type*} [CommRing R]
    {A : Matrix κ κ (MvPolynomial ι R)} {d : ℝ} (hd : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card κ * d := by
  rw [Matrix.det_apply]
  refine (Nat.cast_le.mpr (totalDegree_finsetSum ..)).trans ?_
  obtain ⟨σ, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun σ : Equiv.Perm κ ↦ totalDegree (σ.sign • ∏ i, A (σ i) i))
  rw [he]
  have hb := cast_totalDegree_prod_le (s := Finset.univ) (fun i _ ↦ hd (σ i) i)
  rcases Int.units_eq_one_or σ.sign with h | h <;> simpa [h] using hb
omit [CharZero K] [Algebra.IsAlgebraic ℚ K] in
lemma Emb.abv_mvCoeff_det_le (v : Emb K) {A : Matrix κ κ (MvPolynomial ι K)} {c a : ℝ}
    (hc : ∀ i j, (A i j).support.card ≤ exp c)
    (ha : ∀ i j m, v.abv (coeff m (A i j)) ≤ exp a)
    (m : ι →₀ ℕ) :
    v.abv (coeff m A.det) ≤ exp
      (v.arch ((Fintype.card κ : ℝ) ^ 2) + Fintype.card κ * (v.arch c + a)) := by
  have hb : Fintype.card (Equiv.Perm κ) ≤ exp ((Fintype.card κ : ℝ)^2) := by
    rw [Fintype.card_perm, sq, exp_nat_mul]
    refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) _
  rw [Matrix.det_apply, coeff_sum_apply]
  refine v.abv_sum_le_of_card (by simpa using hb) fun σ _ ↦ ?_
  have hp := v.abv_mvCoeff_prod_le (s := Finset.univ)
    (fun j _ ↦ hc (σ j) j) (fun j _ ↦ ha (σ j) j) m
  rcases Int.units_eq_one_or σ.sign with h | h <;> simpa [h, v.abv.map_neg, mul_add] using hp
lemma mvSize_det [Finite ι] {A : Matrix κ κ (MvPolynomial ι K)} {x : τ → K}
    (hx : (Set.range x).Finite) {d : ℝ} (hd : 0 ≤ d)
    (hdA : ∀ i j, (A i j).totalDegree ≤ d)
    (hxA : ∀ i j m, coeff m (A i j) ∈ insert 0 (Set.range x)) :
    MvSize (Fintype.card κ * d) (jointDegree x)
      ((Fintype.card κ : ℝ)^2 + Fintype.card κ * (Nat.card ι * d + affineHeight x)) A.det := by
  refine ⟨cast_totalDegree_det_le hdA, Nat.cast_le.mpr (jointDegree_mono hx ?_), ?_⟩
  · let S := coeffsSubring ι (jointField x).toSubalgebra.toSubring
    change A.det ∈ S
    rw [Matrix.det_apply']
    refine S.sum_mem fun σ _ ↦ S.mul_mem (intCast_mem S _) (S.prod_mem ?_)
    intro j _ m
    rcases hxA (σ j) j m with h | ⟨k, h⟩
    · rw [h]; exact zero_mem _
    · rw [← h]; exact mem_jointField x k
  · refine ((Emb.budget_arch (sq_nonneg (Fintype.card κ : ℝ))).add
      (((Emb.budget_arch (mul_nonneg (Nat.cast_nonneg _) hd)).add
        (Emb.budget_logsAff hx)).mul (Nat.cast_nonneg _))).aff ?_
    intro v
    refine v.abv_mvCoeff_det_le (fun i j ↦ card_support_exp (hdA i j)) fun i j m ↦ ?_
    rcases hxA i j m with h | ⟨k, h⟩
    · rw [h, map_zero]; exact (exp_pos _).le
    · rw [← h]; exact v.abv_le_exp_logsAff hx k
end
lemma mvSize_individual [Finite ι] {d e N : ℕ} {b : ℝ}
    {f : MvPolynomial ι K}
    (hN : (d + 1) ^ Nat.card ι ≤ N)
    (hd : f.totalDegree ≤ d)
    (hb : ∀ i, (minpoly ℚ (coeff i f)).natDegree ≤ e ∧ height (coeff i f) ≤ b) :
    MvSize d (((e^N : ℕ) : ℝ)) (N * b) f := by
  classical
  have he : 1 ≤ e := le_trans (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)) (hb 0).1
  have hb' : 0 ≤ b := (height_nonneg _).trans (hb 0).2
  let x : f.support → K := fun i ↦ coeff i f
  have hx (i) : coeff i f ∈ insert 0 (Set.range x) := by
    by_cases hi : coeff i f = 0
    · exact .inl hi
    · exact .inr ⟨⟨i, mem_support_iff.mpr hi⟩, rfl⟩
  have hcard : Fintype.card f.support ≤ N := by
    cases nonempty_fintype ι
    refine le_trans ?_ hN
    rw [Fintype.card_coe, Nat.card_eq_fintype_card]
    exact f.card_support_le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hd) _)
  refine ⟨Nat.cast_le.mpr hd, Nat.cast_le.mpr ?_, ?_⟩
  · refine (jointDegree_le_allow_zero (Set.finite_range x) hx).trans
      ((jointDegree_le_prod x).trans ?_)
    refine le_trans ?_ (Nat.pow_le_pow_right he hcard)
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ (hb i).1)
  · refine (affineHeight_le_allow_zero (Set.finite_range x) hx).trans
      ((affineHeight_le_sum x).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hb')
    rw [← Finset.card_univ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun i _ ↦ (hb i).2)
section
variable [Finite ι]
lemma norm_aeval_le {R S : Type*} [SeminormedCommRing R] [SeminormedCommRing S] [Algebra R S]
    (h : ∀ a, ‖algebraMap R S a‖ ≤ ‖a‖) (x : ι → S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d b : ℝ} {f : MvPolynomial ι R},
      f.totalDegree ≤ d → (∀ i, ‖coeff i f‖ ≤ exp b) →
        ‖aeval x f‖ ≤ exp (A * d + b) := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i ↦ ‖x i‖)).bddAbove
  let c := max B 0
  have hc : 0 ≤ c := le_max_right ..
  have hx (i) : ‖x i‖ ≤ exp c :=
    (hB (Set.mem_range_self i)).trans ((le_max_left ..).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp c)))
  refine ⟨Nat.card ι + c, by positivity, fun {d b f} hd hf ↦ ?_⟩
  refine (norm_eval₂Hom_le_pow h (one_le_exp hc) hx f).trans ?_
  rw [add_mul, add_right_comm (_ * d) _ b, exp_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · rw [norm_eq_sum, exp_add]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ ↦ hf i)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_support_exp hd) (exp_pos _).le
  · rw [← exp_nat_mul, mul_comm c, exp_le_exp]
    exact mul_le_mul_of_nonneg_right hd hc
lemma norm_aeval_int_le {S : Type*} [NormedField S] (x : ι → S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d b : ℝ} {f : MvPolynomial ι ℤ},
      f.totalDegree ≤ d → (∀ i, ‖coeff i f‖ ≤ exp b) →
        ‖aeval x f‖ ≤ exp (A * d + b) :=
  norm_aeval_le (fun a ↦ by simpa using norm_zsmul_le a (1 : S)) x
lemma norm_aeval_qbar_le (x : ι → ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {d e h : ℝ} {f : MvPolynomial ι qbar},
      MvSize d e h f → ‖aeval x f‖ ≤ exp (A * d + e * h) := by
  obtain ⟨A, hA, hb⟩ := norm_aeval_le (R := qbar) (S := ℂ) (fun _ ↦ le_rfl) x
  refine ⟨A, hA, fun {d e h f} hf ↦ hb hf.deg fun i ↦ ?_⟩
  refine le_trans (Emb.abv_le_affineHeight ⟨none, algebraMap qbar ℂ⟩
    (finiteRange_mvCoeff f) i) ?_
  exact exp_le_exp.mpr (mul_le_mul hf.extDeg hf.height (affineHeight_nonneg _)
    ((Nat.cast_nonneg _).trans hf.extDeg))
end
public structure IntMvSize (d h : ℝ) (f : MvPolynomial ι ℤ) : Prop where
  deg : f.totalDegree ≤ d
  coeff (i) : ‖MvPolynomial.coeff i f‖ ≤ exp h
namespace IntMvSize
lemma mono {d h d' h' : ℝ} {f : MvPolynomial ι ℤ}
    (hf : IntMvSize d h f) (hd : d ≤ d') (hh : h ≤ h') : IntMvSize d' h' f :=
  ⟨hf.deg.trans hd, fun i ↦ (hf.coeff i).trans (exp_le_exp.mpr hh)⟩
lemma optionCoeff {d h : ℝ} {f : MvPolynomial (Option ι) ℤ}
    (hf : IntMvSize d h f) (j : ℕ) :
    IntMvSize d h ((optionEquivLeft ℤ ι f).coeff j) := by
  refine ⟨(Nat.cast_le.mpr (totalDegree_coeff_optionEquivLeft_le ..)).trans hf.deg, fun i ↦ ?_⟩
  change ‖MvPolynomial.coeff i ((optionEquivLeft ℤ ι f).coeff j)‖ ≤ _
  rw [optionEquivLeft_coeff_coeff]
  exact hf.coeff _
lemma mvSize (K : Type*) [Field K] [CharZero K] {d h : ℝ} {f : MvPolynomial ι ℤ}
    (hf : IntMvSize d h f) (hh : 0 ≤ h) :
    MvSize d 1 h (map (Int.castRingHom K) f) := by
  constructor
  · rw [totalDegree_map_of_injective (σ := Int.castRingHom K) Int.cast_injective]
    exact hf.deg
  · simp_rw [coeff_map, Int.coe_castRingHom, jointDegree_intCast]
    exact (Nat.cast_one).le
  · simp_rw [coeff_map]
    exact affineHeight_intCast_le K hh hf.coeff
end IntMvSize
lemma intMvSize_clear {f : MvPolynomial ι ℚ} {d h : ℝ}
    (hd : f.totalDegree ≤ d) (hh : affineHeight f.coeff ≤ h) :
    ∃ D : ℕ, 0 < D ∧ D ≤ exp h ∧
      ∃ g : MvPolynomial ι ℤ, IntMvSize d h g ∧ map (Int.castRingHom ℚ) g = C (D : ℚ) * f := by
  have hf := finiteRange_mvCoeff f
  rw [affineHeight_eq hf, Module.finrank_self, Nat.cast_one, div_one] at hh
  obtain ⟨D, hD, hb, hi⟩ := Place.exists_denominator' (finiteRange_option hf 1)
    (fun v ↦ v.one_le_abvMax_elim hf)
  let w : NumberField.InfinitePlace ℚ := Classical.ofNonempty
  have hb' := (hb w).trans (exp_le_exp.mpr hh)
  have hm : C (D : ℚ) * f ∈ (map (Int.castRingHom ℚ)).range := by
    rw [range_map_eq_coeffsSubring]
    intro i
    rw [coeff_C_mul_apply]
    exact IsIntegrallyClosed.isIntegral_iff.mp (hi (some i))
  obtain ⟨g, hg⟩ := hm
  refine ⟨D, hD, (le_mul_of_one_le_right (Nat.cast_nonneg _)
      ((Place.inf w).one_le_abvMax_elim hf)).trans hb', g, ⟨?_, fun i ↦ ?_⟩, hg⟩
  · rw [← totalDegree_map_of_injective (σ := Int.castRingHom ℚ) Int.cast_injective g, hg]
    refine (Nat.cast_le.mpr (totalDegree_mul ..)).trans ?_
    rwa [totalDegree_C, zero_add]
  · have he : ((coeff i g : ℤ) : ℚ) = D * coeff i f := by
      change Int.castRingHom ℚ (coeff i g) = _
      rw [← coeff_map_apply, hg, coeff_C_mul_apply]
    rw [← w.map_intCast, he, map_mul, w.map_natCast]
    have hb'' := (Place.inf w).le_abvMax (finiteRange_option hf 1) (some i)
    rw [Place.abv_inf] at hb''
    exact (mul_le_mul_of_nonneg_left hb'' (Nat.cast_nonneg _)).trans hb'
end OAI.NumberTheory.Transcendence.Arith
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Orbit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open IntermediateField
variable {K ι : Type*} [Field K] [CharZero K] {x : ι → K}
public def conjugateTuples (x : ι → K) : Set (ι → K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))
public def conjugateRanges (x : ι → K) : Set (Set K) :=
  Set.range (fun g : Gal(K/ℚ) ↦ Set.range (fun i ↦ g (x i)))
lemma conjugateRanges_eq (x : ι → K) :
    conjugateRanges x = Set.range '' conjugateTuples x :=
  Set.range_comp Set.range (fun g : Gal(K/ℚ) ↦ fun i ↦ g (x i))
public def allConjugates (x : ι → K) (p : Gal(K/ℚ) × ι) : K :=
  p.1 (x p.2)
lemma range_allConjugates (x : ι → K) :
    Set.range (allConjugates x) = ⋃₀ conjugateRanges x := by
  ext
  constructor
  · rintro ⟨⟨g, i⟩, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, i, rfl⟩
  · rintro ⟨_, ⟨g, rfl⟩, i, rfl⟩
    exact ⟨(g, i), rfl⟩
lemma mem_fixingSubgroup_jointField (x : ι → K) (g : Gal(K/ℚ)) :
    g ∈ (jointField x).fixingSubgroup ↔ ∀ i, g (x i) = x i := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h i ↦ h _ (mem_jointField x i), fun h y hy ↦ ?_⟩
  have he : g.toAlgHom.comp (jointField x).val = (jointField x).val := by
    apply adjoin_algHom_ext
    rintro _ ⟨i, rfl⟩
    exact h i
  exact DFunLike.congr_fun he ⟨y, hy⟩
lemma fixingSubgroup_jointField (x : ι → K) :
    (jointField x).fixingSubgroup = MulAction.stabilizer Gal(K/ℚ) x := by
  ext
  rw [mem_fixingSubgroup_jointField, MulAction.mem_stabilizer_iff, funext_iff]
  rfl
open scoped Pointwise in
lemma ncard_conjugateRanges_le (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) ∈ Set.range x) :
    (conjugateRanges x).ncard ≤ H.index := by
  have horb : conjugateRanges x = MulAction.orbit Gal(K/ℚ) (Set.range x) := by
    apply congrArg Set.range
    exact funext fun g ↦ Set.range_comp g x
  rw [horb, ← MulAction.index_stabilizer]
  apply Subgroup.index_antitone
  intro g hg
  rw [MulAction.mem_stabilizer_iff]
  show (g : Gal(K/ℚ)) '' Set.range x = _
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact h g hg i
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, h _ (H.inv_mem hg) i, g.apply_symm_apply _⟩
variable [Normal ℚ K]
lemma ncard_conjugateTuples (x : ι → K) :
    (conjugateTuples x).ncard = jointDegree x := by
  have : IsGalois ℚ K := ⟨⟩
  rw [jointDegree_eq, finrank_eq_fixingSubgroup_index, fixingSubgroup_jointField,
    MulAction.index_stabilizer]
  rfl
lemma finite_conjugateTuples (hx : (Set.range x).Finite) : (conjugateTuples x).Finite :=
  Set.finite_of_ncard_pos (by rw [ncard_conjugateTuples]; exact jointDegree_pos hx)
lemma jointDegree_le_index (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) = x i) :
    jointDegree x ≤ H.index := by
  have : IsGalois ℚ K := ⟨⟩
  rw [jointDegree_eq, finrank_eq_fixingSubgroup_index]
  exact Subgroup.index_antitone (fun _ hg ↦ (mem_fixingSubgroup_jointField ..).mpr (h _ hg))
lemma finite_conjugateRanges (hx : (Set.range x).Finite) : (conjugateRanges x).Finite := by
  rw [conjugateRanges_eq]
  exact (finite_conjugateTuples hx).image _
lemma ncard_conjugateRanges_le_jointDegree (hx : (Set.range x).Finite) :
    (conjugateRanges x).ncard ≤ jointDegree x := by
  rw [conjugateRanges_eq, ← ncard_conjugateTuples]
  exact Set.ncard_image_le (finite_conjugateTuples hx)
lemma finiteRange_allConjugates (hx : (Set.range x).Finite) :
    (Set.range (allConjugates x)).Finite := by
  rw [range_allConjugates]
  refine (finite_conjugateRanges hx).sUnion ?_
  rintro _ ⟨g, rfl⟩
  exact finiteRange_map hx g
lemma affineHeight_allConjugates (hx : (Set.range x).Finite) :
    affineHeight (allConjugates x) ≤ (conjugateRanges x).ncard * affineHeight x := by
  classical
  let := (finite_conjugateRanges hx).fintype
  choose g hg using (fun s : conjugateRanges x ↦
    show ∃ g : Gal(K/ℚ), Set.range (fun i ↦ g (x i)) = s.val from s.property)
  calc
    _ ≤ ∑ s, affineHeight (fun i ↦ g s (x i)) := by
      refine affineHeight_le_sum_of_cover (fun s _ ↦ finiteRange_map hx (g s)) ?_
      rintro ⟨f, i⟩
      refine ⟨⟨_, f, rfl⟩, Finset.mem_univ _, ?_⟩
      rw [hg]
      exact ⟨i, rfl⟩
    _ = _ := by simp [affineHeight_map]
namespace Emb
lemma exists_comap_eq (v w : Emb K) (h : v.base = w.base) :
    ∃ g : Gal(K/ℚ), v.comap (g : K →+* K) = w := by
  rcases v with ⟨p, κ⟩
  rcases w with ⟨q, σ⟩
  change p = q at h
  subst q
  let := κ.toAlgebra
  exact ⟨σ.toRatAlgHom.restrictNormal' K, congrArg (mk p)
    (RingHom.ext (σ.toRatAlgHom.restrictNormal_commutes K))⟩
lemma logsAff_le_conjugateRanges (v : Emb K) (hx : (Set.range x).Finite) :
    v.logsAff x ≤ (conjugateRanges x).ncard * affineHeight x := by
  have hf := finiteRange_allConjugates hx
  have h (w : Emb K) (hw : w.base = v.base) : v.logsAff x ≤ w.logsAff (allConjugates x) := by
    obtain ⟨g, rfl⟩ := exists_comap_eq w v hw
    exact logsAff_le _ (w.logsAff_nonneg hf) fun i ↦ w.abv_le_exp_logsAff hf (g, i)
  refine le_trans ?_ (affineHeight_allConjugates hx)
  rw [← mean_logsAff hf]
  refine le_trans ?_ (contribution_le_mean v.base (light_logsAff hf)
    (fun w ↦ w.logsAff_nonneg hf))
  obtain ⟨b, hb⟩ := (light_logsAff hf).bounded
  rw [contribution_apply]
  exact (localMean_mem_Icc (fun σ ↦ ⟨h ⟨_, σ⟩ rfl,
    (le_abs_self _).trans (hb ⟨_, σ⟩)⟩)).1
lemma abv_le_conjugateRanges (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp ((conjugateRanges x).ncard * affineHeight x) :=
  (v.abv_le_exp_logsAff hx i).trans (Real.exp_le_exp.mpr (v.logsAff_le_conjugateRanges hx))
end Emb
lemma Emb.abv_le_index (v : Emb K) (hx : (Set.range x).Finite)
    (H : Subgroup Gal(K/ℚ)) [H.FiniteIndex]
    (h : ∀ g ∈ H, ∀ i, g (x i) ∈ Set.range x) (i : ι) :
    v.abv (x i) ≤ Real.exp (H.index * affineHeight x) :=
  (v.abv_le_conjugateRanges hx i).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ncard_conjugateRanges_le H h))
      (affineHeight_nonneg _)))
section Complex
lemma Emb.abv_le_numberField (v : Emb qbar) {x : ι → qbar} (hx : (Set.range x).Finite)
    (k : IntermediateField ℚ ℂ) [NumberField k]
    (h : ∀ g ∈ GK k, ∀ i, g (x i) ∈ Set.range x) (i : ι) :
    v.abv (x i) ≤ Real.exp (Module.finrank ℚ k * affineHeight x) := by
  rw [← index_GK]
  exact v.abv_le_index hx (GK k) h i
lemma norm_galois_le_numberField {x : ι → qbar} (hx : (Set.range x).Finite)
    (k : IntermediateField ℚ ℂ) [NumberField k]
    (h : ∀ g ∈ GK k, ∀ i, g (x i) ∈ Set.range x) (σ : GQ) (i : ι) :
    ‖(σ (x i) : ℂ)‖ ≤ Real.exp (Module.finrank ℚ k * affineHeight x) :=
  Emb.abv_le_numberField ⟨none, qbar.val.toRingHom.comp σ⟩ hx k h i
end Complex
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Diophantine.Eliminate ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Elim
open MvPolynomial
variable {ι κ : Type*}
public def snoc {X : Type*} (x : ι → X) (y : X) : Option ι → X := fun i ↦ i.elim y x
section Eval
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
public def atTuple (x : ι → K) : MvPolynomial (Option ι) R →ₐ[R] Polynomial K :=
  aeval (snoc (Polynomial.C ∘ x) Polynomial.X)
public def Holds (x : ι → K) (A : MvPolynomial (Option ι) R) (y : K) : Prop :=
  atTuple x A ≠ 0 ∧ (atTuple x A).IsRoot y
variable (x : ι → K) (f : MvPolynomial (Option ι) R)
lemma atTuple_eq_map :
    atTuple x f = (optionEquivLeft R ι f).map (aeval x).toRingHom := by
  suffices atTuple x = (Polynomial.mapAlgHom (aeval x)).comp (optionEquivLeft R ι).toAlgHom
    from DFunLike.congr_fun this f
  apply algHom_ext
  rintro (_|i) <;> simp [atTuple, snoc]
lemma coeff_atTuple (i : ℕ) :
    (atTuple x f).coeff i = aeval x ((optionEquivLeft R ι f).coeff i) := by
  rw [atTuple_eq_map, Polynomial.coeff_map]; rfl
lemma natDegree_atTuple :
    (atTuple x f).natDegree ≤ f.totalDegree := by
  rw [atTuple_eq_map]
  refine Polynomial.natDegree_map_le.trans ?_
  rw [natDegree_optionEquivLeft]
  exact degreeOf_le_totalDegree _ _
lemma eval_atTuple (y : K) :
    (atTuple x f).eval y = aeval (snoc x y) f := by
  let φ := (Polynomial.aeval (R := K) y).restrictScalars R
  change φ (atTuple x f) = _
  rw [atTuple, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  cases i <;> simp [snoc, φ]
lemma atTuple_rename (r : ι → κ) (z : κ → K) :
    atTuple z (rename (Option.map r) f) = atTuple (z ∘ r) f := by
  rw [atTuple, aeval_rename, atTuple]
  congr 2
  funext i
  cases i <;> rfl
lemma atTuple_rename_some (g : MvPolynomial ι R) :
    atTuple x (rename some g) = Polynomial.C (aeval x g) := by
  rw [atTuple, aeval_rename]
  let φ := IsScalarTower.toAlgHom R K (Polynomial K)
  change _ = φ (aeval x g)
  rw [← AlgHom.comp_apply, comp_aeval]
  rfl
lemma holds_rename (r : ι → κ) (z : κ → K) (y : K) :
    Holds z (rename (Option.map r) f) y ↔ Holds (z ∘ r) f y := by
  rw [Holds, atTuple_rename]; rfl
lemma atTuple_map (S : Type*) [CommRing S] [Algebra R S] [Algebra S K]
    [IsScalarTower R S K] :
    atTuple x (map (algebraMap R S) f) = atTuple x f :=
  aeval_map_algebraMap ..
lemma holds_embed {L : Type*} [Field L] [Algebra R L] (σ : K →ₐ[R] L) (y : K) :
    Holds (σ ∘ x) f (σ y) ↔ Holds x f y := by
  have he : atTuple (σ ∘ x) f = (atTuple x f).map σ.toRingHom := by
    ext i
    rw [coeff_atTuple, Polynomial.coeff_map, coeff_atTuple, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval]
    rfl
  change Holds _ _ (σ.toRingHom y) ↔ _
  rw [Holds, he, Polynomial.IsRoot, Polynomial.eval_map_apply σ.toRingHom y]
  simp [Holds, Polynomial.IsRoot]
lemma exists_holds_of_ring {y : K}
    (hy : IsAlgebraic (Algebra.adjoin R (Set.range x)) y) :
    ∃ A : MvPolynomial (Option ι) R, Holds x A y := by
  let B := Algebra.adjoin R (Set.range x)
  obtain ⟨p, hp, h⟩ := hy
  have hl : p.map (algebraMap B K) ∈ Polynomial.lifts (aeval (R := R) x).toRingHom := by
    refine (Polynomial.lifts_iff_coeff_lifts _).mpr fun i ↦ ?_
    rw [Polynomial.coeff_map]
    have hm : algebraMap B K (p.coeff i) ∈ (aeval (R := R) x).range := by
      rw [aeval_range]
      exact (p.coeff i).property
    exact hm
  obtain ⟨q, hq⟩ := (Polynomial.lifts_iff_set_range _).mp hl
  refine ⟨(optionEquivLeft R ι).symm q, ?_⟩
  rw [Holds, atTuple_eq_map, AlgEquiv.apply_symm_apply, hq, Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]
  refine ⟨?_, h⟩
  rw [Ne, Polynomial.map_eq_zero_iff (show Function.Injective (algebraMap B K)
    from Subtype.val_injective)]
  exact hp
open scoped IntermediateField.algebraAdjoinAdjoin in
lemma exists_holds {F : Type*} [Field F] [Algebra F K] {y : K}
    (hy : IsAlgebraic (IntermediateField.adjoin F (Set.range x)) y) :
    ∃ A : MvPolynomial (Option ι) F, Holds x A y :=
  exists_holds_of_ring x (hy.restrictScalars _)
end Eval
public def resultant {F : Type*} [CommRing F] (m n : ℕ) (f g : MvPolynomial (Option ι) F) :
    MvPolynomial ι F :=
  Polynomial.resultant (optionEquivLeft F ι f) (optionEquivLeft F ι g) m n
lemma aeval_resultant {F K : Type*} [CommRing F] [Field K] [Algebra F K]
    (x : ι → K) (m n : ℕ) (f g : MvPolynomial (Option ι) F) :
    aeval x (resultant m n f g) =
      Polynomial.resultant (atTuple x f) (atTuple x g) m n := by
  rw [atTuple_eq_map, atTuple_eq_map, Polynomial.resultant_map_map]
  rfl
private lemma sylvester_induction {R : Type*} [Semiring R] {p : R → Prop}
    {f g : Polynomial R} {m n : ℕ}
    (pz : p 0) (pf : ∀ k, p (f.coeff k)) (pg : ∀ k, p (g.coeff k))
    (i j : Fin (m + n)) : p (Polynomial.sylvester f g m n i j) := by
  induction j using Fin.addCases
  · rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · apply pg
    · exact pz
  · rw [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · apply pf
    · exact pz
open Real
variable {F K : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
lemma mvSize_resultant [Finite ι] {f g : MvPolynomial (Option ι) F} {d e e' h h' : ℝ}
    (hf : MvSize d e h f) (hg : MvSize d e' h' g) (m n : ℕ) :
    MvSize ((m + n) * d) (e * e')
      (((m : ℝ) + n)^2 + (m + n) * (Nat.card ι * d + (h + h'))) (resultant m n f g) := by
  let x := Sum.elim f.coeff g.coeff
  have hx := finiteRange_sumElim (finiteRange_mvCoeff f) (finiteRange_mvCoeff g)
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans hf.deg
  let A := Polynomial.sylvester (optionEquivLeft F ι f) (optionEquivLeft F ι g) m n
  have hdA : ∀ i j, (A i j).totalDegree ≤ d :=
    sylvester_induction (p := fun a ↦ totalDegree a ≤ d)
      (by simpa) (fun k ↦ (hf.optionCoeff k).deg) (fun k ↦ (hg.optionCoeff k).deg)
  have hxA : ∀ i j k, coeff k (A i j) ∈ insert 0 (Set.range x) := by
    refine sylvester_induction (p := fun a ↦ ∀ k, coeff k a ∈ insert 0 (Set.range x))
      (by simp) ?_ ?_
    · exact fun _ _ ↦ .inr ⟨.inl _, (optionEquivLeft_coeff_coeff ..).symm⟩
    · exact fun _ _ ↦ .inr ⟨.inr _, (optionEquivLeft_coeff_coeff ..).symm⟩
  have b := mvSize_det hx hd hdA hxA
  rw [Fintype.card_fin, Nat.cast_add] at b
  refine b.mono le_rfl ?_ ?_
  · refine (Nat.cast_le.mpr (jointDegree_sumElim_le ..)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul hf.extDeg hg.extDeg (Nat.cast_nonneg _)
      ((Nat.cast_nonneg _).trans hf.extDeg)
  · gcongr
    exact (affineHeight_sumElim_le (finiteRange_mvCoeff f) (finiteRange_mvCoeff g)).trans
      (add_le_add hf.height hg.height)
variable [Finite ι] {d e h : ℝ}
omit [Finite ι] in
lemma var_sub {Q : MvPolynomial ι F} (hQ : MvSize d e h Q) (hd : 1 ≤ d)
    (hh : 1 ≤ h) (i : ι) :
    MvSize d e (2 * h) (X i - Q) := by
  refine (((MvSize.var i).mono hd le_rfl le_rfl).sub hQ).mono le_rfl (one_mul _).le ?_
  have : log 2 ≤ 2 - 1 := log_le_sub_one_of_pos (by norm_num)
  linarith
private lemma resultant_cost {s c : ℝ} (hd : 2 ≤ d) (hh : 1 ≤ h)
    (hs0 : 0 ≤ s) (hs : s ≤ 2 * d) (hc : c ≤ d) :
    s * d ≤ d ^ 6 ∧ s ^ 2 + s * (c * d + (h + 2 * h)) ≤ d ^ 6 * h := by
  have hd1 : 1 ≤ d := one_le_two.trans hd
  have hs' : s ≤ d ^ 2 := by
    rw [sq]
    exact hs.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have hd2 : 3 ≤ d ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hd 2)
  constructor
  · refine (mul_le_mul_of_nonneg_right hs' (by positivity)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ hd1 (by decide)
  have hu : c * d ≤ d ^ 2 * h :=
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans (by
      rw [sq]
      exact le_mul_of_one_le_right (by positivity) hh)
  have hv : h + 2 * h ≤ d ^ 2 * h := by
    rw [show h + 2 * h = 3 * h by ring]
    gcongr
  calc
    _ ≤ (d ^ 2)^2 * h + d ^ 2 * (d ^ 2 * h + d ^ 2 * h) := add_le_add
      ((pow_le_pow_left₀ hs0 hs' 2).trans (le_mul_of_one_le_right (by positivity) hh))
      ((mul_le_mul_of_nonneg_left (add_le_add hu hv) hs0).trans
        (mul_le_mul_of_nonneg_right hs' (by positivity)))
    _ = 3 * (d ^ 4 * h) := by ring
    _ ≤ d ^ 2 * (d ^ 4 * h) := by gcongr
    _ = _ := by ring
private lemma card_le (hd : Nat.card ι + (2 : ℝ) ≤ d) : Nat.card (Option ι) ≤ d := by
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    ← Nat.card_eq_fintype_card]
  exact (add_le_add le_rfl one_le_two).trans hd
section Root
variable [Field K] [Algebra F K]
omit [Finite ι] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
private lemma holds_resultant [IsAlgClosed K] {A Q : MvPolynomial (Option ι) F}
    {x : ι → K} {y : K} (hy : Holds x A y)
    {f g : MvPolynomial (Option (Option ι)) F}
    (hf : f = rename (Option.map some) A)
    (hg : g = X (some none) - rename (Option.map some) Q) :
    Holds x (resultant (atTuple x A).natDegree g.totalDegree f g)
      (aeval (snoc x y) Q) := by
  classical
  let p := atTuple x A
  let R := resultant p.natDegree g.totalDegree f g
  have hp : p ≠ 0 := hy.1
  have test (t : K) :
      (atTuple x R).eval t = 0 ↔ ∃ z ∈ p.roots, t = aeval (snoc x z) Q := by
    have hf' : atTuple (snoc x t) f = p := by rw [hf, atTuple_rename]; rfl
    have hg' (z) : (atTuple (snoc x t) g).eval z = t - aeval (snoc x z) Q := by
      rw [eval_atTuple, hg, map_sub, aeval_X, aeval_rename]
      have he : snoc (snoc x t) z ∘ (Option.map some) = snoc x z :=
        funext (by rintro (_ | i) <;> rfl)
      rw [he]
      rfl
    unfold R
    rw [eval_atTuple, aeval_resultant, hf',
      Polynomial.resultant_eq_prod_eval _ _ _ (natDegree_atTuple _ _) (IsAlgClosed.splits _),
      mul_eq_zero_iff_left (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp)),
      Multiset.prod_eq_zero_iff, Multiset.mem_map]
    simp only [hg', sub_eq_zero]
  constructor
  · change atTuple x R ≠ 0
    obtain ⟨t, ht⟩ := (p.roots.toFinset.finite_toSet.image
      (fun z ↦ aeval (snoc x z) Q)).exists_notMem
    intro h
    obtain ⟨z, hz, he⟩ := (test t).mp (by rw [h, Polynomial.eval_zero])
    exact ht ⟨z, Multiset.mem_toFinset.mpr hz, he.symm⟩
  · exact (test _).mpr ⟨y, (Polynomial.mem_roots hp).mpr hy.2, rfl⟩
private lemma eliminate_root_aux [IsAlgClosed K] {A Q : MvPolynomial (Option ι) F}
    {x : ι → K} {y : K} (hy : Holds x A y)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (hA : MvSize d e h A) (hQ : MvSize d e h Q) :
    ∃ R : MvPolynomial (Option ι) F,
      MvSize (d^6) (e^6) (d^6 * h) R ∧ Holds x R (aeval (snoc x y) Q) := by
  have hd2 : 2 ≤ d := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hd
  have hin := Option.map_injective (@Option.some_injective ι)
  let g := X (some none) - rename (Option.map some) Q
  have hg : MvSize d e (2 * h) g :=
    var_sub (hQ.rename hin) (one_le_two.trans hd2) hh _
  have hs : (atTuple x A).natDegree + (g.totalDegree : ℝ) ≤ 2 * d := by
    rw [two_mul]
    exact add_le_add ((Nat.cast_le.mpr (natDegree_atTuple ..)).trans hA.deg) hg.deg
  have hc := card_le hd
  obtain ⟨hd', hh'⟩ := resultant_cost hd2 hh (by positivity) hs hc
  refine ⟨_, (mvSize_resultant (hA.rename hin) hg ..).mono hd' ?_ hh', holds_resultant hy rfl rfl⟩
  rw [← sq]
  exact pow_le_pow_right₀ he (by decide)
lemma eliminate_root {A Q : MvPolynomial (Option ι) F} {x : ι → K} {y : K}
    (hy : Holds x A y)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (hA : MvSize d e h A) (hQ : MvSize d e h Q) :
    ∃ R : MvPolynomial (Option ι) F,
      MvSize (d^6) (e^6) (d^6 * h) R ∧ Holds x R (aeval (snoc x y) Q) := by
  let σ := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  obtain ⟨R, hb, hR⟩ := eliminate_root_aux ((holds_embed _ _ σ _).mpr hy) hd he hh hA hQ
  refine ⟨R, hb, (holds_embed _ _ σ _).mp ?_⟩
  rw [← AlgHom.comp_apply, comp_aeval,
    show (fun i ↦ σ (snoc x y i)) = snoc (σ ∘ x) (σ y) from
      funext (by rintro (_ | i) <;> rfl)]
  exact hR
end Root
omit [Finite ι] [Algebra.IsAlgebraic ℚ F] in
lemma exists_norm_poly [Normal ℚ F] (f : MvPolynomial ι F) :
    ∃ R : MvPolynomial ι ℚ, ∃ s : Finset (MvPolynomial ι F),
      s.card = jointDegree f.coeff ∧
      (∀ g, g ∈ s ↔ ∃ σ : Gal(F/ℚ), map (σ : F →+* F) f = g) ∧
      map (algebraMap ℚ F) R = ∏ g ∈ s, g := by
  have : IsGalois ℚ F := ⟨⟩
  let t := Set.range (fun σ : Gal(F/ℚ) ↦ map (σ : F →+* F) f)
  have ht : t.ncard = jointDegree f.coeff := by
    rw [← ncard_conjugateTuples]
    refine Set.ncard_congr (fun g _ ↦ g.coeff) ?_ ?_ ?_
    · rintro _ ⟨σ, rfl⟩
      exact ⟨σ, funext fun i ↦ (coeff_map (σ : F →+* F) f i).symm⟩
    · intro a b _ _ h
      exact MvPolynomial.ext a b (congrFun h)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨_, ⟨σ, rfl⟩, funext fun _ ↦ coeff_map ..⟩
  have ht' : t.Finite := Set.finite_of_ncard_pos
    (by rw [ht]; exact jointDegree_pos (finiteRange_mvCoeff f))
  let s := ht'.toFinset
  have hs (σ : Gal(F/ℚ)) (g) (hg : g ∈ s) : map (σ : F →+* F) g ∈ s := by
    rw [Set.Finite.mem_toFinset] at hg ⊢
    obtain ⟨τ, rfl⟩ := hg
    exact ⟨σ * τ, (map_map (τ : F →+* F) (σ : F →+* F) f).symm⟩
  let N := ∏ g ∈ s, g
  have hN (σ : Gal(F/ℚ)) : map (σ : F →+* F) N = N := by
    unfold N
    rw [map_prod]
    refine Finset.prod_bij' (fun g _ ↦ map (σ : F →+* F) g)
      (fun g _ ↦ map (σ.symm : F →+* F) g) (hs _) (hs _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro g _
      ext i
      rw [coeff_map, coeff_map]
      exact σ.symm_apply_apply _
    · intro g _
      ext i
      rw [coeff_map, coeff_map]
      exact σ.apply_symm_apply _
  have hm : N ∈ (map (algebraMap ℚ F)).range := by
    rw [range_map_eq_coeffsSubring]
    intro i
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦ ?_
    calc
      _ = coeff i (map (σ : F →+* F) N) := (coeff_map ..).symm
      _ = _ := by rw [hN]
  obtain ⟨R, hR⟩ := hm
  rw [Set.ncard_eq_toFinset_card t ht'] at ht
  exact ⟨R, s, ht, fun _ ↦ Set.Finite.mem_toFinset _, hR⟩
variable [Field K] [CharZero K]
omit [Finite ι] in
private lemma holds_clear {x : ι → K} {y : K} {f : MvPolynomial (Option ι) ℚ}
    (hf : Holds x f y)
    (hd : f.totalDegree ≤ d) (hh : affineHeight f.coeff ≤ h) :
    ∃ R, IntMvSize d h R ∧ Holds x R y := by
  obtain ⟨D, hD, -, R, hb, hR⟩ := intMvSize_clear hd hh
  refine ⟨R, hb, ?_⟩
  have ha : atTuple x R = D * atTuple x f := by
    change map (algebraMap ℤ ℚ) R = _ at hR
    rw [← atTuple_map x R ℚ, hR, map_mul, map_natCast, map_natCast]
  rw [Holds, ha]
  constructor
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') hf.1
  · rw [Polynomial.IsRoot, Polynomial.eval_mul, hf.2, mul_zero]
omit [Algebra.IsAlgebraic ℚ F] in
private lemma eliminate_coeff_aux [Normal ℚ F] [Algebra F K]
    {Q : MvPolynomial ι F} (x : ι → K)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (hh : 1 ≤ h) (hQ : MvSize d d h Q) :
    ∃ R, IntMvSize (d^6) (d^6 * h) R ∧ Holds x R (aeval x Q) := by
  have hd2 : 2 ≤ d := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hd
  let f := X none - rename some Q
  have hf : MvSize d d (2 * h) f :=
    var_sub (hQ.rename (Option.some_injective _)) (one_le_two.trans hd2) hh _
  obtain ⟨R, s, hc, hs, he⟩ := exists_norm_poly f
  have hmem : f ∈ s := (hs f).mpr ⟨1, map_id f⟩
  have hr : Holds x R (aeval x Q) := by
    have spec (P : MvPolynomial ι F) :
        atTuple x (X none - rename some P) = Polynomial.X - Polynomial.C (aeval x P) := by
      rw [map_sub, atTuple_rename_some, atTuple, aeval_X]
      rfl
    rw [Holds, ← atTuple_map x R F, he, map_prod]
    constructor
    · refine Finset.prod_ne_zero_iff.mpr fun g hg ↦ ?_
      obtain ⟨σ, rfl⟩ := (hs g).mp hg
      unfold f
      rw [map_sub, map_X, map_rename, spec]
      exact Polynomial.X_sub_C_ne_zero _
    · rw [Polynomial.IsRoot, Polynomial.eval_prod]
      refine Finset.prod_eq_zero hmem ?_
      rw [spec Q, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  have hb (g) (hg : g ∈ s) : MvSize d d (h + 2 * h) g := by
    obtain ⟨σ, rfl⟩ := (hs g).mp hg
    exact ((mvSize_map_iff _).mpr hf).mono le_rfl le_rfl (le_add_of_nonneg_left (by positivity))
  have hx : s.card ≤ 2 * d := by
    rw [hc]
    exact hf.extDeg.trans (le_mul_of_one_le_left (by positivity) one_le_two)
  obtain ⟨hd', hh'⟩ := resultant_cost hd2 hh (by positivity) hx (card_le hd)
  refine holds_clear hr ?_ ?_
  · rw [← totalDegree_map_of_injective (algebraMap ℚ F).injective R, he]
    exact (cast_totalDegree_prod_le (fun g hg ↦ (hb g hg).deg)).trans hd'
  · have eqm : affineHeight (map (algebraMap ℚ F) R).coeff = affineHeight R.coeff := by
      simp_rw [coeff_map, affineHeight_map]
    rw [← eqm, he]
    exact (affineHeight_mvCoeff_prod_le' (fun g hg ↦ (hb g hg).deg)
      (fun g hg ↦ (hb g hg).height)).trans
      ((le_add_of_nonneg_left (sq_nonneg _)).trans hh')
lemma eliminate_coeff [Algebra F K] {Q : MvPolynomial ι F} (x : ι → K)
    (hd : Nat.card ι + (2 : ℝ) ≤ d) (hh : 1 ≤ h) (hQ : MvSize d d h Q) :
    ∃ R, IntMvSize (d^6) (d^6 * h) R ∧ Holds x R (aeval x Q) := by
  let E := AlgebraicClosure F
  let L := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans (S := F) ..
  have : IsAlgClosure ℚ E := ⟨inferInstance, this⟩
  let v : E →ₐ[F] L := IsAlgClosed.lift
  let := v.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq (fun z ↦ (v.commutes z).symm)
  let σ := IsScalarTower.toAlgHom F K L
  obtain ⟨R, hb, hR⟩ := eliminate_coeff_aux (σ ∘ x) hd hh
    ((mvSize_map_iff (algebraMap F E)).mpr hQ)
  refine ⟨R, hb, (holds_embed _ _ (σ.restrictScalars ℤ) _).mp ?_⟩
  change Holds (σ ∘ x) R (σ _)
  rw [← AlgHom.comp_apply, comp_aeval]
  rwa [aeval_map_algebraMap] at hR
end OAI.NumberTheory.Transcendence.Arith.Elim
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Diophantine.Fixed ===
section
section
namespace OAI.NumberTheory.Transcendence.Arith.Dioph
open MvPolynomial Real Elim
variable {K ι κ : Type*} [NormedField K]
lemma log2_le : log 2 ≤ 1 := by
  exact (log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
lemma le_log2 : 2⁻¹ ≤ log 2 := by
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by norm_num))
  norm_num
lemma log2_pos : 0 < log 2 := log_pos one_lt_two
lemma log_bounds {z : K} (hz : z ≠ 0) {B : ℝ} :
    |log ‖z‖| ≤ B ↔ exp (-B) ≤ ‖z‖ ∧ ‖z‖ ≤ exp B := by
  rw [abs_le, le_log_iff_exp_le (norm_pos_iff.mpr hz), log_le_iff_le_exp (norm_pos_iff.mpr hz)]
lemma two_pow_neg_le {M B : ℝ} (hM : 0 ≤ M) (h : 2 * M ≤ B) :
    (2 : ℝ) ^ (-B) ≤ exp (-M) := by
  rw [rpow_def_of_pos zero_lt_two, exp_le_exp, mul_neg, neg_le_neg_iff]
  exact le_trans (by simp) (mul_le_mul le_log2 h (by positivity) log2_pos.le)
lemma two_pow_le (B : ℝ) (hB : 0 ≤ B) :
    (2 : ℝ) ^ B ≤ exp B := by
  rw [rpow_def_of_pos zero_lt_two, exp_le_exp]
  exact mul_le_of_le_one_left hB log2_le
lemma le_two_pow_neg (B : ℝ) (hB : 0 ≤ B) :
    exp (-B) ≤ (2 : ℝ) ^ (-B) := by
  rw [exp_neg, rpow_neg zero_le_two]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (two_pow_le B hB)
lemma le_two_pow {M B : ℝ} (hM : 0 ≤ M) (h : 2 * M ≤ B) :
    exp M ≤ (2 : ℝ) ^ B := by
  have q := two_pow_neg_le hM h
  rwa [rpow_neg zero_le_two, exp_neg, inv_le_inv₀ (by positivity) (by positivity)] at q
lemma holds_cost {R : Type*} [CommRing R] [Algebra R K]
    {x : ι → K} {A : MvPolynomial (Option ι) R} {y : K} {M : ℝ}
    (hy : Holds x A y) (hy0 : y ≠ 0) (hM : 1 ≤ M)
    (hb : ∀ j, aeval x ((optionEquivLeft R ι A).coeff j) ≠ 0 →
      |log ‖aeval x ((optionEquivLeft R ι A).coeff j)‖| ≤ M) :
    |log ‖y‖| ≤ 3 * M := by
  simp_rw [← coeff_atTuple] at hb
  exact (abs_log_norm_root_le hy.1 hy.2 hy0 hb).trans (by linarith [log2_le])
public def BiInt (x : ι → K) (d h M : ℝ) : Prop :=
  ∀ ⦃f⦄, IntMvSize d h f → aeval x f ≠ 0 → |log ‖aeval x f‖| ≤ M
variable [CharZero K]
local instance : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) := algebraicClosure.isAlgebraic ℚ K
public def Bi (x : ι → K) (d e h M : ℝ) : Prop :=
  ∀ ⦃f : MvPolynomial ι (algebraicClosure ℚ K)⦄, MvSize d e h f →
    aeval x f ≠ 0 → |log ‖aeval x f‖| ≤ M
variable {x : ι → K} {d e h M : ℝ}
namespace Bi
lemma mono (hb : Bi x d e h M) {d' e' h' M' : ℝ}
    (hd : d' ≤ d) (he : e' ≤ e) (hh : h' ≤ h) (hM : M ≤ M') :
    Bi x d' e' h' M' :=
  fun {_} hf hne ↦ (hb (hf.mono hd he hh) hne).trans hM
lemma comp (hb : Bi x d e h M) {r : κ → ι} (hr : Function.Injective r) :
    Bi (x ∘ r) d e h M := by
  intro f hf
  rw [← aeval_rename]
  exact hb (hf.rename hr)
lemma of_surj {r : κ → ι} (hr : Function.Surjective r) (hb : Bi (x ∘ r) d e h M) :
    Bi x d e h M := by
  obtain ⟨g, hg⟩ := hr.hasRightInverse
  have := hb.comp hg.injective
  rwa [Function.comp_assoc, hg.id, Function.comp_id] at this
variable [Finite ι]
lemma snoc (hd : Nat.card ι + (2 : ℝ) ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h) (hM : 1 ≤ M)
    (hb : Bi x (d^6) (e^6) (d^6 * h) M)
    {A : MvPolynomial (Option ι) (algebraicClosure ℚ K)}
    (hA : MvSize d e h A) {y : K} (hy : Holds x A y) :
    Bi (snoc x y) d e h (3 * M) := by
  intro f hf hne
  obtain ⟨R, hR, hr⟩ := eliminate_root hy hd he hh hA hf
  exact holds_cost hr hne hM (fun j ↦ hb (hR.optionCoeff j))
lemma of_int (hd : Nat.card ι + (2 : ℝ) ≤ d) (hh : 1 ≤ h) (hM : 1 ≤ M)
    (hb : BiInt x (d^6) (d^6 * h) M) :
    Bi x d d h (3 * M) := by
  intro f hf hne
  obtain ⟨R, hR, hr⟩ := eliminate_coeff x hd hh hf
  exact holds_cost hr hne hM (fun j ↦ hb (hR.optionCoeff j))
end Bi
public def Paths (x : ι → K) {s : ℕ} (y : Fin s → K) (d e h : ℝ) : Prop :=
  ∀ i : Fin s, ∃ A : MvPolynomial (Option (ι ⊕ Fin i.val)) (algebraicClosure ℚ K),
    MvSize d e h A ∧
    Holds (Sum.elim x (fun j ↦ y (Fin.castLE i.isLt.le j))) A (y i)
private lemma Bi.shift {k : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (hb : Bi x (d^(12*k)) (e^(12*k)) (d^(12*k) * h) M) :
    Bi x ((d^6)^k) ((e^6)^k) ((d^6)^k * (d^6 * h)) M := by
  rw [← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
  exact hb.mono (pow_le_pow_right₀ hd (by omega)) (pow_le_pow_right₀ he (by omega))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by omega)) (by positivity)) le_rfl
private lemma regroup {s : ℕ} {y : Fin (s+1) → K}
    (hb : Bi (snoc (Sum.elim x (fun j ↦ y (Fin.castSucc j))) (y (Fin.last s))) d e h M) :
    Bi (Sum.elim x y) d e h M := by
  let r : Option (ι ⊕ Fin s) → ι ⊕ Fin (s+1) :=
    snoc (Sum.map id Fin.castSucc) (.inr (Fin.last s))
  have hr : Function.Surjective r := by
    rintro (i|j)
    · exact ⟨some (.inl i), rfl⟩
    · induction j using Fin.lastCases
      · exact ⟨none, rfl⟩
      · exact ⟨some (.inr _), rfl⟩
  apply Bi.of_surj hr
  convert hb using 1
  funext i
  rcases i with _ | (i | j) <;> rfl
lemma Bi.paths [Finite ι] {s : ℕ} {y : Fin s → K}
    (hy : Paths x y d e h)
    (hd : (Nat.card ι : ℝ) + s + 2 ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h) (hM : 1 ≤ M)
    (hb : Bi x (d^(12^s : ℕ)) (e^(12^s : ℕ)) (d^(12^s : ℕ) * h) M) :
    Bi (Sum.elim x y) d e h (3^s * M) := by
  induction s generalizing d e h with
  | zero =>
    have hd' : 1 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.card ι)]
    simp only [pow_zero, one_mul, pow_one] at hb ⊢
    have hr : Function.Surjective (Sum.inl : ι → ι ⊕ Fin 0) := by
      rintro (i | j)
      · exact ⟨i, rfl⟩
      · exact Fin.elim0 j
    exact Bi.of_surj hr (hb.mono le_rfl le_rfl
      (le_mul_of_one_le_left (by positivity) hd') le_rfl)
  | succ s ih =>
    have hd' : (Nat.card ι : ℝ) + s + 2 ≤ d := by
      push_cast at hd
      linarith
    have d1 : 1 ≤ d := by
      refine le_trans ?_ hd'
      exact one_le_two.trans (le_add_of_nonneg_left (by positivity))
    have d6 : d ≤ d^6 := le_self_pow₀ d1 (by decide)
    have e6 : e ≤ e^6 := le_self_pow₀ he (by decide)
    have h6 : h ≤ d^6 * h := le_mul_of_one_le_left (by positivity) (d1.trans d6)
    have paths' : Paths x (fun i : Fin s ↦ y i.castSucc) (d^6) (e^6) (d^6 * h) := by
      intro i
      obtain ⟨A, hA, ha⟩ := hy i.castSucc
      exact ⟨A, hA.mono d6 e6 h6, ha⟩
    rw [pow_succ'] at hb
    have hb' := ih paths' (hd'.trans d6) (he.trans e6) (hh.trans h6)
      (hb.shift (by exact Nat.one_le_pow _ _ (by decide)) d1 he hh)
    obtain ⟨A, hA, ha⟩ := hy (Fin.last s)
    rw [pow_succ', mul_assoc]
    exact regroup (Bi.snoc (by simpa [Nat.card_sum, Nat.card_fin] using hd') he hh
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM) hb' hA ha)
lemma paths_of_individual {s : ℕ} {y : Fin s → K}
    (hy : ∀ i, ∃ A : MvPolynomial (Option ι) (algebraicClosure ℚ K),
      MvSize d e h A ∧ Holds x A (y i)) :
    Paths x y d e h := by
  intro i
  obtain ⟨A, hA, ha⟩ := hy i
  exact ⟨_, hA.rename (Option.map_injective Sum.inl_injective), (holds_rename ..).mpr ha⟩
lemma Bi.algebraic [Finite ι] [Finite κ] {y : κ → K}
    (hy : ∀ j, IsAlgebraic (IntermediateField.adjoin (algebraicClosure ℚ K) (Set.range x)) (y j)) :
    ∃ (k : ℕ) (D a : ℝ), 2 ≤ D ∧ 1 ≤ a ∧ ∀ {d e h M : ℝ},
      D ≤ d → D ≤ e → D ≤ h → 1 ≤ M →
      Bi x (d^k) (e^k) (d^k * h) M → Bi y d e h (a * M) := by
  let s := Nat.card κ
  choose A hA using fun j ↦ exists_holds x (hy j)
  obtain ⟨C, hC⟩ := (Set.finite_range (fun j ↦ max ((A j).totalDegree : ℝ)
    (max (jointDegree (A j).coeff : ℝ) (affineHeight (A j).coeff)))).bddAbove
  let D := max C ((Nat.card ι : ℝ) + s + 2)
  have hd₀ : (Nat.card ι : ℝ) + s + 2 ≤ D := le_max_right ..
  have hD : 2 ≤ D := le_trans (le_add_of_nonneg_left (by positivity)) hd₀
  refine ⟨12^s, D, 3^s, hD, one_le_pow₀ (by norm_num), ?_⟩
  intro d e h M hd he hh hM hb
  have hD' := one_le_two.trans hD
  let r : Fin s ≃ κ := (Finite.equivFin κ).symm
  have hp : Paths x (y ∘ r) d e h := by
    refine paths_of_individual fun i ↦ ⟨_, ?_, hA (r i)⟩
    have hc := (hC (Set.mem_range_self (r i))).trans (le_max_left _ ((Nat.card ι : ℝ) + s + 2))
    rw [max_le_iff, max_le_iff] at hc
    exact ⟨hc.1.trans hd, hc.2.1.trans he, hc.2.2.trans hh⟩
  have hz := (Bi.paths hp (hd₀.trans hd) (hD'.trans he) (hD'.trans hh) hM hb).comp
    Sum.inr_injective
  rw [Sum.elim_comp_inr] at hz
  exact Bi.of_surj r.surjective hz
section
open IntermediateField
lemma finite_generators {F K κ : Type} [Field F] [Field K] [Algebra F K] [Finite κ]
    {s : Set K} {y : κ → K} (hy : ∀ j, IsAlgebraic (adjoin F s) (y j)) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → K),
      (∀ i, x i ∈ s) ∧ ∀ j, IsAlgebraic (adjoin F (Set.range x)) (y j) := by
  classical
  cases nonempty_fintype κ
  let u : s → K := Subtype.val
  have each (j) : ∃ t : Finset s, IsAlgebraic (adjoin F (u '' t)) (y j) := by
    have h : y j ∈ ((⊥ : IntermediateField F K).adjoinSet (Set.range u)).acl := by
      rw [adjoinSet_bot, Subtype.range_val, mem_acl]
      exact hy j
    simpa only [adjoinSet_bot, mem_acl] using mem_acl_adjoinSet_range.mp h
  choose t ht using each
  let r := Finset.univ.biUnion t
  refine ⟨r, inferInstance, fun i ↦ u i, fun i ↦ i.1.2, fun j ↦ (ht j).mono_base
    (adjoin.mono F _ _ ?_)⟩
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨⟨i, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩⟩, rfl⟩
private lemma promote {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F K] [Algebra E K] {A : IntermediateField F K} {B : IntermediateField E K}
    (h : (A : Set K) ⊆ B) {y : K} (hy : IsAlgebraic A y) :
    IsAlgebraic B y :=
  IsAlgebraic.tower_top_of_subalgebra_le
    (show A.toSubalgebra.restrictScalars ℤ ≤ B.toSubalgebra.restrictScalars ℤ from h) hy
lemma promotes_rat {K : Type*} [Field K] [CharZero K]
    {s : Set K} {y : K} (hy : IsAlgebraic (adjoin ℚ s) y) :
    IsAlgebraic (adjoin (algebraicClosure ℚ K) s) y := by
  refine promote ?_ hy
  change adjoin ℚ s ≤ (adjoin (algebraicClosure ℚ K) s).restrictScalars ℚ
  exact adjoin_le_iff.mpr (subset_adjoin (algebraicClosure ℚ K) s)
lemma generators_of_mem {F K κ : Type} [Field F] [Field K] [Algebra F K] [Finite κ]
    {s : Set K} {y : κ → K} (hy : ∀ j, y j ∈ adjoin F s) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → K),
      (∀ i, x i ∈ s) ∧ ∀ j, IsAlgebraic (adjoin F (Set.range x)) (y j) :=
  finite_generators fun j ↦ isAlgebraic_algebraMap (⟨_, hy j⟩ : adjoin F s)
lemma generators_of_alg_mem {E K κ : Type} (F : Type) [Field E] [Field K] [Field F]
    [Algebra E K] [Algebra F K] [Finite κ]
    {A : IntermediateField E K} {y : κ → K} (hy : ∀ j, y j ∈ algebraicClosure A K) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → K),
      (∀ i, x i ∈ A) ∧ ∀ j, IsAlgebraic (adjoin F (Set.range x)) (y j) :=
  finite_generators fun j ↦ promote (subset_adjoin F _) (mem_algebraicClosure_iff.mp (hy j))
end
public def FixedBi (x : ι → K) : Prop :=
  ∀ d : ℝ, ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 1 ≤ h → Bi x d d h (C * h)
lemma weight_identity (C b : ℝ) :
    (2 : ℝ) ^ (-C * (1 + b / log 2)) = exp (-(C * (log 2 + b))) := by
  rw [rpow_def_of_pos zero_lt_two]
  congr 1
  field_simp [log2_pos.ne']
lemma finite_int (hx : HasFiniteMeasure x) : HasFiniteIntMeasure x := by
  intro d
  obtain ⟨C, hC, hb⟩ := hx (max d 1)
  refine ⟨2 * C, by positivity, fun H hH f hd hc hne ↦ ?_⟩
  change (2 : ℝ) ≤ H at hH
  have hH' : 0 < H := zero_lt_two.trans_le hH
  have hs : IntMvSize d (log H) f :=
    ⟨Nat.cast_le.mpr hd, fun i ↦ by rw [exp_log hH']; exact hc i⟩
  have lh := log_le_log zero_lt_two hH
  have sz := IntMvSize.mvSize (algebraicClosure ℚ K) hs (log2_pos.le.trans lh)
  have h := hb _
    ((Nat.cast_le.mp sz.deg).trans (le_max_left ..))
    ((Nat.cast_le_one.mp sz.extDeg).trans (le_max_right ..))
  have ev : aeval x (map (Int.castRingHom (algebraicClosure ℚ K)) f) = aeval x f :=
    aeval_map_algebraMap (algebraicClosure ℚ K) x f
  rw [ev, weight_identity] at h
  refine le_trans ?_ (h hne)
  rw [rpow_def_of_pos hH', mul_neg, exp_le_exp, neg_le_neg_iff,
    show log H * (2 * C) = C * (log H + log H) by ring]
  exact mul_le_mul_of_nonneg_left (add_le_add lh sz.height) hC.le
lemma FixedBi.finite (hx : FixedBi x) : HasFiniteMeasure x := by
  intro d
  obtain ⟨C, hC, hb⟩ := hx d
  refine ⟨C * 2, by positivity, fun f hd he hne ↦ ?_⟩
  have hp := affineHeight_nonneg f.coeff
  have h := hb (1 + affineHeight f.coeff) (le_add_of_nonneg_right hp)
    ⟨Nat.cast_le.mpr hd, Nat.cast_le.mpr he, le_add_of_nonneg_left zero_le_one⟩ hne
  refine le_trans ?_ ((log_bounds hne).mp h).1
  rw [weight_identity, exp_le_exp, neg_le_neg_iff, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [le_log2]) (by positivity)
variable [Finite ι]
omit [CharZero K] in
lemma finite_biInt (hx : HasFiniteIntMeasure x) (d : ℝ) (hd : 0 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 1 ≤ h → BiInt x d h (C * h) := by
  obtain ⟨c, _, hc⟩ := hx ⌈d⌉₊
  obtain ⟨A, hA, hu⟩ := norm_aeval_int_le x
  let C := max c (A * d + 1)
  have ha : 0 ≤ A * d := by positivity
  refine ⟨C, le_max_of_le_right (le_add_of_nonneg_left ha), ?_⟩
  intro h hh f hf hne
  rw [log_bounds hne]
  constructor
  · have he : 2 ≤ exp h := le_trans (by linarith) (add_one_le_exp h)
    have l := hc _ he f (Nat.cast_le.mp (hf.deg.trans (Nat.le_ceil d))) hf.coeff hne
    refine le_trans ?_ l
    rw [rpow_def_of_pos (exp_pos h), log_exp, mul_neg, exp_le_exp, neg_le_neg_iff, mul_comm h]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  · refine (hu hf.deg hf.coeff).trans (exp_le_exp.mpr ?_)
    calc
      _ ≤ (A * d + 1) * h := by
        rw [add_mul, one_mul]
        exact add_le_add (le_mul_of_one_le_right ha hh) le_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
lemma fixedBi_int (hx : HasFiniteIntMeasure x) : FixedBi x := by
  intro d
  let D := max d (Nat.card ι + (2 : ℝ))
  have hd : d ≤ D := le_max_left ..
  have hD : 1 ≤ D :=
    le_max_of_le_right (one_le_two.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have h6 : 1 ≤ D^6 := one_le_pow₀ hD
  obtain ⟨C, hC, hb⟩ := finite_biInt hx (D^6) (zero_le_one.trans h6)
  refine ⟨3 * (C * D^6), one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le hC h6), fun h hh ↦ ?_⟩
  have h1 := one_le_mul_of_one_le_of_one_le h6 hh
  rw [mul_assoc, mul_assoc]
  exact (Bi.of_int (d := D) (le_max_right ..) hh
    (one_le_mul_of_one_le_of_one_le hC h1) (hb _ h1)).mono hd hd le_rfl le_rfl
lemma fixedBi (hx : HasFiniteMeasure x) : FixedBi x :=
  fixedBi_int (finite_int hx)
omit [Finite ι] in
private lemma fixedBi_scaled (hx : FixedBi x) (d t : ℝ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 1 ≤ h → Bi x d d (t * h) (C * h) := by
  obtain ⟨C, hC, hb⟩ := hx d
  refine ⟨C * t, one_le_mul_of_one_le_of_one_le hC ht, fun h hh ↦ ?_⟩
  rw [mul_assoc]
  exact hb _ (one_le_mul_of_one_le_of_one_le ht hh)
lemma finite_algebraic [Finite κ] {y : κ → K} (hx : HasFiniteMeasure x)
    (hy : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y j)) :
    HasFiniteMeasure y := by
  obtain ⟨k, D, a, hd, ha, alg⟩ := Bi.algebraic fun j ↦ promotes_rat (hy j)
  apply FixedBi.finite
  intro d
  let E := max d D
  have hE : D ≤ E := le_max_right ..
  have hD := one_le_two.trans hd
  have hpow : 1 ≤ E^k := one_le_pow₀ (hD.trans hE)
  obtain ⟨C, hC, hb⟩ := fixedBi_scaled (fixedBi hx) (E^k) (E^k * D)
    (one_le_mul_of_one_le_of_one_le hpow hD)
  refine ⟨a * C, one_le_mul_of_one_le_of_one_le ha hC, fun h hh ↦ ?_⟩
  have h' := hb h hh
  rw [mul_assoc] at h'
  rw [mul_assoc]
  refine (alg hE hE (le_mul_of_one_le_right (by positivity) hh)
    (one_le_mul_of_one_le_of_one_le hC hh) h').mono (le_max_left ..) (le_max_left ..)
    (le_mul_of_one_le_left (by positivity) hD) le_rfl
lemma finite_individual_bi (hx : HasFiniteMeasure x) (m n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 1 ≤ h → ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
      f.totalDegree ≤ m →
      (∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ n ∧ height (f.coeff i) ≤ h) →
      aeval x f ≠ 0 → |log ‖aeval x f‖| ≤ C * h := by
  let N := (m + 1)^Nat.card ι
  let d := max (m : ℝ) ((n^N : ℕ) : ℝ)
  have hN : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr (one_le_pow₀ (by omega))
  obtain ⟨C, hC, hb⟩ := fixedBi_scaled (fixedBi hx) d N hN
  refine ⟨C, hC, fun h hh f hd hf ↦ hb h hh ?_⟩
  exact (mvSize_individual (N := N) le_rfl hd hf).mono (le_max_left ..) (le_max_right ..) le_rfl
lemma finite_individual (hx : HasFiniteMeasure x) (m n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 2 ≤ H → ∀ f : MvPolynomial ι (algebraicClosure ℚ K),
      f.totalDegree ≤ m →
      (∀ i, (minpoly ℚ (f.coeff i)).natDegree ≤ n ∧ exp (height (f.coeff i)) ≤ H) →
      aeval x f ≠ 0 → H ^ (-C) ≤ ‖aeval x f‖ := by
  obtain ⟨C, hC, hb⟩ := finite_individual_bi hx m n
  refine ⟨C * 2, by positivity, fun H hH f hd hc hne ↦ ?_⟩
  have hh := le_log2.trans (log_le_log zero_lt_two hH)
  have hp := zero_lt_two.trans_le hH
  rw [rpow_def_of_pos hp, mul_neg, mul_comm (log H), mul_assoc]
  exact ((log_bounds hne).mp (hb _ (by linarith) f hd (fun i ↦
    ⟨(hc i).1, ((le_log_iff_exp_le hp).mpr (hc i).2).trans (by linarith)⟩) hne)).1
lemma finite_paths (hx : HasFiniteMeasure x) (s : ℕ) (d t : ℝ)
    (hd : (Nat.card ι : ℝ) + s + 2 ≤ d) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 1 ≤ h →
      ∀ y : Fin s → K, Paths x y d d (t * h) → Bi (Sum.elim x y) d d (t * h) (C * h) := by
  have hd1 : 1 ≤ d := le_trans (one_le_two.trans (le_add_of_nonneg_left (by positivity))) hd
  obtain ⟨C, hC, hb⟩ := fixedBi_scaled (fixedBi hx)
    (d^(12^s : ℕ)) (d^(12^s : ℕ) * t) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) ht)
  refine ⟨3^s * C, by positivity, fun h hh y hy ↦ ?_⟩
  rw [mul_assoc]
  refine Bi.paths hy hd hd1 (one_le_mul_of_one_le_of_one_le ht hh)
    (one_le_mul_of_one_le_of_one_le hC hh) ?_
  rw [← mul_assoc]
  exact hb h hh
lemma finite_box {z : ι → ℂ} (hz : HasFiniteMeasure z) :
    HasFiniteBoxMeasure z := by
  intro m n
  obtain ⟨C, hC, hb⟩ := finite_individual_bi hz m n
  refine ⟨C, by positivity, fun h hh f hf hne ↦ ?_⟩
  rw [neg_mul, ← log_bounds hne]
  exact hb h hh f hf.1 hf.2 hne
private lemma size_box {m n r N : ℕ} {d h : ℝ} {f : MvPolynomial ι qbar}
    (hf : InBox m n h f) (hr : Nat.card ι ≤ r) (hN : (m + 1)^r ≤ N)
    (hd : max (m : ℝ) ((n^N : ℕ) : ℝ) ≤ d) :
    MvSize d d (N * h) f :=
  (mvSize_individual ((Nat.pow_le_pow_right (by omega : 0 < m + 1) hr).trans hN) hf.1 hf.2).mono
    ((le_max_left ..).trans hd) ((le_max_right ..).trans hd) le_rfl
lemma finite_branch {z : ι → ℂ} (hz : HasFiniteMeasure z) :
    HasFiniteBranchMeasure z := by
  intro m n s
  let r := Nat.card ι + s
  let N := (m + 1)^r
  let d := max ((Nat.card ι : ℝ) + s + 2) (max (m : ℝ) ((n^N : ℕ) : ℝ))
  have hd : max (m : ℝ) ((n^N : ℕ) : ℝ) ≤ d := le_max_right ..
  obtain ⟨C, hC, hb⟩ := finite_paths hz s d N (le_max_left ..)
    (Nat.one_le_cast.mpr (one_le_pow₀ (by omega)))
  refine ⟨C, hC, fun h hh y hy ↦ ?_⟩
  have hp : Paths z y d d (N * h) := by
    intro i
    obtain ⟨A, hA, ha⟩ := hy i
    refine ⟨A, size_box (r := r) hA ?_ le_rfl hd, ha⟩
    cases nonempty_fintype ι
    unfold r
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      Nat.card_sum, Nat.card_fin]
    omega
  intro f hf hne
  rw [neg_mul, ← log_bounds hne]
  exact hb h hh y hp (size_box (r := r) hf (by simp [Nat.card_sum, r]) le_rfl hd) hne
lemma assemblyStepFixed : FiniteTransfer where
  hasFiniteMeasure_iff_int := by
    intro K _ _ a ι _ x
    obtain rfl : a = Ring.toIntAlgebra K := Subsingleton.elim _ _
    exact ⟨finite_int, fun hx ↦ (fixedBi_int hx).finite⟩
  individual := finite_individual
  boxes := finite_box
  finiteBranches := finite_branch
  of_algebraic := finite_algebraic
  adjoin := by
    intro K _ _ s hs κ _ y hy
    obtain ⟨ι, _, x, hx, ha⟩ := generators_of_mem hy
    exact finite_algebraic (hs ι x hx) ha
  algebraicClosure := by
    intro B K _ _ _ _ F hs κ _ y hy
    obtain ⟨ι, _, x, hx, ha⟩ := generators_of_alg_mem ℚ hy
    exact finite_algebraic (hs ι x hx) ha
end OAI.NumberTheory.Transcendence.Arith.Dioph
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module Matrix
open scoped InnerProductSpace
public def gaussian : Subring ℂ := GaussianInt.toComplex.range
theorem mem_gaussian {z : ℂ} :
    z ∈ gaussian ↔ ∃ a b : ℤ, z = a + b * Complex.I := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, _, GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩, GaussianInt.toComplex_def' ..⟩
theorem I_mem_gaussian : Complex.I ∈ gaussian :=
  mem_gaussian.mpr ⟨0, 1, by simp⟩
public class TransferLaws : Prop where
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.Geometry.Transference ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
open Module (Basis finrank)
open scoped Classical
open scoped RealInnerProductSpace
namespace TransferProof
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
section Blichfeldt
open MeasureTheory ZSpan
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem exists_short (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E)
    {r : ℝ} (hr : 0 < r) (hd : |e.toBasis.det b| < r ^ finrank ℝ E) :
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ≤ r * √(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hm : MeasurableSet (r • fundamentalDomain e.toBasis) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image'
      (fundamentalDomain_measurableSet _)
  have (p : Submodule ℤ E) : VAddInvariantMeasure p E μ :=
    inferInstanceAs (VAddInvariantMeasure p.toAddSubgroup E μ)
  have hmeas (p : Submodule ℤ E) : MeasurableVAdd p E :=
    inferInstanceAs (MeasurableVAdd p.toAddSubgroup E)
  have hlt : μ (fundamentalDomain b) < μ (r • fundamentalDomain e.toBasis) := by
    rw [measure_fundamentalDomain b μ e.toBasis, μ.addHaar_smul_of_nonneg hr.le]
    exact (ENNReal.mul_lt_mul_iff_left
      ((ZSpan.isAddFundamentalDomain e.toBasis μ).measure_ne_zero (NeZero.ne μ))
      (fundamentalDomain_isBounded _).measure_lt_top.ne).mpr
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd)
  obtain ⟨x, y, hxy, h⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain b μ) hm.nullMeasurableSet hlt
  obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, _, ⟨t, ht, rfl⟩, he⟩ := Set.not_disjoint_iff.mp h
  refine ⟨_, (x-y).property, fun h => sub_ne_zero.mpr hxy (Subtype.ext h), ?_⟩
  change y.val + r • t = x.val + r • s at he
  rw [show (x-y).val = r • (t-s) by
       rw [Submodule.coe_sub, smul_sub]; linear_combination (norm := abel) -he,
      norm_smul, Real.norm_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [le_sqrt (norm_nonneg _) (by positivity), ← e.sum_sq_norm_inner_right]
  rw [Module.finrank_eq_card_basis b]
  apply le_trans (b := ∑ _i : ι, (1 : ℝ)) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_one₀ (norm_nonneg _)
  have hs := hs i
  have ht := ht i
  simp only [e.coe_toBasis_repr_apply, e.repr_apply_apply, Set.mem_Ico] at hs ht
  rw [Real.norm_eq_abs, abs_le, inner_sub_right]
  constructor <;> linarith
private theorem dual_basis (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) :
    ∃ c : Basis ι ℝ E, (∀ i x, ⟪c i, x⟫ = b.repr x i) ∧
      |e.toBasis.det c| * |e.toBasis.det b| = 1 := by
  let D : E ≃ₗ[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  let c := b.dualBasis.map (LinearMap.toContinuousLinearMap.trans D.symm)
  have h (i : ι) (x : E) : ⟪c i, x⟫ = b.repr x i := by
    change D (c i) x = _
    rw [Basis.map_apply, LinearEquiv.trans_apply, D.apply_symm_apply]
    exact b.dualBasis_apply i x
  refine ⟨c, h, ?_⟩
  have hd : (e.toBasis.toMatrix c).transpose * e.toBasis.toMatrix b = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
      e.coe_toBasis_repr_apply, e.repr_apply_apply, real_inner_comm (c i)]
    rw [e.sum_inner_mul_inner, h]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← abs_mul, Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_mul, hd, Matrix.det_one, abs_one]
end Blichfeldt
private def Dual (Γ : Submodule ℤ E) (y : E) : Prop :=
  ∀ z ∈ Γ, ∃ n : ℤ, ⟪y, z⟫ = n
private theorem short_dual [Nontrivial E] (Γ : Submodule ℤ E)
    (hspan : Submodule.span ℝ (Γ : Set E) = ⊤)
    {h : ℝ} (hh : 0 < h) (hΓ : ∀ x ∈ Γ, x ≠ 0 → 2 * finrank ℝ E < ‖x‖ * h) :
    ∃ y, Dual Γ y ∧ y ≠ 0 ∧ ‖y‖ ≤ h := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have : DiscreteTopology Γ := by
    apply discreteTopology_of_isOpen_singleton_zero
    rw [Metric.isOpen_iff]
    rintro _ rfl
    refine ⟨2 * finrank ℝ E / h, by positivity, fun x hx => Subtype.ext ?_⟩
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hh] at hx
    exact of_not_not (fun h => hx.asymm (hΓ _ x.property h))
  have : IsZLattice ℝ Γ := ⟨hspan⟩
  let b := Module.finBasisOfFinrankEq ℤ Γ (ZLattice.rank ℝ Γ)
  let a := b.ofZLatticeBasis ℝ Γ
  let e := stdOrthonormalBasis ℝ E
  let s := √(finrank ℝ E)
  have hs : 0 < s := by positivity
  have hs' : s ^ 2 = (finrank ℝ E : ℝ) := sq_sqrt hn.le
  have hd : (2*s/h) ^ finrank ℝ E ≤ |e.toBasis.det a| := by
    by_contra! hh'
    obtain ⟨x, hx, hx0, hxn⟩ := exists_short _ _ (by positivity) hh'
    rw [b.ofZLatticeBasis_span ℝ] at hx
    refine (hΓ x hx hx0).not_ge ((mul_le_mul_of_nonneg_right hxn hh.le).trans ?_)
    change 2*s/h*s*h ≤ _
    rw [mul_right_comm, div_mul_cancel₀ _ hh.ne', mul_assoc, ← sq, hs']
  obtain ⟨c, hc, hcd⟩ := dual_basis e a
  have hd' : |e.toBasis.det c| < (h/s) ^ finrank ℝ E := by
    by_contra! hh'
    have := mul_le_mul hh' hd (by positivity) (abs_nonneg _)
    rw [hcd, ← mul_pow, show h / s * (2*s/h) = 2 by field_simp] at this
    exact (one_lt_pow₀ (by norm_num) Module.finrank_pos.ne').not_ge this
  obtain ⟨y, hy, hy0, hyn⟩ := exists_short _ _ (by positivity) hd'
  refine ⟨y, ?_, hy0, hyn.trans (div_mul_cancel₀ _ hs.ne').le⟩
  obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  suffices ∀ z : Γ, ∃ n : ℤ, ⟪∑ i, m i • c i, (z : E)⟫ = n from
    fun z hz => this ⟨z, hz⟩
  intro z
  use ∑ i, m i * b.repr z i
  rw [sum_inner, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hc,
    b.ofZLatticeBasis_repr_apply ℝ, Int.cast_mul]
omit [FiniteDimensional ℝ E] in
private theorem primitive (Γ : Submodule ℤ E) (hs : Submodule.span ℝ (Γ : Set E) = ⊤)
    {y : E} (hd : Dual Γ y) (hy : y ≠ 0) :
    ∃ w, Dual Γ w ∧ ‖w‖ ≤ ‖y‖ ∧ ∃ z ∈ Γ, ⟪w, z⟫ = 1 := by
  let f := innerₛₗ ℝ y
  let H := ((f.toAddMonoidHom).comp Γ.toAddSubgroup.subtype).range.comap (Int.castAddHom ℝ)
  obtain ⟨d, hd'⟩ := IsAddCyclic.exists_generator (α := H)
  obtain ⟨z, hz⟩ := d.property
  change ⟪y, (z : E)⟫ = d.val at hz
  have ha (x : E) (hx : x ∈ Γ) : ∃ m : ℤ, ⟪y, x⟫ = m * (d.val : ℝ) := by
    obtain ⟨n, hn⟩ := hd x hx
    obtain ⟨m, hm⟩ := hd' ⟨n, ⟨⟨x, hx⟩, hn⟩⟩
    refine ⟨m, hn.trans ?_⟩
    have hm' : n = m * d.val := congrArg Subtype.val hm.symm
    exact_mod_cast hm'
  have hd0 : d.val ≠ 0 := by
    intro h
    have : Submodule.span ℝ (Γ : Set E) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun x hx => by
        obtain ⟨m, hm⟩ := ha x hx
        exact show ⟪y, x⟫ = 0 by simp [hm, h]
    exact hy (inner_self_eq_zero.mp (@this y (by simp [hs])))
  have hd1 : 1 ≤ |(d.val : ℝ)| := by exact_mod_cast (show 1 ≤ |d.val| by have := abs_pos.mpr hd0; omega)
  have hd2 : (d.val : ℝ) ≠ 0 := by exact_mod_cast hd0
  refine ⟨(d.val : ℝ)⁻¹ • y, ?_, ?_, z, z.property, by
    rw [real_inner_smul_left, hz, inv_mul_cancel₀ hd2]⟩
  · intro x hx
    obtain ⟨m, hm⟩ := ha x hx
    exact ⟨m, by rw [real_inner_smul_left, hm]; field_simp⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd1)
open Submodule
private def Near (r : ℝ) := ∃ n : ℤ, |r-n| ≤ 1/8
private def Hyp (n : ℕ) (h : ℝ) (Γ : Submodule ℤ E) (x : E) :=
  ∀ y, Dual Γ y → ‖y‖^2 ≤ n * h^2 → Near ⟪y, x⟫
private def Claim (h : ℝ) (n : ℕ) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F], finrank ℝ F = n →
  ∀ (Λ : Submodule ℤ F) (u : F), Hyp n h Λ u →
  ∃ z ∈ Λ, ‖u-z‖^2 * h^2 ≤ (n:ℝ)^3
variable {n : ℕ} {h : ℝ} {Γ : Submodule ℤ E} {x : E}
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem short_sq (hh : 0 < h) {w : E} (hw : ‖w‖ ≤ h) :
    ‖w‖^2 ≤ (↑(n+1 : ℕ):ℝ) * h^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) hw _).trans
    (le_mul_of_one_le_left (by positivity) (by simp))
omit [FiniteDimensional ℝ E] in
private theorem combine (hh : 0 < h) {w : E} (hw : w ≠ 0)
    (ho : ‖(ℝ ∙ w)ᗮ.orthogonalProjectionOnto x‖^2 * h^2 ≤ (n:ℝ)^3)
    (hi : |⟪w, x⟫| * h ≤ (n+1) * ‖w‖) :
    ‖x‖^2 * h^2 ≤ (↑(n+1 : ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have hl : ‖(ℝ ∙ w).orthogonalProjectionOnto x‖ * h ≤ n + 1 := by
    change ‖(ℝ ∙ w).starProjection x‖ * h ≤ _
    rw [starProjection_singleton, RCLike.ofReal_real_eq_id, norm_smul,
      Real.norm_eq_abs, abs_div, id_eq, abs_of_pos (sq_pos_of_pos hpos)]
    field_simp
    rwa [mul_comm ‖w‖]
  rw [norm_sq_eq_add_norm_sq_projection x (ℝ ∙ w), add_mul, ← mul_pow]
  refine (add_le_add (pow_le_pow_left₀ (by positivity) hl _) ho).trans ?_
  push_cast
  nlinarith
private theorem near_small {r : ℝ} (hn : Near r) (hb : |r| ≤ 1/2) : |r| ≤ 1/8 := by
  obtain ⟨m, hm⟩ := hn
  have h : |m| < 1 := by
    have : |(m:ℝ)| < 1 := by rw [abs_le] at hb hm; rw [abs_lt]; constructor <;> linarith
    exact_mod_cast this
  have hm0 : m = 0 := by rw [abs_lt] at h; omega
  simpa [hm0] using hm
private theorem project (hh : 0 < h) (ih : Claim h n) (hn : finrank ℝ E = n+1)
    (hx : Hyp (n+1) h Γ x) {w : E} (hw : w ≠ 0)
    (he : (w ∈ Γ ∧ ‖w‖ * h ≤ 2 * (n+1)) ∨ (∀ z ∈ Γ, ⟪w, z⟫ = 0)) :
    ∃ z ∈ Γ, ‖x-z‖^2 * h^2 ≤ (↑(n+1 : ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have : Fact (finrank ℝ E = n+1) := ⟨hn⟩
  let W := (ℝ ∙ w)ᗮ
  let P := W.orthogonalProjectionOnto
  let Λ := Γ.map (P.toLinearMap.restrictScalars ℤ)
  have h₁ : Hyp n h Λ (P x) := by
    intro u hu hn
    rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
    apply hx u.val _ (hn.trans (by gcongr; omega))
    intro z hz
    rw [← inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hu _ ⟨_, hz, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hb⟩ := ih (finrank_orthogonal_span_singleton hw) _ _ h₁
  change ‖P x - P z‖^2 * _ ≤ _ at hb
  rcases he with ⟨hwΓ, hwh⟩ | he
  · let r := ⟪w, x-z⟫ / ‖w‖^2
    refine ⟨_, Γ.add_mem hz (Γ.smul_mem (round r) hwΓ), combine hh hw ?_ ?_⟩
    · rwa [map_sub, map_add, map_zsmul,
        orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    · have hr : r * ‖w‖^2 = ⟪w, x-z⟫ := div_mul_cancel₀ _ (by positivity)
      rw [← sub_sub, inner_sub_right, ← hr, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
      calc
        _ = |r - (round r : ℝ)| * (‖w‖ * h) * ‖w‖ := by ring
        _ ≤ 1/2 * (2 * (n+1)) * ‖w‖ := by gcongr; exact abs_sub_round r
        _ = _ := by ring
  · refine ⟨_, hz, combine hh hw (by rwa [map_sub]) ?_⟩
    rw [inner_sub_right, he _ hz, sub_zero]
    refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) (by simp))
    by_contra! hbig
    have hne : ⟪w, x⟫ ≠ 0 := by intro h; rw [h, abs_zero, zero_mul] at hbig; exact hpos.asymm hbig
    let t := 1/2 / ⟪w, x⟫
    have hd : Dual Γ (t • w) := fun u hu =>
      ⟨0, by rw [real_inner_smul_left, he _ hu, mul_zero, Int.cast_zero]⟩
    have hs : ‖t • w‖ ≤ h := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      field_simp
      linarith
    have hnear := hx _ hd (short_sq hh hs)
    rw [real_inner_smul_left, div_mul_cancel₀ _ hne] at hnear
    have := near_small hnear (by norm_num)
    norm_num at this
omit [FiniteDimensional ℝ E] in
private theorem residue (hh : 0 < h) (hx : Hyp (n+1) h Γ x)
    {w : E} (hw : Dual Γ w) (hd : |⟪w, x⟫| ≤ 1/8) :
    |⟪w, x⟫| * h ≤ ‖w‖ := by
  by_contra! hbig
  have hd0 : 0 < |⟪w, x⟫| := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hbig) hh.le
  let m := ⌈1/4 / |⟪w, x⟫|⌉
  have hm : 1/4 ≤ m * |⟪w, x⟫| := (div_le_iff₀ hd0).mp (Int.le_ceil _)
  have hm' : m * |⟪w, x⟫| ≤ 1/2 := by
    have : ((m:ℝ)-1) * |⟪w, x⟫| < 1/4 :=
      (lt_div_iff₀ hd0).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))
    linarith
  have hm0 : 0 < (m:ℝ) := pos_of_mul_pos_left (by linarith : 0 < m * |⟪w, x⟫|) hd0.le
  have hd : Dual Γ ((m:ℝ) • w) := by
    intro z hz
    obtain ⟨k, hk⟩ := hw z hz
    use m*k
    rw [real_inner_smul_left, hk, Int.cast_mul]
  have hs : ‖(m:ℝ) • w‖ ≤ h := by
    rw [norm_smul, Real.norm_of_nonneg hm0.le]
    linarith [mul_le_mul_of_nonneg_left hbig.le hm0.le,
      mul_le_mul_of_nonneg_right hm' hh.le]
  have hb := near_small (hx _ hd (short_sq hh hs))
  rw [real_inner_smul_left, abs_mul, abs_of_pos hm0] at hb
  linarith [hb hm']
private theorem interpolate {t a d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : |d| ≤ 1/8) (h₁ : Near (a + t*d)) (h₂ : Near (a + (t-1)*d)) : Near a := by
  obtain ⟨m, hm⟩ := h₁
  have hk : |a+(t-1)*d-m| ≤ 1/8 := near_small (by
      obtain ⟨k, hk⟩ := h₂
      exact ⟨k-m, by rwa [Int.cast_sub, sub_sub_sub_cancel_right]⟩)
    (by rw [abs_le] at *; constructor <;> linarith)
  use m
  rcases le_total d 0 with h|h <;> rw [abs_le] at * <;>
    constructor <;> nlinarith
omit [FiniteDimensional ℝ E] in
private theorem restrict (hx : Hyp (n+1) h Γ x)
    {w z : E} (hw : Dual Γ w) (hs : ‖w‖ ≤ h) (hd : |⟪w, x⟫| ≤ 1/8)
    (hz : z ∈ Γ) (ho : ⟪w, z⟫ = 1) :
    let W := (ℝ ∙ w)ᗮ
    Hyp n h (Γ.comap (W.subtype.restrictScalars ℤ)) (W.orthogonalProjectionOnto x) := by
  intro W u hu hn
  have step (s : ℝ) (k : ℤ) (hk : ⟪(u:E), z⟫ + s = k) (hs' : |s| ≤ 1) :
      Near (⟪(u:E), x⟫ + s*⟪w, x⟫) := by
    rw [← real_inner_smul_left, ← inner_add_left]
    apply hx
    · intro v hv
      obtain ⟨m, hm⟩ := hw v hv
      have hv' : v - m • z ∈ W := mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hm, ho]
        ring)
      obtain ⟨l, hl⟩ := hu ⟨_, hv'⟩ (Γ.sub_mem hv (Γ.smul_mem m hz))
      change ⟪(u:E), v - m • z⟫ = _ at hl
      rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right] at hl
      use l + k*m
      rw [inner_add_left, real_inner_smul_left, hm, Int.cast_add, Int.cast_mul, ← hl, ← hk]
      ring
    · have hsw : ‖s • w‖ ≤ h := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans hs
      have : ⟪w, (u:E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp u.property
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm w, this,
        mul_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add hn (pow_le_pow_left₀ (norm_nonneg _) hsw 2)
  let k := ⌈⟪(u:E), z⟫⌉
  let t := k - ⟪(u:E), z⟫
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.le_ceil _)
  have ht' : t ≤ 1 := sub_le_iff_le_add'.mpr (Int.ceil_lt_add_one _).le
  rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact interpolate ht ht' hd
    (step _ k (by dsimp [t]; ring) (by rwa [abs_of_nonneg ht]))
    (step _ (k-1) (by dsimp [t]; push_cast; ring) (by rw [abs_le]; constructor <;> linarith))
private theorem main (hh : 0 < h) (N : ℕ) : Claim h N := by
  induction N with
  | zero =>
      intro E _ _ _ hn Γ x hx
      have : Subsingleton E := Module.finrank_zero_iff.mp hn
      exact ⟨0, Γ.zero_mem, by simp [Subsingleton.elim x 0]⟩
  | succ n ih =>
      intro E _ _ _ hn Γ x hx
      have : Fact (finrank ℝ E = n+1) := ⟨hn⟩
      have : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hn]; omega)
      by_cases hopen : Submodule.span ℝ (Γ : Set E) ≠ ⊤
      · have horth := mt orthogonal_eq_bot_iff.mp hopen
        obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot horth
        exact project hh ih hn hx hw0 (.inr fun z hz => by
          rw [real_inner_comm]; exact hw z (subset_span hz))
      rw [not_ne_iff] at hopen
      by_cases hΓ : ∀ u ∈ Γ, u ≠ 0 → 2 * finrank ℝ E < ‖u‖ * h
      swap
      · push Not at hΓ
        obtain ⟨u, hu, hu0, hs⟩ := hΓ
        exact project hh ih hn hx hu0 (.inl ⟨hu, by simpa [hn] using hs⟩)
      obtain ⟨y, hd, hy, hys⟩ := short_dual Γ hopen hh hΓ
      obtain ⟨w, hw, hws, z, hz, ho⟩ := primitive Γ hopen hd hy
      have hw0 : w ≠ 0 := by rintro rfl; simp at ho
      have hs := hws.trans hys
      obtain ⟨m, hm⟩ := hx w hw (short_sq hh hs)
      let x' := x - m • z
      have hd : |⟪w, x'⟫| ≤ 1/8 := by
        dsimp [x']
        rwa [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, ho, mul_one]
      have hx' : Hyp (n+1) h Γ x' := by
        intro u hu hs
        obtain ⟨k, hk⟩ := hx _ hu hs
        obtain ⟨l, hl⟩ := hu _ (Γ.smul_mem m hz)
        exact ⟨k-l, by dsimp [x']; rwa [inner_sub_right, hl, Int.cast_sub,
          sub_sub_sub_cancel_right]⟩
      obtain ⟨u, hu, hb⟩ := ih (finrank_orthogonal_span_singleton hw0) _ _
        (restrict hx' hw hs hd hz ho)
      refine ⟨m • z + (u:E), Γ.add_mem (Γ.smul_mem m hz) hu, ?_⟩
      rw [← sub_sub]
      apply combine hh hw0
      · rwa [map_sub, orthogonalProjectionOnto_mem_subspace_eq_self]
      · rw [inner_sub_right, mem_orthogonal_singleton_iff_inner_right.mp u.property, sub_zero]
        exact (residue hh hx' hw hd).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))
private theorem euclidean (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
    (hx : ∀ y, ‖y‖ ≤ H → Dual Γ y → Near ⟪y, x⟫) :
    ∃ z ∈ Γ, ‖z-x‖ ≤ (finrank ℝ E : ℝ)^2 / H := by
  cases subsingleton_or_nontrivial E
  · exact ⟨0, Γ.zero_mem, by rw [Subsingleton.elim x 0, sub_zero, norm_zero]; positivity⟩
  let n : ℝ := finrank ℝ E
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  let h := H / √n
  have he : n * h^2 = H^2 := by
    rw [div_pow, sq_sqrt hn.le]
    field_simp
  have hx' : Hyp (finrank ℝ E) h Γ x := fun y hd hs =>
    hx y ((sq_le_sq₀ (norm_nonneg _) hH.le).mp (hs.trans_eq he)) hd
  obtain ⟨z, hz, hs⟩ := main (by positivity : 0 < h) _ rfl Γ x hx'
  refine ⟨z, hz, ?_⟩
  change ‖z-x‖ ≤ n^2 / H
  rw [norm_sub_rev, le_div_iff₀ hH, ← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow, ← he]
  change _ ≤ n^3 at hs
  linear_combination n * hs
private theorem ellipsoid {F : Type} [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (hs : Function.Surjective T)
    (Γ : Submodule ℤ F) (x : F) (H : ℝ) (hH : 0 < H)
    (hx : ∀ f : Module.Dual ℝ F, (∀ u, f (T u) ≤ H * ‖u‖) →
      (∀ z ∈ Γ, ∃ n : ℤ, f z = n) → Near (f x)) :
    ∃ u, x - T u ∈ Γ ∧ ‖u‖ ≤ (finrank ℝ F : ℝ)^2 / H := by
  let W := T.kerᗮ
  let P := W.orthogonalProjectionOnto
  let S := T.domRestrict W
  have hp (u : E) : S (P u) = T u := by
    have h : u - W.starProjection u ∈ Wᗮ := sub_starProjection_mem_orthogonal u
    rw [orthogonal_orthogonal] at h
    exact (sub_eq_zero.mp (by rw [← map_sub]; exact h) : T u = T (P u)).symm
  have hb : Function.Bijective S := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun w hw => Subtype.ext ?_, ?_⟩
    · exact inner_self_eq_zero.mp (w.property w hw)
    · intro z
      obtain ⟨u, rfl⟩ := hs z
      exact ⟨_, hp u⟩
  let e := (LinearEquiv.ofBijective _ hb).symm
  let Λ := Γ.comap (S.restrictScalars ℤ)
  have he (z : F) : S (e z) = z := e.symm_apply_apply z
  obtain ⟨w, hw, hd⟩ := euclidean Λ (e x) H hH (fun y hy hd => by
    apply hx ((innerₛₗ ℝ y).comp e.toLinearMap)
    · intro u
      change ⟪y, e (T u)⟫ ≤ _
      rw [show e (T u) = P u from hb.1 ((he _).trans (hp u).symm),
        inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    · intro z hz
      exact hd _ (show S (e z) ∈ Γ by rwa [he]))
  refine ⟨((e x - w : W) : E), ?_, ?_⟩
  · change x - S (e x - w) ∈ Γ
    rw [map_sub, he, sub_sub_cancel]
    exact hw
  · change ‖e x - w‖ ≤ _
    rwa [e.finrank_eq, norm_sub_rev]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem dual_dot {K : Type} [Field K] (f : Module.Dual K (ι → K)) (z : ι → K) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ z = f z := by
  have h : ∑ i, z i • Pi.single i (1:K) = z := by ext; simp [Pi.single_apply]
  simpa only [map_sum, map_smul, dotProduct, smul_eq_mul, mul_comm] using congrArg f h
open WithLp
private theorem sup_norm (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
    (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
      (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → Near (y ⬝ᵥ x)) :
    ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H := by
  let Λ := Γ.comap ((WithLp.linearEquiv 2 ℝ _).toLinearMap.restrictScalars ℤ)
  have he (y : EuclideanSpace ℝ ι) (z : ι → ℝ) : ⟪y, toLp 2 z⟫ = y.ofLp ⬝ᵥ z := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  obtain ⟨w, hw, hd⟩ := euclidean Λ (toLp 2 x) H hH (fun y hy hd => by
    rw [he]
    apply hx _ (fun i => (PiLp.norm_apply_le _ _).trans hy)
    intro z hz
    rw [← he]
    exact hd _ hz)
  refine ⟨w.ofLp, hw, ?_⟩
  rw [← finrank_euclideanSpace (𝕜 := ℝ)]
  refine le_trans ?_ hd
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le (w - toLp 2 x))
open Matrix
private theorem complex_ellipsoid {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (T : F →ₗ[ℂ] (ι → ℂ)) (hs : Function.Surjective T)
    (x : ι → ℂ) (H : ℝ) (hH : 0 < H)
    (hx : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ u, ‖p ⬝ᵥ T u‖ ≤ H * ‖u‖) → p ⬝ᵥ x = 0) :
    ∃ u, (∀ i, x i - T u i ∈ gaussian) ∧ ‖u‖ ≤ (2 * Fintype.card ι : ℝ)^2 / H := by
  let Γ := Submodule.pi Set.univ (fun _ : ι => gaussian.toAddSubgroup.toIntSubmodule)
  have hn : (finrank ℝ (ι → ℂ) : ℝ) = 2 * Fintype.card ι := by
    simp [Module.finrank_pi_fintype, mul_comm,
      Module.finrank_eq_card_basis Complex.basisOneI]
  rw [← hn]
  let := InnerProductSpace.rclikeToReal ℂ F
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  apply Exists.imp (fun u h => ⟨fun i => h.1 i trivial, h.2⟩)
    (ellipsoid (T.restrictScalars ℝ) hs Γ x H hH ?_)
  intro f hb hd
  let p := fun i => f.extendRCLike (Pi.single i 1) (𝕜 := ℂ)
  have hp := dual_dot (f.extendRCLike (𝕜 := ℂ))
  rw [← f.re_extendRCLike_apply (𝕜 := ℂ), ← hp, hx p, map_zero]
  · exact ⟨0, by norm_num⟩
  · intro i
    have he : Pi.single i 1 ∈ Γ := by
      intro j _
      change (Pi.single i (1:ℂ) : ι → ℂ) j ∈ gaussian
      rw [Pi.single_apply]
      split
      · exact gaussian.one_mem
      · exact gaussian.zero_mem
    obtain ⟨m, hm⟩ := hd _ he
    obtain ⟨n, hn⟩ := hd (Complex.I • Pi.single i 1) (fun j hj =>
      gaussian.mul_mem I_mem_gaussian (he j hj))
    dsimp [p]
    rw [f.extendRCLike_apply]
    change (↑(f _) : ℂ) - Complex.I * ↑(f (Complex.I • Pi.single i 1)) ∈ _
    rw [hm, hn, Complex.ofReal_intCast, Complex.ofReal_intCast]
    exact gaussian.sub_mem (intCast_mem gaussian _)
      (gaussian.mul_mem I_mem_gaussian (intCast_mem gaussian _))
  · intro u
    rw [hp]
    have ha : ‖f.extendRCLike (T u) (𝕜 := ℂ)‖ ^2 ≤
        H * (‖f.extendRCLike (T u) (𝕜 := ℂ)‖ * ‖u‖) := by
      rw [f.norm_extendRCLike_apply_sq, ← map_smul]
      apply (hb _).trans
      rw [norm_smul, Complex.norm_conj]
    nlinarith [show 0 ≤ H * ‖u‖ by positivity]
private theorem torus (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε)
    (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
      (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
      p ⬝ᵥ y = 0) :
    ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
      ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε := by
  let F := EuclideanSpace ℂ (ι ⊕ κ)
  let L : F →ₗ[ℂ] (ι → ℂ) := ⟨⟨fun u i => u (.inl i), by intros; rfl⟩, by intros; rfl⟩
  let R : F →ₗ[ℂ] (κ → ℂ) := ⟨⟨fun u i => u (.inr i), by intros; rfl⟩, by intros; rfl⟩
  let T := (ε : ℂ) • L + X.mulVecLin.comp ((B : ℂ) • R)
  have ht (u : F) : T u = (ε : ℂ) • L u + X *ᵥ ((B : ℂ) • R u) := rfl
  have hs : Function.Surjective T := by
    intro v
    refine ⟨toLp 2 (Sum.elim ((ε : ℂ)⁻¹ • v) 0), ?_⟩
    change (ε : ℂ) • (ε : ℂ)⁻¹ • v + X *ᵥ ((B : ℂ) • 0) = v
    rw [smul_inv_smul₀ (by exact_mod_cast hε.ne'), smul_zero, mulVec_zero, add_zero]
  let H := 100 * ((Fintype.card ι : ℝ)+1)^3
  have hH : 0 < H := by positivity
  obtain ⟨u, hu, hd⟩ := complex_ellipsoid T hs y H hH (by
    intro p hp hb
    apply hy p hp
    · intro i
      let v : F := PiLp.single 2 (.inl i) 1
      have hl : L v = Pi.single i 1 := by
        funext j
        change v (.inl j) = _
        simp [v, PiLp.single_apply, Pi.single_apply]
      have hr : R v = 0 := by
        funext j
        change v (.inr j) = 0
        simp [v]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single, norm_one], mul_one] at hb
      simpa only [ht, hl, hr, smul_zero, mulVec_zero, add_zero, dotProduct_smul,
        dotProduct_single, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le] using hb
    · intro j
      let v : F := PiLp.single 2 (.inr j) 1
      have hl : L v = 0 := by
        funext i
        change v (.inl i) = 0
        simp [v]
      have hr : R v = Pi.single j 1 := by
        funext i
        change v (.inr i) = _
        simp [v, PiLp.single_apply, Pi.single_apply]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single, norm_one], mul_one] at hb
      simpa only [ht, hl, hr, smul_zero, zero_add, dotProduct_mulVec, dotProduct_smul,
        dotProduct_single, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le] using hb)
  have hd' : ‖u‖ ≤ 1 := by
    refine hd.trans ((div_le_one hH).mpr ?_)
    dsimp [H]
    nlinarith [show (0:ℝ) ≤ (Fintype.card ι : ℝ)^3 by positivity]
  refine ⟨(B : ℂ) • R u, fun j => ?_, fun i => ⟨_, hu i, ?_⟩⟩
  · rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]
    exact mul_le_of_le_one_right hB.le ((PiLp.norm_apply_le u (.inr j)).trans hd')
  · rw [ht, Pi.add_apply, sub_sub_sub_cancel_left, add_sub_cancel_right, Pi.smul_apply,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le ((PiLp.norm_apply_le u (.inl i)).trans hd')
end TransferProof
theorem TransferLaws.assemblyStep : TransferLaws where
  euclidean := TransferProof.euclidean
  real := TransferProof.sup_norm
  torus := TransferProof.torus
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Compiler
open scoped Matrix
namespace Samples
public def Resolves {B S : Type} [Fintype B] [Fintype S]
    (d : ℕ) (h : ℝ) (W : S → B → ℂ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ z : B → ℂ, (∀ b, ‖z b‖ ≤ Real.exp t) →
    ∃ a : S → ℂ,
      (∑ i, ‖a i‖) ≤ Real.exp (h + Fintype.card B * (d : ℝ) * t) ∧
      ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
        MvPolynomial.eval z p = ∑ i, a i * MvPolynomial.eval (W i) p
public def Covered {B S : Type} (d : ℕ) (g : ℝ) (W : S → B → ℂ) : Prop :=
  ∃ G : Type, ∃ _ : Fintype G, (Fintype.card G : ℝ) ≤ g ∧
    ∃ (M : G → Matrix B (Fin d) ℂ) (c : G → B → ℂ),
      ∀ i, ∃ (j : G) (z : Fin d → ℂ), W i = M j *ᵥ z + c j
end Samples
section Expansion
variable {S B V U : Type} {W : S → B → ℂ}
public structure Expansion (W : S → B → ℂ) (V U : Type) where
  Tag : Type
  [finiteTag : Fintype Tag]
  aux : Tag → Matrix S S ℂ
  respect : ∀ t i j, aux t i j ≠ 0 → W i = W j
  ker : Tag → Matrix V U (MvPolynomial B ℂ)
public instance _mtInst_5 : {S B : Type} → {W : S → B → ℂ} → {V U : Type} → (self : OAI.NumberTheory.Transcendence.Compiler.Expansion W V U) → Fintype.{0} self.Tag := @_root_.OAI.NumberTheory.Transcendence.Compiler.Expansion.finiteTag
public def Expansion.mat (E : Expansion W V U) : Matrix (S × V) (S × U) ℂ :=
  Matrix.of fun i j =>
    ∑ t, E.aux t i.1 j.1 * MvPolynomial.eval (W i.1) (E.ker t i.2 j.2)
public def Expansion.LowDeg (E : Expansion W V U) (d : ℕ) : Prop :=
  ∀ t i j, (E.ker t i j).totalDegree ≤ d
open Classical in
public def Plays {R : Type} [Semiring R] [Fintype V]
    (A : Matrix (S × V) (S × U) R) (i : S) (x : V → R) (j : S) (y : U → R) : Prop :=
  ∀ k u, ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0
public def powMon {σ R : Type} [CommMonoid R] (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun j n => (x j)^n)
public def ev₂ {σ τ R : Type} [CommMonoid R] (a : V → σ →₀ ℕ) (b : U → τ →₀ ℕ)
    (x : σ → R) (y : τ → R) (i : V × U) : R :=
  powMon (a i.1) x * powMon (b i.2) y
public def Spans {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ m : σ →₀ ℕ, Finsupp.degree m ≤ d → ∃ i, a i = m
public def BoundedDeg {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ i, Finsupp.degree (a i) ≤ d
public def Reads {H Y Y' M M' : Type} [Fintype Y'] [Fintype M']
    (A : Matrix (S × Y' × M') (S × Y × M) ℂ)
    (y' : Y' → H →₀ ℕ) (m' : M' → B ⊕ H →₀ ℕ)
    (y : Y → H →₀ ℕ) (m : M → B ⊕ H →₀ ℕ)
    (i : S) (w : B → ℂ) : Prop :=
  ∀ v x t, Plays A i (ev₂ y' m' v (Sum.elim x t)) i (ev₂ y m t (Sum.elim (x - w) v))
end Expansion
public structure Setup where
  B : Type
  H : Type
  I : Type
  [finB : Fintype B]
  [finH : Fintype H]
  [finI : Fintype I]
  k : ℕ
  Λ : ℝ
  L : ℝ
public instance _mtInst_6 : (self : OAI.NumberTheory.Transcendence.Compiler.Setup) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Compiler.Setup.finB
public instance _mtInst_7 : (self : OAI.NumberTheory.Transcendence.Compiler.Setup) → Fintype.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Compiler.Setup.finH
public instance _mtInst_8 : (self : OAI.NumberTheory.Transcendence.Compiler.Setup) → Fintype.{0} self.I := @_root_.OAI.NumberTheory.Transcendence.Compiler.Setup.finI
namespace Setup
variable (s : Setup)
public def b := Fintype.card s.B
public def h := Fintype.card s.H
public structure Valid : Prop where
  pos : 0 < s.b
  idle : Nonempty s.I
  slack : 100 + (s.b : ℝ) + (s.h : ℝ) ≤ s.Λ
  size : s.Λ ^ 100 ≤ Real.log s.k
  length : 10 * ((s.k : ℝ) ^ (s.b + 1) + Real.log (Fintype.card s.I)) ≤ s.L
public def R : ℝ := s.Λ ^ 10
public def cost : ℝ := s.R ^ 100
public def budget : ℝ :=
  Real.exp (-(s.Λ ^ 12)) * Fintype.card s.I * (s.k : ℝ) ^ (2 * (s.b + s.h))
public def degree : ℕ := 4 * (s.b + s.h) * s.k
variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
public structure Terminal {D : Type} {W : S → D → ℂ} (E : Expansion W (Y' × M') (Y × M)) : Prop where
  sectors :
    (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b
  slopeIn : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  slopeOut : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  kernel : ∃ n : ℕ, (n : ℝ) ≤ Real.exp s.Λ * s.k ∧ E.LowDeg n
  alphabet : Real.log (Fintype.card E.Tag) ^ 4 ≤ Real.log s.k
  planes : ∃ d ≤ s.b, ∃ g : ℝ,
    g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k) ∧
    Samples.Covered d g W
public structure Demonstration (A : Matrix (S × Y' × M') (S × Y × M) ℂ) (q : ℝ) where
  y' : Y' → s.H →₀ ℕ
  m' : M' → s.B ⊕ s.H →₀ ℕ
  y : Y → s.H →₀ ℕ
  m : M → s.B ⊕ s.H →₀ ℕ
  states : Spans s.degree y
  memory : Spans s.degree m
  J : Type
  [finJ : Fintype J]
  pick : s.I × J → S
  inj : Function.Injective pick
  sample : s.I → J → s.B → ℂ
  solves : ∀ i, Samples.Resolves s.degree q (sample i)
  action : ∀ i j, Reads A y' m' y m (pick (i, j)) (sample i j)
  size : ∀ i j l, ‖sample i j l‖ ≤ Real.exp (q / s.k)
  sufficient : 0 ≤ q
  widths :
    ∃ d : ℕ, (s.k : ℝ) * d ≤ q ∧ BoundedDeg d y' ∧ BoundedDeg d m'
  sectors : (Fintype.card S : ℝ) ≤ Real.exp q
  stateIn : (Fintype.card Y : ℝ) ≤ Real.exp q
  stateOut : (Fintype.card Y' : ℝ) ≤ Real.exp q
  memIn : (Fintype.card M : ℝ) ≤ Real.exp q
  memOut : (Fintype.card M' : ℝ) ≤ Real.exp q
public instance _mtInst_9 : {s : OAI.NumberTheory.Transcendence.Compiler.Setup} → {S Y M Y' M' : Type} → [inst : Fintype.{0} S] → [inst_1 : Fintype.{0} Y] → [inst_2 : Fintype.{0} M] → [inst_3 : Fintype.{0} Y'] → [inst_4 : Fintype.{0} M'] → {A : Matrix.{0, 0, 0} (Prod.{0, 0} S (Prod.{0, 0} Y' M')) (Prod.{0, 0} S (Prod.{0, 0} Y M)) ℂ} → {q : ℝ} → (self : s.Demonstration A q) → Fintype.{0} self.J := @_root_.OAI.NumberTheory.Transcendence.Compiler.Setup.Demonstration.finJ
public def threshold (q : ℝ) : ℝ := s.R ^ 101 * (s.L + q)
end Setup
end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Recipe.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Compiler
open scoped Matrix
public inductive Cmd (M R W : Type)
  | read (j : M) (r : R)
  | write (j : M) (w : W)
  | shift (j : M)
  | scale (j : M)
namespace Cmd
variable {M R W H : Type} {K : Type*}
public def Station : Cmd M R W → Prop
  | .read .. => True
  | .write .. => True
  | _ => False
open Classical in
public def act [Semiring K] (cmd : Cmd M R W)
    (r : R → (H → K) → K) (w : W → H → K) (a : K)
    (y : H → K) (m : M → K) : (H → K) × (M → K) :=
  match cmd with
  | .read j t =>
      (y, fun i => if i = j then m i + a * r t y else m i)
  | .write j t =>
      (fun h => y h + (a * m j) * w t h, m)
  | .shift j =>
      (y, fun i => if i = j then m i + a else m i)
  | .scale j =>
      (y, fun i => if i = j then a * m i else m i)
public def exec [Semiring K] (c : ℕ → Cmd M R W)
    (r : R → (H → K) → K) (w : W → H → K) (a : ℕ → K) :
    ℕ → (H → K) → (M → K) → (H → K) × (M → K)
  | 0, y, m => (y, m)
  | n+1, y, m =>
      let z := (c n).act r w (a n) y m
      exec c r w a n z.1 z.2
end Cmd
section Decode
variable {B H R W : Type} [Fintype R] [Fintype W]
public def DecodesRead (L : Matrix (B ⊕ H) R ℂ) (d : B ⊕ H → ℂ)
    (r : R → (H → ℂ) → ℂ) (z : B → ℂ) : Prop :=
  ∀ y, L *ᵥ (fun i => r i y) + d = Sum.elim z y
open Classical in
public def DecodesWrite (L : Matrix H W ℂ) (w : W → H → ℂ) : Prop :=
  ∀ j h, ∑ i, L j i * w i h = if h = j then 1 else 0
public def Programmable (c : ℕ → Cmd (B ⊕ H) R W) (len : ℕ) : Prop :=
  ∀ (Lr : Matrix (B ⊕ H) R ℂ) (d : B ⊕ H → ℂ)
    (Lw : Matrix H W ℂ) (E : ℝ), 1 ≤ E →
    (∀ i j, ‖Lr i j‖ ≤ E) →
    (∀ i, ‖d i‖ ≤ E) →
    (∀ i j, ‖Lw i j‖ ≤ E) →
    ∃ a : ℕ → ℂ,
      (∀ n, ‖a n‖ ≤ 2 * E) ∧
      (∀ n, (c n).Station → a n = 1) ∧
      ∀ r w z, DecodesRead Lr d r z → DecodesWrite Lw w →
      ∀ y x t, Cmd.exec c r w a len y (Sum.elim x t) =
        (t, Sum.elim (x - z) y)
end Decode
public structure Recipe (B H R W : Type) [Fintype B] [Fintype H] [Fintype R] [Fintype W] where
  len : ℕ
  cmds : ℕ → Cmd (B ⊕ H) R W
  short : len ≤
    100 * (Fintype.card B + Fintype.card H) * (Fintype.card R + Fintype.card W + 1)
  works : Programmable cmds len
public class HasRecipes : Prop where
  make (B H R W : Type) [Fintype B] [Fintype H] [Fintype R] [Fintype W] :
    Nonempty B → Nonempty (Recipe B H R W)
end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MumfordTate.L.Tape ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open scoped Kronecker
variable {K L X Y : Type}
public def msteps [Semiring K] {V : ℕ → Type} [∀ i, Fintype (V i)]
    [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) :
    ∀ s : ℕ, Matrix (V s) (V 0) K
  | 0 => 1
  | i+1 => A i * msteps A i
public def shiftMatrix [Semiring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  Matrix.of fun i j => (j.val.choose i.val : K) * x ^ (j.val - i.val)
public def trim [Ring K] (p q : ℕ) (x : K) : Matrix (Fin p) (Fin q) K :=
  shiftMatrix p p (-x) * shiftMatrix p q x
public def conv [Semiring K] (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin p × Y) (Fin q × X) K :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val
    then PowerSeries.coeff (i.1.val - j.1.val) (F i.2 j.2)
    else 0
public structure Tape (K : Type) where
  depth : ℕ
  size : ℕ → ℕ
  center : ℕ → ℕ → K
namespace Tape
variable (t : Tape K)
public def map (f : K → L) : Tape L :=
  ⟨t.depth, t.size, fun i j => f (t.center i j)⟩
public abbrev len (m j : ℕ) : ℕ :=
  Nat.casesOn j m (fun e => (t.size e) * m)
@[simp] theorem len_zero (m : ℕ) : t.len m 0 = m := rfl
theorem len_succ (m j : ℕ) : t.len m (j+1) = t.size j * m := rfl
variable [Ring K]
public def shifts (m i : ℕ) :
    ∀ j : ℕ, Matrix (Fin m) (Fin (t.len m j)) K
  | 0 => (1 : Matrix (Fin m) (Fin m) K)
  | j+1 => shifts m i j *
      trim (t.len m j) (t.len m (j+1)) (t.center i j)
public def sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    Matrix (Fin m × Y) (Fin m × X) K :=
  ((t.shifts m i t.depth) ⊗ₖ (1 : Matrix Y Y K)) *
    conv (t.len m t.depth) m F
public def exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    Matrix (Fin m × V stages) (Fin m × V 0) K :=
  msteps (V := fun i => Fin m × V i)
    (fun i => t.sandwich m i (F i)) stages
end Tape
public def layout {I J P Q : Type}
    (A : Matrix (I × X × P) (J × Y × Q) K) :
    Matrix ((I × X) × P) ((J × Y) × Q) K :=
  A.submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
public abbrev Steps (S M : ℕ → Type) (K : Type) :=
  ∀ i, Matrix (S (i+1) × M (i+1)) (S i × M i) K
public def Tape.gate [Ring K] (t : Tape K) (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    Matrix ((Fin m × S stages) × M stages) ((Fin m × S 0) × M 0) K :=
  layout (t.exec m stages (V := fun i => S i × M i) F)
variable [Ring K] [Ring L] (f : K →+* L)
theorem map_msteps {V : ℕ → Type} [∀ i, Fintype (V i)] [DecidableEq (V 0)]
    (A : ∀ i, Matrix (V (i+1)) (V i) K) (s : ℕ) :
    (msteps A s).map f = msteps (fun i => (A i).map f) s := by
  induction s with
  | zero => rw [msteps, msteps, Matrix.map_one _ (map_zero f) (map_one f)]
  | succ s ih => rw [msteps, msteps, Matrix.map_mul, ih]
theorem map_tensor {U W : Type} (A : Matrix X Y K) (B : Matrix U W K) :
    (A ⊗ₖ B).map f = (A.map f) ⊗ₖ (B.map f) := by
  ext i j
  exact map_mul f _ _
theorem map_conv (p q : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (conv p q F).map f = conv p q (F.map (PowerSeries.map f)) := by
  ext i j
  simp only [conv, Matrix.map_apply, Matrix.of_apply, PowerSeries.coeff_map]
  split
  · rfl
  · exact map_zero f
theorem map_shiftMatrix (p q : ℕ) (x : K) :
    (shiftMatrix p q x).map f = shiftMatrix p q (f x) := by
  ext i j
  simp only [shiftMatrix, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_natCast]
theorem map_trim (p q : ℕ) (x : K) :
    (trim p q x).map f = trim p q (f x) := by
  rw [trim, trim, Matrix.map_mul, map_shiftMatrix, map_shiftMatrix, map_neg]
namespace Tape
variable (t : Tape K)
theorem map_shifts (m i j : ℕ) :
    (t.shifts m i j).map f = (t.map f).shifts m i j := by
  induction j with
  | zero =>
    rw [shifts, shifts]
    exact Matrix.map_one f (map_zero f) (map_one f)
  | succ j ih =>
    rw [shifts, shifts, Matrix.map_mul, ih, map_trim]
    rfl
theorem map_sandwich [Fintype Y] [DecidableEq Y]
    (m i : ℕ) (F : Matrix Y X (PowerSeries K)) :
    (t.sandwich m i F).map f =
      (t.map f).sandwich m i (F.map (PowerSeries.map f)) := by
  rw [sandwich, sandwich, Matrix.map_mul, map_tensor,
    Matrix.map_one f (map_zero f) (map_one f), map_shifts, map_conv]
  rfl
theorem map_exec (m stages : ℕ)
    {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, Matrix (V (i+1)) (V i) (PowerSeries K)) :
    (t.exec m stages F).map f =
      (t.map f).exec m stages (fun i => (F i).map (PowerSeries.map f)) := by
  simp only [exec, map_msteps, map_sandwich]
theorem map_gate (m stages : ℕ)
    (F : Steps S M (PowerSeries K)) :
    (t.gate m stages F).map f =
      (t.map f).gate m stages (fun i => (F i).map (PowerSeries.map f)) :=
  congrArg layout (t.map_exec f m stages (V := fun i => S i × M i) F)
end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Actions ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Compiler
open scoped Matrix Kronecker
open MumfordTate.L (msteps)
variable {S B U V T : Type}
namespace Plays
variable {R : Type} [Semiring R] [Fintype V]
variable {A : Matrix (S × V) (S × U) R}
  {i j : S} {x : V → R} {y : U → R}
theorem one [DecidableEq (S × V)] (i : S) (x : V → R) :
    Plays 1 i x i x := by
  classical
  intro k u
  by_cases e : i = k <;>
    simp [Matrix.one_apply, e]
theorem coeff [DecidableEq S] (h : Plays A i x j y) (k : S) (u : U) :
    ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0 := by
  by_cases e : j = k <;> simpa only [e, ite_true, ite_false] using h k u
theorem mul [Fintype S] [Fintype U]
    {D : Matrix (S × U) (S × T) R} {k : S} {z : T → R}
    (h : Plays A i x j y) (g : Plays D j y k z) :
    Plays (A * D) i x k z := by
  classical
  intro l t
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp only [← mul_assoc, ← Finset.sum_mul, h.coeff, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using g l t
theorem of_block (M : Matrix V U R)
    (diag : ∀ v u, A (i,v) (j,u) = M v u)
    (zero : ∀ k, j ≠ k → ∀ v u, A (i,v) (k,u) = 0)
    (act : x ᵥ* M = y) :
    Plays A i x j y := by
  intro k u
  split_ifs with h
  · subst k
    simp only [diag]
    exact congrFun act u
  · simp only [zero k h, mul_zero, Finset.sum_const_zero]
theorem lift {S' : Type} (h : Plays A i x j y)
    (f : S → S') (hf : Function.Injective f)
    {C : Matrix (S' × V) (S' × U) R}
    (diag : ∀ k v u, C (f i,v) (f k,u) = A (i,v) (k,u))
    (zero : ∀ k ∉ Set.range f, ∀ v u, C (f i,v) (k,u) = 0) :
    Plays C (f i) x (f j) y := by
  intro k u
  by_cases hk : k ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hk
    classical
    simp only [diag, h.coeff]
    split_ifs <;> grind
  · have : f j ≠ k := fun h => hk ⟨j, h⟩
    simp only [zero k hk, mul_zero, Finset.sum_const_zero, if_neg this]
theorem kron [DecidableEq S] (i : S) (M : Matrix V U R) (act : x ᵥ* M = y) :
    Plays ((1 : Matrix S S R) ⊗ₖ M) i x i y :=
  of_block M (by simp [Matrix.kroneckerMap_apply])
    (by intro k h; simp [Matrix.kroneckerMap_apply, h]) act
end Plays
section Chain
variable [Fintype S]
  {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (S × X 0)]
theorem plays_msteps_cmd
    {K : Type} [Semiring K] {H M R W : Type}
    {A : ∀ i, Matrix (S × X (i+1)) (S × X i) K}
    {c : ℕ → Cmd M R W} {r : R → (H → K) → K} {w : W → H → K}
    {a : ℕ → K} {n : ℕ} {s : S}
    {e : ∀ i, (H → K) × (M → K) → X i → K}
    (h : ∀ i < n, ∀ y m, Plays (A i) s (e (i+1) (y,m)) s
      (e i ((c i).act r w (a i) y m))) (y m) :
    Plays (msteps (V := fun i => S × X i) A n)
      s (e n (y,m)) s (e 0 (Cmd.exec c r w a n y m)) := by
  induction n generalizing y m with
  | zero =>
    rw [msteps, Cmd.exec]
    exact Plays.one _ _
  | succ n ih =>
    rw [msteps, Cmd.exec]
    exact (h n (Nat.lt_succ_self n) y m).mul
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) _ _)
end Chain
section Reads
variable [Fintype S]
  {Y M : ℕ → Type} [∀ i, Fintype (Y i)] [∀ i, Fintype (M i)]
  [DecidableEq (S × Y 0 × M 0)]
theorem reads_msteps_cmd
    {H R W : Type}
    {A : ∀ i, Matrix (S × Y (i+1) × M (i+1)) (S × Y i × M i) ℂ}
    {c : ℕ → Cmd (B ⊕ H) R W} {r : R → (H → ℂ) → ℂ} {w : W → H → ℂ}
    {a : ℕ → ℂ} {n : ℕ} {s : S} {z : B → ℂ}
    {b : ∀ i, Y i → H →₀ ℕ} {d : ∀ i, M i → B ⊕ H →₀ ℕ}
    (h : ∀ i < n, ∀ y m,
      let p := (c i).act r w (a i) y m
      Plays (A i) s (ev₂ (b (i+1)) (d (i+1)) y m) s (ev₂ (b i) (d i) p.1 p.2))
    (act : ∀ y x t, Cmd.exec c r w a n y (Sum.elim x t) =
      (t, Sum.elim (x - z) y)) :
    Reads (msteps (V := fun i => S × Y i × M i) A n)
      (b n) (d n) (b 0) (d 0) s z := by
  intro y x t
  have := plays_msteps_cmd (X := fun i => Y i × M i) (c := c) (r := r) (w := w)
    (a := a) (e := fun i p => ev₂ (b i) (d i) p.1 p.2) h y (Sum.elim x t)
  rw [act] at this
  exact this
end Reads
section Poly
variable {σ τ : Type} {n d : ℕ}
open PolyAction
theorem Spans.mono {a : U → σ →₀ ℕ} (h : Spans d a) (le : n ≤ d) :
    Spans n a := fun m hm => h m (hm.trans le)
theorem Spans.mon (le : n ≤ d) : Spans n (Mon.val (σ := σ) (d := d)) :=
  fun m hm => ⟨⟨m, hm.trans le⟩, rfl⟩
theorem BoundedDeg.mono {a : U → σ →₀ ℕ} (h : BoundedDeg d a) (le : d ≤ n) :
    BoundedDeg n a := fun i => (h i).trans le
theorem BoundedDeg.mon (le : d ≤ n) : BoundedDeg n (Mon.val (σ := σ) (d := d)) :=
  fun i => i.le.trans le
theorem ev₂_mon {K : Type} [CommMonoid K] (y : σ → K) (m : τ → K)
    (i : Mon σ n × Mon τ d) :
    ev₂ Mon.val Mon.val y m i = evalVec n y i.1 * evalVec d m i.2 := rfl
end Poly
public structure Kernel (B V U : Type) where
  Tag : Type
  [finTag : Fintype Tag]
  ker : Tag → Matrix V U (MvPolynomial B ℂ)
public instance _mtInst_4 : {B V U : Type} → (self : OAI.NumberTheory.Transcendence.Compiler.Kernel B V U) → Fintype.{0} self.Tag := @_root_.OAI.NumberTheory.Transcendence.Compiler.Kernel.finTag
public def Expands (W : S → B → ℂ) (K : Kernel B V U)
    (A : Matrix (S × V) (S × U) ℂ) : Prop :=
  ∃ aux : K.Tag → Matrix S S ℂ,
    (∀ t i j, aux t i j ≠ 0 → W i = W j) ∧
    ∀ i j v u, A (i,v) (j,u) =
      ∑ t, aux t i j * MvPolynomial.eval (W i) (K.ker t v u)
variable {W : S → B → ℂ} {K : Kernel B V U}
public def Expansion.kernel (E : Expansion W V U) : Kernel B V U :=
  ⟨E.Tag, E.ker⟩
theorem Expansion.expands (E : Expansion W V U) :
    Expands W E.kernel E.mat :=
  ⟨E.aux, E.respect, fun _ _ _ _ => rfl⟩
namespace Kernel
public def LowDeg (K : Kernel B V U) (d : ℕ) : Prop :=
  ∀ t v u, (K.ker t v u).totalDegree ≤ d
public def size (K : Kernel B V U) : ℕ := Fintype.card K.Tag
theorem LowDeg.mono {n m : ℕ} (h : K.LowDeg n) (le : n ≤ m) : K.LowDeg m :=
  fun t v u => (h t v u).trans le
public def mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) : Kernel B V T where
  Tag := K.Tag × L.Tag
  ker t := K.ker t.1 * L.ker t.2
@[simp] theorem size_mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) :
    (K.mul L).size = K.size * L.size :=
  Fintype.card_prod _ _
theorem LowDeg.mul [Fintype U] {L : Kernel B U T} {m n : ℕ}
    (h : K.LowDeg m) (g : L.LowDeg n) :
    (K.mul L).LowDeg (m+n) := by
  rintro ⟨t, s⟩ v u
  change ((K.ker t * L.ker s) v u).totalDegree ≤ m+n
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum ..).trans (Finset.sup_le ?_)
  exact fun i _ => (MvPolynomial.totalDegree_mul ..).trans
    (Nat.add_le_add (h t v i) (g s i u))
public def single (p : Matrix V U (MvPolynomial B ℂ)) : Kernel B V U where
  Tag := Unit
  ker _ := p
@[simp] theorem size_single (p : Matrix V U (MvPolynomial B ℂ)) :
    (single p).size = 1 := Fintype.card_unit
public def constant (B : Type) (M : Matrix V U ℂ) : Kernel B V U :=
  single (M.map MvPolynomial.C)
@[simp] theorem size_constant (B : Type) (M : Matrix V U ℂ) :
    (constant B M).size = 1 := size_single _
theorem constant_lowDeg (B : Type) (M : Matrix V U ℂ) :
    (constant B M).LowDeg 0 := by
  intro _ i j
  exact le_of_eq (MvPolynomial.totalDegree_C _)
end Kernel
namespace Expands
variable {A : Matrix (S × V) (S × U) ℂ}
theorem expansion (h : Expands W K A) :
    ∃ E : Expansion W V U, E.mat = A ∧ E.kernel = K := by
  obtain ⟨aux, h, g⟩ := h
  refine ⟨⟨_,aux,h,K.ker⟩, ?_, rfl⟩
  ext ⟨i, v⟩ ⟨j, u⟩
  exact (g i j v u).symm
theorem mul [Fintype S] [Fintype U]
    {D : Matrix (S × U) (S × T) ℂ} {L : Kernel B U T}
    (h : Expands W K A) (g : Expands W L D) :
    Expands W (K.mul L) (A * D) := by
  obtain ⟨a, ra, ha⟩ := h
  obtain ⟨d, rd, hd⟩ := g
  refine ⟨fun t => a t.1 * d t.2, ?_, ?_⟩
  · rintro ⟨t, s⟩ i j h
    change (a t * d s) i j ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ra t i l (left_ne_zero_of_mul h)).trans
      (rd s l j (right_ne_zero_of_mul h))
  intro i j v u
  change _ = ∑ t : K.Tag × L.Tag, (a t.1 * d t.2) i j *
    MvPolynomial.eval (W i) ((K.ker t.1 * L.ker t.2) v u)
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ha, hd, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => ?_))
  by_cases e : a t i l = 0
  · simp only [e, zero_mul]
  · rw [← ra t i l e]
    ring
theorem single (p : Matrix V U (MvPolynomial B ℂ)) (a : Matrix S S ℂ)
    (ha : ∀ i j, a i j ≠ 0 → W i = W j)
    (eq : ∀ i j v u, A (i, v) (j, u) = a i j * MvPolynomial.eval (W i) (p v u)) :
    Expands W (Kernel.single p) A := by
  refine ⟨fun _ => a, fun _ => ha, fun i j v u => ?_⟩
  rw [eq]
  change _ = ∑ _ : Unit, a i j * MvPolynomial.eval (W i) (p v u)
  simp
theorem kron (M : Matrix V U ℂ) (a : Matrix S S ℂ)
    (ha : ∀ i j, a i j ≠ 0 → W i = W j) :
    Expands W (Kernel.constant B M) (a ⊗ₖ M) :=
  single _ a ha (by simp [Matrix.kroneckerMap_apply])
theorem one [DecidableEq V] [DecidableEq (S × V)] :
    Expands W (Kernel.constant B (1 : Matrix V V ℂ)) 1 := by
  classical
  apply single _ (1 : Matrix S S ℂ)
  · simp +contextual [Matrix.one_apply]
  intro i j v u
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
end Expands
section Family
variable {X : Type} [Fintype X] {F : X → Kernel B V U}
public def Kernel.union (F : X → Kernel B V U) : Kernel B V U where
  Tag := Σ x, (F x).Tag
  ker t := (F t.1).ker t.2
theorem Kernel.size_union (F : X → Kernel B V U) :
    (union F).size = ∑ x, (F x).size := Fintype.card_sigma
theorem Kernel.lowDeg_union {d : ℕ} (h : ∀ x, (F x).LowDeg d) :
    (Kernel.union F).LowDeg d := fun t => h t.1 t.2
theorem Expands.sum {A : X → Matrix (S × V) (S × U) ℂ}
    (h : ∀ x, Expands W (F x) (A x)) :
    Expands W (Kernel.union F) (∑ x, A x) := by
  choose a ha he using h
  refine ⟨fun t => a t.1 t.2, fun t => ha t.1 t.2, fun i j v u => ?_⟩
  change _ = ∑ t : Σ x, (F x).Tag, a t.1 t.2 i j *
    MvPolynomial.eval (W i) ((F t.1).ker t.2 v u)
  simp only [Fintype.sum_sigma, Matrix.sum_apply, he]
theorem Expands.zero : Expands W K 0 :=
  ⟨fun _ => 0, by simp, by simp⟩
theorem Expands.union {x : X} {A : Matrix (S × V) (S × U) ℂ}
    (h : Expands W (F x) A) :
    Expands W (Kernel.union F) A := by
  classical
  have g (y : X) : Expands W (F y) (if x = y then A else 0) := by
    split
    · subst y; exact h
    · exact .zero
  simpa using Expands.sum g
end Family
section Chain
variable {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (X 0)]
public def Kernel.chain (f : ∀ i, Kernel B (X (i+1)) (X i)) : ∀ n, Kernel B (X n) (X 0)
  | 0 => Kernel.constant B 1
  | n+1 => (f n).mul (chain f n)
variable {f : ∀ i, Kernel B (X (i+1)) (X i)}
theorem Kernel.chain_lowDeg {d n : ℕ} (h : ∀ i < n, (f i).LowDeg d) :
    (chain f n).LowDeg (n * d) := by
  induction n with
  | zero => rw [chain, zero_mul]; exact constant_lowDeg _ _
  | succ n ih =>
    rw [chain, Nat.succ_mul, Nat.add_comm (n * d)]
    exact (h n (Nat.lt_succ_self n)).mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
theorem Kernel.size_chain (f : ∀ i, Kernel B (X (i+1)) (X i)) (n : ℕ) :
    (chain f n).size = ∏ i ∈ Finset.range n, (f i).size := by
  induction n with
  | zero => simp [chain]
  | succ n ih => rw [chain, size_mul, ih, Finset.prod_range_succ, Nat.mul_comm]
theorem Kernel.size_chain_le {n : ℕ} {h : ℝ} (g : ∀ i < n, ((f i).size : ℝ) ≤ Real.exp h) :
    ((chain f n).size : ℝ) ≤ Real.exp (n * h) := by
  rw [size_chain, Nat.cast_prod, Real.exp_nat_mul]
  exact le_trans (Finset.prod_le_prod (by intros; positivity)
    (fun i hi => g i (Finset.mem_range.mp hi))) (by simp)
theorem expands_msteps [Fintype S] [DecidableEq (S × X 0)]
    {A : ∀ i, Matrix (S × X (i+1)) (S × X i) ℂ} {n : ℕ}
    (h : ∀ i < n, Expands W (f i) (A i)) :
    Expands W (Kernel.chain f n) (msteps (V := fun i => S × X i) A n) := by
  induction n with
  | zero => rw [Kernel.chain, msteps]; exact .one
  | succ n ih =>
    rw [Kernel.chain, msteps]
    exact (h n (Nat.lt_succ_self n)).mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
end Chain
end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Packing ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Compiler
open MatrixApprox
open scoped Kronecker
variable {K X B W : Type}
section Warp
variable {A C A' C' : Type} [Fintype A] [Fintype C] [Semiring K]
public def warp (L : Matrix C' C K) (R : Matrix A A' K)
    (T : Matrix (C × B) (A × W) K) :
    Matrix (C' × B) (A' × W) K :=
  Matrix.of fun cb aw =>
    ∑ i, ∑ j, L cb.1 i * T (i,cb.2) (j,aw.2) * R j aw.1
variable (L : Matrix C' C K) (R : Matrix A A' K)
  (T : Matrix (C × B) (A × W) K)
theorem warp_apply (cb aw) :
    warp L R T cb aw =
      ∑ i, ∑ j, L cb.1 i * T (i,cb.2) (j,aw.2) * R j aw.1 := rfl
theorem warp_eq_kron [Fintype B] [Fintype W] [DecidableEq B] [DecidableEq W] :
    warp L R T =
      (L ⊗ₖ (1 : Matrix B B K)) * T * (R ⊗ₖ (1 : Matrix W W K)) := by
  ext ⟨c,b⟩ ⟨a,w⟩
  rw [Matrix.mul_assoc]
  simp [warp_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [Finset.mul_sum, mul_assoc]
theorem map_warp {K' : Type} [Semiring K'] (f : K →+* K') :
    (warp L R T).map f = warp (L.map f) (R.map f) (T.map f) := by
  ext
  simp [warp_apply]
public def cut (b : B) (w : W) {U V : Type}
    (T : Matrix (U × B) (V × W) K) : Matrix U V K :=
  T.submatrix (fun i => (i,b)) (fun j => (j,w))
theorem cut_warp (b : B) (w : W) :
    cut b w (warp L R T) = L * cut b w T * R := by
  ext
  rw [Matrix.mul_assoc]
  simp only [cut, Matrix.submatrix_apply, warp_apply, Matrix.mul_apply, Finset.mul_sum,
    mul_assoc]
omit [Semiring K] [Fintype A] [Fintype C] in
theorem eq_of_cut_eq {T U : Matrix (C × B) (A × W) K}
    (h : ∀ b w, cut b w T = cut b w U) : T = U := by
  ext ⟨i,b⟩ ⟨j,w⟩
  exact congrFun (congrFun (h b w) i) j
theorem warp_one [DecidableEq A] [DecidableEq C] :
    warp 1 1 T = T :=
  eq_of_cut_eq (by simp [cut_warp])
theorem warp_warp {A'' C'' : Type} [Fintype A'] [Fintype C']
    (L' : Matrix C'' C' K) (R' : Matrix A' A'' K) :
    warp L' R' (warp L R T) = warp (L' * L) (R * R') T :=
  eq_of_cut_eq (by simp only [cut_warp, Matrix.mul_assoc, implies_true])
theorem warp_pick [DecidableEq A] [DecidableEq C]
    (f : C' → C) (g : A' → A) :
    warp (Matrix.of fun i j => if f i = j then 1 else 0)
      (Matrix.of fun i j => if i = g j then 1 else 0) T =
      T.submatrix (Prod.map f id) (Prod.map g id) := by
  ext cb aw
  simp [warp_apply, ite_mul, mul_ite, Prod.map]
end Warp
section Stack
variable {A C : Type}
public def stackEquiv (X C B : Type) : (X × C) × B ≃ (C × B) × X :=
  (Equiv.prodAssoc ..).trans (Equiv.prodComm ..)
variable [DecidableEq X]
public def stack [Zero K] (T : X → Matrix (C × B) (A × W) K) :
    Matrix ((X × C) × B) ((X × A) × W) K :=
  (Matrix.blockDiagonal T).submatrix (stackEquiv ..) (stackEquiv ..)
theorem stack_apply [Zero K] (T : X → Matrix (C × B) (A × W) K)
    (cb aw) :
    stack T cb aw = if cb.1.1 = aw.1.1 then
      T cb.1.1 (cb.1.2, cb.2) (aw.1.2, aw.2) else 0 :=
  Matrix.blockDiagonal_apply T _ _
theorem map_stack {K' : Type} [Zero K] [Zero K'] (f : K → K') (hf : f 0 = 0)
    (T : X → Matrix (C × B) (A × W) K) :
    (stack T).map f = stack (fun x => (T x).map f) := by
  ext cb aw
  simp only [Matrix.map_apply, stack_apply]
  split
  · rfl
  · exact hf
public def stackWire [Zero K] (L : X → Matrix C A K) : Matrix (X × C) (X × A) K :=
  (Matrix.blockDiagonal L).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)
theorem stackWire_apply [Zero K] (L : X → Matrix C A K) (xc ya) :
    stackWire L xc ya = if xc.1 = ya.1 then L xc.1 xc.2 ya.2 else 0 :=
  Matrix.blockDiagonal_apply L _ _
theorem cut_stack [Zero K] (b : B) (w : W) (T : X → Matrix (C × B) (A × W) K) :
    cut b w (stack T) = stackWire (fun x => cut b w (T x)) := by
  ext xc ya
  simp only [cut, Matrix.submatrix_apply, stack_apply, stackWire_apply]
variable [Semiring K] [Fintype X] {A' C' : Type}
theorem stackWire_mul [Fintype C] (L : X → Matrix C' C K) (D : X → Matrix C A K) :
    stackWire (fun x => L x * D x) = stackWire L * stackWire D := by
  simp only [stackWire, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]
theorem stack_mul {U : Type} [Fintype C] [Fintype B]
    (L : X → Matrix (C' × U) (C × B) K) (T : X → Matrix (C × B) (A × W) K) :
    stack (fun x => L x * T x) = stack L * stack T := by
  simp only [stack, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]
theorem stack_warp [Fintype C] [Fintype A]
    (L : X → Matrix C' C K) (R : X → Matrix A A' K)
    (T : X → Matrix (C × B) (A × W) K) :
    stack (fun x => warp (L x) (R x) (T x)) =
      warp (stackWire L) (stackWire R) (stack T) :=
  eq_of_cut_eq (by simp only [cut_stack, cut_warp, stackWire_mul, implies_true])
end Stack
section Slots
variable {S : Type} [Fintype S] {A C M N : S → Type}
public def parallel [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K) :
    Matrix ((∀ i, C i) × (∀ i, N i)) ((∀ i, A i) × (∀ i, M i)) K :=
  (piKronecker T).submatrix (Equiv.arrowProdEquivProdArrow ..).symm
    (Equiv.arrowProdEquivProdArrow ..).symm
theorem parallel_apply [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K)
    (cb aw) :
    parallel T cb aw = ∏ i, T i (cb.1 i, cb.2 i) (aw.1 i, aw.2 i) := rfl
theorem cut_parallel [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K)
    (b : ∀ i, N i) (w : ∀ i, M i) :
    cut b w (parallel T) = piKronecker (fun i => cut (b i) (w i) (T i)) := rfl
variable [DecidableEq X]
public def mount [CommMonoidWithZero K]
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) :
    Matrix ((X × (∀ i, C i)) × (∀ i, N i))
      ((X × (∀ i, A i)) × (∀ i, M i)) K :=
  stack (fun x => parallel (T x))
theorem mount_apply [CommMonoidWithZero K]
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) (cb aw) :
    mount T cb aw = if cb.1.1 = aw.1.1 then
      ∏ i, T cb.1.1 i (cb.1.2 i, cb.2 i) (aw.1.2 i, aw.2 i) else 0 :=
  stack_apply _ _ _
theorem map_mount {K' : Type} [CommSemiring K] [CommSemiring K'] (f : K →+* K')
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) :
    (mount T).map f = mount (fun x i => (T x i).map f) := by
  ext cb aw
  simp [mount_apply, apply_ite f]
end Slots
end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Sensor.Gate ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor
public structure Ports where
  A : Type
  W : Type
  C : Type
  B : Type
  [finA : Fintype A]
  [finW : Fintype W]
  [finC : Fintype C]
  [finB : Fintype B]
public instance _mtInst_129 : (self : OAI.NumberTheory.Transcendence.Tensor.Sensor.Ports) → Fintype.{0} self.A := @_root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Ports.finA
public instance _mtInst_130 : (self : OAI.NumberTheory.Transcendence.Tensor.Sensor.Ports) → Fintype.{0} self.W := @_root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Ports.finW
public instance _mtInst_131 : (self : OAI.NumberTheory.Transcendence.Tensor.Sensor.Ports) → Fintype.{0} self.C := @_root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Ports.finC
public instance _mtInst_132 : (self : OAI.NumberTheory.Transcendence.Tensor.Sensor.Ports) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Ports.finB
public abbrev Gate (p : Ports) (K : Type) := Matrix (p.C × p.B) (p.A × p.W) K
public abbrev Ports.Index (p : Ports) := (p.C × p.B) × (p.A × p.W)
variable {p q : Ports} {K : Type}
public def Gate.asFn (T : Gate p K) : p.Index → K := fun i => T i.1 i.2
public structure Restr (p q : Ports) (K : Type) where
  a : Matrix p.A q.A K
  w : Matrix p.W q.W K
  c : Matrix q.C p.C K
  b : Matrix q.B p.B K
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.ext : ∀ {p q : OAI.NumberTheory.Transcendence.Tensor.Sensor.Ports} {K : Type} {x y : OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr p q K}, Eq.{1} x.a y.a → Eq.{1} x.w y.w → Eq.{1} x.c y.c → Eq.{1} x.b y.b → Eq.{1} x y := by intros; rename_i _x _y _h1 _h2 _h3 _h4; cases _x; cases _y; simp_all
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.ext_iff : ∀ {p q : OAI.NumberTheory.Transcendence.Tensor.Sensor.Ports} {K : Type} {x y : OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr p q K}, Eq.{1} x y ↔ Eq.{1} x.a y.a ∧ Eq.{1} x.w y.w ∧ Eq.{1} x.c y.c ∧ Eq.{1} x.b y.b := by intros; refine ⟨by rintro rfl; simp, by rintro ⟨_h0, _h1, _h2, _h3⟩; exact _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.ext _h0 _h1 _h2 _h3⟩
public def Restr.act [Semiring K] (g : Restr p q K) (T : Gate p K) : Gate q K :=
  g.c.kronecker g.b * T * g.a.kronecker g.w
public structure Target where
  I : Type
  X : Type
  Y : Type
  Z : Type
  [finI : Fintype I]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finZ : Fintype Z]
  add : X → X → Z
  γ : ℝ
  ν : ℝ
  τ : ℝ
  C : ℝ
  R : ℝ
  L : ℝ
public instance _mtInst_133 : (self : OAI.NumberTheory.Transcendence.Tensor.Sensor.Target) → Fintype.{0} self.I := @_root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Target.finI
public instance _mtInst_134 : (self : OAI.NumberTheory.Transcendence.Tensor.Sensor.Target) → Fintype.{0} self.X := @_root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Target.finX
public instance _mtInst_135 : (self : OAI.NumberTheory.Transcendence.Tensor.Sensor.Target) → Fintype.{0} self.Y := @_root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Target.finY
public instance _mtInst_136 : (self : OAI.NumberTheory.Transcendence.Tensor.Sensor.Target) → Fintype.{0} self.Z := @_root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Target.finZ
namespace Target
variable (t : Target)
public abbrev ports : Ports :=
  ⟨t.I × t.X × t.Y, t.X × t.Y, t.I × t.X × t.Y, t.Z × t.Y⟩
open Classical in
public def ideal (K : Type) [Zero K] [One K] : Gate t.ports K :=
  Matrix.of fun cb aw =>
    let ((i, w, h), (x, y)) := aw
    if cb = ((i, w, y), (t.add x w, h)) then 1 else 0
public def bitI : ℝ := Real.logb 2 (Fintype.card t.I)
public def bitX : ℝ := Real.logb 2 (Fintype.card t.X)
public def bitY : ℝ := Real.logb 2 (Fintype.card t.Y)
public def bitZ : ℝ := Real.logb 2 (Fintype.card t.Z)
public def M : ℝ := t.bitX + t.bitY
public def N : ℝ := t.bitI + t.M
public def rankBudget : ℝ := (2 : ℝ) ^ (t.N + t.M - 1000 * t.R)
public structure Valid : Prop where
  idle : Nonempty t.I
  read : Nonempty t.X
  swap : Nonempty t.Y
  inj_left (w) : Function.Injective (fun x => t.add x w)
  inj_right (x) : Function.Injective (t.add x)
  expansion : t.bitZ ≤ t.bitX + t.C
  slope_pos : 0 < t.γ
  slope : t.γ ≤ 1/10
  cells : 0 ≤ t.ν
  slants : 0 ≤ t.τ
  slack : 10 ≤ t.C
  gap : 1000 * t.C ≤ t.γ * (t.bitX + 2 * t.bitY - t.ν - 2 * t.τ)
  slack_le : t.C ≤ t.R
  excess : t.γ * t.M ≤ t.R
  excess_le : t.R ≤ t.L
  state : t.N ≤ t.L
  catalyst : (Fintype.card t.X : ℝ) ≤ t.L
end Target
public structure CellShape where
  P : Type
  U : Type
  V : Type
  [finP : Fintype P]
  [finU : Fintype U]
  [finV : Fintype V]
public instance _mtInst_137 : (self : OAI.NumberTheory.Transcendence.Tensor.Sensor.CellShape) → Fintype.{0} self.P := @_root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.CellShape.finP
public instance _mtInst_138 : (self : OAI.NumberTheory.Transcendence.Tensor.Sensor.CellShape) → Fintype.{0} self.U := @_root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.CellShape.finU
public instance _mtInst_139 : (self : OAI.NumberTheory.Transcendence.Tensor.Sensor.CellShape) → Fintype.{0} self.V := @_root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.CellShape.finV
public def IsCell [Semiring K] (s : CellShape) (T : Gate p K) : Prop :=
  ∃ (A : p.A → s.P → s.U → K) (C : p.C → s.P → s.U → K)
    (D : s.P → s.P → s.V → K) (E : p.B → p.W → s.U → s.U → s.V → K),
    ∀ c b a w, T (c,b) (a,w) =
      ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, A a i x * C c j y * D i j v * E b w x y v
public structure CellBounds (t : Target) {ι : Type} [Fintype ι] (s : ι → CellShape) : Prop where
  count : (Fintype.card ι : ℝ) ≤ (2 : ℝ)^t.ν
  slant (i : ι) : (Fintype.card (s i).U : ℝ) ≤ (2 : ℝ)^t.τ
  vertical (i : ι) : 2 * √t.γ * Real.logb 2 (Fintype.card (s i).V) ≤ t.C
  tag (i : ι) : Real.logb 2 (Fintype.card (s i).V) ≤ t.L
  mass : ∑ i, (Fintype.card (s i).P : ℝ) * Fintype.card (s i).U ≤ (2 : ℝ)^(t.N + t.C)
public def Seam [Semiring K] (t : Target) (T : Gate p K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → CellShape) (M : ι → Gate p K),
    CellBounds t s ∧ (∀ i, IsCell (s i) (M i)) ∧ T = ∑ i, M i
end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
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
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Sensor.Game ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Sensor
open MatrixApprox Arith Arith.Emb
public structure Game (L cost : ℝ) where
  defeated {K : Type} [Field K] [CharZero K] {p : Ports} (t r : ℝ) (M : Gate p K) : Prop
  mono {K : Type} [Field K] [CharZero K] {p : Ports} {t r t' r' : ℝ} {M : Gate p K} :
    t ≤ t' → r ≤ r' → defeated t' r' M → defeated t r M
  restrict {K : Type} [Field K] [CharZero K] {p q : Ports} {t r : ℝ} {M : Gate p K}
      (g : Restr p q K) :
    defeated t r M → defeated t r (g.act M)
  add_rank {K : Type} [Field K] [CharZero K] {p : Ports} {t r d : ℝ} {M X : Gate p K} :
    defeated t (r+d) M → LowRank d X → defeated t r (M + X)
  map_iff {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {p : Ports}
      (φ : K →+* K') {t r : ℝ} {M : Gate p K} :
    defeated (p := p) t r (M.map φ) ↔ defeated t r M
  of_mem_zcl {K : Type} [Field K] [CharZero K] {p : Ports} {t r : ℝ} {M : Gate p K} :
    M.asFn ∈ zcl (Gate.asFn '' {N | defeated t r N}) → defeated t r M
  step {p : Ports} {t t' r : ℝ} {M : Gate p qbar} (H P : Emb qbar → ℝ)
      (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
      (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
      (hcost : cost * (L + mean qbar H) ≤ (t' - t) * mean qbar P)
      (hheight : ∀ v : Emb qbar, MatSmall (H v) (M.map v.cHom))
      (hstep : ∀ v : Emb qbar, 0 < P v →
        ∃ N : Gate p _, defeated t' r N ∧ MatSmall (-P v) (M.map v.cHom - N)) :
    defeated t r M
public structure Defender (s : Target) extends Game s.L (s.R ^ 100) where
  terminal {K : Type} [Field K] [CharZero K] {p : Ports} {M : Gate p K} {t r : ℝ} :
    t ≤ 1 → r ≤ s.rankBudget → Seam s M → defeated t r M
  good {M : Gate s.ports ℂ} :
    defeated 0 0 M → MatSmall (-(s.R ^ 100 * s.L)) (M - s.ideal ℂ) → False
public class SensorPrinciple : Prop where
  defender (s : Target) : s.Valid → Nonempty (Defender s)
namespace Game
variable {L cost L' cost' : ℝ} (G : Game L cost) {p q : Ports} {t t' r r' d : ℝ}
theorem increase_ineq (hL : 0 ≤ L) (hL' : L ≤ L') (hc : 0 ≤ cost) (hc' : cost ≤ cost')
    {H : Emb qbar → ℝ} (hH : light H) (hH₀ : ∀ v, 0 ≤ H v) :
    cost * (L + mean qbar H) ≤ cost' * (L' + mean qbar H) :=
  mul_le_mul hc' (add_le_add_left hL' _) (add_nonneg hL (Emb.mean_nonneg hH hH₀)) (hc.trans hc')
public def increase (hL : 0 ≤ L) (hL' : L ≤ L') (hc : 0 ≤ cost) (hc' : cost ≤ cost') :
    Game L' cost' where
  defeated := G.defeated
  mono := G.mono
  restrict := G.restrict
  add_rank := G.add_rank
  map_iff := G.map_iff
  of_mem_zcl := G.of_mem_zcl
  step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost hheight hstep :=
    G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀
      ((increase_ineq hL hL' hc hc' hH hH₀).trans hcost)
      hheight hstep
variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {M X : Gate p K}
theorem isClosed_defeated [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    IsClosed {M : Gate p K | G.defeated t r M} := by
  have hc : Continuous (Gate.asFn : Gate p K → _) :=
    continuous_pi fun _ => continuous_id.matrix_elem _ _
  convert (isClosed_zcl (Gate.asFn '' {M : Gate p K | G.defeated t r M})).preimage hc
  ext M
  exact ⟨fun h => subset_zcl _ ⟨M,h,rfl⟩, G.of_mem_zcl⟩
section
variable {G}
theorem defeated.mono (h : G.defeated t' r' M) (ht : t ≤ t') (hr : r ≤ r') :
    G.defeated t r M :=
  G.mono ht hr h
theorem defeated.restrict (h : G.defeated t r M) (g : Restr p q K) :
    G.defeated t r (g.act M) :=
  G.restrict g h
theorem defeated.map (h : G.defeated t r M) (φ : K →+* K') :
    G.defeated (p := p) t r (M.map φ) :=
  (G.map_iff φ).mpr h
theorem defeated.add_rank (h : G.defeated t r' M) (hx : LowRank d X) (hr : r + d ≤ r') :
    G.defeated t r (M + X) :=
  G.add_rank (h.mono le_rfl hr) hx
theorem defeated.near {F : Type} [NormedField F] [CharZero F] {a : ℝ}
    {A B : Gate p F} (h : G.defeated t r' B) (he : Near d a A B) (hr : r + d ≤ r') :
    ∃ C : Gate p F, G.defeated t r C ∧ MatSmall a (A - C) := by
  rcases he with ⟨Y,hY,hS⟩
  exact ⟨_, h.add_rank hY hr, by rwa [← sub_sub]⟩
end
variable {σ : Type}
open MvPolynomial
theorem defeated_eval_of_grid (A : Gate p (MvPolynomial σ K)) (s : σ → Set K)
    (hs : ∀ i, (s i).Infinite)
    (h : ∀ x, (∀ i, x i ∈ s i) → G.defeated (p := p) t r (A.map (eval x))) (y : σ → K) :
    G.defeated (p := p) t r (A.map (eval y)) := by
  apply G.of_mem_zcl
  refine mem_zcl_of_grid A.asFn s hs ?_ y
  exact fun x hx => ⟨_,h x hx,rfl⟩
theorem defeated_eval₂_of_grid (A : Gate p (MvPolynomial σ K)) (s : σ → Set K)
    (hs : ∀ i, (s i).Infinite)
    (h : ∀ x, (∀ i, x i ∈ s i) → G.defeated (p := p) t r (A.map (eval x)))
    (φ : K →+* K') (y : σ → K') :
    G.defeated (p := p) t r (A.map (eval₂Hom φ y)) := by
  apply G.of_mem_zcl
  refine mem_zcl_of_map_grid φ A.asFn s hs ?_ y
  exact fun x hx => ⟨_,(h x hx).map φ,rfl⟩
theorem step_poly (A : Gate p (MvPolynomial σ qbar)) (H P : Emb qbar → ℝ)
    (ht₀ : 0 ≤ t) (ht : t ≤ t') (ht₁ : t' ≤ 1)
    (hH : light H) (hP : light P) (hH₀ : ∀ v, 0 ≤ H v) (hP₀ : ∀ v, 0 ≤ P v)
    (hcost : cost * (L + mean qbar H) ≤ (t' - t) * mean qbar P)
    (hheight : ∀ (v : Emb qbar) (x), (∀ i, ‖x i‖ ≤ 1) →
       MatSmall (H v) (A.map (eval₂Hom v.cHom x)))
    (hstep : ∀ (v : Emb qbar), 0 < P v → ∀ x, (∀ i, ‖x i‖ ≤ 1) →
       ∃ N : Gate p _, G.defeated t' r N ∧
         MatSmall (-P v) (A.map (eval₂Hom v.cHom x) - N))
    (φ : qbar →+* K) (y : σ → K) :
    G.defeated (p := p) t r (A.map (eval₂Hom φ y)) := by
  apply G.defeated_eval₂_of_grid A (fun _ => {u | IsOfFinOrder u}) (fun _ => infinite_roots qbar)
  intro x hx
  have he (v : Emb qbar) : (A.map (eval x)).map v.cHom =
      A.map (eval₂Hom v.cHom (v.cHom ∘ x)) :=
    Matrix.ext fun i j => (map_eval v.cHom x (A i j)).trans (eval_map _ _ _)
  have hn (v : Emb qbar) (i : σ) : ‖(v.cHom ∘ x) i‖ ≤ 1 :=
    le_of_eq (v.cHom.toMonoidHom.isOfFinOrder (hx i)).norm_eq_one
  refine G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost (fun v => ?_) (fun v hv => ?_)
  · rw [he]; exact hheight v _ (hn v)
  · rw [he]; exact hstep v hv _ (hn v)
end Game
end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open MatrixApprox
open Tensor.Sensor
open scoped Kronecker
namespace Tensor.Sensor.Game
variable {l cost t r : ℝ} {G : Game l cost}
  {A W C B A' W' C' B' : Type}
  [Fintype A] [Fintype W] [Fintype C] [Fintype B]
  [Fintype A'] [Fintype W'] [Fintype C'] [Fintype B']
  {K : Type} [Field K] [CharZero K]
  {M : Matrix (C × B) (A × W) K}
public abbrev lost (G : Game l cost) (t r : ℝ) (M : Matrix (C × B) (A × W) K) : Prop :=
  G.defeated (p := ⟨A,W,C,B⟩) t r M
namespace lost
theorem transform (h : G.lost t r M)
    (c : Matrix C' C K) (b : Matrix B' B K)
    (a : Matrix A A' K) (w : Matrix W W' K) :
    G.lost t r ((c ⊗ₖ b) * M * (a ⊗ₖ w)) :=
  defeated.restrict (q := ⟨A',W',C',B'⟩) h ⟨a,w,c,b⟩
theorem warp (h : G.lost t r M) (L : Matrix C' C K) (R : Matrix A A' K) :
    G.lost t r (Compiler.warp L R M) := by
  classical
  rw [Compiler.warp_eq_kron]
  exact transform h _ _ _ _
theorem submatrix (h : G.lost t r M)
    (c : C' → C) (b : B' → B) (a : A' → A) (w : W' → W) :
    G.lost t r (M.submatrix (Prod.map c b) (Prod.map a w)) := by
  classical
  convert transform h
    (Matrix.of fun i j => if c i = j then 1 else 0)
    (Matrix.of fun i j => if b i = j then 1 else 0)
    (Matrix.of fun i j => if a j = i then 1 else 0)
    (Matrix.of fun i j => if w j = i then 1 else 0) using 1
  ext
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Prod.map, mul_ite, ite_mul]
theorem mono (h : G.lost t r M) {t' r' : ℝ} (ht : t' ≤ t) (hr : r' ≤ r) :
    G.lost t' r' M :=
  defeated.mono h ht hr
theorem map (h : G.lost t r M) {K' : Type} [Field K'] [CharZero K']
    (φ : K →+* K') : G.lost t r (M.map φ) :=
  defeated.map h φ
theorem add_rank (h : G.lost t r M) {r' d : ℝ} {X : Matrix (C × B) (A × W) K}
    (hx : LowRank d X) (hr : r' + d ≤ r) :
    G.lost t r' (M + X) :=
  defeated.add_rank h hx hr
theorem near {F : Type} [NormedField F] [CharZero F] {d a r' : ℝ}
    {X Y : Matrix (C × B) (A × W) F}
    (h : G.lost t r Y) (he : Near d a X Y) (hr : r' + d ≤ r) :
    ∃ Z, G.lost t r' Z ∧ MatSmall a (X - Z) :=
  defeated.near h he hr
end lost
end Tensor.Sensor.Game
namespace Compiler
open MumfordTate.L (layout)
public structure Strategy (s : Setup) extends Game s.L s.cost where
  terminal {S Y M Y' M' D : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {W : S → D → ℂ}
    {E : Expansion W (Y' × M') (Y × M)} {t r : ℝ} :
    s.Terminal E → t ≤ 1 → r ≤ s.budget →
      toGame.lost t r (layout E.mat)
  good {S Y M Y' M' : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
    {N : Matrix ((S × Y') × M') ((S × Y) × M) ℂ} {q r : ℝ} :
    s.Demonstration A q →
      Near r (-s.threshold q) N (layout A) →
        ¬ toGame.lost 0 r N
public class Principle : Prop where
  strategy (s : Setup) : s.Valid → Nonempty (Strategy s)
theorem Strategy.terminal_of_expands {s : Setup} (G : Strategy s)
    {S Y M Y' M' D : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {W : S → D → ℂ} {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
    {K : Kernel D (Y' × M') (Y × M)} {t r : ℝ} {n d : ℕ} {g : ℝ}
    (h : Expands W K A)
    (hs : (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b)
    (hy : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
    (hy' : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
    (hk : K.LowDeg n) (hn : (n : ℝ) ≤ Real.exp s.Λ * s.k)
    (ha : Real.log K.size ^ 4 ≤ Real.log s.k)
    (hc : Samples.Covered d g W) (hd : d ≤ s.b)
    (hg : g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k))
    (ht : t ≤ 1) (hr : r ≤ s.budget) :
    G.lost t r (layout A) := by
  obtain ⟨E, rfl, rfl⟩ := h.expansion
  exact G.terminal ⟨hs, hy, hy', ⟨n, hn, hk⟩, ha, ⟨d, hd, g, hg, hc⟩⟩ ht hr
public def Kernel.transpose {D V U : Type} (K : Kernel D V U) : Kernel D U V where
  Tag := K.Tag
  ker t := (K.ker t).transpose
theorem Expands.transpose {S D V U : Type} {W : S → D → ℂ}
    {A : Matrix (S × V) (S × U) ℂ} {K : Kernel D V U}
    (h : Expands W K A) : Expands W K.transpose A.transpose := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨fun t => (a t).transpose, fun t i j n => (ha t j i n).symm, fun i j u v => ?_⟩
  change A (j,v) (i,u) = ∑ t, a t j i * MvPolynomial.eval (W i) (K.ker t v u)
  rw [he]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases e : a t j i = 0
  · simp only [e, zero_mul]
  · rw [ha t j i e]
theorem Kernel.LowDeg.transpose {D V U : Type} {K : Kernel D V U} {n : ℕ}
    (h : K.LowDeg n) : K.transpose.LowDeg n :=
  fun t u v => h t v u
@[simp] theorem Kernel.size_transpose {D V U : Type} (K : Kernel D V U) :
    K.transpose.size = K.size := rfl
end Compiler
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Thin ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Compiler.Samples
variable {T S I : Type} [Fintype T]
public def Thin (a : ℝ) (k : ℕ) (W : S → T → ℂ) : Prop :=
  ∃ d ≤ Fintype.card T, Covered d ((k : ℝ) ^ ((Fintype.card T : ℝ) - d - a⁻¹)) W
variable {a b : ℝ} {k : ℕ} {W : S → T → ℂ}
lemma Thin.mono (h : Thin a k W) (hk : 1 ≤ k) (ha : 0 < a) (hab : a ≤ b) : Thin b k W := by
  obtain ⟨d, hd, G, f, hG, hw⟩ := h
  exact ⟨d, hd, G, f, hG.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
    (sub_le_sub_left ((inv_le_inv₀ (ha.trans_le hab) ha).mpr hab) _)), hw⟩
lemma Thin.comp (h : Thin a k W) (j : I → S) : Thin a k (W ∘ j) := by
  obtain ⟨d, hd, G, f, hG, M, c, hw⟩ := h
  exact ⟨d, hd, G, f, hG, M, c, fun i => hw (j i)⟩
lemma Thin.reindex (h : Thin a k W) {T' : Type} [Fintype T'] (e : T ≃ T') :
    Thin a k (fun i => W i ∘ e.symm) := by
  obtain ⟨d, hd, G, f, hG, M, c, hw⟩ := h
  rw [Thin, ← Fintype.card_congr e]
  refine ⟨d, hd, G, f, hG, fun g => (M g).submatrix e.symm id,
    fun g => c g ∘ e.symm, fun i => ?_⟩
  obtain ⟨g, z, eq⟩ := hw i
  exact ⟨g, z, congrArg (fun f : T → ℂ => f ∘ e.symm) eq⟩
end OAI.NumberTheory.Transcendence.Compiler.Samples
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Slots.Spec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Compiler
namespace Slots
open Tensor.Sensor MatrixApprox
open MumfordTate.L (layout)
open Fintype (card)
public structure Scale where
  a : ℝ
  A : ℝ
  k : ℕ
  m : ℝ
  N : ℕ
namespace Scale
variable (p : Scale)
public structure Valid (b h s : ℕ) : Prop where
  base_pos : 0 < b
  slot_pos : 0 < s
  base : (b : ℝ) ≤ p.a
  state : (h : ℝ) ≤ p.a
  slots : (s : ℝ) ≤ p.a
  plenty : 100 ≤ p.a
  allowance : Real.exp (p.a ^ 1000) ≤ p.A
  size : Real.exp (p.a ^ 1000) ≤ p.k
  length : (p.k : ℝ)^((b+h)*s+4) ≤ p.m
  idle_pos : 0 < p.N
  idle : (p.N : ℝ) ≤ Real.exp (p.a * p.m)
public def mass (b h : ℕ) (z : ℝ) : ℝ :=
  z * (p.k : ℝ) ^ (b + 2*h)
public def rank (b h : ℕ) (z : ℝ) : ℝ := p.mass b h z / p.A ^ 2
public def cap (b s : ℕ) : ℝ :=
  p.a * p.N * (p.k : ℝ) ^ (b*s)
public def fee (b h s : ℕ) : ℝ :=
  p.N * (p.k : ℝ) ^ (2*(b+h)*s) / p.A
public def target : ℝ := p.A ^ 2 * p.m
public def prec (v P : ℝ) : ℝ := P + p.A * (p.m + v)
public abbrev Arena := Game (p.A * p.m) p.A
public structure Fits (b h : ℕ) (Y M Y' M' : Type)
    [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] : Prop where
  state : (card Y : ℝ) ≤ p.a * (p.k : ℝ)^h
  state' : (card Y' : ℝ) ≤ p.a * (p.k : ℝ)^h
  mem : (card M : ℝ) ≤ p.a * (p.k : ℝ)^(b+h)
  mem' : (card M' : ℝ) ≤ p.a * (p.k : ℝ)^(b+h)
public structure Chart (B H Y M Y' M' : Type) where
  y : Y → H →₀ ℕ
  x : M → B ⊕ H →₀ ℕ
  y' : Y' → H →₀ ℕ
  x' : M' → B ⊕ H →₀ ℕ
  state : Spans (p.k - 1) y
  memory : Spans (p.k - 1) x
  degree : ∃ d : ℕ, (d : ℝ) ≤ p.a * p.k ∧ BoundedDeg d y' ∧ BoundedDeg d x'
section
variable {B H Z Y M Y' M' A C : Type}
  [Fintype B] [Fintype H] [Fintype Z]
  [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
  [Fintype A] [Fintype C]
public def Ready (e : p.Chart B H Y M Y' M') (pick : Z → (B → ℂ) → Prop)
    (T : Matrix (C × M') (A × M) ℂ) : Prop :=
  ∃ (L : Matrix (Z × Y') C ℂ) (R : Matrix A (Z × Y) ℂ)
      (U : Matrix (Z × Y' × M') (Z × Y × M) ℂ),
    Near (p.rank (card B) (card H) (card Z)) (-p.target)
      (warp L R T) (layout U) ∧
    MatSmall (p.a * p.m) (layout U) ∧
    ∀ i w, pick i w → Reads U e.y' e.x' e.y e.x i w
public structure Cheap (K : Kernel B (Y' × M') (Y × M)) : Prop where
  degree : ∃ d : ℕ, (d : ℝ) ≤ p.a * p.k ∧ K.LowDeg d
  alphabet : ∃ q : ℝ, (K.size : ℝ) ≤ Real.exp q ∧ 0 ≤ q ∧ q ^ 8 ≤ Real.log p.k
public def Ends (h : ℕ) (P : ℝ) (K : Kernel B (Y' × M') (Y × M))
    (w : Z → B → ℂ) (T : Matrix (C × M') (A × M) ℂ) : Prop :=
  ∃ (L : Matrix C (Z × Y') ℂ) (R : Matrix (Z × Y) A ℂ)
      (U : Matrix (Z × Y' × M') (Z × Y × M) ℂ),
    Expands w K U ∧
    Near (p.rank (card B) h (card Z)) (-P)
      T (warp L R (layout U))
public def Input (b h : ℕ) (z : ℝ) (A M : Type) [Fintype A] [Fintype M] : Prop :=
  (card (A × M) : ℝ) ≤ p.a ^ 2 * p.mass b h z
end
public def Rich {Z D : Type} [Fintype D] (pick : Z → (D → ℂ) → Prop) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (f : I × J → Z) (w : I → J → D → ℂ),
    p.N ≤ card I ∧ Function.Injective f ∧
    (∀ i j, pick (f (i,j)) (w i j)) ∧
    (∀ i, Samples.Resolves (p.k - 1) p.m (w i)) ∧
    (∀ i j d, ‖w i j d‖ ≤ Real.exp (p.m / p.k))
end Scale
public def CloseFrom {F : Type} [NormedField F] {A M C M' A' C' : Type}
    [Fintype A] [Fintype M] [Fintype A'] [Fintype C']
    (r h : ℝ) (T : Matrix (C × M') (A × M) F)
    (U : Matrix (C' × M') (A' × M) F) : Prop :=
  ∃ L R, Near r h T (warp L R U)
public def Falters {l cost : ℝ} (g : Game l cost) {F : Type} [NormedField F] [CharZero F]
    {A M C M' : Type} [Fintype A] [Fintype M] [Fintype C] [Fintype M']
    (t r P : ℝ) (T : Matrix (C × M') (A × M) F) : Prop :=
  ∃ D, g.lost t r D ∧ MatSmall (-P) (T - D)
public def picks {X B S : Type} {Z : S → Type}
    (pick : X → ∀ i, Z i → (B → ℂ) → Prop) (z : X × (∀ i, Z i)) (w : B × S → ℂ) :
    Prop :=
  ∀ i, pick z.1 i (z.2 i) (fun b => w (b,i))
public def points {X B S : Type} {Z : S → Type}
    (w : X → ∀ i, Z i → B → ℂ) (z : X × (∀ i, Z i)) (bs : B × S) : ℂ :=
  w z.1 bs.2 (z.2 bs.2) bs.1
public structure Single (p : Scale) (B H : Type) [Fintype B] [Fintype H]
    (g : p.Arena) : Prop where
  good {X Z Y M Y' M' A C : Type}
      [Fintype X] [DecidableEq X] [Fintype Z]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] [Fintype A] [Fintype C]
      {T : X → Matrix (C × M') (A × M) ℂ}
      {e : p.Chart B H Y M Y' M'}
      {pick : X → Z → (B → ℂ) → Prop}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * card Z ≤ p.cap (card B) 1)
      (ready : ∀ x, p.Ready e (pick x) (T x))
      (rich : p.Rich (fun z : X × Z => pick z.1 z.2)) :
      ¬ g.lost 0 (p.fee (card B) (card H) 1) (stack T)
  terminal {X Z Y M Y' M' A C : Type}
      [Fintype X] [DecidableEq X] [Fintype Z]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] [Fintype A] [Fintype C]
      {T : X → Matrix (C × M') (A × M) ℂ}
      {P : ℝ}
      {K : Kernel B (Y' × M') (Y × M)}
      {w : X → Z → B → ℂ}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * card Z ≤ p.cap (card B) 1)
      (cheap : p.Cheap K)
      (ends : ∀ x, p.Ends (card H) P K (w x) (T x))
      (thin : Samples.Thin p.a p.k (fun z : X × Z => w z.1 z.2)) :
      Falters g 1 (4 * p.fee (card B) (card H) 1) P (stack T)
public structure Multi (p : Scale) (B H S : Type)
    [Fintype B] [Fintype H] [Fintype S] [DecidableEq S] (g : p.Arena) :
    Prop where
  good {X Y M Y' M' : Type} {Z A C : S → Type}
      [Fintype X] [DecidableEq X] [∀ i, Fintype (Z i)]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) ℂ}
      {e : p.Chart B H Y M Y' M'}
      {pick : X → ∀ i, Z i → (B → ℂ) → Prop}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * (∏ i, (card (Z i) : ℝ)) ≤ p.cap (card B) (card S))
      (ready : ∀ x i, p.Ready e (pick x i) (T x i))
      (rich : p.Rich (picks pick)) :
      ¬ g.lost 0 (p.fee (card B) (card H) (card S)) (mount T)
  terminal {X Y M Y' M' : Type} {Z A C : S → Type}
      [Fintype X] [DecidableEq X] [∀ i, Fintype (Z i)]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) ℂ}
      {v P : ℝ}
      {K : S → Kernel B (Y' × M') (Y × M)}
      {w : X → ∀ i, Z i → B → ℂ}
      (hv : 0 ≤ v) (hP : 0 ≤ P)
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * (∏ i, (card (Z i) : ℝ)) ≤ p.cap (card B) (card S))
      (input : ∀ i, p.Input (card B) (card H) (card (Z i)) (A i) M)
      (cheap : ∀ i, p.Cheap (K i))
      (ends : ∀ x i, p.Ends (card H) (p.prec v P) (K i) (w x i) (T x i))
      (small : ∀ x i, MatSmall v (T x i))
      (thin : Samples.Thin p.a p.k (points w)) :
      Falters g 1 (4 * p.fee (card B) (card H) (card S)) P (mount T)
  bridge {F : Type} [NormedField F] [CharZero F]
      {X M M' : Type} {A C A' C' : S → Type}
      [Fintype X] [DecidableEq X]
      [Fintype M] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      [∀ i, Fintype (A' i)] [∀ i, Fintype (C' i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) F}
      {U : X → ∀ i, Matrix (C' i × M') (A' i × M) F}
      {z : S → ℝ} {v P ρ t r r' : ℝ}
      (hv : 0 ≤ v) (hP : 0 ≤ P) (hρ : 0 ≤ ρ) (hz : ∀ i, 0 ≤ z i)
      (sectors : (card X : ℝ) * (∏ i, z i) ≤ p.cap (card B) (card S))
      (input : ∀ i, p.Input (card B) (card H) (z i) (A i) M)
      (small : ∀ x i, MatSmall v (T x i))
      (localStep : ∀ x i, CloseFrom (ρ * p.rank (card B) (card H) (z i))
        (-p.prec v P) (T x i) (U x i))
      (cost : r + ρ * p.fee (card B) (card H) (card S) ≤ r')
      (loss : g.lost t r' (mount U)) :
      Falters g t r P (mount T)
public class PackingPrinciple : Prop where
  single (p : Scale) (B H : Type) [Fintype B] [Fintype H] :
    p.Valid (card B) (card H) 1 → ∃ g, Single p B H g
  multi (p : Scale) (B H S : Type)
      [Fintype B] [Fintype H] [Fintype S] [DecidableEq S] :
    p.Valid (card B) (card H) (card S) → ∃ g, Multi p B H S g
end Slots
end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Slots.Packing ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Compiler MatrixApprox
open Fintype (card)
open MumfordTate.L (layout)
section
variable {F X A C A' C' M M' : Type}
theorem Compiler.submatrix_warp [Semiring F] [Fintype A] [Fintype C]
    {A'' C'' : Type} (f : C'' → C') (g : A'' → A')
    (L : Matrix C' C F) (R : Matrix A A' F) (T : Matrix (C × M') (A × M) F) :
    (warp L R T).submatrix (Prod.map f id) (Prod.map g id) =
      warp (L.submatrix f id) (R.submatrix id g) T := rfl
theorem Compiler.warp_sub [Ring F] [Fintype A] [Fintype C]
    (L : Matrix C' C F) (R : Matrix A A' F) (T U : Matrix (C × M') (A × M) F) :
    warp L R (T - U) = warp L R T - warp L R U := by
  ext
  simp only [warp_apply, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
namespace MatrixApprox
variable {h r a b : ℝ}
  {T U : Matrix (C × M') (A × M) F} {L : Matrix C' C F} {R : Matrix A A' F}
section
variable [Fintype A] [Fintype C]
theorem MatSmall.warp [NormedField F]
    (g : MatSmall h T) (l : MatSmall a L) (m : MatSmall b R) :
    MatSmall (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) := by
  rintro ⟨i,y⟩ ⟨j,x⟩
  change ‖cut y x (Compiler.warp L R T) i j‖ ≤ _
  rw [cut_warp]
  have : MatSmall h (cut y x T) := g.submatrix _ _
  exact ((l.mul this).mul m).mono (by linarith) i j
variable [Fintype A'] [Fintype M] [Fintype M']
theorem LowRank.warp [Field F] (g : LowRank r T) (L : Matrix C' C F) (R : Matrix A A' F) :
    LowRank r (warp L R T) := by
  classical
  rw [warp_eq_kron]
  exact (g.mul_left _).mul_right _
theorem Near.warp [NormedField F]
    (g : Near r h T U) (l : MatSmall a L) (m : MatSmall b R) :
    Near r (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) (warp L R U) := by
  obtain ⟨X, low, small⟩ := g
  exact ⟨_, low.warp L R, by simpa only [warp_sub] using small.warp l m⟩
end
variable [DecidableEq X] {d : X → ℝ} {P Q : X → Matrix (C × M') (A × M) F}
theorem MatSmall.stack [NormedField F] (g : ∀ x, MatSmall h (P x)) :
    MatSmall h (stack P) :=
  (MatSmall.blockDiagonal g).submatrix _ _
variable [Fintype X] [Fintype A] [Fintype C] [Fintype M] [Fintype M']
theorem LowRank.stack [Field F] (g : ∀ x, LowRank (d x) (P x)) :
    LowRank (∑ x, d x) (stack P) :=
  (LowRank.blockDiagonal g).submatrix _ _
theorem Near.stack [NormedField F] (g : ∀ x, Near (d x) h (P x) (Q x)) :
    Near (∑ x, d x) h (stack P) (stack Q) :=
  (Near.blockDiagonal g).submatrix _ _
end MatrixApprox
end
namespace Compiler.Slots
namespace CloseFrom
variable {F : Type} [NormedField F] {A C M M' A' C' A'' C'' : Type}
  [Fintype A] [Fintype M] [Fintype A'] [Fintype C']
  {T : Matrix (C × M') (A × M) F}
  {U : Matrix (C' × M') (A' × M) F}
  {V : Matrix (C'' × M') (A'' × M) F}
  {r h s k : ℝ}
theorem mono (g : CloseFrom r h T U) (hr : r ≤ s) (hk : h ≤ k) : CloseFrom s k T U := by
  obtain ⟨_,_,ne⟩ := g
  exact ⟨_,_,ne.mono hr hk⟩
theorem of_near [Fintype C] {Y : Matrix (C × M') (A × M) F}
    (g : Near r h T Y) : CloseFrom r h T Y := by
  classical
  exact ⟨1,1, by rw [warp_one]; exact g⟩
theorem of_warp {L : Matrix C C' F} {R : Matrix A' A F}
    (e : T = warp L R U) (hr : 0 ≤ r) :
    CloseFrom r h T U :=
  ⟨L, R, by rw [e]; exact (Near.refl h _).mono hr le_rfl⟩
theorem of_near_left {Y : Matrix (C × M') (A × M) F}
    (g : CloseFrom r h T U) (n : Near s k Y T) :
    CloseFrom (s+r) (max k h + 1) Y U := by
  obtain ⟨_,_,ne⟩ := g
  exact ⟨_,_,n.trans ne⟩
variable [Fintype A'']
theorem trans_exact [Fintype C''] (g : CloseFrom r h T U)
    {L : Matrix C' C'' F} {R : Matrix A'' A' F} (e : U = warp L R V) :
    CloseFrom r h T V := by
  obtain ⟨_,_,ne⟩ := g
  rw [e, warp_warp] at ne
  exact ⟨_,_,ne⟩
theorem trans_submatrix [Fintype C''] (g : CloseFrom r h T U)
    {f : C' → C''} {j : A' → A''}
    (e : U = V.submatrix (Prod.map f id) (Prod.map j id)) :
    CloseFrom r h T V := by
  classical
  exact g.trans_exact (e.trans (warp_pick V f j).symm)
theorem submatrix (g : CloseFrom r h T U) (f : C'' → C) (j : A'' → A) :
    CloseFrom r h (T.submatrix (Prod.map f id) (Prod.map j id)) U := by
  obtain ⟨L,R,ne⟩ := g
  exact ⟨L.submatrix f id, R.submatrix id j, ne.submatrix _ _⟩
variable [Fintype C] [Fintype M']
theorem warp (g : CloseFrom r h T U)
    {L : Matrix C'' C F} {R : Matrix A A'' F}
    {a b : ℝ} (l : MatSmall a L) (m : MatSmall b R) :
    CloseFrom r (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) U := by
  obtain ⟨_,_,ne⟩ := g
  have := ne.warp l m
  rw [warp_warp] at this
  exact ⟨_,_,this⟩
theorem falters [CharZero F] {t d P c b : ℝ} {G : Tensor.Sensor.Game b c}
    (g : CloseFrom d (-P) T U) (cost : r + d ≤ s) (loss : G.lost t s U) :
    Falters G t r P T := by
  obtain ⟨L,R,ne⟩ := g
  exact (loss.warp L R).near ne cost
variable {X : Type} [Fintype X] [DecidableEq X]
  {P : X → Matrix (C × M') (A × M) F}
  {Q : X → Matrix (C' × M') (A' × M) F}
theorem stack_sum {d : X → ℝ} (g : ∀ x, CloseFrom (d x) h (P x) (Q x)) :
    CloseFrom (∑ x, d x) h (stack P) (stack Q) := by
  choose L R ne using g
  exact ⟨_,_, stack_warp L R Q ▸ Near.stack ne⟩
theorem stack (g : ∀ x, CloseFrom r h (P x) (Q x)) :
    CloseFrom (card X * r) h (stack P) (stack Q) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using stack_sum g
end CloseFrom
end Compiler.Slots
namespace Compiler
section
variable {X Z : Type} [DecidableEq X] {B H V U Y M Y' M' : Type}
theorem Plays.stack {R : Type} [Semiring R] [Fintype V]
    {A : X → Matrix (Z × V) (Z × U) R} {x : X}
    {i j : Z} {v : V → R} {u : U → R}
    (h : Plays (A x) i v j u) :
    Plays (stack A) (x,i) v (x,j) u := by
  apply h.lift (Prod.mk x) (by intro _ _ e; exact congrArg Prod.snd e)
  · simp [stack_apply]
  · rintro ⟨y,k⟩ hy v u
    have : x ≠ y := by rintro rfl; exact hy ⟨k,rfl⟩
    simp [stack_apply, this]
theorem Reads.stack [Fintype Y'] [Fintype M']
    {A : X → Matrix (Z × Y' × M') (Z × Y × M) ℂ} {x : X}
    {y' : Y' → H →₀ ℕ} {m' : M' → B ⊕ H →₀ ℕ}
    {y : Y → H →₀ ℕ} {m : M → B ⊕ H →₀ ℕ}
    {i : Z} {w : B → ℂ}
    (h : Reads (A x) y' m' y m i w) :
    Reads (stack A) y' m' y m (x,i) w :=
  fun v b t => (h v b t).stack
theorem Expands.stack {A : X → Matrix (Z × V) (Z × U) ℂ}
    {w : X → Z → B → ℂ} {K : Kernel B V U}
    (h : ∀ x, Expands (w x) K (A x)) :
    Expands (fun z => w z.1 z.2) K (stack A) := by
  choose a r e using h
  refine ⟨fun t => stackWire (fun x => a x t), ?_, ?_⟩
  · rintro t ⟨x,i⟩ ⟨y,j⟩
    by_cases hy : x = y
    · subst y
      simpa only [stackWire_apply, ite_true] using r x t i j
    · simp [stackWire_apply, hy]
  · rintro ⟨x,i⟩ ⟨y,j⟩ v u
    by_cases hy : x = y <;> simp [stack_apply, stackWire_apply, hy, e]
variable {R : Type} [Zero R]
theorem layout_stack (A : X → Matrix (Z × Y' × M') (Z × Y × M) R) :
    layout (stack A) = (stack (fun x => layout (A x))).submatrix
      (Prod.map (Equiv.prodAssoc ..) id) (Prod.map (Equiv.prodAssoc ..) id) := by
  ext
  simp only [MumfordTate.L.layout, Matrix.submatrix_apply, stack_apply]
  rfl
theorem stack_layout (A : X → Matrix (Z × Y' × M') (Z × Y × M) R) :
    stack (fun x => layout (A x)) = (layout (stack A)).submatrix
      (Prod.map (Equiv.prodAssoc ..).symm id) (Prod.map (Equiv.prodAssoc ..).symm id) := by
  rw [layout_stack]
  rfl
end
namespace Slots.Scale
variable {p : Scale}
theorem rank_mul (p : Scale) (b h : ℕ) (x z : ℝ) :
    p.rank b h (x*z) = x * p.rank b h z := by
  simp only [rank, mass, div_eq_mul_inv, mul_assoc]
theorem rank_prod (p : Scale) (b h : ℕ) (X Z : Type) [Fintype X] [Fintype Z] :
    p.rank b h (card (X × Z)) = card X * p.rank b h (card Z) := by
  rw [Fintype.card_prod, Nat.cast_mul, rank_mul]
variable {X B H Z Y M Y' M' A C A' C' : Type}
  [Fintype X] [DecidableEq X] [Fintype B] [Fintype H] [Fintype Z]
  [Fintype Y] [Fintype M] [Fintype Y'] [Fintype A] [Fintype A']
  {T : Matrix (C × M') (A × M) ℂ}
  {T' : Matrix (C' × M') (A' × M) ℂ}
  {F : X → Matrix (C × M') (A × M) ℂ}
section
variable [Fintype M'] [Fintype C] [Fintype C']
  {e : p.Chart B H Y M Y' M'}
  {pick : Z → (B → ℂ) → Prop}
theorem ready_iff :
    p.Ready e pick T ↔
    ∃ U : Matrix (Z × Y' × M') (Z × Y × M) ℂ,
      CloseFrom (p.rank (card B) (card H) (card Z)) (-p.target) (layout U) T ∧
      MatSmall (p.a * p.m) (layout U) ∧
      ∀ i w, pick i w → Reads U e.y' e.x' e.y e.x i w := by
  constructor
  · rintro ⟨_,_,_,n,s,r⟩
    exact ⟨_, ⟨_,_,n.symm⟩, s, r⟩
  · rintro ⟨_,⟨_,_,n⟩,s,r⟩
    exact ⟨_,_,_,n.symm,s,r⟩
theorem Ready.mono {pick' : Z → (B → ℂ) → Prop}
    (g : p.Ready e pick T) (sub : ∀ i w, pick' i w → pick i w) :
    p.Ready e pick' T := by
  obtain ⟨_,_,_,n,s,r⟩ := g
  exact ⟨_,_,_,n,s,fun i w h => r i w (sub i w h)⟩
theorem Ready.of_warp (g : p.Ready e pick T)
    {L : Matrix C C' ℂ} {R : Matrix A' A ℂ} (eq : T = warp L R T') :
    p.Ready e pick T' := by
  obtain ⟨_,n,s,r⟩ := ready_iff.mp g
  exact ready_iff.mpr ⟨_, n.trans_exact eq, s, r⟩
theorem Ready.stack {pick : X → Z → (B → ℂ) → Prop}
    (g : ∀ x, p.Ready e (pick x) (F x)) :
    p.Ready e (fun z : X × Z => pick z.1 z.2) (stack F) := by
  choose U ne s r using fun x => ready_iff.mp (g x)
  refine ready_iff.mpr ⟨Compiler.stack U, ?_, ?_, fun i w h =>
    Reads.stack (r i.1 i.2 w h)⟩
  · rw [rank_prod, layout_stack]
    exact (CloseFrom.stack ne).submatrix _ _
  · rw [layout_stack]
    exact (MatSmall.stack s).submatrix _ _
end
variable {h : ℕ} {P Q : ℝ} {K : Kernel B (Y' × M') (Y × M)}
  {w : Z → B → ℂ}
theorem ends_iff :
    p.Ends h P K w T ↔
    ∃ U, Expands w K U ∧
      CloseFrom (p.rank (card B) h (card Z)) (-P) T (layout U) := by
  constructor
  · rintro ⟨_,_,_,a,n⟩
    exact ⟨_, a, _, _, n⟩
  · rintro ⟨_,a,_,_,n⟩
    exact ⟨_,_,_,a,n⟩
theorem Ends.mono (g : p.Ends h P K w T) (le : Q ≤ P) : p.Ends h Q K w T := by
  obtain ⟨_,_,_,a,n⟩ := g
  exact ⟨_,_,_,a,n.mono le_rfl (neg_le_neg le)⟩
theorem Ends.submatrix (g : p.Ends h P K w T) (f : C' → C) (j : A' → A) :
    p.Ends h P K w (T.submatrix (Prod.map f id) (Prod.map j id)) := by
  obtain ⟨_,a,n⟩ := ends_iff.mp g
  exact ends_iff.mpr ⟨_, a, n.submatrix f j⟩
variable [Fintype M'] [Fintype C]
theorem Ends.warp (g : p.Ends h P K w T)
    {L : Matrix C' C ℂ} {R : Matrix A A' ℂ}
    {a b : ℝ} (l : MatSmall a L) (m : MatSmall b R)
    (le : Q + a + b + Real.log (card C) + Real.log (card A) ≤ P) :
    p.Ends h Q K w (warp L R T) := by
  obtain ⟨_,e,n⟩ := ends_iff.mp g
  exact ends_iff.mpr ⟨_, e, (n.warp l m).mono le_rfl (by linarith only [le])⟩
theorem Ends.stack {w : X → Z → B → ℂ} (g : ∀ x, p.Ends h P K (w x) (F x)) :
    p.Ends h P K (fun z : X × Z => w z.1 z.2) (stack F) := by
  choose U a ne using fun x => ends_iff.mp (g x)
  refine ends_iff.mpr ⟨Compiler.stack U, Expands.stack a, ?_⟩
  rw [rank_prod]
  exact (CloseFrom.stack ne).trans_submatrix (stack_layout U)
end Slots.Scale
end Compiler
end OAI.NumberTheory.Transcendence
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Core.Idle ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Compiler
namespace Idle
open Tensor.Sensor MatrixApprox
open scoped Kronecker
variable (D : Type) [Fintype D] [DecidableEq D]
variable {p q : Ports} {K K' : Type} {L cost : ℝ}
public abbrev ports (p : Ports) : Ports where
  A := D × p.A
  C := D × p.C
  W := p.W
  B := p.B
public def inflate [Zero K] (M : Gate p K) : Gate (ports D p) K :=
  stack (fun _ : D => M)
theorem add [AddMonoid K] (M N : Gate p K) :
    inflate D (M + N) = inflate D M + inflate D N := by
  ext cb aw
  simp only [inflate, ports, stack_apply, Matrix.add_apply]
  split
  · rfl
  · rw [add_zero]
theorem sub [AddGroup K] (M N : Gate p K) :
    inflate D (M - N) = inflate D M - inflate D N :=
  eq_sub_of_add_eq (by rw [← add, sub_add_cancel])
theorem map [Semiring K] [Semiring K'] (M : Gate p K) (f : K →+* K') :
    inflate D (p := p) (M.map f) = (inflate D M).map f :=
  (map_stack f (map_zero f) (fun _ : D => M)).symm
theorem lowRank [Field K] {M : Gate p K} {r : ℝ} (h : LowRank r M) :
    LowRank (Fintype.card D * r) (inflate D M) := by
  simpa [inflate] using LowRank.stack (fun _ : D => h)
theorem small [NormedField K] {M : Gate p K} {r : ℝ} (h : MatSmall r M) :
    MatSmall r (inflate D M) :=
  MatSmall.stack (fun _ : D => h)
public def restr [Zero K] (g : Restr p q K) : Restr (ports D p) (ports D q) K where
  a := stackWire (fun _ => g.a)
  c := stackWire (fun _ => g.c)
  b := g.b
  w := g.w
omit [Fintype D] in
theorem stack_kron {C C' B B' : Type} [Semiring K]
    (a : D → Matrix C' C K) (b : Matrix B' B K) :
    stack (fun i => a i ⊗ₖ b) = (stackWire a) ⊗ₖ b := by
  ext cb aw
  simp [stack_apply, stackWire_apply, ite_mul]
theorem act [Semiring K] (g : Restr p q K) (M : Gate p K) :
    inflate D (g.act M) = (restr D g).act (inflate D M) := by
  simp only [inflate, Restr.act, restr, ports, Matrix.kronecker]
  rw [stack_mul _ _, stack_mul _ _, stack_kron D (fun _ => g.c),
    stack_kron D (fun _ => g.a)]
open MvPolynomial in
theorem mem_zcl [Field K] {S : Set (Gate (ports D p) K)} {M : Gate p K}
    (h : M.asFn ∈ zcl (Gate.asFn '' {A | inflate D A ∈ S})) :
    (inflate D M).asFn ∈ zcl (Gate.asFn '' S) := by
  let indet : Gate p (MvPolynomial p.Index K) := Matrix.of fun i j => X (i,j)
  have he (A : Gate p K) :
      (fun i => eval A.asFn ((inflate D indet).asFn i)) = (inflate D A).asFn := by
    have eq : indet.map (eval A.asFn) = A := Matrix.ext fun _ _ => eval_X _
    change Gate.asFn ((inflate D indet).map (eval A.asFn)) = _
    rw [← map, eq]
  rw [← he]
  apply mapsTo_zcl_of_polynomial _ _ h
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨_, hA, (he A).symm⟩
public def game (G : Game L cost) : Game L cost where
  defeated t r M := G.defeated t (Fintype.card D * r) (inflate D M)
  mono ht hr := G.mono ht (mul_le_mul_of_nonneg_left hr (by positivity))
  restrict g h := by
    rw [act]
    exact G.restrict _ h
  add_rank h hl := by
    rw [add]
    refine G.add_rank ?_ (lowRank D hl)
    rwa [← mul_add]
  map_iff φ := by
    intros
    rw [map]
    exact G.map_iff _
  of_mem_zcl h := G.of_mem_zcl (mem_zcl D h)
  step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost hheight hstep :=
    G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost
      (fun v => by rw [← map]; exact small D (hheight v))
      (by
        intro v hv
        obtain ⟨N,hN,hm⟩ := hstep v hv
        exact ⟨_, hN, by rw [← map, ← sub]; exact small D hm⟩)
theorem defeated (G : Game L cost) {t r : ℝ} [Field K] [CharZero K] (M : Gate p K) :
    (game D G).defeated t r M ↔ G.defeated t (Fintype.card D * r) (inflate D M) := Iff.rfl
public abbrev target (s : Target) : Target := { s with I := D × s.I, finI := inferInstance }
public def split (s : Target) : (target D s).ports.A ≃ D × s.ports.A :=
  Equiv.prodAssoc D s.I _
theorem split_ideal (s : Target) [Zero K] [One K] :
    (target D s).ideal K = (inflate D (s.ideal K)).submatrix
      (Prod.map (split D s) id) (Prod.map (split D s) id) := by
  ext ⟨⟨⟨d',i'⟩,w',y'⟩,z,h'⟩ ⟨⟨⟨d,i⟩,w,h⟩,x,y⟩
  simp only [Target.ideal, target, ports, Target.ports, Matrix.of_apply, inflate,
    Matrix.submatrix_apply, stack_apply, Prod.map, split, Equiv.prodAssoc_apply, id_eq]
  split_ifs with h₁ h₂ h₃ h₂ h₃ <;> try rfl
  · cases h₁; exact (h₃ rfl).elim
  · cases h₁; exact (h₂ rfl).elim
  · cases h₃; cases h₂; exact (h₁ rfl).elim
theorem good {s : Target} (G : Defender (target D s)) {M : Gate s.ports ℂ}
    (h : (game D G.toGame).defeated 0 0 M)
    (he : MatSmall (-(s.R ^ 100 * s.L)) (M - s.ideal ℂ)) : False := by
  let f := Prod.map (split D s) (@id s.ports.B)
  let g := Prod.map (split D s) (@id s.ports.W)
  apply G.good (M := (inflate D M).submatrix f g)
  · rw [defeated, mul_zero] at h
    exact Game.lost.submatrix h (split D s) id (split D s) id
  · have e := small D he
    rw [sub] at e
    rw [split_ideal]
    exact fun i j => e (f i) (g j)
end Idle
end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Compiler.Core.Numeric ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Compiler
namespace Setup
open Classical
open Tensor.Sensor Real
open Fintype (card)
variable (s : Setup)
public abbrev XGrid := s.B → Fin s.k
public abbrev YGrid := s.H → Fin s.k
public abbrev ZGrid := s.B → Fin (2*s.k)
public abbrev Extra := Fin (s.k ^ s.b)
public def plus (x y : s.XGrid) : s.ZGrid :=
  fun i => ⟨(x i).val + (y i).val, by have := (x i).isLt; have := (y i).isLt; omega⟩
public def bits := logb 2 s.k
public abbrev raw : Target where
  I := s.I
  X := s.XGrid
  Y := s.YGrid
  Z := s.ZGrid
  add := s.plus
  γ := s.Λ ^ 8 / s.bits
  ν := (s.b - s.Λ⁻¹ / 2) * s.bits
  τ := (s.h + s.Λ⁻¹ / 8) * s.bits
  C := s.Λ ^ 4
  R := s.R
  L := s.L
public abbrev sensor : Target := Idle.target s.Extra s.raw
public def inducedGame (G : Defender s.sensor) : Game s.L s.cost := Idle.game s.Extra G.toGame
theorem cardI : (card s.sensor.I : ℝ) = (s.k : ℝ)^s.b * card s.I := by
  simp [sensor, Idle.target, raw, Extra]
theorem cardX : (card s.sensor.X : ℝ) = (s.k : ℝ)^s.b := by
  simp [sensor, Idle.target, raw, XGrid, b]
theorem cardY : (card s.sensor.Y : ℝ) = (s.k : ℝ)^s.h := by
  simp [sensor, Idle.target, raw, YGrid, h]
theorem cardZ : (card s.sensor.Z : ℝ) = (2*(s.k : ℝ))^s.b := by
  simp [sensor, Idle.target, raw, ZGrid, b]
theorem bitX : s.sensor.bitX = s.b * s.bits := by
  rw [Target.bitX, s.cardX, logb_pow]
  rfl
theorem bitY : s.sensor.bitY = s.h * s.bits := by
  rw [Target.bitY, s.cardY, logb_pow]
  rfl
private theorem log2_low : 1/2 ≤ log 2 := by
  have := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
  rw [log_inv] at this
  linarith
private theorem log2_pos : 0 < log 2 := log_pos (by norm_num)
private theorem log2_high : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)]
private theorem logb_high {x : ℝ} (hx : 0 ≤ log x) : logb 2 x ≤ 2 * log x := by
  rw [logb, div_le_iff₀ log2_pos]
  nlinarith [log2_low]
private theorem rate (w : ℝ) : (2 : ℝ) ^ (w * s.bits) = exp (w * log s.k) := by
  rw [rpow_def_of_pos (by norm_num), bits, logb]
  congr 1
  field_simp [log2_pos.ne']
namespace Valid
variable {s} (v : s.Valid)
include v
theorem slack100 : 100 ≤ s.Λ := by
  have hb : (0 : ℝ) ≤ s.b := by positivity
  have hh : (0 : ℝ) ≤ s.h := by positivity
  linarith [v.slack]
theorem slack1 : 1 ≤ s.Λ := (by norm_num : (1 : ℝ) ≤ 100).trans v.slack100
theorem slack0 : 0 < s.Λ := zero_lt_one.trans_le v.slack1
theorem slack_sum : (s.b : ℝ) + s.h ≤ s.Λ := by linarith [v.slack]
theorem slack_b : (s.b : ℝ) ≤ s.Λ :=
  (le_add_of_nonneg_right (by positivity)).trans v.slack_sum
theorem slack_h : (s.h : ℝ) ≤ s.Λ :=
  (le_add_of_nonneg_left (by positivity)).trans v.slack_sum
theorem rise {n : ℕ} (hn : 1 ≤ n) : s.Λ ≤ s.Λ^n := by
  simpa using pow_le_pow_right₀ v.slack1 hn
theorem square_big : 10000 ≤ s.Λ^2 := by nlinarith [v.slack100]
theorem log_low {n : ℕ} (hn : n ≤ 100) : s.Λ^n ≤ log s.k :=
  (pow_le_pow_right₀ v.slack1 hn).trans v.size
theorem log_slack : s.Λ ≤ log s.k := (v.rise (by decide)).trans v.size
theorem log_pos : 0 < log s.k := v.slack0.trans_le v.log_slack
theorem k_one : (1 : ℝ) ≤ s.k :=
  (lt_of_not_ge fun e => v.log_pos.not_ge (log_nonpos (by positivity) e)).le
theorem k_pos : (0 : ℝ) < s.k := zero_lt_one.trans_le v.k_one
theorem k_nat : 0 < s.k := by exact_mod_cast v.k_pos
theorem k_log : log s.k ≤ (s.k : ℝ) :=
  (log_le_sub_one_of_pos v.k_pos).trans (sub_le_self _ zero_le_one)
theorem k_slack : s.Λ ≤ s.k := v.log_slack.trans v.k_log
theorem idle_one : (1 : ℝ) ≤ card s.I := by
  let := v.idle
  exact_mod_cast (Fintype.card_pos (α := s.I))
theorem idle_pos : (0 : ℝ) < card s.I := zero_lt_one.trans_le v.idle_one
theorem L_pow {n : ℕ} (hn : n ≤ s.b + 1) : (s.k : ℝ)^n ≤ s.L := by
  apply (pow_le_pow_right₀ v.k_one hn).trans
  apply le_trans _ v.length
  have kp := pow_nonneg v.k_pos.le (s.b+1)
  linarith [log_nonneg v.idle_one]
theorem L_sq : (s.k : ℝ)^2 ≤ s.L :=
  v.L_pow (by have := v.pos; omega)
theorem L_k : (s.k : ℝ) ≤ s.L := by
  simpa using (v.L_pow (n := 1) (by omega))
theorem L_pos : 0 < s.L := v.k_pos.trans_le v.L_k
theorem log_bits : log s.k ≤ s.bits := by
  rw [bits, logb, le_div_iff₀ log2_pos]
  exact mul_le_of_le_one_right v.log_pos.le log2_high
theorem bits_pos : 0 < s.bits := v.log_pos.trans_le v.log_bits
theorem bitI : s.sensor.bitI = s.b * s.bits + logb 2 (card s.I) := by
  rw [Target.bitI, s.cardI, logb_mul (pow_ne_zero _ v.k_pos.ne') v.idle_pos.ne', logb_pow]
  rfl
theorem bitZ : s.sensor.bitZ = s.b + s.sensor.bitX := by
  have log2 : logb 2 2 = 1 := div_self log2_pos.ne'
  rw [Target.bitZ, s.cardZ, logb_pow, logb_mul (by norm_num) v.k_pos.ne',
    log2, mul_add, mul_one, s.bitX]
  rfl
theorem gamma_pos : 0 < s.sensor.γ :=
  div_pos (pow_pos v.slack0 _) v.bits_pos
theorem state : s.sensor.N ≤ s.sensor.L := by
  rw [Target.N, Target.M, v.bitI, s.bitX, s.bitY, ← add_mul]
  have hid := log_nonneg v.idle_one
  have I := logb_high hid
  have bits := v.bits_pos
  have sq := pow_le_pow_right₀ v.k_one (show 2 ≤ s.b + 1 by have := v.pos; omega)
  have B : s.Λ * s.bits ≤ 2 * (s.k : ℝ)^2 := calc
    _ ≤ (s.k : ℝ) * (2 * (s.k : ℝ)) :=
      mul_le_mul v.k_slack
        ((logb_high v.log_pos.le).trans (by gcongr; exact v.k_log))
        bits.le v.k_pos.le
    _ = _ := by ring
  change _ ≤ s.L
  linarith [mul_le_mul_of_nonneg_right v.slack_sum bits.le,
    mul_le_mul_of_nonneg_right v.slack_b bits.le, v.length, sq_nonneg (s.k : ℝ)]
theorem gap : 1000 * s.sensor.C ≤
    s.sensor.γ * (s.sensor.bitX + 2 * s.sensor.bitY - s.sensor.ν - 2 * s.sensor.τ) := by
  rw [s.bitX, s.bitY]
  have f := v.slack0
  have b := v.bits_pos
  simp only
  have cube : 4000 ≤ s.Λ^3 := calc
    _ ≤ s.Λ^2 := le_trans (by norm_num) v.square_big
    _ ≤ _ := pow_le_pow_right₀ v.slack1 (by decide)
  calc
    _ ≤ s.Λ^3 / 4 * s.Λ^4 := by gcongr; linarith
    _ = _ := by field_simp; ring
theorem excess : s.sensor.γ * s.sensor.M ≤ s.sensor.R := by
  have b := v.bits_pos
  rw [Target.M, s.bitX, s.bitY, ← add_mul]
  simp only [R]
  calc
    _ = s.Λ^8 * ((s.b : ℝ) + s.h) := by field_simp
    _ ≤ s.Λ^8 * s.Λ^2 :=
      mul_le_mul_of_nonneg_left (v.slack_sum.trans (v.rise (by decide)))
        (pow_nonneg v.slack0.le _)
    _ = _ := by ring
theorem valid_sensor : s.sensor.Valid where
  idle := by
    have : (0 : ℝ) < card s.sensor.I := by
      rw [s.cardI]
      exact mul_pos (pow_pos v.k_pos _) v.idle_pos
    exact Fintype.card_pos_iff.mp (by exact_mod_cast this)
  read := ⟨fun _ => ⟨0,v.k_nat⟩⟩
  swap := ⟨fun _ => ⟨0,v.k_nat⟩⟩
  inj_left w x y e := by
    funext i
    have h := congrArg (fun z : s.ZGrid => (z i).val) e
    exact Fin.ext (Nat.add_right_cancel (m := (w i).val) h)
  inj_right x w y e := by
    funext i
    have h := congrArg (fun z : s.ZGrid => (z i).val) e
    exact Fin.ext (Nat.add_left_cancel (n := (x i).val) h)
  expansion := by
    rw [v.bitZ, add_comm]
    exact add_le_add le_rfl (v.slack_b.trans (v.rise (n := 4) (by decide)))
  slope_pos := v.gamma_pos
  slope := by
    rw [show s.sensor.γ = _ / s.bits from rfl, div_le_iff₀ v.bits_pos]
    have low := (v.log_low (n := 9) (by decide)).trans v.log_bits
    have nn := pow_nonneg v.slack0.le 8
    linarith [mul_le_mul_of_nonneg_right v.slack100 nn]
  cells := by
    have hb : (1 : ℝ) ≤ s.b := by exact_mod_cast v.pos
    change 0 ≤ (_ - _) * s.bits
    exact mul_nonneg (by linarith [inv_le_one_of_one_le₀ v.slack1]) v.bits_pos.le
  slants := by
    have := v.slack0
    have := v.bits_pos
    change 0 ≤ (_ + _) * s.bits
    positivity
  slack := by
    change 10 ≤ s.Λ^4
    linarith [v.slack100, v.rise (n := 4) (by decide)]
  gap := v.gap
  slack_le := pow_le_pow_right₀ v.slack1 (by decide : 4 ≤ 10)
  excess := v.excess
  excess_le := (v.log_low (n := 10) (by decide)).trans (v.k_log.trans v.L_k)
  state := v.state
  catalyst := by
    rw [s.cardX]
    exact v.L_pow (by omega)
theorem M_eq : (2 : ℝ)^s.sensor.M = (s.k : ℝ)^(s.b+s.h) := by
  rw [Target.M, rpow_add (by norm_num), Target.bitX, Target.bitY, s.cardX, s.cardY,
    rpow_logb (by norm_num) (by norm_num) (pow_pos v.k_pos _),
    rpow_logb (by norm_num) (by norm_num) (pow_pos v.k_pos _), pow_add]
theorem N_eq : (2 : ℝ)^s.sensor.N =
    (s.k : ℝ)^s.b * card s.I * (s.k : ℝ)^(s.b+s.h) := by
  rw [Target.N, rpow_add (by norm_num), Target.bitI, s.cardI, v.M_eq,
    rpow_logb (by norm_num) (by norm_num) (mul_pos (pow_pos v.k_pos _) v.idle_pos)]
theorem budget_sensor :
    card s.Extra * s.budget ≤ s.sensor.rankBudget := by
  have loss : exp (-(s.Λ^12)) ≤ (2 : ℝ)^(-(1000*s.sensor.R)) := by
    rw [rpow_def_of_pos (by norm_num), exp_le_exp, mul_neg, neg_le_neg_iff]
    change log 2 * (1000 * s.Λ^10) ≤ s.Λ^12
    rw [← mul_assoc, show s.Λ^12 = s.Λ^2 * s.Λ^10 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [log2_high, v.square_big])
      (pow_nonneg v.slack0.le _)
  rw [budget, Target.rankBudget, sub_eq_add_neg, rpow_add (by norm_num),
    rpow_add (by norm_num), v.N_eq, v.M_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left loss (by positivity))
  simp only [Extra, Fintype.card_fin, Nat.cast_pow, two_mul, pow_add]
  apply le_of_eq
  ring
private theorem pad {n : ℕ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (d : ℕ) (hd : d ≤ s.b) :
    ((s.k : ℝ) + n)^d ≤ exp (2*s.Λ^2) * (s.k : ℝ)^d := by
  have sum : (s.k : ℝ) + n ≤ exp (2*s.Λ) * s.k := by
    calc
      _ ≤ (1 + exp s.Λ) * s.k := by linarith
      _ ≤ _ := by
        rw [two_mul, exp_add]
        have h : 2 ≤ exp s.Λ := by linarith [v.slack1, add_one_le_exp s.Λ]
        exact mul_le_mul_of_nonneg_right (by nlinarith) v.k_pos.le
  refine (pow_le_pow_left₀ (by positivity) sum _).trans ?_
  rw [mul_pow, ← exp_nat_mul]
  have : (d : ℝ) ≤ s.Λ := (Nat.cast_le.mpr hd).trans v.slack_b
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by nlinarith [v.slack0]))
    (by positivity)
private theorem reserve : 100*s.Λ^2 ≤ s.Λ⁻¹ * log s.k := by
  rw [← div_eq_inv_mul, le_div_iff₀ v.slack0]
  have low := v.log_low (n := 4) (by decide)
  linarith [mul_le_mul_of_nonneg_right v.slack100 (pow_nonneg v.slack0.le 3)]
theorem count {n d : ℕ} {g : ℝ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (hd : d ≤ s.b)
    (hg₀ : 0 ≤ g)
    (hg : g * (s.k : ℝ)^d ≤ exp (((s.b : ℝ) - s.Λ⁻¹) * log s.k)) :
    g * ((s.k : ℝ) + n)^d ≤ (2 : ℝ)^s.sensor.ν := by
  refine (mul_le_mul_of_nonneg_left (v.pad hn d hd) hg₀).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans ?_
  rw [← exp_add, show s.sensor.ν = _ * s.bits from rfl, s.rate, exp_le_exp]
  linarith [v.reserve, v.square_big]
private theorem double : 2 * exp s.Λ ≤ exp (2*s.Λ) := by
  rw [two_mul s.Λ, exp_add]
  exact mul_le_mul_of_nonneg_right
    (by linarith [v.slack1, add_one_le_exp s.Λ]) (exp_pos _).le
theorem slant : 2 * exp s.Λ * (s.k : ℝ)^s.h ≤ (2 : ℝ)^s.sensor.τ := by
  refine (mul_le_mul_of_nonneg_right v.double (by positivity)).trans ?_
  conv_lhs => rhs; rw [← exp_log v.k_pos, ← exp_nat_mul]
  rw [← exp_add, show s.sensor.τ = _ * s.bits from rfl, s.rate, exp_le_exp]
  linarith [v.reserve, v.rise (n := 2) (by decide), v.slack0]
theorem mass {n d : ℕ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (hd : d ≤ s.b) :
    ((s.k : ℝ)+n)^d *
      ((s.k : ℝ)^(s.b-d) * (exp s.Λ * card s.I * (s.k : ℝ)^s.b)) *
      (2 * exp s.Λ * (s.k : ℝ)^s.h)
      ≤ (2 : ℝ)^(s.sensor.N + s.sensor.C) := by
  have cost : exp (2*s.Λ^2) * exp s.Λ * (2 * exp s.Λ) ≤ (2 : ℝ)^s.sensor.C := by
    refine (mul_le_mul_of_nonneg_left v.double (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, rpow_def_of_pos (by norm_num), exp_le_exp]
    change _ ≤ log 2 * s.Λ^4
    have h4 := pow_nonneg v.slack0.le 4
    linarith [mul_le_mul_of_nonneg_right v.square_big (sq_nonneg s.Λ),
      v.rise (n := 2) (by decide), mul_le_mul_of_nonneg_right log2_low h4]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (v.pad hn d hd) (by positivity)) (by positivity)).trans ?_
  rw [rpow_add (by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by positivity))
  rw [v.N_eq, pow_add]
  conv_rhs =>
    lhs; lhs; lhs
    rw [← Nat.sub_add_cancel hd, pow_add]
  apply le_of_eq
  ring
theorem vertical {n : ℕ} (hn : log n ^ 4 ≤ log s.k) :
    2 * √s.sensor.γ * logb 2 n ≤ s.sensor.C ∧ logb 2 n ≤ s.sensor.L := by
  have hn₀ : 0 ≤ log n := by
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    · exact log_nonneg (by exact_mod_cast h)
  have a : 16 * log n ^ 2 ≤ log s.k := by
    have low := v.log_low (n := 2) (by decide)
    linarith [sq_nonneg (log n ^ 2 - 16), v.square_big]
  constructor
  · refine (mul_le_mul_of_nonneg_left (logb_high hn₀) (by positivity)).trans ?_
    have c : 0 ≤ s.sensor.C := pow_nonneg v.slack0.le 4
    apply (sq_le_sq₀ (by positivity) c).mp
    rw [mul_pow, mul_pow, sq_sqrt v.gamma_pos.le]
    calc
      _ = s.sensor.γ * (16 * log n ^ 2) := by ring
      _ ≤ s.sensor.γ * s.bits :=
        mul_le_mul_of_nonneg_left (a.trans v.log_bits) v.gamma_pos.le
      _ = _ := by
        change s.Λ ^ 8 / s.bits * s.bits = (s.Λ^4)^2
        rw [div_mul_cancel₀ _ v.bits_pos.ne', ← pow_mul]
  · apply (logb_high hn₀).trans
    apply le_trans _ (v.k_log.trans v.L_k)
    linarith [v.log_slack, v.slack100, sq_nonneg (log n - 1)]
end Valid
public def fee (q : ℝ) : ℝ := s.Λ ^ 2 * (s.L + q)
namespace Valid
variable {s} (v : s.Valid) {q : ℝ}
include v
theorem fee_ge (hq : 0 ≤ q) : q ≤ s.fee q := by
  have add : q ≤ s.L + q := le_add_of_nonneg_left v.L_pos.le
  exact add.trans (le_mul_of_one_le_left (hq.trans add) (one_le_pow₀ v.slack1))
theorem coeff_cost (hq : 0 ≤ q) {a r : ℕ} (ha₁ : (a : ℝ) ≤ s.Λ) (hr : r ≤ 3*s.k) :
    a * (r * (2 * ((3*s.k : ℕ) : ℝ) + 1)) ≤ s.fee q := by
  have slack := v.slack0
  have r' : (r : ℝ) ≤ 3*s.k := by exact_mod_cast hr
  push_cast
  calc
    _ ≤ s.Λ * ((3*s.k) * (7*s.k)) := by
      gcongr
      linarith [v.k_one]
    _ = s.Λ * 21 * (s.k : ℝ)^2 := by ring
    _ ≤ s.Λ^2 * (s.L + q) := by
      rw [sq s.Λ]
      gcongr
      · linarith [v.slack100]
      · linarith [v.L_sq]
theorem sample_cost (hq : 0 ≤ q) :
    s.b * (s.k * (2 * ((3*s.k : ℕ) : ℝ) + 2) + ((s.k - 1 : ℕ) : ℝ) * (q / s.k))
      ≤ s.fee q := by
  have slack := v.slack0
  have qk := div_nonneg hq v.k_pos.le
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ s.Λ * (s.k * (8*s.k) + s.k * (q / s.k)) := by
      gcongr
      · exact v.slack_b
      · linarith [v.k_one]
      · omega
    _ = s.Λ * (8 * (s.k : ℝ)^2 + q) := by
      rw [mul_div_cancel₀ _ v.k_pos.ne']
      ring
    _ ≤ s.Λ * (s.Λ * (s.L + q)) := by
      rw [mul_add _ s.L]
      gcongr
      · linarith [v.slack100]
      · exact v.L_sq
      · exact le_mul_of_one_le_left hq v.slack1
    _ = _ := by rw [← mul_assoc, ← sq, fee]
theorem threshold_fee (hq : 0 ≤ q) :
    14 * s.fee q + s.R^100 * s.L ≤ s.threshold q := by
  have big := v.rise (n := 10) (by decide)
  have R₂ : s.Λ ^ 2 ≤ s.R := pow_le_pow_right₀ v.slack1 (by decide)
  have R₁ : 1 ≤ s.R := v.slack1.trans big
  have R₀ := pow_nonneg (zero_le_one.trans R₁) 100
  have le : s.Λ^2 ≤ s.R^100 := by
    apply R₂.trans
    simpa using pow_le_pow_right₀ R₁ (show 1 ≤ 100 by decide)
  have c : 14 * s.Λ^2 + s.R^100 ≤ s.R^101 := calc
    _ ≤ s.R^100 * 15 := by linarith
    _ ≤ s.R^100 * s.R := mul_le_mul_of_nonneg_left
      (le_trans (by norm_num) (v.slack100.trans big)) R₀
    _ = _ := (pow_succ _ _).symm
  calc
    _ ≤ (14 * s.Λ^2 + s.R^100) * (s.L + q) := by
      rw [add_mul, mul_assoc, fee]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq) R₀)
    _ ≤ _ := mul_le_mul_of_nonneg_right c (add_nonneg v.L_pos.le hq)
end Valid
end Setup
end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open Finset Matrix Polynomial
open MatrixApprox
variable {ι R K : Type*} {n : ℕ}
section Vander
variable [CommSemiring R] (z : ι → R)
public def vander (n : ℕ) (z : ι → R) : Matrix ι (Fin n) R :=
  .of fun i j => z i ^ (j : ℕ)
theorem vander_apply (i : ι) (j : Fin n) : vander n z i j = z i ^ (j : ℕ) := rfl
theorem vander_mulVec_coeff {p : R[X]} (hp : p.natDegree < n) :
    vander n z *ᵥ (fun j => p.coeff j) = fun i => p.eval (z i) := by
  ext i
  rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
  simp only [mulVec, dotProduct, vander_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _
end Vander
theorem vander_eq_rectVandermonde [CommRing R] (n : ℕ) (z : ι → R) :
    vander n z = rectVandermonde z 1 n := by
  ext; simp [vander_apply, rectVandermonde_apply]
theorem vander_eq_vandermonde [CommRing R] (z : Fin n → R) :
    vander n z = vandermonde z := rfl
section Interp
variable [Field K] [Fintype ι] {z : ι → K}
open Classical in
public def lagrange (n : ℕ) (z : ι → K) : Matrix (Fin n) ι K :=
  .of fun j i => (Lagrange.basis univ z i).coeff j
theorem lagrange_apply [DecidableEq ι] (j : Fin n) (i : ι) :
    lagrange n z j i = (Lagrange.basis univ z i).coeff j := by
  unfold lagrange
  rw [of_apply]
  congr!
theorem vander_mul_lagrange_of_le [DecidableEq ι] (hc : Fintype.card ι ≤ n)
    (hz : Function.Injective z) :
    vander n z * lagrange n z = 1 := by
  ext i j
  simp only [Matrix.mul_apply, lagrange_apply, Matrix.one_apply]
  have hd : (Lagrange.basis univ z j).natDegree < n := by
    rw [Lagrange.natDegree_basis hz.injOn (mem_univ j), card_univ]
    exact (Nat.pred_lt (Fintype.card_pos_iff.mpr ⟨j⟩).ne').trans_le hc
  refine (congrFun (vander_mulVec_coeff z hd) i).trans ?_
  split
  · subst j
    exact Lagrange.eval_basis_self hz.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne (Ne.symm ‹_›) (mem_univ i)
theorem lagrange_mulVec [DecidableEq ι] (r : ι → K) :
    lagrange n z *ᵥ r = fun j : Fin n => (Lagrange.interpolate univ z r).coeff j := by
  ext j
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    mulVec, dotProduct, lagrange_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _
theorem lagrange_mulVec_eval (hz : Function.Injective z)
    {p : K[X]} (hp : p.degree < Fintype.card ι) :
    lagrange n z *ᵥ (fun i => p.eval (z i)) = fun j : Fin n => p.coeff j := by
  classical
  simp only [lagrange_mulVec, ← Lagrange.eq_interpolate hz.injOn (by rwa [card_univ])]
theorem lagrange_mul_vander_of_le [DecidableEq (Fin n)] (hc : n ≤ Fintype.card ι)
    (hz : Function.Injective z) :
    lagrange n z * vander n z = 1 := by
  ext i j
  have hd : (X ^ (j : ℕ) : K[X]).degree < Fintype.card ι := by
    rw [degree_X_pow]
    exact_mod_cast j.isLt.trans_le hc
  simpa only [mulVec, dotProduct, eval_X_pow, coeff_X_pow, Matrix.mul_apply, vander_apply,
    Matrix.one_apply, Fin.val_inj] using congrFun (lagrange_mulVec_eval (n := n) hz hd) i
public def vanderCoord (hc : Fintype.card ι = n) (hz : Function.Injective z) :
    Coord ι (Fin n) K where
  mat := vander n z
  inv := lagrange n z
  mat_inv := vander_mul_lagrange_of_le hc.le hz
  inv_mat := lagrange_mul_vander_of_le hc.ge hz
end Interp
theorem vandermonde_inv_eq_lagrange [Field K] {z : Fin n → K}
    (hz : Function.Injective z) : (vandermonde z)⁻¹ = lagrange n z :=
  inv_eq_right_inv (vander_mul_lagrange_of_le (Fintype.card_fin n).le hz)
section Abv
variable [Field K] {v : AbsoluteValue K ℝ} {c : ℝ}
  (hsub : ∀ x y, v (x - y) ≤ c * max (v x) (v y))
include hsub
private theorem c_nonneg : 0 ≤ c := by
  have : 1 ≤ c := by simpa using hsub 1 0
  exact zero_le_one.trans this
private theorem bound_divisor_mul (x y : K) {p : K[X]} {M : ℝ}
    (hp : ∀ k, v (p.coeff k) ≤ M) (k : ℕ) :
    v ((Lagrange.basisDivisor x y * p).coeff k)
      ≤ ((v (x - y))⁻¹ * c * max 1 (v y)) * M := by
  rw [Lagrange.basisDivisor, mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_C_mul,
    map_mul, map_inv₀, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (v.nonneg _))
  refine (hsub _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (c_nonneg hsub)
  have hM := (v.nonneg _).trans (hp k)
  rw [max_mul_of_nonneg _ _ hM, one_mul, map_mul]
  refine max_le_max ?_ (mul_le_mul_of_nonneg_left (hp k) (v.nonneg _))
  cases k with
  | zero => simpa using hM
  | succ k => rw [coeff_X_mul]; exact hp k
theorem abv_basis_coeff [DecidableEq ι] (s : Finset ι) (z : ι → K) (i : ι) (k : ℕ) :
    v ((Lagrange.basis s z i).coeff k) ≤
      ∏ p ∈ s.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  unfold Lagrange.basis
  induction s.erase i using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    exact bound_divisor_mul hsub _ _ ih _
theorem abv_lagrange [Fintype ι] [DecidableEq ι] (z : ι → K) (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤
      ∏ p ∈ univ.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  rw [lagrange_apply]
  exact abv_basis_coeff hsub _ _ _ _
open Real (exp)
theorem abv_lagrange_le_exp [Fintype ι] {z : ι → K} {C h b : ℝ}
    (hc : c ≤ exp C)
    (hh : 0 ≤ h) (hv : ∀ i, v (z i) ≤ exp h)
    (hs : ∀ i i', i ≠ i' → exp (-b) ≤ v (z i - z i'))
    (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤ exp ((Fintype.card ι - 1 : ℝ) * (C + h + b)) := by
  classical
  refine (abv_lagrange hsub z j i).trans ?_
  have hcard : (Fintype.card ι - 1 : ℝ) = (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  rw [hcard, Real.exp_nat_mul, ← prod_const]
  have c0 := c_nonneg hsub
  apply prod_le_prod
  · exact fun _ _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr (v.nonneg _)) c0) (by positivity)
  intro p hpi
  have hb : (v (z i - z p))⁻¹ ≤ exp b := by
    simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) (hs i p (mem_erase.mp hpi).1.symm)
  rw [add_comm _ b, ← add_assoc, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hb hc c0 (by positivity))
    (max_le (Real.one_le_exp hh) (hv p)) (by positivity) (by positivity)
end Abv
open Real (exp)
section Norm
variable [NormedField K] {z : ι → K} {h : ℝ}
theorem small_vander (hh : 0 ≤ h) (hv : ∀ i, ‖z i‖ ≤ exp h) :
    MatSmall (n * h) (vander n z) := by
  intro i j
  rw [vander_apply, norm_pow, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hv i) _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hh) j.isLt.le)
public structure Tame (h : ℝ) (z : ι → K) : Prop where
  nonneg : 0 ≤ h
  norm_le (i : ι) : ‖z i‖ ≤ exp h
  sep (i i' : ι) : i ≠ i' → exp (-h) ≤ ‖z i - z i'‖
theorem Tame.injective (hz : Tame h z) : Function.Injective z := by
  intro i i' he
  by_contra hne
  have := (Real.exp_pos _).trans_le (hz.sep _ _ hne)
  simp [he] at this
theorem Tame.mono (hz : Tame h z) {h' : ℝ} (le : h ≤ h') : Tame h' z where
  nonneg := hz.nonneg.trans le
  norm_le i := (hz.norm_le i).trans (Real.exp_le_exp.mpr le)
  sep i j hij := (Real.exp_le_exp.mpr (neg_le_neg le)).trans (hz.sep i j hij)
theorem Tame.small_vander (hz : Tame h z) :
    MatSmall (n * h) (vander n z) :=
  Grid.small_vander hz.nonneg hz.norm_le
variable [Fintype ι]
theorem Tame.small_lagrange (hz : Tame h z) :
    MatSmall (Fintype.card ι * (2 * h + 1)) (lagrange n z) := by
  have hsub : ∀ x y : K, ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    intro x y
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hc : 2 ≤ exp 1 := (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1)
  intro j i
  refine (abv_lagrange_le_exp (v := NormedField.toAbsoluteValue K) hsub hc hz.nonneg
    hz.norm_le hz.sep j i).trans (Real.exp_le_exp.mpr ?_)
  linarith [hz.nonneg]
theorem Tame.small_coord (hz : Tame h z) (hc : Fintype.card ι = n) :
    (vanderCoord hc hz.injective).Small (n * (2 * h + 1)) := by
  subst n
  refine ⟨fun i j => (hz.small_vander i j).trans (Real.exp_le_exp.mpr ?_), hz.small_lagrange⟩
  exact mul_le_mul_of_nonneg_left (by linarith [hz.nonneg]) (by positivity)
theorem small_vandermonde_inv {z : Fin n → K} (hz : Tame h z) :
    MatSmall (n * (2 * h + 1)) (vandermonde z)⁻¹ := by
  rw [vandermonde_inv_eq_lagrange hz.injective]
  exact (hz.small_coord (Fintype.card_fin n)).2
end Norm
end OAI.NumberTheory.Transcendence.Grid
end
end
end

namespace OAI.MT
public def M8 : Prop := ∀ [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.Perfect] [OAI.NumberTheory.Transcendence.Curves.FreeLine] [OAI.NumberTheory.Transcendence.Curves.ProGalois] [OAI.NumberTheory.Transcendence.Drive.Closure], OAI.NumberTheory.Transcendence.Curves.CoverReadyQual → OAI.NumberTheory.Transcendence.LoopD.DQual → OAI.NumberTheory.Transcendence.MixedTate.Hoffman.ActorAssembly
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.MT.M3 → OAI.MT.M7 → OAI.MT.M8
def H2 : Prop := OAI.MT.M1 → OAI.MT.M2 → OAI.MT.M3 → OAI.MT.M4 → OAI.MT.M5 → OAI.MT.M6 → OAI.MT.M7 → OAI.MT.M8 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 (h1 hm3 hm7)
end OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
