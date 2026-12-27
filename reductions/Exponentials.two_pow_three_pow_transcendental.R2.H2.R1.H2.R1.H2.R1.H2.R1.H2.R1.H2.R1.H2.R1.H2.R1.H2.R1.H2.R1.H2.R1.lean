import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
This closed atomic reduction tree partitions the 649-module (~6.72 MB stripped)
proof into 15 reductions and 16 leaf proofs, each <= 460 KB and <= 60 local
definitions per reduction. The `scl` tactic / `Arith.Scl.*` and `generic_point`
modules were replaced with direct Mathlib proofs, and all disallowed `set_option`,
`attribute`, `notation`, and `@[...]` directives were replaced with plain Lean 4.33.1.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Groups.RSys.Hom ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.RSys
open Matrix
open scoped Kronecker
open Function (Injective Surjective Bijective Exact)
variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m l p : Type}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l] [DecidableEq p] [Fintype p]
variable (X : RSys K I n) (Y : RSys K I m) (Z : RSys K I l) (W : RSys K I p)
lemma dR_eq_iff {f d : Matrix m n ℂ} :
    X.dR Y f = d ↔ d * X.P.val = Y.P.val * f := by
  rw [dR, gl_mul_inv_eq, eq_comm]
lemma dR_comm (f : Matrix m n ℂ) :
    X.dR Y f * X.P.val = Y.P.val * f :=
  (X.dR_eq_iff Y).mp rfl
lemma dR_comm_inv (f : Matrix m n ℂ) :
    f * (X.P⁻¹).val = (Y.P⁻¹).val * X.dR Y f :=
  msq_inv (X.dR_comm Y f)
lemma dR_add (f g : Matrix m n ℂ) :
    X.dR Y (f + g) = X.dR Y f + X.dR Y g := by
  simp only [dR, Matrix.mul_add, Matrix.add_mul]
lemma dR_smul (c : ℂ) (f : Matrix m n ℂ) :
    X.dR Y (c • f) = c • X.dR Y f := by
  simp only [dR, Matrix.mul_smul, Matrix.smul_mul]
public def dREquiv : Matrix m n ℂ ≃ₗ[ℂ] Matrix m n ℂ where
  toFun := X.dR Y
  map_add' := X.dR_add Y
  map_smul' := X.dR_smul Y
  invFun := fun d => (Y.P⁻¹).val * (d * X.P.val)
  left_inv f := by simp only [dR_comm, gl_inv_mul_cancel_left]
  right_inv d := by simp only [dR_eq_iff, gl_mul_inv_cancel_left]
lemma dR_injective : Injective (X.dR Y) := (X.dREquiv Y).injective
lemma dR_surjective : Surjective (X.dR Y) := (X.dREquiv Y).surjective
@[simp]
lemma dR_zero : X.dR Y 0 = 0 := map_zero (X.dREquiv Y)
lemma dR_neg (f : Matrix m n ℂ) : X.dR Y (-f) = -X.dR Y f :=
  map_neg (X.dREquiv Y) f
lemma dR_sub (f g : Matrix m n ℂ) :
    X.dR Y (f - g) = X.dR Y f - X.dR Y g :=
  map_sub (X.dREquiv Y) f g
@[simp]
lemma dR_one : X.dR X 1 = 1 :=
  (X.dR_eq_iff X).mpr (msq_id _)
lemma dR_mul (g : Matrix l m ℂ) (f : Matrix m n ℂ) :
    X.dR Z (g * f) = Y.dR Z g * X.dR Y f :=
  (X.dR_eq_iff Z).mpr (msq_comp (Y.dR_comm Z g) (X.dR_comm Y f))
lemma minj_dR {f : Matrix m n ℂ} :
    Injective (X.dR Y f).mulVec ↔ Injective f.mulVec := by
  rw [dR, minj_mul_iff_left (mbij_gl _), minj_mul_iff_right (minj_gl _)]
lemma msurj_dR {f : Matrix m n ℂ} :
    Surjective (X.dR Y f).mulVec ↔ Surjective f.mulVec := by
  rw [dR, msurj_mul_iff_left (msurj_gl _), msurj_mul_iff_right (mbij_gl _)]
lemma mbij_dR {f : Matrix m n ℂ} :
    Bijective (X.dR Y f).mulVec ↔ Bijective f.mulVec :=
  and_congr (X.minj_dR Y) (X.msurj_dR Y)
lemma exact_dR {f : Matrix m n ℂ} {g : Matrix l m ℂ} :
    Exact (X.dR Y f).mulVec (Y.dR Z g).mulVec ↔ Exact f.mulVec g.mulVec := by
  rw [mat_exact_iff, mat_exact_iff, ← msq_glSub_range (X.dR_comm Y f),
    ← msq_glSub_ker (Y.dR_comm Z g), EmbeddingLike.apply_eq_iff_eq]
lemma dR_fromRows (f : Matrix m n ℂ) (g : Matrix l n ℂ) :
    X.dR (Y.sum Z) (fromRows f g) = fromRows (X.dR Y f) (X.dR Z g) :=
  (X.dR_eq_iff _).mpr (msq_fromRows (X.dR_comm Y f) (X.dR_comm Z g))
lemma dR_fromCols (f : Matrix l n ℂ) (g : Matrix l m ℂ) :
    (X.sum Y).dR Z (fromCols f g) = fromCols (X.dR Z f) (Y.dR Z g) :=
  (dR_eq_iff _ _).mpr (msq_fromCols (X.dR_comm Z f) (Y.dR_comm Z g))
lemma dR_fromBlocks (a : Matrix l n ℂ) (b : Matrix l m ℂ)
    (c : Matrix p n ℂ) (d : Matrix p m ℂ) :
    (X.sum Y).dR (Z.sum W) (fromBlocks a b c d) =
      fromBlocks (X.dR Z a) (Y.dR Z b) (X.dR W c) (Y.dR W d) := by
  rw [← fromRows_fromCols_eq_fromBlocks, dR_fromRows, dR_fromCols, dR_fromCols,
    fromRows_fromCols_eq_fromBlocks]
lemma dR_tens (f : Matrix m n ℂ) (g : Matrix p l ℂ) :
    (X.tens Z).dR (Y.tens W) (f ⊗ₖ g) = X.dR Y f ⊗ₖ Z.dR W g :=
  (dR_eq_iff _ _).mpr (msq_tens (X.dR_comm Y f) (Z.dR_comm W g))
lemma dR_dual (f : Matrix m n ℂ) :
    Y.dual.dR X.dual fᵀ = (X.dR Y f)ᵀ :=
  (dR_eq_iff _ _).mpr (msq_dual (X.dR_comm Y f))
lemma dR_changeFrames (b d : GL n ℂ) :
    X.dR (X.changeFrames b d) b.val = d.val := by
  rw [dR_eq_iff, changeFrames_P, Units.val_mul, Units.val_mul, gl_inv_mul_cancel_right]
lemma twist_dR_eq_iff (σ : GalC) (f : Matrix m n ℂ) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * twist σ f := by
  let d := X.dR Y f
  have h : twist σ d * (twist σ X.P).val = (twist σ Y.P).val * twist σ f :=
    msq_map σ.toRingHom (X.dR_comm Y f)
  constructor
  · intro he
    change twist σ d = d at he
    rw [he] at h
    exact msq_mul (X.dR_comm_inv Y f) h
  · intro he
    apply mat_cancel_right (msurj_gl (twist σ X.P))
    refine h.trans (Eq.symm ?_)
    rw [← P_mul_jump, ← P_mul_jump, Units.val_mul, Units.val_mul]
    exact msq_mul (X.dR_comm Y f) he
variable {X Y Z W} {f : Matrix m n ℂ}
lemma twist_dR_eq_iff_of_rat (hr : IsRationalPoint ℚ f) (σ : GalC) :
    twist σ (X.dR Y f) = X.dR Y f ↔
      f * (X.jump σ).val = (Y.jump σ).val * f := by
  rw [twist_dR_eq_iff, hr σ (.rat σ)]
lemma IsHom.jump_comm (h : X.IsHom Y f) {σ : GalC} (hσ : Fixes σ K) :
    f * (X.jump σ).val = (Y.jump σ).val * f :=
  (twist_dR_eq_iff_of_rat h.rat σ).mp (h.rat_dR σ hσ)
lemma IsHom.gen_comm (h : X.IsHom Y f) (i : Gen K I) :
    f * (X.gen i).val = (Y.gen i).val * f := by
  cases i with
  | inl i => exact h.comm i
  | inr σ => exact h.jump_comm σ.property
lemma isHom_iff_gen :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ i, f * (X.gen i).val = (Y.gen i).val * f :=
  ⟨fun h => ⟨h.rat, h.gen_comm⟩,
    fun ⟨hr, h⟩ => ⟨hr, fun σ hσ => (twist_dR_eq_iff_of_rat hr σ).mpr (h (.inr ⟨σ, hσ⟩)),
      fun i => h (.inl i)⟩⟩
lemma IsHom.of_gen {U : RSys L J n} {V : RSys L J m}
    (h : U.IsHom V f)
    (h' : ∀ i, ∃ j, X.gen i = U.gen j ∧ Y.gen i = V.gen j) :
    X.IsHom Y f := by
  rw [isHom_iff_gen]
  refine ⟨h.rat, fun i => ?_⟩
  obtain ⟨j, hX, hY⟩ := h' i
  rw [hX, hY]
  exact h.gen_comm j
lemma IsHom.of_reads {U : RSys L J n} {V : RSys L J m}
    (h : U.IsHom V f) {r : Gen K I → J} (hX : Reads r U X) (hY : Reads r V Y) :
    X.IsHom Y f :=
  h.of_gen fun i => ⟨.inl (r i), (hX.read i).symm, (hY.read i).symm⟩
lemma isHom_zero (X : RSys K I n) (Y : RSys K I m) : X.IsHom Y 0 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_zero, fun _ => msq_zero ..⟩
lemma isHom_id (X : RSys K I n) : X.IsHom X 1 :=
  isHom_iff_gen.mpr ⟨isRationalPoint_one, fun _ => msq_id _⟩
lemma isHom_id_iff {U : RSys K I n} :
    X.IsHom U 1 ↔ ∀ i, X.gen i = U.gen i := by
  simp only [isHom_iff_gen, isRationalPoint_one, true_and, Matrix.one_mul, Matrix.mul_one,
    Units.ext_iff]
lemma isHom_trivialSys_iff :
    (trivialSys K I n).IsHom (trivialSys K I m) f ↔ IsRationalPoint ℚ f := by
  simp [isHom_iff_gen]
namespace IsHom
lemma comp {g : Matrix l m ℂ} (hg : Y.IsHom Z g) (hf : X.IsHom Y f) :
    X.IsHom Z (g * f) :=
  isHom_iff_gen.mpr ⟨hg.rat.mat_mul hf.rat,
    fun i => msq_comp (hg.gen_comm i) (hf.gen_comm i)⟩
lemma add {g : Matrix m n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y (f + g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.add hg.rat, fun i => ?_⟩
  rw [Matrix.add_mul, hf.gen_comm, hg.gen_comm, Matrix.mul_add]
lemma csmul (hf : X.IsHom Y f) {c : ℂ} (hc : IsRationalPoint ℚ c) :
    X.IsHom Y (c • f) := by
  rw [isHom_iff_gen]
  refine ⟨hc.csmul hf.rat, fun i => ?_⟩
  rw [Matrix.smul_mul, hf.gen_comm, Matrix.mul_smul]
lemma smul (hf : X.IsHom Y f) (q : ℚ) : X.IsHom Y (q • f) := by
  rw [← algebraMap_smul ℂ q f]
  exact hf.csmul (isRationalPoint_algebraMap _)
end IsHom
variable (X Y) in
public def homSpace : Submodule ℚ (Matrix m n ℂ) where
  carrier := {f | X.IsHom Y f}
  zero_mem' := X.isHom_zero Y
  add_mem' := IsHom.add
  smul_mem' q _ h := IsHom.smul h q
lemma mem_homSpace : f ∈ X.homSpace Y ↔ X.IsHom Y f := .rfl
namespace IsHom
lemma neg (hf : X.IsHom Y f) : X.IsHom Y (-f) :=
  (X.homSpace Y).neg_mem hf
lemma sub {g : Matrix m n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y (f - g) :=
  (X.homSpace Y).sub_mem hf hg
lemma finsetSum {ι : Type*} {s : Finset ι} {g : ι → Matrix m n ℂ}
    (h : ∀ i ∈ s, X.IsHom Y (g i)) : X.IsHom Y (∑ i ∈ s, g i) :=
  (X.homSpace Y).sum_mem h
lemma fromRows {g : Matrix l n ℂ} (hf : X.IsHom Y f) (hg : X.IsHom Z g) :
    X.IsHom (Y.sum Z) (fromRows f g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromRows hg.rat, fun i => ?_⟩
  rw [sum_gen, glSum_val]
  exact msq_fromRows (hf.gen_comm i) (hg.gen_comm i)
lemma fromCols {g : Matrix m l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom Y g) :
    (X.sum Z).IsHom Y (fromCols f g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.fromCols hg.rat, fun i => ?_⟩
  rw [sum_gen, glSum_val]
  exact msq_fromCols (hf.gen_comm i) (hg.gen_comm i)
lemma fromBlocks {a : Matrix l n ℂ} {b : Matrix l m ℂ}
    {c : Matrix p n ℂ} {d : Matrix p m ℂ}
    (ha : X.IsHom Z a) (hb : Y.IsHom Z b) (hc : X.IsHom W c) (hd : Y.IsHom W d) :
    (X.sum Y).IsHom (Z.sum W) (fromBlocks a b c d) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (ha.fromCols hb).fromRows (hc.fromCols hd)
lemma sum {g : Matrix p l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom W g) :
    (X.sum Z).IsHom (Y.sum W) (Matrix.fromBlocks f 0 0 g) :=
  hf.fromBlocks (isHom_zero ..) (isHom_zero ..) hg
lemma tens {g : Matrix p l ℂ} (hf : X.IsHom Y f) (hg : Z.IsHom W g) :
    (X.tens Z).IsHom (Y.tens W) (f ⊗ₖ g) := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.kronecker hg.rat, fun i => ?_⟩
  rw [tens_gen, tens_gen, glTens_val, glTens_val]
  exact msq_tens (hf.gen_comm i) (hg.gen_comm i)
lemma dual (hf : X.IsHom Y f) : Y.dual.IsHom X.dual fᵀ := by
  rw [isHom_iff_gen]
  refine ⟨hf.rat.transpose, fun i => ?_⟩
  rw [dual_gen, dual_gen]
  exact msq_dual (hf.gen_comm i)
end IsHom
lemma isHom_dual_iff : Y.dual.IsHom X.dual fᵀ ↔ X.IsHom Y f :=
  ⟨fun h => h.dual, fun h => h.dual⟩
lemma isHom_changeFrames_iff (b d : GL n ℂ) :
    X.IsHom (X.changeFrames b d) b.val ↔
      IsRationalPoint ℚ b ∧ IsRationalPoint K d := by
  rw [isRationalPoint_gl_iff, isRationalPoint_gl_iff, ← dR_changeFrames X b d]
  refine ⟨fun h => ⟨h.rat, h.rat_dR⟩, fun h => ⟨h.1, h.2, fun i => ?_⟩⟩
  rw [changeFrames_T, Units.val_mul, Units.val_mul, gl_inv_mul_cancel_right]
lemma isHom_changeFrames {b d : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint K d) :
    X.IsHom (X.changeFrames b d) b.val :=
  (isHom_changeFrames_iff ..).mpr ⟨hb, hd⟩
lemma IsHom.exists_changeFrames {U : RSys K I n} {b : GL n ℂ}
    (h : X.IsHom U b.val) :
    ∃ d, IsRationalPoint K d ∧ U = X.changeFrames b d := by
  let d := U.P * b * X.P⁻¹
  refine ⟨d, isRationalPoint_gl_iff.mpr h.rat_dR, RSys.ext ?_ (funext fun i => ?_)⟩
  · rw [changeFrames_P]
    exact (show U.P * b * X.P⁻¹ * X.P * b⁻¹ = U.P by
      rw [inv_mul_cancel_right, mul_inv_cancel_right]).symm
  · rw [changeFrames_T, Units.ext_iff, Units.val_mul, Units.val_mul, h.comm,
      gl_mul_inv_cancel_right]
namespace IsHom
lemma cancel_left {g : Matrix l m ℂ} (hg : Y.IsHom Z g)
    (hi : Injective g.mulVec) (h : X.IsHom Z (g * f)) :
    X.IsHom Y f :=
  isHom_iff_gen.mpr
    ⟨hg.rat.mat_cancel_left hi h.rat,
      fun i => msq_cancel_left (hg.gen_comm i) hi (h.gen_comm i)⟩
lemma cancel_right {g : Matrix l m ℂ} (hf : X.IsHom Y f)
    (hs : Surjective f.mulVec) (h : X.IsHom Z (g * f)) :
    Y.IsHom Z g :=
  isHom_iff_gen.mpr
    ⟨hf.rat.mat_cancel_right hs h.rat,
      fun i => msq_cancel_right (hf.gen_comm i) hs (h.gen_comm i)⟩
lemma exists_inverse (hf : X.IsHom Y f) (hb : Bijective f.mulVec) :
    ∃ g : Matrix n m ℂ, Y.IsHom X g ∧ g * f = 1 ∧ f * g = 1 := by
  obtain ⟨g, h1, h2⟩ := exists_mat_inverse hb
  exact ⟨g, hf.cancel_left hb.1 (h2.symm ▸ Y.isHom_id), h1, h2⟩
lemma inv {U : RSys K I n} {b : GL n ℂ} (h : X.IsHom U b.val) :
    U.IsHom X (b⁻¹).val :=
  h.cancel_left (minj_gl _) (by rw [Units.mul_inv]; exact U.isHom_id)
lemma lift {g : Matrix m l ℂ} (hf : X.IsHom Y f) (hi : Injective f.mulVec)
    (hg : Z.IsHom Y g) (h : g.mulVecLin.range ≤ f.mulVecLin.range) :
    ∃ r : Matrix n l ℂ, Z.IsHom X r ∧ f * r = g := by
  obtain ⟨r, rfl⟩ := mat_range_lift h
  exact ⟨r, hf.cancel_left hi hg, rfl⟩
lemma desc {g : Matrix l n ℂ} (hf : X.IsHom Y f) (hs : Surjective f.mulVec)
    (hg : X.IsHom Z g) (h : f.mulVecLin.ker ≤ g.mulVecLin.ker) :
    ∃ r : Matrix l m ℂ, Y.IsHom Z r ∧ r * f = g := by
  obtain ⟨r, rfl⟩ := mat_ker_desc hs h
  exact ⟨r, hf.cancel_right hs hg, rfl⟩
end IsHom
lemma Subquotient.of_mono_epi {p : Matrix l n ℂ}
    (hf : X.IsHom Y f) (hi : Injective f.mulVec)
    (hp : X.IsHom Z p) (hs : Surjective p.mulVec) :
    Z.Subquotient Y :=
  ⟨.of n, X, f, p, hf, hi, hp, hs⟩
lemma Subquotient.of_mono (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.Subquotient Y :=
  .of_mono_epi hf hi X.isHom_id msurj_one
lemma Subquotient.of_epi (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.Subquotient X :=
  .of_mono_epi X.isHom_id minj_one hf hs
lemma Subquotient.refl (X : RSys K I n) : X.Subquotient X :=
  .of_mono X.isHom_id minj_one
lemma Subquotient.generatedBy (h : X.Subquotient Y) : X.GeneratedBy Y :=
  ⟨.x, h⟩
lemma GeneratedBy.of_mono (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.GeneratedBy Y :=
  (Subquotient.of_mono hf hi).generatedBy
lemma GeneratedBy.of_epi (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.GeneratedBy X :=
  (Subquotient.of_epi hf hs).generatedBy
lemma GeneratedBy.refl (X : RSys K I n) : X.GeneratedBy X :=
  (Subquotient.refl X).generatedBy
variable (X Y) in
public def Isomorphic : Prop :=
  ∃ f : Matrix m n ℂ, X.IsHom Y f ∧ Bijective f.mulVec
lemma IsHom.isomorphic (hf : X.IsHom Y f) (hb : Bijective f.mulVec) : X.Isomorphic Y :=
  ⟨f, hf, hb⟩
namespace Isomorphic
lemma refl (X : RSys K I n) : X.Isomorphic X := X.isHom_id.isomorphic mbij_one
lemma symm (h : X.Isomorphic Y) : Y.Isomorphic X := by
  obtain ⟨f, hf, hb⟩ := h
  obtain ⟨g, hg, h1, h2⟩ := hf.exists_inverse hb
  exact hg.isomorphic ⟨minj_of_leftInverse h2, msurj_of_rightInverse h1⟩
lemma trans (h : X.Isomorphic Y) (h' : Y.Isomorphic Z) : X.Isomorphic Z := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hg.comp hf).isomorphic (mbij_mul hg' hf')
lemma subquotient (h : X.Isomorphic Y) : X.Subquotient Y := by
  obtain ⟨_, hf, hb⟩ := h
  exact .of_mono hf hb.1
lemma gen_eq {U : RSys K I n} (h : ∀ i, X.gen i = U.gen i) :
    X.Isomorphic U :=
  (isHom_id_iff.mpr h).isomorphic mbij_one
lemma sum (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    (X.sum Z).Isomorphic (Y.sum W) := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hf.sum hg).isomorphic (mbij_sum hf' hg')
lemma tens (h : X.Isomorphic Y) (h' : Z.Isomorphic W) :
    (X.tens Z).Isomorphic (Y.tens W) := by
  obtain ⟨_, hf, hf'⟩ := h
  obtain ⟨_, hg, hg'⟩ := h'
  exact (hf.tens hg).isomorphic (mbij_kronecker hf' hg')
lemma dual (h : X.Isomorphic Y) : X.dual.Isomorphic Y.dual := by
  obtain ⟨_, hf, hi, hs⟩ := h.symm
  exact hf.dual.isomorphic ⟨minj_transpose.mpr hs, msurj_transpose.mpr hi⟩
lemma eval (h : X.Isomorphic Y) (e : TensorExpr) :
    (X.eval e).Isomorphic (Y.eval e) := by
  induction e with
  | x => exact h
  | one => exact Isomorphic.refl _
  | plus _ _ ih jh => exact ih.sum jh
  | tens _ _ ih jh => exact ih.tens jh
  | dual _ ih => exact ih.dual
end Isomorphic
lemma Subquotient.card_le (h : X.Subquotient Y) :
    Fintype.card n ≤ Fintype.card m := by
  obtain ⟨_, _, i, p, _, hi, _, hp⟩ := h
  rw [← (surjective_mulVec_iff_rank p).mp hp]
  refine p.rank_le_card_width.trans ?_
  rw [← (injective_mulVec_iff_rank i).mp hi]
  exact i.rank_le_card_height
lemma Subquotient.isomorphic (h : X.Subquotient Y)
    (hle : Fintype.card m ≤ Fintype.card n) :
    X.Isomorphic Y := by
  obtain ⟨u, V, i, p, hi, hi', hp, hp'⟩ := h
  have h1 := (Subquotient.of_mono hi hi').card_le
  have h2 := (Subquotient.of_epi hp hp').card_le
  have his : Surjective i.mulVec :=
    (surjective_mulVec_iff_rank i).mpr (((injective_mulVec_iff_rank i).mp hi').trans
      (le_antisymm h1 (hle.trans h2)))
  have hpi : Injective p.mulVec :=
    (injective_mulVec_iff_rank p).mpr (((surjective_mulVec_iff_rank p).mp hp').trans
      (le_antisymm h2 (h1.trans hle)))
  exact (hp.isomorphic ⟨hpi, hp'⟩).symm.trans (hi.isomorphic ⟨hi', his⟩)
lemma Isomorphic.card_eq (h : X.Isomorphic Y) : Fintype.card n = Fintype.card m :=
  le_antisymm h.subquotient.card_le h.symm.subquotient.card_le
lemma isomorphic_iff_subquotient : X.Isomorphic Y ↔ X.Subquotient Y ∧ Y.Subquotient X :=
  ⟨fun h => ⟨h.subquotient, h.symm.subquotient⟩,
   fun h => h.1.isomorphic h.2.card_le⟩
end OAI.NumberTheory.Transcendence.Groups.RSys
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys ===
section
section
noncomputable section
open Matrix
namespace OAI.NumberTheory.Transcendence.MixedTate
open Groups
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
public def TMatrix.toSys (p : TMatrix n) : HSys n where
  P := p.P
  T t := p.P⁻¹ * gradeUnit p.deg ((t.1 * t.2)⁻¹) * p.P
public def kummer (z : ℂ) : HSys (Fin 2) := (TMatrix.step 0 z).toSys
lemma kummer_P (z : ℂ) :
    (kummer z).P.val = !![tatePeriod, z; 0, 1] := by
  change (TMatrix.step _ _).P.val = _
  rw [TMatrix.step_P, zero_add, pow_one]
namespace TMatrix
variable (p : TMatrix n) (q : TMatrix m)
@[simp]
lemma toSys_P : p.toSys.P = p.P := rfl
lemma toSys_T (t : HT) :
    p.toSys.T t = p.P⁻¹ * gradeUnit p.deg ((t.1 * t.2)⁻¹) * p.P := rfl
lemma twist_toSys (k : ℤ) :
    (p.twist k).toSys = p.toSys.tateTwist hTate k := by
  have hp : (p.twist k).P = (tatePeriodUnit ^ k) • p.P := Units.ext (by
    rw [gl_smul_val, twist_val, Units.val_zpow_eq_zpow_val]; rfl)
  have hg (x : ℂˣ) :
      gradeUnit (p.twist k).deg x = (x ^ k) • gradeUnit p.deg x := Units.ext (by
    rw [gradeUnit_val, gl_smul_val, gradeUnit_val, ← diagonal_smul]
    congr 1
    ext i
    simp [zpow_add₀ (Units.ne_zero _), mul_comm])
  apply RSys.ext
  · rw [toSys_P, hp, RSys.tateTwist_P, gl1_hTate_P, toSys_P]
  · ext1 t
    rw [toSys_T, hp, hg, RSys.tateTwist_T, gl1_hTate_T, toSys_T,
      gl_smul_inv, gl_mul_smul, gl_smul_mul, gl_smul_mul,
      smul_inv_smul, gl_mul_smul, gl_smul_mul]
public def tate (k : ℤ) : TMatrix Unit where
  deg _ := k
  P := hTate.P ^ k
  triangular := by
    rintro ⟨⟩ ⟨⟩ _
    rw [if_pos rfl, ← gl1_val, map_zpow, gl1_hTate_P]
    simp
@[simp]
lemma tate_deg (k : ℤ) (i : Unit) : (tate k).deg i = k := rfl
lemma tate_P (k : ℤ) : (tate k).P = hTate.P ^ k := rfl
@[simp]
lemma tate_P_apply (k : ℤ) : (tate k).P () () = tatePeriod ^ k :=
  ((tate k).triangular _ _ le_rfl).trans (if_pos rfl)
lemma tate_toSys (k : ℤ) : (tate k).toSys = hTate.linePow k := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, gl_unit_comm _ (gradeUnit _ _), mul_assoc, inv_mul_cancel, mul_one]
  apply gl1.injective
  rw [RSys.linePow_T, map_zpow, gl1_hTate_T]
  exact Units.ext (by rw [gl1_val, gradeUnit_val, diagonal_apply_eq, tate_deg])
@[simp]
lemma tate_one_toSys : (tate 1).toSys = hTate := by rw [tate_toSys, RSys.linePow_one]
@[simp]
lemma tate_zero_toSys : (tate 0).toSys = RSys.unit qbar HT := by
  rw [tate_toSys, RSys.linePow_zero]
public def sum : TMatrix (n ⊕ m) where
  deg := Sum.elim p.deg q.deg
  P := glSum (p.P, q.P)
  triangular := by
    rintro (i|i) (j|j) hij
    · simpa [glSum_val] using p.triangular i j hij
    · simp [glSum_val]
    · simp [glSum_val]
    · simpa [glSum_val] using q.triangular i j hij
lemma sum_deg : (p.sum q).deg = Sum.elim p.deg q.deg := rfl
lemma sum_P : (p.sum q).P = glSum (p.P, q.P) := rfl
lemma grade_sum (x : ℂˣ) :
    gradeUnit (p.sum q).deg x = glSum (gradeUnit p.deg x, gradeUnit q.deg x) := by
  apply Units.ext
  rw [gradeUnit_val, glSum_val, gradeUnit_val, gradeUnit_val]
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [diagonal_apply, sum_deg]
lemma sum_toSys : (p.sum q).toSys = p.toSys.sum q.toSys := by
  refine RSys.ext rfl ?_
  ext1 t
  rw [toSys_T, sum_P, grade_sum, ← map_inv, ← map_mul, ← map_mul]
  rfl
public abbrev dR (f : Matrix m n ℂ) : Matrix m n ℂ :=
  p.toSys.dR q.toSys f
lemma dR_eq (f : Matrix m n ℂ) :
    p.dR q f = q.P.val * f * (p.P⁻¹).val := rfl
lemma dR_eq_iff (f d : Matrix m n ℂ) :
    p.dR q f = d ↔ q.P.val * f = d * p.P.val := by
  rw [dR_eq]
  constructor
  · rintro rfl
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
lemma of_dR (f : Matrix m n ℂ) :
    (q.P⁻¹).val * p.dR q f * p.P.val = f := by
  rw [Matrix.mul_assoc, ← (p.dR_eq_iff q f _).mp rfl, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]
lemma dR_injective : Function.Injective (p.dR q) := by
  intro f g h
  rw [← of_dR p q f, h, of_dR]
lemma dR_mul_T (f : Matrix m n ℂ) (t : HT) :
    p.dR q (f * (p.toSys.T t).val) = p.dR q f * (gradeUnit p.deg ((t.1 * t.2)⁻¹)).val := by
  rw [toSys_T, dR_eq, dR_eq, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
lemma dR_T_mul (f : Matrix m n ℂ) (t : HT) :
    p.dR q ((q.toSys.T t).val * f) = (gradeUnit q.deg ((t.1 * t.2)⁻¹)).val * p.dR q f := by
  rw [toSys_T, dR_eq, dR_eq, Units.val_mul, Units.val_mul]
  simp only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
open scoped ComplexOrder in
lemma comm_iff (f : Matrix m n ℂ) :
    (∀ t, f * (p.toSys.T t).val = (q.toSys.T t).val * f) ↔
      ShiftHomog q.deg p.deg 0 (p.dR q f) := by
  simp_rw [← (dR_injective p q).eq_iff
    (a := f * (_ : Matrix n n ℂ)) (b := (_ : Matrix m m ℂ) * f), dR_mul_T, dR_T_mul, gradeUnit_val]
  constructor
  · intro h i j hij
    let u : ℂˣ := Units.mk0 2 (by norm_num)
    have e := congr($(h (u⁻¹, 1)) i j)
    simp only [mul_diagonal, diagonal_mul, mul_one, inv_inv, Units.val_zpow_eq_zpow_val] at e
    rw [mul_comm _ (p.dR q f i j)] at e
    by_contra hn
    have hmono := zpow_right_strictMono₀ (show (1 : ℂ) < u from one_lt_two)
    exact hij (sub_eq_zero.mpr (hmono.injective (mul_left_cancel₀ hn e)).symm)
  · intro h t
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : q.deg i - p.deg j = 0
    · rw [sub_eq_zero.mp hij, mul_comm]
    · rw [h hij, zero_mul, mul_zero]
variable {p q} {f : Matrix m n ℂ} {k : ℤ}
lemma dR_shiftGE_iff :
    ShiftGE q.deg p.deg k (p.dR q f) ↔ ShiftGE q.deg p.deg k f := by
  constructor
  · intro h
    rw [← of_dR p q f]
    exact (q.triangular_inv.ge.zero_mul h).mul_zero p.triangular.ge
  · intro h
    exact (q.triangular.ge.zero_mul h).mul_zero p.triangular_inv.ge
lemma dR_part (h : ShiftGE q.deg p.deg k f) :
    shiftPart q.deg p.deg k (p.dR q f) =
      (tatePeriod ^ k) • shiftPart q.deg p.deg k f := by
  have he := (q.triangular.ge.zero_mul h).part_mul p.triangular_inv.ge
  have he' := q.triangular.ge.part_mul h
  rw [zero_add] at he'
  rw [add_zero, he', q.triangular.part, p.triangular_inv.part] at he
  rw [dR_eq, he]
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    mul_right_comm, shiftPart_apply]
  split
  · rw [← ‹_ = k›, zpow_sub₀ tatePeriod_ne_zero, _root_.inv_zpow, div_eq_mul_inv]
  · rw [mul_zero, mul_zero]
lemma dR_of_homog (h : ShiftHomog q.deg p.deg 0 (p.dR q f)) :
    p.dR q f = shiftPart q.deg p.deg 0 f := by
  simpa only [h.part_eq, _root_.zpow_zero, one_smul] using dR_part (dR_shiftGE_iff.mp h.ge)
lemma rat_dR_of_homog (hf : IsRationalPoint ℚ f)
    (h : ShiftHomog q.deg p.deg 0 (p.dR q f)) :
    IsRationalPoint ℚ (p.dR q f) := by
  rw [dR_of_homog h, isRationalPoint_matrix_iff]
  intro i j
  rw [shiftPart_apply]
  split
  · exact isRationalPoint_matrix_iff.mp hf i j
  · exact fun σ _ => map_zero σ
lemma isHom_iff :
    p.toSys.IsHom q.toSys f ↔
      IsRationalPoint ℚ f ∧ ShiftHomog q.deg p.deg 0 (p.dR q f) :=
  ⟨fun h => ⟨h.rat, (comm_iff p q f).mp h.comm⟩,
    fun ⟨hf,h⟩ => ⟨hf, (rat_dR_of_homog hf h).of_rat _, (comm_iff p q f).mpr h⟩⟩
lemma isHom_of_period (d : Matrix m n ℂ) (hf : IsRationalPoint ℚ f)
    (hd : ShiftHomog q.deg p.deg 0 d) (hp : q.P.val * f = d * p.P.val) :
    p.toSys.IsHom q.toSys f :=
  isHom_iff.mpr ⟨hf, ((dR_eq_iff ..).mpr hp).symm ▸ hd⟩
lemma shiftGE_of_isHom (h : p.toSys.IsHom q.toSys f) : ShiftGE q.deg p.deg 0 f :=
  dR_shiftGE_iff.mp (isHom_iff.mp h).2.ge
lemma dR_of_isHom (h : p.toSys.IsHom q.toSys f) :
    p.dR q f = shiftPart q.deg p.deg 0 f :=
  dR_of_homog (isHom_iff.mp h).2
lemma rat_dR_of_isHom (h : p.toSys.IsHom q.toSys f) : IsRationalPoint ℚ (p.dR q f) :=
  rat_dR_of_homog h.rat (isHom_iff.mp h).2
lemma dR_sv (h : p.toSys.IsHom q.toSys f) :
    p.dR q f * p.sv = q.sv * p.dR q f :=
  sv_intertwine p q _ f (isHom_iff.mp h).2 ((dR_eq_iff ..).mp rfl).symm
    (rat_dR_of_isHom h Complex.conjAe.toRingEquiv (.rat _))
    (h.rat Complex.conjAe.toRingEquiv (.rat _))
end TMatrix
end OAI.NumberTheory.Transcendence.MixedTate
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MatrixApprox.Route ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker
variable {m n p q ι κ τ R S : Type*}
public def blockAt (A : Matrix (m × κ) (n × ι) R) (j : κ) (i : ι) : Matrix m n R :=
  A.submatrix (fun x => (x, j)) fun y => (y, i)
@[simp] theorem blockAt_apply (A : Matrix (m × κ) (n × ι) R) (j i x y) :
    blockAt A j i x y = A (x,j) (y,i) := rfl
theorem block_ext {A B : Matrix (m × κ) (n × ι) R}
    (h : ∀ j i, blockAt A j i = blockAt B j i) : A = B := by
  ext ⟨x, j⟩ ⟨y, i⟩
  exact congrFun (congrFun (h j i) x) y
theorem blockAt_mul [Fintype n] [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix (m × κ) (n × ι) R) (B : Matrix (n × ι) (p × τ) R) (j l) :
    blockAt (A * B) j l = ∑ i, blockAt A j i * blockAt B i l := by
  ext x y
  simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]
section Def
variable [Zero R] [DecidableEq κ] (f : ι → κ) (A : ι → Matrix m n R)
public def route : Matrix (m × κ) (n × ι) R :=
  .of fun a b => if a.2 = f b.2 then A b.2 a.1 b.1 else 0
theorem route_apply (a b) :
    route f A a b = if a.2 = f b.2 then A b.2 a.1 b.1 else 0 := rfl
theorem blockAt_route (j i) :
    blockAt (route f A) j i = if j = f i then A i else 0 := by
  ext
  rw [blockAt_apply, route_apply]
  split_ifs <;> rfl
theorem route_id (B : κ → Matrix m n R) : route id B = blockDiagonal B := by
  ext ⟨x,j⟩ ⟨y,i⟩
  simp [route_apply, blockDiagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl
theorem blockAt_blockDiagonal (B : κ → Matrix m n R) (j i) :
    blockAt (blockDiagonal B) j i = if j = i then B i else 0 := by
  rw [← route_id]
  exact blockAt_route ..
theorem route_one [One R] [DecidableEq m] :
    route id (fun _ : κ => (1 : Matrix m m R)) = 1 := by
  rw [route_id]
  exact blockDiagonal_one
theorem map_route [Zero S] {F : Type*} [FunLike F R S] [ZeroHomClass F R S] (φ : F) :
    (route f A).map φ = route f (fun i => (A i).map φ) := by
  ext
  simp [route_apply, apply_ite ⇑φ]
end Def
section Mul
variable [NonUnitalNonAssocSemiring R] [Fintype κ] [Fintype m] [DecidableEq κ]
variable (f : ι → κ) (A : ι → Matrix m n R)
theorem blockAt_mul_route (B : Matrix (p × τ) (m × κ) R) (l i) :
    blockAt (B * route f A) l i = blockAt B l (f i) * A i := by
  rw [blockAt_mul, Finset.sum_eq_single (f i)]
  · rw [blockAt_route, if_pos rfl]
  · intro j _ hj
    rw [blockAt_route, if_neg hj, Matrix.mul_zero]
  · simp
theorem route_mul [DecidableEq τ] (g : κ → τ) (B : κ → Matrix p m R) :
    route g B * route f A = route (g ∘ f) (fun i => B (f i) * A i) := by
  refine block_ext fun l i => ?_
  rw [blockAt_mul_route, blockAt_route, blockAt_route, Function.comp_apply]
  split_ifs
  · rfl
  · exact Matrix.zero_mul _
theorem blockAt_mul_blockDiagonal (B : Matrix (p × τ) (m × κ) R) (A : κ → Matrix m n R) (l j) :
    blockAt (B * blockDiagonal A) l j = blockAt B l j * A j := by
  rw [← route_id]
  exact blockAt_mul_route ..
theorem blockAt_blockDiagonal_mul (A : κ → Matrix p m R) (B : Matrix (m × κ) (n × ι) R) (j i) :
    blockAt (blockDiagonal A * B) j i = A j * blockAt B j i := by
  rw [blockAt_mul, Finset.sum_eq_single j]
  · rw [blockAt_blockDiagonal, if_pos rfl]
  · intro k _ hk
    rw [blockAt_blockDiagonal, if_neg (Ne.symm hk), Matrix.zero_mul]
  · simp
theorem blockDiagonal_mul_route (B : κ → Matrix p m R) :
    blockDiagonal B * route f A = route f (fun i => B (f i) * A i) := by
  rw [← route_id, route_mul, Function.id_comp]
theorem route_mul_blockDiagonal [DecidableEq τ] (g : κ → τ) (B : κ → Matrix p m R)
    (A : κ → Matrix m n R) :
    route g B * blockDiagonal A = route g (fun j => B j * A j) := by
  rw [← route_id, route_mul, Function.comp_id]
  rfl
end Mul
section BlockCoord
variable [Semiring R] [DecidableEq κ] [DecidableEq ι]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype κ] [Fintype ι]
  (G : κ → Coord p m R) (H : ι → Coord q n R)
theorem blockAt_blockDiagonal_change (A : Matrix (m × κ) (n × ι) R) (j i) :
    blockAt ((Coord.blockDiagonal G).change (Coord.blockDiagonal H) A) j i =
      (G j).change (H i) (blockAt A j i) := by
  rw [Coord.change, Coord.blockDiagonal_mat, Coord.blockDiagonal_inv]
  rw [blockAt_mul_blockDiagonal, blockAt_blockDiagonal_mul]
  rfl
theorem blockDiagonal_change_route (f : ι → κ) (A : ι → Matrix m n R) :
    (Coord.blockDiagonal G).change (Coord.blockDiagonal H) (route f A) =
      route f (fun i => (G (f i)).change (H i) (A i)) := by
  rw [Coord.change, Coord.blockDiagonal_mat, Coord.blockDiagonal_inv,
    blockDiagonal_mul_route, route_mul_blockDiagonal]
  rfl
theorem blockDiagonal_symm :
    (Coord.blockDiagonal G).symm = Coord.blockDiagonal (fun j => (G j).symm) := rfl
end BlockCoord
section Error
variable [Field R] [Fintype m] [Fintype n] [Fintype ι] [DecidableEq κ]
    {A B : ι → Matrix m n R} {e : ℝ}
theorem RankErr.route_avg (f : ι → κ) {r : ι → ℝ}
    (h : ∀ i, RankErr (r i) (A i) (B i)) (hle : ∑ i, r i ≤ e * Fintype.card ι) :
    RankErr e (route f A) (route f B) := by
  classical
  have hm := (RankErr.blockDiagonal_avg h hle).mul_left
    (route f (fun _ => (1 : Matrix m m R)))
  simpa only [route_mul_blockDiagonal, Matrix.one_mul] using hm
theorem RankErr.route (f : ι → κ) (h : ∀ i, RankErr e (A i) (B i)) :
    RankErr e (route f A) (route f B) :=
  RankErr.route_avg f h (by simp [mul_comm])
theorem route_good (f : ι → κ) {d : ℝ}
    (good : ι → Prop) [DecidablePred good]
    (hle : Fintype.card {i // ¬ good i} ≤ d * (Fintype.card ι : ℝ))
    (he : 0 ≤ e) (h : ∀ i, good i → RankErr e (A i) (B i)) :
    RankErr (d + e) (route f A) (route f B) := by
  refine RankErr.route_avg f (r := fun i => (if ¬ good i then (1 : ℝ) else 0) + e) ?_ ?_
  · intro i
    by_cases hi : good i
    · simpa [hi] using h i hi
    · rw [if_pos hi]
      exact (RankErr.one _ _).mono (le_add_of_nonneg_right he)
  · rw [Finset.sum_add_distrib, ← Finset.sum_filter, add_mul]
    apply add_le_add _ (by simp [mul_comm])
    simpa [Fintype.card_subtype] using hle
end Error
theorem MatSmall.route [NormedAddCommGroup R] [DecidableEq κ]
    {a : ℝ} {A : ι → Matrix m n R}
    (h : ∀ i, MatSmall a (A i)) (f : ι → κ) :
    MatSmall a (route f A) := by
  intro x y
  rw [route_apply]
  split_ifs
  · exact h _ _ _
  · simpa using Real.exp_nonneg a
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.Grid.Disk ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open Matrix MatrixApprox
open scoped Kronecker
variable {m : ℕ}
public def shift {R : Type*} [CommSemiring R] (m : ℕ) (z : R) :=
  (translateMat m m z)ᵀ
theorem shift_apply {R : Type*} [CommSemiring R] (z : R) (i j : Fin m) :
    shift m z i j = i.val.choose j.val * z ^ (i.val - j.val) :=
  translateMat_apply ..
theorem shift_pow {R : Type*} [CommSemiring R] (z x : R) (i : Fin m) :
    ∑ j, shift m z i j * x ^ j.val = (x + z) ^ i.val := by
  have h := congrFun (congrFun (translateMat_mul (ℓ := m) (show m ≤ m from le_rfl) x z)
    (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin m)) i
  simp only [mul_apply, translateMat_apply, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero] at h
  simpa [shift_apply, mul_comm] using h
public structure Disk (m : ℕ) (Pad Label : Type*) [DecidableEq Pad] [Fintype Label] where
  tag : Label → Pad
  val : Label → ℂ
  card (i : Pad) : Fintype.card {x // tag x = i} = m
  separates {x y} : tag x = tag y → val x = val y → x = y
namespace Disk
variable {Pad Label : Type*} [DecidableEq Pad] [Fintype Label] (D : Disk m Pad Label)
public abbrev Fiber (i : Pad) := {x // D.tag x = i}
public abbrev node (i : Pad) : D.Fiber i → ℂ := D.val ∘ Subtype.val
theorem injective (i : Pad) : Function.Injective (D.node i) :=
  fun x y e => Subtype.ext (D.separates (x.property.trans y.property.symm) e)
public def fiberCoord (i : Pad) : Coord (Fin m) (D.Fiber i) ℂ :=
  (vanderCoord (D.card i) (D.injective i)).transpose
variable [Fintype Pad]
public def coord : Coord (Fin m × Pad) Label ℂ :=
  (Coord.blockDiagonal' D.fiberCoord).reindex
    ((Equiv.sigmaEquivProd Pad _).trans (.prodComm ..))
    (Equiv.sigmaFiberEquiv D.tag)
theorem coord_apply (u : Fin m × Pad) (x : Label) :
    D.coord.mat u x = if u.2 = D.tag x then D.val x ^ u.1.val else 0 := by
  rcases u with ⟨j,i⟩
  change blockDiagonal' (fun i => (D.fiberCoord i).mat) ⟨i,j⟩ ⟨D.tag x, ⟨x, rfl⟩⟩ =
    if i = D.tag x then _ else _
  split_ifs with h
  · subst i
    rw [blockDiagonal'_apply_eq]; rfl
  · rw [blockDiagonal'_apply, dif_neg h]
theorem small {h : ℝ} (ht : ∀ i, Tame h (D.node i)) :
    D.coord.Small (m * (2 * h + 1)) := by
  apply Coord.Small.reindex
  exact Coord.blockDiagonal'_small fun i => ((ht i).small_coord (D.card i)).transpose
theorem action_col (z : ℂ) (A : Matrix Pad Pad ℂ) (x : Label) (u : Fin m × Pad) :
    ((shift m z ⊗ₖ A) * D.coord.mat) u x =
      (D.val x + z) ^ u.1.val * A u.2 (D.tag x) := by
  rw [mul_apply, Fintype.sum_prod_type, ← shift_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [coord_apply]
  ring
theorem rankErr_weight [DecidableEq Label] (z : ℂ)
    (σ : Pad → Pad) (w : Pad → ℂ) (move : Label → Label)
    (good : Label → Prop) [DecidablePred good]
    (htag : ∀ x, good x → D.tag (move x) = σ (D.tag x))
    (hval : ∀ x, good x → D.val (move x) = D.val x + z)
    {ε : ℝ} (hle : Fintype.card {x // ¬ good x} ≤ ε * (Fintype.card Label : ℝ)) :
    RankErr ε (D.coord.symm.change D.coord.symm
        (shift m z ⊗ₖ (basisMap ℂ σ * diagonal w)))
      (basisMap ℂ move * diagonal (w ∘ D.tag)) := by
  have h : RankErr ε ((shift m z ⊗ₖ (basisMap ℂ σ * diagonal w)) * D.coord.mat)
      (D.coord.mat * (basisMap ℂ move * diagonal (w ∘ D.tag))) := by
    refine RankErr.of_cols (fun x => ¬ good x) (fun u x hx => ?_) hle
    have hg := not_not.mp hx
    rw [D.action_col, ← Matrix.mul_assoc, mul_basisMap,
      mul_diagonal, mul_diagonal, basisMap_apply, submatrix_apply, id_eq, D.coord_apply,
      htag x hg, hval x hg]
    split_ifs <;> simp
  have h' := h.mul_left D.coord.inv
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc D.coord.inv D.coord.mat, Coord.inv_mat,
    Matrix.one_mul] at h'
  exact h'
theorem rankErr (z : ℂ)
    (σ : Pad → Pad) (move : Label → Label)
    (good : Label → Prop) [DecidablePred good]
    (htag : ∀ x, good x → D.tag (move x) = σ (D.tag x))
    (hval : ∀ x, good x → D.val (move x) = D.val x + z)
    {ε : ℝ} (hle : Fintype.card {x // ¬ good x} ≤ ε * (Fintype.card Label : ℝ)) :
    RankErr ε (D.coord.symm.change D.coord.symm (shift m z ⊗ₖ basisMap ℂ σ))
      (basisMap ℂ move) := by
  classical
  have h := D.rankErr_weight z σ (fun _ => 1) move good htag hval hle
  simp only [Function.comp_def, diagonal_one, Matrix.mul_one] at h
  exact h
end Disk
end OAI.NumberTheory.Transcendence.Grid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Readout.Final ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Grid
open MatrixApprox Matrix
section
variable {K Z : Type*} [Field K] [Fintype Z] [DecidableEq Z] {n : ℕ} {z w : Z → K}
lemma shift_vander (hc : Fintype.card Z = n) (hz : Function.Injective z)
    (k : ℕ) (i j : Fin n) (h : k + j.val < n) :
    let V := vanderCoord hc hz
    V.symm.change V.symm (diagonal fun s => z s ^ k) i j =
      (1 : Matrix (Fin n) (Fin n) K) i ⟨k + j.val, h⟩ := by
  intro V
  rw [← V.inv_mat, Coord.change, Matrix.mul_assoc, Coord.symm_mat,
    Coord.symm_inv, Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => congrArg (_ * ·) ?_
  rw [diagonal_mul]
  exact (pow_add (z s) k j.val).symm
theorem rank_deform (hc : Fintype.card Z = n) (hz : Function.Injective z)
    (hw : Function.Injective w) (k : ℕ) :
    let G := (vanderCoord hc hw).comp (vanderCoord hc hz).symm
    LowRank k (G.change G (diagonal fun s => z s ^ k) - diagonal fun s => w s ^ k) := by
  let V := vanderCoord hc hz
  let W := vanderCoord hc hw
  have hr : LowRank k
      (V.symm.change V.symm (diagonal fun s => z s ^ k) -
        W.symm.change W.symm (diagonal fun s => w s ^ k)) := by
    refine (LowRank.of_cols (fun j => n ≤ k + j.val) ?_).mono ?_
    · intro i j h
      rw [Matrix.sub_apply, shift_vander hc hz k i j (lt_of_not_ge h),
        shift_vander hc hw k i j (lt_of_not_ge h), sub_self]
    · rw [Nat.cast_le]
      let f (j : {j : Fin n // n ≤ k + j.val}) : Fin k := ⟨n - (j.1.val + 1), by omega⟩
      have hf : Function.Injective f := by
        intro i j e
        simp [f] at e
        exact Subtype.ext (Fin.ext (by omega))
      simpa using Fintype.card_le_of_injective f hf
  have hr' := hr.change W W
  rw [Coord.change_sub, W.change_symm_change, ← Coord.comp_change] at hr'
  exact hr'
end
section
variable {I X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
public def Move (r h : ℝ) (a b : I → X → ℂ) : Prop :=
  ∃ G : Coord X X ℂ, G.Small h ∧
    ∀ i, LowRank (r * Fintype.card X) (G.change G (diagonal (a i)) - diagonal (b i))
variable {r r' h h' : ℝ} {a b : I → X → ℂ} {a' b' : I → Y → ℂ}
lemma Move.refl (a : I → X → ℂ) : Move 0 0 a a := by
  refine ⟨.refl .., Coord.refl_small, fun _ => ?_⟩
  rw [Coord.refl_change, sub_self, zero_mul]
  exact LowRank.zero
lemma Move.mono (H : Move r h a b) (hr : r ≤ r') (hh : h ≤ h') :
    Move r' h' a b := by
  obtain ⟨G, hg, he⟩ := H
  exact ⟨G, hg.mono hh, fun i => (he i).mono (by gcongr)⟩
lemma Move.prod (H : Move r h a b) (H' : Move r' h' a' b') :
    Move (r + r') (h + h')
      (fun i (p : X × Y) => a i p.1 * a' i p.2)
      (fun i p => b i p.1 * b' i p.2) := by
  obtain ⟨G, hg, he⟩ := H
  obtain ⟨G', hg', he'⟩ := H'
  refine ⟨G.kronecker G', hg.kronecker hg', fun i => ?_⟩
  rw [← diagonal_kronecker_diagonal, ← diagonal_kronecker_diagonal, Coord.kronecker_change]
  refine ((he i).kronecker_sub_kronecker (he' i)).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul]
  exact le_of_eq (by ring)
lemma Move.pi {J : Type*} [Fintype J] [DecidableEq J] {u v : J → I → X → ℂ}
    (H : ∀ j, Move r h (u j) (v j)) :
    Move (Nat.card J * r) (Nat.card J * h)
      (fun i (p : J → X) => ∏ j, u j i (p j)) (fun i p => ∏ j, v j i (p j)) := by
  choose G hg he using H
  refine ⟨Coord.piKronecker G, ?_, fun i => ?_⟩
  · simpa [Nat.card_eq_fintype_card] using Coord.piKronecker_small hg
  · beta_reduce
    rw [← show piKVec (fun j => u j i) = fun p => ∏ j, u j i (p j) from rfl,
      ← show piKVec (fun j => v j i) = fun p => ∏ j, v j i (p j) from rfl,
      ← piKronecker_diagonal, ← piKronecker_diagonal, Coord.piKronecker_change]
    simpa [Nat.card_eq_fintype_card] using piKronecker_lowRank_rel (fun j => he j i)
public def cost (n : ℕ) (h h' : ℝ) : ℝ :=
  n * (2 * h' + 1) + n * (2 * h + 1) + Real.log n
lemma Move.power [Nonempty X] {z w : X → ℂ} {n U : ℕ}
    (hc : Fintype.card X = n) (hz : Tame h z) (hw : Tame h' w) (k : I → Fin U) :
    Move ((U : ℝ) / n) (cost n h h')
      (fun i s => z s ^ (k i).val) (fun i s => w s ^ (k i).val) := by
  refine ⟨_, ?_, fun i => (rank_deform hc hz.injective hw.injective (k i).val).mono ?_⟩
  · simpa [cost] using (hw.small_coord hc).comp (hz.small_coord hc).symm
  · rw [← hc, div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast (k i).isLt.le
end
end OAI.NumberTheory.Transcendence.Grid
namespace OAI.NumberTheory.Transcendence.Exponential.Readout
open Probe Grid MatrixApprox Matrix
section
variable (B : Board) {Aux : Type}
private def phases (a : ZMod B.n → ℂ) (i : B.RailA × B.RailB) (s : Slots B Aux) : ℂ :=
  (∏ j, a (s.1 j) ^ (i.1 j).val) * ∏ j, a (s.2.1 j) ^ (i.2 j).val
private def price (h h' : ℝ) : ℝ :=
  (Nat.card B.Ia + (Nat.card B.Ib : ℝ)) * cost B.n h h'
private theorem phases_move [Fintype Aux] [DecidableEq Aux] (hv : B.Valid)
    {a b : ZMod B.n → ℂ} {h h' : ℝ} (ha : Tame h a) (hb : Tame h' b) :
    Move ((B.s : ℝ) ^ (-3000000 : ℤ)) (price B h h')
      (phases (Aux := Aux) B a) (phases B b) := by
  have m := (Move.pi fun j => Move.power (ZMod.card _) ha hb
          (fun i : B.RailA × B.RailB => i.1 j)).prod
      ((Move.pi fun j => Move.power (ZMod.card _) ha hb
          (fun i : B.RailA × B.RailB => i.2 j)).prod
        (Move.refl fun _ (_ : Aux) => 1))
  simp only [mul_one, add_zero, ← add_mul] at m
  exact m.mono (by rw [← mul_div_assoc]; exact hv.U_tiny) le_rfl
private theorem phases_a (a : ZMod B.n → ℂ) (x : B.RailA) :
    phases (Aux := Aux) B a (x, 0) = fun i => ∏ j, a (i.1 j) ^ (x j).val := by
  funext i
  simp [phases]
private theorem phases_b (a : ZMod B.n → ℂ) (y : B.RailB) :
    phases (Aux := Aux) B a (0, y) = fun i => ∏ j, a (i.2.1 j) ^ (y j).val := by
  funext i
  simp [phases]
private theorem rank_room {s : ℝ} (hs : 2 ≤ s) {c : ℝ} (hc : 0 ≤ c) :
    s ^ (-2000000 : ℤ) * c + s ^ (-3000000 : ℤ) * c ≤ s ^ (-1000000 : ℤ) * c := by
  have hs1 : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 2).trans hs
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  calc
    _ ≤ s ^ (-2000000 : ℤ) + s ^ (-2000000 : ℤ) :=
      add_le_add le_rfl (zpow_le_zpow_right₀ hs1 (by decide))
    _ ≤ s ^ (-1999999 : ℤ) := by
      rw [← mul_two, show (-1999999 : ℤ) = -2000000 + 1 by decide, zpow_add_one₀ hs0.ne']
      exact mul_le_mul_of_nonneg_left hs (zpow_nonneg hs0.le _)
    _ ≤ _ := zpow_le_zpow_right₀ hs1 (by decide)
open Filter
private def T (D : ℝ) : ℝ := D ^ (0.1 : ℝ) + 1
private def fee (h D : ℝ) : ℝ := price B h (h + 1 + T D * (2 * B.m))
private def error (h D : ℝ) : ℝ :=
  2 * fee B h D - D ^ (0.9 : ℝ) + 2 * T D
private theorem absorb (K c : ℝ) :
    ∀ᶠ D : ℝ in atTop, K * T D + c ≤ D ^ (0.9 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.8)).eventually
      (eventually_ge_atTop (K + |K + c|))] with D hD h
  have h1 : 1 ≤ D ^ (0.1 : ℝ) := Real.one_le_rpow hD (by norm_num)
  unfold T
  rw [show (0.9:ℝ) = 0.8 + 0.1 by norm_num, Real.rpow_add (zero_lt_one.trans_le hD)]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (zero_le_one.trans h1))
  linarith [(le_abs_self (K+c)).trans (le_mul_of_one_le_right (abs_nonneg _) h1)]
private theorem room (h : ℝ) :
    ∀ᶠ D : ℝ in atTop,
      0 ≤ T D ∧ D ^ (0.0001 : ℝ) ≤ T D ∧ error B h D ≤ 0 ∧
      T D * totalCap B + (error B h D + T D + 2) + 1 ≤ -(D ^ (0.1 : ℝ)) := by
  let K : ℝ := (Nat.card B.Ia + (Nat.card B.Ib : ℝ)) * B.n * 4 * B.m
  let c := price B h (h + 1)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    absorb (totalCap B + 2 * K + 4) (2 * c + 2)] with D hD hb
  have he : fee B h D = K * T D + c := by
    unfold fee K c price cost
    ring
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hd : 0 ≤ D ^ (0.1 : ℝ) := by positivity
  have ht : 0 ≤ T D := by unfold T; positivity
  refine ⟨ht, (Real.rpow_le_rpow_of_exponent_le hD ?_).trans
    (le_add_of_nonneg_right zero_le_one), ?_⟩
  · norm_num
  · have hn : 0 ≤ T D * totalCap B := by unfold totalCap cap; positivity
    unfold error
    rw [he]
    unfold T at *
    constructor <;> linarith
private theorem retarget_final
    {S W : Type} [Fintype S] [Fintype W] {D h : ℝ}
    (hv : B.Valid) (hsize : logCard W ≤ T D)
    {G : Coord W W ℂ} (hg : G.Small (fee B h D))
    {M : Matrix S S ℂ} {g g' : Coord W S ℂ} {A A' : Matrix W W ℂ}
    (hp : Near ((B.s : ℝ) ^ (-2000000 : ℤ) * Nat.card S) (-(D ^ (0.9 : ℝ))) (g.change g' M) A)
    (hm : LowRank ((B.s : ℝ) ^ (-3000000 : ℤ) * Fintype.card W) (G.change G A - A')) :
    Near ((B.s : ℝ) ^ (-1000000 : ℤ) * Nat.card S) (error B h D)
      ((G.comp g).change (G.comp g') M) A' := by
  rw [Coord.comp_change]
  refine ((hp.change hg hg).trans_lowRank hm).mono ?_ ?_
  · rw [g.card, Nat.card_eq_fintype_card]
    exact rank_room (by exact_mod_cast hv.s_low) (Nat.cast_nonneg _)
  · rw [logCard, Nat.card_eq_fintype_card] at hsize
    unfold error
    linarith only [hsize]
end
open Filter
theorem assemblyStepReadout (hnb : Braid.NoBraid) : NoApprox := by
  filter_upwards [hnb] with s hs
  intro B eq hv a hi ha
  subst s
  obtain ⟨h, htame⟩ := exists_tame hi ha
  obtain ⟨ℓ, hℓ⟩ := hv.m_dvd
  have : NeZero ℓ := ⟨fun h0 => NeZero.ne B.n (by simpa [h0] using hℓ)⟩
  let e : ZMod B.n ≃ Fin B.m × Fin ℓ := Fintype.equivOfCardEq (by
    simpa [ZMod.card] using hℓ)
  filter_upwards [hs, room B h] with D hn ⟨ht, hd, he, hp⟩
  intro S _ _ hsize A C hA hC href
  obtain ⟨Aux, _, _, g₀, g₁, g₂, px, py⟩ := href
  have hc : Nat.card (Slots B Aux) = Nat.card S := by
    simpa [Nat.card_eq_fintype_card] using g₀.card
  have : Nonempty Aux := by
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp ((g₀.card).symm ▸ (Fintype.card_pos (α := S)) :
      0 < Fintype.card (Slots B Aux))
    exact ⟨u.2.2⟩
  refine hn B.n _ (plan_valid B hv (Idle B (Fin ℓ) Aux)) S
    (hc.symm.trans (Nat.card_congr (encode e))) hsize A C hA hC ?_
  obtain ⟨b, hb, hb'⟩ := choose_nodes ha htame ht (fun z => (e z).1)
  obtain ⟨G, hg, hm⟩ := phases_move B (Aux := Aux) hv htame hb
  have hw : logCard (Slots B Aux) ≤ T D := by
    rw [logCard, hc]
    exact hsize.trans hd
  refine reach e hb' ht he (by unfold T; linarith only) (le_trans (by gcongr) hp)
    (G.comp g₀) (G.comp g₁) (G.comp g₂) (fun x => ?_) (fun y => ?_)
  · apply retarget_final B hv hw hg (px x)
    simpa only [phases_a] using hm (x, 0)
  · apply retarget_final B hv hw hg (py y)
    simpa only [phases_b] using hm (0, y)
end OAI.NumberTheory.Transcendence.Exponential.Readout
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Probe.Numeric ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter
open Real (exp log)
public def Windows : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (D : ℕ),
    ∃ᶠ s : ℕ in atTop, ∃ S : Finset Nat.Primes, s^D ≤ S.card ∧
      ∀ p ∈ S, log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) ∧ Nonempty (E →+* ℚ_[p])
namespace Board
public def width (e : ℕ) : ℕ := 2 * e^2 + e + 1
theorem width_mono : Monotone width := fun _ _ h => by unfold width; gcongr
public structure Large (C s : ℕ) : Prop where
  abs : (10610 : ℝ) ≤ s
  coeff : 2*C ≤ s
  margin : (width C : ℝ) * 4 * C ≤ s * log 2
  room : ((s : ℝ)^C)^10610 ≤ exp s
theorem large (C : ℕ) : ∀ᶠ s in atTop, Large C s := by
  have t : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop 10610), eventually_ge_atTop (2*C),
    t.eventually (eventually_ge_atTop ((width C : ℝ) * 4 * C / log 2)),
    ((Real.tendsto_exp_div_pow_atTop (C*10610)).comp t).eventually (eventually_ge_atTop 1)]
    with s h1 h2 h3 h4
  change 10610 ≤ (s : ℝ) at h1
  have hs : 0 < (s : ℝ) := by linarith only [h1]
  refine ⟨h1,h2,(div_le_iff₀ (Real.log_pos (by norm_num))).mp h3,?_⟩
  rw [← pow_mul]
  exact (one_le_div (pow_pos hs _)).mp h4
public structure Plan (B : Board) (C e d d' : ℕ) : Prop extends Model B C e d d', Large C B.s where
  row : B.r = 2 * B.b^10000
  col : B.c = B.b^500
  dvd : B.m ∣ B.n
  pay : log B.m ∈ Set.Icc ((B.b : ℝ)^100 * B.s) ((B.b : ℝ)^100 * (2 * B.s))
  rail : log B.U - log B.m ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))
  last : log B.n - log B.U ∈ Set.Icc ((B.b : ℝ)^50 * B.s) ((B.b : ℝ)^50 * (2 * B.s))
public abbrev Index (t : ℕ) :=
  (Fin (t^100) ⊕ Fin (t^50)) ⊕ Fin (t^50)
theorem card_index (t : ℕ) :
    (Nat.card (Index t) : ℝ) = (t : ℝ)^100 + (t : ℝ)^50 + (t : ℝ)^50 := by
  simp [Index, Nat.card_eq_fintype_card]
theorem card_index_le {t : ℕ} (ht : 3 ≤ (t : ℝ)) :
    (Nat.card (Index t) : ℝ) ≤ (t : ℝ)^101 := by
  have ht1 : 1 ≤ (t : ℝ) := by linarith
  rw [card_index, pow_succ (t : ℝ) 100]
  linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg t) 100),
    pow_le_pow_right₀ ht1 (show 50 ≤ 100 by decide)]
namespace Plan
variable {B : Board} {C e d d' : ℕ} (P : B.Plan C e d d')
include P
theorem s1 : 1 ≤ ((B.s : ℝ)) := by linarith only [P.abs]
theorem s0 : 0 < ((B.s : ℝ)) := zero_lt_one.trans_le P.s1
theorem sbPow {k : ℕ} (hk : k ≤ 100000000) : ((B.s : ℝ))^k ≤ ((B.b : ℝ)) :=
  (pow_le_pow_right₀ P.s1 hk).trans (by exact_mod_cast P.b_low)
theorem sb : ((B.s : ℝ)) ≤ ((B.b : ℝ)) := (pow_one ((B.s : ℝ))).symm.trans_le (P.sbPow (by decide))
theorem sb6 : 6 * ((B.s : ℝ)) ≤ ((B.b : ℝ)) := calc
  _ ≤ ((B.s : ℝ))^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [P.abs]) P.s0.le
  _ ≤ ((B.b : ℝ)) := P.sbPow (by decide)
theorem b1 : 1 ≤ ((B.b : ℝ)) := P.s1.trans P.sb
theorem b2 : 2 ≤ ((B.b : ℝ)) := by linarith only [P.abs, P.sb]
theorem b0 : 0 < ((B.b : ℝ)) := zero_lt_one.trans_le P.b1
theorem bmono {i j : ℕ} (h : i ≤ j) : ((B.b : ℝ))^i ≤ ((B.b : ℝ))^j := pow_le_pow_right₀ P.b1 h
theorem bExp : ((B.b : ℝ))^10610 ≤ exp ((B.s : ℝ)) :=
  (pow_le_pow_left₀ P.b0.le (show ((B.b : ℝ)) ≤ ((B.s : ℝ))^C by exact_mod_cast P.b_high) 10610).trans P.room
theorem pay_low : ((B.b : ℝ))^100 ≤ log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.pay.1
theorem pay_pos : 0 < log B.m := (pow_pos P.b0 _).trans_le P.pay_low
theorem rail_low : ((B.b : ℝ))^50 ≤ log B.U - log B.m :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.rail.1
theorem last_low : ((B.b : ℝ))^50 ≤ log B.n - log B.U :=
  (le_mul_of_one_le_right (by positivity) P.s1).trans P.last.1
theorem mu : log B.m < log B.U := sub_pos.mp ((pow_pos P.b0 _).trans_le P.rail_low)
theorem un : log B.U < log B.n := sub_pos.mp ((pow_pos P.b0 _).trans_le P.last_low)
theorem n_low : ((B.b : ℝ))^100 ≤ log B.n := P.pay_low.trans (P.mu.trans P.un).le
theorem n_pos : 0 < log B.n := P.pay_pos.trans (P.mu.trans P.un)
theorem nHigh : log B.n ≤ ((B.b : ℝ))^101 := calc
  _ ≤ ((B.b : ℝ))^100 * (6 * ((B.s : ℝ))) := by
    have h : ((B.b : ℝ))^50 * (2 * ((B.s : ℝ))) ≤ ((B.b : ℝ))^100 * (2 * ((B.s : ℝ))) :=
      mul_le_mul_of_nonneg_right (P.bmono (by decide)) (by positivity)
    linarith only [P.pay.2, P.rail.2, P.last.2, h]
  _ ≤ _ := by rw [pow_succ ((B.b : ℝ)) 100]; gcongr; exact P.sb6
theorem gap : log B.n - log B.m ≤ ((B.b : ℝ))^60 := calc
  _ ≤ ((B.b : ℝ))^50 * (4 * ((B.s : ℝ))) := by linarith only [P.rail.2, P.last.2]
  _ ≤ ((B.b : ℝ))^51 := by rw [pow_succ ((B.b : ℝ)) 50]; gcongr; linarith only [P.s1, P.sb6]
  _ ≤ _ := P.bmono (by decide)
theorem double : log B.n ≤ 2 * log B.m := by
  linarith only [P.gap, P.bmono (show 60 ≤ 100 by decide), P.pay_low]
theorem scalar :
    d' * log B.n ≤ d * log B.m * (1 + (((B.s : ℝ))^30)⁻¹) := by
  have hd : (d : ℝ) ≤ d' := by exact_mod_cast P.d_le
  have hd1 : ((d' : ℝ)-d) * ((B.s : ℝ))^100 ≤ d := by
    rw [← Nat.cast_sub P.d_le]; exact_mod_cast P.d_gap
  have hs : ((B.s : ℝ))^30 * 4 ≤ ((B.s : ℝ))^100 := calc
    _ ≤ ((B.s : ℝ))^31 := by rw [pow_succ ((B.s : ℝ)) 30]; gcongr; linarith only [P.abs]
    _ ≤ _ := pow_le_pow_right₀ P.s1 (by decide)
  have a : ((d' : ℝ)-d) * (((B.s : ℝ))^30*4) * log B.n ≤ d * (2 * log B.m) :=
    mul_le_mul ((mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hd)).trans hd1)
      P.double P.n_pos.le (by positivity)
  have g : (log B.n - log B.m) * ((B.s : ℝ))^30 * 2 ≤ log B.m := calc
    _ ≤ ((B.b : ℝ))^60 * ((B.b : ℝ)) * ((B.b : ℝ)) := by
      exact mul_le_mul (mul_le_mul P.gap (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (pow_nonneg P.b0.le _)) P.b2 (by norm_num)
        (mul_nonneg (pow_nonneg P.b0.le _) P.b0.le)
    _ = ((B.b : ℝ))^62 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.pay_low
  rw [mul_add, mul_one, ← div_eq_mul_inv, ← sub_le_iff_le_add']
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  linarith only [a, mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d)]
theorem width_room : (e+1) * d' ≤ Nat.card B.W := by
  rw [P.card_W]
  have he : 1 ≤ e^2 := one_le_pow₀ P.e_pos
  exact Nat.mul_le_mul_right _ (by omega)
theorem d_room : d ≤ B.b := calc
  _ ≤ (e+1) * d' := P.d_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))
  _ ≤ _ := P.width_room.trans P.width
theorem I_room (i : B.Island) : Nat.card (B.I i) ≤ B.b := by
  apply le_trans _ (P.width_room.trans P.width)
  cases i with
  | none => rw [P.card_A]; exact Nat.mul_le_mul_left _ P.d_le
  | some i => rw [P.card_B]; exact Nat.mul_le_mul (Nat.le_succ _) P.d_le
omit P in
theorem cells_eq : ((Nat.card B.Cell : ℝ)) = B.r * (B.c : ℝ) := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_mul]
omit P in
theorem cells_ge : 1 ≤ ((Nat.card B.Cell : ℝ)) :=
  Nat.one_le_cast.mpr Nat.card_pos
theorem cells_le : ((Nat.card B.Cell : ℝ)) ≤ ((B.b : ℝ))^10501 := by
  rw [cells_eq, P.row, P.col]
  push_cast
  rw [mul_assoc, ← pow_add, pow_succ' ((B.b : ℝ)) 10500]
  exact mul_le_mul_of_nonneg_right P.b2 (pow_nonneg P.b0.le _)
theorem card_args :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib =
      ((Nat.card B.Cell : ℝ)) * (width e * (d : ℝ)) := by
  rw [Nat.card_prod, Nat.card_sigma]
  simp_rw [Nat.card_prod, P.card_A, P.card_B]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, P.ib_eq, width]
  push_cast
  ring
omit P in
theorem args_ge :
    ((Nat.card B.Cell : ℝ)) ≤ (Nat.card B.Ia : ℝ) + Nat.card B.Ib := by
  apply le_trans _ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  conv_rhs => rw [Nat.card_prod, Nat.cast_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr Nat.card_pos)
theorem args_le :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib ≤ ((B.b : ℝ))^10503 := by
  have hw : width e * d ≤ B.b + B.b := by
    unfold width
    rw [add_mul, one_mul]
    refine Nat.add_le_add ?_ P.d_room
    apply le_trans _ P.width
    rw [P.card_W]
    exact Nat.mul_le_mul_left _ P.d_le
  have hw' : width e * (d : ℝ) ≤ ((B.b : ℝ)) + ((B.b : ℝ)) := by exact_mod_cast hw
  have hh : ((B.b : ℝ)) + ((B.b : ℝ)) ≤ ((B.b : ℝ))^2 := by rw [← two_mul, sq]; exact mul_le_mul_of_nonneg_right P.b2 P.b0.le
  rw [P.card_args, show 10503 = 10501 + 2 from rfl, pow_add]
  exact mul_le_mul P.cells_le (hw'.trans hh) (by positivity) (pow_nonneg P.b0.le _)
omit P in
theorem pay_eq :
    B.N = ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * log B.m := by
  rw [N, payloadA, payloadB, logCard_fun, logCard_fun, logCard_fin, add_mul]
theorem total_ge : ((Nat.card B.Cell : ℝ)) * ((B.b : ℝ))^100 ≤ B.N := by
  rw [pay_eq]
  exact mul_le_mul args_ge P.pay_low (pow_nonneg P.b0.le _) (by positivity)
theorem total_pos : 0 < B.N :=
  (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (pow_pos P.b0 _)).trans_le P.total_ge
theorem total_s : ((B.s : ℝ))^100000000 ≤ B.N :=
  (P.sbPow le_rfl).trans (calc
    _ ≤ ((B.b : ℝ))^100 := le_self_pow₀ P.b1 (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (pow_nonneg P.b0.le _) cells_ge).trans P.total_ge)
theorem total_le : B.N ≤ ((B.b : ℝ))^10610 := calc
  _ ≤ ((B.b : ℝ))^10503 * ((B.b : ℝ))^101 := by
    rw [pay_eq]
    exact mul_le_mul P.args_le ((P.mu.trans P.un).le.trans P.nHigh) P.pay_pos.le
      (pow_nonneg P.b0.le _)
  _ ≤ _ := by rw [← pow_add]; exact P.bmono (by decide)
theorem log_total : log B.N ≤ log B.n / ((B.s : ℝ))^30 := by
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ 10610 * log ((B.b : ℝ)) * ((B.s : ℝ))^30 := by
      have h := Real.log_le_log P.total_pos P.total_le
      rw [Real.log_pow, Nat.cast_ofNat] at h
      exact mul_le_mul_of_nonneg_right h (pow_nonneg P.s0.le _)
    _ ≤ ((B.b : ℝ))*((B.b : ℝ))*((B.b : ℝ)) :=
      mul_le_mul (mul_le_mul (P.abs.trans P.sb) (Real.log_le_self P.b0.le)
        (Real.log_nonneg P.b1) P.b0.le) (P.sbPow (by decide)) (pow_nonneg P.s0.le _)
        (mul_nonneg P.b0.le P.b0.le)
    _ = ((B.b : ℝ))^3 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.n_low
theorem tiny {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ((B.b : ℝ))^50 ≤ log y - log x) {k : ℕ} (hk : k ≤ 100000000) :
    ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * x / y ≤ (((B.s : ℝ))^k)⁻¹ := by
  rw [← one_div, div_le_div_iff₀ hy (pow_pos P.s0 _), one_mul, mul_right_comm]
  apply (le_div_iff₀ hx).mp
  calc
    _ ≤ ((B.b : ℝ))^10503 * ((B.b : ℝ)) :=
      mul_le_mul P.args_le (P.sbPow hk) (pow_nonneg P.s0.le _) (pow_nonneg P.b0.le _)
    _ ≤ exp ((B.s : ℝ)) := by rw [← pow_succ]; exact (P.bmono (by decide)).trans P.bExp
    _ ≤ _ := by
      rw [← Real.le_log_iff_exp_le (div_pos hy hx), Real.log_div hy.ne' hx.ne']
      exact P.sb.trans ((le_self_pow₀ P.b1 (by decide)).trans h)
theorem sig_le : logCard B.Sig ≤ B.N * (1 + (((B.s : ℝ))^30)⁻¹) := by
  rw [logCard_fun, logCard_prod, logCard_fun, logCard_fun, logCard_zmod,
    ← add_mul, pay_eq, P.card_args]
  have h : Nat.card B.W + Nat.card B.M ≤ width e * d' := by
    rw [P.card_W, P.card_M, width, add_mul _ 1, one_mul]
    exact Nat.add_le_add_left P.d_le _
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (width e * (d' : ℝ) * log B.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) P.n_pos.le)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [mul_assoc] using P.scalar
theorem follows :
    ((Nat.card B.Cell : ℝ)) * ((Nat.card B.M + ((e*d' : ℕ) : ℝ)) * log B.n) ≤
      B.payloadA + B.N / ((B.s : ℝ))^30 := by
  have room : B.payloadA ≤ B.N :=
    le_add_of_nonneg_right (logCard_nonneg B.PayloadB)
  rw [P.card_M, Nat.cast_mul]
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (((e:ℝ)+1) * d' * log B.n) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ P.n_pos.le
      rw [add_mul, one_mul, add_comm]
      gcongr
      exact P.d_le
    _ ≤ B.payloadA * (1 + (((B.s : ℝ))^30)⁻¹) := by
      have ha : B.payloadA = ((Nat.card B.Cell : ℝ)) * (((e:ℝ)+1) * d) * log B.m := by
        rw [payloadA, logCard_fun, Nat.card_prod, P.card_A, logCard_fin]
        push_cast
        rfl
      rw [ha]
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [mul_assoc] using P.scalar
    _ ≤ _ := by
      rw [mul_add, mul_one, ← div_eq_mul_inv]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right room (pow_nonneg P.s0.le _))
theorem valid : B.Valid := by
  have hn : 0 < (B.n : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : 0 < (B.m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : 0 < (B.U : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm2 : 1 < (B.m : ℝ) :=
    (Real.log_lt_log_iff zero_lt_one hm).mp (Real.log_one.trans_lt P.pay_pos)
  exact {
    s_low := by exact_mod_cast (show 2 ≤ ((B.s : ℝ)) by linarith only [P.abs])
    b_low := P.b_low
    L_eq := P.L_eq
    r_eq := P.row
    c_eq := P.col
    stride_low := P.stride_low
    stride_high := P.stride_high
    ib_le := P.ib_eq.trans_le ((Nat.mul_le_mul_left _ P.e_le).trans P.coeff)
    n_low := P.n_low
    n_high := P.nHigh
    m_dvd := P.dvd
    m_low := by change 1 < B.m; exact_mod_cast hm2
    m_lt_U := Nat.cast_lt.mp ((Real.log_lt_log_iff hm hu).mp P.mu)
    U_lt_n := Nat.cast_lt.mp ((Real.log_lt_log_iff hu hn).mp P.un)
    m_gap := P.gap
    U_gap := P.last_low
    m_U_gap := P.rail_low
    card_W := P.width
    card_M := P.card_M.trans_le P.d_room
    card_I := P.I_room
    T_le := P.T_le
    N_pos := P.total_pos
    N_s := P.total_s
    N_low := by
      rw [← cells_eq]
      exact le_trans (mul_le_mul_of_nonneg_left (P.bmono (by decide)) (Nat.cast_nonneg _))
        P.total_ge
    N_high := P.total_le
    log_N := P.log_total
    logCard_sig := by rw [zpow_neg, zpow_ofNat]; exact P.sig_le
    U_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hu hn P.last_low (by decide)
    m_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hm hu P.rail_low (by decide)
    log_U := P.un.le.trans P.double
  }
theorem Cpos : 0 < (C : ℝ) := Nat.cast_pos.mpr (P.e_pos.trans_le P.e_le)
theorem saving_rate :
    (width e : ℝ) * (2*((B.s : ℝ))) ≤ ((C : ℝ)⁻¹ / 2 * log 2) * ((B.s : ℝ))^2 := by
  have ht : width e * 4 * (C : ℝ) ≤ ((B.s : ℝ)) * log 2 := by
    apply le_trans _ P.margin
    gcongr
    exact width_mono P.e_le
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (C : ℝ) from mul_pos (by norm_num) P.Cpos)
  calc
    _ = (width e : ℝ) * 4 * C * ((B.s : ℝ)) := by ring
    _ ≤ ((B.s : ℝ)) * log 2 * ((B.s : ℝ)) := mul_le_mul_of_nonneg_right ht P.s0.le
    _ = 1 * log 2 * ((B.s : ℝ))^2 := by ring
    _ = _ := by rw [← inv_mul_cancel₀ P.Cpos.ne']; ring
theorem saving :
    B.N / ((B.s : ℝ))^2 ≤ ((Nat.card B.Cell : ℝ)) *
      ((Nat.card (Index B.b) * (Nat.card B.M : ℝ)) * ((C : ℝ)⁻¹ / 2) * log 2) := by
  have hc : ((B.b : ℝ))^100 ≤ Nat.card (Index B.b) := by
    rw [card_index]
    exact (le_add_of_nonneg_right (pow_nonneg P.b0.le _)).trans
      (le_add_of_nonneg_right (pow_nonneg P.b0.le _))
  let r := (Nat.card (Index B.b) : ℝ)
  have hl : log B.m ≤ r * (2*((B.s : ℝ))) :=
    P.pay.2.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [pay_eq, P.card_args, P.card_M]
  apply (div_le_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (width e * (d : ℝ)) * (r * (2*((B.s : ℝ)))) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = ((Nat.card B.Cell : ℝ)) * (r*d) * (width e * (2*((B.s : ℝ)))) := by ring
    _ ≤ ((Nat.card B.Cell : ℝ)) * (r*d) * (((C : ℝ)⁻¹ / 2 * log 2) * ((B.s : ℝ))^2) :=
      mul_le_mul_of_nonneg_left P.saving_rate (by unfold r; positivity)
    _ = _ := by unfold r; ring
omit P in
theorem charge {a a' c c' u u' v v' z z' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (ha' : a ≤ a') (hc' : c ≤ c') (hu' : u ≤ u') (hv' : v ≤ v') (hz' : z ≤ z') :
    a * (c * (u*v)) * z ≤ a' * (c' * (u'*v')) * z' := by
  have := ha.trans ha'
  have := hc.trans hc'
  have := hu.trans hu'
  have := hv.trans hv'
  gcongr
theorem pad_capacity :
    ((Nat.card B.Cell : ℝ)) * ((Nat.card (Index B.b) : ℝ) * (Nat.card B.M * 2)) * ((B.s : ℝ))^30 ≤ exp ((B.s : ℝ)) := by
  have hc := card_index_le ((show 3 ≤ ((B.s : ℝ)) by linarith only [P.abs]).trans P.sb)
  calc
    _ ≤ ((B.b : ℝ))^10501 * (((B.b : ℝ))^101 * (((B.b : ℝ))*((B.b : ℝ)))) * ((B.b : ℝ)) := by
      have ht : (Nat.card B.M : ℝ) ≤ ((B.b : ℝ)) := by exact_mod_cast (P.card_M.trans_le P.d_room)
      exact charge (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by norm_num) (pow_nonneg P.s0.le _) P.cells_le hc ht P.b2 (P.sbPow (by decide))
    _ = ((B.b : ℝ))^10605 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.bExp
theorem budget {p : Index B.b → Nat.Primes} (hp : ∀ i, ((B.s : ℝ)) ≤ log (p i : ℕ)) :
    B.Budget p C (e*d') := by
  have hlow i := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (p i).2.pos)).mp (hp i)
  refine {
    valid := P.valid
    even_cells := by
      rw [Nat.card_prod, Nat.card_fin, P.row, mul_assoc]
      exact even_two_mul _
    prime_low := fun i => by
      have hL : (B.L : ℝ) ≤ ((B.b : ℝ)) := by exact_mod_cast (P.L_eq.trans_le P.b_low)
      have hb : 1 < ((B.b : ℝ)) := (by norm_num : (1:ℝ)<2).trans_le P.b2
      have h : ((B.b : ℝ)) < ((B.b : ℝ))^10610 := by
        simpa only [pow_one] using pow_lt_pow_right₀ hb (show 1 < 10610 by decide)
      exact_mod_cast (max_le P.b2 hL).trans_lt (h.trans_le (P.bExp.trans (hlow i)))
    width := by
      rw [P.card_M]
      apply le_trans _ P.width_room
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left P.d_le _
    padding := ?_
    follower := P.follows
    saving := P.saving
    cover := by
      rw [div_eq_mul_inv, ← mul_inv_rev]
      exact (inv_le_inv₀ P.s0 (mul_pos (by norm_num) P.Cpos)).mpr (by exact_mod_cast P.coeff)
  }
  calc
    _ ≤ ((Nat.card B.Cell : ℝ)) * (∑ _ : Index B.b, Nat.card B.M * (2 / exp ((B.s : ℝ)))) := by
      gcongr with i
      exact hlow i
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      simp only [← mul_div_assoc]
      rw [zpow_neg, zpow_ofNat, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos P.s0 _), one_mul]
      exact P.pad_capacity
end Plan
theorem batch {s : ℝ} {k : ℕ} (p : Fin k → Nat.Primes)
    (h : ∀ i, log (p i : ℕ) ∈ Set.Icc s (2*s)) :
    0 < ∏ i, (p i : ℕ) ∧ log (∏ i, (p i : ℕ) : ℕ) ∈ Set.Icc (k*s) (k*(2*s)) := by
  refine ⟨Finset.prod_pos (fun i _ => (p i).2.pos), ?_⟩
  rw [Nat.cast_prod, Real.log_prod (fun i _ => (Nat.cast_pos.mpr (p i).2.pos).ne')]
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
theorem allocate {B : Board} {C e d d' : ℕ}
    (hL : Large C B.s) (h : B.Model C e d d') (p : Index B.b → Nat.Primes)
    (hp : ∀ i, log (p i : ℕ) ∈ Set.Icc (B.s : ℝ) (2*B.s)) :
    ∃ K : Kit, K.n = ∏ i, (p i : ℕ) ∧ (B.expand K).Budget p C (e*d') := by
  let m := ∏ i, (p (.inl (.inl i)) : ℕ)
  let x := ∏ i, (p (.inl (.inr i)) : ℕ)
  let y := ∏ i, (p (.inr i) : ℕ)
  obtain ⟨hm,hpm⟩ := batch (fun i => p (.inl (.inl i))) (fun _ => hp _)
  obtain ⟨hx,hpx⟩ := batch (fun i => p (.inl (.inr i))) (fun _ => hp _)
  obtain ⟨hy,hpy⟩ := batch (fun i => p (.inr i)) (fun _ => hp _)
  have hu : 0 < m*x := Nat.mul_pos hm hx
  rw [Nat.cast_pow] at hpm hpx hpy
  have hb := NeZero.pos B.b
  let K : Kit := {
    n := m*x*y
    m := m
    U := m*x
    r := 2 * B.b^10000
    c := B.b^500
    nz_n := ⟨(Nat.mul_pos hu hy).ne'⟩
    nz_m := ⟨hm.ne'⟩
    nz_U := ⟨hu.ne'⟩
    nz_r := ⟨(Nat.mul_pos (by decide) (pow_pos hb _)).ne'⟩
    nz_c := ⟨(pow_pos hb _).ne'⟩
  }
  have plan : (B.expand K).Plan C e d d' := {
    toModel := { h with }
    toLarge := hL
    row := rfl
    col := rfl
    dvd := dvd_mul_of_dvd_left (dvd_mul_right m x) y
    pay := hpm
    rail := by
      change log (m*x : ℕ) - log m ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hx).ne',
        add_sub_cancel_left]
      exact hpx
    last := by
      change log (m*x*y : ℕ) - log (m*x : ℕ) ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hu).ne' (Nat.cast_pos.mpr hy).ne',
        add_sub_cancel_left]
      exact hpy
  }
  refine ⟨K, ?_, plan.budget (p := p) (fun i => (hp i).1)⟩
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
end Board
theorem Supply.assemblyStep (primes : Windows) : Supply := by
  intro E _ C
  refine ((primes E (C*101)).and_eventually (Board.large C)).mono ?_
  rintro s ⟨⟨S,hS,hp⟩,hL⟩ B hs e d d' hm
  subst s
  let I := Board.Index B.b
  have hb : 3 ≤ (B.b : ℝ) := by
    have hs3 : 3 ≤ B.s := by exact_mod_cast ((by norm_num : (3:ℝ) ≤ 10610).trans hL.abs)
    exact_mod_cast hs3.trans ((Nat.le_self_pow (by decide) _).trans hm.b_low)
  have hcard : Nat.card I ≤ B.b ^ 101 := by exact_mod_cast Board.card_index_le hb
  have hr : Fintype.card I ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [pow_mul] at hS
    exact hcard.trans ((Nat.pow_le_pow_left hm.b_high _).trans hS)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hr
  let p i := (f i).1
  obtain ⟨K,hK⟩ := Board.allocate hL hm p (fun i => (hp _ (f i).2).1)
  exact ⟨I,inferInstance,p,K, Subtype.val_injective.comp f.injective, fun i => hp _ (f i).2, hK⟩
end OAI.NumberTheory.Transcendence.Exponential.Probe
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Displacement.Light ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
open Matrix MvPolynomial PolyAction Lens Arith Drive Groups Filter
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν]
variable {G : Subgroup (GL ι ℂ)} {x : Coord ι ν → ℂ} {y : ℂ}
variable (H : Witness G x y) {J N : ℕ}
section
variable (D : Derivation ℚ ℂ ℂ)
private def Jet (P : MvPolynomial Unit ℂ) (z : ℂ) : Prop :=
  constantCoeff P = z ∧ constantCoeff (pderiv () P) = D z
private lemma jet_mul {P Q : MvPolynomial Unit ℂ} {z w : ℂ} (hP : Jet D P z)
    (hQ : Jet D Q w) : Jet D (P * Q) (z * w) := by
  simp [Jet, hP.1, hP.2, hQ.1, hQ.2, Derivation.leibniz]
private lemma jet_monoEval {τ : Type} {p : τ → MvPolynomial Unit ℂ} {z : τ → ℂ}
    (hp : ∀ i, Jet D (p i) (z i)) (m : τ →₀ ℕ) :
    Jet D (monoEval m p) (monoEval m z) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [Jet]
  | add _ _ i j => rw [monoEval_add, monoEval_add]; exact jet_mul D i j
  | single a b =>
    rw [monoEval_single, monoEval_single]
    induction b with
    | zero => simp [Jet]
    | succ b i => rw [pow_succ, pow_succ]; exact jet_mul D i (hp _)
private lemma derivative_mem {τ : Type} [Fintype τ] {F : IntermediateField ℚ ℂ}
    (z : τ → ℂ) (v : Mon τ J → ℂ)
    (h : ∀ t ∈ F, evalVec J (z + t • (D ∘ z)) ⬝ᵥ v ∈ F) :
    (D ∘ evalVec J z) ⬝ᵥ v ∈ F := by
  let p : τ → MvPolynomial Unit ℂ := fun i => C (z i) + X () * C (D (z i))
  have hp (i) : Jet D (p i) (z i) := by simp [Jet, p]
  let P := ∑ m, C (v m) * evalVec J p m
  rw [dotProduct_comm]
  have : v ⬝ᵥ (D ∘ evalVec J z) = coeff (Finsupp.single () 1) P := by
    refine (Finset.sum_congr rfl ?_).trans (coeff_sum ..).symm
    intro m _
    have := (jet_monoEval D hp m.val).2
    rw [constantCoeff_eq, coeff_pderiv] at this
    rw [coeff_C_mul]
    congr 1
    simpa [evalVec_eq] using this.symm
  rw [this]
  apply coeff_mem_of_eval_mem F.toSubmodule
  intro x
  let r := algebraMap ℚ ℂ ∘ x
  have e : (fun i => eval r (p i)) = z + r () • (D ∘ z) := by funext; simp [p]
  specialize h (r ()) (F.algebraMap_mem _)
  change eval r P ∈ F
  simp only [P, _root_.map_sum, _root_.map_mul, eval_C, map_evalVec, e]
  rwa [dotProduct_comm] at h
end
private lemma segment {F : IntermediateField ℚ ℂ} {a b t : ℂ}
    (hy : y = a * b) (ha : a ∈ F) (ht : t ∈ F)
    (i : H.Island) (p : H.Lane i) {l : ℕ} (hl : l ≤ N) :
    ∃ v : H.Key J → ℂ,
      (fun m => (H.ev t ᵥ* (H.mat J N l i).map (Int.castRingHom ℂ)) (p, m)) =
        b ^ l • v ∧
      ∀ u, evalVec J x ⬝ᵥ u ∈ F → (H.D ∘ evalVec J x) ⬝ᵥ u ∈ F → v ⬝ᵥ u ∈ F := by
  have hyp : y ^ l = b ^ l * a ^ l := by rw [hy, mul_pow, mul_comm]
  have h := F.mul_mem (pow_mem ha l) (pow_mem ht p.val)
  cases i with
  | none =>
    refine ⟨(a ^ l * t ^ p.val) • evalVec J x, ?_, ?_⟩
    · funext m
      refine (H.ev_matA hl t p m).trans ?_
      rw [hyp]
      simp [mul_assoc]
    · intro u hu _
      rw [smul_dotProduct]
      exact F.mul_mem h hu
  | some i =>
    refine ⟨(a ^ l * t ^ p.val) • ((t^(H.e+1) - (l:ℂ)*t) • evalVec J x -
      H.D ∘ evalVec J x), ?_, ?_⟩
    · funext m
      refine (H.ev_matB hl t p m).trans ?_
      rw [hyp]
      simp [mul_assoc]
    · intro u hu hu'
      rw [smul_dotProduct, sub_dotProduct, smul_dotProduct]
      exact F.mul_mem h (F.sub_mem (F.mul_mem (F.sub_mem (pow_mem ht _)
        (F.mul_mem (F.natCast_mem _) ht)) hu) hu')
private lemma derivative_translate {F : IntermediateField ℚ ℂ}
    (P : Matrix ι ι ℂ) (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (hx : x = translate z P)
    (v : Mon (Coord ι ν) J → ℂ)
    (h : ∀ w, (∀ i, w i ∈ F) → evalVec J (translate w P) ⬝ᵥ v ∈ F) :
    (H.D ∘ evalVec J x) ⬝ᵥ v ∈ F := by
  apply derivative_mem
  intro t ht
  let u := H.L.map (Int.castRingHom ℂ) *ᵥ z
  have : x + t • (H.D ∘ x) = translate (z + t • u) P := by
    have e : H.D ∘ x = translate u P :=
      H.D_x.trans ((congrArg ((H.L.map (Int.castRingHom ℂ)).mulVec) hx).trans (H.equivariance _ _))
    refine (congrArg₂ (fun v w => v + t • w) hx e).trans (coord_ext ?_ (fun _ => rfl))
    change block z * P + t • (block u * P) = (block z + t • block u) * P
    rw [Matrix.add_mul, Matrix.smul_mul]
  rw [this]
  exact h _ (fun _ => F.add_mem (hz _) (F.mul_mem ht (F.sum_mem (fun _ _ =>
    F.mul_mem (F.intCast_mem _) (hz _)))))
open Amp
variable [DecidableEq ν] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {F K : IntermediateField ℚ ℂ} {σ : Scale}
private def SmallPair (F : IntermediateField ℚ ℂ) (Q : Pair ι ℂ) :=
  Q.d ∈ F ∧ ∀ i j, Q.N i j ∈ F
private def Samples (F : IntermediateField ℚ ℂ) (P : GL ι ℂ) (M : GL κ ℂ) (c : ℂ)
    (B : Pair ι (MvPolynomial κ ℤ)) : Prop :=
  ∀ r : κ → ℚ, ∃ Q, SmallPair F Q ∧ Along P c
    (B.map (beval ((M⁻¹).val *ᵥ (algebraMap ℚ ℂ ∘ r)))) Q
variable {P : GL ι ℂ} {M : GL κ ℂ} {c : ℂ} {B : Pair ι (MvPolynomial κ ℤ)}
omit [DecidableEq ι] [DecidableEq ν] in
private lemma signature_mem {Q : Pair ι ℂ} (h : SmallPair F Q)
    (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (m : Mon (Coord ι ν) J) :
    signature Q z m ∈ F := by
  have hi : ∀ i, input Q z i ∈ F := by
    rintro (⟨i,j⟩|i)
    · exact F.sum_mem (fun _ _ => F.mul_mem (hz _) (h.2 _ _))
    · exact F.mul_mem h.1 (hz _)
  rw [signature, evalVec_prod]
  exact F.mul_mem (pow_mem h.1 _) (prod_mem (fun _ _ => pow_mem (hi _) _))
private def response (B : Pair ι (MvPolynomial κ ℤ)) (M : GL κ ℂ) (c : ℂ)
    (m : Mon (Coord ι ν) J) :
    Matrix (Mon (Coord ι ν) J) (Mon κ (order ν B J)) ℂ :=
  c ^ J • ((carrier B m).map (Int.castRingHom ℂ) *
    affMat (order ν B J) (M⁻¹).val 0)
private lemma response_small (h : Samples F P M c B) (m : Mon (Coord ι ν) J)
    (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F) (n) :
    (evalVec J (translate z P.val) ᵥ* response B M c m) n ∈ F := by
  apply mem_of_sum_evalVec_mem F.toSubmodule
  intro r
  simp only [Algebra.smul_def, map_evalVec]
  change evalVec _ (algebraMap ℚ ℂ ∘ r) ⬝ᵥ (evalVec J _ ᵥ* response B M c m) ∈ F
  obtain ⟨Q, hs, ha⟩ := h r
  rw [dotProduct_comm, response, vecMul_smul, smul_dotProduct, smul_eq_mul,
    ← vecMul_vecMul, ← dotProduct_mulVec, affMat_mulVec_evalVec_linear, carrier_signature,
    ← signature_along ha]
  exact signature_mem hs z hz m
private lemma response_mul (m : Mon (Coord ι ν) J) :
    response B M c m * affMat (order ν B J) M.val 0 =
      c ^ J • (carrier B m).map (Int.castRingHom ℂ) := by
  rw [response, Matrix.smul_mul, Matrix.mul_assoc, ← affMat_mul_linear, Units.inv_mul,
    affMat_one, Matrix.mul_one]
private lemma response_law (h : Samples F P M c B)
    {a b t : ℂ} (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ F)
    (hx : x = translate z P.val) (hy : y = a * b) (ha : a ∈ F) (ht : t ∈ F)
    (i : H.Island) {l : ℕ} (hl : l ≤ N) (j : H.Arg J i) :
    ∃ u, (∀ n, u n ∈ F) ∧ b ^ l • (u ᵥ* affMat (order ν B J) M.val 0) =
      ((c ^ J • H.ev t) ᵥ* (H.mat J N l i).map (Int.castRingHom ℂ)) ᵥ*
        (Amp.lift B j).map (Int.castRingHom ℂ) := by
  obtain ⟨v, hv, hv'⟩ := H.segment (J := J) hy ha ht i j.1 hl
  refine ⟨v ᵥ* response B M c j.2, fun n => ?_, ?_⟩
  · let u := fun i => response B M c j.2 i n
    have hs (w : Coord ι ν → ℂ) (hw : ∀ i, w i ∈ F) :
        evalVec J (translate w P.val) ⬝ᵥ u ∈ F := response_small h _ w hw n
    have hx' : evalVec J x ⬝ᵥ u ∈ F := (congrArg (evalVec J) hx).symm ▸ hs z hz
    exact hv' u hx' (H.derivative_translate _ z hz hx _ hs)
  · rw [vecMul_vecMul, response_mul, vecMul_smul, smul_vecMul, smul_vecMul, lift_vecMul, hv,
      smul_vecMul, smul_comm]
variable {focus : κ → ℤ}
private lemma samples_of_lens {I : Type*} {Y : RSys qbar I κ} {A : RSys qbar I ι}
    (σ : Scale) (L : LensAt Y A focus) :
    ∃ T : Set ℂ, T.Finite ∧ (∀ t ∈ T, t ∈ σ.S) ∧
      ∀ F : IntermediateField ℚ ℂ, (∀ t ∈ T, t ∈ F) → ∃ c : ℂ, c ≠ 0 ∧
        Samples F (GeneralLinearGroup.map σ.ι.toRingHom A.P)
          (GeneralLinearGroup.map σ.ι.toRingHom Y.P) c L.B := by
  let g := algebraMap qbar ℂ
  let p : Option (ι × ι) → MvPolynomial κ qbar :=
    fun i => i.elim L.R.d (fun ij => L.R.N ij.1 ij.2)
  refine ⟨g '' (⋃ i, ((p i).coeffs : Set qbar)), (Set.finite_iUnion
    (fun _ => Finset.finite_toSet _)).image _, ?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩
    exact σ.S.algebraMap_mem _
  intro F hF
  obtain ⟨c, hc, h⟩ := L.alongP
  refine ⟨σ.ι c, (map_ne_zero _).mpr hc, ?_⟩
  intro r
  let f := σ.ι.toRingHom
  let r' := algebraMap ℚ ℂ ∘ r
  have hr : f ∘ r' = r' := by ext; simp [r']
  specialize h ((Y.P⁻¹).val *ᵥ r')
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at h
  have ha := h.map f
  have e : f ∘ ((Y.P⁻¹).val *ᵥ r') =
      (GeneralLinearGroup.map f Y.P)⁻¹.val *ᵥ r' := by
    funext i
    change f (((Y.P⁻¹).val *ᵥ r') i) = (((Y.P⁻¹).val.map f) *ᵥ r') i
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, _root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_mul, Matrix.map_apply, show f (r' j) = r' j from congrFun hr j]
  rw [Pair.map_beval, e] at ha
  refine ⟨_, ?_, ha⟩
  have hm (i) : f (eval₂ g r' (p i)) ∈ F := by
    rw [eval₂_eq, _root_.map_sum]
    refine F.sum_mem (fun m hm => ?_)
    rw [_root_.map_mul, _root_.map_prod]
    refine F.mul_mem ?_ (prod_mem (fun j _ => ?_))
    · change σ.ι (algebraMap qbar ℂ _) ∈ _
      rw [σ.ι.commutes]
      exact hF _ ⟨_, Set.mem_iUnion.mpr ⟨i, coeff_mem_coeffs m (mem_support_iff.mp hm)⟩, rfl⟩
    · rw [_root_.map_pow, show f (r' j) = r' j from congrFun hr j]
      exact pow_mem (F.algebraMap_mem _) _
  exact ⟨hm none, fun i j => hm (some (i,j))⟩
public def LightCoordination : Prop :=
  ∀ (σ : Scale) (β : qbar) (T : Set ℂ), T.Finite → (∀ t ∈ T, t ∈ σ.S) →
    ∃ K F : IntermediateField ℚ ℂ, NumberField K ∧ (β : ℂ) ∈ K ∧ ¬ (F : Set ℂ).Countable ∧
      (∀ t ∈ T, t ∈ F) ∧
      ∀ z ∈ F, ∃ v, σ.Light v ∧ σ.Rep v z ∧ ∀ᶠ r in σ.ultra, v r ∈ K
variable {H} {base : IntermediateField ℚ ℂ}
public structure Kit (V : Vertex base κ) (focus : κ → ℤ)
    (B : Pair ι (MvPolynomial κ ℤ)) (K : IntermediateField ℚ ℂ) (S : H.Schedule) where
  σ : Scale
  β : qbar
  mem : (β : ℂ) ∈ K
  decks : ∃ c ≤ S.b, V.HasDecks False 1 c
  card : Nat.card κ ≤ S.b
  cardMon : Nat.card (Mon κ (order ν B S.J)) ≤ S.b
  bound : order ν B S.J ≤ S.b
  focus_le (r) : (focus r).natAbs ≤ S.b
  bound_lift (i : H.Island) (j a : H.Arg S.J i) (n) :
    |(Amp.lift B j a n : ℝ)| ≤ Real.exp S.b
  ev : H.Space S.J S.N → ℂ
  u : (i : H.Island) → Fin S.L → H.Arg S.J i → Mon κ (order ν B S.J) → ℂ
  indep : LinearIndependent ℚ ev
  light (i k j n) : ∃ v, σ.Light v ∧ σ.Rep v (u i k j n) ∧ ∀ᶠ r in σ.ultra, v r ∈ K
  law (i k j) :
    σ.ι (Complex.exp β) ^ S.time i k •
        (u i k j ᵥ* affMat (order ν B S.J) (V.P.val.map σ.ι) 0) =
      (ev ᵥ* (H.mat S.J S.N (S.time i k) i).map (Int.castRingHom ℂ)) ᵥ*
        (Amp.lift B j).map (Int.castRingHom ℂ)
variable {V : Vertex base κ}
public def Kit.make [NumberField base] [NumberField K] {S : H.Schedule}
    (W : Kit V focus B K S) : Lift.Seed S.board where
  F := base
  K := K
  α := W.σ
  β := W.β
  ι := κ
  V := V
  d := order ν B S.J
  x := focus
  M _ := Amp.lift B
  ev := W.ev
  u := W.u
  β_mem := W.mem
  decks := W.decks
  card_ι := W.card
  card_Mon := W.cardMon
  d_le := W.bound
  x_le := W.focus_le
  M_le := W.bound_lift
  ev_indep := W.indep
  u_light := W.light
  law := W.law
lemma kit_exists (H : Witness G x y) (lc : LightCoordination) (hv : V.Ready False)
    {pr : Set Nat.Primes} {A : RSys qbar (↥pr × ↥(GK base)) ι}
    (L : LensAt (V.sys pr) A focus)
    (σ : Scale) (β : qbar) (z : Coord ι ν → ℂ) (hz : ∀ i, z i ∈ σ.S)
    (hx : x = translate z (A.P.val.map σ.ι))
    (a : ℂ) (ha : a ∈ σ.S) (hy : y = a * σ.ι (Complex.exp β)) :
    ∃ (K : IntermediateField ℚ ℂ) (r : ℕ → ℕ), NumberField K ∧
      (∀ f, Grows f → Grows (fun s => r (f s))) ∧
      ∀ S : H.Schedule, r S.J ≤ S.b → Nonempty (Kit V focus L.B K S) := by
  obtain ⟨T, hT, hTs, h⟩ := samples_of_lens σ L
  obtain ⟨K, F, hK, hm, hunc, hF, hl⟩ := lc σ β (insert a (T ∪ Set.range z))
    ((hT.union (Set.finite_range _)).insert _) (by
      rintro _ (rfl|ht|⟨_, rfl⟩)
      exacts [ha, hTs _ ht, hz _])
  obtain ⟨c, hc, hs⟩ := h F (fun _ ht => hF _ (.inr (.inl ht)))
  have hz' (i) : z i ∈ F := hF _ (.inr (.inr ⟨i, rfl⟩))
  have ha' : a ∈ F := hF _ (.inl rfl)
  obtain ⟨d, _, hd⟩ := hv 1
  obtain ⟨C, hC⟩ := lift_bound ν L.B
  obtain ⟨D, hD⟩ := (Set.finite_range (fun i => (focus i).natAbs)).bddAbove
  let o := order ν L.B
  refine ⟨K, fun J => max (max (max d (Nat.card κ)) (Fintype.card (Mon κ (o J))))
    (max (o J) (max D (J*C))), hK, ?_, ?_⟩
  · intro f hf
    have ho : Grows (fun s => o (f s)) := hf.mul (.const _)
    exact .max' (.max' (.const _) (ho.cardMon κ)) (ho.max' (.max' (.const _) (hf.mul (.const _))))
  intro S hb
  simp only [sup_le_iff] at hb
  obtain ⟨⟨⟨hd', hk'⟩, hn⟩, ho', hD', hC'⟩ := hb
  obtain ⟨t, ht, he⟩ := H.exists_ev S.J S.N hunc
  choose u hu hu' using fun i k => H.response_law (J := S.J) hs z hz' hx hy ha' ht i (S.time_le i k)
  refine ⟨⟨σ, β, hm, ⟨d, hd', hd⟩, hk', ?_, ho', ?_, ?_, _, u,
    linearIndependent_scale he (pow_ne_zero S.J hc),
    fun i k j n => hl _ (hu i k j n), hu'⟩⟩
  · rwa [Nat.card_eq_fintype_card]
  · exact fun _ => (hD (Set.mem_range_self _)).trans hD'
  · intro i j a n
    exact (hC j a n).trans (Real.exp_le_exp.mpr (by exact_mod_cast hC'))
end OAI.NumberTheory.Transcendence.Exponential.Displacement.Witness
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarReset ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
variable {flavor : Flavor} [Working flavor]
open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
public structure Well (U : Kit b D) (K w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat (r : U.R) : U.heat r ≤ K
  charge (r : U.R) (d : D) : |U.charge r d| ≤ Z
  records (h : ℕ) : Nat.card {r // U.heat r ≤ h} ≤ 2^((h+1)*w)
theorem Well.card {U : Kit b D} (h : Well U K w Z n) :
    Nat.card U.R ≤ 2^((K+1)*w) :=
  le_trans (Nat.card_le_card_of_injective (fun r => ⟨r,h.heat r⟩)
    (fun _ _ e => congrArg Subtype.val e)) (h.records K)
public structure Ready (L : CutDeck b D rate K) (w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : L.Cfg x) : c.rows.card ≤ n
  heat (r : L.R) : L.heat r ≤ K
  charge (r : L.R) (d : D) : |L.charge r d| ≤ Z
  vocabulary : (Nat.card L.R + 2)^K ≤ 2^w
  small (r : L.R) : (L.rule r).Small ((K+1)*(2*w))
  clean (r : L.R) (h : L.heat r = 0) : (L.rule r).Small (2*w)
  states (r : L.R) : Nat.card (L.rule r).state ≤ 2^((L.heat r + 1)*w)
public def overhead (K e n Z d : ℕ) : ℕ :=
  let prof := (n+1) * (2 * ((K+1) * (2*Z+1)^d))
  let label := prof * ((n+n+2)^1000 * (n+2)^e)
  (label * (label * 4)^4 + 2)^K
theorem overhead_mono {e n' Z' d d' : ℕ}
    (hn : n ≤ n') (hZ : Z ≤ Z') (hd : d ≤ d') :
    overhead K e n Z d ≤ overhead K e n' Z' d' := by
  unfold overhead
  dsimp only
  gcongr <;> omega
section
variable [NeZero b] {U : Kit b D}
public structure Reset (U : Kit b D) (rate K w Z n : ℕ) where
  well : Well U K w Z n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send (r : U.R) (p : Port) :
    max (send r p).1 (send r p).2 < 2^((K+1)*(2*w))
  max_clean (r : U.R) (h : U.heat r = 0) (p : Port) :
    max (send r p).1 (send r p).2 < 2^(2*w)
namespace Reset
variable (p : Reset U rate K w Z n)
public abbrev Profile (b : ℕ) (D : Type) (K Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K+1) × (D → (Finset.Icc (-(Z:ℤ)) (Z:ℤ)))
public def profile (r : U.R) : Profile b D K Z :=
  (U.terminal r, U.bit r, ⟨_,Nat.lt_succ_of_le (p.well.heat r)⟩, fun d =>
    ⟨_, Finset.mem_Icc.mpr (abs_le.mp (p.well.charge r d))⟩)
public abbrev Label := Profile b D K Z × p.cert.alphabet × p.sep.alphabet
public def test (e : Env p.Label) : Prop :=
  p.cert.test (e.map fun l => (l.1.1,l.2.1)) ∧
  p.sep.test (e.map fun l => (p.cert.name l.2.1,l.2.2))
public abbrev Tile := {e // p.test e}
public abbrev data (r : p.Tile) : Profile b D K Z := r.1.self.1
public def terminal (r : p.Tile) := (p.data r).1
public def name (r : p.Tile) := p.cert.name r.1.self.2.1
public def part (r : p.Tile) := p.sep.key r.1.self.2.2
public abbrev sock (r : p.Tile) := r.1.sock
public def rule (r : p.Tile) : LocalRule where
  state := {s : U.R // p.profile s = p.data r}
  msg s := p.send s.1
  wt s := U.wt s.1
variable {V : Type}
theorem realize {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    (f v).1 = G.env (fun u => (f u).1.self) v :=
  (Map.match_env (e := fun u => (f u).1)).mp hm v
theorem pass {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f)) (v : V) :
    p.test (G.env (fun u => (f u).1.self) v) :=
  p.realize hm v ▸ (f v).2
theorem sound [Finite V] (hne : Nonempty V)
    {G : Map V} {f : V → p.Tile}
    (hm : G.Match (onPorts p.sock f))
    (hr : ((Multiset.tab f).map p.terminal).count (some 0) ≤ 1) :
    (Injective (onPorts p.sock f) ∧ G.Panel (p.terminal ∘ f)) ∧
    Injective (p.name ∘ f) ∧ Cut G (p.name ∘ f) (p.part ∘ f) rate K ∧
    Nat.card V ≤ n := by
  let t := p.terminal ∘ f
  let c (v : V) := (f v).1.self.2.1
  have hc (v : V) : p.cert.test (G.env (fun u => (t u,c u)) v) :=
    (p.pass hm v).1
  obtain ⟨v,hv⟩ := p.cert.rooted G t c hc (Classical.choice hne)
  rw [Multiset.map_tab, Multiset.count_tab, Finite.card_le_one_iff_subsingleton] at hr
  obtain ⟨hp,hi,hs⟩ := p.cert.sound G t
    ⟨v,hv,fun u hu => congrArg Subtype.val (hr.1 ⟨u,hu⟩ ⟨v,hv⟩)⟩ c hc
  refine ⟨⟨?_,hp⟩,hi,
    p.sep.cut G (p.name ∘ f) hi (fun u => (f u).1.self.2.2) (fun u => (p.pass hm u).2),
    hs⟩
  intro d e h
  have he := congrArg Prod.fst h
  exact Prod.ext
    (hi (congrArg (fun a => p.cert.name a.1.2.1) he))
    (congrArg (fun a : Dart p.Label => a.2) he)
theorem unique_lift [Finite V] {G : Map V} (a : V → Profile b D K Z)
    (hp : G.Panel (fun v => (a v).1)) (hs : Nat.card V ≤ n) :
    ∃! f : V → p.Tile, (∀ v, a v = p.data (f v)) ∧ G.Match (onPorts p.sock f) := by
  let t (v : V) := (a v).1
  obtain ⟨c,hc,uc⟩ := p.cert.valid G t hs hp
  have hi := (p.cert.sound G t (hp.each 0) c hc).2.1
  obtain ⟨s,hcert,us⟩ := p.sep.valid G _ hi
  let l (v : V) : p.Label := (a v,c v,s v)
  refine ⟨fun v => ⟨G.env l v,hc v,hcert v⟩,
    ⟨(fun _ => rfl), G.match_env_of l⟩, ?_⟩
  rintro f ⟨ha,hm⟩
  have he : (fun v => (f v).1.self.2.1) = c := uc _ (fun v => by
    unfold t
    rw [funext ha]
    exact (p.pass hm v).1)
  have he' : (fun v => (f v).1.self.2.2) = s := us _ (fun v => by
    rw [← he]
    exact (p.pass hm v).2)
  have : (fun v => (f v).1.self) = l :=
    funext fun v => Prod.ext (ha v).symm (Prod.ext (congrFun he v) (congrFun he' v))
  exact funext fun v => Subtype.ext ((p.realize hm v).trans (by rw [this]))
variable [Finite D]
public def deck : CutDeck b D rate K where
  R := p.Tile
  terminal := p.terminal
  bit r := (p.data r).2.1
  K := Dart p.Label
  sock := p.sock
  pos := U.pos
  sound := fun hne _ _ hm hr => (p.sound hne hm hr).1
  charge r d := (p.data r).2.2.2 d
  heat r := (p.data r).2.2.1
  rule := p.rule
  cheap _ s := U.cheap s.1
  Id := Fin n
  name := p.name
  part := p.part
  peer k := p.sep.key k.1.2.2
  own _ _ := rfl
  guarantee := by
    intro _ _ _ _ hv _ hm
    obtain ⟨-,hi,hc,-⟩ := p.sound (hv.nonempty rfl) hm hv.roots.le
    exact ⟨hi,hc⟩
public def proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (fun a => a.2.1) r.2.2
  charge r := congrArg (fun a d => (a.2.2.2 d).1) r.2.2
  heat r := congrArg (fun a => a.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2
theorem full_ext {r s : p.deck.full.R} (hrt : r.1 = s.1)
    (hs : p.proj.forget r = p.proj.forget s) : r = s := by
  obtain ⟨r,a⟩ := r
  obtain ⟨s,b⟩ := s
  change r = s at hrt
  subst s
  exact congrArg _ (Subtype.ext hs)
public def refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    apply p.proj.bijective_cfg
    intro V _ G f hv hm
    have hs := p.well.size ⟨_,hv⟩
    change (Multiset.tab f).card ≤ _ at hs
    rw [Multiset.card_tab] at hs
    obtain ⟨t,⟨ha,ht⟩,hu⟩ := p.unique_lift (p.profile ∘ f) (hv.sound rfl hm).2 hs
    refine ⟨(fun v => ⟨t v, f v, ha v⟩), ⟨(fun _ => rfl),
      p.deck.toDeck.match_full.mpr ⟨ht, (SameMatches.match_iff p.same).mp hm⟩⟩, ?_⟩
    rintro g ⟨hf,hg⟩
    have : (fun v => (g v).1) = t := hu _ ⟨
      (fun v => by rw [comp_apply, ← hf]; exact (g v).2.2),
      (p.deck.toDeck.match_full.mp hg).1⟩
    exact funext fun v => p.full_ext (congrFun this v) (hf v)
theorem deck_heat (r : p.deck.R) : p.deck.heat r ≤ K :=
  Nat.le_of_lt_succ (p.data r).2.2.1.isLt
theorem states (r : p.deck.R) :
    Nat.card (p.deck.rule r).state ≤ 2^((p.deck.heat r + 1)*w) := by
  refine le_trans ?_ (p.well.records _)
  exact Nat.card_le_card_of_injective (fun s => ⟨s.1, (p.proj.heat ⟨r,s⟩).le⟩)
    (fun _ _ h => by
      have e := congrArg Subtype.val h
      exact Subtype.ext e)
theorem footprint {e : ℕ} (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e) :
    (Nat.card p.deck.R + 2)^K ≤ overhead K e n Z (Nat.card D) := by
  let maxLabel :=
    (n+1) * (2 * ((K+1) * (2*Z+1)^Nat.card D)) *
      ((n+n+2)^1000 * (n+2)^e)
  have c : Nat.card (Finset.Icc (-(Z:ℤ)) (Z:ℤ)) = 2*Z+1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    omega
  have lab : Nat.card p.Label ≤ maxLabel := by
    unfold Label Profile maxLabel
    simp only [Nat.card_prod, show Nat.card (Option (Fin b)) = b+1 by simp,
      Nat.card_fin, Nat.card_fun, c,
      show Nat.card Bool = 2 by simp]
    gcongr
    exact p.cert.card.trans (by gcongr)
  change _ ≤ (maxLabel * (maxLabel * 4)^4 + 2)^K
  have r : Nat.card p.deck.R ≤ Nat.card (Env p.Label) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Env.card] at r
  gcongr
  exact r.trans (by gcongr)
theorem ready {e : ℕ} (hb : b ≤ n) (hsep : Nat.card p.sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) : Ready p.deck w Z n where
  size := by
    rintro x ⟨m,hv⟩
    obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨G,hm⟩ := hv.exists_match rfl
    change (Multiset.tab f).card ≤ _
    rw [Multiset.card_tab]
    exact (p.sound (hv.nonempty rfl) hm hv.roots.le).2.2.2
  heat := p.deck_heat
  charge r d := abs_le.mpr (Finset.mem_Icc.mp ((p.data r).2.2.2 d).2)
  vocabulary := (p.footprint hb hsep).trans hc
  states := p.states
  small r := {
    card := (p.states r).trans (by
      have := p.deck_heat r
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) (by omega)))
    fst s i := (le_max_left ..).trans_lt (p.max_send s.1 i)
    snd s i := (le_max_right ..).trans_lt (p.max_send s.1 i)
    wt := p.deck.cheap r
  }
  clean r h := {
    card := (p.states r).trans (by
      rw [h]; exact Nat.pow_le_pow_right (by decide) (by omega))
    fst s i := (le_max_left ..).trans_lt (p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i)
    snd s i := (le_max_right ..).trans_lt (p.max_clean s.1 ((p.proj.heat ⟨r,s⟩).trans h) i)
    wt := p.deck.cheap r
  }
end Reset
end
theorem reset [Finite D] [HasPanelCert] {U : Kit b D} (h : Well U K w Z n)
    (hw : 4 ≤ w) (hb : b ≤ n) {e : ℕ} (sep : SepScheme n rate K)
    (hsep : Nat.card sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) :
    ∃ L : CutDeck b D rate K, Nonempty (L.full.Refines U) ∧ Ready L w Z n := by
  have : NeZero b := ⟨U.pos.ne'⟩
  obtain ⟨cert⟩ := HasPanelCert.scheme n b
  obtain ⟨send,hs,h₁,h₂⟩ := Socket.recode U.sock (fun r => U.heat r ≤ 0)
  let p : Reset U rate K w Z n := {
    well := h
    cert := cert
    sep := sep
    send := send
    same := hs
    max_send := by
      intro r i
      refine (h₁ r i).trans_le ((Nat.mul_le_mul_right _ h.card).trans ?_)
      rw [show 16 = 2^4 by decide, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [two_mul, mul_add]
      have : w ≤ (K+1)*w := Nat.le_mul_of_pos_left _ (by omega)
      omega
    max_clean := by
      intro r hr i
      refine (h₂ r hr.le i).trans_le ((Nat.mul_le_mul_right _ (h.records 0)).trans ?_)
      rw [show 8 = 2^3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  }
  exact ⟨p.deck, ⟨p.refines⟩, p.ready hb hsep hc⟩
theorem card_semidirect {X : Type} [Finite X] {Y : X → Type} [∀ i, Finite (Y i)]
    {m n : ℕ} (hm : Nat.card X ≤ m) (hn : ∀ i, Nat.card (Y i) ≤ n) :
    Nat.card (Sigma Y) ≤ m * n := by
  let := Fintype.ofFinite X
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _i : X, n := Finset.sum_le_sum fun i _ => hn i
    _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right n hm
namespace Init
variable (S : Slab b)
public def socket (v : S.V) (i : Port) : Socket (Dart S.V) :=
  ((v,i), S.G.flip (v,i))
theorem socket_match : S.G.Match (onPorts (socket S) id) := by
  intro d
  simp [socket, onPorts]
theorem socket_inj : Injective (onPorts (socket S) id) :=
  fun _ _ h => congrArg Prod.fst h
theorem uniform [DecidableEq S.V] {m : Multiset S.V}
    (hm : Bal (socket S) m) (v w : S.V) :
    m.count v = m.count w := by
  have h1 {x : S.V} {i : Port} (y j) (e : socket S y j = socket S x i) :
      y = x ∧ j = i :=
    Prod.mk.inj (congrArg Prod.fst e)
  exact (S.panel.preconn v w).const (m.count ·)
    (fun d => hm.count_eq h1 h1 (socket_match S d))
theorem canonical (r : Fin b) {m : Multiset S.V} (hne : m ≠ 0)
    (hm : Bal (socket S) m) (hr : (m.map S.terminal).count (some r) ≤ 1) :
    m = Multiset.tab id := by
  classical
  obtain ⟨w,hw⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨v,hv,_⟩ := S.panel.each r
  have hup : m.count v ≤ 1 := by
    rw [Multiset.count_map] at hr
    have h := le_trans (Multiset.count_le_card v _) hr
    simpa [Multiset.count_filter, hv] using h
  rw [Multiset.ext]
  intro u
  have : m.count u = 1 := le_antisymm
    (le_trans (uniform S hm u v).le hup)
    (le_trans (Multiset.count_pos.mpr hw) (uniform S hm w u).le)
  rw [this, Multiset.count_tab]
  simp
public abbrev R := (v : S.V) × (S.rule v).state
public def sock (r : R S) (i : Port) :=
  Socket.pair (socket S r.1 i) ((S.rule r.1).msg r.2 i)
variable {V : Type}
theorem canonical_of [Finite V] (hne : Nonempty V) (r : Fin b)
    {G : Map V} {f : V → R S}
    (hm : G.Match (onPorts (sock S) f))
    (hr : ((Multiset.tab f).map (fun r => S.terminal r.1)).count (some r) ≤ 1) :
    (Multiset.tab f).map Sigma.fst = Multiset.tab id := by
  rw [Multiset.map_tab]
  apply canonical S r
  · rw [Ne, ← Multiset.card_eq_zero, Multiset.card_tab]
    exact Nat.card_pos.ne'
  · exact bal_tab.mpr ⟨G, fun d => (Socket.pair_swap.mp (hm d)).1⟩
  · simpa using hr
variable (hb : 0 < b) {n u : ℕ} (hs : S.Small n u)
public def kit : Kit b Unit where
  R := R S
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  K := Dart S.V × ℕ
  sock := sock S
  pos := hb
  sound := by
    intro V _ hne G f hm hr
    have h := canonical_of S hne ⟨0,hb⟩ hm hr
    rw [Multiset.map_tab] at h
    have pm : G.Match (onPorts (socket S) fun v => (f v).1) :=
      fun d => (Socket.pair_swap.mp (hm d)).1
    obtain ⟨hi,hp⟩ := (socket_match S).transfer pm h.symm (terminal := S.terminal)
      (socket_inj S) S.panel
    refine ⟨fun _ _ e => hi ?_,hp⟩
    exact congrArg (fun p : Socket (Dart S.V × ℕ) => (p.1.1,p.2.1)) e
  charge _ := 0
  heat _ := 0
  wt r := (S.rule r.1).wt r.2
  cheap r := (hs.small r.1).wt r.2
theorem rows_map {x : Fin b → Bool} (c : (kit S hb hs).Cfg x) :
    c.rows.map Sigma.fst = Multiset.tab id := by
  obtain ⟨m,hv⟩ := c
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := hv.exists_match rfl
  exact canonical_of S (hv.nonempty rfl) ⟨0,hb⟩ hm hv.roots.le
public abbrev Assignment := (v : S.V) → (S.rule v).state
public abbrev tile (a : Assignment S) (v : S.V) : R S := ⟨v,a v⟩
public def Good (x : Fin b → Bool) (a : Assignment S) : Prop :=
  S.G.Match (LocalRule.messages S.rule a) ∧
    ∀ v i, S.terminal v = some i → S.bit v (a v) = x i
theorem good_iff (x : Fin b → Bool) (a : Assignment S) :
    Good S x a ↔ (kit S hb hs).Valid x (Multiset.tab (tile S a)) := by
  constructor
  · rintro ⟨hm,hx⟩
    refine ⟨bal_tab.mpr ⟨S.G,fun d => Socket.pair_swap.mpr ⟨socket_match S d,hm d⟩⟩,
      ?_, Knit.exposes_tab.mpr hx⟩
    exact Knit.roots_eq_of_panel (G := S.G) S.panel
  · intro hv
    obtain ⟨G,hm⟩ := hv.exists_match rfl
    have pm : G.Match (onPorts (socket S) id) :=
      fun d => (Socket.pair_swap.mp (hm d)).1
    obtain rfl := pm.unique (socket_match S) (socket_inj S)
    exact ⟨fun d => (Socket.pair_swap.mp (hm d)).2, Knit.exposes_tab.mp hv.exposes⟩
private theorem tile_exists {m : Multiset (R S)}
    (he : m.map Sigma.fst = Multiset.tab id) :
    ∃ a, Multiset.tab (tile S a) = m := by
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq he
  have h (v : S.V) : ∃ s, (⟨v,s⟩ : R S) = g v :=
    (show ∀ (r : R S), r.1 = v → ∃ s, (⟨v,s⟩ : R S) = r from
      by rintro ⟨_,s⟩ rfl; exact ⟨s,rfl⟩) _ (hg v)
  choose a ha using h
  exact ⟨a,congrArg _ (funext ha)⟩
theorem value (x : Fin b → Bool) :
    S.value x = ∑ c : (kit S hb hs).Cfg x, (kit S hb hs).weight c.rows := by
  classical
  let := Fintype.ofFinite S.V
  let := Fintype.ofFinite (Assignment S)
  rw [Slab.value, finsum_eq_sum_of_fintype]
  trans ∑ a : Assignment S,
      if Good S x a then ∏ᶠ v, (S.rule v).wt (a v) else 0
  · exact Finset.sum_congr rfl fun a _ => by congr!
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Good S x) _ (by simp)]
  let f (a : {a // Good S x a}) : (kit S hb hs).Cfg x :=
    ⟨_, (good_iff S hb hs ..).mp a.2⟩
  have hf : Bijective f := by
    constructor
    · intro a c h
      have he : tile S a = tile S c :=
        Multiset.tab_ext injective_id (p := Sigma.fst)
          (fun _ => rfl) (fun _ => rfl) (congrArg Knit.Cfg.rows h)
      exact Subtype.ext (funext fun v => eq_of_heq (Sigma.mk.inj (congrFun he v)).2)
    · intro c
      obtain ⟨a,ha⟩ := tile_exists S (rows_map S hb hs c)
      exact ⟨⟨a,(good_iff S hb hs ..).mpr (ha.symm ▸ c.valid)⟩, Knit.Cfg.ext _ ha⟩
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ fun a => ?_
  change _ = (kit S hb hs).weight (Multiset.tab _)
  erw [Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl
theorem size {x : Fin b → Bool} (c : (kit S hb hs).Cfg x) :
    c.rows.card ≤ n := by
  erw [← Multiset.card_map Sigma.fst, rows_map S hb hs, Multiset.card_tab]
  exact hs.size
theorem mass {x : Fin b → Bool} (q : ℕ) (c : (kit S hb hs).Cfg x) :
    (kit S hb hs).mass q c.rows ≤ n := by
  refine le_trans ?_ (size S hb hs c)
  simp [Knit.mass, kit]
theorem well (h : n * 2^u ≤ 2^w) : Well (kit S hb hs) K w Z n where
  size := size S hb hs
  heat _ := Nat.zero_le _
  charge _ _ := by change |(0 : ℤ)| ≤ _; simp
  records t := by
    calc
      _ ≤ Nat.card (kit S hb hs).R :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
      _ ≤ n * 2^u := card_semidirect hs.size (fun v => (hs.small v).card)
      _ ≤ 2^w := h
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
theorem cost (m : Multiset (kit S hb hs).R) : (kit S hb hs).cost m = 0 := by
  change Multiset (R S) at m
  simp only [Knit.cost, kit]
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m ih => rw [Multiset.map_cons, Multiset.sum_cons, zero_add, ih]
public def gate : CostGate Unit := ⟨fun _ => 1, fun _ => 0, ()⟩
end Init
variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
public def volume {L : ∀ i, Knit (b i) D} (q : ℕ) (c : ∀ i, (L i).Cfg (x i)) : ℕ :=
  ∑ i, (L i).mass q (c i).rows
public def bill {L : ∀ i, Knit (b i) D} (c : ∀ i, (L i).Cfg (x i)) : D → ℤ :=
  ∑ i, (L i).cost (c i).rows
theorem size_le_volume {L : ∀ i, Knit (b i) D} {q : ℕ} (hq : 0 < q)
    (c : ∀ i, (L i).Cfg (x i)) :
    ∑ i, (c i).rows.card ≤ volume q c :=
  Finset.sum_le_sum fun _ _ => Knit.card_le_mass _ hq _
section
variable {U L : ∀ i, Knit (b i) D} (p : ∀ i, (U i).Proj (L i))
theorem volume_proj (q : ℕ) (u : ∀ i, (U i).Cfg (x i)) :
    volume q (fun i => (p i).cfg (u i)) = volume q u := by simp [volume]
theorem bill_proj (u : ∀ i, (U i).Cfg (x i)) :
    bill (fun i => (p i).cfg (u i)) = bill u := by simp [bill]
end
public def Budgeted (U : ∀ i, Kit (b i) D) (G : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ)
    (q N : ℕ) (P : ℤ → Prop) : Prop :=
  ∀ c : ∀ i, (U i).Cfg (x i), G.Accept j (bill c) →
    volume q c ≤ N ∧ P (G.exponent j (bill c))
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}
theorem Budgeted.of_proj {U L : ∀ i, Kit (b i) D}
    (h : Budgeted L G x j q N P)
    (p : ∀ i, (U i).toKnit.Proj (L i).toKnit) :
    Budgeted U G x j q N P := by
  intro u
  rw [← volume_proj p, ← bill_proj p]
  exact h _
theorem Budgeted.on_deck {L : ∀ i, Deck (b i) D}
    (h : Budgeted (fun i => (L i).full) G x j q N P) (c : ∀ i, (L i).Cfg (x i))
    (hc : G.Accept j (bill c))
    (hw : ∏ i, (L i).weight (c i) ≠ 0) :
    volume q c ≤ N := by
  rw [Finset.prod_ne_zero_iff] at hw
  choose u hu using fun i => (L i).lift_weight (hw i (Finset.mem_univ _))
  obtain rfl := funext hu
  rw [bill_proj] at hc
  rw [volume_proj]
  exact (h u hc).1
theorem card_le_terms (hb : ∀ i, 0 < b i) : Fintype.card I ≤ ∑ i, b i := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => show 1 ≤ b i from hb i)
namespace Init
variable {u : ℕ} (S : ∀ i, Slab (b i)) (hb : ∀ i, 0 < b i)
    (hs : ∀ i, (S i).Small n u)
theorem bundle (hj : j ≤ 0) :
    bundleValue (fun i => kit (S i) (hb i) (hs i)) gate x j =
      cash j * ((∏ i, (S i).value (x i) : ℤ) : ℝ) := by
  classical
  have ha : gate.Accept j 0 := fun _ => by simpa [gate] using hj
  simp only [bundleValue, cost, Finset.sum_const_zero, ha, ↓reduceIte]
  simp_rw [fun i => value (S i) (hb i) (hs i)]
  rw [Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
  simp [CostGate.exponent]
theorem budgeted (h : (∑ i, b i) * n ≤ N) (hP : ∀ e, P e) :
    Budgeted (fun i => kit (S i) (hb i) (hs i)) gate x j q N P := by
  intro c _
  refine ⟨le_trans ?_ h,hP _⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (mass _ _ _ q (c i)).trans (Nat.le_mul_of_pos_left _ (hb i))
end Init
theorem Ready.count {L : ∀ i, CutDeck (b i) D rate K}
    (h : ∀ i, Ready (L i) w Z n)
    (hq : 0 < q) (hK : 0 < K) (hw : 0 < w) (hN : (∑ i, b i) ≤ N)
    (A : Finset (∀ i, (L i).Cfg (x i))) (hA : ∀ c ∈ A, volume q c ≤ N) :
    A.card ≤ 2^(2*w*N) := by
  have hc (i) : Nat.card (L i).R ≤ 2^w - 2 := by
    exact Nat.le_sub_of_add_le ((Nat.le_self_pow hK.ne' _).trans (h i).vocabulary)
  have count := card_soups hc
    (f := fun c : A => fun i => (c.1 i).rows)
    (fun _ _ e => Subtype.ext (funext fun i => Knit.Cfg.ext _ (congrFun e i)))
    (fun c => (size_le_volume hq c.1).trans (hA _ c.2))
  have hI := (card_le_terms fun i => (L i).pos).trans hN
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.sub_add_cancel (Nat.le_self_pow hw.ne' _), ← pow_mul] at count
  refine count.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_comm 2 w, mul_assoc, two_mul]
  gcongr
theorem Well.tiny_trim {b : ℕ} {U : Kit b D} (h : Well U K w Z n)
    {width height : ℕ} (hr : (K+1)*w + 3 ≤ width) (hz : Z ≤ 2^height) :
    Tiny U.trim width height where
  records := h.card.trans (Nat.pow_le_pow_right (by decide) (by omega))
  finiteKey := inferInstance
  alphabet := by
    calc
      _ ≤ Nat.card U.R * 8 := U.card_trim_key
      _ ≤ 2^((K+1)*w + 3) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h.card
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hr
  charge r d := (h.charge r d).trans (by exact_mod_cast hz)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBRows ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
variable {flavor : Flavor} [Working flavor]
open Classical
variable {s : Scale}
public def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩
namespace Starter
variable (A : Starter s)
public abbrev Worker := A.Key × Index s
public def worker (j : A.Job) : A.Worker := (j.key, j.index)
public def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)
end Starter
namespace Stage
variable {A : Starter s} (E : Stage A)
public abbrev Tile := Σ n, (E.kit n).R
public abbrev Color := Σ n, (E.kit n).K
public def tileBit (t : E.Tile) := (E.kit t.1).bit t.2
public def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm
public def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst
public def position (t : E.Tile) := (E.label t).map Prod.snd
theorem slot_position (t : E.Tile) (i : Slots t.1) (b : Fin (tape s)) :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some ((E.kit t.1).terminal t.2)
  · simp [slot, position, label, ht]
  · obtain ⟨⟨_, _⟩, rfl⟩ := (terminal _).surjective a
    simp [slot, position, label, ht]
public def Anchor (t : E.Tile) := E.position t = some (first s)
public abbrev Raw := (A.Key × E.Tile) × A.Packet
public def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank
public abbrev Row := {r // E.Allowed r}
public def key (r : E.Row) := r.val.1.1
public def tile (r : E.Row) := r.val.1.2
public def packet (r : E.Row) := r.val.2
public def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)
public def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => if_neg h⟩
public def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)
theorem emit_tagged (j : A.Job) (v : E.State j) :
    ∀ r ∈ E.emit j v, E.tag r = A.worker j := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl
theorem emit_ne (j : A.Job) (v : E.State j) : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this
private theorem tile_inj (n : Index s) :
    Function.Injective (fun r => (⟨n, r⟩:E.Tile)) := by
  intro x y h; cases h; rfl
theorem faithful : Jobs.Faithful A.worker E.tag E.emit where
  tagged := E.emit_tagged
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (E.emit_ne i v)
    have hj : r ∈ E.emit j w := e ▸ hr
    have he := (E.emit_tagged i v r hr).symm.trans (E.emit_tagged j w r hj)
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    have hrows : v.rows = w.rows := Multiset.map_injective (E.tile_inj n) hm
    have hn : v.rows ≠ 0 := by
      intro h
      have := E.emit_ne _ v
      simp [emit, h] at this
    have hb : A.bits ⟨k, n, f⟩ = A.bits ⟨k, n, g⟩ :=
      (Knit.existsUnique_valid v.valid.bal v.valid.roots.le hn).unique v.valid (by
        rw [hrows]; exact w.valid)
    exact congrArg _ (A.bits_inj n hb).2
  inj j v w e := by
    exact Knit.Cfg.ext _ (Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index (congrArg E.tile he)) e)
variable {n : Index s}
private theorem each {x : Terminals n → Bool} {V : Type} [Finite V]
    (f : V → (E.kit n).R)
    (h : (E.kit n).Valid x (Multiset.tab f)) (i : Slots n) (b : Fin (tape s)) :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _
theorem position_sum {x : Terminals n → Bool} {m : Multiset (E.kit n).R}
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    (b : Fin (tape s)) (q : Slots n → Bool → M) :
    (m.map fun r =>
      if E.position ⟨n, r⟩ = some b then
        q (E.slot ⟨n, r⟩) ((E.kit n).bit r) else 0).sum =
      ∑ i, q i (x (terminal n (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab]
  calc
    _ = ∑ a, ∑ i : Slots n, if E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b then
          q i ((E.kit n).bit (f a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single_of_mem (E.slot ⟨n, f a⟩) (Finset.mem_univ _)]
        · simp
        · exact fun i _ hi => if_neg fun e => hi e.1.symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨a, ha, hu⟩ := E.each f h i b
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), if_pos ha]
        · rw [Knit.exposes_tab.mp h.exposes a _ ((E.slot_position ..).mp ha)]
        · exact fun c _ hc => if_neg fun e => hc (hu c e)
theorem anchor_sum (j : A.Job) (v : E.State j)
    {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  refine Eq.trans ?_ (E.position_sum v.valid (first s) (fun i _ => g (j.packets i)))
  change ((v.rows.map (E.decorate j)).map _).sum = _
  rw [Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply, packet, tile, decorate, Anchor]
  split <;> simp_all
public abbrev Query (s : Scale) := Fin (tape s) × Bool
public abbrev Token (s : Scale) := Index s × Query s
public def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt
public def address (t : E.Tile) := addressEmb _ (E.slot t)
public def vote (z a : Bool) : ℤ := if z = a then 1 else 0
public def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)
public def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0
private theorem token_jobs (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m)
    (k : Index s) (b : Fin (tape s)) (z : Bool) :
    Jobs.total (fun r => E.token r (k, b, z)) (m.map (E.decorate j)) =
    ∑ i : Slots j.index, if k = addressEmb _ i then
      vote z (x (terminal _ (i, b))) -
      vote z (A.bits j (terminal _ (i, b))) else 0 := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  have ho := E.position_sum h b fun i z' => if k = addressEmb _ i then vote z z' else 0
  have he := E.position_sum h (first s) fun i _ =>
    if k = addressEmb _ i then vote z (A.bits j (terminal _ (i, b))) else 0
  simp only [Multiset.map_tab, Multiset.sum_tab] at ho he
  refine Eq.trans ?_ ((congrArg₂ (· - ·) ho he).trans ?_)
  · rw [← Finset.sum_sub_distrib]
    change (Multiset.map (fun r => E.token r (k, b, z)) (Multiset.map (E.decorate j) (Multiset.tab f))).sum = _
    simp only [Multiset.map_tab, Multiset.sum_tab]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [token, ballot, decorate, packet, tile, key, tileBit, Anchor, A.bits_terminal]
    simp only [address]
    by_cases ha : k = addressEmb j.index (E.slot ⟨j.index, f a⟩)
    · by_cases hh : E.position ⟨j.index, f a⟩ = some (first s) <;> simp [ha, hh]; rfl
    · simp [ha]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
public def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0
theorem tokens_iff (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) :
    E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  constructor
  · intro hpass
    funext t
    obtain ⟨⟨i, b⟩, rfl⟩ := (terminal _).surjective t
    have := hpass (addressEmb _ i, b, x (terminal _ (i, b)))
    rw [E.token_jobs j h] at this
    simp only [EmbeddingLike.apply_eq_iff_eq] at this
    by_contra hn
    simp [vote, hn] at this
  · intro e
    rintro ⟨k, b, z⟩
    rw [E.token_jobs j h, e]
    simp
public def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)
public def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)
public def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0
theorem root_nonneg (t : E.Tile) : 0 ≤ E.root t := by
  unfold root; split <;> decide
public abbrev roots := Jobs.total (fun r => E.root (E.tile r))
public abbrev Balanced := Bal (E.socket ∘ E.tile)
variable {V : Type} [Fintype V]
theorem bal_iff (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, Bal, Bal, sockets_tab, sockets_tab,
      ← inBal_map (s := Multiset.tab (onPorts (E.kit n).sock f)) (E.tint n) (fun _ => rfl) ?_,
      Multiset.map_tab]
  · unfold onPorts
    simp only [Function.comp_apply, he]
    rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl
theorem roots_eq (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp only [he]
  simp only [root, ← Finset.sum_filter]
  simp
theorem balanced_emit (j : A.Job) (v : E.State j) : E.Balanced (E.emit j v) := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  exact (E.bal_iff _ f (fun _ => rfl)).mpr h.bal
theorem roots_emit (j : A.Job) (v : E.State j) : E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  rw [E.roots_eq _ f (fun _ => rfl), h.roots, Int.ofNat_one]
public abbrev Local := Socket E.Color ⊕ Token s
public def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)
public def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0
theorem good_iff (m : Multiset E.Row) : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  simp only [Good, Sum.forall, check, Sum.elim_inl, Sum.elim_inr, TokensPass, Jobs.total,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]
  refine and_congr_right fun _ => forall_congr' fun q => ?_
  change (∑ i, E.token (g i) q) ≤ 0 ↔ (Multiset.map (fun r => E.token r q) (Multiset.tab g)).sum ≤ 0
  simp only [Multiset.map_tab, Multiset.sum_tab]
theorem good_emit (j : A.Job) (v : E.State j) : E.Good (E.emit j v) :=
  (E.good_iff _).mpr ⟨E.balanced_emit _ _, (E.tokens_iff j v.valid).mpr rfl⟩
theorem decode (w : A.Worker) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag (a) := hp (g a) (Multiset.mem_tab.mpr ⟨a, rfl⟩)
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = ⟨n, r⟩ from by
    intro a
    have he : (E.tile (g a)).1 = n := congrArg Prod.snd (htag a)
    subst n; exact ⟨_, rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩
end Stage
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchPolygon ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing
public abbrev Slice := ℕ → Bool
public structure Space where
  el : Type
  [finite : Fintype el]
  mix : Slice → el → el → el
  mix_mix S x y : mix S (mix S x y) (mix S y x) = x
public noncomputable instance _inst_e838_finite_1 : (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space) → Fintype.{0} self.el := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Space.finite
public def Space.prod (X Y : Space) : Space where
  el := X.el × Y.el
  mix S x y := (X.mix S x.1 y.1, Y.mix S x.2 y.2)
  mix_mix _ _ _ := by simp [Space.mix_mix]
public def Space.atom (α : Type) [Fintype α] (i : ℕ) : Space where
  el := α
  mix S x y := if S i then x else y
  mix_mix _ _ _ := by split <;> rfl
public def Space.family {V : Type} (pos : V → ℕ) (α : V → Type) [Fintype (∀ v, α v)] : Space where
  el := ∀ v, α v
  mix S x y v := if S (pos v) then x v else y v
  mix_mix _ _ _ := by funext; beta_reduce; split <;> rfl
variable {X Y : Space} {α β : Type}
public def Preserves (p : X.el → Y.el) : Prop :=
  ∀ S x y, p (X.mix S x y) = Y.mix S (p x) (p y)
public def Local (i : ℕ) (f : X.el → α) : Prop :=
  ∀ S x y, f (X.mix S x y) = if S i then f x else f y
public def SeparableAt (S : Slice) (g : X.el → ℤ) : Prop :=
  ∀ x y, g (X.mix S x y) * g (X.mix S y x) = g x * g y
public def Separable (g : X.el → ℤ) : Prop := ∀ S, SeparableAt S g
lemma Local.post {i : ℕ} {f : X.el → α} (hf : Local i f) (p : α → β) :
    Local i (fun x => p (f x)) := fun S x y => by beta_reduce; rw [hf]; split <;> rfl
lemma Local.pull {i : ℕ} {f : Y.el → α} (hf : Local i f)
    {p : X.el → Y.el} (hp : Preserves p) :
    Local i (fun x => f (p x)) := fun S x y => by beta_reduce; rw [hp, hf]
lemma Local.pair {i : ℕ} {f : X.el → α} {g : X.el → β}
    (hf : Local i f) (hg : Local i g) :
    Local i (fun x => (f x, g x)) := fun S x y => by beta_reduce; rw [hf,hg]; split <;> rfl
lemma Local.separable {i : ℕ} {g : X.el → ℤ} (h : Local i g) : Separable g :=
  fun S x y => by rw [h,h]; split; exact rfl; exact mul_comm ..
lemma Separable.mul {g t : X.el → ℤ} (h : Separable g) (k : Separable t) :
    Separable (fun x => g x * t x) :=
  fun S x y => by rw [mul_mul_mul_comm,h,k,mul_mul_mul_comm]
lemma Separable.pull {g : Y.el → ℤ} (hg : Separable g)
    {p : X.el → Y.el} (hp : Preserves p) :
    Separable (fun x => g (p x)) := fun S x y => by beta_reduce; rw [hp,hp,hg]
public structure Edge (N : ℕ) where
  src : ℕ
  tgt : ℕ
  le : src ≤ tgt
  lt : tgt < N
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge.ext_iff {N : ℕ} {e f : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Edge N} : Eq.{1} e f ↔ Eq.{1} e.src f.src ∧ Eq.{1} e.tgt f.tgt := by cases e; cases f; simp
variable {N : ℕ}
public def Edge.code (e : Edge N) : Fin N × Fin N :=
  (⟨_, e.le.trans_lt e.lt⟩, ⟨_,e.lt⟩)
theorem Edge.inj : Function.Injective (@Edge.code N) := by
  intro e f h
  simpa [Edge.code, Edge.ext_iff] using h
public instance : Fintype (Edge N) := Fintype.ofInjective _ Edge.inj
theorem card_edge : Fintype.card (Edge N) ≤ N*N := by
  simpa using Fintype.card_le_of_injective _ (@Edge.inj N)
public def Edge.cuts (S : Slice) (e : Edge N) : Bool := S e.src != S e.tgt
public structure Strand (X : Space) (e : Edge N) where
  d : ℕ
  a : X.el → Label d
  b : X.el → Label d
  la : Local e.src a
  lb : Local e.tgt b
variable {e : Edge N}
public def Strand.Ok (s : Strand X e) (x : X.el) : Prop := s.a x = s.b x
public def pack (a b : ℕ) : Label a × Label b ≃ Label (a+b) :=
  Fintype.equivOfCardEq (by simp [Label,pow_add])
lemma Strand.combine (s t : Strand X e) :
    ∃ u : Strand X e, u.d = s.d + t.d ∧ ∀ x, u.Ok x ↔ s.Ok x ∧ t.Ok x :=
  ⟨⟨_, _, _, (s.la.pair t.la).post (pack ..), (s.lb.pair t.lb).post (pack ..)⟩,
   rfl, fun x => by simp [Ok]⟩
lemma Strand.split (s : Strand X e) {k : ℕ} (hk : k ≤ s.d) :
    ∃ (a b : X.el → Label k) (t : Strand X e),
      Local e.src a ∧ Local e.tgt b ∧ s.d = t.d + k ∧
      ∀ x, s.Ok x ↔ t.Ok x ∧ a x = b x := by
  let f : Label s.d ≃ Label (s.d - k) × Label k :=
    Fintype.equivOfCardEq (by simp [Label, ← pow_add, hk])
  refine ⟨_, _, ⟨_, _, _, s.la.post (fun i => (f i).1), s.lb.post (fun i => (f i).1)⟩,
    s.la.post (fun i => (f i).2), s.lb.post (fun i => (f i).2),
    (Nat.sub_add_cancel hk).symm, fun x => ?_⟩
  exact f.injective.eq_iff.symm.trans Prod.ext_iff
public structure Web (N : ℕ) (X : Space) where
  strand : (e : Edge N) → Strand X e
namespace Web
variable (W : Web N X)
public def d (e : Edge N) := (W.strand e).d
public def Ok (x : X.el) : Prop := ∀ e, (W.strand e).Ok x
public def cost (f : Edge N → ℕ) : ℕ := ∑ e, W.d e * f e
public def pull {p : Y.el → X.el} (hp : Preserves p) : Web N Y :=
  ⟨fun e => ⟨_, _, _, (W.strand e).la.pull hp, (W.strand e).lb.pull hp⟩⟩
theorem ok_pull {p : Y.el → X.el} (hp : Preserves p) (y) :
    (W.pull hp).Ok y ↔ W.Ok (p y) := Iff.rfl
theorem cost_pull {p : Y.el → X.el} (hp : Preserves p) (f) :
    (W.pull hp).cost f = W.cost f := rfl
theorem zero : ∃ W : Web N X, (∀ x, W.Ok x) ∧ ∀ f, W.cost f = 0 := by
  let W : Web N X := ⟨fun _ =>
    ⟨0, fun _ => default, fun _ => default, fun _ _ _ => (ite_self ..).symm, fun _ _ _ => (ite_self ..).symm⟩⟩
  exact ⟨W, fun _ _ => rfl, fun _ => by simp [W,cost,d]⟩
private theorem change_strand (t : Strand X e) :
    ∃ V : Web N X, V.strand e = t ∧ ∀ p, p ≠ e → V.strand p = W.strand p := by
  classical
  exact ⟨⟨Function.update W.strand e t⟩, Function.update_self e t W.strand, fun _ hp => Function.update_of_ne hp ..⟩
private theorem change_effect {V : Web N X}
    (rest : ∀ p, p ≠ e → V.strand p = W.strand p)
    {k : ℕ} (hd : (V.strand e).d = (W.strand e).d + k)
    {P : X.el → Prop}
    (hok : ∀ x, (V.strand e).Ok x ↔ (W.strand e).Ok x ∧ P x) :
    (∀ x, V.Ok x ↔ W.Ok x ∧ P x) ∧ (∀ f, V.cost f = W.cost f + k * f e) := by
  classical
  constructor
  · intro x
    constructor
    · intro h
      have z := (hok x).mp (h e)
      refine ⟨fun p => ?_, z.2⟩
      by_cases hp : p = e
      · subst p; exact z.1
      · rw [← rest p hp]; exact h p
    · rintro ⟨h,hx⟩ p
      by_cases hp : p = e
      · subst p; exact (hok x).mpr ⟨h e,hx⟩
      · rw [rest p hp]; exact h p
  · intro f
    have eq (p) : V.d p = W.d p + if p = e then k else 0 := by
      unfold d
      by_cases hp : p = e
      · subst p; simpa
      · simp [rest p hp,hp]
    simp [cost, eq, add_mul, Finset.sum_add_distrib]
theorem add (t : Strand X e) :
    ∃ V : Web N X, (∀ x, V.Ok x ↔ W.Ok x ∧ t.Ok x) ∧
      (∀ f, V.cost f = W.cost f + t.d * f e) := by
  obtain ⟨u,hd,hok⟩ := (W.strand e).combine t
  obtain ⟨V,rfl,rest⟩ := W.change_strand u
  exact ⟨V, W.change_effect rest hd hok⟩
theorem split {k : ℕ} (hd : k ≤ W.d e) :
    ∃ (a b : X.el → Label k) (V : Web N X),
      Local e.src a ∧ Local e.tgt b ∧
      (∀ p, p ≠ e → V.d p = W.d p) ∧
      (∀ x, W.Ok x ↔ V.Ok x ∧ a x = b x) ∧
      (∀ f, W.cost f = V.cost f + k * f e) := by
  obtain ⟨a,b,t,ha,hb,h,hok⟩ := (W.strand e).split hd
  obtain ⟨V,rfl,rest⟩ := W.change_strand t
  exact ⟨a,b,V,ha,hb,fun p hp => congrArg Strand.d (rest p hp),
    V.change_effect (fun p hp => (rest p hp).symm) h hok⟩
public abbrev Tag (S : Slice) :=
  (p : {e : Edge N // e.cuts S}) → Label (W.d p)
variable (S : Slice)
open Classical in
theorem card_tag :
    Fintype.card (W.Tag S) =
    2 ^ ∑ e, (if Edge.cuts S e then W.d e else 0) := by
  rw [Fintype.card_pi]
  simp only [Label, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun e he => if_neg (fun h => he ⟨⟨_,h⟩,rfl⟩)) (fun e => (if_pos e.property).symm)
public def tag (x : X.el) : W.Tag S :=
  fun p => (W.strand p).a x
variable {S}
theorem rect {t : W.Tag S} {x y}
    (hx : W.Ok x ∧ W.tag S x = t) (hy : W.Ok y ∧ W.tag S y = t) :
    W.Ok (X.mix S x y) ∧ W.tag S (X.mix S x y) = t := by
  constructor
  · intro e
    unfold Strand.Ok
    rw [(W.strand e).la, (W.strand e).lb, ← hx.1 e, ← hy.1 e]
    by_cases h : S e.src = S e.tgt
    · rw [h]
    · have ht : e.cuts S := by simpa [Edge.cuts]
      have eq : (W.strand e).a x = (W.strand e).a y :=
        congrFun (hx.2.trans hy.2.symm) ⟨e,ht⟩
      simp [eq]
  · funext p
    rw [tag, (W.strand p).la]
    split
    · exact congrFun hx.2 p
    · exact congrFun hy.2 p
public def Fat (k a b : ℕ) : Prop :=
  ∃ e, e.src = a ∧ e.tgt = b ∧ k ≤ W.d e
end Web
public def inc (i : ℕ) (e : Edge N) : ℕ :=
  (if i = e.src then 1 else 0) + (if i = e.tgt then 1 else 0)
public def band (a b : ℕ) : Slice := fun i => decide (a ≤ i ∧ i < b)
public def potential (e : Edge N) : ℕ :=
  (e.tgt - e.src) * (N - (e.tgt - e.src))
lemma thin_cut_bound (W : Web N X) {k a b : ℕ} (h : Allowed (W.Fat k) a b) :
    ∑ e, (if Edge.cuts (band a b) e then W.d e else 0)
    ≤ W.cost (inc a) + W.cost (inc b) + (N*N)*k := by
  suffices ∀ e, (if Edge.cuts (band a b) e then W.d e else 0)
      ≤ W.d e * inc a e + W.d e * inc b e + k by
    refine (Finset.sum_le_sum (fun e _ => this e)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, Finset.card_univ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ card_edge) _
  intro e
  split
  next hcut =>
    by_cases hd : k ≤ W.d e
    · have hall := h _ _ ⟨e,rfl,rfl,hd⟩
      have he := e.le
      have touch : a = e.src ∨ a = e.tgt ∨ b = e.src ∨ b = e.tgt := by
        have : ¬((a ≤ e.src ∧ e.src < b) ↔ (a ≤ e.tgt ∧ e.tgt < b)) := by
          intro eq
          simp [Edge.cuts, band, eq] at hcut
        omega
      have hi : 1 ≤ inc a e + inc b e := by
        rcases touch with t|t|t|t <;> unfold inc <;> rw [if_pos t] <;> omega
      rw [← mul_add]
      exact (Nat.le_mul_of_pos_right _ hi).trans (Nat.le_add_right ..)
    · omega
  next => exact Nat.zero_le _
lemma potential_le (e : Edge N) : potential e ≤ N*N :=
  Nat.mul_le_mul ((Nat.sub_le ..).trans e.lt.le) (Nat.sub_le ..)
lemma energy_le (W : Web N X) {d : ℕ} (h : ∀ i, W.cost (inc i) ≤ d) :
    W.cost potential ≤ (N*N)*(d*(N*N)) := by
  suffices ∀ e, W.d e * potential e ≤ d * (N*N) by
    refine (Finset.sum_le_sum (fun e _ => this e)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
    exact Nat.mul_le_mul_right _ card_edge
  intro e
  refine Nat.mul_le_mul ?_ (potential_le e)
  calc
    W.d e ≤ W.d e * inc e.src e := Nat.le_mul_of_pos_right _ (by unfold inc; rw [if_pos rfl]; omega)
    _ ≤ W.cost (inc e.src) :=
      Finset.single_le_sum (f := fun p => W.d p * inc e.src p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    _ ≤ d := h _
public def terminal (w s : ℕ) : Space := Space.family (@Fin.val s) (fun _ => Msg w)
public abbrev Joint (w s : ℕ) (X : Space) := (terminal w s).prod X
public structure Polygon (N w s : ℕ) where
  Ω : Space
  web : Web N (Joint w s Ω)
  g : (Joint w s Ω).el → ℤ
  sep : Separable g
lemma SeparableAt.trace {S : Slice} {g : (X.prod Y).el → ℤ} (hg : SeparableAt S g) :
    SeparableAt S (fun x : X.el => ∑ y : Y.el, g (x,y)) := by
  intro x x'
  let σ (p : Y.el × Y.el) := (Y.mix S p.1 p.2, Y.mix S p.2 p.1)
  have hs : Function.Involutive σ := fun ⟨_,_⟩ => by simp [σ, Space.mix_mix]
  beta_reduce
  symm
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (hs.toPerm σ) _ _ (fun p => (hg (x,p.1) (x',p.2)).symm)
open Classical in
lemma SeparableAt.mask {S : Slice} {g : X.el → ℤ} (hg : SeparableAt S g)
    (P : X.el → Prop) [DecidablePred P] (h : ∀ x y, P x → P y → P (X.mix S x y)) :
    SeparableAt S (fun x => if P x then g x else 0) := by
  intro x y
  have iff : P (X.mix S x y) ∧ P (X.mix S y x) ↔ P x ∧ P y := by
    constructor
    · rintro ⟨a,b⟩
      simpa [Space.mix_mix] using And.intro (h _ _ a b) (h _ _ b a)
    · rintro ⟨a,b⟩
      exact ⟨h _ _ a b, h _ _ b a⟩
  beta_reduce
  simp only [ite_mul, zero_mul]
  simp only [mul_ite, mul_zero, ← ite_and, hg x y, iff]
namespace Polygon
variable {w s : ℕ} (P : Polygon N w s)
open Classical in
public def eval (x : Bdy w s) : ℤ :=
  ∑ y : P.Ω.el, if P.web.Ok (x,y) then P.g (x,y) else 0
public structure Small (C : ℕ) : Prop where
  card : Fintype.card P.Ω.el ≤ 2^(C*w)
  weight : ∀ z, |P.g z| ≤ 2^(C*w)
  load : ∀ i, P.web.cost (inc i) ≤ 32*w
public def energy := P.web.cost potential
variable {P} {C : ℕ}
theorem Small.sum_bound (h : P.Small C)
    (q : P.Ω.el → Prop) [DecidablePred q] (x : Bdy w s) :
    |∑ y, if q y then P.g (x,y) else 0| ≤ 2^((2*C)*w) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (g := fun _ => (2:ℤ)^(C*w)) (fun _ _ => ?_)).trans ?_
  · split
    · exact h.weight _
    · rw [abs_zero]; exact pow_nonneg (by decide) _
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      two_mul, add_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card) (pow_nonneg (by decide) _)
theorem Small.eval_bound (h : P.Small C) (x : Bdy w s) :
    |P.eval x| ≤ 2^((2*C)*w) := by
  classical
  exact h.sum_bound (fun y => P.web.Ok (x,y)) x
theorem Small.interval_span (h : P.Small C)
    {a b k : ℕ} (hk : (N*N)*k ≤ w) (hall : Allowed (P.web.Fat k) a b)
    (hsave : (2*C)*w + 100*w + 2 ≤ 2^(35*w)) :
    Spanned P.eval (100*w) (interval s a b) := by
  classical
  let S := band a b
  let good (t : P.web.Tag S) z := P.web.Ok z ∧ P.web.tag S z = t
  let kernel t z := if good t z then P.g z else 0
  let part t (x : Bdy w s) := ∑ y : P.Ω.el, kernel t (x,y)
  have sep t : SeparableAt S (kernel t) :=
    (P.sep S).mask (good t) (fun _ _ => P.web.rect)
  have sp (x y : Bdy w s) :
      splice (interval s a b) x y = (terminal w s).mix S x y := by
    funext i
    change (if _ then _ else _) = if S i.val then x i else y i
    simp [mem_interval, S, band]
  refine spanned_of_decomp part ?_ (fun t x => h.sum_bound (fun y => good t (x,y)) x) ?_ ?_
  · intro x
    unfold eval part
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : P.web.Ok (x,y) <;> simp [kernel,good,hy]
  · intro t x y
    rw [sp,sp]
    exact (sep t).trace x y
  · have ht : Fintype.card (P.web.Tag S) ≤ 2^(65*w) := by
      rw [Web.card_tag]
      refine Nat.pow_le_pow_right (by decide) ((thin_cut_bound _ hall).trans ?_)
      have := h.load a
      have := h.load b
      omega
    refine (Nat.mul_le_mul hsave ht).trans ?_
    rw [← pow_add, ← add_mul]
theorem Small.thin (h : P.Small C)
    {k : ℕ} (hk : (N*N)*k ≤ w) (hs : 0 < s) (hsN : s ≤ N)
    (hsave : (2*C)*w + 100*w + 2 ≤ 2^(35*w))
    (hplan : Noncrossing (P.web.Fat k)) :
    Thin P.eval (100*w) (List.ofFn id) := by
  refine thin_noncrossing hplan hs hsN ?_ (fun _ _ ha => h.interval_span hk ha hsave)
  rintro _ _ ⟨e,rfl,rfl,_⟩
  exact e.lt
end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorFast ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator.Fast
open Graded
variable {M Q t : ℕ} {σ : Type} {S : Source σ}
public abbrev port := Codec.fin 4
public structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)
theorem ports {b : Budget} : Nat.card Port ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
theorem trials {b : Budget} : Nat.card Trial ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)
theorem stats {b : Budget} : Nat.card Round.Stat ≤ b.fuel 0 := by
  rw [Round.stat_card]; exact le_trans (by decide) (b.big _)
theorem four {b : Budget} : 4 ≤ 2 ^ b.fuel 0 :=
  le_trans (le_trans (by decide) (b.big _)) Nat.lt_two_pow_self.le
public abbrev label (M : ℕ) := (Codec.fin M).prod port
public abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)
public abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))
public abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)
public abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))
public abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)
public abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)
variable [Numeric]
theorem recognize {b : Budget} (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) :
    Recognize b 8 (alphabet M t) := by
  have name := Numeric.fin b M (by omega)
  have v := Numeric.fin b (M+1) (by omega)
  have d := Numeric.fin b (4*M+1) room
  have tot := Numeric.fin b (M*4+1) (by omega)
  have rows := (name.prod (Numeric.fin b 4 four)).prod (tot.prod tot)
  have head := name.prod (v.prod (d.prod (name.array trials)))
  have one := head.prod (rows.array stats)
  have small : Nat.card (Fin (t+1)) ≤ b.fuel 0 := by simpa
  have small' : Nat.card (Fin t) ≤ b.fuel 0 := by rw [Nat.card_fin]; omega
  exact (name.array small).prod (one.array small')
theorem add4 {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+3) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by omega)
theorem port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨(Numeric.fin S.b 4 four).fast.len_le, .const _⟩
theorem parentTest {e : σ → Env (Parent.Label M)} (h : Info S 14 (label M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true)) :
    Query S 23 (fun s => Parent.Test (e s) (r s)) := by
  have depth := h.self.fst.val
  have up (i) := (h.nbr i).fst.val.add (.tiny 1)
  have p := h.self.snd
  have all := Query.all ports (fun i => depth.le (up i))
  have atRoot := hr.imp ((depth.eq (.tiny 0)).and (p.eq_const 0))
  have chosen := Query.all ports (fun i => (p.eq_const i).imp (depth.eq (up i)))
  have chosen' : Query S 18 (fun s =>
      Parent.depth (e s).self = Parent.depth ((e s).nbr (e s).self.2).1 + 1) := by
    refine chosen.congr ?_
    intro s
    exact ⟨fun hc => hc _ rfl, fun hc i hi => hi ▸ hc⟩
  have tie := Query.all ports (fun i =>
    (depth.eq (up i)).imp (p.val.le (port_const i).val))
  have notRoot : Query S 15 (fun s => r s = false) := hr.not.congr (by simp)
  exact (all.and (atRoot.and (notRoot.imp (chosen'.and tie)))).mono (by decide)
theorem sumTest {e : σ → Env (Round.sums M).alphabet} (h : Info S 14 (sumRow M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true))
    {w} (hw : Amount S 24 w) :
    Query S 28 (fun s => (Round.sums M).test (e s) (r s) (w s)) := by
  have labelInfo : Info S 14 (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst, fun i => (h.nbr i).fst, h.side⟩
  have read (i) : Amount S 18 (fun s => Parent.read (e s) i) := by
    have p := (h.nbr i).fst
    have sends := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact Amount.ite sends (h.nbr i).snd.fst.val (.tiny 0)
  have subtree := h.self.snd.fst
  have total := h.self.snd.snd
  have eq := subtree.val.eq (hw.add (add4 read))
  have base := hr.imp (total.val.eq subtree.val)
  have agree := Query.all ports (fun i => total.eq (h.nbr i).snd.snd)
  exact ((parentTest labelInfo hr).and eq).and (base.and agree)
theorem mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 12 ((Codec.fin M).prod c) e) :
    Info S 14 c (fun s => Block.mask (e s)) := by
  have next (i : Port) : Access S 14 (c.prod port)
      (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide), fun i => (next i).fst, fun i => (next i).snd⟩
theorem load {a} (h : Access S 12 (header M) a) (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Amount S 14 (fun s => Round.loadOf Q (a s)) :=
  ((h.snd.snd.fst.val.scale (by omega : Q ≤ 2 ^ S.b.fuel 0))).add h.snd.fst.val
theorem counts {i j a b} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a) (hj : Access S 12 (Codec.fin M) j)
    (hb : Access S 12 (header M) b)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.DartStat) :
    Query S 19 (fun u => Round.counts Q (i u) (a u) (j u) (b u) s) := by
  have target := ha.snd.snd.snd
  rcases s with _| (k|(k|k))
  · exact (Query.const True).mono (by decide)
  · exact (hj.val.lt (target.get k).val).mono (by decide)
  · exact (hj.eq (target.get k)).mono (by decide)
  · have la := load ha room
    have lb := load hb room
    have earlier := (la.lt lb).or ((lb.eq la).and (hj.val.lt hi.val))
    exact (hj.eq (target.get k)).and (earlier.and (hb.fst.eq hj))
theorem weight {e} (h : Info S 12 ((Codec.fin M).prod (header M)) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.Stat) :
    Amount S 24 (fun u => Round.weight Q (e u) s) := by
  classical
  cases s with
  | none => exact (Amount.tiny 1).mono (by decide)
  | some s =>
    have i := h.self.fst
    have j (t) := (h.nbr t).fst
    have chosen (t) := (i.eq (j t)).not.and
      (counts i h.self.snd (j t) (h.nbr t).snd room s)
    exact add4 (fun t => Amount.ite (chosen t) (.tiny 1) (.tiny 0))
theorem hit {i x d below mass} (hi : Access S 12 (Codec.fin M) i)
    (k : Trial) (hd : Amount S 12 d) (hx : Access S 12 (Codec.fin M) x)
    (hb : Amount S 12 below) (hm : Amount S 12 mass) :
    Query S 18 (fun u => Hit (i u) k (d u) (x u) (below u) (mass u)) := by
  have room : 1024 ≤ 2 ^ S.b.fuel 0 :=
    le_trans (le_trans (by decide) (S.b.big 0)) Nat.lt_two_pow_self.le
  have idx := hd.scale (k.isLt.le.trans room)
  have interval := ((hb.scale room).le idx).and (idx.lt ((hb.add hm).scale room))
  have dz := hd.eq (.tiny 0)
  exact (dz.imp (hx.eq hi)).and (dz.not.imp interval)
theorem check {i a} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ s, Amount S 12 (fun u => z u s))
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 24 (fun u => Round.Check Q (i u) (a u) (z u)) := by
  have vol := ha.snd.fst.val
  have deg := ha.snd.snd.fst.val
  have target := ha.snd.snd.snd
  have x := ha.fst
  have quant := Query.all trials fun k =>
    hit hi k deg (target.get k) (hz (some (Round.less k))) (hz (some (Round.mass k)))
  have ok (k) := (load ha room).lt ((hz (some (Round.eligible k))).scale room)
  have center := (Query.all trials (fun k => (ok k).not)).and (x.eq hi)
  have first := Query.ex trials (fun k => (ok k).and ((x.eq (target.get k)).and
    (Query.all trials (fun l => (ok l).imp (Query.const (k ≤ l))))))
  exact (vol.eq (hz none)).and ((deg.eq (hz (some none))).and (quant.and (center.or first)))
theorem roundTest {e} (h : Info S 11 (roundInput M) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 31 (fun u => Round.Test Q (e u)) := by
  have heads : Info S 12 ((Codec.fin M).prod (header M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.1)) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst,
      fun t => (h.nbr t).snd.fst.prod (h.nbr t).snd.snd.fst,
      fun t => (h.side t).mono (by decide)⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows (s : Round.Stat) : Info S 12 ((Codec.fin M).prod (sumRow M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.2 s)) :=
    ⟨h.self.snd.fst.prod (h.self.snd.snd.snd.get s),
      fun t => (h.nbr t).snd.fst.prod ((h.nbr t).snd.snd.snd.get s),
      fun t => (h.side t).mono (by decide)⟩
  have agree := Query.all ports (fun t =>
    ((heads.nbr t).fst.eq i).imp (a.eq (heads.nbr t).snd))
  have root : Query S 14 (fun u => decide ((e u).self.1 = (e u).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by decide)).congr (by simp)
  have sums := Query.all stats (fun s => sumTest (mask (rows s)) root (weight heads room s))
  have eqs := check i a
    (z := fun u s => (Round.sums M).total ((e u).self.2.2.2 s))
    (fun s => (rows s).self.snd.snd.snd.val) room
  exact agree.and (sums.and eqs)
theorem test {e} (h : Info S 9 (input M t) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (time : t ≤ S.b.fuel 0) :
    Query S 34 (fun u => Separator.Test Q (e u)) := by
  have rd (i : Fin t) : Info S 11 (roundInput M)
      (fun u => (e u).map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) :=
    ⟨h.self.fst.prod ((h.self.snd.fst.get i.castSucc).prod (h.self.snd.snd.get i)),
      fun j => (h.nbr j).fst.prod
        (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i)),
      fun j => (h.side j).mono (by decide)⟩
  have p := h.self.snd.fst
  have steps := Query.all (by simpa using time : Nat.card (Fin t) ≤ S.b.fuel 0)
    (fun i => (roundTest (rd i) room).and
      ((p.get i.succ).eq (h.self.snd.snd.get i).fst.fst))
  exact ((p.get 0).eq h.self.fst).and steps
end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostPacket ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
open Codec
variable (s : Scale)
public abbrev Weight := Signed 0
theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega
public abbrev arity := s.B (10^600)
public abbrev Notes := Fin (arity s) → Box s × Amt s
public abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)
public structure Payload where
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s
public def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)
public abbrev Data := Option s.Header × Payload s
public abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)
public abbrev testBudget := s.B (10^700)
public abbrev arityGate := s.B 30000
public abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
public abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _
public structure Packet where
  body : Payload s
  script : Script s
public def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
public abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)
public instance : Finite (Packet s) := (packetCodec s).finite_dom
public instance : LinearOrder (Packet s) := (packetCodec s).order
theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono (by
    have h1 := s.B_pos (10^612)
    have h10 : s.B (10^610) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have h11 : s.B (10^611) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have h600 : s.B (10^600) ≤ s.B (10^612) := s.B_mono (ten_pow_le (by decide))
    have hmul : s.B (10^612) * s.B (10^612) ≤ s.B (10^613) := s.B_mul_B_le_ten (by decide) (by decide)
    have h13 : s.B (10^612) ≤ s.B (10^613) := s.B_mono (ten_pow_le (by decide))
    have hpos := s.B_pos (10^613)
    have hmul2 : s.B (10^600) * (s.B (10^611) + s.B (10^612) + 1 + 1) ≤ 4 * s.B (10^613) := by
      have : s.B (10^611) + s.B (10^612) + 1 + 1 ≤ 4 * s.B (10^612) := by omega
      calc
        _ ≤ s.B (10^612) * (4 * s.B (10^612)) := Nat.mul_le_mul h600 this
        _ = 4 * (s.B (10^612) * s.B (10^612)) := by ring
        _ ≤ 4 * s.B (10^613) := Nat.mul_le_mul_left 4 hmul
    have hsp : span s = s.B (10^610) := rfl
    have har : arity s = s.B (10^600) := rfl
    have hmul2' : arity s * (s.B (10^611) + s.B (10^612) + 1 + 1) ≤ 4 * s.B (10^613) := by rw [har]; exact hmul2
    have h12_13 : s.B (10^612) ≤ s.B (10^613) := h13
    have h10_13 : s.B (10^610) ≤ s.B (10^613) := h10.trans h13
    calc
      span s + (7 * 0 + 37 + (3 * (s.B (10^612) + 1) + arity s * (s.B (10^611) + s.B (10^612) + 1 + 1) + 1) + 1) + 1
          ≤ 100 * s.B (10^613) := by omega
      _ ≤ s.B (10^615) := s.mul_B_le_ten ((by omega : 100 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (by
    have h1 : 1 ≤ s.B (10^700) := s.B_pos (10^700)
    have h15 : s.B (10^615) ≤ s.B (10^700) := s.B_mono (ten_pow_le (by decide))
    have h30 : s.B 30000 ≤ s.B (10^700) := s.B_mono (le_trans (by omega : 30000 ≤ 10^5) (ten_pow_le (by decide)))
    have hmul : testBudget s * (arityGate s + 1) ≤ 2 * s.B (10^701) := by
      change s.B (10^700) * (s.B 30000 + 1) ≤ _
      calc
        _ ≤ s.B (10^700) * (2 * s.B (10^700)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (s.B (10^700) * s.B (10^700)) := by ring
        _ ≤ 2 * s.B (10^701) := Nat.mul_le_mul_left 2 (s.B_mul_B_le_ten (a := 700) (b := 700) (c := 701) (by decide) (by decide))
    have h00 : s.B (10^700) ≤ s.B (10^701) := s.B_mono (ten_pow_le (by decide))
    have hp : 1 ≤ s.B (10^701) := s.B_pos (10^701)
    calc
      s.B (10^615) + testBudget s * (arityGate s + 1) + 1 ≤ 10 * s.B (10^701) := by omega
      _ ≤ s.B (10^710) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (10^620)) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by
    have h9 : s.B (10^9) ≤ s.B (10^615) := s.B_mono (ten_pow_le (by decide))
    have h1 : 1 ≤ s.B (10^615) := s.B_pos (10^615)
    calc
      3 * s.B (10^9) + 1 + s.B (10^615) + 1 ≤ 10 * s.B (10^615) := by omega
      _ ≤ s.B (10^620) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
public def requests := JointPairs.count (dataCodec s) (testBudget s)
theorem requests_le : requests s ≤ s.B (10^710) := by
  rw [requests, JointPairs.count_eq]
  have hd : (dataCodec s).len ≤ s.B (10^620) := (fast_data s 0).len_le
  have h1 : s.B (10^620) ≤ s.B (10^700) := s.B_mono (ten_pow_le (by decide))
  have hp := s.B_pos (10^700)
  have h01 : s.B (10^700) ≤ s.B (10^701) := s.B_mono (ten_pow_le (by decide))
  calc
    _ ≤ 10 * s.B (10^701) := by
      have hmul : s.B (10^700) * s.B (10^700) ≤ s.B (10^701) := s.B_mul_B_le_ten (by decide) (by decide)
      nlinarith [s.B_pos (10^701)]
    _ ≤ s.B (10^710) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    refine (requests_le s).trans ?_
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^710 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^710 * s.T ≤ s.T * s.T := Nat.mul_le_mul_right _ h1
        _ = s.T ^ 2 := (pow_two s.T).symm
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
  have h30 : arityGate s + arityGate s ≤ s.B 30001 := s.B_add_le (by omega) (by omega)
  exact (Nat.add_le_add h h30).trans (s.B_add_le (i := 1) (j := 30001) (k := 1000000) (by omega) (by omega))
public def qh := (peak-gap/10) * s.T
theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm
public abbrev Seat := Option (Pos (qh s))
theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]
public abbrev Plan := Seat s → Packet s
public abbrev Plans := s.pid → Plan s
public abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (peak - gap / 10 + 1) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have h2 : s.B (10^710) + 1 ≤ s.B (10^711) :=
      s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
        (by have := add_ten_pow_le (a := 710) (b := 710) (c := 711) (by decide) (by decide); have := ten_pow_pos 710; omega)
    refine (Nat.mul_le_mul h1 h2).trans (s.B_mul_le ?_)
    have hsub := Scale.peak_sub_gap_add_le (a := 15) (b := 10) (k := 10^712)
      (by decide) (by decide) (by decide) (by decide) (ten_pow_le (by decide))
    have := add_ten_pow_le (a := 711) (b := 711) (c := 712) (by decide) (by decide)
    have : 1 ≤ 10^711 := ten_pow_pos _
    omega)
variable {s}
public def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i
public def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true
public def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b
public def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)
public def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none
public def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)
public def queue (v : Plans s) := flatten s _ (ordinary ∘ v)
public def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val
public def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)
public def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)
public structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0
public def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val
theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih
public def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
public def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
public def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
public abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)
public def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩
public def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩
public abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)
public def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j
public def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    have hreq := requests_le s
    have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (peak - gap / 10 + 1) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) le_rfl
    have h2 : arity s + (3 + requests s) ≤ s.B (10^711) := by
      have ha : s.B (10^600) ≤ s.B (10^710) := s.B_mono (ten_pow_le (by decide))
      have hp : 1 ≤ s.B (10^710) := s.B_pos (10^710)
      calc
        s.B (10^600) + (3 + requests s) ≤ 5 * s.B (10^710) := by omega
        _ ≤ s.B (10^711) := s.mul_B_le_ten ((by decide : 5 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide)
    have hmul := (Nat.mul_le_mul h1 h2).trans (s.B_mul_le (k := peak - gap / 20 - 1) (by
      have hsub := Scale.peak_sub_gap_add_le (a := 20) (b := 10) (k := 10^712)
        (by decide) (by decide) (by decide) (by decide) (ten_pow_le (by decide))
      have hge : 1 ≤ peak - gap / 20 := by
        have := Nat.div_le_self gap 20
        have := add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide)
        rw [gap_eq, peak_eq]; omega
      have h10 := add_ten_pow_le (a := 711) (b := 711) (c := 712) (by decide) (by decide)
      have h2p : 2 ≤ 10^711 := (by decide : 2 ≤ 10^1).trans (ten_pow_le (by decide))
      have hstep : peak - gap / 10 + (1 + 10^711) + 1 ≤ peak - gap / 10 + 10^712 := by
        rw [Nat.add_assoc (peak - gap / 10) (1 + 10^711) 1]
        have : 1 + 10^711 + 1 = 10^711 + 2 := by omega
        rw [this]
        exact Nat.add_le_add le_rfl ((Nat.add_le_add (le_refl (10^711)) h2p).trans h10)
      omega))
    exact (Nat.add_le_add hmul le_rfl).trans (s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000) (by
      have := Nat.div_le_self gap 20
      have := add_ten_pow_le (a := 900) (b := 900) (c := 1000) (by decide) (by decide)
      rw [gap_eq, peak_eq]; omega))))
public def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)
public def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)
public def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d
theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl
section
variable (x : s.Input) (i : s.Pin) (v : Plans s)
theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl
theorem balance_special (j) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply]
public abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)
public def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2
public def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)
theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inr q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    simp [post, charge, postAt_apply, oneAmt, -Fintype.sum_option]
    classical
    refine Eq.symm ?_
    trans (∑ p : Reqs s, if q = req x i v p then (1 : ℤ) else 0)
    · rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : q = req x i v p <;> simp [h]
    · simp only [Fintype.sum_prod_type, req, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by by_cases h : q = request (tag (header x i a) b) (v a b) c <;> simp [h]
theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  have h2 : (s.B (peak - gap / 10) + 1) * requests s ≤ 2 ^ s.B 1 := by
    have ha : s.B (peak - gap / 10) + 1 ≤ s.B (10^1001) :=
      s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000)
        ((Nat.add_le_add ((Nat.sub_le peak _).trans peak_eq.le) le_rfl).trans
          (le_trans (by have := ten_pow_pos 1000; omega)
            (add_ten_pow_le (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide))))
    have hb : requests s ≤ s.B (10^710) := requests_le s
    refine ((Nat.mul_le_mul ha hb).trans (s.B_mul_B_le_ten (a := 1001) (b := 710) (c := 1002) (by decide) (by decide))).trans ?_
    rw [s.B_eq]
    exact Nat.pow_le_pow_right (by decide) (by
      have h1 : 10^1002 ≤ s.T := s.lit_le_T (ten_pow_le_horizon (by decide))
      calc
        10^1002 * s.T ≤ s.T * s.T := Nat.mul_le_mul_right _ h1
        _ = s.T ^ 2 := (pow_two s.T).symm
        _ ≤ s.B 1 := (s.T_pow_lt_B1 ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))).le)
  calc
    s.N * ((s.B (peak - gap / 10) + 1) * requests s)
        ≤ 2 ^ s.L * 2 ^ s.B 1 := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (s.B 1000000 + s.B 1) := (pow_add ..).symm
    _ ≤ 2 ^ span s := Nat.pow_le_pow_right (by decide)
        ((s.B_add_le (i := 1000000) (j := 1) (k := 1000001) (by omega) (by omega)).trans (s.B_mono (by
          exact (by omega : 1000001 ≤ 10^7).trans (ten_pow_le (a := 7) (b := 610) (by decide)))))
theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, if_neg hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega
theorem admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    refine ⟨h.sorted, ?_⟩
    rintro (b|j|q)
    · rw [balance_box]; exact h.box _
    · rw [balance_special]; exact h.special _
    · exact (permitted_iff ..).mp h.permitted q
  · rintro ⟨hs, hf⟩
    refine ⟨(permitted_iff ..).mpr fun q => hf _, hs, fun b => ?_, fun j => ?_⟩
    · rw [← balance_box x i]; exact hf _
    · rw [← balance_special x i]; exact hf _
end
variable {σ : Type} {w k : ℕ} {S : Signals σ}
theorem easy_payload_iff {u : σ → Payload s} :
    (payloadCodec s).Easy w S k u ↔
      (labelCodec s).Easy w S k (fun a => (u a).label) ∧
      (signed 0).Easy w S k (fun a => (u a).wt) ∧
      (∀ j, (amtCodec s).Easy w S k (fun a => (u a).special j)) ∧
      (notesCodec s).Easy w S k (fun a => (u a).notes) := by
  rw [payloadCodec, easy_equiv_iff, easy_prod_iff, easy_prod_iff, easy_prod_iff,
    easy_pi_iff]
  rfl
theorem easy_packet_iff {u : σ → Packet s} :
    (packetCodec s).Easy w S k u ↔
      (payloadCodec s).Easy w S k (fun a => (u a).body) ∧
      (scriptCodec s).Easy w S k (fun a => (u a).script) :=
  easy_equiv_iff.trans easy_prod_iff
theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hm, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨.const _, hm j⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inr.inr, .const _⟩
variable {h : σ → s.Header} {u : σ → Plan s}
theorem easy_raw (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S (k+1) (fun a => raw (h a) (u a) j) := by
  rcases j with (_ | ⟨a, j⟩)
  · exact easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inr.inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩
  · have ht : s.headerCodec.option.Easy w S k (fun x => tag (h x) a) := by
      cases a
      · exact hh.some
      · exact .const _
    exact (easy_post ht (hu.apply a) j).mono (Nat.le_succ _)
theorem easy_letters (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (letterCodec s)).Easy w S (k+1) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  · obtain ⟨j, rfl⟩ := hi
    simp only [letters, (allot s).injective.extend_apply]
    exact easy_raw hh hu j
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _
theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (packetCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => hu.apply (some j))
theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (10^1020)) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      have h1 : s.B (peak - gap / 10) + 1 ≤ s.B (10^1001) :=
        s.B_add_lit_le (by rw [horizon_eq]; exact ten_pow_pos 5000)
          ((Nat.add_le_add ((Nat.sub_le _ _).trans peak_eq.le) le_rfl).trans
            (le_trans (by have := ten_pow_pos 1000; omega) (add_ten_pow_le (a := 1000) (b := 1000) (c := 1001) (by decide) (by decide))))
      have hpos := s.B_pos (10^1001)
      calc
        (s.B (peak - gap / 10) + 1) * (2 * (0 + 6)) ≤ 12 * s.B (10^1001) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left 12 h1
        _ ≤ s.B (10^1020) := s.mul_B_le_ten ((by decide : 12 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseAWeave ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Bus
variable {s : Scale} {B : Bus s}
theorem linked {V : Type} {G : Map V} {f : V → B.Record}
    (h : B.loom.Woven G f) (d : Dart V) :
    B.Linked (onDart f d) (onDart f (G.flip d)) :=
  (h d.1).2 d.2
theorem Linked.slot {d d' : Dart B.Record}
    (h : B.Linked d d') {i j} (hd : B.Slot (B.forget d) i j) :
    d'.1.1.1 = s.neighbor d.1.1.1 i ∧
    B.Slot (B.forget d') i j.rev ∧
    d'.1.1.2.2 = d.1.1.2.2 ∧ B.kit.bit d.1.2 = B.kit.bit d'.1.2 := by
  rcases h with h | ⟨i', ⟨⟨j', h₁,h₂⟩,hbit,_⟩,hpid,hpin⟩
  · exact (h.1.1 ⟨i,j,hd⟩).elim
  · have : (i,j) = (i',j') :=
      s.cableTerm_injective s.headerLen (Option.some.inj (hd.1.symm.trans h₁.1))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj this
    exact ⟨hpid,h₂,hpin,hbit⟩
public structure Snapshot (B : Bus s) (x : s.Input) where
  V : Type
  [finite : Finite V]
  G : Map V
  f : V → B.Record
  woven : B.loom.Woven G f
  inputs : B.loom.Inputs x (Multiset.tab f)
namespace Snapshot
public noncomputable instance _inst_ef41_finite_1 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {B : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus s} {x : s.Input} (self : B.Snapshot x), Finite.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Snapshot.finite
variable {x : s.Input} (S : Snapshot B x) (p : s.pid)
public abbrev Local := {v : S.V // (S.f v).1.1 = p}
public abbrev head (v : S.Local p) := (S.f v).1
public abbrev tile (v : S.Local p) := (S.f v).2
public def inner : Map (S.Local p) := S.G.induce _
public abbrev terminal (v : S.Local p) := B.kit.terminal (S.tile p v)
theorem inner_flip (d : Dart (S.Local p)) :
    let d' := (S.inner p).flip d
    S.head p d'.1 = S.head p d.1 ∧ B.Fits (onDart (S.tile p) d) (onDart (S.tile p) d') := by
  dsimp only
  let a : Dart S.V := (d.1, d.2)
  have h : B.Linked (S.f d.1, d.2) (S.f (S.G.flip a).1, (S.G.flip a).2) := linked S.woven a
  unfold inner
  rcases h with ⟨hfit,hh⟩ | ⟨i,hbridge,hpid,_⟩
  · have hp : (S.f (S.G.flip a).1).1.1 = p := (congrArg Prod.fst hh).trans d.1.property
    rw [S.G.induce_flip_of_pos _ d hp]
    exact ⟨hh,hfit.2⟩
  · have hp : (S.f (S.G.flip a).1).1.1 ≠ p := by
      rw [show _ = s.neighbor ((S.f d.1).1.1) i from hpid, d.1.property]
      intro h
      simpa [Scale.neighbor] using congrFun h i
    rw [S.G.induce_flip_of_neg _ d hp]
    exact ⟨rfl,hbridge.2.2⟩
theorem inner_match :
    (S.inner p).Match (onPorts B.kit.sock (S.tile p)) :=
  fun d => (S.inner_flip p d).2
public abbrev Rooted (v : S.Local p) := S.terminal p v = some B.root
theorem rooted :
    ∃ v : S.Local p, S.Rooted p v ∧ (S.head p v).2.1 = x p ∧
      ∀ w, S.Rooted p w → w = v := by
  let R := {v : S.V // B.marked (S.f v).2}
  have he :
      Multiset.tab (fun v : R => ((S.f v).1.1, (S.f v).1.2.1)) =
        Multiset.tab (fun q => (q, x q)) := by
    have := S.inputs
    rw [Loom.Inputs, Multiset.filter_tab, Multiset.map_tab] at this
    exact this
  obtain ⟨e,he⟩ := Multiset.tab_eq_iff.mp he
  let u := e.symm p
  have hu : e u = p := e.apply_symm_apply p
  have hu' := he u
  rw [hu] at hu'
  refine ⟨⟨u, congrArg Prod.fst hu'⟩, (B.marked_iff _).mp u.property, congrArg Prod.snd hu', ?_⟩
  intro w hw
  let v : R := ⟨w,(B.marked_iff _).mpr hw⟩
  have hv : e v = p := (congrArg Prod.fst (he v)).symm.trans w.property
  exact Subtype.ext (congrArg (fun w : R => w.val) (e.injective (hv.trans hu.symm)))
theorem roots : B.kit.roots (Multiset.tab (S.tile p)) = 1 := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,_,h⟩ := S.rooted p
  exact ⟨⟨fun a b => Subtype.ext ((h _ a.2).trans (h _ b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩
theorem panel : (S.inner p).Panel (S.terminal p) := by
  obtain ⟨v,_⟩ := S.rooted p
  exact (B.kit.toKnit.sound ⟨v⟩ _ _ (S.inner_match p) (S.roots p).le).2
public def pin := (S.head p ((S.panel p).root B.root)).2.2
theorem head_eq (v : S.Local p) : S.head p v = (p, x p, S.pin p) := by
  have hc (w : S.Local p) : S.head p v = S.head p w :=
    ((S.panel p).preconn v w).const _ (fun d => (S.inner_flip p d).1.symm)
  obtain ⟨w,_,hb,_⟩ := S.rooted p
  exact Prod.ext v.property (Prod.ext
    (show (S.head p v).2.1 = x p from hc w ▸ hb)
    (congrArg (fun h => h.2.2) (hc _)))
public def line : s.Cables :=
  fun i j => B.kit.bit (S.tile p ((S.panel p).root (s.cable i j)))
theorem pair (i : Fin s.L) (j : Fin s.n) :
    S.line p i j = S.line (s.neighbor p i) i j.rev ∧ S.pin (s.neighbor p i) = S.pin p := by
  let v := (S.panel p).root (s.cable i j)
  let a : Dart S.V := (v, 0)
  obtain ⟨hq,hs,hpin,hbit⟩ :=
    (linked S.woven a).slot ⟨(S.panel p).terminal_root (s.cable i j), rfl⟩
  change (S.f (S.G.flip a).1).1.1 = s.neighbor (S.f v).1.1 i at hq
  rw [v.property] at hq
  let w : S.Local (s.neighbor p i) := ⟨_,hq⟩
  have hw : w = (S.panel _).root (s.cable i j.rev) := (S.panel _).eq_root hs.1
  constructor
  · unfold line
    rw [← hw]
    exact hbit
  · change (S.head _ w).2.2 = (S.head _ v).2.2 at hpin
    rw [S.head_eq, S.head_eq] at hpin
    exact hpin
public def call : s.Call :=
  ⟨S.pin s.origin, S.line, fun p i j => (S.pair p i j).1⟩
theorem head_call (v : S.Local p) : S.head p v = s.header x S.call p := by
  have e := s.neighbor_const S.pin (fun p i => (S.pair p i ⟨0,s.n_pos⟩).2) p s.origin
  rw [S.head_eq, e]
  rfl
theorem valid : B.kit.Valid (s.query x S.call p) (Multiset.tab (S.tile p)) := by
  refine ⟨bal_tab.mpr ⟨_,S.inner_match p⟩, S.roots p, Knit.exposes_tab.mpr ?_⟩
  intro v t hv
  unfold Scale.query
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · rw [s.ask_early, Scale.invoke, ← S.head_call p v]
    exact (S.woven v).1 a hv
  · rw [s.ask_cable, (S.panel p).eq_root hv]
    rfl
public def deal : B.Deal x := ⟨S.call, fun p => ⟨_, S.valid p⟩⟩
theorem deal_records : B.records S.deal = Multiset.tab S.f := by
  let e : Sigma S.Local ≃ S.V := Equiv.sigmaFiberEquiv _
  rw [← Multiset.tab_reindex e S.f, Multiset.tab_sigma, Multiset.sum_tab, records]
  apply Finset.sum_congr rfl
  intro p _
  change (Multiset.tab (S.tile p)).map (Prod.mk (s.header x S.call p)) =
    Multiset.tab (fun v : S.Local p => S.f v)
  rw [Multiset.map_tab]
  apply congrArg
  funext v
  rw [← S.head_call p v]
end Snapshot
theorem extract (x : s.Input) (m : Multiset B.Record)
    (hm : B.loom.Valid x m) : ∃ t : B.Deal x, B.records t = m := by
  obtain ⟨V,_,f,G,rfl,h⟩ := hm.weavable
  let S : Snapshot B x := ⟨V,G,f,h,hm.inputs⟩
  exact ⟨S.deal, S.deal_records⟩
variable {x : s.Input}
public structure Run (t : B.Deal x) where
  V : s.pid → Type
  [finite (p : s.pid) : Finite (V p)]
  tile (p : s.pid) : V p → B.kit.R
  G (p : s.pid) : Map (V p)
  fits (p : s.pid) : (G p).Match (onPorts B.kit.sock (tile p))
  tab (p : s.pid) : Multiset.tab (tile p) = (t.2 p).rows
namespace Run
public noncomputable instance _inst_ef41_finite_2 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {B : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus s} {x : s.Input} {t : B.Deal x} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run t) (p : s.pid), Finite.{1} (self.V p) := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Run.finite
theorem exists_run (t : B.Deal x) : Nonempty (Run t) := by
  choose V _ f hf using (fun p => Multiset.exists_tab (t.2 p).rows)
  choose G hG using (fun p => (t.2 p).valid.exists_match (hf p))
  exact ⟨⟨V,f,G,hG,hf⟩⟩
open Map
variable {t : B.Deal x} (r : Run t) (p : s.pid)
public def f (v : Sigma r.V) : B.Record :=
  (s.header x t.1 v.1, r.tile v.1 v.2)
theorem tab_f : Multiset.tab r.f = B.records t := by
  rw [Multiset.tab_sigma, Multiset.sum_tab, records]
  simp_rw [← r.tab, Multiset.map_tab]
  rfl
theorem inj : Function.Injective r.f := by
  rintro ⟨p,v⟩ ⟨q,w⟩ h
  have : p = q := congrArg (fun x => x.1.1) h
  subst q
  exact congrArg _ ((t.2 p).valid.inj (r.tab p) (congrArg Prod.snd h))
theorem panel : (r.G p).Panel (B.kit.terminal ∘ r.tile p) :=
  ((t.2 p).valid.sound (r.tab p) (r.fits p)).2
public abbrev map : Map (Sigma r.V) := s.joinCables r.panel
theorem bit {v : r.V p} {a} (hv : B.kit.terminal (r.tile p v) = some a) :
    B.kit.bit (r.tile p v) = s.ask (s.invoke x t.1 p) a := by
  apply (t.2 p).valid.exposes _ _ a hv
  rw [← r.tab]
  exact Multiset.mem_tab.mpr ⟨v,rfl⟩
theorem preamble (v : Sigma r.V) : B.Preamble (r.f v) := by
  intro a hv
  exact (r.bit _ hv).trans (s.ask_early ..)
public abbrev plug (d : Dart (r.V p)) := onDart r.f (embedDart p d)
public abbrev stub := s.cableStub r.panel p
theorem slot (i j) :
    B.Slot (B.forget (r.plug p (r.stub p (i,j)))) i j :=
  ⟨(r.panel p).terminal_root _, rfl⟩
theorem eq_stub {d : Dart (r.V p)} {i j}
    (hs : B.Slot (B.forget (r.plug p d)) i j) :
    d = r.stub p (i,j) :=
  Prod.ext ((r.panel p).eq_root hs.1) hs.2
theorem bit_stub (i j) :
    B.kit.bit (r.plug p (r.stub p (i,j))).1.2 = t.1.2.val p i j :=
  (r.bit _ (r.slot p i j).1).trans (s.ask_cable ..)
theorem link_forward (d : Dart (r.V p)) :
    B.Linked (r.plug p d) (onDart r.f (r.map.flip (embedDart p d))) := by
  by_cases hd : d ∈ Set.range (r.stub p)
  · obtain ⟨⟨i,j⟩,rfl⟩ := hd
    rw [s.joinCables_flip_stub]
    let q := s.neighbor p i
    refine .inr ⟨i, ⟨⟨j,r.slot p i j,r.slot q i _⟩, ?_, ?_⟩, rfl,rfl⟩
    · exact (r.bit_stub p i j).trans ((t.1.2.property p i j).trans (r.bit_stub q i _).symm)
    · have h := r.fits p (r.stub p (i,j))
      rw [show (r.G p).flip (r.stub p (i,j)) = _ from (r.panel p).flip_root _] at h
      exact h
  · rw [s.joinCables_flip_other r.panel p d hd]
    refine .inl ⟨⟨?_, r.fits p d⟩,rfl⟩
    rintro ⟨i,j,h⟩
    exact hd ⟨_, (r.eq_stub p h).symm⟩
theorem link_back {d : Dart (r.V p)} (q : s.pid) {d' : Dart (r.V q)}
    (h : B.Linked (r.plug p d) (r.plug q d')) :
    embedDart q d' = r.map.flip (embedDart p d) := by
  rcases h with ⟨⟨hn,hf⟩,hh⟩ | ⟨i,⟨⟨j,hs,hs'⟩,_⟩,hq,_⟩
  · have : q = p := congrArg Prod.fst hh
    subst q
    have hn' : d ∉ Set.range (r.stub p) := by
      rintro ⟨⟨i,j⟩,rfl⟩
      exact hn ⟨i,j,r.slot p i j⟩
    rw [s.joinCables_flip_other r.panel p d hn']
    apply congrArg
    exact (t.2 p).valid.sock_inj (r.tab p) (Eq.trans hf (r.fits p d).symm)
  · change q = s.neighbor p i at hq
    subst q
    rw [r.eq_stub _ hs, r.eq_stub _ hs', s.joinCables_flip_stub]
theorem woven : B.loom.Woven r.map r.f := by
  rintro ⟨p,v⟩
  exact ⟨r.preamble _, fun u => r.link_forward p (v,u)⟩
theorem unique (H : Map (Sigma r.V)) (h : B.loom.Woven H r.f) : H = r.map := by
  apply Map.ext
  funext d
  have h := linked h d
  generalize H.flip d = e at *
  rcases d with ⟨⟨p,v⟩,i⟩
  rcases e with ⟨⟨q,w⟩,j⟩
  exact r.link_back p (d := (v,i)) q (d' := (w,j)) h
theorem neat [SparseGenus] : B.loom.Neat r.map r.f where
  woven := r.woven
  inj := r.inj
  unique := r.unique
  preconn := s.joinCables_preconn _
  sparse := SparseGenus.sparse (s.joinCables_limited _)
end Run
theorem correct [SparseGenus] (B : Bus s) : B.Correct where
  neat x t := by
    obtain ⟨r⟩ := Run.exists_run t
    exact ⟨_, _, _, _, r.tab_f, r.neat⟩
  extract := extract
end Bus
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoomHost ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Bus
variable {s : Scale}
public structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D
variable {B : Bus s}
open Codec
public abbrev recordCodec (B : Bus s) : Codec B.Record :=
  s.headerCodec.prod (tiny _)
namespace Small
theorem tile_len (h : B.Small) : (tiny B.kit.R).len ≤ s.B 200 := by
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
  exact h.rows
theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 (s.mesoWidth) :=
  le_trans (h.tile_len.trans (s.B_mono (by omega : 200 ≤ 1000))) (le_max_right _ (s.mesoWidth))
variable {σ : Type} {S : Signals σ}
theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy (s.mesoWidth) S 0 r) :
    Test (s.mesoWidth) S (s.B (10^9)) (fun x => B.Preamble (r x)) := by
  have first (a) : Bit (s.mesoWidth) S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    have hL : s.L ≤ s.B (10^8) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^8) := s.B_pos (10^8)
    calc
      s.headerLen * (0 + 1 + (0 + 1 + 0 + 1) + 1 + 1) ≤ 30 * s.B (10^8) := by omega
      _ ≤ s.B (10^9) := s.mul_B_le_ten ((by decide : 30 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem link (h : B.Small) {d d' : σ → Dart B.Record}
    (hd : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d)
    (hd' : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d') :
    Test (s.mesoWidth) S (s.B (10^10)) (fun x => B.Linked (d x) (d' x)) := by
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test (s.mesoWidth) S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ (s.mesoWidth)
      have ht := h.tile_len
      have h1 := s.B_pos 200
      calc
        _ ≤ 6 * s.B 200 := by omega
        _ ≤ s.B 1 * s.B 200 := Nat.mul_le_mul_right _
          (s.lit_le_B ((by decide : 6 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) le_rfl)
        _ = s.B 201 := (s.B_add 1 200).symm
        _ ≤ s.B 1000 := s.B_mono (by omega)) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    have hL : s.L ≤ s.B (10^7) := s.L_le_B_ten (by decide)
    have hp := s.pid_len.le.trans hL
    have hn := s.pin_len.trans (by omega : 2 * s.L + 1 ≤ 2 * s.B (10^7) + 1)
    have hh := s.header_len.trans (by omega : 3 * s.L + 2 ≤ 3 * s.B (10^7) + 2)
    have h1 := s.B_pos (10^7)
    have hmul : s.B (10^7) * s.B (10^7) ≤ s.B (10^8) := s.B_mul_B_le_ten (by decide) (by decide)
    have h78 : s.B (10^7) ≤ s.B (10^8) := s.B_mono (ten_pow_le (by decide))
    have h8 := s.B_pos (10^8)
    nlinarith [s.mul_B_le_ten (m := 100) (a := 8) (c := 10)
      ((by omega : 100 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)])
theorem test (h : B.Small) :
    Test (s.mesoWidth) B.recordCodec.env.src (s.loomBudget) B.loom.test := by
  have hr : B.recordCodec.env.Easy (s.mesoWidth) B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]
      have h1 : (s.B (10^9)) ≤ (s.B (10^10)) := s.B_mono (ten_pow_le (by decide))
      have hpos := s.B_pos (10^10)
      calc
        _ ≤ 10 * (s.B (10^10)) := by omega
        _ ≤ s.B (10^20) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
theorem pin_bound (i : s.Pin) : (i.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.isLt
theorem step_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  have h₁ : (B.gate.slope d).natAbs ≤ 1 := by
    apply Int.ofNat_le.mp; simpa using h.slope d
  exact (Nat.mul_le_mul h₁ (pin_bound i)).trans_eq (Nat.one_mul _)
theorem offset_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.offset i d).natAbs ≤ s.D + s.D := by
  have h₂ : (B.gate.limit d).natAbs ≤ s.D := by
    apply Int.ofNat_le.mp; simpa using h.limit d
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h.step_bound i d) h₂)
theorem charge_tile (h : B.Small) (t : B.kit.R) (d : B.D) :
    (B.kit.charge t d).natAbs ≤ 2^(s.B 1) := by
  have : ((B.kit.charge t d).natAbs : ℤ) ≤ ((2^(s.B 1) : ℕ) : ℤ) := by
    simpa using h.charge t d
  exact Int.ofNat_le.mp this
theorem exp_bound (h : B.Small) (r : B.Record) :
    (B.loom.exp r).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · rw [Scale.shift, Int.natAbs_neg]
      exact pin_bound _
    · exact Nat.zero_le _
  have hD_le : s.D ≤ 2 ^ (s.B (10^8)) := by
    rw [Scale.D_eq_two_pow]
    exact Nat.pow_le_pow_right (by decide) (by
      calc
        2 * s.B 1000000 ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
        _ = s.B 1000001 := (s.B_add 1 1000000).symm
        _ ≤ s.B (10^8) := s.B_mono (le_trans (by omega : 1000001 ≤ 10^7) (ten_pow_le (by decide))))
  have hB1_le : s.B 1 ≤ s.B (10^8) := s.B_mono (ten_pow_pos 8)
  have h2D : s.D + s.D + 2 ^ s.B 1 ≤ 2 ^ (s.B (10^9)) := by
    calc
      s.D + s.D + 2 ^ s.B 1 ≤ 3 * 2 ^ s.B (10^8) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB1_le; omega
      _ ≤ 2 ^ (s.B (10^8) + 2) := by rw [pow_add]; nlinarith
      _ ≤ 2 ^ (s.B (10^9)) := Nat.pow_le_pow_right (by decide) (s.B_add_lit_le ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
        (by have := add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide); have := ten_pow_pos 8; omega))
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB1_le
      omega))
theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  have hD_le : s.D ≤ 2 ^ (s.B (10^8)) := by
    rw [Scale.D_eq_two_pow]
    exact Nat.pow_le_pow_right (by decide) (by
      calc
        2 * s.B 1000000 ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
        _ = s.B 1000001 := (s.B_add 1 1000000).symm
        _ ≤ s.B (10^8) := s.B_mono (le_trans (by omega : 1000001 ≤ 10^7) (ten_pow_le (by decide))))
  have hB1_le : s.B 1 ≤ s.B (10^8) := s.B_mono (ten_pow_pos 8)
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB1_le
      calc
        2 ^ s.B 1 + (s.D + s.D) ≤ 3 * 2 ^ s.B (10^8) := by omega
        _ ≤ 2 ^ (s.B (10^8) + 2) := by rw [pow_add]; nlinarith
        _ ≤ 2 ^ (s.B (10^9)) := Nat.pow_le_pow_right (by decide) (s.B_add_lit_le ((by decide : 2 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
          (by have := add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide); have := ten_pow_pos 8; omega))))
theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy (s.mesoWidth) src 0 id := .id _
  have hD_le : s.D ≤ 2 ^ (s.B (10^9)) := by
    rw [Scale.D_eq_two_pow]
    exact Nat.pow_le_pow_right (by decide) (by
      calc
        2 * s.B 1000000 ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
        _ = s.B 1000001 := (s.B_add 1 1000000).symm
        _ ≤ (s.B (10^9)) := s.B_mono (le_trans (by omega : 1000001 ≤ 10^7) (ten_pow_le (by decide))))
  have h2D_le : s.D + s.D ≤ 2 ^ (s.B (10^9)) := by
    have hD8 : s.D ≤ 2 ^ s.B (10^8) := by
      rw [Scale.D_eq_two_pow]
      exact Nat.pow_le_pow_right (by decide) (by
        calc
          2 * s.B 1000000 ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
          _ = s.B 1000001 := (s.B_add 1 1000000).symm
          _ ≤ s.B (10^8) := s.B_mono (le_trans (by omega : 1000001 ≤ 10^7) (ten_pow_le (by decide))))
    calc
      s.D + s.D ≤ 2 * 2 ^ s.B (10^8) := by omega
      _ = 2 ^ (s.B (10^8) + 1) := (pow_succ' ..).symm
      _ ≤ 2 ^ (s.B (10^9)) := Nat.pow_le_pow_right (by decide) (s.B_add_lit_le ((by decide : 1 ≤ 10^1).trans (ten_pow_le_horizon (by decide)))
        (by have := add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide); have := ten_pow_pos 8; omega))
  have hQ_le_R : (s.B (10^9)) ≤ (s.B (10^10)) := s.B_mono (ten_pow_le (by decide))
  have hQ_le_Z : (s.B (10^9)) ≤ (s.B (10^12)) := s.B_mono (ten_pow_le (by decide))
  have hQR_K : ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 4) ≤ (s.loomBudget) := by
    have h1 : 1 ≤ (s.B (10^10)) := s.B_pos (10^10)
    have ha : (s.B (10^9)) + 2 ≤ 3 * (s.B (10^10)) := by omega
    have hb : (s.B (10^9)) + (s.B (10^10)) + 4 ≤ 6 * (s.B (10^10)) := by omega
    calc
      ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 4) ≤ (3 * (s.B (10^10))) * (6 * (s.B (10^10))) := Nat.mul_le_mul ha hb
      _ = 18 * ((s.B (10^10)) * (s.B (10^10))) := by ring
      _ ≤ 18 * s.B (10^11) := Nat.mul_le_mul_left 18
        (s.B_mul_B_le_ten (a := 10) (b := 10) (c := 11) (by decide) (by decide))
      _ ≤ (s.loomBudget) := s.mul_B_le_ten ((by decide : 18 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  have hQZ_K : ((s.B (10^9)) + 2) * (1 + ((s.B (10^9)) + (s.B (10^12)) + 1) + 2) ≤ (s.loomBudget) := by
    have h1 : 1 ≤ (s.B (10^12)) := s.B_pos (10^12)
    have ha : (s.B (10^9)) + 2 ≤ 3 * (s.B (10^12)) := by omega
    have hb : 1 + ((s.B (10^9)) + (s.B (10^12)) + 1) + 2 ≤ 6 * (s.B (10^12)) := by omega
    calc
      ((s.B (10^9)) + 2) * (1 + ((s.B (10^9)) + (s.B (10^12)) + 1) + 2) ≤ (3 * (s.B (10^12))) * (6 * (s.B (10^12))) := Nat.mul_le_mul ha hb
      _ = 18 * ((s.B (10^12)) * (s.B (10^12))) := by ring
      _ ≤ 18 * s.B (10^13) := Nat.mul_le_mul_left 18
        (s.B_mul_B_le_ten (a := 12) (b := 12) (c := 13) (by decide) (by decide))
      _ ≤ (s.loomBudget) := s.mul_B_le_ten ((by decide : 18 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide)
  have mark : Bit (s.mesoWidth) src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test (s.mesoWidth) src (s.B (10^9)) (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      have hL := s.L_le_B_ten (c := 8) (by decide)
      have h1 := s.B_pos (10^8)
      calc
        _ ≤ 10 * s.B (10^8) := by omega
        _ ≤ (s.B (10^9)) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
  have shift : Digits (s.mesoWidth) src (s.B (10^10)) (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg (s.B (10^9))
      (fun _ => (pin_bound _).trans hD_le)).mono (by
        have h1 := s.B_pos (10^9)
        calc
          _ ≤ 10 * (s.B (10^9)) := by omega
          _ ≤ (s.B (10^10)) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
  have offset (d : B.D) : Digits (s.mesoWidth) src (s.B (10^12)) (fun t => B.offset t.1.2.2 d) := by
    have a : Digits (s.mesoWidth) src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits (s.mesoWidth) src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift (s.B (10^9)) (fun _ => (h.step_bound _ d).trans hD_le)
    exact (c.sub b (s.B (10^9)) (fun _ => (h.offset_bound _ d).trans h2D_le)).mono (by
      have h1 : (s.B (10^9)) ≤ (s.B (10^10)) := s.B_mono (ten_pow_le (by decide))
      have hp : 1 ≤ (s.B (10^10)) := s.B_pos (10^10)
      have h30 : (s.B (10^10)) * (s.B (10^10)) * (s.B (10^10)) ≤ s.B (10^11) := by
        calc
          (s.B (10^10)) * (s.B (10^10)) * (s.B (10^10)) = s.B (10^10 + 10^10 + 10^10) := by rw [← s.B_add, ← s.B_add]
          _ ≤ s.B (10^11) := s.B_mono (by
            have h1 : 10^10 + 10^10 ≤ 10^10 * 2 := by rw [mul_two]
            calc
              10^10 + 10^10 + 10^10 = 3 * 10^10 := by ring
              _ ≤ 10^11 := mul_ten_pow_le (by decide) (by decide))
      have ha : (s.B (10^9)) + 2 ≤ 3 * (s.B (10^10)) := by omega
      have hb : 0 + (s.B (10^10)) + 3 * ((s.B (10^9)) + 2) ≤ 10 * (s.B (10^10)) := by omega
      have hRR : (s.B (10^10)) * (s.B (10^10)) ≤ s.B (10^11) := s.B_mul_B_le_ten (a := 10) (b := 10) (c := 11) (by decide) (by decide)
      have hmid : ((s.B (10^9)) + 2) * (0 + (s.B (10^10)) + 3 * ((s.B (10^9)) + 2)) + 0 + 3 ≤ 33 * ((s.B (10^10)) * (s.B (10^10))) := by
        have hR2 : 1 ≤ (s.B (10^10)) * (s.B (10^10)) := Nat.mul_pos (s.B_pos _) (s.B_pos _)
        have := Nat.mul_le_mul ha hb
        calc
          _ ≤ (3 * (s.B (10^10))) * (10 * (s.B (10^10))) + 3 := Nat.add_le_add this le_rfl
          _ = 30 * ((s.B (10^10)) * (s.B (10^10))) + 3 := by ring
          _ ≤ 33 * ((s.B (10^10)) * (s.B (10^10))) := by omega
      calc
        ((s.B (10^9)) + 2) * (((s.B (10^9)) + 2) * (0 + (s.B (10^10)) + 3 * ((s.B (10^9)) + 2)) + 0 + 3)
            ≤ (3 * (s.B (10^10))) * (33 * ((s.B (10^10)) * (s.B (10^10)))) := Nat.mul_le_mul ha hmid
        _ = 99 * ((s.B (10^10)) * (s.B (10^10)) * (s.B (10^10))) := by ring
        _ ≤ 99 * s.B (10^11) := Nat.mul_le_mul_left 99 h30
        _ ≤ (s.B (10^12)) := s.mul_B_le_ten (m := 99) (a := 11) (c := 12)
          ((by decide : 99 ≤ 10^2).trans (ten_pow_le_horizon (by decide))) (by decide))
  have zero : Digits (s.mesoWidth) src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits (s.mesoWidth) src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^(s.B (10^9)) ≤ 2^(s.loomBudget) := Nat.pow_le_pow_right (by decide) (s.B_mono (ten_pow_le (by decide)))
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono (by
      have ht : (tiny B.kit.R).len ≤ (s.B (10^9)) := h.tile_len.trans (s.B_mono (le_trans (by omega : 200 ≤ 10^3) (ten_pow_le (by decide))))
      have hp : 1 ≤ (s.B (10^9)) := s.B_pos (10^9)
      calc
        (s.B (10^9)) + ((tiny B.kit.R).len + 1) + 1 ≤ 10 * (s.B (10^9)) := by omega
        _ ≤ (s.loomBudget) := s.mul_B_le_ten ((by decide : 10 ≤ 10^1).trans (ten_pow_le_horizon (by decide))) (by decide))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; exact s.B_pos _)
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) (s.B (10^9)) h.exp_bound).mono (by
      have h1 : 1 ≤ (s.B (10^10)) := s.B_pos (10^10)
      calc
        ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 0 + 1 + 1 + 2) ≤ ((s.B (10^9)) + 2) * ((s.B (10^9)) + (s.B (10^10)) + 4) := Nat.mul_le_mul le_rfl (by omega)
        _ ≤ (s.loomBudget) := hQR_K)
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits (s.mesoWidth) src ((s.B (10^9))+(s.B (10^12))+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus (s.B (10^9)) (fun t => h.charge_bound t d)).mono hQZ_K
end Small
end Bus
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Run ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
open scoped Classical
theorem one_le_log {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  apply le_trans _ (Real.log_le_log (by norm_num) hx)
  rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [h]
namespace Shape
variable (P : Shape)
public abbrev Rail := P.X × P.Y
public abbrev Panel :=
  (P.A × P.A × P.A) ×
  (P.B × P.B × P.B) ×
  (P.U × P.U) × (P.Rail × P.Rail)
public def layout (g : Scene) : Layout Plane P.Panel :=
  (Layout.triple g.o g.a g.t P.A).prod <|
  (Layout.triple g.o g.b g.t P.B).prod <|
  (Layout.wire g.o g.t P.U).prod (Layout.wire g.w g.t P.Rail)
public def goal : P.Panel → ℂ :=
  tmul (triple P.A ℂ) (tmul (triple P.B ℂ) (tmul (wire P.U ℂ) (wire P.Rail ℂ)))
public def aim (g : Scene) : ℝ :=
  g.wa * logCard P.A + (g.wb * logCard P.B +
    (dist g.o g.t * logCard P.U + dist g.w g.t * logCard P.Rail))
theorem isTarget (g : Scene) :
    IsTarget (P.layout g) P.goal (P.aim g / Real.log 2) := by
  unfold layout goal aim
  simp only [add_div, mul_div_assoc]
  exact (IsTarget.triple ..).prod <|
    (IsTarget.triple ..).prod ((IsTarget.wire ..).prod (IsTarget.wire ..))
namespace Panel
variable {P} (z : P.Panel)
public def o : P.Msg := (z.1.1, z.2.1.1, z.2.2.1.1)
public def t : P.Msg := (z.1.2.2, z.2.1.2.2, z.2.2.1.2)
public def a : P.A := z.1.2.1
public def b : P.B := z.2.1.2.1
public def w : P.Rail := z.2.2.2.1
public def out : P.Rail := z.2.2.2.2
public def Right : Prop :=
  z.o = z.t ∧ z.w.1 = z.out.1 ∧ z.w.2 = z.out.2 ∧
    z.a = z.o.1 ∧ z.b = z.o.2.1
theorem goal_eq : P.goal z = if z.Right then 1 else 0 := by
  simp only [Right, o, t, a, b, w, out, Prod.mk.injEq]
  unfold goal tmul wire triple
  simp [← ite_and, Prod.ext_iff, eq_comm, and_comm, and_left_comm, and_assoc]
public def Pass : Prop :=
  P.sendA z.a z.w.1 = P.sendA z.t.1 z.out.1 ∧
    P.sendB z.b z.w.2 = P.sendB z.t.2.1 z.out.2
theorem pass (h : z.Right) : z.Pass := by
  rcases h with ⟨ht,hw₁,hw₂,ha,hb⟩
  rw [Pass, hw₁, hw₂, ha, hb, ht]
  exact ⟨rfl,rfl⟩
public def assemble (o t : P.Msg) (a : P.A) (b : P.B) (w out : P.Rail) : P.Panel :=
  ((o.1, a, t.1), (o.2.1, b, t.2.1), (o.2.2, t.2.2), (w, out))
theorem assemble_center : assemble z.o z.t z.a z.b z.w z.out = z := rfl
end Panel
public abbrev Frames := P.A ⊕ P.B ⊕ P.Msg × P.Rail
public abbrev Frame (K : Type) := P.Frames → K
public abbrev Gate (K : Type) := P.Rail → Matrix P.Msg P.Msg K
section
variable {K K' : Type} [CommSemiring K] [CommSemiring K']
public def run (f : P.Frame K) (G : P.Gate K) (z : P.Panel) : K :=
  if z.Pass then
    f (.inl z.a) * f (.inr (.inl z.b)) * f (.inr (.inr (z.t,z.out))) *
      G z.w z.t z.o
  else 0
theorem run_map (σ : K →+* K') (f : P.Frame K) (G : P.Gate K) (z : P.Panel) :
    σ (P.run f G z) = P.run (σ ∘ f) (fun w => (G w).map σ) z := by
  by_cases h : z.Pass <;> simp [run,h]
theorem run_add (f : P.Frame K) (G G' : P.Gate K) :
    P.run f (G + G') = P.run f G + P.run f G' := by
  funext z
  by_cases h : z.Pass <;> simp [run,h,mul_add]
end
open Panel
public abbrev view (g : Scene) := View.original (P.layout g)
theorem has_o (g : Scene) : (P.view g).Has g.o o :=
  fun _ _ _ _ h => Prod.ext (h.1.1 rfl)
    (Prod.ext (h.2.1.1 rfl) (h.2.2.1.1 rfl))
theorem has_t (g : Scene) : (P.view g).Has g.t t :=
  fun _ _ _ _ h => Prod.ext (h.1.2.2 rfl)
    (Prod.ext (h.2.1.2.2 rfl) (h.2.2.1.2 rfl))
theorem has_w (g : Scene) : (P.view g).Has g.w w :=
  fun _ _ _ _ h => h.2.2.2.1 rfl
theorem has_out (g : Scene) : (P.view g).Has g.t out :=
  fun _ _ _ _ h => h.2.2.2.2 rfl
theorem has_a (g : Scene) : (P.view g).Has g.a a :=
  fun _ _ _ _ h => h.1.2.1 rfl
theorem has_b (g : Scene) : (P.view g).Has g.b b :=
  fun _ _ _ _ h => h.2.1.2.1 rfl
theorem supp_layout (g : Scene) :
    (P.layout g).supp ⊆ {g.o, g.t, g.a, g.b, g.w} := by
  rintro s ⟨x, y, h⟩
  contrapose! h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  rcases h with ⟨ho,ht,ha,hb,hw⟩
  simp [layout, Layout.triple, Layout.wire, ho,ht,ha,hb,hw]
public def eps (s : ℕ) : ℝ := (s : ℝ) ^ (-30 : ℤ)
public def delta (s : ℕ) : ℝ := ((s : ℝ)^3)⁻¹
public def h : ℝ := (√P.N)⁻¹
public structure Regime (g : Scene) (s n : ℕ) : Prop
    extends P.Valid s n, g.Good P.h (delta s) where
  large : 1000000 ≤ (s : ℝ)
variable {g : Scene} {s n : ℕ}
theorem eps_eq : eps s = ((s : ℝ)^30)⁻¹ := by
  rw [eps, zpow_neg, zpow_ofNat]
theorem eps_nonneg : 0 ≤ eps s := by rw [eps_eq]; positivity
private theorem ten_le_sqrt (h : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    10 ≤ √P.N := by
  have hs' : (1 : ℝ) ≤ s := by linarith
  apply Real.le_sqrt_of_sq_le
  calc
    10 ^ 2 ≤ (s : ℝ)^1 := by linarith
    _ ≤ (s : ℝ)^30 := pow_le_pow_right₀ hs' (by decide)
    _ ≤ P.N := h.size
theorem h_nonneg : 0 ≤ P.h := by unfold h; positivity
theorem valid_h_le (H : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    P.h ≤ 1 / 10 := by
  rw [h, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (P.ten_le_sqrt H hs)
theorem delta_nonneg : 0 ≤ delta s := by unfold delta; positivity
theorem delta_le (hs : 1000000 ≤ (s : ℝ)) : delta s ≤ 1/10 := by
  rw [delta, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have hs' : (2+1:ℝ) ≤ s := by linarith
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hs' _)
theorem exists_regime (H : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    ∃ g : Scene, P.Regime g s n := by
  obtain ⟨g,hg⟩ := Scene.exists_good P.h_nonneg (P.valid_h_le H hs) delta_nonneg (delta_le hs)
  exact ⟨g, H, hg, hs⟩
theorem logCard_msg : logCard P.Msg = P.N + logCard P.U := by
  rw [logCard_prod, logCard_prod, N, add_assoc]
theorem logCard_panel :
    logCard P.Panel = 2 * logCard P.Msg + P.N + 2 * logCard P.Rail := by
  simp only [Panel, Msg, Rail, logCard_prod, N]
  ring
theorem N_le_msg : P.N ≤ logCard P.Msg := by
  rw [P.logCard_msg]
  exact le_add_of_nonneg_right (logCard_nonneg _)
variable {P} (R : P.Regime g s n)
include R
namespace Regime
theorem one_le : (1 : ℝ) ≤ s := by linarith only [R.large]
theorem pos : 0 < (s : ℝ) := zero_lt_one.trans_le R.one_le
theorem h_le : P.h ≤ 1/10 := P.valid_h_le R.toValid R.large
theorem N_pos : 0 < P.N := (pow_pos R.pos _).trans_le R.size
theorem eps_le : eps s ≤ 1 := by
  rw [eps_eq]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ R.one_le)
theorem h_mul : P.h * √P.N = 1 :=
  inv_mul_cancel₀ (Real.sqrt_pos.mpr R.N_pos).ne'
theorem sq_mul : P.h^2 * P.N = 1 := by
  rw [← Real.sq_sqrt R.N_pos.le, ← mul_pow, R.h_mul, one_pow]
theorem rail_bound : logCard P.Rail ≤ 10 * P.N := by
  rw [logCard_prod]
  exact R.rails
theorem panel_bound : logCard P.Panel ≤ 23 * logCard P.Msg := by
  linarith only [P.logCard_panel, P.N_le_msg, R.rail_bound]
theorem aim_eq : P.aim g =
    5 * logCard P.Rail + dist g.o g.t * logCard P.Msg +
      (g.wa - dist g.o g.t) * logCard P.A + (g.wb - dist g.o g.t) * logCard P.B := by
  rw [aim, R.dist_wt, P.logCard_msg, N]
  ring
theorem le_aim : 5 * logCard P.Rail + dist g.o g.t * logCard P.Msg ≤ P.aim g := by
  rw [R.aim_eq]
  have ha := mul_nonneg (sub_nonneg.mpr g.chord_le_wa) (logCard_nonneg P.A)
  have hb := mul_nonneg (sub_nonneg.mpr g.chord_le_wb) (logCard_nonneg P.B)
  linarith only [ha,hb]
theorem expensive (F : P.Panel → ℂ) :
    Bill (P.view g) F (P.aim g + 2 * P.N) := by
  apply Bill.mono
  · apply Bill.send (P.has_o g) g.t
    intro _ i ho
    apply Bill.send ((P.has_w g).more i) g.t
    intro _ j hw
    apply Bill.send ((P.has_a g).more (j.trans i)) g.t
    intro _ k ha
    apply Bill.send ((P.has_b g).more (k.trans (j.trans i))) g.t
    intro _ l hb
    have LK := l.trans k
    have LKJ := LK.trans j
    have all := LKJ.trans i
    exact Bill.of_has
      (((ho.more LKJ).pair (((P.has_t g).more all).pair
        ((ha.more l).pair (hb.pair ((hw.more LK).pair ((P.has_out g).more all)))))).map
        fun z => F (assemble z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2))
  · rw [R.dist_wt, R.dist_at, R.dist_bt, N]
    linarith only [R.le_aim, logCard_nonneg P.B]
theorem finish {q : ℝ} {U : View P.Panel} (u : U.More (P.view g))
    (hx : U.Has g.a (fun z => z.w.1)) (hy : U.Has g.b (fun z => z.w.2))
    (f : P.Frame ℂ) (G : P.Gate ℂ)
    (hcore : Bill U (fun z => G z.w z.t z.o) q) :
    Bill U (P.run f G) (2 * logCard P.X + logCard P.Y + 3 * eps s + q) := by
  have ha := (P.has_a g).more u
  have hb := (P.has_b g).more u
  have ht := (P.has_t g).more u
  have hw := (P.has_out g).more u
  let sA (z : P.A × P.X) := P.sendA z.1 z.2
  let sB (z : P.B × P.Y) := P.sendB z.1 z.2
  have hA := Bill.eq ((ha.pair hx).map sA) ((ht.fst.pair hw.fst).map sA)
  have hB := Bill.eq ((hb.pair hy).map sB) ((ht.snd.fst.pair hw.snd).map sB)
  have h := ((hA.mul hB).mul_has (ha.map fun a => f (.inl a))).mul_has
    (hb.map fun b => f (.inr (.inl b)))
  refine (((h.mul_has ((ht.pair hw).map fun z => f (.inr (.inr z)))).mul hcore).congr ?_).mono ?_
  · intro z _
    simp [run, Pass, sA, sB, ite_mul, ← ite_and, and_comm]; congr 1
  · rw [R.dist_at, R.dist_bt, eps]
    linarith only [R.returnA, R.returnB]
theorem direct {q : ℝ} (f : P.Frame ℂ) (G : P.Gate ℂ)
    (hcore : ∀ U : View P.Panel, U.Has g.o o → U.Has g.t t →
      U.Has g.a (fun z => z.w.1) → U.Has g.b (fun z => z.w.2) →
      Bill U (fun z => G z.w z.t z.o) q) :
    Bill (P.view g) (P.run f G) (5 * logCard P.Rail + 3 * eps s + q) := by
  apply Bill.mono
  · apply Bill.send (P.has_w g).fst g.a
    intro _ i hx
    apply Bill.send ((P.has_w g).snd.more i) g.b
    intro _ j hy
    exact R.finish (j.trans i) (hx.more j) hy _ _
      (hcore _ ((P.has_o g).more (j.trans i)) ((P.has_t g).more (j.trans i)) (hx.more j) hy)
  · rw [R.dist_wa, R.dist_wb, show logCard P.Rail = _ from logCard_prod _ _]
    exact le_of_eq (by ring)
private theorem rough_factor {I : Type} [Fintype I]
    (f : P.Frame ℂ) (A : P.Rail → Matrix P.Msg I ℂ) (B : P.Rail → Matrix I P.Msg ℂ) :
    Bill (P.view g) (P.run f (fun w => A w * B w))
      (P.aim g + 4000 + dist g.o g.p * (logCard I - logCard P.Msg)) := by
  apply Bill.mono
  · apply Bill.send (P.has_w g) g.o
    intro _ j wo
    apply Bill.send wo g.p
    intro U k wp
    have core : Bill U (fun z => (A z.w * B z.w) z.t z.o)
        (dist g.t g.p * logCard P.Msg + dist g.p g.o * logCard I) := by
      refine Bill.send ((P.has_t g).more (k.trans j)) g.p fun _ i tp => ?_
      exact Bill.factor (tp.pair (wp.more i))
        ((((P.has_o g).more j).pair wo).more (i.trans k))
        (fun z i => A z.2 z.1 i) (fun z i => B z.2 i z.1)
    apply Bill.send wp.fst g.a
    intro _ u hx
    apply Bill.send (wp.snd.more u) g.b
    intro _ v hy
    exact R.finish ((v.trans u).trans (k.trans j)) (hx.more v) hy _ _ (core.more (v.trans u))
  · rw [dist_comm g.t, dist_comm g.p g.o]
    have hc := R.le_aim
    have hr := mul_le_mul_of_nonneg_left R.rail_bound (sq_nonneg P.h)
    rw [← R.rough] at hc
    rw [show logCard P.Rail = _ from logCard_prod _ _] at hc hr ⊢
    linarith only [mul_le_mul_of_nonneg_right R.rough_fee (logCard_nonneg P.X),
      mul_le_mul_of_nonneg_right R.toGood.rough_fee_b (logCard_nonneg P.Y),
      hc, hr, R.sq_mul, R.eps_le]
theorem crude (f : P.Frame ℂ) (G : P.Gate ℂ) :
    Bill (P.view g) (P.run f G) (P.aim g + 4000) := by
  simpa using R.rough_factor f G (fun _ => 1)
theorem rough_drop {I : Type} [Fintype I]
    (tiny : logCard I ≤ logCard P.Msg - 50000 * Real.log s)
    (f : P.Frame ℂ) (A : P.Rail → Matrix P.Msg I ℂ) (B : P.Rail → Matrix I P.Msg ℂ) :
    Bill (P.view g) (P.run f (fun w => A w * B w)) (P.aim g - 10000 * Real.log s) := by
  refine (R.rough_factor f A B).mono ?_
  have hlog : 1 ≤ Real.log s := one_le_log (by linarith only [R.large])
  have ht : logCard I - logCard P.Msg ≤ 0 := by linarith only [hlog, tiny]
  linarith only [mul_le_mul_of_nonpos_right R.op ht, hlog, tiny]
theorem rank_tiny {r : ℝ} (hr : 0 ≤ r)
    (h : r ≤ (s : ℝ)^(-50000 : ℤ) * Nat.card P.Msg) :
    logCard (Fin ⌊r⌋₊) ≤ logCard P.Msg - 50000 * Real.log s := by
  have hs := R.pos
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (Nat.card_pos (α := P.Msg))
  rw [logCard_fin]
  rcases Nat.eq_zero_or_pos ⌊r⌋₊ with h0|hp
  · rw [h0, Nat.cast_zero, Real.log_zero, sub_nonneg]
    calc
      50000 * Real.log s ≤ (s : ℝ) * s := by
        gcongr
        · linarith only [R.large]
        · linarith only [Real.log_le_sub_one_of_pos hs]
      _ = _ ^ 2 := (pow_two _).symm
      _ ≤ (s : ℝ)^30 := pow_le_pow_right₀ R.one_le (by decide)
      _ ≤ _ := R.size.trans P.N_le_msg
  · have k := Real.log_le_log (Nat.cast_pos.mpr hp) ((Nat.floor_le hr).trans h)
    rw [Real.log_mul (by positivity) hm.ne', Real.log_zpow] at k
    push_cast at k
    rw [logCard]
    linarith only [k]
theorem absorb {c : ℝ} (hc : c ≤ 1000000) {a b : ℤ} (e : a < b) :
    c * (s : ℝ)^a ≤ (s : ℝ)^b := by
  calc
    _ ≤ (s : ℝ)^1 * (s : ℝ)^a :=
      mul_le_mul_of_nonneg_right (by simpa using hc.trans R.large) (by positivity)
    _ = (s : ℝ)^(1+a) := by rw [zpow_add₀ R.pos.ne', zpow_one, pow_one]
    _ ≤ _ := zpow_le_zpow_right₀ R.one_le (by omega)
omit R in
private theorem exp_neg_bound {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x/2 := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact le_trans (by nlinarith only [hx,h]) (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp x) (by linarith only [h]))
private theorem merge_exp :
    Real.exp (-( (s : ℝ)^(-7 : ℤ) / 100)) +
      Real.exp (-(10000 * Real.log s / 100)) ≤
        Real.exp (-( (s : ℝ)^(-8 : ℤ) / 100)) := by
  have hs := R.pos
  have h0 : (s : ℝ)^(-7 : ℤ) ≤ 1 := (zpow_le_zpow_right₀ R.one_le
    (by decide : (-7:ℤ) ≤ 0)).trans_eq (zpow_zero _)
  have h1 := exp_neg_bound (x := (s : ℝ)^(-7 : ℤ) / 100)
    (by positivity) (by linarith only [h0])
  have h2 : -(10000 * Real.log s / 100) = Real.log ((s : ℝ)^(-100 : ℤ)) := by
    rw [Real.log_zpow]
    push_cast
    ring
  rw [h2, Real.exp_log (by positivity)]
  linarith only [h1, Real.add_one_le_exp (-( (s : ℝ)^(-8 : ℤ) / 100)),
    R.absorb (c := 400) (by norm_num) (by decide : (-100:ℤ) < -7),
    R.absorb (c := 4) (by norm_num) (by decide : (-8:ℤ) < -7)]
omit R in
private theorem pulled (w d : ℝ) :
    (2 : ℝ)^(((w - d) / Real.log 2) / 100) =
      Real.exp (w/100) * Real.exp (-(d/100)) := by
  rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num)]
  congr 1
  field_simp
  ring
theorem merge (hw : Width (P.layout g).supp 100) {F H : P.Panel → ℂ}
    (hf : Bill (P.view g) F (P.aim g - (s : ℝ)^(-7 : ℤ)))
    (hh : Bill (P.view g) H (P.aim g - 10000 * Real.log s)) :
    Bill (P.view g) (F + H) (P.aim g - (s : ℝ)^(-8 : ℤ)) := by
  let T (b : Bool) := if b then F else H
  let d (b : Bool) := if b then (s : ℝ)^(-7 : ℤ) else 10000 * Real.log s
  have h (b) : TP (P.layout g) (T b) ((P.aim g - d b) / Real.log 2) := by
    cases b
    · exact hh.tp
    · exact hf.tp
  exact Bill.of_tp ((TP.sum_sharp hw (by norm_num) h (by
    rw [Fintype.sum_bool, pulled, pulled, pulled, ← mul_add]
    exact mul_le_mul_of_nonneg_left R.merge_exp (by positivity))).congr (fun _ => by simp [T]))
end Regime
end Shape
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Packet ===
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open MvPolynomial
variable {I : Type} {L : Layout Plane I} {B B' p p' w : ℝ}
    {U V : I → ℂ} {T : I → qbar}
theorem Atom.mem_packet (h : Atom (TP L) B p T) :
    (fun i => (T i : ℂ)) ∈ packet L B p :=
  subset_zcl _ ⟨T, h, rfl⟩
theorem Atom.mono (h : Atom (TP L) B p T) (hB : B ≤ B') (hp : p ≤ p') :
    Atom (TP L) B' p' T where
  integral := h.integral
  house σ i := (h.house σ i).trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) hB
  cheap σ := (h.cheap σ).mono hp
theorem packet_mono (hB : B ≤ B') (hp : p ≤ p') :
    packet L B p ⊆ packet L B' p' :=
  zcl_mono fun _ ⟨a, ha, e⟩ => ⟨a, ha.mono hB hp, e⟩
@[simp] theorem zcl_packet (L : Layout Plane I) (B p : ℝ) :
    zcl (packet L B p) = packet L B p := zcl_idem _
theorem isClosed_packet (L : Layout Plane I) (B p : ℝ) :
    IsClosed (packet L B p) := isClosed_zcl _
theorem mem_packet_of_grid {J : Type*} (P : I → MvPolynomial J qbar)
    (h : ∀ x : J → qbar, (∀ j, IsOfFinOrder (x j)) → Atom (TP L) B p (eval x ∘ P))
    (y : J → ℂ) :
    (eval₂Hom qbar.val.toRingHom y ∘ P) ∈ packet L B p := by
  unfold packet
  refine mem_zcl_of_map_grid _ P _ (fun _ => infinite_roots qbar) ?_ y
  exact fun x hx => ⟨_, h x hx, rfl⟩
theorem eval_mem_packet {J : Type} {M : Layout Plane J}
    (h : U ∈ packet L B p)
    (P : J → MvPolynomial I ℂ)
    (hf : ∀ a, Atom (TP L) B p a →
      (eval (fun i => (a i : ℂ)) ∘ P) ∈ packet M B' p') :
    (eval U ∘ P) ∈ packet M B' p' := by
  rw [← zcl_packet]
  unfold packet at h
  refine mapsTo_zcl_of_polynomial P ?_ h
  rintro _ ⟨a, ha, rfl⟩
  exact hf a ha
variable [Finite I] in
theorem Atom.smul_root (h : Atom (TP L) B p T)
    {r : qbar} (hr : IsOfFinOrder r) : Atom (TP L) B p (r • T) where
  integral i := (isIntegral_root hr).mul (h.integral i)
  house σ i := by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul,
      (show IsOfFinOrder (σ r) from σ.toMonoidHom.isOfFinOrder hr).norm_eq_one, one_mul]
    exact h.house σ i
  cheap σ := ((h.cheap σ).smul (σ r)).congr fun _ => (map_mul ..).symm
theorem smul_mem_packet [Finite I] (h : U ∈ packet L B p) (s : ℂ) :
    s • U ∈ packet L B p := by
  let P (i : I) : MvPolynomial I ℂ := C s * X i
  have eq (Z : I → ℂ) : eval Z ∘ P = s • Z := funext fun i => by simp [P]
  rw [← eq]
  refine eval_mem_packet h P fun a ha => ?_
  rw [eq]
  let Q (i : I) : MvPolynomial Unit qbar := X () * C (a i)
  have hatom (x : Unit → qbar) (hx : ∀ j, IsOfFinOrder (x j)) :
      Atom (TP L) B p (eval x ∘ Q) := by
    simpa [Q, Function.comp_def, Pi.smul_def] using ha.smul_root (hx ())
  simpa [Q, Function.comp_def, Pi.smul_def] using mem_packet_of_grid Q hatom (fun _ => s)
theorem Atom.add [Finite I] {T' : I → qbar}
    (h : Atom (TP L) B p T) (h' : Atom (TP L) B p' T') (hw : Width L.supp w) :
    Atom (TP L) (B+1) (max p p' + w) (T + T') where
  integral i := (h.integral i).add (h'.integral i)
  house σ i := by
    rw [Pi.add_apply, map_add, Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0), mul_two]
    exact (norm_add_le ..).trans (add_le_add (h.house σ i) (h'.house σ i))
  cheap σ := ((h.cheap σ).add (h'.cheap σ) hw).congr fun _ => (map_add ..).symm
theorem add_mem_packet [Finite I] (h : U ∈ packet L B p) (h' : V ∈ packet L B p')
    (hw : Width L.supp w) :
    U + V ∈ packet L (B+1) (max p p' + w) := by
  let P (A : I → ℂ) (i : I) : MvPolynomial I ℂ := X i + C (A i)
  have eq (Z A : I → ℂ) : eval Z ∘ P A = Z + A := funext fun i => by simp [P]
  rw [← eq]
  refine eval_mem_packet h _ fun a ha => ?_
  rw [eq, add_comm _ V, ← eq]
  refine eval_mem_packet h' _ fun b hb => ?_
  rw [eq, add_comm (fun i => (b i : ℂ))]
  exact (ha.add hb hw).mem_packet
theorem Atom.galois (h : Atom (TP L) B p T) (σ : GQ) :
    Atom (TP L) B p (σ ∘ T) where
  integral i := (h.integral i).map σ
  house τ := h.house (τ.comp σ.toAlgHom.toRingHom)
  cheap τ := h.cheap (τ.comp σ.toAlgHom.toRingHom)
theorem auto_mem_packet (h : U ∈ packet L B p) (τ : Gal(ℂ/ℚ)) :
    τ ∘ U ∈ packet L B p := by
  intro f hf
  let φ := τ.symm.toAlgHom.toRingHom
  have iff (V : I → ℂ) :
      eval V (map φ f) = 0 ↔ eval (τ ∘ V) f = 0 := by
    have hφ : φ ∘ (τ ∘ V) = V := funext fun _ => τ.symm_apply_apply _
    have e := map_eval φ (τ ∘ V) f
    rw [hφ] at e
    rw [← e, map_eq_zero]
  rw [← iff]
  apply h
  rintro _ ⟨a, ha, rfl⟩
  rw [iff]
  exact hf _ ⟨_, ha.galois (galRes τ), funext fun _ => coe_galRes τ _⟩
theorem galois_mem_packet (h : (fun i => (T i : ℂ)) ∈ packet L B p) (σ : GQ) :
    (fun i => (σ (T i) : ℂ)) ∈ packet L B p := by
  obtain ⟨τ, e⟩ := Fields.exists_extend_qbar σ
  simpa only [Function.comp_def, e] using auto_mem_packet h τ
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor
variable {I K : Type} {n : ℕ}
public def IsSymmetric (T : (Fin n → I) → K) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), T (w ∘ σ) = T w
theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)
theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'
section Linear
variable [Field K]
public def symmetricSpace (I K : Type) (n : ℕ) [Field K] :
    Submodule K ((Fin n → I) → K) where
  carrier := {T | IsSymmetric T}
  zero_mem' _ _ := rfl
  add_mem' hf hg σ w := congrArg₂ (· + ·) (hf σ w) (hg σ w)
  smul_mem' c _ hf σ w := congrArg (c • ·) (hf σ w)
theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T
theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]
theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le
open MvPolynomial
theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨f, rfl⟩ := hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H := I → Fin (n+1)
  let e (h : H) (w) : K := if h = wordType w then 1 else 0
  have formula (g : H → K) :
      φ (g ∘ wordType) = ∑ h, φ (e h) * g h := by
    rw [show g ∘ wordType = ∑ h, g h • e h by ext; simp [e, H], map_sum]
    simp [mul_comm]
  let d (h : H) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => h i
  have inj : Function.Injective d := by
    intro h h' he
    exact _root_.funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq : ∑ h, monomial (d h) (φ (e h)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x, ?_⟩
    funext w
    simp only [tpow_apply, Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d, wordType, Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz : φ (e h) = 0 := by
    simpa [MvPolynomial.coeff_sum, coeff_monomial, inj.eq_iff, H] using congrArg (fun p : MvPolynomial I K => p.coeff (d h)) eq
  rw [hz, zero_mul]
end Linear
open Filter
variable [Finite I]
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk
variable {S : Type} [Dist S]
theorem eventually_tp_span {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (L : Layout S X), Width L.supp w →
      ∀ (f : ((Fin n → I) → ℂ) →ₗ[ℂ] (X → ℂ)) (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) → (∀ T ∈ A, TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP L (f U) (p + ε*n) := by
  filter_upwards [eventually_compress (I := I) (K := ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k, T, c, hk, hT, rfl⟩ := hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n := by field_simp
  · simp
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]
end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Tropical.Laws ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Tropical
open WireGeometry Filter
variable {S S' X Y I : Type} {m : Mode}
public def distOf (v : Traj S m → ℝ) : Distance S := fun a b =>
  v (ray m (Raw.edge a b (Fin 2)).obj)
variable {v : Traj S m → ℝ}
lemma distOf_pull (f : S' → S) :
    distOf (fun x => v (Traj.map f x)) = (distOf v : Distance S).pull f := by
  funext a b
  dsimp only [distOf, Distance.pull]
  rw [map_ray (Raw.edge_allowed a b), ← Raw.map_obj, Raw.map_edge]
lemma bits_fin_two : bits (Fin 2) = 1 := by norm_num [bits_eq]
lemma bits_le_bits [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    bits X ≤ bits Y ↔ Fintype.card X ≤ Fintype.card Y := by
  rw [bits_le_iff, rpow_bits, Nat.cast_le]
lemma Tx.edge_mono [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (h : bits X ≤ bits Y) :
    Tx (ray m (Raw.edge a b X).obj) (ray m (Raw.edge a b Y).obj) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (bits_le_bits.mp h)
  apply Tx.ray_res (Raw.edge_allowed _ _) (Raw.edge_allowed _ _)
  have hf : (Layout.wire a b X).Local (.wire a b Y) (fun p => (e p.1, e p.2)) :=
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩
  have eq : (fun p => wire Y ℂ (e p.1, e p.2)) = wire X ℂ :=
    funext fun _ => if_congr e.injective.eq_iff rfl rfl
  change (Layout.wire a b Y).Res (wire Y ℂ) (.wire a b X) (wire X ℂ)
  exact eq ▸ Layout.res_pull (wire Y ℂ) hf
lemma IsPrice.edge_compare (hv : IsPrice Tx v)
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (a b : S) (n k : ℕ) (h : n * bits X ≤ k * bits Y) :
    n * v (ray m (Raw.edge a b X).obj) ≤ k * v (ray m (Raw.edge a b Y).obj) := by
  simp only [← hv.pow, ← ray_pow (Raw.edge_allowed a b), Raw.edge_pow]
  exact hv.mono (.edge_mono _ _ (by simpa only [bits_fun, Nat.card_fin]))
variable [Fintype S] [Nonempty S]
lemma IsPrice.edge (hv : IsPrice Tx v) (a b : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.edge a b X).obj) = distOf v a b * bits X := by
  unfold distOf
  rw [mul_comm]
  apply le_antisymm <;> apply le_of_amortized (v (ray m (Raw.edge a b (Fin 2)).obj)) <;>
    intro n hn
  · refine (hv.edge_compare a b n ⌈n * bits X⌉₊ (Y := Fin 2) ?_).trans ?_
    · rw [bits_fin_two, mul_one]
      exact Nat.le_ceil _
    rw [← mul_assoc, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _))).le
      (hv.nonneg tx_compatible _)
  · rw [← mul_assoc]
    refine le_trans ?_ (add_le_add_left (hv.edge_compare a b ⌊n * bits X⌋₊ n
      (X := Fin 2) (by
        rw [bits_fin_two, mul_one]
        exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)))) _)
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (hv.nonneg tx_compatible _)
lemma IsPrice.star_price (hv : IsPrice Tx v) (a : S) (X : Type) [Finite X] [Nonempty X] :
    v (ray m (Raw.star a X).obj) = (∑ b, distOf v a b) * bits X := by
  rw [Raw.star_obj, ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge, Finset.sum_mul]
lemma card_small_of_rate (d n : ℕ) (hd : 0 < d) (hn : 2 * d ≤ n) (X : Type) [Fintype X]
    (h : (Fintype.card X : ℝ) ≤ (2:ℝ) ^ ((2 * d : ℝ)⁻¹ * n)) : Nat.card X ≤ 2 ^ (n / d) := by
  rw [Nat.card_eq_fintype_card, ← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast]
  refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [inv_mul_le_iff₀ (by positivity)]
  norm_cast
  rw [mul_assoc]
  have := Nat.div_add_mod n d
  have := Nat.mod_lt n hd
  omega
omit [Nonempty S] in
lemma Realizes.sum_mux (a : S)
    [Finite X] (L : Layout S X) [Fintype I] [Nonempty I]
    (U : I → X → ℂ) (hU : ∀ i, U i ≠ 0)
    (P : I → Prop) [DecidablePred P] (i : I)
    (h : ∀ j, P j →
     (Raw.of L _ (hU i)).obj = (Raw.of L _ (hU j)).obj) :
    Realizes ((Raw.of L _ (hU i)).prod (Raw.star a I)) L 0
      (fun x => ∑ j, if P j then U j x else 0) := by
  classical
  let := Fintype.ofFinite X
  have hex (j) : ∃ e : X ≃ X, L.Local L e ∧ (P j → ∀ x, U i x = U j (e x)) := by
    by_cases hj : P j
    · obtain ⟨e, hl, he⟩ := Raw.obj_eq.mp (h _ hj)
      exact ⟨e, hl, fun _ => he⟩
    exact ⟨Equiv.refl _, L.local_id, fun g => (hj g).elim⟩
  choose e hl he using hex
  refine (mux a _ hl (fun j => if P j then 1 else 0) (by intro; split <;> simp)).congr ?_
  intro x
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · rw [Finset.sum_eq_single ((e j).symm x)]
    · simpa only [Equiv.apply_symm_apply, hj, ite_true, mul_one, eq_self_iff_true] using
        he j hj ((e j).symm x)
    · intro b _ hb
      apply if_neg
      intro hb'
      exact hb ((e j).injective (hb'.trans ((e j).apply_symm_apply x).symm))
    · simp
  · simp [hj]
public def summands [Finite X] (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0) :
    Basket S .strict I where
  letter i := (Raw.of L _ (hT i)).obj
  allowed _ := Obj.allowed_strict _
  weight _ := 1
  pos _ := one_pos
omit [Nonempty S] in
lemma Tx.ordinary_sum [Finite X] [Fintype I] [Nonempty I]
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) (a : S) :
    Tx (ray .strict (Raw.of L _ hs).obj)
      ((summands L T hT).traj * ray .strict (Raw.star a I).obj) := by
  classical
  intro p d hd
  refine ⟨0, ?_⟩
  have hpos : 0 < (2 * (d:ℝ))⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (2 * d), eventually_bits_types I hpos] with n hn hbits
  rw [zero_mul, ray_atN (Obj.allowed_strict _), ← Raw.power_obj]
  apply Play.singleton
  let r i := Raw.of L _ (hT i)
  let R (f : Fin n → I) := Raw.pi (fun j => r (f j))
  let U (f : Fin n → I) : (Fin n → X) → ℂ := (R f).val
  refine ⟨I → Fin (n + 1), inferInstance,
    (fun c x => ∑ f, if wordType f = c then U f x else 0),
    card_small_of_rate d n hd hn _ ((bits_le_iff _ _).mp hbits), fun c => ?_, ?_⟩
  · let f := Classical.epsilon (fun f => wordType f = c)
    refine ⟨(R f).prod (Raw.star a (Fin n → I)), ?_, Realizes.sum_mux a (L.pow n) U
      (fun g => (R g).ne_zero) (fun g => wordType g = c) f ?_⟩
    · rw [Raw.prod_obj, Traj.mul_atN, ray_atN (Obj.allowed_strict _), Raw.star_pow]
      refine Set.mul_mem_mul ?_ (Set.mem_singleton _)
      unfold R
      rw [Raw.pi_obj]
      apply (summands L T hT).menu_mono _ ((summands L T hT).word_mem Finset.univ f)
      simp [summands]
    · intro g hg
      have hf : wordType f = c := Classical.epsilon_spec (p := fun f => wordType f = c) ⟨g, hg⟩
      obtain ⟨e, he⟩ := perm_of_wordType_eq (hf.trans hg.symm)
      change (R f).obj = (R g).obj
      simp only [R, Raw.pi_obj]
      exact Fintype.prod_equiv e _ _ (fun j => by rw [he])
  · intro x
    change ∏ j, (∑ i, T i) (x j) = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
    exact Fintype.prod_sum _
public def charge (v : Traj S m → ℝ) : ℝ :=
  ∑ b, distOf v (Classical.arbitrary S) b
lemma IsPrice.charge_nonneg (hv : IsPrice Tx v) : 0 ≤ charge v :=
  Finset.sum_nonneg (fun _ _ => hv.nonneg tx_compatible _)
section Strict
variable {w : Traj S .strict → ℝ}
open Classical in
public def valOf (w : Traj S .strict → ℝ) [Finite X] (L : Layout S X) (T : X → ℂ) : ℝ :=
  if h : T ≠ 0 then w (ray .strict (Raw.of L T h).obj) else 0
omit [Fintype S] [Nonempty S] in
lemma valOf_ne [Finite X] (L : Layout S X) {T : X → ℂ} (h : T ≠ 0) :
    valOf w L T = w (ray .strict (Raw.of L T h).obj) :=
  dif_pos h
omit [Fintype S] [Nonempty S] in
lemma valOf_raw (r : Raw S) :
    valOf w r.lay r.val = w (ray .strict r.obj) :=
  valOf_ne _ r.ne_zero
lemma IsPrice.sum_nonzero [Finite X] [Fintype I] [Nonempty I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) {p : ℝ}
    (h : ∀ i, valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * bits I := by
  simp only [valOf_ne _ (hT _)] at h
  rw [valOf_ne _ hs]
  refine (hw.mono (.ordinary_sum L T hT hs (Classical.arbitrary _))).trans ?_
  rw [hw.mul, hw.star_price]
  refine add_le_add ((summands L T hT).price_le hw ?_ ?_) le_rfl
  · exact (hw.nonneg tx_compatible _).trans (h (Classical.arbitrary I))
  · intro i
    change _ ≤ 1 * p
    rw [one_mul]
    exact h i
lemma IsPrice.sum_val [Finite X] [Fintype I] (hw : IsPrice Tx w)
    (L : Layout S X) (T : I → X → ℂ) (hs : ∑ i, T i ≠ 0) {p e : ℝ}
    (hc : (Fintype.card I : ℝ) ≤ (2:ℝ) ^ e)
    (h : ∀ i, T i ≠ 0 → valOf w L (T i) ≤ p) :
    valOf w L (∑ i, T i) ≤ p + charge w * e := by
  classical
  let J := {i // T i ≠ 0}
  have eq : ∑ i : J, T i = ∑ i, T i :=
    Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
      (fun i hi => not_not.mp (fun g => hi ⟨⟨i, g⟩, rfl⟩)) (fun _ => rfl)
  rw [← eq] at hs ⊢
  have : Nonempty J := not_isEmpty_iff.mp (fun _ => hs (Fintype.sum_empty _))
  refine (hw.sum_nonzero L _ (fun i => i.property) hs
    (fun i => h i i.property)).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left ((bits_le_iff _ _).mpr ?_) hw.charge_nonneg
  exact (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hc
omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_res [Finite X] [Finite Y]
    {L : Layout S X} {T} {M : Layout S Y} {U}
    (hw : IsPrice Tx w) (hU : U ≠ 0) (h : L.Res T M U) :
    valOf w M U ≤ valOf w L T := by
  have hT : T ≠ 0 := by
    rintro rfl
    obtain ⟨F, _, he⟩ := h
    exact hU (funext (fun y => by simp [he]))
  rw [valOf_ne _ hU, valOf_ne _ hT]
  exact hw.mono (.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _) h)
omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_pow [Finite X] (hw : IsPrice Tx w)
    (L : Layout S X) {T : X → ℂ} (hT : T ≠ 0) (n : ℕ) :
    valOf w (L.pow n) (tpow T n) = n * valOf w L T :=
  (valOf_raw ((Raw.of L T hT).power n)).trans (by
    rw [Raw.power_obj, ray_pow (Obj.allowed_strict _), hw.pow, valOf_ne _ hT])
public def logPrice (hw : IsPrice Tx w) : LogPrice S where
  val := valOf w
  d := distOf w
  penalty := charge w
  penalty_nonneg := hw.charge_nonneg
  restriction := hw.val_res
  prod L M _ _ hT hU :=
    (valOf_raw ((Raw.of L _ hT).prod (Raw.of M _ hU))).trans (by
      rw [Raw.prod_obj, ray_mul (Obj.allowed_strict _) (Obj.allowed_strict _), hw.mul,
        valOf_ne _ hT, valOf_ne _ hU])
  pow := hw.val_pow
  wire a b X _ _ := (valOf_raw (Raw.edge a b X)).trans (hw.edge a b X)
  add L T U hT hU h := by
    let V (i : Bool) := if i then T else U
    have hv : ∀ i, V i ≠ 0 := by
      rintro (_|_)
      · exact hU
      · exact hT
    have he : ∑ i, V i = T + U := by simp [V]
    rw [← he] at h ⊢
    rw [← mul_one (charge _), ← bits_bool]
    apply hw.sum_nonzero L V hv h
    rintro (_|_)
    · exact le_max_right _ _
    · exact le_max_left _ _
end Strict
lemma IsPrice.wireLaws [PriceGeometry] (hv : IsPrice Tx v) : WireLaws (distOf v) := by
  cases m with
  | strict => exact PriceGeometry.laws (logPrice hv)
  | mod =>
    obtain ⟨w, hw, he⟩ := hv.extend_strict
    have eq : distOf v = distOf w := by
      funext a b
      dsimp only [distOf]
      rw [← he, lift_ray (Raw.edge_allowed a b)]
    rw [eq]
    exact PriceGeometry.laws (logPrice hw)
lemma closed_distOf (P : (Traj S m → ℝ) → Prop) (hP : IsClosed {v|P v}) :
    IsClosed {d | ∃ v, IsPrice Tx v ∧ P v ∧ distOf v = d} := by
  refine isClosed_of_closure_subset fun d hd => ?_
  let a := Classical.arbitrary S
  let g (d : Distance S) := ∑ b, d a b
  let R := g d + 1
  have ho : IsOpen {d' | g d' < R} :=
    isOpen_lt (continuous_finsetSum _ fun b _ => (continuous_apply b).comp
      (continuous_apply a)) continuous_const
  let K := {v | IsPrice Tx v ∧ v (ray m (Raw.star a (Fin 2)).obj) ≤ R} ∩ {v | P v}
  have hk : IsCompact K := (tx_compatible.isCompact_price (star_unit a) R).inter_right hP
  have hc : IsClosed (distOf '' K) := (hk.image (continuous_pi fun _ =>
    continuous_pi fun _ => continuous_apply _)).isClosed
  have hi : d ∈ distOf '' K := by
    refine closure_minimal ?_ hc (ho.inter_closure ⟨lt_add_one (g d), hd⟩)
    rintro _ ⟨h, v, hv, hp, rfl⟩
    refine ⟨v, ⟨⟨hv, ?_⟩, hp⟩, rfl⟩
    rw [hv.star_price, bits_fin_two, mul_one]
    exact le_of_lt h
  obtain ⟨v, ⟨⟨hv, _⟩, hp⟩, eq⟩ := hi
  exact ⟨v, hv, hp, eq⟩
section Geometry
variable [PriceGeometry]
lemma IsPrice.insert (hv : IsPrice Tx v) (a b : S) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map some x) = v x) ∧
      (distOf w).pull some = distOf v ∧ Between (distOf w) (some a) (some b) none t := by
  obtain ⟨w, hw, he, h⟩ := hv.site_extend some (fun x => x.getD a) (fun x => x.getD b)
    rfl rfl ht
  have eq : (distOf w).pull some = distOf v := by rw [← distOf_pull, funext he]
  refine ⟨w, hw, he, eq, ?_⟩
  have hd (x y) : distOf w x y ≤
      (1-t) * distOf v (x.getD a) (y.getD a) + t * distOf v (x.getD b) (y.getD b) := by
    apply (h _).trans
    rw [map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge,
      map_ray (Raw.edge_allowed x y), ← Raw.map_obj, Raw.map_edge]
    exact le_rfl
  have l := hd (some a) none
  have r := hd none (some b)
  simp only [Option.getD_some, Option.getD_none, hv.wireLaws.self, mul_zero,
    add_zero, zero_add] at l r
  have he' : distOf v a b = distOf w (some a) (some b) := congrFun (congrFun eq.symm a) b
  rw [he'] at l r
  have tri := hw.wireLaws.triangle (some a) none (some b)
  constructor <;> linarith only [l, r, tri]
public def wireFamily (m : Mode) : Family where
  good {S} _ _ d := ∃ v : Traj S m → ℝ, IsPrice Tx v ∧ distOf v = d
  closed S _ _ := by
    simpa only [true_and] using closed_distOf
      (fun _ : Traj S m → ℝ => True) isClosed_univ
  pull := by
    rintro _ _ _ _ _ _ _ ⟨v, hv, rfl⟩ f
    exact ⟨_, hv.comap f, distOf_pull f⟩
  smul := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ _ hs
    exact ⟨_, hv.scale hs.le, rfl⟩
  insert := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩ a b _ ht
    obtain ⟨w, hw, _, he, hb⟩ := hv.insert a b ht
    exact ⟨_, ⟨w, hw, rfl⟩, he, hb⟩
  laws := by
    rintro _ _ _ _ ⟨v, hv, rfl⟩
    exact hv.wireLaws
public def pin (v : Traj S m → ℝ) : Constraint (wireFamily m) S where
  holds f d := ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧ distOf w = d
  closed f := closed_distOf (fun w => ∀ x, w (Traj.map f x) = v x) (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_eq (continuous_apply _) continuous_const))
  good := by
    rintro _ _ _ _ _ ⟨w, hw, _, rfl⟩
    exact ⟨w, hw, rfl⟩
  pull := by
    rintro _ _ _ _ _ _ _ f _ ⟨w, hw, he, rfl⟩
    exact ⟨_, hw.comap f, (fun x => by rw [Traj.map_map, he]), distOf_pull f⟩
  insert := by
    rintro _ _ _ _ _ ⟨w, hw, he, rfl⟩ a b _ ht
    obtain ⟨w', hw', he', hr, hb⟩ := hw.insert a b ht
    exact ⟨_, ⟨w', hw', (fun x => by rw [← Traj.map_map, he', he]), rfl⟩, hr, hb⟩
variable [MetricResults]
lemma IsPrice.extend_plane (hv : IsPrice Tx v) [Fintype S'] [Nonempty S']
    (f : S → S') (hf : Function.Injective f) (p : S' → Plane)
    {s : ℝ} (hs : 0 ≤ s) (hd : ∀ a b, distOf v a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ w, IsPrice Tx w ∧ (∀ x, w (Traj.map f x) = v x) ∧
      ∀ a b, distOf w a b ≤ s * dist (p a) (p b) := by
  have h : (pin v).holds id (distOf v) := ⟨v, hv, (fun x => by rw [Traj.map_id]), rfl⟩
  obtain ⟨_, ⟨w, hw, he, rfl⟩, _, hg⟩ := MetricResults.extend _ (pin v) h f hf p hs hd
  exact ⟨w, hw, he, hg⟩
end Geometry
public abbrev Raw.wires (W : Wires S') : Raw S' :=
  .pi fun i => .edge (W.src i) (W.dst i) (W.alphabet i)
lemma Raw.wires_allowed (W : Wires S') : (Raw.wires W).obj.Allowed m := by
  rw [Raw.wires, Raw.pi_obj]
  exact Obj.allowed_prod _ (fun _ => Raw.edge_allowed _ _)
lemma IsPrice.wires_map (hv : IsPrice Tx v) (W : Wires S') (f : S' → S) :
    v (ray m ((Raw.wires W).map f).obj) =
      ∑ i, distOf v (f (W.src i)) (f (W.dst i)) * bits (W.alphabet i) := by
  rw [Raw.map_obj, Raw.wires, Raw.pi_obj, map_prod]
  simp only [← Raw.map_obj, Raw.map_edge]
  rw [ray_prod _ (fun _ => Raw.edge_allowed _ _), hv.prod]
  simp only [hv.edge]
public def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst
lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)
lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩
lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩
lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩
variable [PriceGeometry] [MetricResults] {w : Traj S .strict → ℝ} {p : S → Plane}
variable {s : ℝ} (hw : IsPrice Tx w) (hp : Function.Injective p) (hs : 0 ≤ s)
  (hd : ∀ a b, distOf w a b ≤ s * dist (p a) (p b))
include hw hp hs hd
variable [Finite X] {L : Layout S X} {T : X → ℂ} {c : ℝ}
lemma IsPrice.val_supply (hT : T ≠ 0) (h : Supply (L.map p) T c) :
    valOf w L T ≤ s * c := by
  obtain ⟨W, hcost, hres⟩ := h
  obtain ⟨J, _, _, q, r, _, hr⟩ := finite_sites _ ((endpoints_finite W).union (Set.finite_range p))
  let f := r ∘ p
  have hf (x) : q (f x) = p x := hr _ (.inr ⟨_, rfl⟩)
  have hi : Function.Injective f :=
    fun _ _ g => hp (by rw [← hf, ← hf, g])
  obtain ⟨u, hu, he, hg⟩ := hw.extend_plane f hi q hs (by simp_rw [hf]; exact hd)
  have hx : Tx (ray .strict ((Raw.of L _ hT).map f).obj)
      (ray .strict ((Raw.wires W).map r).obj) := by
    apply Tx.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _)
    have hk := hres.map r
    rw [← Layout.map_comp] at hk
    exact hk
  rw [valOf_ne _ hT, ← he, map_ray (Obj.allowed_strict _), ← Raw.map_obj]
  refine (hu.mono hx).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hcost hs))
  rw [hu.wires_map, Wires.cost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((hg _ _).trans ?_) (bits_nonneg _)
  rw [hr _ (.inl (src_mem W i)), hr _ (.inl (dst_mem W i))]
theorem IsPrice.val_tp (hT : T ≠ 0) (h : TP (L.map p) T c) :
    valOf w L T ≤ s * c := by
  have step (ε : ℝ) (hε : 0 < ε) : valOf w L T ≤ s * (c+ε) + charge w * ε := by
    obtain ⟨n, ⟨I, _, U, hc, hU, he⟩, hn⟩ := ((h ε hε).and (eventually_gt_atTop 0)).exists
    have hne : ∑ i, U i ≠ 0 := he ▸ ((Raw.of L _ hT).power n).ne_zero
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), mul_comm,
      ← hw.val_pow L hT, he, add_mul, mul_assoc, mul_assoc]
    refine hw.sum_val (L.pow n) U hne hc (fun i hi => hw.val_supply hp hs hd hi ?_)
    rw [Layout.pow, Layout.map_pi]
    exact hU i
  refine le_of_amortized (s + charge w) (fun k hk => ?_)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_left (step _ (inv_pos.mpr hk')) hk'.le).trans ?_
  exact le_of_eq (by field_simp; ring)
end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Tensor.Robust.Grid ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
variable {R : ℕ}
public inductive Leg
  | a | b | c
public inductive Side
  | h | v | d
public inductive Tag
  | h | v | upper | lower
  deriving DecidableEq
public instance : Fintype Tag where
  elems := {.h, .v, .upper, .lower}
  complete x := by cases x <;> decide
public abbrev Point := ℕ × ℕ
public def shift (p : Point) : Point := (p.1, p.2 + 1)
public def up (c : Cell R) : Leg → Point
  | .a => (c.1.val, c.2.val + 1)
  | .b => (c.1.val + 1, c.2.val + 1)
  | .c => (c.1.val + 1, c.2.val + 2)
public def neighbor (c : Cell R) : Side → Cell (R+1)
  | .h => (c.1.castSucc, c.2.castSucc)
  | .v => (c.1.succ, c.2.succ)
  | .d => (c.1.castSucc, c.2.succ)
public abbrev Down (R : ℕ) := { d : Cell (R+1) // ∃ c s, neighbor c s = d }
public def opp (c : Cell R) (s : Side) : Down R := ⟨_, c, s, rfl⟩
public def down (d : Down R) : Leg → Point
  | .a => (d.val.1.val, d.val.2.val)
  | .b => (d.val.1.val, d.val.2.val + 1)
  | .c => (d.val.1.val + 1, d.val.2.val + 1)
public def Side.pos : Side → Bool → Leg
  | .h => fun b => if b then .b else .a
  | .v => fun b => if b then .c else .b
  | .d => fun b => if b then .c else .a
public def Side.neg : Side → Bool → Leg
  | .h => fun b => if b then .c else .b
  | .v => fun b => if b then .b else .a
  | .d => fun b => if b then .c else .a
theorem edge (c : Cell R) (s : Side) (b : Bool) :
    up c (s.pos b) = down (opp c s) (s.neg b) := by
  cases s <;> cases b <;> rfl
public def Tag.side : Tag → Side
  | .h => .h
  | .v => .v
  | .upper | .lower => .d
public abbrev Line (R : ℕ) := Fin R × Tag
namespace Line
public def side (p : Line R) := p.2.side
public def len : Line R → ℕ
  | (_, .h) | (_, .v) => R
  | (k, .upper) => R - k.val
  | (k, .lower) => k.val
public def coord : Line R → ℕ → Point
  | (k, .h), n => (n, k.val)
  | (k, .v), n => (k.val + 1, n)
  | (k, .upper), n => (n, k.val + n)
  | (k, .lower), n => (R - k.val + n, n)
theorem bounds (p : Line R) {n : ℕ} (hn : n ≤ p.len) :
    (p.coord n).1 ≤ R ∧ (p.coord n).2 ≤ R := by
  rcases p with ⟨k, _|_|_|_⟩ <;> simp only [len, coord] at * <;> omega
public def cell : (p : Line R) → Fin p.len → Cell R
  | (k, .h), i => (i, k)
  | (k, .v), i => (k, i)
  | (k, .upper), i =>
      have : i.val < R - k.val := i.isLt
      (⟨i.val, by omega⟩, ⟨k.val + i.val, by omega⟩)
  | (k, .lower), i =>
      have : i.val < k.val := i.isLt
      (⟨R - k.val + i.val, by omega⟩, ⟨i.val, by omega⟩)
public def endpoint {n : ℕ} (i : Fin n) : Bool → Fin (n + 1)
  | false => i.castSucc
  | true => i.succ
theorem step (p : Line R) (i : Fin p.len) (b : Bool) :
    shift (p.coord (endpoint i b)) = up (p.cell i) (p.side.pos b) := by
  rcases p with ⟨k, _|_|_|_⟩ <;> cases b <;> rfl
theorem cover (c : Cell R) (s : Side) :
    ∃ (p : Line R) (i : Fin p.len), p.cell i = c ∧ p.side = s := by
  rcases c with ⟨a, b⟩
  cases s with
  | h => exact ⟨(b, .h), a, rfl, rfl⟩
  | v => exact ⟨(a, .v), b, rfl, rfl⟩
  | d =>
    by_cases h : a.val ≤ b.val
    · let k : Fin R := ⟨b.val - a.val, by omega⟩
      refine ⟨(k, .upper), ⟨a.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
    · let k : Fin R := ⟨R + b.val - a.val, by omega⟩
      refine ⟨(k, .lower), ⟨b.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
public def idx : Line R → ℕ
  | (k, .h) | (k, .v) | (k, .lower) => k.val
  | (k, .upper) => R + k.val
theorem key_injective : Function.Injective (fun p : Line R => (p.side, p.idx)) := by
  rintro ⟨k, _|_|_|_⟩ ⟨j, _|_|_|_⟩ <;>
    simp [side, idx, Tag.side] <;> omega
end Line
public def intercept (c : Cell R) : Side → ℕ
  | .h => c.2.val
  | .v => c.1.val
  | .d => R + c.2.val - c.1.val
theorem Line.intercept_cell (p : Line R) (i : Fin p.len) :
    intercept (p.cell i) p.side = p.idx := by
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp [cell, side, Tag.side, intercept, idx] <;> omega
variable {A : Type}
public def origin [NeZero R] : Cell R := (0, 0)
theorem integrate [NeZero R] [AddCommGroup A] (w : Line R → A) :
    ∃ (u : Cell R → A) (v : Down R → A), u origin = 0 ∧
      ∀ (p : Line R) (i : Fin p.len),
        u (p.cell i) - v (opp (p.cell i) p.side) = w p := by
  let f := Function.extend (fun p : Line R => (p.side, p.idx)) w (fun _ => 0)
  let F (s : Side) (n : ℕ) := ∑ i ∈ Finset.range n, f (s, i)
  have shiftF (s n) : F s (n + 1) = F s n + f (s, n) :=
    Finset.sum_range_succ _ _
  let u (c : Cell R) :=
    F .h (c.2.val + 1) - F .v c.1.val - F .d (intercept c .d)
  let v (d : Down R) :=
    F .h d.val.2.val - F .v d.val.1.val -
      F .d (R + d.val.2.val - d.val.1.val)
  have huv (c : Cell R) (s : Side) :
      u c - v (opp c s) = f (s, intercept c s) := by
    cases s <;> simp only [u, v, opp, neighbor, intercept, Fin.val_castSucc, Fin.val_succ]
    · rw [shiftF]
      abel
    · rw [shiftF .v, ← add_assoc R, Nat.add_sub_add_right]
      abel
    · rw [show R + (c.2.val + 1) - c.1.val = R + c.2.val - c.1.val + 1 by omega, shiftF .d]
      abel
  refine ⟨fun c => u c - u origin, fun d => v d - u origin, sub_self _, ?_⟩
  intro p i
  rw [sub_sub_sub_cancel_right, huv, Line.intercept_cell]
  exact Line.key_injective.extend_apply ..
theorem rigid [NeZero R] (u : Cell R → A) (v : Down R → A)
    (he : ∀ (p : Line R) (i : Fin p.len),
      u (p.cell i) = v (opp (p.cell i) p.side)) :
    (∀ c, u c = u origin) ∧ (∀ d, v d = u origin) := by
  have h (c s) : u c = v (opp c s) := by
    obtain ⟨p, i, rfl, rfl⟩ := Line.cover c s
    exact he p i
  suffices hu : ∀ c, u c = u origin by
    refine ⟨hu, ?_⟩
    rintro ⟨d, c, s, rfl⟩
    exact (h c s).symm.trans (hu c)
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    rintro ⟨i, j⟩
    induction i using Fin.induction with
    | succ i ih =>
      rw [← ih, h _ .d, h (_, _) .v]
      rfl
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        rw [← ih, h _ .h, h (_, _) .d]
        rfl
public abbrev Tri (A : Type) := A × A × A
public def Leg.read : Leg → Tri A → A
  | .a => Prod.fst
  | .b => fun t => t.2.1
  | .c => fun t => t.2.2
public def diag (x : A) : Tri A := (x, x, x)
theorem read_diag (l : Leg) (x : A) : l.read (diag x) = x := by cases l <;> rfl
theorem Leg.read_sub [Sub A] (l : Leg) (x y : Tri A) :
    l.read (x - y) = l.read x - l.read y := by cases l <;> rfl
public def Diagonal (t : Tri A) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2
theorem Diagonal.diag_fst {t : Tri A} (h : Diagonal t) : diag t.1 = t :=
  Prod.ext rfl (Prod.ext h.1 h.2)
theorem Diagonal.read {t : Tri A} (h : Diagonal t) (l : Leg) :
    l.read t = t.1 :=
  (congrArg l.read h.diag_fst).symm.trans (read_diag l _)
theorem Diagonal.sub [Sub A] {t t' : Tri A} (h : Diagonal t) (h' : Diagonal t') :
    Diagonal (t - t') :=
  ⟨congrArg₂ _ h.1 h'.1, congrArg₂ _ h.2 h'.2⟩
public abbrev Input (R : ℕ) (A : Type) := Cell R → Tri A
public abbrev Output (R : ℕ) (A : Type) := Fin R → Tag → A × A
public abbrev Aux (R : ℕ) (A : Type) :=
  (Down R → Tri A) × (∀ p : Line R, Fin (p.len + 1) → A)
public def Ideal (x : Input R A) : Prop := ∀ c, Diagonal (x c)
public def Paired (z : Output R A) : Prop := ∀ k t, (z k t).1 = (z k t).2
variable [AddCommGroup A] [NeZero R]
public def Match (x : Input R A) (a : Aux R A) (p : Line R) (i : Fin p.len) (b : Bool) :
    Prop :=
  a.2 p (Line.endpoint i b) =
    (p.side.pos b).read (x (p.cell i)) -
      (p.side.neg b).read (a.1 (opp (p.cell i) p.side))
public def Valid (x : Input R A) (z : Output R A) (a : Aux R A) : Prop :=
  ((x origin).1 = 0 ∧ ∀ p i b, Match x a p i b) ∧
  (∀ d, Diagonal (a.1 d)) ∧
  ∀ p : Line R, (z p.1 p.2).1 = a.2 p 0 ∧ (z p.1 p.2).2 = a.2 p (Fin.last _)
namespace Valid
variable {x x' : Input R A} {z z' : Output R A} {a a' : Aux R A}
theorem sub (h : Valid x z a) (h' : Valid x' z' a') :
    Valid (x - x') (z - z') (a - a') := by
  refine ⟨⟨?_, ?_⟩, fun d => (h.2.1 d).sub (h'.2.1 d), fun p =>
    ⟨congrArg₂ _ (h.2.2 p).1 (h'.2.2 p).1, congrArg₂ _ (h.2.2 p).2 (h'.2.2 p).2⟩⟩
  · exact sub_eq_zero.mpr (h.1.1.trans h'.1.1.symm)
  · intro p i b
    have m := h.1.2 p i b
    have m' := h'.1.2 p i b
    unfold Match at *
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Leg.read_sub, m, m']
    abel
theorem step (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (i : Fin p.len) (b : Bool) :
    a.2 p (Line.endpoint i b) =
      (x (p.cell i)).1 - (a.1 (opp (p.cell i) p.side)).1 := by
  have m := h.1.2 p i b
  rw [Match, (hx _).read, (h.2.1 _).read] at m
  exact m
theorem signal (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (j : Fin (p.len + 1)) :
    a.2 p j = (z p.1 p.2).1 :=
  Fin.induction (h.2.2 p).1.symm
    (fun i ih => (h.step hx p i true).trans ((h.step hx p i false).symm.trans ih))
    j
theorem sound (h : Valid x z a) (hx : Ideal x) : Paired z :=
  fun k t => ((h.2.2 (k, t)).2.trans (h.signal hx _ _)).symm
theorem ker (h : Valid x 0 a) (hx : Ideal x) : x = 0 ∧ a = 0 := by
  obtain ⟨hu, hv⟩ := rigid (fun c => (x c).1) (fun d => (a.1 d).1) fun p i =>
    sub_eq_zero.mp ((h.step hx p i false).symm.trans (h.signal hx p _))
  refine ⟨?_, Prod.ext ?_ (funext fun p => funext fun j => h.signal hx p j)⟩
  · funext c
    rw [← (hx c).diag_fst, hu, h.1.1]
    rfl
  · funext d
    rw [← (h.2.1 d).diag_fst, hv, h.1.1]
    rfl
theorem complete (hz : Paired z) : ∃ x a, Ideal x ∧ Valid x z a := by
  let w (p : Line R) := (z p.1 p.2).1
  obtain ⟨u, v, hpin, huv⟩ := integrate w
  refine ⟨fun c => diag (u c), (fun d => diag (v d), fun p _ => w p),
    (fun _ => ⟨rfl, rfl⟩), ⟨hpin, ?_⟩, (fun _ => ⟨rfl, rfl⟩),
    fun p => ⟨rfl, (hz p.1 p.2).symm⟩⟩
  intro p i b
  simp only [Match, read_diag, huv]
end Valid
end OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.UltraDisk ===
section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
variable {k : Type} [Field k] {L : Line k} {A : Cover L}
open PowerSeries
namespace UltraDisk
section
noncomputable local instance _linst_75e7_etale_poly_1 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (A : OAI.NumberTheory.Transcendence.Curves.Cover L), Algebra.Etale.{0, 0} (Polynomial.{0} k) A.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.etale_poly
open scoped Polynomial
variable {F : Type} [Field F]
@[local simp] theorem rescale_C0 (s a : F) : rescale s (C a) = C a := by
  ext i
  by_cases h : i = 0 <;> simp [coeff_rescale, coeff_C, h]
@[local simp] theorem rescale_zero (s : F) (f : F⟦X⟧) :
    constantCoeff (rescale s f) = constantCoeff f := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul]
theorem rescale_id {τ : k →+* F} {y : F} (p : A.Fiber τ y)
    (t : F →+* F⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
    (hk : ∀ c, t (τ c) = C (τ c))
    {s : F} (hy : t y = C y + C s * X)
    (i : ℕ) (x : A) :
    coeff i (t (p.val x)) = s ^ i * p.val (A.hasse i x) := by
  rw [← coeff_taylor, ← coeff_rescale]
  suffices t.comp p.val.toRingHom = (rescale s).comp (A.taylor p.val).toRingHom from
    congrArg _ (DFunLike.congr_fun this x)
  refine Taylor.ext k[X] ?_ (fun _ => by simp [ht])
  apply DFunLike.congr_fun (f := (t.comp p.val.toRingHom).comp (algebraMap k[X] A))
    (g := ((rescale s).comp (A.taylor p.val).toRingHom).comp (algebraMap k[X] A))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp [hk]
  · simp only [RingHom.comp_apply, ← t_eq, Sol.coe_toRingHom]
    have h : p.val A.t = y := p.property
    rw [h, hy, taylor_t, p.property]
    simp [rescale_X]
end
variable {g : ℕ} (hg : A.SplittingBudget g)
section Field
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
  {τ : k →+* K} {s y : K}
  (t : K →+* K⟦X⟧) (ht : ∀ a, constantCoeff (t a) = a)
  (hb : ∀ i a, ‖coeff i (t a)‖ ≤ ‖a‖)
  (hk : ∀ c, t (τ c) = C (τ c))
  (hy : t y = C y + C s * X)
include ht hb hk hy
theorem field_aux
    {F : Type} [NormedField F] [IsUltrametricDist F] [NormedAlgebra K F]
    [FiniteDimensional K F] (d : Module.finrank K F ∣ g)
    (p : A.FiberOver τ y F) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  obtain ⟨f,hf,he,h⟩ := Ultrametric.lift_norm t ht hb d
  have b := h i (p.val x)
  rw [rescale_id p f hf _ (s := algebraMap K F s)] at b
  · simpa only [mul_pow, norm_mul, norm_pow, norm_algebraMap',
      ← map_natCast (algebraMap K F) g, mul_comm, mul_left_comm, mul_assoc] using b
  · simp [he,hy]
  · intro c
    rw [RingHom.comp_apply, he, hk]
    simp
include hg in
theorem field_bound (hd : L.d.eval₂ τ y ≠ 0)
    {E : Type} [NormedField E] [IsUltrametricDist E] [NormedAlgebra K E] [IsAlgClosed E]
    (p : A.FiberOver τ y E) (i : ℕ) (x : A) :
    ‖p.val (A.hasse i x)‖ * (‖s‖ * ‖(g : K)‖ ^ 2) ^ i ≤ ‖p.val x‖ := by
  have d : Module.finrank K (A.fiberField τ y E) ∣ g := by
    rcases hg with ⟨T,h,hT,rfl⟩ | rfl
    · exact h.finrank_fiberField_dvd τ y E hT hd
    · exact A.finrank_fiberField_dvd_factorial ..
  exact field_aux t ht hb hk hy d (lowerFiberOver p) i x
end Field
variable [CharZero k]
  {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {R : ℝ}
  (hR : 0 < R) (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
open DiskEstimates
include hg hd
include hR in
theorem cauchy {x : A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M)
    (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * (R * ‖(g : Ω)‖ ^ 2) ^ i ≤ M := by
  rw [coeff_taylor]
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hgp : 0 < ‖(g : Ω)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hg.ne_zero)
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul
      ((Filter.tendsto_id.mul_const _).pow _)) tendsto_const_nhds
  apply (frequently_norm Ω hR).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  obtain ⟨K,_,_,_,σ,z,hz,hσ,hden⟩ := Gauss.exists_completedGauss
    (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs (NormedField.exists_one_lt_norm Ω)
  change ∀ a, ‖σ a‖ = ‖a‖ at hσ
  let y := σ c + σ s * z
  have hk := ReadsDisk.scaled (ι := ι) hσ hz c hs
  have : CharZero K := charZero_of_injective_ringHom σ.injective
  obtain ⟨E,_,_,_,_,_,-⟩ := Gauss.exists_closure K
  have he : ReadsDisk ι c ‖s‖ ((algebraMap K E).comp (σ.comp ι)) (algebraMap K E y) := by
    rw [show y = _ from rfl, map_add, map_mul]
    exact ReadsDisk.scaled (by simp [hσ]) (hz.map _ (norm_algebraMap' E)) c hs
  have ht : 0 < (‖s‖ * ‖(g : Ω)‖ ^ 2) ^ i := by positivity
  refine (le_div_iff₀ ht).mp
    ((he.bound_iff hs' hd _ (div_nonneg hM ht.le)).mpr ?_ p.val (by simp [p.property]))
  intro q
  rw [le_div_iff₀ ht]
  refine le_trans ?_ ((he.bound_iff hs' hd _ hM).mp
    (fun p hp => h p (hp.trans_lt hs')) q)
  obtain ⟨t,h0,hb,hk',hz'⟩ := hz.exists_taylor hden
  rw [← hσ s, ← hσ (g : Ω), map_natCast]
  apply field_bound hg t h0 hb (fun a => hk' (ι a)) _ (hk.ne L.ne) q
  simp only [map_add, map_mul, hk', hz']
  ring
include hR
open scoped LaurentSeries
theorem exact_iff {s : Ω} (hs : 0 < ‖s‖) (hr : ‖s‖ ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) {M : ℝ} (hM : 0 ≤ M) :
    A.spectralAt ι c ‖s‖ x ≤ M ↔
      ∀ (p : A.Fiber ι c) (i : ℕ), ‖coeff i (A.taylor p.val x)‖ * ‖s‖ ^ i ≤ M := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  obtain ⟨E,_,_,_,_,σ,hσ⟩ :=
    Gauss.exists_laurent (Gauss.pullAbs (.id Ω)) Gauss.nonarch_pullAbs
  let f := σ.comp (HahnSeries.ofPowerSeries ℤ Ω)
  let τ := σ.comp (algebraMap Ω Ω⸨X⸩)
  let y := σ (HahnSeries.single 1 1)
  have hX : f X = y := by simp [f,y,HahnSeries.ofPowerSeries_X]
  have hC (a : Ω) : f (C a) = τ a := by
    dsimp only [f, RingHom.comp_apply]
    rw [HahnSeries.ofPowerSeries_C]
    rfl
  have hy : IsGauss τ y := hσ.isGauss
  have read := ReadsDisk.scaled (ι := ι) hσ.norm_algebraMap hy c hs
  let lift (p : A.Fiber ι c) : A.Fiber (τ.comp ι) (τ c + τ s * y) :=
    ⟨⟨f.comp ((rescale s).comp (A.taylor p.val).toRingHom), by simp [rescale_C0,hC]⟩,
      by
        change f (rescale s (A.taylor p.val A.t)) = _
        simp [p.property,rescale_C0,rescale_X,hC,hX]⟩
  have inj : Function.Injective f := σ.injective.comp HahnSeries.ofPowerSeries_injective
  have hlift : A.IsSplitting lift := by
    refine .of_injective (read.ne L.ne) ?_ (A.card_fiber (hd _ (by simpa)))
    intro p q h
    refine Subtype.ext (DFunLike.ext _ _ (fun a => ?_))
    have he : rescale s (A.taylor p.val a) = rescale s (A.taylor q.val a) :=
      inj (DFunLike.congr_fun (congrArg Subtype.val h) a)
    simpa [rescale_zero] using congrArg constantCoeff he
  rw [read.spectral_split hlift hx hM]
  refine forall_congr' fun p => ?_
  have hb (i : ℕ) :
      ‖coeff i (rescale s (A.taylor p.val x))‖ ≤ A.spectralAt ι c R x := by
    rw [coeff_rescale, norm_mul, norm_pow, mul_comm]
    refine le_trans ?_ (cauchy hg hR hd (spectralAt_nonneg ..)
      (fun p hp => le_spectralAt hx p hp.le) p i)
    gcongr
  simpa [coeff_rescale, mul_comm] using!
    hσ.norm_coe_le_iff (rescale s (A.taylor p.val x)) ⟨_,hb⟩ (R := M)
theorem coeff_le {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {x : A} (hx : x ∈ A.reg) (p : A.Fiber ι c) (i : ℕ) :
    ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ A.spectralAt ι c S x := by
  apply le_of_tendsto_of_tendsto_of_frequently
    (tendsto_const_nhds.mul (Filter.tendsto_id.pow i)) tendsto_const_nhds
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  exact (exact_iff hg hR hd hs (hs'.le.trans hle) hx
    (spectralAt_nonneg ..)).mp (spectralAt_mono hx hs'.le) p i
theorem window {S : ℝ} (hS : 0 < S) (hle : S ≤ R * ‖(g : Ω)‖ ^ 2)
    {n : ℕ} {x : A} (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ (p : A.Fiber ι c) (i : ℕ), i ≤ n → ‖coeff i (A.taylor p.val x)‖ * S ^ i ≤ M) :
    A.spectralAt ι c S x ≤ M := by
  rw [← show M * (S/S)^n = M by simp [hS.ne']]
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds
    (tendsto_const_nhds.mul ((tendsto_const_nhds.div Filter.tendsto_id hS.ne').pow n))
  apply (frequently_norm Ω hS).mono
  rintro _ ⟨hs,hs',s,rfl⟩
  let q := S / ‖s‖
  have hq : 1 < q := (one_lt_div hs).mpr hs'
  have hqp := zero_lt_one.trans hq
  let m := A.spectralAt ι c ‖s‖ x
  have radial : A.spectralAt ι c S x ≤ m * q ^ n :=
    (A.spectralBounds_ultra ι).radial hx c hs hs'.le
  suffices m ≤ M from radial.trans (mul_le_mul_of_nonneg_right this (pow_nonneg hqp.le _))
  have hm : m ≤ max M (m / q) := by
    refine (exact_iff hg hR hd hs (hs'.le.trans hle) hx.1
      (hM.trans (le_max_left ..))).mpr ?_
    intro p i
    by_cases hi : i ≤ n
    · refine le_max_of_le_left (le_trans ?_ (h p i hi))
      gcongr
    · refine le_max_of_le_right ((le_div_iff₀ hqp).mpr ?_)
      rw [← mul_le_mul_iff_left₀ (pow_pos hqp n), mul_assoc, ← pow_succ']
      apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le
        (show n+1 ≤ i by omega)) (by positivity))
      rw [mul_assoc, ← mul_pow, show ‖s‖ * q = S from mul_div_cancel₀ _ hs.ne']
      exact (coeff_le hg hR hd hS hle hx.1 p i).trans radial
  by_contra! ht
  exact not_lt_of_ge hm (max_lt ht
    ((div_lt_iff₀ hqp).mpr (lt_mul_of_one_lt_right (hM.trans_lt ht) hq)))
end UltraDisk
theorem ultraDiskBounds
    [CharZero k]
    {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    (A : Cover L) (ι : k →+* Ω) {g : ℕ} (hg : A.SplittingBudget g)
    {c : Ω} {R : ℝ} (hR : 0 < R)
    (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0) :
    A.DiskBounds ι c R (R * ‖(g : Ω)‖ ^ 2) (R * ‖(g : Ω)‖ ^ 2) (fun _ ↦ 1) := by
  have : CharZero Ω := charZero_of_injective_ringHom ι.injective
  have hg0 := norm_pos_iff.mpr (Nat.cast_ne_zero (R := Ω) |>.mpr hg.ne_zero)
  have hS := mul_pos hR (pow_pos hg0 2)
  exact
    { cauchy := UltraDisk.cauchy hg hR hd
      coeff_le := UltraDisk.coeff_le hg hR hd hS le_rfl
      window := fun hx _ hM h => (UltraDisk.window hg hR hd hS le_rfl hx hM h).trans
        (one_mul _).symm.le }
section
variable [CharZero k]
  {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {ι : k →+* Ω} {c : Ω} {R : ℝ}
  (hR : 0 < R) (hd : ∀ w, ‖w - c‖ < R → L.d.eval₂ ι w ≠ 0)
include hR hd
omit [CharZero k] in
theorem exists_bound_ultra (x : A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : A.Pt ι, ‖A.z p - c‖ < R → ‖p x‖ ≤ M := by
  obtain ⟨n,hn⟩ := exists_d_pow_smul_reg x
  have hc := hd c (by simpa)
  have hpos := pow_pos (norm_pos_iff.mpr hc) n
  refine ⟨A.spectralAt ι c R (L.d^n • x) / ‖L.d.eval₂ ι c‖ ^ n,
    div_nonneg (spectralAt_nonneg ..) hpos.le, fun p hp => ?_⟩
  rw [le_div_iff₀' hpos]
  simp_rw [← Polynomial.eval_map] at hd
  rw [← Polynomial.eval_map,
    ← DiskEstimates.norm_eval_eq (IsAlgClosed.splits _) hd hp,
    Polynomial.eval_map, ← norm_pow_poly_smul]
  exact le_spectralAt hn p hp.le
variable {g : ℕ} (hg : A.SplittingBudget g)
include hg
theorem exists_diskMatch [CompleteSpace Ω]
    (p : A.Fiber ι c) {y : Ω} (hy : ‖y - c‖ < R * ‖(g : Ω)‖ ^ 2) :
    ∃ q : A.Fiber ι y, A.DiskMatch p q := by
  let P := (rescale (y-c)).comp (A.taylor p.val).toRingHom
  have hc (a : k) : P (algebraMap k A a) = C (ι a) := by
    simp [P,UltraDisk.rescale_C0]
  have hi (x : A) (i : ℕ) :
      coeff i (P x) = coeff i (A.taylor p.val x) * (y-c)^i := by
    simp [P, coeff_rescale, mul_comm]
  have sum (x : A) : Summable (fun i => ‖coeff i (P x)‖) := by
    obtain ⟨M,hM,h⟩ := exists_bound_ultra hR hd x
    have hpos := (norm_nonneg _).trans_lt hy
    refine ((summable_geometric_of_lt_one
      (div_nonneg (norm_nonneg _) hpos.le) ((div_lt_one hpos).mpr hy)).mul_left M).of_nonneg_of_le
      (fun _ => norm_nonneg _) ?_
    intro i
    rw [hi, norm_mul, norm_pow, div_pow, ← mul_div_assoc, mul_comm M,
      mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos hpos i)).mpr
      ((A.ultraDiskBounds ι hg hR hd).cauchy hM h p i)) (by positivity)
  let q : A.Pt ι :=
    { toFun := fun x => ∑' i, coeff i (P x)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add]
        exact (sum x).of_norm.tsum_add (sum y).of_norm
      map_one' := by simp [coeff_one]
      map_mul' := fun x y => by
        simp_rw [map_mul, coeff_mul]
        exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
          (sum x) (sum y)).symm
      commutes' := fun a => by simp [hc,coeff_C] }
  have zq : A.z q = y := by
    change ∑' i, coeff i (P A.t) = y
    rw [tsum_eq_sum (s := {0,1})]
    · simp [hi,p.property]
    · intro i h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      simp [hi,coeff_C,coeff_X,h]
  refine ⟨⟨q,zq⟩,fun a => ?_⟩
  simp_rw [← hi]
  exact (sum a).of_norm.hasSum
end
theorem DiskKit.assemblyStep : DiskKit := by
  constructor
  intro k _ _ L K _ _ Ω _ _ _ _ _ A ρ T σ hs hT hg x y R hy hd
  have hR : 0 < R := (norm_nonneg _).trans_lt hy
  have : CharZero K := charZero_of_injective_ringHom ρ.injective
  let u := A.change ρ
  have hd' (z : Ω) (hz : ‖z - σ x‖ < R) : (L.map ρ).d.eval₂ σ z ≠ 0 := by
    rw [u.line.eval₂_d]
    exact hd z hz
  have matchOne (p : A.Fiber ρ x) :
      ∃ q : A.Fiber ρ y, A.DiskMatch (A.pushFiber σ p) (A.pushFiber σ q) := by
    obtain ⟨r, hr⟩ := exists_diskMatch hR hd' (hs.budget hT)
      ((u.fiber σ _).symm (A.pushFiber σ p)) (y := σ y) (by simpa [hg] using hy)
    obtain ⟨q,hq⟩ := (A.bijective_pushFiber σ).2 (u.fiber σ _ r)
    refine ⟨q,?_⟩
    rw [hq]
    simpa using hr.change u
  choose f hf using matchOne
  have hinj : Function.Injective f := by
    intro p q h
    have e := (hf p).symm
    rw [h] at e
    exact A.injective_pushFiber σ (e.unique (hf q).symm)
  have card (z : K) (hz : ‖σ z - σ x‖ < R) : Fintype.card (A.Fiber ρ z) = A.deg := by
    apply A.card_fiber
    have h := hd _ hz
    rw [← Polynomial.hom_eval₂] at h
    simpa using h
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, (card x (by simpa)).trans (card y hy).symm⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩
end OAI.NumberTheory.Transcendence.Curves.Cover
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.RCost.LocalJet ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover PowerSeries
open scoped Polynomial
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}
public abbrev D (L : Line k) := L.d.natDegree + 1
public abbrev Sheet (A : Cover L) (c : k) := A.Fiber (.id k) c
public abbrev J (A : Cover L) (c : k) (l : ℕ) := Sheet A c × Fin l
public abbrev Ordinary (A : Cover L) (c : k) :=
  A.IsSplitting (fun p : Sheet A c => p)
theorem D_pos (L : Line k) : 0 < D L := Nat.succ_pos _
public def Framed (A : Cover L) : Prop :=
  ∃ F : A.Frame (Fin A.deg), (∀ i, F.wt i ≤ D L) ∧
    ∀ i, L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ))
public def jet (p : Sheet A c) (i : ℕ) : A →ₗ[k] k where
  toFun f := coeff i (A.taylor p.val f)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [taylor_smul]
theorem jet_apply (p : Sheet A c) (i : ℕ) (f : A) :
    jet p i f = coeff i (A.taylor p.val f) := rfl
theorem jet_shift (p : Sheet A c) (i j : ℕ) (f : A) :
    jet p i ((A.t - algebraMap k A c)^j * f) =
      if j ≤ i then jet p (i-j) f else 0 := by
  simp only [jet_apply, map_mul, map_pow, A.fiber_taylor_sub, coeff_X_pow_mul']
public def tail (c : k) (l j : ℕ) (f : A) : J A c l → k :=
  fun i => jet i.1 (j + i.2.val) f
public structure Witness (g : A) : Prop where
  clear : L.d • g ∈ A.W (D L)
  test {f : A} {n : ℤ} (hf : f ∈ A.W n) :
    Algebra.trace L.R A (f * g) ∈ L.Bdd n
section Formula
variable {ι : Type} [Fintype ι] (F : A.Frame ι) (r : ι → k[X])
theorem witness_sum (hd : ∀ i,
      L.d • A.traceDual F.toBasis i ∈ A.W (D L - (F.wt i : ℤ)))
    (hr : ∀ i, (r i).natDegree ≤ F.wt i) :
    Witness (∑ i, r i • A.traceDual F.toBasis i) where
  clear := by
    rw [Finset.smul_sum]
    refine (A.W _).sum_mem (fun i _ => ?_)
    rw [smul_comm, Algebra.smul_def]
    exact A.W_mono (show F.wt i + (D L - (F.wt i : ℤ)) ≤ D L by omega)
      (mul_mem_W (A.polynomial_mem_W (fun _ => by exact_mod_cast hr i)) (hd i))
  test {f n} hf := by
    rw [Finset.mul_sum, map_sum]
    refine (L.Bdd _).sum_mem (fun i _ => ?_)
    rw [mul_smul_comm, ← IsScalarTower.algebraMap_smul (R := k[X]) L.R,
      map_smul, smul_eq_mul, trace_traceDual]
    exact L.Bdd_mono (show F.wt i + (n - F.wt i) ≤ n by omega)
      (L.mul_mem_Bdd
        (L.algebraMap_mem_Bdd.mpr (fun _ => by exact_mod_cast hr i))
        (F.mem_W_iff.mp hf i))
private theorem reconstruct (hs : Ordinary A c)
    (z : Sheet A c → k⟦X⟧) (p : Sheet A c) :
    ∑ i, (∑ q : Sheet A c, z q * A.taylor q.1 (F i)) *
      A.taylor p.1 (A.traceDual F.toBasis i) = z p := by
  classical
  have h (q : Sheet A c) :
      ∑ i, A.taylor q.1 (F i) * A.taylor p.1 (A.traceDual F.toBasis i) =
        if q = p then 1 else 0 :=
    hs.taylor.dot F.toBasis q p
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, h]
  simp
end Formula
theorem witnesses (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} {z : Sheet A c → k⟦X⟧}
    (h : ∀ f ∈ A.W (m - 1 : ℤ),
      coeff m (∑ p, z p * A.taylor p.1 f) = 0) :
    ∃ g : A, Witness g ∧ ∀ p i, i ≤ m → jet p i g = coeff i (z p) := by
  obtain ⟨F, _, hd⟩ := hF
  let b (i : Fin A.deg) := ∑ p, z p * A.taylor p.1 (F i)
  let r (i : Fin A.deg) := Polynomial.taylor (-c) (trunc (m+1) (b i))
  refine ⟨_, witness_sum F r hd ?_, ?_⟩
  · intro i
    rw [Polynomial.natDegree_taylor, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_trunc]
    split
    · have e := h _ (A.W_mono (by omega)
        (mul_mem_W (A.shift_mem c (m-n)) (F.mem_W i)))
      simp_rw [map_mul, map_pow, A.fiber_taylor_sub,
        mul_left_comm (z _) (X ^ _), ← Finset.mul_sum] at e
      rwa [coeff_X_pow_mul', if_pos (by omega), show m-(m-n) = n by omega] at e
    · rfl
  · intro p j hj
    rw [← reconstruct F hs z p, jet_apply, ← sub_eq_zero, ← map_sub]
    refine (X_pow_dvd_iff (n := m+1)).mp ?_ j (by omega)
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, ← sub_mul, fiber_taylor_poly]
    apply dvd_mul_of_dvd_left
    change X ^ (m+1) ∣ (Polynomial.taylor c (r i) : k⟦X⟧) - b i
    refine X_pow_dvd_iff.mpr (fun k hk => ?_)
    simp [r, Polynomial.taylor_taylor, coeff_trunc, hk]
theorem Witness.zero_coeff (hs : Ordinary A c) {g : A} (hg : Witness g)
    {f : A} {n : ℕ} (hf : f ∈ A.W (n - 1 : ℤ)) :
    coeff n (∑ p : Sheet A c, A.taylor p.1 f * A.taylor p.1 g) = 0 := by
  obtain ⟨r, hr, e⟩ := L.mem_Bdd.mp (hg.test hf)
  simp_rw [← map_mul]
  rw [← hs.trace_taylor_poly e, Polynomial.map_id, Polynomial.coeff_coe]
  by_cases hz : r = 0
  · simp [hz]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Polynomial.natDegree_taylor]
  specialize hr hz
  omega
public def row (c : k) (m : ℕ) (g : A) : J A c (m+1) → k :=
  fun i => jet i.1 (m-i.2.val) g
private theorem coeff_mul_split (f g : k⟦X⟧) (m j : ℕ) :
    coeff (j+m) (f*g) =
      (∑ i : Fin j, coeff (j+m-i.val) g * coeff i.val f) +
        (∑ i : Fin (m+1), coeff (m-i.val) g * coeff (j+i.val) f) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [show (j+m).succ = j+(m+1) from rfl, Finset.sum_range_add _ j (m+1), ← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  simp [mul_comm, show ∀ i, j+m-(j+i) = m-i by omega]
theorem Witness.pair (hs : Ordinary A c) {g : A} (hg : Witness g)
    {m j : ℕ} {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) :
    row c m g ⬝ᵥ tail c (m+1) j f =
      -∑ i : J A c j, jet i.1 (j + m - i.2.val) g * A.jets c j f i := by
  have h := hg.zero_coeff hs (n := j + m)
    (A.W_mono (by omega) hf)
  simp_rw [map_sum, coeff_mul_split, Finset.sum_add_distrib] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact h
theorem witness_row (hs : Ordinary A c) (hF : Framed A)
    {m : ℕ} (r : J A c (m+1) → k)
    (h : ∀ f ∈ A.W (m - 1 : ℤ), r ⬝ᵥ A.jets c (m+1) f = 0) :
    ∃ g : A, Witness g ∧ row c m g = r := by
  let z (p : Sheet A c) :=
    mk (fun n => r (p, ⟨m-n, by omega⟩))
  have hz (p : Sheet A c) (i : Fin (m+1)) :
      coeff (m-i.val) (z p) = r (p, i) := by
    rw [coeff_mk]
    congr
    omega
  obtain ⟨g, hg, e⟩ := witnesses hs hF (m := m) (z := z) (by
    intro f hf
    rw [map_sum, ← h f hf, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [mul_comm]
    simpa [hz, jets_apply] using coeff_mul_split (A.taylor p.1 f) (z p) m 0)
  refine ⟨g, hg, ?_⟩
  funext ⟨p, i⟩
  exact (e p _ (Nat.sub_le m i.val)).trans (hz p i)
end RCost
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open Cover PowerSeries
variable {k : Type} [Field k]
public structure Carry (α : AbsoluteValue k ℝ) (N : ℕ) (r : ℝ) : Prop where
  one : 1 ≤ r
  size : IsNonarchimedean α ∨ (N : ℝ) ≤ r
variable {α : AbsoluteValue k ℝ} {N : ℕ} {r M : ℝ}
namespace Carry
variable (h : Carry α N r)
include h
theorem nonneg : 0 ≤ r := zero_le_one.trans h.one
theorem mono {N' : ℕ} {r' : ℝ} (hN : N' ≤ N) (hr : r ≤ r') :
    Carry α N' r' :=
  ⟨h.one.trans hr, h.size.imp_right (fun h => (Nat.cast_le.mpr hN).trans (h.trans hr))⟩
theorem sum {ι : Type*} {s : Finset ι} {f : ι → k} (hs : s.card ≤ N)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, α (f i) ≤ M) :
    α (∑ i ∈ s, f i) ≤ r*M := by
  rcases h.size with hv | hN
  · refine le_trans ?_ (le_mul_of_one_le_left hM h.one)
    rcases Finset.eq_empty_or_nonempty s with rfl | ht
    · simpa using hM
    exact (hv.apply_sum_le_sup ht).trans (Finset.sup'_le _ _ hf)
  · refine (α.sum_le s f).trans ((Finset.sum_le_sum hf).trans ?_)
    simpa using mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hs).trans hN) hM
theorem add {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x + y) ≤ r*M := by
  simpa using h.sum (f := ![x,y]) (s := Finset.univ) (by simpa using hN)
    ((α.nonneg _).trans hx) (by intro i _; fin_cases i <;> assumption)
theorem sub {x y : k} (hN : 2 ≤ N) (hx : α x ≤ M) (hy : α y ≤ M) :
    α (x - y) ≤ r*M := by
  rw [sub_eq_add_neg]
  exact h.add hN hx (by rwa [α.map_neg])
end Carry
public def ShortPS (α : AbsoluteValue k ℝ) (l : ℕ) (f : k⟦X⟧) (M : ℝ) : Prop :=
  ∀ i, i < l → α (coeff i f) ≤ M
variable {l : ℕ}
namespace ShortPS
theorem mono {l' : ℕ} {M' : ℝ} {f : k⟦X⟧} (hf : ShortPS α l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortPS α l' f M' :=
  fun i hi => (hf i (hi.trans_le hl)).trans hM
theorem one : ShortPS α l 1 1 := by
  intro i hi
  rw [coeff_one]
  split <;> simp
theorem mul {f g : k⟦X⟧} {m : ℝ}
    (hf : ShortPS α l f m) (hg : ShortPS α l g M) (h : Carry α N r) (hl : l ≤ N) :
    ShortPS α l (f*g) (r*(m*M)) := by
  intro i hi
  have hm := (α.nonneg _).trans (hf i hi)
  have hM := (α.nonneg _).trans (hg i hi)
  rw [coeff_mul]
  apply h.sum (by simpa using (Nat.succ_le_of_lt (hi.trans_le hl))) (by positivity)
  rintro ⟨a,b⟩ hab
  have : a+b = i := by simpa using hab
  rw [map_mul]
  exact mul_le_mul (hf a (by omega)) (hg b (by omega)) (α.nonneg _) hm
end ShortPS
variable {L : Line k} {A : Cover L} {c : k} {f : A}
public def ShortJet (α : AbsoluteValue k ℝ) (c : k) (l : ℕ) (f : A) (M : ℝ) : Prop :=
  ∀ p : Sheet A c, ∀ i, i < l → α (jet p i f) ≤ M
namespace ShortJet
theorem mono {l' : ℕ} {M' : ℝ} (hf : ShortJet α c l f M)
    (hl : l' ≤ l) (hM : M ≤ M') : ShortJet α c l' f M' :=
  fun p i hi => (hf p i (hi.trans_le hl)).trans hM
theorem jets (hf : ShortJet α c l f M) (i : J A c l) :
    α (A.jets c l f i) ≤ M :=
  hf i.1 _ i.2.isLt
theorem of_jets (hf : ∀ i, α (A.jets c l f i) ≤ M) : ShortJet α c l f M :=
  fun p i hi => hf (p, ⟨i, hi⟩)
theorem of_row {m : ℕ} (hf : ∀ i, α (row c m f i) ≤ M) : ShortJet α c (m+1) f M := by
  intro p i hi
  rw [← show m - (m-i) = i by omega]
  exact hf (p, ⟨m-i, by omega⟩)
theorem ps (hf : ShortJet α c l f M) (p : Sheet A c) :
    ShortPS α l (A.taylor p.1 f) M :=
  hf p
theorem shift {l' : ℕ} (hf : ShortJet α c l f M) (hM : 0 ≤ M) (j : ℕ)
    (hl : l' ≤ j + l) :
    ShortJet α c l' ((A.t - algebraMap k A c)^j * f) M := by
  intro p i hi
  rw [jet_shift]
  split
  · exact hf p _ (by omega)
  · simpa
theorem of_shift {l' : ℕ} {j : ℕ}
    (hf : ShortJet α c l ((A.t - algebraMap k A c)^j * f) M)
    (hl : j + l' ≤ l) : ShortJet α c l' f M := by
  intro p i hi
  simpa [jet_shift] using hf p (i+j) (by omega)
end ShortJet
public def boundary (L : Line k) (c a : k) : k⟦X⟧ :=
  C a * (Polynomial.taylor c L.d : k⟦X⟧)
theorem taylor_boundary (p : Sheet A c) (a : k) (f : A) :
    A.taylor p.1 (a • L.d • f) = boundary L c a * A.taylor p.1 f := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul,
    taylor_algebraMap, fiber_taylor_poly, RingHom.id_apply, ← mul_assoc]
  rfl
public structure Boundary (α : AbsoluteValue k ℝ) (L : Line k) (c a : k) (l : ℕ)
    (r : ℝ) : Prop where
  unit : IsUnit (boundary L c a)
  short : ShortPS α l (boundary L c a) r
  inv : ShortPS α l (boundary L c a)⁻¹ r
namespace Boundary
variable {a : k} (hb : Boundary α L c a l r)
include hb
theorem mono {l' : ℕ} {r' : ℝ} (hl : l' ≤ l) (hr : r ≤ r') :
    Boundary α L c a l' r' :=
  ⟨hb.unit, hb.short.mono hl hr, hb.inv.mono hl hr⟩
theorem forward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l f M) :
    ShortJet α c l (a • L.d • f) (r*(r*M)) := by
  intro p i hi
  rw [jet_apply, taylor_boundary]
  exact hb.short.mul (hf.ps p) h hl i hi
theorem backward (h : Carry α N r) (hl : l ≤ N) (hf : ShortJet α c l (a • L.d • f) M) :
    ShortJet α c l f (r*(r*M)) := by
  intro p i hi
  have := hb.inv.mul (hf.ps p) h hl i hi
  rwa [taylor_boundary, ← mul_assoc, PowerSeries.inv_mul_cancel _ (hb.unit.map constantCoeff).ne_zero,
    one_mul] at this
end Boundary
public structure Local (α : AbsoluteValue k ℝ) (A : Cover L) (c : k)
    (l : ℕ) (r : ℝ) : Prop where
  ord : Ordinary A c
  frame : Framed A
  carry : Carry α (l*(A.deg+1)) r
  boundary : ∃ a, Boundary α L c a l r
  grow {n : ℕ} (hn : n < l) {f : A} (hf : f ∈ A.W n) {M : ℝ}
    (hM : 0 ≤ M) (hs : ShortJet α c (n+1) f M) :
    ShortJet α c l f (r*M)
namespace Local
variable (h : Local α A c l r)
include h
theorem one : 1 ≤ r := h.carry.one
theorem nonneg : 0 ≤ r := h.carry.nonneg
theorem carry_l : Carry α l r :=
  h.carry.mono (by rw [Nat.mul_add, Nat.mul_one]; omega) le_rfl
theorem carry_j {j : ℕ} (hj : j ≤ l) :
    Carry α (Fintype.card (J A c j)) r := by
  refine h.carry.mono ?_ le_rfl
  rw [Fintype.card_prod, Fintype.card_fin, h.ord.card, Nat.mul_comm]
  exact Nat.mul_le_mul hj (by omega)
theorem witness (hl : D L < l) {g : A} (hg : Witness g) (hM : 0 ≤ M)
    (hs : ShortJet α c (D L + 1) g M) :
    ShortJet α c l g (r^5*M) := by
  obtain ⟨a, hb⟩ := h.boundary
  have := (hb.mono hl le_rfl).forward h.carry_l hl hs
  have hr := h.nonneg
  have := h.grow hl ((A.W _).smul_mem _ hg.clear) (by positivity) this
  exact (hb.backward h.carry_l le_rfl this).mono le_rfl (by apply le_of_eq; ring)
theorem dual_tail {m j : ℕ} (hm : D L ≤ m) (hl : j + m < l)
    (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    {t : J A c (m+1) → k}
    (ht : ∀ x ∈ A.W (m-1 : ℤ), t ⬝ᵥ A.jets c (m+1) x = 0)
    (hb : ∀ i, α (t i) ≤ 1) :
    α (t ⬝ᵥ tail c (m+1) j f) ≤ r^6*M := by
  obtain ⟨g, hg, rfl⟩ := witness_row h.ord h.frame t ht
  have hgs : ShortJet α c l g (r^5) := by
    simpa only [mul_one] using h.witness (by omega) hg zero_le_one
      ((ShortJet.of_row hb).mono (Nat.succ_le_succ hm) le_rfl)
  rw [hg.pair h.ord hf, α.map_neg, show r^6*M = r*(r^5*M) by ring]
  have hr := h.nonneg
  refine (h.carry_j (j := j) (by omega)).sum (by simp) (by positivity)
    (fun i _ => ?_)
  rw [map_mul]
  exact mul_le_mul (hgs _ _ (by omega)) (hs.jets i) (α.nonneg _) (by positivity)
end Local
end RCost
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
namespace RCost
open PowerSeries
open scoped Polynomial
variable {k : Type} [Field k] {α : AbsoluteValue k ℝ} {l : ℕ} {r : ℝ}
private theorem geometric_coeff (a : k) (n : ℕ) :
    coeff n (1 - C a * X)⁻¹ = a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg (coeff (n+1))
      (PowerSeries.mul_inv_cancel (1 - C a * X) (by simp)).symm
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, ih] at h
    rw [pow_succ', ← sub_eq_zero, ← h]
    simp [coeff_one]
private theorem geometric_short (hr : 1 ≤ r) (a : k) (ha : α a ≤ r) :
    ShortPS α l (1 - C a * X) (r ^ l) ∧
      ShortPS α l (1 - C a * X)⁻¹ (r ^ l) := by
  constructor
  · intro i hi
    rw [map_sub, coeff_one, coeff_C_mul, coeff_X]
    have h : 1 ≤ r^l := one_le_pow₀ hr
    have h' := ha.trans (le_self_pow₀ hr (by omega : l ≠ 0))
    rcases i with _|_|i
    · simpa
    · simpa [α.map_neg]
    · simpa using zero_le_one.trans h
  · intro i hi
    rw [geometric_coeff, map_pow]
    exact (pow_le_pow_left₀ (α.nonneg _) ha _).trans (pow_le_pow_right₀ hr hi.le)
private def normPoly (c : k) (p : k[X]) : k⟦X⟧ :=
  C (p.eval c)⁻¹ * (Polynomial.taylor c p : k⟦X⟧)
private theorem normPoly_mul (c : k) (p q : k[X]) :
    normPoly c (p*q) = normPoly c p * normPoly c q := by
  simp [normPoly, Polynomial.taylor_mul]
  ring
private theorem normPoly_of_constant (c : k) {p : k[X]} (hp : p.natDegree = 0)
    (hne : p.eval c ≠ 0) : normPoly c p = 1 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp] at hne ⊢
  simp only [Polynomial.eval_C] at hne
  simp [normPoly, ← map_mul, hne]
private theorem normPoly_linear (c a : k) (hne : a - c ≠ 0) :
    normPoly c (Polynomial.X - Polynomial.C a) = 1 - C (a - c)⁻¹ * X := by
  have h : C (a - c)⁻¹ * (C a - C c) = 1 := by
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ hne, map_one]
  simp [normPoly]
  rw [← neg_sub a c, inv_neg, map_neg]
  linear_combination h
private theorem normPoly_short [IsAlgClosed k] (h : Carry α l r)
    (c : k) (p : k[X]) (hd : ∀ a, α (a - c) < r⁻¹ → p.eval a ≠ 0) :
    ShortPS α l (normPoly c p) (r ^ ((l+1)*p.natDegree)) ∧
      ShortPS α l (normPoly c p)⁻¹ (r ^ ((l+1)*p.natDegree)) := by
  have hr : 0 < r := zero_lt_one.trans_le h.one
  generalize he : p.natDegree = n
  induction n generalizing p with
  | zero =>
    rw [normPoly_of_constant _ he (hd c (by simpa)), show (1 : k⟦X⟧)⁻¹ = 1 by
      simp,
      Nat.mul_zero, pow_zero]
    exact ⟨ShortPS.one, ShortPS.one⟩
  | succ n ih =>
    have hp : p ≠ 0 := by rintro rfl; simp at he
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree hp, he]
      positivity)
    have hge : r⁻¹ ≤ α (a-c) := not_lt.mp (fun he => hd a he ha)
    have hne : a - c ≠ 0 := by intro e; simp [e] at hge; linarith
    have hle : α (a-c)⁻¹ ≤ r := by
      rw [map_inv₀]
      simpa using one_div_le_one_div_of_le (by positivity) hge
    obtain ⟨hab, hai⟩ := geometric_short (l := l) h.one _ hle
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr ha
    rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp),
      Polynomial.natDegree_X_sub_C] at he
    simp_rw [Polynomial.eval_mul] at hd
    obtain ⟨hqb, hqi⟩ := ih q (fun b hb => right_ne_zero_of_mul (hd b hb)) (by omega)
    rw [normPoly_mul, normPoly_linear _ _ hne, PowerSeries.mul_inv_rev,
      Nat.mul_add, Nat.mul_one, pow_add, pow_succ]
    exact ⟨(hab.mul hqb h le_rfl).mono le_rfl (by apply le_of_eq; ring),
      (hqi.mul hai h le_rfl).mono le_rfl (by apply le_of_eq; ring)⟩
theorem boundary_unit {L : Line k} {c a : k} (hc : L.d.eval c ≠ 0) (ha : a ≠ 0) :
    IsUnit (boundary L c a) := by
  rw [isUnit_iff_constantCoeff, boundary, map_mul, ← coeff_zero_eq_constantCoeff_apply
    (φ := (Polynomial.taylor c L.d : k⟦X⟧)), Polynomial.coeff_coe, Polynomial.taylor_coeff_zero]
  simpa using (mul_ne_zero ha hc).isUnit
theorem boundary_of_disk [IsAlgClosed k] {L : Line k} {c : k}
    (h : Carry α l r) (hd : ∀ a, α (a - c) < r⁻¹ → L.d.eval a ≠ 0) :
    Boundary α L c (L.d.eval c)⁻¹ l (r ^ ((l+1)*L.d.natDegree)) := by
  have hc := hd c (by simpa using zero_lt_one.trans_le h.one)
  obtain ⟨hb, hi⟩ := normPoly_short h c L.d hd
  exact ⟨boundary_unit hc (inv_ne_zero hc), hb, hi⟩
end RCost
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves.RCost
open Cover
open scoped Classical
section Retraction
variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V]
public structure Retraction (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k)) where
  back : (I → k) →ₗ[k] V
  left : ∀ x, back (f x) = x
  bound : ∀ j i, α (f (back (Pi.single j 1)) i) ≤ 1
  diff : ∀ j i, α ((Pi.single j 1 : I → k) i - f (back (Pi.single j 1)) i) ≤ 1
namespace Retraction
theorem exists_of_injective [Finite I] (α : AbsoluteValue k ℝ) (f : V →ₗ[k] (I → k))
    (hf : Function.Injective f) : Nonempty (Retraction α f) := by
  obtain ⟨p, hp, hb, hd⟩ := Arith.Gauge.exists_retraction α f hf
  exact ⟨p, hp, hb, hd⟩
variable {α : AbsoluteValue k ℝ} {f : V →ₗ[k] (I → k)} (p : Retraction α f)
public def mat (i j : I) : k :=
  f (p.back (Pi.single j 1)) i
public def diffMat (i j : I) : k :=
  (Pi.single j 1 : I → k) i - p.mat i j
variable [Fintype I]
theorem mul (x : I → k) (i : I) :
    p.mat i ⬝ᵥ x = f (p.back x) i := by
  conv_rhs => rw [show x = ∑ j, x j • Pi.single j (1:k) by
    ext; simp [Finset.sum_apply, Pi.single_apply]]
  simp [Finset.sum_apply, mat, dotProduct, mul_comm]
theorem diff_mul (x : I → k) (i : I) :
    p.diffMat i ⬝ᵥ x = x i - f (p.back x) i := by
  rw [← p.mul]
  simp [diffMat, dotProduct, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
theorem kill (x : V) (i : I) :
    p.diffMat i ⬝ᵥ f x = 0 := by
  rw [p.diff_mul, p.left, sub_self]
theorem error_le {x y : I → k} {r M : ℝ}
    (h : Carry α (Fintype.card I) r) (hM : 0 ≤ M)
    (hy : ∀ i, α (x i - y i) ≤ M) (i : I) :
    α (f (p.back x) i - f (p.back y) i) ≤ r*M := by
  rw [← p.mul, ← p.mul, ← dotProduct_sub, dotProduct]
  apply h.sum (by simp) hM
  intro j _
  rw [map_mul]
  exact (mul_le_of_le_one_left (α.nonneg _) (p.bound j i)).trans (hy j)
end Retraction
end Retraction
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {c : k}
public abbrev window (A : Cover L) (c : k) (m : ℕ) :
    A.W (m-1 : ℤ) →ₗ[k] (J A c (m+1) → k) :=
  A.Wjets (m-1 : ℤ) c (m+1)
theorem Framed.window_injective (hF : Framed A) (hs : Ordinary A c) (m : ℕ) :
    Function.Injective (window A c m) := by
  obtain ⟨F, _⟩ := hF
  exact F.Wjets_injective hs (by omega)
namespace Local
variable {α : AbsoluteValue k ℝ} {l m j : ℕ} {r M : ℝ}
variable (h : Local α A c l r)
include h
theorem tail_error (p : Retraction α (window A c m)) (hm : D L ≤ m) (hl : j + m < l)
    {f : A} (hf : f ∈ A.W (m - 1 + (j : ℤ))) (hM : 0 ≤ M) (hs : ShortJet α c j f M)
    (i : J A c (m+1)) :
    α (tail c (m+1) j f i - window A c m (p.back (tail c (m+1) j f)) i) ≤ r^6*M := by
  rw [← p.diff_mul]
  exact h.dual_tail hm hl hf hM hs (fun x hx => p.kill ⟨x, hx⟩ i) (fun k => p.diff k i)
private theorem lift_core (p : Retraction α (window A c m))
    (hm : D L ≤ m) (hl : j + m < l)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W (m - 1 + (j : ℤ)), A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨F, hw, _⟩ := h.frame
  obtain ⟨f, he⟩ := F.Wjets_surjective (m := m - 1 + (j : ℤ)) h.ord
    (by intro i; have := hw i; omega) y
  rw [Wjets_apply] at he
  have hs : ShortJet α c j (f : A) M := ShortJet.of_jets (by rwa [he])
  let g := p.back (tail c (m+1) j (f : A))
  let x := (f : A) - (A.t - algebraMap k A c)^j * (g : A)
  have hx : x ∈ A.W (m - 1 + (j : ℤ)) :=
    Submodule.sub_mem _ f.property (A.W_mono (by omega)
      (mul_mem_W (A.shift_mem c j) g.property))
  have he' : A.jets c j x = y := by
    simp [x, jets_shift_zero, he]
  refine ⟨x, hx, he', ?_⟩
  rw [show r^7*M = r*(r^6*M) by ring]
  refine h.grow hl (A.W_mono (by omega) hx) (by have := h.nonneg; positivity) ?_
  intro q i hi
  dsimp [x]
  rw [map_sub, jet_shift]
  split
  · have := h.tail_error p hm hl f.property hM hs (q, ⟨i-j, by omega⟩)
    change α (jet q (j + (i-j)) f - jet q (i-j) g) ≤ _ at this
    rwa [show j + (i-j) = i by omega] at this
  · rw [sub_zero]
    exact (hs q i (by omega)).trans (le_mul_of_one_le_left hM (one_le_pow₀ h.one))
theorem retraction (m : ℕ) : Nonempty (Retraction α (window A c m)) :=
  Retraction.exists_of_injective α _ (h.frame.window_injective h.ord m)
theorem lift {n : ℤ} (hl : j + D L < l)
    (hn : L.d.natDegree + (j : ℤ) ≤ n)
    (y : J A c j → k) (hM : 0 ≤ M) (hy : ∀ i, α (y i) ≤ M) :
    ∃ x ∈ A.W n, A.jets c j x = y ∧ ShortJet α c l x (r^7*M) := by
  obtain ⟨p⟩ := h.retraction (D L)
  obtain ⟨x, hx, hxx⟩ := h.lift_core p le_rfl hl y hM hy
  exact ⟨x, A.W_mono (by unfold D; omega) hx, hxx⟩
end Local
end OAI.NumberTheory.Transcendence.Curves.RCost
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Emb
open Real
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
namespace Budget
variable {ι : Type*} {a b : ℝ} {f g : Emb K → ℝ}
lemma mean_le (h : Budget f a) : mean K f ≤ a := h.cost
lemma cost_nonneg (h : Budget f a) : 0 ≤ a :=
  (mean_nonneg h.light h.nonneg).trans h.mean_le
lemma of_le (h : Budget f a) (hn : ∀ v, 0 ≤ g v) (hle : ∀ v, g v ≤ f v) :
    Budget g a :=
  let hl := h.light.of_nonneg_of_le hn hle
  ⟨hl, hn, (mean_mono hl h.light hle).trans h.mean_le⟩
lemma zero : Budget (fun _ : Emb K => 0) 0 :=
  ⟨light_zero, fun _ => le_rfl, (map_zero (mean K)).le⟩
lemma arch (ha : 0 ≤ a) : Budget (fun v : Emb K => v.arch a) a :=
  budget_arch ha
lemma const_mul (h : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v => b * f v) (b*a) :=
  h.mul hb
lemma sub_log (h : Budget f a) {y : K} (hy : ∀ v : Emb K, v.abv y ≤ exp (f v)) :
    Budget (fun v => f v - log (v.abv y)) a := by
  refine ⟨h.light.sub (light_log y), fun v => sub_nonneg.mpr ?_, ?_⟩
  · by_cases hz : y = 0
    · simpa [hz] using h.nonneg v
    · exact (log_le_iff_le_exp (v.abv.pos hz)).mpr (hy v)
  · rw [mean_sub, product_formula, sub_zero]
    exact h.mean_le
lemma logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v => v.logsAff x) (affineHeight x) :=
  budget_logsAff hx
lemma affineHeight_le (h : Budget f a) {x : ι → K}
    (hx : ∀ v : Emb K, ∀ i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  h.aff hx
lemma height_le (h : Budget f a) {x : K} (hx : ∀ v : Emb K, v.abv x ≤ exp (f v)) :
    height x ≤ a :=
  h.affineHeight_le fun v _ => hx v
end Budget
end OAI.NumberTheory.Transcendence.Arith.Emb
end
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

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Taylor.WindowKit ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Cover
open PowerSeries LaurentSeries Arith Real
variable {L : Line qbar}
public structure Window (A : Cover L) (c : qbar) (v : Emb qbar) (loss : ℝ) : Prop where
  nonneg : 0 ≤ loss
  clearing {n r : ℕ} {x : A} (hx : L.d ^ r • x ∈ A.W n)
      (p : A.Fiber (.id _) c) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) ≤
      exp (((n : ℝ) + i + r + 1) * loss) * A.spectral v.hom (L.d ^ r • x)
  bound {n : ℕ} {x : A} (hx : x ∈ A.W n)
      {M : ℝ} (hM : 0 ≤ M) (hj : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M) :
    A.spectral v.hom x ≤ exp (((n : ℝ) + 1) * loss) * M
  puncture {n : ℕ} {x : A} (hx : x ∈ A.W n)
      {z : Option qbar} (hz : ∀ w ∈ z, L.d.eval w = 0)
      {e : ℕ+} (he : A.Unwinds (.id _) z e) {j : ℤ}
      (hj : ∀ p : A.Branch (.id _) z e, HasOrder (p.val x) j)
      (p : A.Branch (.id _) z e) :
    v.abv ((p.val x).coeff j) ≤ exp (((n : ℝ) + 1) * loss) * A.spectral v.hom x
namespace Window
variable {A : Cover L} {c : qbar} {v : Emb qbar} {loss : ℝ}
variable (h : A.Window c v loss) {n : ℕ} {x : A}
include h
theorem coeff_le (hx : x ∈ A.W n) (p : A.Fiber (.id _) c) (i : ℕ) :
    v.abv (coeff i (A.taylor p.val x)) ≤
      exp (((n : ℝ) + i + 1) * loss) * A.spectral v.hom x := by
  simpa using h.clearing (r := 0) (x := x) (n := n) (by simpa) p i
theorem jets_le (hx : x ∈ A.W n) (m : ℕ) (i) :
    v.abv (A.jets c m x i) ≤ exp (((n : ℝ) + m) * loss) * A.spectral v.hom x := by
  refine (h.coeff_le hx i.1 i.2.val).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ h.nonneg)) (spectral_nonneg ..))
  exact_mod_cast (show n + i.2.val + 1 ≤ n + m by omega)
theorem mono {l : ℝ} (hl : loss ≤ l) : A.Window c v l where
  nonneg := h.nonneg.trans hl
  clearing hx p i := (h.clearing hx p i).trans <| mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))) (spectral_nonneg ..)
  bound hx _ hM hj := (h.bound hx hM hj).trans <| mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))) hM
  puncture hx _ hz _ he _ hj p := (h.puncture hx hz he hj p).trans <| mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl (by positivity))) (spectral_nonneg ..)
theorem extend (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (hj : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M)
    (m : ℕ) (i) :
    v.abv (A.jets c m x i) ≤ exp ((2 * (n : ℝ) + m + 1) * loss) * M := by
  rw [show _ * loss = ((n : ℝ) + m) * loss + ((n : ℝ) + 1) * loss by ring,
    exp_add, mul_assoc]
  exact (h.jets_le hx m i).trans (mul_le_mul_of_nonneg_left (h.bound hx hM hj) (exp_nonneg _))
theorem leading (hx : x ∈ A.W n) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ i, v.abv (A.jets c (n+1) x i) ≤ M)
    {z : Option qbar} (hz : ∀ w ∈ z, L.d.eval w = 0)
    {e : ℕ+} (he : A.Unwinds (.id _) z e) {j : ℤ}
    (hj : ∀ p : A.Branch (.id _) z e, HasOrder (p.val x) j)
    (p : A.Branch (.id _) z e) :
    v.abv ((p.val x).coeff j) ≤ exp ((2 * (n : ℝ) + 2) * loss) * M := by
  rw [show _ * loss = ((n : ℝ) + 1) * loss + ((n : ℝ) + 1) * loss by ring,
    exp_add, mul_assoc]
  exact (h.puncture hx hz he hj p).trans
    (mul_le_mul_of_nonneg_left (h.bound hx hM hm) (exp_nonneg _))
end Window
public class WindowKit : Prop where
  family (L : Line qbar) (Z : Finset qbar) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ c ∈ Z, L.d.eval c ≠ 0 → ∀ {A : Cover L}, A.SplittingBudget g →
        ∀ v, A.Window c v (loss v)
theorem WindowKit.bound [WindowKit] (L : Line qbar) (c : qbar)
    (hc : L.d.eval c ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g : ℕ, ∃ loss : Emb qbar → ℝ,
      Emb.Budget loss (C * log (g + 2)) ∧
      (∀ v, v.base = none → loss v ≤ C) ∧
      ∀ {A : Cover L}, A.SplittingBudget g → ∀ v, A.Window c v (loss v) := by
  obtain ⟨C,hC,h⟩ := WindowKit.family L {c}
  refine ⟨C,hC,fun g => ?_⟩
  obtain ⟨l,b,a,e⟩ := h g
  exact ⟨l,b,a,e c (by simp) hc⟩
end OAI.NumberTheory.Transcendence.Curves.Cover
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Shared.HeightScale ===
section
section
noncomputable section
open Filter Asymptotics Real
namespace OAI.NumberTheory.Transcendence.ExpScale
open Arith
variable {ι K L F : Type*} (s : ExpScale ι)
variable [Field K] [CharZero K] [Field L] [CharZero L]
variable [FunLike F K L] [RingHomClass F K L]
public def HeightO (x : ι → K) : Prop :=
  (fun i => height (x i)) =O[↑s.U] s.B
public structure OfLight (E : IntermediateField ℚ K) (x : ι → K) : Prop where
  mem : ∀ i, x i ∈ E
  height : s.HeightO x
lemma isBigO_const {V : Type*} [Norm V] (v : V) : (fun _ => v) =O[↑s.U] s.B :=
  .of_bound' ((s.tendsto.eventually (eventually_ge_atTop ‖v‖)).mono fun _ hi =>
    hi.trans (le_abs_self _))
lemma isBigO_smaller {x y : ι → ℝ} (hy : y =O[↑s.U] s.B)
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : x =O[↑s.U] s.B :=
  (isBigO_of_le _ fun i => by
    rw [Real.norm_of_nonneg (hx i)]
    exact (hxy i).trans (le_abs_self _)).trans hy
lemma HeightO.bound {s : ExpScale ι} {x : ι → K} (hx : s.HeightO x) :
    (fun i => Arith.height (x i)) =O[↑s.U] s.B := hx
lemma isBigO_B_iff {V : Type*} [Norm V] {x : ι → V} :
    x =O[↑s.U] s.B ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in s.U, ‖x i‖ ≤ c * s.B i := by
  refine ⟨?_, fun ⟨c, hc, h⟩ => .of_bound c (h.mono fun _ hi =>
    hi.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le))⟩
  intro h
  obtain ⟨c, hc, h⟩ := h.exists_pos
  refine ⟨c, hc, ?_⟩
  filter_upwards [h.bound, s.tendsto.eventually (eventually_ge_atTop 0)] with i hi hi'
  rwa [Real.norm_of_nonneg hi'] at hi
lemma heightO_iff {x : ι → K} :
    s.HeightO x ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in s.U, height (x i) ≤ c * s.B i := by
  simp only [HeightO, isBigO_B_iff, Real.norm_of_nonneg (height_nonneg _)]
lemma heightO_const (a : K) : s.HeightO fun _ => a :=
  s.isBigO_const _
lemma ofLight_const {E : IntermediateField ℚ K} {a : K} (ha : a ∈ E) :
    s.OfLight E fun _ => a :=
  ⟨fun _ => ha, s.heightO_const a⟩
lemma heightO_map (f : F) (x : ι → K) : s.HeightO (fun i => f (x i)) ↔ s.HeightO x := by
  simp only [HeightO, height_map]
lemma ofLight_iff (E : IntermediateField ℚ K) (x : ι → K) :
    s.OfLight E x ↔ ∃ y : ι → E, s.HeightO y ∧ (fun i => (y i : K)) = x := by
  constructor
  · intro h
    exact ⟨fun i => ⟨_, h.mem i⟩, (s.heightO_map E.val _).mp h.height, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i => (y i).2, (s.heightO_map E.val _).mpr hy⟩
section Algebra
variable [Algebra.IsAlgebraic ℚ K] {s}
variable {x y : ι → K}
lemma HeightO.add (hx : s.HeightO x) (hy : s.HeightO y) :
    s.HeightO (fun i => x i + y i) :=
  s.isBigO_smaller ((s.isBigO_const (log 2)).add (hx.bound.add hy.bound))
    (fun _ => height_nonneg _) fun _ => height_add_le _ _
lemma HeightO.mul (hx : s.HeightO x) (hy : s.HeightO y) :
    s.HeightO (fun i => x i * y i) :=
  s.isBigO_smaller (hx.bound.add hy.bound) (fun _ => height_nonneg _) fun _ =>
    height_mul_le _ _
lemma HeightO.neg (hx : s.HeightO x) : s.HeightO (fun i => -x i) := by
  simpa only [HeightO, height_neg]
lemma HeightO.inv (hx : s.HeightO x) : s.HeightO (fun i => (x i)⁻¹) := by
  simpa only [HeightO, height_inv]
lemma affineHeightO {J : Type*} [Fintype J] {x : ι → J → K}
    (hx : ∀ j, s.HeightO fun i => x i j) :
    (fun i => affineHeight (x i)) =O[↑s.U] s.B := by
  refine s.isBigO_smaller (.sum (s := Finset.univ) (fun j _ => (hx j).bound))
    (fun _ => affineHeight_nonneg _) (fun i => ?_)
  simpa only [Finset.sum_apply] using affineHeight_le_sum (x i)
end Algebra
section Light
variable {s} {E : IntermediateField ℚ K} [Algebra.IsAlgebraic ℚ E] {x y : ι → K}
lemma OfLight.add (hx : s.OfLight E x) (hy : s.OfLight E y) :
    s.OfLight E (fun i => x i + y i) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  obtain ⟨_, hy', rfl⟩ := (s.ofLight_iff ..).mp hy
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.add hy', rfl⟩
lemma OfLight.mul (hx : s.OfLight E x) (hy : s.OfLight E y) :
    s.OfLight E (fun i => x i * y i) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  obtain ⟨_, hy', rfl⟩ := (s.ofLight_iff ..).mp hy
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.mul hy', rfl⟩
lemma OfLight.neg (hx : s.OfLight E x) :
    s.OfLight E (fun i => -x i) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.neg, rfl⟩
lemma OfLight.inv (hx : s.OfLight E x) :
    s.OfLight E (fun i => (x i)⁻¹) := by
  obtain ⟨_, hx', rfl⟩ := (s.ofLight_iff ..).mp hx
  exact (s.ofLight_iff ..).mpr ⟨_, hx'.inv, rfl⟩
lemma OfLight.sub (hx : s.OfLight E x) (hy : s.OfLight E y) :
    s.OfLight E (fun i => x i - y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
lemma ofLight_sum {J : Type*} {t : Finset J} {x : ι → J → K}
    (hx : ∀ j ∈ t, s.OfLight E fun i => x i j) :
    s.OfLight E fun i => ∑ j ∈ t, x i j := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.ofLight_const (zero_mem E)
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hx j (by simp)).add (ih (fun j' hj' => hx j' (Finset.mem_insert_of_mem hj')))
end Light
variable {s} in
lemma HeightO.mild [NumberField K] (f : K →+* ℂ) {x : ι → K} (hx : s.HeightO x) :
    s.Mild fun i => f (x i) := by
  obtain ⟨c, _, h⟩ := s.heightO_iff.mp hx
  refine ⟨(Module.finrank ℚ K : ℝ) * c, s.big_of_eventually (h.mono fun i hi =>
    (norm_map_le _ _).trans (exp_le_exp.mpr ?_))⟩
  rw [mul_assoc]
  refine mul_le_mul ?_ hi (height_nonneg _) (by positivity)
  rw [← jointDegree_const (ι := Unit)]
  exact_mod_cast jointDegree_le _
variable {s} {E : IntermediateField ℚ ℂ} [NumberField E] {x : ι → ℂ}
lemma OfLight.mild (hx : s.OfLight E x) : s.Mild x := by
  obtain ⟨y, hy, rfl⟩ := (s.ofLight_iff ..).mp hx
  exact hy.mild E.val.toRingHom
lemma OfLight.tiny_iff (hx : s.OfLight E x) :
    s.Tiny x ↔ ∀ᶠ i in s.U, x i = 0 := by
  rw [← not_iff_not, not_tiny_iff_inv, ← Ultrafilter.eventually_not]
  exact and_iff_left hx.inv.mild
end OAI.NumberTheory.Transcendence.ExpScale
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.FormalHeight ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open PowerSeries Real Emb
variable {K : Type*} [Field K] [CharZero K]
public def LinearJetHeight (f : K⟦X⟧) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, affineHeight (fun i : Fin (n+1) => coeff i f) ≤ C * (n+1)
namespace LinearJetHeight
variable {f g : K⟦X⟧}
lemma map_iff {L : Type*} [Field L] [CharZero L] (φ : K →+* L) :
    LinearJetHeight (map φ f) ↔ LinearJetHeight f := by
  simp_rw [LinearJetHeight, coeff_map, affineHeight_map φ (fun i : Fin (_+1) => coeff i f)]
variable [Algebra.IsAlgebraic ℚ K]
lemma family {ι : Type*} [Finite ι] {F : ι → K⟦X⟧} (h : ∀ i, LinearJetHeight (F i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, affineHeight (jetCoeffs n F) ≤ C * (n + 1) := by
  let := Fintype.ofFinite ι
  choose c hc hc' using h
  refine ⟨∑ i, c i, Finset.sum_nonneg fun _ _ => hc _, fun n => ?_⟩
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun _ _ => hc' _ n)
  exact affineHeight_le_sum_of_cover (fun _ _ => Set.finite_range _)
    (fun i => ⟨i.1, Finset.mem_univ _, i.2, rfl⟩)
lemma add (hf : LinearJetHeight f) (hg : LinearJetHeight g) : LinearJetHeight (f + g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨1+a+b, by positivity, fun n => ?_⟩
  simp_rw [map_add]
  refine (affineHeight_add_le (Set.finite_range _) (Set.finite_range _)).trans ?_
  linarith [hf n, hg n, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
lemma mul (hf : LinearJetHeight f) (hg : LinearJetHeight g) : LinearJetHeight (f * g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨1+(a+b), by positivity, fun n => ?_⟩
  have ba := (budget_logsAff (Set.finite_range _)).mono (hf n)
  have bb := (budget_logsAff (Set.finite_range _)).mono (hg n)
  rw [add_mul, add_mul, one_mul]
  refine ((budget_arch (by positivity)).add (ba.add bb)).aff ?_
  intro v i
  rw [coeff_mul]
  apply v.abv_sum_le_of_card
  · refine le_trans ?_ (add_one_le_exp _)
    rw [Finset.Nat.card_antidiagonal]
    exact_mod_cast (by omega : i.val + 1 ≤ n + 1 + 1)
  intro u hu
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu
  rw [map_mul, exp_add]
  refine mul_le_mul ?_ ?_ (v.abv.nonneg _) (exp_nonneg _)
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i : Fin (n+1) => coeff i f)) ⟨u.1,by omega⟩
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i : Fin (n+1) => coeff i g)) ⟨u.2,by omega⟩
lemma of_finite_range (h : (Set.range (fun i => coeff i f)).Finite) : LinearJetHeight f :=
  ⟨_, affineHeight_nonneg (fun i => coeff i f), fun n =>
    (affineHeight_comp_le h Fin.val).trans (le_mul_of_one_le_right
      (affineHeight_nonneg _) (by simp))⟩
lemma const (x : K) : LinearJetHeight (C x) := by
  refine of_finite_range (((Set.finite_singleton x).insert (0 : K)).subset ?_)
  rintro _ ⟨i,rfl⟩; by_cases h : i = 0 <;> simp [coeff_C,h]
end LinearJetHeight
variable [Algebra.IsAlgebraic ℚ K]
public def linearJetAlgebra (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    Subalgebra K K⟦X⟧ where
  carrier := {f | LinearJetHeight f}
  add_mem' := LinearJetHeight.add
  mul_mem' := LinearJetHeight.mul
  algebraMap_mem' x := by rw [PowerSeries.algebraMap_apply]; exact LinearJetHeight.const _
lemma mem_linearJetAlgebra (f : K⟦X⟧) : f ∈ linearJetAlgebra K ↔ LinearJetHeight f := Iff.rfl
lemma affineHeight_reciprocals (n : ℕ) :
    affineHeight (fun i : Fin (n+1) => (i.val : K)⁻¹) ≤ 7 * n := by
  have hd : (denom n 1 : ℝ) ≤ Real.exp (7*n) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr (denom.pos ..))]
    simpa only [Nat.cast_one, Real.log_one, add_zero, mul_one] using denom.log_bound n 1
  have hdσ (σ : K →+* ℂ) : ‖σ (denom n 1)‖ ≤ Real.exp (7*n) := by simpa using hd
  refine affineHeight_le_of_denom (Set.finite_range _) (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero n 1)) (isIntegral_natCast _) hdσ ?_ ?_
  · rintro ⟨i,hi⟩
    change IsIntegral ℤ (_ * (i : K)⁻¹)
    rcases Nat.eq_zero_or_pos i with rfl | hl
    · simp; exact isIntegral_zero
    obtain ⟨k,hk⟩ := (denom.dvd_self hl).trans (denom.dvd_mono (show i ≤ n by omega) le_rfl)
    rw [hk, Nat.cast_mul, mul_comm _ (k:K), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hl.ne'), mul_one]
    exact isIntegral_natCast _
  intro σ i
  rw [map_mul, norm_mul, map_inv₀, map_natCast σ i.val, norm_inv, Complex.norm_natCast]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hdσ σ)
  rcases Nat.eq_zero_or_pos i.val with h|h
  · simp [h]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
lemma LinearJetHeight.integrate {f : K⟦X⟧} (hf : LinearJetHeight f) :
    LinearJetHeight (Curves.FormalHol.prim f) := by
  obtain ⟨c, hc, hh⟩ := hf
  refine ⟨c + 7, by positivity, fun n => ?_⟩
  have hc' (i : ℕ) :
      coeff i (Curves.FormalHol.prim f) = coeff i.pred f * (i : K)⁻¹ := by
    cases i with
    | zero => simp [Curves.FormalHol.constantCoeff_prim]
    | succ => simp [Curves.FormalHol.coeff_succ_prim, div_eq_mul_inv]
  simp_rw [hc']
  rw [add_mul]
  refine (affineHeight_mul_le (Set.finite_range _) (Set.finite_range _)).trans
    (add_le_add ?_ ((affineHeight_reciprocals n).trans (by linarith)))
  exact (affineHeight_comp_le (Set.finite_range (fun i : Fin (n+1) => coeff i f))
    (fun i : Fin (n+1) => ⟨i.val.pred, (Nat.pred_le _).trans_lt i.isLt⟩)).trans (hh n)
end OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Transcendence.Curves
open Arith PowerSeries
lemma Series.inverse_mem {R S α : Type*} [CommRing R] [SetLike S R] [SubringClass S R]
    {b : Bound} (B : S) {f : Series R α b} (h : ∀ l, f l ∈ B) (ha : Series.aug f = 1) (l) :
    Ring.inverse f l ∈ B := by
  let φ : B →+* R := SubringClass.subtype B
  let g : Series B α b := Series.of fun l => ⟨_, h l⟩
  have hg : Series.map φ g = f := by apply Series.ext; intro l hl; simp only [Series.map_apply, g, Series.of_apply _ hl]; rfl
  have hu : Series.aug g = 1 := by
    rw [← hg, Series.aug_map] at ha
    ext
    exact ha
  rw [← hg, ← Series.map_ring_inverse _ (Series.isUnit_of_aug_one hu), Series.map_apply]
  exact (Ring.inverse g l).property
namespace FormalHol
variable {K α : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {ω : α → K⟦X⟧}
lemma frame_height (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (frame n ω l) := by
  by_cases hl : l.length ≤ n
  · rw [frame_apply n _ hl]
    clear hl
    induction l with
    | nil => rw [word]; exact (linearJetAlgebra K).one_mem
    | cons a l ih =>
      rw [word]
      exact ((h a).mul ih).integrate
  rw [Series.apply_long (frame n ω) hl]
  exact (linearJetAlgebra K).zero_mem
lemma frame_height_inv (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (Ring.inverse (frame n ω) l) :=
  Series.inverse_mem (linearJetAlgebra K) (frame_height h n) (aug_frame ..) l
end FormalHol
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.ME.Estimates ===
section
namespace OAI.NumberTheory.Transcendence.Exponential.ME
open Filter Param
private lemma iterated {P : Param → Prop}
    (h : ∀ᶠ z : ℕ in atTop, ∀ᶠ m : ℕ in atTop, P (z, m)) :
    ∀ᶠ p in large, P p := h
private lemma ev_nat_ge (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)
private lemma self_le_exp (x : ℝ) : x ≤ Real.exp x := by
  linarith [Real.add_one_le_exp x]
private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]
private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
private lemma exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) two_lt_exp_one
private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).mp h
private lemma pow_le_exp_mul {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ Real.exp ((n : ℝ) * x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx (self_le_exp x) n
private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_exp_one n
  rwa [← Real.exp_nat_mul, mul_one] at h
private lemma exp_half_mul_le_two_pow (m : ℕ) :
    Real.exp ((m : ℝ) / 2) ≤ (2 : ℝ) ^ m := by
  rw [show (m : ℝ) / 2 = (m : ℝ) * (1 / 2 : ℝ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two m
private lemma outer_const_le_exp : (10 ^ 6 / (1 - 1 / 2 : ℝ) ^ 7) ≤ Real.exp 27 := by
  calc
    (10 ^ 6 / (1 - 1 / 2 : ℝ) ^ 7) ≤ (2 : ℝ) ^ 27 := by norm_num
    _ ≤ Real.exp 27 := by simpa using two_pow_le_exp 27
private lemma outer_le_size (V : ℕ → ℝ) (hv : ∀ z, 1 ≤ V z) :
    ∀ᶠ z : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      0 < outer (z, m) (V z) ∧ outer (z, m) (V z) ≤ size (z, m) := by
  filter_upwards [eventually_ge_atTop 325] with z hz
  let pD : ℕ := D (z, 0)
  filter_upwards [ev_nat_ge ((27 + V z) * (pD : ℝ)), eventually_ge_atTop 1] with m hm hm1
  let p : Param := (z, m)
  have hV : 1 ≤ V z := hv z
  have hL : (1 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hk_ge : (27 + V z) * (p.D : ℝ) ≤ (p.k : ℝ) := by
    have hD : p.D = pD := rfl
    rw [hD]
    calc
      (27 + V z) * (pD : ℝ) ≤ (m : ℝ) := hm
      _ ≤ (m : ℝ) * (p.L : ℝ) := le_mul_of_one_le_right (by positivity) hL
      _ = (p.k : ℝ) := by simp [p, k]
  refine ⟨by unfold outer; positivity, ?_⟩
  change outer p (V z) ≤ size p
  unfold outer size
  calc
    (10 ^ 6 / (1 - 1 / 2 : ℝ) ^ 7) ^ (12 * p.k + p.D) * V z ^ p.D
        ≤ Real.exp 27 ^ (12 * p.k + p.D) * Real.exp (V z) ^ p.D := by
          gcongr
          · exact outer_const_le_exp
          · exact self_le_exp (V z)
    _ = Real.exp (27 * ((12 * p.k + p.D : ℕ) : ℝ) + (p.D : ℝ) * V z) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          ring_nf
    _ ≤ Real.exp ((z : ℝ) * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hz' : (325 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
          have hk0 : (0 : ℝ) ≤ (p.k : ℝ) := by positivity
          have h325 : 325 * (p.k : ℝ) ≤ (z : ℝ) * (p.k : ℝ) :=
            mul_le_mul_of_nonneg_right hz' hk0
          push_cast
          linarith
private lemma nvar_le_size :
    ∀ᶠ z : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      0 < nvar (z, m) ∧ (nvar (z, m) : ℝ) ≤ size (z, m) := by
  filter_upwards [eventually_ge_atTop 3] with z hz
  filter_upwards [eventually_ge_atTop (106 * z), eventually_ge_atTop 1] with m hm hm1
  let p : Param := (z, m)
  have hz1 : 0 < z := by omega
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hdpos : 0 < p.d := pow_pos hz1 _
  have hnv : 0 < p.nvar := Nat.mul_pos (Nat.mul_pos hdpos (Nat.mul_pos hdpos hkpos)) hLpos
  refine ⟨hnv, ?_⟩
  have hL_le_k : (p.L : ℝ) ≤ (p.k : ℝ) := by
    have : p.L ≤ p.k := Nat.le_mul_of_pos_left _ (show 0 < m by omega)
    exact_mod_cast this
  have h106 : (106 * z : ℝ) ≤ (p.k : ℝ) := by
    have h2 : m ≤ p.k := Nat.le_mul_of_pos_right _ hLpos
    exact_mod_cast hm.trans h2
  have hnv_eq : (p.nvar : ℝ) = (z : ℝ) ^ 106 * (p.k : ℝ) * (p.L : ℝ) := by
    simp only [p, nvar, ncol, d]
    push_cast
    ring
  change (p.nvar : ℝ) ≤ p.size
  rw [hnv_eq, size]
  calc
    (z : ℝ) ^ 106 * (p.k : ℝ) * (p.L : ℝ)
        ≤ Real.exp ((106 : ℝ) * (z : ℝ)) * Real.exp (p.k : ℝ) * Real.exp (p.L : ℝ) := by
          gcongr
          · exact pow_le_exp_mul (by positivity) 106
          · exact self_le_exp _
          · exact self_le_exp _
    _ = Real.exp (106 * (z : ℝ) + (p.k : ℝ) + (p.L : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp ((z : ℝ) * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hz' : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
          have h3k : 3 * (p.k : ℝ) ≤ (z : ℝ) * (p.k : ℝ) :=
            mul_le_mul_of_nonneg_right hz' (by positivity)
          linarith
theorem ArcEstimates.assemblyStep : ArcEstimates := by
  apply iterated
  filter_upwards [eventually_ge_atTop 10000] with z hz
  filter_upwards [eventually_ge_atTop (8 * z ^ 53), eventually_ge_atTop 1] with m hm hm1
  let p : Param := (z, m)
  refine ⟨2 * (z : ℝ) ^ 2 * (p.k : ℝ), ?_⟩
  have hz' : (10000 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by linarith
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hk1 : (1 : ℝ) ≤ (p.k : ℝ) := by exact_mod_cast hkpos
  have hdepth_pos : (0 : ℝ) < (p.depth : ℝ) := by
    dsimp only [p, depth]; positivity
  have hpy : p.y = ((z : ℝ) ^ 40)⁻¹ := by
    simp [p, y, depth]
  have hy_pos : 0 < p.y := by rw [hpy]; positivity
  have hy_le : p.y ≤ 1 / 8 := by
    rw [hpy, inv_le_comm₀ (by positivity) (by norm_num)]
    have h2 : (2 : ℝ) ^ 40 ≤ (z : ℝ) ^ 40 := pow_le_pow_left₀ (by norm_num) (by linarith) 40
    linarith [show (8 : ℝ) ≤ (2 : ℝ) ^ 40 by norm_num]
  have h8d : (total p.d : ℝ) ≤ (p.k : ℝ) := by
    have h1 : total p.d = 8 * z ^ 53 := rfl
    have h2 : m ≤ p.k := Nat.le_mul_of_pos_right _ hLpos
    exact_mod_cast (h1 ▸ hm.trans h2)
  refine ⟨hy_pos, hy_le, by positivity, ?_, ?_, ?_⟩
  · push_cast
    rw [y]
    have hne : (p.depth : ℝ) ≠ 0 := hdepth_pos.ne'
    have heq : (p.depth : ℝ) ^ 2 * (p.k : ℝ) * ((p.depth : ℝ)⁻¹) ^ 2 = (p.k : ℝ) := by
      field_simp
    rw [heq]
    have h2z2 : (1 : ℝ) ≤ 2 * (z : ℝ) ^ 2 := by nlinarith
    exact le_mul_of_one_le_left (by positivity) h2z2
  · have hbase : (10 ^ 6 / (p.y ^ 2) ^ 7) ≤ Real.exp (562 * (z : ℝ)) := by
      have heq : (10 ^ 6 / (p.y ^ 2) ^ 7) = 10 ^ 6 * (z : ℝ) ^ 560 := by
        rw [hpy, inv_pow, inv_pow, div_inv_eq_mul, ← pow_mul, ← pow_mul]
      rw [heq]
      have h10 : (10 : ℝ) ^ 6 ≤ (z : ℝ) ^ 2 := by nlinarith
      calc
        (10 : ℝ) ^ 6 * (z : ℝ) ^ 560 ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 560 := by gcongr
        _ = (z : ℝ) ^ 562 := by ring
        _ ≤ Real.exp (562 * (z : ℝ)) := by simpa using pow_le_exp_mul (by positivity) 562
    have hddk : (p.d : ℝ) * ((p.d : ℝ) * (p.k : ℝ)) ≤ Real.exp (106 * (z : ℝ) + (p.k : ℝ)) := by
      have heq : (p.d : ℝ) * ((p.d : ℝ) * (p.k : ℝ)) = (z : ℝ) ^ 106 * (p.k : ℝ) := by
        simp only [p, d]; push_cast; ring
      rw [heq, Real.exp_add]
      gcongr
      · simpa using pow_le_exp_mul (by positivity) 106
      · exact self_le_exp _
    calc
      (p.d : ℝ) * ((p.d : ℝ) * (p.k : ℝ)) *
          (Real.exp ((z : ℝ) ^ 2 * (p.k : ℝ)) *
            (10 ^ 6 / (p.y ^ 2) ^ 7) ^ (12 * p.k + total p.d))
          ≤ Real.exp (106 * (z : ℝ) + (p.k : ℝ)) *
            (Real.exp ((z : ℝ) ^ 2 * (p.k : ℝ)) *
              Real.exp (562 * (z : ℝ)) ^ (12 * p.k + total p.d)) := by
            gcongr
      _ = Real.exp (106 * (z : ℝ) + (p.k : ℝ) + (z : ℝ) ^ 2 * (p.k : ℝ) +
            ((12 * p.k + total p.d : ℕ) : ℝ) * (562 * (z : ℝ))) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
            ring_nf
      _ ≤ Real.exp (2 * (z : ℝ) ^ 2 * (p.k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            push_cast
            have h1 : 106 * (z : ℝ) ≤ 106 * (z : ℝ) * (p.k : ℝ) :=
              le_mul_of_one_le_right (by positivity) hk1
            have h2 : (p.k : ℝ) ≤ (z : ℝ) * (p.k : ℝ) :=
              le_mul_of_one_le_left (by positivity) hz1
            have h3 : (12 * (p.k : ℝ) + (total p.d : ℝ)) * (562 * (z : ℝ)) ≤
                7306 * (z : ℝ) * (p.k : ℝ) := by
              have := mul_le_mul_of_nonneg_right (show 12 * (p.k : ℝ) + (total p.d : ℝ) ≤ 13 * (p.k : ℝ) by linarith)
                (show (0 : ℝ) ≤ 562 * (z : ℝ) by positivity)
              linarith
            have h4 : 7413 * (z : ℝ) * (p.k : ℝ) ≤ (z : ℝ) ^ 2 * (p.k : ℝ) := by
              have hzz : 7413 * (z : ℝ) ≤ (z : ℝ) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hzz (by positivity)
            linarith
  · have h20 : 20 / p.y ≤ Real.exp (41 * (z : ℝ)) := by
      rw [hpy, div_inv_eq_mul]
      calc
        20 * (z : ℝ) ^ 40 ≤ (z : ℝ) * (z : ℝ) ^ 40 := by gcongr; linarith
        _ = (z : ℝ) ^ 41 := by ring
        _ ≤ Real.exp (41 * (z : ℝ)) := by simpa using pow_le_exp_mul (by positivity) 41
    calc
      (20 / p.y) ^ (12 * p.k) * Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)))
          ≤ Real.exp (41 * (z : ℝ)) ^ (12 * p.k) * Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            gcongr
      _ = Real.exp (((12 * p.k : ℕ) : ℝ) * (41 * (z : ℝ)) - (z : ℝ) ^ 43 * (p.k : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-32 * (2 * (z : ℝ) ^ 2 * (p.k : ℝ)) / p.y) := by
            apply Real.exp_le_exp.mpr
            rw [hpy, div_inv_eq_mul]
            have hz42 : (z : ℝ) ≤ (z : ℝ) ^ 42 := le_self_pow₀ hz1 (by norm_num)
            have hcmp : 492 * (z : ℝ) + 64 * (z : ℝ) ^ 42 ≤ (z : ℝ) ^ 43 := by
              have h556 : 556 * (z : ℝ) ^ 42 ≤ (z : ℝ) * (z : ℝ) ^ 42 :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              have hz43 : (z : ℝ) ^ 43 = (z : ℝ) * (z : ℝ) ^ 42 := by ring
              linarith
            have hmul := mul_le_mul_of_nonneg_right hcmp (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
            have h40 : -32 * (2 * (z : ℝ) ^ 2 * (p.k : ℝ)) * (z : ℝ) ^ 40 =
                -(64 * (z : ℝ) ^ 42 * (p.k : ℝ)) := by ring
            push_cast
            linarith
private theorem counts (da dk : ℕ) (ha : 0 < da) (hk : 0 < dk) (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ p : Param in large, p.CountCondition da dk A (Real.exp ((dk + 1 : ℝ) * p.budget)) := by
  apply iterated
  have hout := outer_le_size (fun z => (D (z, 0) : ℝ) + 1) (fun z => by
    have : (0 : ℝ) ≤ (D (z, 0) : ℝ) := by positivity
    linarith)
  filter_upwards [eventually_ge_atTop (max 10 (max (8 * (dk + 1)) (400 * (da * dk) + 1))),
    hout, nvar_le_size] with z hz hout_z hnv_z
  let C1 : ℝ := 2 + 3 * (z : ℝ) ^ 44 + (8 * (z : ℝ) ^ 53 + 1) * ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) + A
  filter_upwards [hout_z, hnv_z, ev_nat_ge C1, ev_nat_ge A, eventually_ge_atTop 1]
    with m hout_m hnv_m hmC1 hmA hm1
  let p : Param := (z, m)
  let K : ℝ := Real.exp ((dk + 1 : ℝ) * p.budget)
  have hz10 : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_trans (le_max_left ..) hz
  have hzdk : (8 * (dk + 1) : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast le_trans (le_trans (le_max_left ..) (le_max_right ..)) hz
  have hzdadk : (400 * (da * dk) : ℝ) < (z : ℝ) := by
    have : 400 * (da * dk) + 1 ≤ z := le_trans (le_trans (le_max_right ..) (le_max_right ..)) hz
    exact_mod_cast Nat.lt_of_succ_le this
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hk1 : (1 : ℝ) ≤ (p.k : ℝ) := by exact_mod_cast hkpos
  have hL1 : (1 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hLpos
  have hsz_pos : 0 < p.size := Real.exp_pos _
  have hjet : 0 < p.jetBound A ∧ p.jetBound A ≤ p.size := by
    refine ⟨by unfold jetBound; positivity, ?_⟩
    have hsrc_eq : (p.src : ℝ) = ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (p.L : ℝ) := by
      simp only [p, src, tests, H, depth]; push_cast; ring
    have hsrc1 : (p.src : ℝ) + 1 ≤ Real.exp (3 * (z : ℝ) ^ 44 + (m : ℝ)) := by
      have hz40 : (z : ℝ) ^ 40 ≤ (z : ℝ) ^ 44 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have h1 : (p.src : ℝ) + 1 ≤ (3 * (z : ℝ) ^ 44) * (2 : ℝ) ^ m := by
        rw [hsrc_eq]
        have hL2 : (p.L : ℝ) = (2 : ℝ) ^ m := by simp [p, L]
        rw [hL2]
        have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.one_le_two_pow
        have hz44 : (1 : ℝ) ≤ (z : ℝ) ^ 44 := one_le_pow₀ (by linarith)
        have h1' : (1 : ℝ) ≤ (z : ℝ) ^ 44 * (2 : ℝ) ^ m :=
          one_le_mul_of_one_le_of_one_le hz44 h2m
        have h2' : (z : ℝ) ^ 40 * (2 : ℝ) ^ m ≤ (z : ℝ) ^ 44 * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hz40 (by positivity)
        linarith
      calc
        (p.src : ℝ) + 1 ≤ (3 * (z : ℝ) ^ 44) * (2 : ℝ) ^ m := h1
        _ ≤ Real.exp (3 * (z : ℝ) ^ 44) * Real.exp (m : ℝ) := by
          gcongr
          · exact self_le_exp _
          · exact two_pow_le_exp m
        _ = Real.exp (3 * (z : ℝ) ^ 44 + (m : ℝ)) := (Real.exp_add ..).symm
    have hD1 : (p.D : ℝ) + 1 ≤ Real.exp (8 * (z : ℝ) ^ 53 + 1) := by
      have hDeq : (p.D : ℝ) = 8 * (z : ℝ) ^ 53 := by simp [p, D, total, d]
      rw [hDeq]
      exact self_le_exp _
    unfold jetBound size
    calc
      (p.L : ℝ) * (2 ^ p.L * (((p.src : ℝ) + 1) ^ p.L * ((p.D : ℝ) + 1) ^ p.src) * A ^ p.L)
          ≤ Real.exp (p.L : ℝ) * (Real.exp (p.L : ℝ) *
            (Real.exp (3 * (z : ℝ) ^ 44 + (m : ℝ)) ^ p.L *
              Real.exp (8 * (z : ℝ) ^ 53 + 1) ^ p.src) * Real.exp A ^ p.L) := by
            gcongr
            · exact self_le_exp _
            · exact two_pow_le_exp p.L
            · exact self_le_exp A
      _ = Real.exp ((p.L : ℝ) + (p.L : ℝ) + (p.L : ℝ) * (3 * (z : ℝ) ^ 44 + (m : ℝ)) +
            (p.src : ℝ) * (8 * (z : ℝ) ^ 53 + 1) + (p.L : ℝ) * A) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
            simp only [← Real.exp_add]
            ring_nf
      _ ≤ Real.exp ((z : ℝ) * (p.k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            rw [hsrc_eq]
            have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
            have hC1L : C1 * (p.L : ℝ) ≤ (p.k : ℝ) := by
              rw [hkeq]
              exact mul_le_mul_of_nonneg_right hmC1 (by positivity)
            have h2k : 2 * (p.k : ℝ) ≤ (z : ℝ) * (p.k : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            dsimp only [C1] at hC1L
            linarith
  have hKD : K ^ p.D ≤ Real.exp (p.k : ℝ) := by
    dsimp only [K]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hD_eq : (p.D : ℝ) = 8 * (z : ℝ) ^ 53 := by simp [p, D, total, d]
    have hbud : p.budget = (p.k : ℝ) / (z : ℝ) ^ 54 := rfl
    rw [hD_eq, hbud]
    have hzpos : (0 : ℝ) < (z : ℝ) := by linarith
    have heq : 8 * (z : ℝ) ^ 53 * (((dk : ℝ) + 1) * ((p.k : ℝ) / (z : ℝ) ^ 54)) =
        (8 * ((dk : ℝ) + 1) / (z : ℝ)) * (p.k : ℝ) := by
      field_simp
    rw [heq]
    have hfrac : 8 * ((dk : ℝ) + 1) / (z : ℝ) ≤ 1 := by
      rw [div_le_one hzpos]
      linarith
    exact mul_le_of_le_one_left (by positivity) hfrac
  have hz4 : (10000 : ℝ) ≤ (z : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hz10 4
    norm_num at this
    exact this
  have he : 0 < p.entryBound A K ∧ p.entryBound A K ≤ Real.exp ((z : ℝ) ^ 5 * (p.k : ℝ)) := by
    refine ⟨by unfold entryBound outer; have := hjet.1; positivity, ?_⟩
    have hAL : A ^ p.L ≤ Real.exp (p.k : ℝ) := by
      calc
        A ^ p.L ≤ Real.exp A ^ p.L := pow_le_pow_left₀ (by positivity) (self_le_exp A) _
        _ = Real.exp ((p.L : ℝ) * A) := (Real.exp_nat_mul ..).symm
        _ ≤ Real.exp (p.k : ℝ) := by
          apply Real.exp_le_exp.mpr
          have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
          rw [hkeq]
          exact mul_le_mul_of_nonneg_left hmA (by positivity) |>.trans_eq (mul_comm _ _)
    have hout_pos : 0 < p.outer ((p.D : ℝ) + 1) := hout_m.1
    have hout' : p.outer ((p.D : ℝ) + 1) ≤ p.size := hout_m.2
    unfold entryBound
    calc
      (K ^ p.D * A ^ p.L) * (K ^ p.D * p.jetBound A * (p.outer ((p.D : ℝ) + 1) * 2 ^ p.M))
          ≤ (Real.exp (p.k : ℝ) * Real.exp (p.k : ℝ)) *
            (Real.exp (p.k : ℝ) * p.size * (p.size * Real.exp (p.M : ℝ))) := by
            have hjet0 : 0 ≤ p.jetBound A := hjet.1.le
            have hout0 : 0 ≤ p.outer ((p.D : ℝ) + 1) := hout_pos.le
            have hsz0 : 0 ≤ p.size := hsz_pos.le
            gcongr
            · exact hjet.2
            · exact two_pow_le_exp p.M
      _ = Real.exp (3 * (p.k : ℝ) + 2 * ((z : ℝ) * (p.k : ℝ)) + (z : ℝ) ^ 4 * (p.k : ℝ)) := by
            dsimp only [p, size, M]
            simp only [← Real.exp_add]
            push_cast
            ring_nf
      _ ≤ Real.exp ((z : ℝ) ^ 5 * (p.k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hcmp : 3 + 2 * (z : ℝ) + (z : ℝ) ^ 4 ≤ (z : ℝ) ^ 5 := by
              have h2z4 : (z : ℝ) ^ 4 * 10 ≤ (z : ℝ) ^ 4 * (z : ℝ) :=
                mul_le_mul_of_nonneg_left hz10 (by positivity)
              have hz_le : (z : ℝ) ≤ (z : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
              have hz5 : (z : ℝ) ^ 5 = (z : ℝ) ^ 4 * (z : ℝ) := by ring
              linarith
            have := mul_le_mul_of_nonneg_right hcmp (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
            linarith
  have hratio : (p.nrow : ℝ) * (z : ℝ) ^ 5 ≤ 100 * (p.nvar : ℝ) := by
    have hnrow : (p.nrow : ℝ) =
        ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (p.L : ℝ) * ((z : ℝ) ^ 4 * (p.k : ℝ) * (8 * (z : ℝ) ^ 53 + 1)) := by
      simp only [p, nrow, src, tests, H, depth, M, D, total, d]
      push_cast
      ring
    have hnvar : (p.nvar : ℝ) = (z : ℝ) ^ 106 * (p.k : ℝ) * (p.L : ℝ) := by
      simp only [p, nvar, ncol, d]
      push_cast
      ring
    rw [hnrow, hnvar]
    have hz40 : (z : ℝ) ^ 40 ≤ (z : ℝ) ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hz53 : (1 : ℝ) ≤ (z : ℝ) ^ 53 := one_le_pow₀ (by linarith)
    have h1 : ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (8 * (z : ℝ) ^ 53 + 1) ≤
        2 * (z : ℝ) ^ 44 * (9 * (z : ℝ) ^ 53) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1
      (show (0 : ℝ) ≤ (z : ℝ) ^ 4 * (z : ℝ) ^ 5 * ((p.k : ℝ) * (p.L : ℝ)) by positivity)
    have h3 : (2 * (z : ℝ) ^ 44 * (9 * (z : ℝ) ^ 53)) *
        ((z : ℝ) ^ 4 * (z : ℝ) ^ 5 * ((p.k : ℝ) * (p.L : ℝ))) =
        18 * ((z : ℝ) ^ 106 * (p.k : ℝ) * (p.L : ℝ)) := by ring
    have h4 : ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (p.L : ℝ) *
        ((z : ℝ) ^ 4 * (p.k : ℝ) * (8 * (z : ℝ) ^ 53 + 1)) * (z : ℝ) ^ 5 =
        ((z : ℝ) ^ 40 + (z : ℝ) ^ 44) * (8 * (z : ℝ) ^ 53 + 1) *
          ((z : ℝ) ^ 4 * (z : ℝ) ^ 5 * ((p.k : ℝ) * (p.L : ℝ))) := by ring
    have hpos : (0 : ℝ) ≤ (z : ℝ) ^ 106 * (p.k : ℝ) * (p.L : ℝ) := by positivity
    linarith
  have hbase :
      0 ≤ 4 * ((p.nvar : ℝ) * (p.entryBound A K * p.size)) + 1 ∧
      4 * ((p.nvar : ℝ) * (p.entryBound A K * p.size)) + 1 ≤
        Real.exp (2 * (z : ℝ) ^ 5 * (p.k : ℝ)) := by
    have h1 : 0 ≤ 4 * ((p.nvar : ℝ) * (p.entryBound A K * p.size)) + 1 := by
      have := he.1; positivity
    refine ⟨h1, ?_⟩
    have hprod : (p.nvar : ℝ) * (p.entryBound A K * p.size) ≤
        Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by
      calc
        (p.nvar : ℝ) * (p.entryBound A K * p.size)
            ≤ p.size * (Real.exp ((z : ℝ) ^ 5 * (p.k : ℝ)) * p.size) := by
              have he0 : 0 ≤ p.entryBound A K := he.1.le
              have hsz0 : 0 ≤ p.size := hsz_pos.le
              gcongr
              · exact hnv_m.2
              · exact he.2
        _ = Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by
              dsimp only [p, size]; simp only [← Real.exp_add]; ring_nf
    have hexp1 : 1 ≤ Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) :=
      Real.one_le_exp (by positivity)
    calc
      4 * ((p.nvar : ℝ) * (p.entryBound A K * p.size)) + 1
          ≤ 5 * Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by linarith
      _ ≤ Real.exp 5 * Real.exp (((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := by
          gcongr; exact self_le_exp 5
      _ = Real.exp (5 + ((z : ℝ) ^ 5 + 2 * (z : ℝ)) * (p.k : ℝ)) := (Real.exp_add ..).symm
      _ ≤ Real.exp (2 * (z : ℝ) ^ 5 * (p.k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h5k : (5 : ℝ) ≤ 5 * (p.k : ℝ) := by linarith
          have hz5 : 5 + 2 * (z : ℝ) ≤ (z : ℝ) ^ 5 := by
            have h1 : (10000 : ℝ) * (z : ℝ) ≤ (z : ℝ) ^ 4 * (z : ℝ) :=
              mul_le_mul_of_nonneg_right hz4 (by positivity)
            have hz5_eq : (z : ℝ) ^ 5 = (z : ℝ) ^ 4 * (z : ℝ) := by ring
            linarith
          have hmul := mul_le_mul_of_nonneg_right hz5 (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
          linarith
  unfold CountCondition
  refine lt_of_le_of_lt (pow_le_pow_left₀ hbase.1 hbase.2 _) ?_
  dsimp only [p, size]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_lt_exp]
  have hnv_pos : (0 : ℝ) < (p.nvar : ℝ) := by exact_mod_cast hnv_m.1
  have hk_pos : (0 : ℝ) < (p.k : ℝ) := by exact_mod_cast hkpos
  push_cast
  have hmul : (2 * ((p.nrow : ℝ) * ((da : ℝ) * (dk : ℝ)))) * (2 * (z : ℝ) ^ 5) ≤
      400 * ((da : ℝ) * (dk : ℝ)) * (p.nvar : ℝ) := by
    have hdadk0 : (0 : ℝ) ≤ (da : ℝ) * (dk : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hratio hdadk0
    linarith
  have hstrict : 400 * ((da : ℝ) * (dk : ℝ)) * (p.nvar : ℝ) < (p.nvar : ℝ) * (z : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hzdadk hnv_pos
    linarith
  have hlt : (2 * ((p.nrow : ℝ) * ((da : ℝ) * (dk : ℝ)))) * (2 * (z : ℝ) ^ 5) <
      (p.nvar : ℝ) * (z : ℝ) := lt_of_le_of_lt hmul hstrict
  have hlt_k := mul_lt_mul_of_pos_right hlt hk_pos
  linarith
private theorem jet_est (a0 : ℝ) (ha : 1 ≤ a0) :
    ∀ᶠ p : Param in large,
      let E := jetErr (a0 * (p.D + 1 : ℝ)) p.precision p.H p.D p.tests p.L
      0 < E ∧ E ≤ p.goal ^ 2 := by
  apply iterated
  filter_upwards [eventually_ge_atTop 20] with z hz
  let pD : ℕ := D (z, 0)
  let A : ℝ := a0 * ((pD : ℝ) + 1)
  let C_m : ℝ := max (4 * (A * Real.exp 1)) (max (A + 2) (max ((pD : ℝ) + 1) (((pD : ℝ) + 1) * (z : ℝ) ^ 40)))
  filter_upwards [ev_nat_ge C_m, eventually_ge_atTop 1] with m hm hm1
  let p : Param := (z, m)
  have hDeq : p.D = pD := rfl
  have hz' : (20 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hL1 : (1 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hLpos
  have hk1 : (1 : ℝ) ≤ (p.k : ℝ) := by exact_mod_cast hkpos
  have hm_le_k : (m : ℝ) ≤ (p.k : ℝ) := by
    have : m ≤ p.k := Nat.le_mul_of_pos_right _ hLpos
    exact_mod_cast this
  have hApos : 0 < A := by dsimp only [A]; positivity
  have hHpos : (0 : ℝ) < (p.H : ℝ) := by dsimp only [p, H, L]; positivity
  let err := Real.exp A * (A ^ p.H * (Real.exp (p.H : ℝ) / (p.H : ℝ) ^ p.H) * 2)
  have he : 0 < err ∧ err ≤ p.goal ^ 4 := by
    refine ⟨by dsimp only [err]; positivity, ?_⟩
    have hfrac : A * Real.exp 1 / (p.H : ℝ) ≤ Real.exp (-((m : ℝ) / 4)) := by
      have h1 : A * Real.exp 1 ≤ Real.exp ((m : ℝ) / 4) := by
        have h4 : A * Real.exp 1 ≤ (m : ℝ) / 4 := by
          have : 4 * (A * Real.exp 1) ≤ (m : ℝ) := le_trans (le_max_left ..) hm
          linarith
        exact h4.trans (self_le_exp _)
      have h2 : Real.exp ((m : ℝ) / 4) * Real.exp ((m : ℝ) / 4) ≤ (p.H : ℝ) := by
        rw [← Real.exp_add, show (m : ℝ) / 4 + (m : ℝ) / 4 = (m : ℝ) / 2 by ring]
        have hz44 : (1 : ℝ) ≤ (z : ℝ) ^ 44 := one_le_pow₀ (by linarith)
        have hH_eq : (p.H : ℝ) = (z : ℝ) ^ 44 * (2 : ℝ) ^ m := by simp [p, H, L]
        rw [hH_eq]
        calc
          Real.exp ((m : ℝ) / 2) ≤ (2 : ℝ) ^ m := exp_half_mul_le_two_pow m
          _ ≤ (z : ℝ) ^ 44 * (2 : ℝ) ^ m := le_mul_of_one_le_left (by positivity) hz44
      rw [div_le_iff₀ hHpos, Real.exp_neg]
      calc
        A * Real.exp 1 = (A * Real.exp 1 * Real.exp ((m : ℝ) / 4)) * (Real.exp ((m : ℝ) / 4))⁻¹ := by
          field_simp
        _ ≤ (Real.exp ((m : ℝ) / 4) * Real.exp ((m : ℝ) / 4)) * (Real.exp ((m : ℝ) / 4))⁻¹ := by
          gcongr
        _ ≤ (p.H : ℝ) * (Real.exp ((m : ℝ) / 4))⁻¹ := by gcongr
        _ = (Real.exp ((m : ℝ) / 4))⁻¹ * (p.H : ℝ) := mul_comm _ _
    have hpow : A ^ p.H * (Real.exp (p.H : ℝ) / (p.H : ℝ) ^ p.H) ≤
        Real.exp (-((z : ℝ) ^ 44 * (p.k : ℝ) / 4)) := by
      have heq : A ^ p.H * (Real.exp (p.H : ℝ) / (p.H : ℝ) ^ p.H) =
          (A * Real.exp 1 / (p.H : ℝ)) ^ p.H := by
        rw [div_pow, mul_pow A (Real.exp 1), ← Real.exp_nat_mul, mul_one]
        ring
      rw [heq]
      calc
        (A * Real.exp 1 / (p.H : ℝ)) ^ p.H ≤ Real.exp (-((m : ℝ) / 4)) ^ p.H :=
          pow_le_pow_left₀ (by positivity) hfrac _
        _ = Real.exp (-((z : ℝ) ^ 44 * (p.k : ℝ) / 4)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          simp only [p, H, k]
          push_cast
          ring
    dsimp only [err]
    rw [goal, ← Real.exp_nat_mul]
    calc
      Real.exp A * (A ^ p.H * (Real.exp (p.H : ℝ) / (p.H : ℝ) ^ p.H) * 2)
          ≤ Real.exp A * (Real.exp (-((z : ℝ) ^ 44 * (p.k : ℝ) / 4)) * Real.exp 2) := by
            gcongr
            exact self_le_exp 2
      _ = Real.exp (A + 2 - (z : ℝ) ^ 44 * (p.k : ℝ) / 4) := by
            simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((4 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hA2 : A + 2 ≤ (p.k : ℝ) :=
              (le_trans (le_trans (le_max_left ..) (le_max_right ..)) hm).trans hm_le_k
            have hz43 : (1 : ℝ) ≤ (z : ℝ) ^ 43 := one_le_pow₀ (by linarith)
            have hA2' : (p.k : ℝ) ≤ (z : ℝ) ^ 43 * (p.k : ℝ) :=
              le_mul_of_one_le_left (by positivity) hz43
            have hz44 : 20 * ((z : ℝ) ^ 43 * (p.k : ℝ)) ≤ (z : ℝ) ^ 44 * (p.k : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_right hz' (by positivity : (0 : ℝ) ≤ (z : ℝ) ^ 43 * (p.k : ℝ))
              have h2 : (z : ℝ) * ((z : ℝ) ^ 43 * (p.k : ℝ)) = (z : ℝ) ^ 44 * (p.k : ℝ) := by ring
              linarith
            push_cast
            linarith
  let core := (2 : ℝ) ^ p.D * (p.precision + err)
  have hc : 0 < core ∧ core ≤ p.goal ^ 3 := by
    refine ⟨by dsimp only [core]; unfold precision; have := he.1; positivity, ?_⟩
    have hprec : p.precision ≤ p.goal ^ 4 := by
      dsimp only [p, precision, goal]
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hz44 : 4 * ((z : ℝ) ^ 43 * (p.k : ℝ)) ≤ (z : ℝ) ^ 44 * (p.k : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ (z : ℝ) by linarith)
          (by positivity : (0 : ℝ) ≤ (z : ℝ) ^ 43 * (p.k : ℝ))
        have h2 : (z : ℝ) * ((z : ℝ) ^ 43 * (p.k : ℝ)) = (z : ℝ) ^ 44 * (p.k : ℝ) := by ring
        linarith
      push_cast
      linarith
    dsimp only [core]
    rw [goal, ← Real.exp_nat_mul]
    calc
      (2 : ℝ) ^ p.D * (p.precision + err)
          ≤ (2 : ℝ) ^ p.D * (2 * p.goal ^ 4) := by
            gcongr; linarith [he.2]
      _ = (2 : ℝ) ^ (p.D + 1) * Real.exp ((4 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            dsimp only [p, goal]; rw [← Real.exp_nat_mul, pow_succ]; ring
      _ ≤ Real.exp ((p.D + 1 : ℕ) : ℝ) * Real.exp ((4 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            gcongr; exact two_pow_le_exp (p.D + 1)
      _ = Real.exp (((p.D : ℝ) + 1) + (4 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            rw [← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp ((3 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hDk : (p.D : ℝ) + 1 ≤ (p.k : ℝ) := by
              rw [hDeq]
              exact (le_trans (le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))) hm).trans hm_le_k
            have hz43 : (1 : ℝ) ≤ (z : ℝ) ^ 43 := one_le_pow₀ (by linarith)
            have hDk' : (p.k : ℝ) ≤ (z : ℝ) ^ 43 * (p.k : ℝ) :=
              le_mul_of_one_le_left (by positivity) hz43
            push_cast
            linarith
  change 0 < jetErr A p.precision p.H p.D p.tests p.L ∧
      jetErr A p.precision p.H p.D p.tests p.L ≤ p.goal ^ 2
  unfold jetErr
  refine ⟨by have := hc.1; dsimp only [core] at this; positivity, ?_⟩
  have hL1_le : (p.L : ℝ) + 1 ≤ Real.exp ((m : ℝ) + 1) := by
    have hL2 : (p.L : ℝ) = (2 : ℝ) ^ m := by simp [p, L]
    have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.one_le_two_pow
    calc
      (p.L : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by rw [hL2, pow_succ]; linarith
      _ ≤ Real.exp ((m + 1 : ℕ) : ℝ) := two_pow_le_exp (m + 1)
      _ = Real.exp ((m : ℝ) + 1) := by push_cast; rfl
  have hD_tests : ((p.D : ℝ) + 1) ^ p.tests ≤ Real.exp (p.k : ℝ) := by
    calc
      ((p.D : ℝ) + 1) ^ p.tests ≤ Real.exp ((p.D : ℝ) + 1) ^ p.tests :=
        pow_le_pow_left₀ (by positivity) (self_le_exp _) _
      _ = Real.exp ((p.tests : ℝ) * ((p.D : ℝ) + 1)) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp (p.k : ℝ) := by
        apply Real.exp_le_exp.mpr
        have hteq : (p.tests : ℝ) = (z : ℝ) ^ 40 * (p.L : ℝ) := by simp [p, tests, depth]
        have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
        have hmD : ((p.D : ℝ) + 1) * (z : ℝ) ^ 40 ≤ (m : ℝ) := by
          rw [hDeq]
          exact le_trans (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))) hm
        rw [hteq, hkeq]
        have := mul_le_mul_of_nonneg_right hmD (by positivity : (0 : ℝ) ≤ (p.L : ℝ))
        linarith
  calc
    ((p.L : ℝ) + 1) ^ p.L * (((p.D : ℝ) + 1) ^ p.tests * core)
        ≤ Real.exp ((m : ℝ) + 1) ^ p.L * (Real.exp (p.k : ℝ) * p.goal ^ 3) := by
          have := hc.1
          gcongr
          exact hc.2
    _ = Real.exp ((p.L : ℝ) * ((m : ℝ) + 1) + (p.k : ℝ) + (3 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
          dsimp only [p, goal]
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          ring_nf
    _ ≤ Real.exp ((2 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
          have hL_le_k : (p.L : ℝ) ≤ (p.k : ℝ) := by
            have : p.L ≤ p.k := Nat.le_mul_of_pos_left _ (show 0 < m by omega)
            exact_mod_cast this
          have hz43 : (3 : ℝ) ≤ (z : ℝ) ^ 43 :=
            le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
          have h3k : 3 * (p.k : ℝ) ≤ (z : ℝ) ^ 43 * (p.k : ℝ) :=
            mul_le_mul_of_nonneg_right hz43 (by positivity)
          push_cast
          linarith
    _ = p.goal ^ 2 := by dsimp only [p, goal]; rw [← Real.exp_nat_mul]
theorem AuxEstimates.assemblyStep : AuxEstimates where
  count := counts
  transfer c hc V hv a := by
    obtain ⟨a0, ha, h0⟩ : ∃ a0 : ℝ, 1 ≤ a0 ∧ ‖a‖ ≤ a0 := ⟨_, le_max_left .., le_max_right ..⟩
    refine (jet_est a0 ha).mp (iterated ?_)
    filter_upwards [eventually_ge_atTop 10, ev_nat_ge (10 / c),
      outer_le_size V hv, nvar_le_size] with z hz10 hzc hout_z hnv_z
    let pD : ℕ := D (z, 0)
    let C_m : ℝ := max (2 * (a0 * ((pD : ℝ) + 1)))
      ((z : ℝ) ^ 40 + 1 + ((pD : ℝ) + 1) * (z : ℝ) ^ 40)
    filter_upwards [hout_z, hnv_z, ev_nat_ge C_m, eventually_ge_atTop 1]
      with m hout_m hnv_m hmC hm1
    let p : Param := (z, m)
    intro he
    refine ⟨a0 * (p.D + 1 : ℝ),
      mul_le_mul_of_nonneg_right h0 (by positivity), ?_⟩
    have hz' : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz10
    have hcz : (10 : ℝ) ≤ c * (z : ℝ) := by
      have := (div_le_iff₀ hc).mp hzc
      linarith
    have hLpos : 0 < p.L := pow_pos (by decide) m
    have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
    have hk1 : (1 : ℝ) ≤ (p.k : ℝ) := by exact_mod_cast hkpos
    have hL_le_k : (p.L : ℝ) ≤ (p.k : ℝ) := by
      have : p.L ≤ p.k := Nat.le_mul_of_pos_left _ (show 0 < m by omega)
      exact_mod_cast this
    have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
    have hDeq : p.D = pD := rfl
    have hsz_pos : 0 < p.size := Real.exp_pos _
    have htsz_pos : 0 < p.testSize := Real.exp_pos _
    have hout_pos : 0 < p.outer (V z) := hout_m.1
    have hout_le : p.outer (V z) ≤ p.size := hout_m.2
    have hnv_le : (p.nvar : ℝ) ≤ p.size := hnv_m.2
    constructor
    · have htests1 : (p.tests : ℝ) + 1 ≤ Real.exp ((z : ℝ) ^ 40 + 1 + (m : ℝ)) := by
        have hteq : (p.tests : ℝ) = (z : ℝ) ^ 40 * (2 : ℝ) ^ m := by simp [p, tests, depth, L]
        have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.one_le_two_pow
        have h1 : (p.tests : ℝ) + 1 ≤ ((z : ℝ) ^ 40 + 1) * (2 : ℝ) ^ m := by
          rw [hteq]; nlinarith
        calc
          (p.tests : ℝ) + 1 ≤ ((z : ℝ) ^ 40 + 1) * (2 : ℝ) ^ m := h1
          _ ≤ Real.exp ((z : ℝ) ^ 40 + 1) * Real.exp (m : ℝ) := by
            gcongr
            · exact self_le_exp _
            · exact two_pow_le_exp m
          _ = Real.exp ((z : ℝ) ^ 40 + 1 + (m : ℝ)) := (Real.exp_add ..).symm
      dsimp only [p, size, testSize]
      calc
        (p.L : ℝ) * (Real.exp ((z : ℝ) * (p.k : ℝ)) *
            (((p.tests : ℝ) + 1) ^ p.L * ((p.D : ℝ) + 1) ^ p.tests))
            ≤ Real.exp (p.L : ℝ) * (Real.exp ((z : ℝ) * (p.k : ℝ)) *
              (Real.exp ((z : ℝ) ^ 40 + 1 + (m : ℝ)) ^ p.L *
                Real.exp ((p.D : ℝ) + 1) ^ p.tests)) := by
              gcongr
              · exact self_le_exp _
              · exact self_le_exp _
        _ = Real.exp ((p.L : ℝ) + (z : ℝ) * (p.k : ℝ) +
              (p.L : ℝ) * ((z : ℝ) ^ 40 + 1 + (m : ℝ)) + (p.tests : ℝ) * ((p.D : ℝ) + 1)) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
              simp only [← Real.exp_add]
              ring_nf
        _ ≤ Real.exp ((z : ℝ) ^ 2 * (p.k : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hteq : (p.tests : ℝ) = (z : ℝ) ^ 40 * (p.L : ℝ) := by simp [p, tests, depth]
              have hm2 : (z : ℝ) ^ 40 + 1 + ((p.D : ℝ) + 1) * (z : ℝ) ^ 40 ≤ (m : ℝ) := by
                rw [hDeq]; exact le_trans (le_max_right ..) hmC
              rw [hteq]
              have hprod : ((z : ℝ) ^ 40 + 1 + ((p.D : ℝ) + 1) * (z : ℝ) ^ 40) * (p.L : ℝ) ≤ (p.k : ℝ) := by
                rw [hkeq]; exact mul_le_mul_of_nonneg_right hm2 (by positivity)
              have hz2 : ((z : ℝ) + 3) * (p.k : ℝ) ≤ (z : ℝ) ^ 2 * (p.k : ℝ) :=
                mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
              linarith
    · dsimp only [p, H, L]; positivity
    · have hm_le_L : (m : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
      have h1 : 2 * (a0 * ((p.D : ℝ) + 1)) ≤ (m : ℝ) := by
        rw [hDeq]; exact le_trans (le_max_left ..) hmC
      have hz44 : (1 : ℝ) ≤ (z : ℝ) ^ 44 := one_le_pow₀ (by linarith)
      have hHeq : (p.H : ℝ) = (z : ℝ) ^ 44 * (p.L : ℝ) := by simp [p, H]
      rw [hHeq]
      exact (h1.trans hm_le_L).trans (le_mul_of_one_le_left (by positivity) hz44)
    · have hhalf : Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)) - 1) ≤ p.goal / 2 := by
        dsimp only [p, goal]
        rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
        gcongr
        simpa [one_div] using exp_neg_one_lt_half.le
      have hncol_L : ((p.ncol * p.L : ℕ) : ℝ) ≤ p.size := hnv_le
      calc
        ((p.ncol * p.L : ℕ) : ℝ) *
            (p.size * jetErr (a0 * ((p.D : ℝ) + 1)) p.precision p.H p.D p.tests p.L * p.outer (V z))
            ≤ p.size * (p.size * p.goal ^ 2 * p.size) := by
              have he0 : 0 ≤ jetErr (a0 * ((p.D : ℝ) + 1)) p.precision p.H p.D p.tests p.L := he.1.le
              have hout0 : 0 ≤ p.outer (V z) := hout_pos.le
              have hsz0 : 0 ≤ p.size := hsz_pos.le
              gcongr
              exact he.2
        _ = Real.exp (3 * ((z : ℝ) * (p.k : ℝ)) + (2 : ℕ) * -((z : ℝ) ^ 43 * (p.k : ℝ))) := by
              dsimp only [p, size, goal]
              rw [← Real.exp_nat_mul]
              simp only [← Real.exp_add]
              ring_nf
        _ ≤ Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)) - 1) := by
              apply Real.exp_le_exp.mpr
              have hz43_gt : 3 * (z : ℝ) + 1 ≤ (z : ℝ) ^ 43 := by
                have h42 : (10 : ℝ) ≤ (z : ℝ) ^ 42 :=
                  le_trans hz' (le_self_pow₀ (by linarith) (by norm_num))
                have h43 : (z : ℝ) ^ 43 = (z : ℝ) * (z : ℝ) ^ 42 := by ring
                nlinarith
              have hmul := mul_le_mul_of_nonneg_right hz43_gt (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
              push_cast
              linarith
        _ ≤ p.goal / 2 := hhalf
    · refine le_trans (Real.exp_le_exp.mpr ?_) exp_neg_one_lt_half.le
      have hz40 : (z : ℝ) ≤ (p.depth : ℝ) := by
        simp only [p, depth]; push_cast; exact le_self_pow₀ (by linarith) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hz40 hc.le
      linarith
    · have hhalf : Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)) - 1) ≤ p.goal / 2 := by
        dsimp only [p, goal]
        rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
        gcongr
        simpa [one_div] using exp_neg_one_lt_half.le
      have hncol : (p.ncol : ℝ) ≤ p.size := by
        have h1 : p.ncol ≤ p.nvar := Nat.le_mul_of_pos_right _ hLpos
        exact (Nat.cast_le.mpr h1).trans hnv_le
      have hfac1 : (p.ncol : ℝ) * (p.testSize * p.outer (V z)) + 1 ≤
          Real.exp (1 + (2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := by
        have hp1 : (p.ncol : ℝ) * (p.testSize * p.outer (V z)) ≤
            Real.exp ((2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := by
          calc
            (p.ncol : ℝ) * (p.testSize * p.outer (V z))
                ≤ p.size * (p.testSize * p.size) := by
                  have hout0 : 0 ≤ p.outer (V z) := hout_pos.le
                  have hsz0 : 0 ≤ p.size := hsz_pos.le
                  have htsz0 : 0 ≤ p.testSize := htsz_pos.le
                  gcongr
            _ = Real.exp ((2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := by
                  dsimp only [p, size, testSize]; simp only [← Real.exp_add]; ring_nf
        have hexp1 : 1 ≤ Real.exp ((2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) :=
          Real.one_le_exp (by positivity)
        calc
          (p.ncol : ℝ) * (p.testSize * p.outer (V z)) + 1
              ≤ 2 * Real.exp ((2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := by linarith
          _ ≤ Real.exp 1 * Real.exp ((2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := by
              gcongr; exact two_le_exp_one
          _ = Real.exp (1 + (2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) := (Real.exp_add ..).symm
      have hfac2 : (Real.exp (-c * (p.depth : ℝ)) / (1 / 2)) ^ p.M ≤
          Real.exp (((z : ℝ) ^ 4 - c * (z : ℝ) ^ 44) * (p.k : ℝ)) := by
        have hstep : Real.exp (-c * (p.depth : ℝ)) / (1 / 2) ≤
            Real.exp (1 - c * (z : ℝ) ^ 40) := by
          rw [div_div_eq_mul_div, div_one, mul_comm, show (p.depth : ℝ) = (z : ℝ) ^ 40 by simp [p, depth]]
          calc
            2 * Real.exp (-c * (z : ℝ) ^ 40) ≤ Real.exp 1 * Real.exp (-c * (z : ℝ) ^ 40) := by
              gcongr; exact two_le_exp_one
            _ = Real.exp (1 - c * (z : ℝ) ^ 40) := by rw [← Real.exp_add]; ring_nf
        calc
          (Real.exp (-c * (p.depth : ℝ)) / (1 / 2)) ^ p.M
              ≤ Real.exp (1 - c * (z : ℝ) ^ 40) ^ p.M := pow_le_pow_left₀ (by positivity) hstep _
          _ = Real.exp (((z : ℝ) ^ 4 - c * (z : ℝ) ^ 44) * (p.k : ℝ)) := by
              rw [← Real.exp_nat_mul]
              congr 1
              simp only [p, M]; push_cast; ring
      calc
        ((p.ncol : ℝ) * (p.testSize * p.outer (V z)) + 1) *
            (Real.exp (-c * (p.depth : ℝ)) / (1 / 2)) ^ p.M
            ≤ Real.exp (1 + (2 * (z : ℝ) + (z : ℝ) ^ 2) * (p.k : ℝ)) *
              Real.exp (((z : ℝ) ^ 4 - c * (z : ℝ) ^ 44) * (p.k : ℝ)) := by gcongr
        _ = Real.exp (1 + (2 * (z : ℝ) + (z : ℝ) ^ 2 + (z : ℝ) ^ 4 - c * (z : ℝ) ^ 44) * (p.k : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)) - 1) := by
            apply Real.exp_le_exp.mpr
            have hz1_43 : (z : ℝ) ≤ (z : ℝ) ^ 43 := le_self_pow₀ (by linarith) (by norm_num)
            have hz2_43 : (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 43 := pow_le_pow_right₀ (by linarith) (by norm_num)
            have hz4_43 : (z : ℝ) ^ 4 ≤ (z : ℝ) ^ 43 := pow_le_pow_right₀ (by linarith) (by norm_num)
            have hcz44 : 10 * (z : ℝ) ^ 43 ≤ c * (z : ℝ) ^ 44 := by
              have heq : c * (z : ℝ) ^ 44 = (c * (z : ℝ)) * (z : ℝ) ^ 43 := by ring
              rw [heq]
              exact mul_le_mul_of_nonneg_right hcz (by positivity)
            have hsum : 2 * (z : ℝ) + (z : ℝ) ^ 2 + (z : ℝ) ^ 4 + 3 * (z : ℝ) ^ 43 ≤ c * (z : ℝ) ^ 44 := by
              linarith
            have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
            have h2k : (2 : ℝ) ≤ 2 * (z : ℝ) ^ 43 * (p.k : ℝ) := by
              have hz43_1 : (1 : ℝ) ≤ (z : ℝ) ^ 43 := one_le_pow₀ (by linarith)
              have h1 := one_le_mul_of_one_le_of_one_le hz43_1 hk1
              linarith
            linarith
        _ ≤ p.goal / 2 := hhalf
private theorem lw_small (j D : ℕ) (hj : 0 < j) (hd : 0 < D) (R : ℝ) (hr : 1 ≤ R) :
    ∀ᶠ p : Param in large, ∀ T tiny : ℝ, 1 ≤ T → T ≤ Real.exp ((p.k : ℝ) / p.1) →
      0 < tiny → tiny ≤ p.goal →
      LW.Small j D p.L R T tiny := by
  apply iterated
  filter_upwards [eventually_ge_atTop (max 8 (2 * (j + 1) + 2))] with z hz
  let CH : ℝ := 2 * ((j : ℝ) + 1) * ((D : ℝ) * (2 * R))
  let C1 : ℝ := 4 * ((j : ℝ) + 1) ^ 2 + 2 * ((j : ℝ) + 1) + CH
  let C2 : ℝ := 8 * ((j : ℝ) + 3 * R + 1 + CH)
  filter_upwards [eventually_ge_atTop 4, ev_nat_ge C1, ev_nat_ge C2] with m hm4 hm1 hm2
  let p : Param := (z, m)
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hL1 : (1 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hLpos
  have hk4 : (4 : ℝ) ≤ (p.k : ℝ) := by
    have : 4 ≤ p.k := hm4.trans (Nat.le_mul_of_pos_right _ hLpos)
    exact_mod_cast this
  have hkeq : (p.k : ℝ) = (m : ℝ) * (p.L : ℝ) := by simp [p, k]
  have hf : Real.exp ((p.k : ℝ) / 4) ≤ (p.L.factorial : ℝ) := by
    have he := Real.pow_div_factorial_le_exp (p.L : ℝ) (by positivity) p.L
    have hp : (0 : ℝ) < (p.L.factorial : ℝ) := by exact_mod_cast p.L.factorial_pos
    have hdiv : Real.exp ((m : ℝ) / 4) ≤ (p.L : ℝ) / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1), ← Real.exp_add]
      calc
        Real.exp ((m : ℝ) / 4 + 1) ≤ Real.exp ((m : ℝ) / 2) := by
          apply Real.exp_le_exp.mpr
          have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
          linarith
        _ ≤ (2 : ℝ) ^ m := exp_half_mul_le_two_pow m
        _ = (p.L : ℝ) := by simp [p, L]
    have hpow : Real.exp ((p.k : ℝ) / 4) ≤ ((p.L : ℝ) / Real.exp 1) ^ p.L := by
      calc
        Real.exp ((p.k : ℝ) / 4) = Real.exp ((m : ℝ) / 4) ^ p.L := by
          rw [← Real.exp_nat_mul, hkeq]; congr 1; ring
        _ ≤ ((p.L : ℝ) / Real.exp 1) ^ p.L := pow_le_pow_left₀ (Real.exp_pos _).le hdiv _
    rw [div_pow, ← Real.exp_nat_mul, mul_one, le_div_iff₀ (Real.exp_pos _)] at hpow
    have hmul : (p.L : ℝ) ^ p.L ≤ (p.L.factorial : ℝ) * Real.exp (p.L : ℝ) := by
      rwa [div_le_iff₀ hp, mul_comm] at he
    exact (mul_le_mul_iff_left₀ (Real.exp_pos (p.L : ℝ))).mp (hpow.trans hmul)
  intro T tiny hT hT' ht ht'
  dsimp only [LW.Small, LW.cost]
  apply lt_of_lt_of_le _ hf
  rw [← add_halves (Real.exp ((p.k : ℝ) / 4))]
  let M : ℕ := (j + 1) * (p.L + 1)
  have hM_le : (M : ℝ) ≤ 2 * ((j : ℝ) + 1) * (p.L : ℝ) := by
    have : M ≤ 2 * (j + 1) * p.L := by
      dsimp only [M]
      have h1 : p.L + 1 ≤ 2 * p.L := by omega
      nlinarith
    exact_mod_cast this
  have hM_exp : (M : ℝ) ≤ Real.exp (2 * ((j : ℝ) + 1) + (m : ℝ)) := by
    have hL2 : (p.L : ℝ) = (2 : ℝ) ^ m := by simp [p, L]
    calc
      (M : ℝ) ≤ (2 * ((j : ℝ) + 1)) * (2 : ℝ) ^ m := by rwa [← hL2]
      _ ≤ Real.exp (2 * ((j : ℝ) + 1)) * Real.exp (m : ℝ) := by
        gcongr
        · exact self_le_exp _
        · exact two_pow_le_exp m
      _ = Real.exp (2 * ((j : ℝ) + 1) + (m : ℝ)) := (Real.exp_add ..).symm
  have hH_le : ((D : ℝ) * (2 * R)) ^ M ≤ Real.exp (CH * (p.L : ℝ)) := by
    calc
      ((D : ℝ) * (2 * R)) ^ M ≤ Real.exp ((D : ℝ) * (2 * R)) ^ M :=
        pow_le_pow_left₀ (by positivity) (self_le_exp _) _
      _ = Real.exp ((M : ℝ) * ((D : ℝ) * (2 * R))) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp (CH * (p.L : ℝ)) := by
        apply Real.exp_le_exp.mpr
        dsimp only [CH]
        have := mul_le_mul_of_nonneg_right hM_le (by positivity : (0 : ℝ) ≤ (D : ℝ) * (2 * R))
        linarith
  have hlt_half : Real.exp ((p.k : ℝ) / 4 - 1) < Real.exp ((p.k : ℝ) / 4) / 2 := by
    rw [sub_eq_add_neg, Real.exp_add, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left (by simpa [one_div] using exp_neg_one_lt_half) (Real.exp_pos _)
  apply add_lt_add
  · refine lt_of_le_of_lt ?_ hlt_half
    have hgoal0 : 0 ≤ p.goal := (Real.exp_pos _).le
    calc
      tiny * ((M : ℝ) * ((M : ℝ) ^ M * ((D : ℝ) * (2 * R)) ^ M))
          ≤ p.goal * (Real.exp (M : ℝ) * (Real.exp (2 * ((j : ℝ) + 1) + (m : ℝ)) ^ M *
              Real.exp (CH * (p.L : ℝ)))) := by
            gcongr
            exact self_le_exp _
      _ = Real.exp (-((z : ℝ) ^ 43 * (p.k : ℝ)) + (M : ℝ) +
            (M : ℝ) * (2 * ((j : ℝ) + 1) + (m : ℝ)) + CH * (p.L : ℝ)) := by
            dsimp only [p, goal]
            rw [← Real.exp_nat_mul]
            simp only [← Real.exp_add]
            ring_nf
      _ ≤ Real.exp ((p.k : ℝ) / 4 - 1) := by
            apply Real.exp_le_exp.mpr
            have hM1 : (M : ℝ) * (2 * ((j : ℝ) + 1) + (m : ℝ)) ≤
                4 * ((j : ℝ) + 1) ^ 2 * (p.L : ℝ) + 2 * ((j : ℝ) + 1) * (p.k : ℝ) := by
              have hpos : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1) + (m : ℝ) := by positivity
              have := mul_le_mul_of_nonneg_right hM_le hpos
              have heq : 2 * ((j : ℝ) + 1) * (p.L : ℝ) * (2 * ((j : ℝ) + 1) + (m : ℝ)) =
                  4 * ((j : ℝ) + 1) ^ 2 * (p.L : ℝ) + 2 * ((j : ℝ) + 1) * (p.k : ℝ) := by
                rw [hkeq]; ring
              linarith
            have hC1k : C1 * (p.L : ℝ) ≤ (p.k : ℝ) := by
              rw [hkeq]; exact mul_le_mul_of_nonneg_right hm1 (by positivity)
            have hz43 : 2 * ((j : ℝ) + 1) + 2 ≤ (z : ℝ) ^ 43 := by
              have h1 : 2 * ((j : ℝ) + 1) + 2 ≤ (z : ℝ) := by
                exact_mod_cast le_trans (le_max_right ..) hz
              have h2 : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_trans (le_max_left ..) hz
              exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
            have hzk := mul_le_mul_of_nonneg_right hz43 (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
            dsimp only [C1] at hC1k
            linarith
  · refine lt_of_le_of_lt ?_ hlt_half
    calc
      (j : ℝ) * (T * (Real.exp R * R * (Real.exp R * ((D : ℝ) * (2 * R)) ^ M)))
          ≤ Real.exp (j : ℝ) * (Real.exp ((p.k : ℝ) / (z : ℝ)) *
              (Real.exp R * Real.exp R * (Real.exp R * Real.exp (CH * (p.L : ℝ))))) := by
            gcongr
            · exact self_le_exp _
            · exact self_le_exp R
      _ = Real.exp ((j : ℝ) + 3 * R + CH * (p.L : ℝ) + (p.k : ℝ) / (z : ℝ)) := by
            simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((p.k : ℝ) / 4 - 1) := by
            apply Real.exp_le_exp.mpr
            have hz8 : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_trans (le_max_left ..) hz
            have hkz : (p.k : ℝ) / (z : ℝ) ≤ (p.k : ℝ) / 8 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hz8
            have hC2k : ((j : ℝ) + 3 * R + 1 + CH) * (p.L : ℝ) ≤ (p.k : ℝ) / 8 := by
              rw [hkeq]
              have := mul_le_mul_of_nonneg_right hm2 (by positivity : (0 : ℝ) ≤ (p.L : ℝ))
              dsimp only [C2] at this
              linarith
            have h1 : (j : ℝ) + 3 * R + 1 ≤ ((j : ℝ) + 3 * R + 1) * (p.L : ℝ) :=
              le_mul_of_one_le_right (by positivity) hL1
            linarith
theorem LWEstimates.assemblyStep : LWEstimates := by
  intro i K D d hi hk hD hd B hb
  have hr : 1 ≤ 1 + K * B := le_add_of_nonneg_right (by positivity)
  refine (lw_small (i ^ K) D (by positivity) hD _ hr).mp (iterated ?_)
  filter_upwards [eventually_ge_atTop (max 4 (K * (i + 1) * (d + 1)))] with z hz
  filter_upwards [ev_nat_ge ((K : ℝ) * (1 + (i : ℝ) + B)), eventually_ge_atTop 1] with m hm hm1
  let p : Param := (z, m)
  intro h
  unfold LW.Inequality
  let A : ℝ := Real.exp (((d : ℝ) + 1) * p.budget)
  have hz4 : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_trans (le_max_left ..) hz
  have hzK : ((K * (i + 1) * (d + 1) : ℕ) : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast le_trans (le_max_right ..) hz
  have hLpos : 0 < p.L := pow_pos (by decide) m
  have hkpos : 0 < p.k := Nat.mul_pos (show 0 < m by omega) hLpos
  have hk_ge_m : (m : ℝ) ≤ (p.k : ℝ) := by
    have : m ≤ p.k := Nat.le_mul_of_pos_right _ hLpos
    exact_mod_cast this
  have hAiA : A ^ i * A = Real.exp (((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) := by
    dsimp only [A]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hbud_pos : 0 ≤ p.budget := by unfold budget; positivity
  have hAiA_ge : 1 ≤ A ^ i * A := by
    rw [hAiA]; exact Real.one_le_exp (by positivity)
  apply h
  · exact one_le_pow₀ hAiA_ge
  · rw [hAiA, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hbud : p.budget = (p.k : ℝ) / (z : ℝ) ^ 54 := rfl
    rw [hbud]
    have hzpos : (0 : ℝ) < (z : ℝ) := by linarith
    have heq : (K : ℝ) * (((i : ℝ) + 1) * ((d : ℝ) + 1) * ((p.k : ℝ) / (z : ℝ) ^ 54)) =
        ((K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) / (z : ℝ) ^ 53) * ((p.k : ℝ) / (z : ℝ)) := by
      field_simp
    rw [heq]
    have hfrac : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) / (z : ℝ) ^ 53 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) ≤ (z : ℝ) := by
        push_cast at hzK; linarith
      exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
    exact mul_le_of_le_one_left (by positivity) hfrac
  · unfold precision LW.crude
    positivity
  · have hA_i : A ^ i ≤ Real.exp (p.k : ℝ) := by
      dsimp only [A]
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hbud : p.budget = (p.k : ℝ) / (z : ℝ) ^ 54 := rfl
      rw [hbud]
      have h1 : (i : ℝ) * ((d : ℝ) + 1) ≤ (z : ℝ) ^ 54 := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
        have h2 : (i : ℝ) * ((d : ℝ) + 1) ≤ (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) := by
          have hi1 : (i : ℝ) ≤ (K : ℝ) * ((i : ℝ) + 1) := by
            have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1) hK1
            linarith
          exact mul_le_mul_of_nonneg_right hi1 (by positivity)
        have h3 : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) ≤ (z : ℝ) := by
          push_cast at hzK; linarith
        exact (h2.trans h3).trans (le_self_pow₀ (by linarith) (by norm_num))
      have hdiv : (i : ℝ) * ((d : ℝ) + 1) / (z : ℝ) ^ 54 ≤ 1 :=
        (div_le_one (by positivity)).mpr h1
      have heq : (i : ℝ) * (((d : ℝ) + 1) * ((p.k : ℝ) / (z : ℝ) ^ 54)) =
          ((i : ℝ) * ((d : ℝ) + 1) / (z : ℝ) ^ 54) * (p.k : ℝ) := by ring
      rw [heq]
      exact mul_le_of_le_one_left (by positivity) hdiv
    have hcrude : LW.crude i B (A ^ i * A) ^ K ≤ Real.exp (2 * (p.k : ℝ)) := by
      have h1 : LW.crude i B (A ^ i * A) ≤
          Real.exp (1 + (i : ℝ) + B + ((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) := by
        unfold LW.crude
        have hprod1 : 1 ≤ (A ^ i * A) * Real.exp B :=
          one_le_mul_of_one_le_of_one_le hAiA_ge (Real.one_le_exp (by linarith))
        have h2 : 1 + (i : ℝ) * ((A ^ i * A) * Real.exp B) ≤
            (1 + (i : ℝ)) * ((A ^ i * A) * Real.exp B) := by nlinarith
        calc
          1 + (i : ℝ) * ((A ^ i * A) * Real.exp B)
              ≤ (1 + (i : ℝ)) * ((A ^ i * A) * Real.exp B) := h2
          _ ≤ Real.exp (1 + (i : ℝ)) * (Real.exp (((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) *
                Real.exp B) := by
              rw [hAiA]
              gcongr
              exact self_le_exp _
          _ = Real.exp (1 + (i : ℝ) + B + ((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) := by
              simp only [← Real.exp_add]; ring_nf
      calc
        LW.crude i B (A ^ i * A) ^ K
            ≤ Real.exp (1 + (i : ℝ) + B + ((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) ^ K :=
              pow_le_pow_left₀ (by unfold LW.crude; positivity) h1 _
        _ = Real.exp ((K : ℝ) * (1 + (i : ℝ) + B) +
              (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (2 * (p.k : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have hterm1 : (K : ℝ) * (1 + (i : ℝ) + B) ≤ (p.k : ℝ) := hm.trans hk_ge_m
              have hterm2 : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) * p.budget ≤ (p.k : ℝ) := by
                have hbud : p.budget = (p.k : ℝ) / (z : ℝ) ^ 54 := rfl
                rw [hbud]
                have h1 : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) ≤ (z : ℝ) ^ 54 := by
                  have h2 : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) ≤ (z : ℝ) := by
                    push_cast at hzK; linarith
                  exact h2.trans (le_self_pow₀ (by linarith) (by norm_num))
                have hdiv : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) / (z : ℝ) ^ 54 ≤ 1 :=
                  (div_le_one (by positivity)).mpr h1
                have heq : (K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) * ((p.k : ℝ) / (z : ℝ) ^ 54) =
                    ((K : ℝ) * ((i : ℝ) + 1) * ((d : ℝ) + 1) / (z : ℝ) ^ 54) * (p.k : ℝ) := by ring
                rw [heq]
                exact mul_le_of_le_one_left (by positivity) hdiv
              linarith
    calc
      A ^ i * p.precision * LW.crude i B (A ^ i * A) ^ K
          ≤ Real.exp (p.k : ℝ) * p.precision * Real.exp (2 * (p.k : ℝ)) := by
            unfold precision LW.crude at *; gcongr
      _ = Real.exp (3 * (p.k : ℝ) - (z : ℝ) ^ 44 * (p.k : ℝ)) := by
            dsimp only [p, precision]; simp only [← Real.exp_add]; ring_nf
      _ ≤ p.goal := by
            dsimp only [p, goal]
            apply Real.exp_le_exp.mpr
            have hz43 : (1 : ℝ) ≤ (z : ℝ) ^ 43 := one_le_pow₀ (by linarith)
            have hz44 : 4 * (z : ℝ) ^ 43 ≤ (z : ℝ) ^ 44 := by
              have h1 := mul_le_mul_of_nonneg_right hz4 (by positivity : (0 : ℝ) ≤ (z : ℝ) ^ 43)
              have h2 : (z : ℝ) * (z : ℝ) ^ 43 = (z : ℝ) ^ 44 := by ring
              linarith
            have hcmp : 3 + (z : ℝ) ^ 43 ≤ (z : ℝ) ^ 44 := by linarith
            have hmul := mul_le_mul_of_nonneg_right hcmp (by positivity : (0 : ℝ) ≤ (p.k : ℝ))
            linarith
end OAI.NumberTheory.Transcendence.Exponential.ME
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Continuation.Passage ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker
open MumfordTate.L MatrixApprox
open Real (log)
variable {ι : Type} [Fintype ι] {k p : ℝ} {t m : ℕ}
public def disk (k : ℝ) (z : ℂ) : Set ℂ := closedBall z (exp (-k))
lemma mem_disk (z : ℂ) : z ∈ disk k z := mem_closedBall_self (Real.exp_nonneg _)
lemma disk_mem (z : ℂ) : disk k z ∈ 𝓝 z := closedBall_mem_nhds _ (Real.exp_pos _)
public def DiskHull (k : ℝ) (m : ℕ) (p : ℝ) (S : Set (Matrix ι ι ℂ))
    (z : ℂ) (f : ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ w ∈ disk k z, AnalyticAt ℂ f w ∧ HullApprox S m p (f w)
public structure Journey (k : ℝ) (t : ℕ) (z : ℕ → ℂ) : Prop where
  large : 1 ≤ k
  step : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp (-1000*k)
  size : ∀ i ≤ t, ‖z i - z t‖ ≤ exp k
public structure Passage (k : ℝ) (t m : ℕ) (p : ℝ) (z : ℕ → ℂ)
    (S : Set (Matrix ι ι ℂ)) (T : Matrix ι ι ℂ) where
  f : ℕ → ℂ → Matrix ι ι ℂ
  g : ℂ → Matrix ι ι ℂ
  germ : ∀ i < t, f i =ᶠ[𝓝 (z (i+1))] f (i+1)
  last : ∀ᶠ w in 𝓝 (z t), g w * f t w = T
  Sf : Set (Matrix ι ι ℂ)
  Sg : Set (Matrix ι ι ℂ)
  mul : ∀ a ∈ Sg, ∀ b ∈ Sf, a * b ∈ S
  disk_f : ∀ i ≤ t, DiskHull k m p Sf (z i) (f i)
  disk_g : DiskHull k m p Sg (z t) g
variable {S S' : Set (Matrix ι ι ℂ)}
namespace DiskHull
variable {z : ℂ} {f : ℂ → Matrix ι ι ℂ} (hf : DiskHull k m p S z f)
include hf
lemma analytic : AnalyticAt ℂ f z := (hf z (mem_disk _)).1
lemma analyticOnNhd : AnalyticOnNhd ℂ f (closedBall z (exp (-k))) :=
  fun w hw => (hf w hw).1
lemma onDisk : OnDisk k m z f where
  diff := hf.analyticOnNhd.differentiableOn.diffContOnCl_ball Set.Subset.rfl
  bound w hw := (hf w (sphere_subset_closedBall hw)).2.norm_le
lemma paid (hk : 0 ≤ k) (n : ℕ) :
    Paid (m + n*k + n) (germJet n z f) :=
  paid_conv_matSeries n n hk le_rfl hf.analyticOnNhd hf.onDisk.bound
lemma hull (hk : 0 ≤ k) (n : ℕ) :
    BlockHull S (n*k + m + 1) p (germJet n z f) :=
  blockHull_conv hk le_rfl hf.analyticOnNhd (fun w hw =>
    (hf w (sphere_subset_closedBall hw)).2) n n
end DiskHull
variable {z : ℕ → ℂ}
lemma Journey.nonneg (j : Journey k t z) : 0 ≤ k := zero_le_one.trans j.large
lemma Journey.toll (j : Journey k t z) (m : ℕ) :
    Paid (5 * len m t) (tau m t z) := by
  simpa only [mul_zero, add_zero] using paid_tau m t z le_rfl
    (fun i hi => (j.step i hi).trans (Real.exp_le_exp.mpr (by linarith only [j.large])))
namespace Passage
variable {T : Matrix ι ι ℂ} (a : Passage k t m p z S T)
lemma trail (j : Journey k t z) : Trail k m t z a.f where
  disk i hi := (a.disk_f i hi).onDisk
  step := j.step
  germ := a.germ
lemma finish :
    germJet m (z t) a.g * germJet m (z t) (a.f t) =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T := by
  rw [← germJet_mul m a.disk_g.analytic (a.disk_f t le_rfl).analytic,
    germJet_congr m (f' := fun _ => T) a.last, germJet_const]
variable [DecidableEq ι]
public def eval : Matrix (Fin m × ι) (Fin (len m t) × ι) ℂ :=
  germJet m (z t) a.g *
    (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) *
    germJet (len m t) (z 0) (a.f 0)
lemma low (j : Journey k t z) :
    Paid (-80*k*m)
      (a.eval * (translateMat (len m t) m (z 0 - z t) ⊗ₖ (1 : Matrix ι ι ℂ)) -
        (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T) := by
  have h := (a.trail j).matrix j.large (z t) j.size m
  rw [sub_self, translateMat_zero, one_kronecker_one, Matrix.mul_one] at h
  have h' := (a.disk_g.paid j.nonneg m).mul h
  rw [Matrix.mul_sub, a.finish, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h'
  exact h'.mono (by nlinarith [j.large])
lemma hull (j : Journey k t z) (hm : 1 ≤ (m : ℝ)) :
    BlockHull S (16*k*len m t) p a.eval := by
  rw [eval, Matrix.mul_assoc]
  refine ((a.disk_g.hull j.nonneg m).mul
    (((a.disk_f 0 (Nat.zero_le _)).hull j.nonneg _).left (j.toll m).op)
    a.mul).weaken ?_
  have hl : (m : ℝ) ≤ len m t := Nat.cast_le.mpr (le_len ..)
  rw [Fintype.card_fin]
  nlinarith [j.large, Real.log_le_self (Nat.cast_nonneg m)]
lemma lowRank {p' : ℝ} (b : Passage k t m p' z S' T)
    {P : ℂ → Matrix ι ι ℂ} {d : ℕ} (hp : Poly d P)
    (hf : b.f 0 =ᶠ[𝓝 (z 0)] fun w => P w * a.f 0 w)
    (hg : a.g =ᶠ[𝓝 (z t)] fun w => b.g w * P w) :
    LowRank (t * (d : ℝ) * Fintype.card ι) (a.eval - b.eval) := by
  have commute :
      LowRank (t * (d : ℝ) * Fintype.card ι)
        ((tau m t z ⊗ₖ (1 : Matrix ι ι ℂ)) * germJet (len m t) (z 0) P -
          germJet m (z t) P * (tau m t z ⊗ₖ (1 : Matrix ι ι ℂ))) := by
    choose c hc heq using fun i j => Poly.iff_eval.mp (hp.entry i j)
    have he : P = fun w => (Matrix.of c).map (Polynomial.eval w) :=
      funext fun w => Matrix.ext fun i j => heq i j w
    rw [he, germJet, germJet, matSeries_poly, matSeries_poly]
    exact lowRank_tau_poly m t z (Matrix.of c) hc
  rw [eval, eval, germJet_congr m hg, germJet_congr _ hf,
    germJet_mul m b.disk_g.analytic (hp.analyticAt _),
    germJet_mul _ (hp.analyticAt _) (a.disk_f 0 (Nat.zero_le _)).analytic]
  simpa only [Matrix.mul_assoc] using
    (commute.sub_symm.sub_left (germJet m (z t) b.g)).sub_right
      (germJet (len m t) (z 0) (a.f 0))
end Passage
end OAI.NumberTheory.Transcendence.Curves.Continuation
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Comparison ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open KaehlerDifferential Analytic Matrix Module Series
section
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {α : Type*}
public structure IsFormBasis (ω : α → Ω[A⁄k]) : Prop where
  independent : LinearIndependent k (fun i => classOf k A (ω i))
  span : Submodule.span k (Set.range (fun i => classOf k A (ω i))) = ⊤
namespace IsFormBasis
variable {ω : α → Ω[A⁄k]}
public def basis (h : IsFormBasis ω) : Basis α k (HdR k A) :=
  Basis.mk h.independent (ge_of_eq h.span)
@[simp] theorem basis_apply (h : IsFormBasis ω) (i) : h.basis i = classOf k A (ω i) := by
  simp [basis]
theorem of_basis (b : Basis α k (HdR k A)) (h : ∀ i, b i = classOf k A (ω i)) : IsFormBasis ω :=
  ⟨by simpa only [funext h] using b.linearIndependent,
    by simpa only [funext h] using b.span_eq⟩
theorem exists_of_basis (b : Basis α k (HdR k A)) :
    ∃ ω : α → Ω[A⁄k], IsFormBasis ω := by
  choose ω h using fun i => classOf_surjective k A (b i)
  exact ⟨ω, of_basis b (fun i => (h i).symm)⟩
theorem baseChange {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    (h : IsFormBasis ω) (f : A →ₐ[k] B) (hf : IsBaseChange K (HdR.mapTo K f)) :
    IsFormBasis (fun i => omegaMapTo K f (ω i)) :=
  of_basis ((h.basis.baseChange K).map hf.equiv) (by intro; simp; rfl)
theorem tensor (K : Type) [Field K] [Algebra k K] (h : IsFormBasis ω) :
    IsFormBasis (fun i => omegaMapTo K (Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k K A) (ω i)) :=
  h.baseChange _ (HdR.isBaseChange_tensor ..)
theorem pathBasis [Perfect] [FreeCurve] [SmoothCurve k A] (h : IsFormBasis ω)
    (ι : k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    Nonempty (PathBasis (Sol ι A) α) :=
  PathBasis.nonempty_of_basis ι h.basis
end IsFormBasis
namespace PathBasis
theorem pathConnected {C : Type*} [TopologicalSpace C] [Nonempty C] (b : PathBasis C α) :
    PathConnectedSpace C :=
  ⟨inferInstance, b.joined⟩
theorem connectedOfPt {C : Type*} [TopologicalSpace C] (b : PathBasis C α)
    (x : C) : ConnectedSpace C := by
  have : Nonempty C := ⟨x⟩
  have := b.pathConnected
  infer_instance
theorem exists_isFormBasis [Perfect] [SmoothCurve k A] {ι : k →+* ℂ}
    [Finite α] [Nonempty (Sol ι A)] (b : PathBasis (Sol ι A) α) :
    ∃ ω : α → Ω[A⁄k], IsFormBasis ω := by
  have := b.pathConnected
  let c := Free.chooseBasis k (HdR k A)
  obtain ⟨e⟩ := b.indices_equiv c
  exact IsFormBasis.exists_of_basis (c.reindex e.symm)
end PathBasis
end
section
variable {C α β : Type*} [TopologicalSpace C] [Plots C] {x y : C}
public def holonomySeries [IsAnalyticCurve C] (n : ℕ) (ω : α → OneForm C) :
    PathSeries C ℂ α n where
  app := holonomy (.fin n) ω
  aug_app := aug_holonomy _ _
  app_trans := holonomy_trans _ _
@[simp] theorem holonomySeries_app [IsAnalyticCurve C] (n : ℕ) (ω : α → OneForm C)
    (γ : πpath x y) :
    (holonomySeries n ω).app γ = holonomy (.fin n) ω γ := rfl
namespace PathBasis
variable [IsAnalyticCurve C] [Finite β] (b : PathBasis C β) (n : ℕ)
public abbrev comparison (ω : α → OneForm C) (x y : C) :
    TWords ℂ β n →ₗ[ℂ] TWords ℂ α n :=
  b.lift (holonomySeries n ω) x y
variable (ω : α → OneForm C)
@[simp] theorem comparison_betti (γ : πpath x y) :
    b.comparison n ω x y (b.betti ℂ n γ) = holonomy (.fin n) ω γ :=
  b.lift_betti _ _
@[simp] theorem trunc_comparison {m : ℕ} (h : Bound.fin m ≤ .fin n) (x y : C) (v) :
    trunc h (b.comparison n ω x y v) = b.comparison m ω x y (trunc h v) :=
  b.trunc_lift _ _ _ _ _ (fun _ => trunc_holonomy ..) _
end PathBasis
end
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {α β : Type*} {x y : Sol ι A}
public abbrev regularHolonomy (ω : α → Ω[A⁄k]) (b : Bound) (γ : πpath x y) :
    Series ℂ α b :=
  holonomy b (oneForm ι ∘ ω) γ
theorem regularHolonomy_apply {b : Bound} (ω : α → Ω[A⁄k]) (γ : πpath x y)
    {l} (hl : b.Allows l.length) :
    regularHolonomy ω b γ l = regularWord γ (l.map ω) := by
  rw [regularWord, List.map_map, regularHolonomy, holonomy_apply _ _ hl]
theorem regularHolonomy_coeff (ω : α → Ω[A⁄k]) (n : ℕ)
    (γ : πpath x y) (w : Word α n) :
    (regularHolonomy ω (.fin n) γ).coeff w = regularWord γ (w.val.map ω) := by
  rw [Series.coeff_eq, regularHolonomy_apply _ _ w.2]
namespace PathBasis
public def firstPeriod (b : PathBasis (Sol ι A) β) (ω : α → Ω[A⁄k])
    (x : Sol ι A) : Matrix α β ℂ :=
  Matrix.of (fun i j => regularWord (b.gen x j) [ω i])
section
variable (b : PathBasis (Sol ι A) β) [IsAnalyticCurve (Sol ι A)]
theorem firstMatrix_eq (ω : α → Ω[A⁄k]) (n : ℕ) (hn : 1 ≤ n) (x : Sol ι A) :
    b.firstMatrix (holonomySeries n (oneForm ι ∘ ω)) x = b.firstPeriod ω x := by
  ext
  exact regularHolonomy_apply _ _ (l := [_]) hn
theorem firstPeriod_change_point (ω : α → Ω[A⁄k]) (x y : Sol ι A) :
    b.firstPeriod ω x = b.firstPeriod ω y := by
  simp_rw [← firstMatrix_eq _ _ 1 le_rfl]
  exact b.firstMatrix_change_point ..
end
section
variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) β) {ω : α → Ω[A⁄k]}
theorem bijective_firstPeriod [Fintype β] [Finite α]
    (h : IsFormBasis ω) (x : Sol ι A) :
    Function.Bijective (b.firstPeriod ω x).mulVec := by
  classical
  let := ι.toAlgebra
  let := Fintype.ofFinite α
  have := b.connectedOfPt x
  obtain ⟨e, he⟩ := Perfect.equiv_exists x
  let a := (h.basis.baseChange ℂ).map (e.trans (b.equivLoopChar x))
  let d := Pi.basisFun ℂ β
  have : b.firstPeriod ω x = (d.toMatrix a)ᵀ := by
    ext i j
    rw [transpose_apply, Basis.toMatrix_apply]
    simp only [d, Pi.basisFun_repr, a, Basis.map_apply, Basis.baseChange_apply,
      IsFormBasis.basis_apply, LinearEquiv.trans_apply, equivLoopChar_apply, he]
    rfl
  rw [this]
  refine Function.bijective_iff_has_inverse.mpr ⟨(a.toMatrix d)ᵀ.mulVec, ?_, ?_⟩ <;>
    intro <;> rw [mulVec_mulVec, ← transpose_mul, Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self,
      transpose_one, one_mulVec]
theorem bijective_comparison [IsAnalyticCurve (Sol ι A)] [Finite β] [Finite α]
    (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) :
    Function.Bijective (b.comparison n (oneForm ι ∘ ω) x y) := by
  let := Fintype.ofFinite β
  refine b.bijective_lift _ _ _ (fun hn => ?_)
  rw [firstMatrix_eq _ _ _ hn]
  exact b.bijective_firstPeriod h x
end
variable [Finite α] [DecidableEq α]
open Classical in
public def compGL (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) : GL (Word α n) ℂ :=
  if h : ∃ P : GL (Word α n) ℂ, ∀ γ : πpath x y,
      P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff then
    h.choose
  else 1
theorem compGL_of_spec (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) (P : GL (Word α n) ℂ)
    (h : ∀ γ : πpath x y, P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff) :
    b.compGL ω n x y = P := by
  unfold compGL
  split
  next he => exact Units.ext (b.matrix_ext x y (fun γ => (he.choose_spec γ).trans (h γ).symm))
  next he => exact (he ⟨P, h⟩).elim
variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]}
theorem compGL_val [IsAnalyticCurve (Sol ι A)] (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) :
    (b.compGL ω n x y).val = Series.toMatrix (b.comparison n (oneForm ι ∘ ω) x y) := by
  obtain ⟨P, hP⟩ := (Series.isUnit_toMatrix _).mpr (b.bijective_comparison h n x y)
  rw [b.compGL_of_spec _ _ _ _ P, hP]
  intro γ
  rw [hP, Series.toMatrix_mulVec, comparison_betti]
noncomputable local instance _linst_bbce_analyticCurve_1 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
variable [CurveTopo]
theorem compGL_betti (h : IsFormBasis ω) (n : ℕ) (γ : πpath x y) :
    (b.compGL ω n x y).val *ᵥ (b.betti ℂ n γ).coeff =
      (regularHolonomy ω (.fin n) γ).coeff := by
  rw [b.compGL_val h, Series.toMatrix_mulVec, comparison_betti]
theorem compGL_transport (b' : PathBasis (Sol ι A) α) (h : IsFormBasis ω)
    (n : ℕ) (a : Sol ι A) (γ : πpath x y) :
    (b'.compGL ω n a y).val * (b.transportGL ℂ n b' a γ).val =
      leftMatrix (regularHolonomy ω (.fin n) γ) * (b.compGL ω n a x).val := by
  rw [b'.compGL_val h, b.compGL_val h]
  exact b.toMatrix_lift_mul_transportGL ..
theorem compGL_triangular (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A)
    (v w : Word α n) (hlt : v.val.length < w.val.length) :
    b.compGL ω n x y v w = 0 := by
  rw [b.compGL_val h]
  exact b.toMatrix_lift_triangular _ _ _ _ _ hlt
theorem compGL_leading (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A)
    (v w : Word α n) (he : v.val.length = w.val.length) :
    b.compGL ω n x y v w = (List.zipWith (b.firstPeriod ω x) v.val w.val).prod := by
  rw [b.compGL_val h, comparison, b.toMatrix_lift_leading _ _ _ _ _ he]
  cases n with
  | zero =>
    have : v.val = [] := by
      have : v.val.length ≤ 0 := v.2
      simpa
    rw [this]
    rfl
  | succ n => rw [firstMatrix_eq _ _ _ (by omega)]
theorem compGL_row_mem (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) (v : Word α n)
    {S : Type*} [SetLike S ℂ] [AddSubgroupClass S ℂ] (M : S) :
    (∀ w, b.compGL ω n x y v w ∈ M) ↔
      ∀ γ : πpath x y, regularWord γ (v.val.map ω) ∈ M := by
  let L : TWords ℂ α n →ₗ[ℤ] ℂ :=
    { toFun := fun f => f v, map_add' := by simp, map_smul' := fun _ _ => Series.smul_apply .. }
  let V : Submodule ℤ ℂ :=
    { carrier := (M : Set ℂ)
      zero_mem' := zero_mem M
      add_mem' := fun h g => add_mem h g
      smul_mem' := fun _ _ h => zsmul_mem h _ }
  rw [b.compGL_val h]
  simp_rw [Series.toMatrix_apply, ← regularHolonomy_apply ω _ v.2, regularHolonomy,
    ← b.comparison_betti]
  let F := L.comp ((b.comparison n (oneForm ι ∘ ω) x y).restrictScalars ℤ)
  simpa only [Submodule.span_le, Set.range_subset_iff] using!
    (iff_of_eq (congrArg (· ≤ V) (b.span_apply x y F).symm))
theorem compGL_period [IteratedComparison] (h : IsFormBasis ω) (n : ℕ)
    (hx : ∀ a, x a ∈ qbar) (hy : ∀ a, y a ∈ qbar) (v w) :
    b.compGL ω n x y v w ∈ periodField :=
  (b.compGL_row_mem h n x y v periodField).mpr
    (fun γ => regularWord.mem_periodField γ _ hx hy) w
end PathBasis
namespace PathBasis
noncomputable local instance _linst_bbce_analyticCurve_2 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
section
variable [SmoothCurve k A] {B : Type} [CommRing B] [Algebra k B] [SmoothCurve k B]
  [Finite α] [Finite β] [DecidableEq α] [DecidableEq β] [CurveTopo] [Perfect]
  (b : PathBasis (Sol ι A) α) (c : PathBasis (Sol ι B) β)
theorem compGL_push {ω : α → Ω[A⁄k]} {η : β → Ω[B⁄k]}
    (hω : IsFormBasis ω) (hη : IsFormBasis η) (n : ℕ)
    (f : B →ₐ[k] A) (g : C(Sol ι A, Sol ι B)) (hg : ∀ p a, g p a = p (f a))
    (hx : ∀ a, x a ∈ Set.range ι) (hy : ∀ a, y a ∈ Set.range ι) :
    ∃ D : Matrix (Word β n) (Word α n) k,
      D.map ι * (b.compGL ω n x y).val =
        (c.compGL η n (g x) (g y)).val * Series.toMatrix (b.push ℂ n c g x y) := by
  choose D hD using (fun v : Word β n =>
    iteratedIntegral_reduction hx hy hω.span n ((v.val.map η).map (omegaMapTo k f))
      (by simp))
  refine ⟨Matrix.of D, b.matrix_ext x y (fun γ => ?_)⟩
  rw [← mulVec_mulVec, b.compGL_betti hω, ← mulVec_mulVec,
    Series.toMatrix_mulVec, push_betti, c.compGL_betti hη]
  funext v
  rw [regularHolonomy_coeff, regularWord.mapTo _ f g hg, regularWord, hD]
  simp only [mulVec, dotProduct, Series.coeff_eq]
  rfl
end
section
open Path.Homotopic.Quotient
variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  (b : PathBasis D α) (e : C ≃ₜ D)
public def viaHomeo (x y : C) : πpath x y ≃ πpath (e x) (e y) where
  toFun γ := γ.map (e : C(C, D))
  invFun γ := (γ.map (e.symm : C(D, C))).cast (by simp) (by simp)
  left_inv γ := cast_map_map_symm e.symm γ
  right_inv := by
    rintro ⟨γ⟩
    exact congrArg (fun p => Path.Homotopic.Quotient.mk p) (Path.ext <| funext fun t =>
      e.apply_symm_apply (γ t))
public def comapHomeo : PathBasis C α where
  equiv := (viaHomeo e _ _).trans b.equiv
  equiv_trans p q := by
    change b.equiv ((p.trans q).map e) = b.equiv (q.map e) * b.equiv (p.map e)
    simp
variable {x y : C}
theorem comapHomeo_equiv (γ : πpath x y) :
    (b.comapHomeo e).equiv γ = b.equiv (γ.map e) := rfl
theorem map_comapHomeo_gen (x : C) (i) :
    ((b.comapHomeo e).gen x i).map (e : C(C, D)) = b.gen (e x) i := by
  apply b.equiv.injective
  rw [← comapHomeo_equiv, equiv_gen]
  exact (b.equiv_gen _ _).symm
variable (R : Type*) [CommRing R]
theorem comapHomeo_betti (n : ℕ) (γ : πpath x y) :
    (b.comapHomeo e).betti R n γ = b.betti R n (γ.map e) := rfl
theorem comapHomeo_push [Finite α] (n : ℕ) (x y : C) :
    (b.comapHomeo e).push R n b e x y = LinearMap.id :=
  (b.comapHomeo e).betti_ext x y (fun _ => push_betti ..)
end
theorem compGL_comapHomeo
    {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    [SmoothCurve k A] [SmoothCurve K B] {σ : K →+* ℂ}
    [Finite α] [DecidableEq α] [CurveTopo] [Perfect]
    (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]} (h : IsFormBasis ω)
    (f : A →ₐ[k] B) (e : Sol σ B ≃ₜ Sol ι A)
    (he : ∀ p a, e p a = p (f a)) (n : ℕ) (x y : Sol σ B) :
    (b.comapHomeo e).compGL (fun i => omegaMapTo K f (ω i)) n x y =
      b.compGL ω n (e x) (e y) := by
  refine compGL_of_spec _ _ _ _ _ _ (fun γ => ?_)
  refine (b.compGL_betti h n (γ.map e)).trans ?_
  funext v
  rw [regularHolonomy_coeff, regularHolonomy_coeff,
    regularWord.mapTo _ f _ he, List.map_map]
  rfl
end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Set Filter Topology
variable {X : Type*} [TopologicalSpace X] {x y z : X}
open Path.Homotopic in
theorem path_class_induction {P : ∀ {x y : X}, πpath x y → Prop}
    (small : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ ⦃y z : X⦄ (p : Path y z),
      (∀ t, p t ∈ U) → P (.mk p))
    (trans : ∀ ⦃x y z⦄ (γ : πpath x y) (δ : πpath y z), P γ → P δ → P (γ.trans δ))
    (γ : πpath x y) : P γ := by
  have eq : P γ = P (.refl x) := by
    refine PathFn.constant (F := fun _ δ => P δ) fun z δ => ?_
    obtain ⟨U, hU, h⟩ := small z
    refine ⟨U, hU, fun _ p hp => propext ⟨?_, fun t => trans _ _ t (h p hp)⟩⟩
    intro t
    simpa using trans _ _ t (h p.symm (fun _ => hp _))
  rw [eq]
  obtain ⟨_, hU, h⟩ := small x
  exact h (Path.refl x) (fun _ => mem_of_mem_nhds hU)
variable [Plots X]
public structure Sits (p : Path x y) : Prop where
  smooth (t) : SmoothAt p.extend t
  source : ∀ᶠ t in 𝓝 (0:ℝ), p.extend t = x
  target : ∀ᶠ t in 𝓝 (1:ℝ), p.extend t = y
lemma Sits.trans {p : Path x y} {q : Path y z} (hp : Sits p) (hq : Sits q) :
    Sits (p.trans q) := by
  have d₁ (t : ℝ) : SmoothAt (fun s => 2*s) t :=
    smoothAt_of_contDiff (by fun_prop)
  have d₂ (t : ℝ) : SmoothAt (fun s => 2*s-1) t :=
    smoothAt_of_contDiff (by fun_prop)
  have left {t : ℝ} (ht : t < 1/2) :
      (p.trans q).extend =ᶠ[𝓝 t] (p.extend ∘ fun s => 2*s) :=
    (gt_mem_nhds ht).mono fun _ hs => p.extend_trans_of_le_half q hs.le
  have right {t : ℝ} (ht : 1/2 < t) :
      (p.trans q).extend =ᶠ[𝓝 t] (q.extend ∘ fun s => 2*s-1) :=
    (lt_mem_nhds ht).mono fun _ hs => p.extend_trans_of_half_le q hs.le
  constructor
  · intro t
    rcases lt_trichotomy t (1/2) with ht|rfl|ht
    · exact ((hp.smooth _).comp (d₁ t)).congr (left ht).symm
    · refine (regAt_const (c := y)).congr ?_
      filter_upwards [
        (d₁ (1/2)).continuousAt.tendsto.eventually (by norm_num; exact hp.target),
        (d₂ (1/2)).continuousAt.tendsto.eventually (by norm_num; exact hq.source)]
        with s h₁ h₂
      rcases le_total s (1/2) with h|h
      · rw [p.extend_trans_of_le_half q h, h₁]
      · rw [p.extend_trans_of_half_le q h, h₂]
    · exact ((hq.smooth _).comp (d₂ t)).congr (right ht).symm
  · exact (left (by norm_num)).trans
      ((d₁ 0).continuousAt.tendsto.eventually (show ∀ᶠ t in _, p.extend t = x by simpa using hp.source))
  · exact (right (by norm_num)).trans
      ((d₂ 1).continuousAt.tendsto.eventually (show ∀ᶠ t in _, q.extend t = z by norm_num; exact hq.target))
open scoped unitInterval
omit [Plots X] in
lemma path_mk_eq_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph X E) {s : Set E} (hs : Convex ℝ s) (h : s ⊆ e.target)
    (p q : Path x y) (hp : ∀ t, p t ∈ e.source ∧ e (p t) ∈ s)
    (hq : ∀ t, q t ∈ e.source ∧ e (q t) ∈ s) :
    Path.Homotopic.Quotient.mk p = .mk q := by
  refine Path.Homotopic.Quotient.eq.mpr ⟨{
    toFun := fun z => e.symm (AffineMap.lineMap (e (p z.2)) (e (q z.2)) (z.1 : ℝ))
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · refine e.symm.continuousOn.comp_continuous ?_ (fun z =>
      h (hs.lineMap_mem (hp z.2).2 (hq z.2).2 z.1.2))
    have cp : Continuous (fun z : I × I => e (p z.2)) :=
      e.continuousOn.comp_continuous (by fun_prop) (fun z => (hp z.2).1)
    have : Continuous (fun z : I × I => e (q z.2)) :=
      e.continuousOn.comp_continuous (by fun_prop) (fun z => (hq z.2).1)
    simp only [AffineMap.lineMap_apply_module']
    exact ((continuous_subtype_val.comp continuous_fst).smul (this.sub cp)).add cp
  · intro t; simp [e.left_inv (hp t).1]
  · intro t; simp [e.left_inv (hq t).1]
  · intro t u hu
    have : q u = p u := by rcases hu with rfl | rfl <;> simp
    simp [this, e.left_inv (hp u).1]
open Real
theorem exists_sits_path [CManifold X] (γ : πpath x y) :
    ∃ p : Path x y, Path.Homotopic.Quotient.mk p = γ ∧ Sits p := by
  refine path_class_induction (P := fun {x y} γ => ∃ p : Path x y, Path.Homotopic.Quotient.mk p = γ ∧ Sits p) ?_ ?_ γ
  · intro x
    obtain ⟨n, e, hx⟩ := CManifold.exists_dim x
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
    refine ⟨_, inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx) (Metric.ball_mem_nhds (e x) hr)), ?_⟩
    intro y z p hp
    have hp' : ∀ t, p t ∈ e.source ∧ e (p t) ∈ Metric.ball (e x) r := hp
    have hy := hp' 0; rw [p.source] at hy
    have hz := hp' 1; rw [p.target] at hz
    let g (t : ℝ) := AffineMap.lineMap (e y) (e z) (smoothTransition (3*t-1))
    have hg (t) : g t ∈ Metric.ball (e x) r :=
      (convex_ball ..).lineMap_mem hy.2 hz.2 ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    let f := e.symm ∘ g
    have df (t) : SmoothAt f t := by
      refine (e.symm.smoothAt (h (hg t))).comp (smoothAt_of_contDiff ?_)
      simp only [g, AffineMap.lineMap_apply_module']
      fun_prop
    have cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
    have left (t : ℝ) (ht : t < 1/3) : f t = y := by
      simp [f, g, smoothTransition.zero_of_nonpos (show 3*t-1 ≤ 0 by linarith), e.left_inv hy.1]
    have right (t : ℝ) (ht : 2/3 < t) : f t = z := by
      simp [f, g, smoothTransition.one_of_one_le (show 1 ≤ 3*t-1 by linarith), e.left_inv hz.1]
    let q : Path y z := ⟨⟨_, cont.comp continuous_subtype_val⟩,
      left 0 (by norm_num), right 1 (by norm_num)⟩
    have eq (t : ℝ) : q.extend t = f t := by
      rcases lt_or_ge t 0 with ht | ht
      · rw [q.extend_of_le_zero ht.le, left t (by linarith)]
      rcases lt_or_ge 1 t with ht' | ht'
      · rw [q.extend_of_one_le ht'.le, right t (by linarith)]
      rw [q.extend_apply ⟨ht, ht'⟩]
      rfl
    refine ⟨q, (path_mk_eq_of_convex e.toOpenPartialHomeomorph (convex_ball ..) h p q hp' ?_).symm,
      ⟨fun t => (df t).congr (.of_forall fun u => (eq u).symm), ?_, ?_⟩⟩
    · intro t
      refine ⟨e.map_target (h (hg t)), ?_⟩
      change e (e.symm (g t)) ∈ _
      rw [e.right_inv (h (hg t))]
      exact hg t
    · exact (gt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (left t ht)
    · exact (lt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (right t ht)
  · rintro _ _ _ _ _ ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
    exact ⟨p.trans q, rfl, hp.trans hq⟩
variable {T : Type*} [TopologicalSpace T]
omit [Plots X] in
lemma BranchAt.continuousAt {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    (h : BranchAt c γ t) : ContinuousAt c t := by
  intro U hU
  change ∀ᶠ s in 𝓝 t, c s ∈ U
  filter_upwards [h U hU] with s hs
  obtain ⟨p, hp, -⟩ := hs
  simpa using hp 1
lemma HasPathDerivAt.branch_continuous [IsAnalyticCurve X]
    {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    {F : PathFn x ℂ} {ω : (ℂ → X) → ℂ → ℂ}
    (d : HasPathDerivAt F (γ t) ω)
    (h : BranchAt c γ t) :
    ContinuousAt (fun s => F (γ s)) t := by
  obtain ⟨e, he⟩ := IsAnalyticCurve.charts (c t)
  obtain ⟨g, hg, d⟩ := d
  have := (d (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
    (f := e ∘ c) ((e.continuousAt he).comp h.continuousAt)
  refine this.congr ?_
  filter_upwards [h.continuousAt.tendsto.eventually (e.eventually_left_inv he), hg.branch h]
    with s e₁ e₂
  exact (congrArg g e₁).trans e₂.symm
lemma iteratedIntegral_continuousAt [IsAnalyticCurve X]
    {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    (h : BranchAt c γ t) (l) :
    ContinuousAt (fun s => iteratedIntegral (γ s) l) t :=
  (iteratedIntegral_deriv _ l).branch_continuous h
lemma HasPathDerivAt.branch_real
    {c : ℝ → X} {γ : ∀ t, πpath x (c t)} {t}
    {F : PathFn x ℂ} {ω : (ℂ → X) → ℂ → ℂ}
    (d : HasPathDerivAt F (γ t) ω) (h : BranchAt c γ t)
    {p : ℂ → X} {u : ℝ → ℂ} {v : ℂ}
    (hp : HolAt p (u t)) (du : HasDerivAt u v t)
    (eq : c =ᶠ[𝓝 t] p ∘ u) :
    HasDerivAt (fun s => F (γ s)) (ω p (u t) * v) t := by
  obtain ⟨g, hg, d⟩ := d
  exact ((d eq.self_of_nhds.symm hp).comp t du).congr_of_eventuallyEq <|
    (show _ =ᶠ[𝓝 t] (g ∘ c) from hg.branch h).trans (eq.fun_comp _)
private lemma subdivision_mem {n : ℕ} {t : ℕ → ℝ}
    (ht₀ : t 0 = 0) (ht₁ : t n = 1) (h : ∀ i, i < n → t i < t (i+1)) :
    ∀ i, i ≤ n → t i ∈ Icc 0 1 := by
  have : MonotoneOn t (Iic n) :=
    monotoneOn_of_le_succ ordConnected_Iic (fun i _ _ hi => (h i hi).le)
  intro i hi
  rw [← ht₀, ← ht₁]
  exact ⟨this (Nat.zero_le _) hi (Nat.zero_le _), this hi self_mem_Iic hi⟩
lemma eq_wordIntegral {α : Type*} (w : α → ℝ → ℂ)
    (F : List α → ℝ → ℂ) (hF : ∀ l, ContinuousOn (F l) (Icc 0 1))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, F [] t = 1) (h0 : ∀ a l, F (a :: l) 0 = 0)
    {n : ℕ} (t : ℕ → ℝ) (ht₀ : t 0 = 0) (ht₁ : t n = 1)
    (piece : ∀ i, i < n → t i < t (i+1) ∧ ∀ a,
      IntervalIntegrable (w a) MeasureTheory.volume (t i) (t (i+1)) ∧
      ∀ l, ∀ s ∈ Ioo (t i) (t (i+1)), HasDerivAt (F (a :: l)) (w a s * F l s) s)
    (l : List α) :
    EqOn (F l) (wordIntegral w l) (Icc 0 1) := by
  have mem := subdivision_mem ht₀ ht₁ (fun i hi => (piece i hi).1)
  induction l with
  | nil => simpa only [EqOn, wordIntegral] using hn
  | cons a l ih =>
    let f := fun s => w a s * F l s
    have aux (i) (hi : i ≤ n) : ∀ s ∈ Icc (0:ℝ) (t i),
        IntervalIntegrable f MeasureTheory.volume 0 s ∧
        F (a :: l) s = ∫ u in (0:ℝ)..s, f u := by
      induction i with
      | zero => simp [ht₀, h0]
      | succ i IH =>
        intro s hs
        rcases le_total s (t i) with h | h
        · exact IH (by omega) s ⟨hs.1, h⟩
        have hi' := (mem i (by omega)).1
        have sub := Icc_subset_Icc hi' (hs.2.trans (mem _ hi).2)
        obtain ⟨pre, eq⟩ := IH (by omega) _ ⟨hi', le_rfl⟩
        obtain ⟨integ, der⟩ := (piece i hi).2 a
        have int : IntervalIntegrable f MeasureTheory.volume (t i) s := by
          refine (integ.mono_set ?_).mul_continuousOn ?_
          · rw [uIcc_of_le h, uIcc_of_le (h.trans hs.2)]
            exact Icc_subset_Icc le_rfl hs.2
          · rw [uIcc_of_le h]
            exact (hF l).mono sub
        refine ⟨pre.trans int, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals pre int, ← eq,
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
            ((hF (a::l)).mono sub)
            (fun x hx => der l x ⟨hx.1, hx.2.trans_le hs.2⟩) int]
        abel
    intro s hs
    rw [(aux n le_rfl s (by rwa [ht₁])).2, wordIntegral]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact fun _ ht => congrArg (_ * ·) (ih ⟨ht.1, ht.2.trans hs.2⟩)
omit [Plots X] in
public def segmentTo (p : Path x y) (t : ℝ) : πpath (p 0) (p.extend t) :=
  .mk (p.subpath 0 (projIcc (0:ℝ) 1 zero_le_one t))
omit [Plots X] in
lemma branchAt_segmentTo (p : Path x y) (t : ℝ) :
    BranchAt p.extend (segmentTo p) t :=
  (branchAt_subpath p 0 _).comp continuous_projIcc.continuousAt
lemma iteratedIntegral_cast_fun (γ : πpath x y) {x' y' : X} (hx : x' = x) (hy : y' = y) :
    iteratedIntegral (γ.cast hx hy) = iteratedIntegral γ := by
  subst_vars; simp
lemma iteratedIntegral_segmentTo (p : Path x y) (t : I) :
    iteratedIntegral (segmentTo p t) = iteratedIntegral (.mk (p.subpath 0 t)) := by
  change iteratedIntegral (.mk (p.subpath 0 (projIcc _ _ _ t))) = _
  rw [projIcc_of_mem _ t.2]
@[simp] lemma iteratedIntegral_segmentTo_zero (p : Path x y) :
    iteratedIntegral (segmentTo p 0) = iteratedIntegral (.refl x) := by
  rw [show (0:ℝ) = (0:I) from rfl, iteratedIntegral_segmentTo, Path.subpath_self]
  exact congrArg (fun x => iteratedIntegral (.refl x)) p.source
@[simp] lemma iteratedIntegral_segmentTo_one (p : Path x y) :
    iteratedIntegral (segmentTo p 1) = iteratedIntegral (.mk p) := by
  rw [show (1:ℝ) = (1:I) from rfl, iteratedIntegral_segmentTo, Path.subpath_zero_one]
  exact iteratedIntegral_cast_fun (.mk p) p.source p.target
public class CurveCoord : Prop where
  coordinate {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {ι : k →+* ℂ} (x : Sol ι A) :
    ∃ e : Chart (Sol ι A) ℂ, x ∈ e.source ∧ ∃ a : A, ∀ y ∈ e.source, e y = y a
open KaehlerDifferential
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}
lemma PiecewiseSmooth.of_smoothAt {c : ℝ → Sol ι A} (h : ∀ t, SmoothAt c t) :
    PiecewiseSmooth c := by
  refine ⟨fun t _ => (h t).continuousAt.continuousWithinAt,
    1, fun n => n, by simp, by simp, fun i _ => ⟨by simp, fun a t _ => ?_⟩⟩
  exact (((Sol.regAt_apply _ a).comp (h t)).contDiffAt.of_le (by simp)).contDiffWithinAt
lemma pullCoeff_integrable {c : ℝ → Sol ι A} {s t : ℝ} (hst : s < t)
    (h : ∀ a : A, ContDiffOn ℝ 1 (fun r => c r a) (Icc s t))
    (l : List (A × A)) :
    IntervalIntegrable (pullCoeff c l) MeasureTheory.volume s t := by
  induction l with
  | nil => exact intervalIntegrable_const
  | cons p l ih =>
    have d := (h p.2).continuousOn_derivWithin (uniqueDiffOn_Icc hst) le_rfl
    have cont := (h p.1).continuousOn.mul d
    rw [← uIcc_of_le hst.le] at cont
    apply (cont.intervalIntegrable.add ih).congr_uIoo
    rw [uIoo_of_le hst.le, uIcc_of_le hst.le]
    intro r hr
    simp only [Pi.mul_apply, pullCoeff, List.map_cons, List.sum_cons]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
lemma pullCoeff_eval {c : ℝ → Sol ι A} {p : ℂ → Sol ι A} {t : ℝ}
    {u : ℝ → ℂ} {v : ℂ} (hp : HolAt p (u t)) (du : HasDerivAt u v t)
    (eq : c =ᶠ[𝓝 t] p ∘ u) (l : List (A × A)) :
    pullCoeff c l t = (oneForm ι (omegaExpr k l)).eval p (u t) * v := by
  induction l with
  | nil => simp [pullCoeff, omegaExpr]
  | cons a l ih =>
    have hd : HasDerivAt (fun s => c s a.2) _ t :=
      (((analytic_eval hp a.2).differentiableAt.hasDerivAt).comp t du).congr_of_eventuallyEq
        (eq.fun_comp (fun r => r a.2))
    have he : c t = p (u t) := eq.self_of_nhds
    simp only [pullCoeff, omegaExpr, List.map_cons, List.sum_cons] at ih ⊢
    rw [hd.deriv, ih, he, map_add, OneForm.add_eval, add_mul, oneForm_eval_smul,
      oneForm_eval_D _ hp, mul_assoc]
lemma CurveCoord.curve [CurveCoord] [SmoothCurve k A] :
    IsAnalyticCurve (Sol ι A) :=
  ⟨fun x => by obtain ⟨e, hx, -⟩ := CurveCoord.coordinate x; exact ⟨e, hx⟩⟩
lemma regularWord_branch [CurveCoord] [SmoothCurve k A]
    {c c' : ℝ → Sol ι A} {γ : ∀ t, πpath x (c t)} {t : ℝ}
    (h : BranchAt c γ t)
    (eq : c =ᶠ[𝓝 t] c') (d : ∀ a, DifferentiableAt ℝ (fun s => c' s a) t)
    (w : List (A × A)) (l : List Ω[A⁄k]) :
    HasDerivAt (fun s => regularWord (γ s) (omegaExpr k w :: l))
      (pullCoeff c' w t * regularWord (γ t) l) t := by
  have : IsAnalyticCurve (Sol ι A) := CurveCoord.curve
  obtain ⟨e, he, a, ha⟩ := CurveCoord.coordinate (c t)
  have du : DifferentiableAt ℝ (e ∘ c) t := by
    apply (d a).congr_of_eventuallyEq
    filter_upwards [h.continuousAt (e.open_source.mem_nhds he), eq] with s hs eq
    exact (ha _ hs).trans (eq ▸ rfl)
  have hp := e.symm_regAt (e.map_source he)
  have hp' : c =ᶠ[𝓝 t] e.symm ∘ (e ∘ c) :=
    (h.continuousAt.tendsto.eventually (e.eventually_left_inv he)).mono fun _ h => h.symm
  rw [pullCoeff_eval hp du.hasDerivAt (eq.symm.trans hp'), mul_right_comm]
  exact (iteratedIntegral_deriv_cons (γ t) _ _).branch_real h hp du.hasDerivAt hp'
lemma regularWord_eq [CurveCoord] [SmoothCurve k A]
    (p : Path x y) {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c)
    (h : ∀ t : I, p t = c t) (l : List (List (A × A))) :
    EqOn (fun s => regularWord (segmentTo p s) (l.map (omegaExpr k)))
      (wordIntegral (pullCoeff c) l) (Icc 0 1) := by
  have : IsAnalyticCurve (Sol ι A) := CurveCoord.curve
  obtain ⟨n, t, ht₀, ht₁, piece⟩ := hc.2
  have mem := subdivision_mem ht₀ ht₁ (fun i hi => (piece i hi).1)
  refine eq_wordIntegral _ (fun l s => regularWord (segmentTo p s) (l.map (omegaExpr k)))
    ?_ (fun _ _ => regularWord.nil _) ?_ t ht₀ ht₁ ?_ l
  · exact fun _ s _ => (iteratedIntegral_continuousAt (branchAt_segmentTo p s) _).continuousWithinAt
  · intros; simp [regularWord]
  · intro i hi
    obtain ⟨lt, d⟩ := piece i hi
    refine ⟨lt, fun a => ⟨pullCoeff_integrable lt d a, fun l s hs => ?_⟩⟩
    refine regularWord_branch (branchAt_segmentTo p s) ?_ ?_ a _
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
      have : u ∈ I := ⟨(mem i hi.le).1.trans hu.1, hu.2.trans (mem _ hi).2⟩
      exact (p.extend_apply this).trans (h _)
    · exact fun f => ((d f).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by simp)
theorem IteratedComparison.assemblyStep [CurveCoord] : IteratedComparison where
  word p _ hc h l := by
    simpa only [regularWord, iteratedIntegral_segmentTo_one] using
      regularWord_eq p hc h l (right_mem_Icc.mpr zero_le_one)
  smooth {k A} _ _ _ _ {ι} _ _ γ := by
    have : CManifold (Sol ι A) := (isAnalyticCurve_iff.mp CurveCoord.curve).cManifold
    obtain ⟨p, hp, h⟩ := exists_sits_path γ
    exact ⟨p, hp, h.smooth, PiecewiseSmooth.of_smoothAt h.smooth⟩
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Perfect ===
section
noncomputable section
open KaehlerDifferential TensorProduct
namespace OAI.NumberTheory.Transcendence.Curves
namespace PerfectProof
section Paths
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z}
public def pull (f : C(X, Y)) (e : f x = y) : LoopChar y →ₗ[ℂ] LoopChar x where
  toFun v := LoopChar.mk (fun γ => v ((γ.map f).cast e.symm e.symm)) (by
    subst y
    rintro ⟨γ⟩ ⟨δ⟩
    exact (LoopChar.pull f v).trans (.mk γ) (.mk δ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma pull_comp (f : C(X, Y)) (g : C(Y, Z)) (h : C(X, Z))
    (ef : f x = y) (eg : g y = z) (eh : h x = z)
    (comm : ∀ a, g (f a) = h a) (v : LoopChar z) :
    pull f ef (pull g eg v) = pull h eh v := by
  subst y z
  apply LoopChar.ext; intro γ
  obtain ⟨p⟩ := γ
  exact congrArg (fun q => v (.mk q)) (Path.ext (funext fun i => comm (p i)))
public def pullEquiv (f : X ≃ₜ Y) (x : X) : LoopChar (f x) ≃ₗ[ℂ] LoopChar x where
  __ := pull ⟨_, f.continuous⟩ (show f x = f x from rfl)
  invFun := pull ⟨_, f.symm.continuous⟩ (f.symm_apply_apply x)
  left_inv v := by
    refine (pull_comp ⟨_, f.symm.continuous⟩ ⟨_, f.continuous⟩ (.id _)
      (f.symm_apply_apply x) rfl rfl f.apply_symm_apply v).trans ?_
    apply LoopChar.ext; intro γ; obtain ⟨_⟩ := γ; rfl
  right_inv v := by
    refine (pull_comp ⟨_, f.continuous⟩ ⟨_, f.symm.continuous⟩ (.id _)
      (x := x) rfl (f.symm_apply_apply x) rfl f.symm_apply_apply v).trans ?_
    apply LoopChar.ext; intro γ; obtain ⟨_⟩ := γ; rfl
lemma pullEquiv_apply (f : X ≃ₜ Y) (x : X) (v) (p : πpath x x) :
    pullEquiv f x v p = v (p.map ⟨_, f.continuous⟩) := by obtain ⟨_⟩ := p; rfl
lemma pull_injective (f : C(X, Y)) (e : f x = y)
    (h : Function.Surjective (fun γ : πpath x x => γ.map f)) :
    Function.Injective (pull f e) := by
  subst y
  intro v w h'
  apply LoopChar.ext; intro γ
  obtain ⟨⟨γ⟩, rfl⟩ := h γ
  exact DFunLike.congr_fun h' (.mk γ)
end Paths
noncomputable local instance _linst_621e_analyticCurve_1 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
variable [CurveTopo]
variable {A B : Type} [CommRing A] [Algebra ℂ A] [SmoothCurve ℂ A]
  [CommRing B] [Algebra ℂ B] [SmoothCurve ℂ B]
open HdR
lemma kills_D (x : (Sol (RingHom.id ℂ)) A) (a : A) : formIntegral x (D ℂ A a) = 0 :=
  LoopChar.ext fun _ => by simp
lemma natural [Algebra A B] [IsScalarTower ℂ A B]
    {x : (Sol (RingHom.id ℂ)) A} {y : (Sol (RingHom.id ℂ)) B} (e : y.restrict A = x) (w : Ω[A⁄ℂ]) :
    formIntegral y (omegaPull ℂ A B w) =
      pull (Sol.restrictC A) e (formIntegral x w) := by
  subst x
  apply LoopChar.ext; intro γ
  obtain ⟨p⟩ := γ
  rw [← omegaMap_eq_pull]
  exact (regularWord.restrict (A := A) (.mk p) [w]).symm
variable [ConnectedSpace ((Sol (RingHom.id ℂ)) A)]
lemma D_inj (x : (Sol (RingHom.id ℂ)) A) {a b : A}
    (h : D ℂ A a = D ℂ A b) (hx : x a = x b) : a = b := by
  have := CurveTopo.loc A (RingHom.id ℂ)
  have : PathConnectedSpace ((Sol (RingHom.id ℂ)) A) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  refine ext_points (RingHom.id ℂ) fun y => ?_
  have := congrArg (fun w => regularWord (.mk (PathConnectedSpace.somePath x y)) [w]) h
  simpa only [regularWord.single_d, hx, sub_left_inj] using this
variable [PerfectCover]
lemma projection_exact (P : Projection ℂ A) (x : (Sol (RingHom.id ℂ)) A) (y : (Sol (RingHom.id ℂ)) P.B)
    (e : y.restrict A = x) (w : Ω[A⁄ℂ]) (h : formIntegral x w = 0) :
    ∃ b, D ℂ P.B b = omegaPull ℂ A P.B w ∧ y b = 0 := by
  have := (P.connected_iff (RingHom.id ℂ)).mpr inferInstance
  have hc : classOf ℂ P.B (omegaPull ℂ A P.B w) = 0 := by
    apply (PerfectCover.bijective P.B y).1
    rw [map_zero]
    change formIntegral y _ = 0
    rw [natural e, h, map_zero]
  obtain ⟨b, hb⟩ := (classOf_eq_zero _).mp hc
  exact ⟨b - algebraMap _ _ (y b), by simp [hb], by simp⟩
omit [ConnectedSpace ((Sol (RingHom.id ℂ)) A)] [PerfectCover] [CurveTopo] in
lemma pair (x : (Sol (RingHom.id ℂ)) A) :
    ∃ (T : Projection.Pair ℂ A) (y : (Sol (RingHom.id ℂ)) T.R),
      y.restrict A = x ∧ (y.restrict T.P.B).restrict A = x ∧ (y.restrict T.Q.B).restrict A = x := by
  obtain ⟨T, h⟩ := Projection.Pair.exists_through (RingHom.id ℂ) {x}
  obtain ⟨y, rfl⟩ := h x (Finset.mem_singleton_self _)
  refine ⟨T, y, rfl, Sol.ext fun a => ?_, Sol.ext fun a => ?_⟩ <;>
    rw [Sol.restrict_apply, Sol.restrict_apply, Sol.restrict_apply,
      ← IsScalarTower.algebraMap_apply]
lemma vanishing (x : (Sol (RingHom.id ℂ)) A) (w : Ω[A⁄ℂ]) (h : formIntegral x w = 0) :
    ∃ a, D ℂ A a = w := by
  obtain ⟨T, y, -, e, e'⟩ := pair x
  have := (T.connected_iff (RingHom.id ℂ)).mpr inferInstance
  obtain ⟨p, hp, vp⟩ := projection_exact T.P x _ e w h
  obtain ⟨q, hq, vq⟩ := projection_exact T.Q x _ e' w h
  have eq : algebraMap T.P.B T.R p = algebraMap T.Q.B T.R q := by
    apply D_inj y _ _
    · rw [← omegaPull_D, ← omegaPull_D, hp, hq, omegaPull_tower, omegaPull_tower]
    · exact vp.trans vq.symm
  obtain ⟨a, rfl, rfl⟩ := T.glue_funcs eq
  exact ⟨a, T.ext_forms (by rw [omegaPull_D, hp]) (by rw [omegaPull_D, hq])⟩
lemma projection_surj (P : Projection ℂ A) {x : (Sol (RingHom.id ℂ)) A} {y : (Sol (RingHom.id ℂ)) P.B}
    (e : y.restrict A = x) (v : LoopChar x) :
    ∃ w, formIntegral y w = pull (Sol.restrictC A) e v := by
  have := (P.connected_iff (RingHom.id ℂ)).mpr inferInstance
  obtain ⟨w, h⟩ := (PerfectCover.bijective P.B y).2 (pull (Sol.restrictC A) e v)
  obtain ⟨w, rfl⟩ := classOf_surjective _ _ w
  exact ⟨w, h⟩
lemma bijective (x : (Sol (RingHom.id ℂ)) A) : Function.Bijective (integral x) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w h
    obtain ⟨w, rfl⟩ := classOf_surjective _ _ w
    exact (classOf_eq_zero w).mpr (vanishing x w h)
  · intro v
    obtain ⟨T, y, e₀, e, e'⟩ := pair x
    have := (T.connected_iff (RingHom.id ℂ)).mpr inferInstance
    obtain ⟨p, hp⟩ := projection_surj T.P e v
    obtain ⟨q, hq⟩ := projection_surj T.Q e' v
    have hz : formIntegral y
        (omegaPull ℂ T.P.B T.R p - omegaPull ℂ T.Q.B T.R q) = 0 := by
      rw [map_sub, natural rfl, natural rfl, hp, hq, sub_eq_zero]
      trans pull (Sol.restrictC A) e₀ v
      · apply pull_comp; exact fun z => Sol.ext fun a => congrArg z
          (IsScalarTower.algebraMap_apply A T.P.B T.R a).symm
      · symm; apply pull_comp; exact fun z => Sol.ext fun a => congrArg z
          (IsScalarTower.algebraMap_apply A T.Q.B T.R a).symm
    obtain ⟨z, hz⟩ := vanishing y _ hz
    obtain ⟨a, b, rfl⟩ := T.split_funcs z
    have eq : omegaPull ℂ T.P.B T.R (p - D ℂ T.P.B a) =
        omegaPull ℂ T.Q.B T.R (q + D ℂ T.Q.B b) := by
      rw [map_add] at hz
      rw [map_sub, map_add, omegaPull_D, omegaPull_D, sub_eq_iff_eq_add, add_assoc,
        add_comm (D ℂ T.R (algebraMap _ _ b)), hz, add_sub_cancel]
    obtain ⟨w, hw, -⟩ := T.glue_forms eq
    refine ⟨classOf ℂ A w, ?_⟩
    change formIntegral x w = v
    apply pull_injective (Sol.restrictC A) e (T.P.surjective_path _ _ _)
    rw [← natural, hw, map_sub, hp, kills_D, sub_zero]
end PerfectProof
open PerfectProof
noncomputable local instance _linst_621e_analyticCurve_2 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
private theorem perfectGeneral [CurveTopo] [PerfectCover]
    {k A B : Type} [Field k] [Algebra k ℂ] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra ℂ B] [IsScalarTower k ℂ B]
    [SmoothCurve k A] [SmoothCurve ℂ B]
    [ConnectedSpace (Sol (algebraMap k ℂ) A)]
    (f : A →ₐ[k] B) (hf : IsBaseChange ℂ (HdR.mapTo ℂ f))
    (e : Sol (RingHom.id ℂ) B ≃ₜ Sol (algebraMap k ℂ) A)
    (he : ∀ p a, e p a = p (f a)) (x : Sol (algebraMap k ℂ) A) :
    ∃ e : ℂ ⊗[k] HdR k A ≃ₗ[ℂ] LoopChar x,
      ∀ w γ, e (1 ⊗ₜ[k] classOf k A w) γ = regularWord γ [w] := by
  have : ConnectedSpace (Sol (RingHom.id ℂ) B) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  refine ⟨hf.equiv.trans
    ((LinearEquiv.ofBijective (HdR.integral _) (bijective (e.symm x))).trans
      (pullEquiv e.symm x)), ?_⟩
  intro w γ
  simp only [LinearEquiv.trans_apply, IsBaseChange.equiv_tmul, one_smul, HdR.mapTo_classOf,
    pullEquiv_apply, LinearEquiv.ofBijective_apply, HdR.integral_classOf]
  exact regularWord.homeo γ f e he [w]
theorem Perfect.assemblyStep [CurveTopo] [PerfectCover] : Perfect where
  equiv_exists {k A} _ _ _ _ _ _ x := by
    let e : Sol (RingHom.id ℂ) (ℂ ⊗[k] A) ≃ₜ Sol (algebraMap k ℂ) A :=
      Sol.tensorHomeomorph
    exact perfectGeneral _ (HdR.isBaseChange_tensor k ℂ A) e (fun _ _ => rfl) x
end OAI.NumberTheory.Transcendence.Curves
end
end

namespace OAI.Exp
public def _m12 : Prop := OAI.NumberTheory.Transcendence.Exponential.ME.ArcEstimates ∧ OAI.NumberTheory.Transcendence.Exponential.ME.AuxEstimates
end OAI.Exp

namespace OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Exp._m12
def H2 : Prop := OAI.Exp._m1 → OAI.Exp._m2 → OAI.Exp._m3 → OAI.Exp._m4 → OAI.Exp._m5 → OAI.Exp._m6 → OAI.Exp._m7 → OAI.Exp._m8 → OAI.Exp._m9 → OAI.Exp._m10 → OAI.Exp._m11 → OAI.Exp._m12 → ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) → LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ

theorem main : H1 → H2 → OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 => h2 hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10 hm11 h1

end OMA.R_Exponentials_two_pow_three_pow_transcendental_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
