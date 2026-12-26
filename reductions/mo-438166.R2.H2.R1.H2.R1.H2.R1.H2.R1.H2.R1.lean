import OMAReductions.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/Algebra/Finitistic, license Apache-2.0).
This closed atomic reduction tree partitions the 546-module (~2.08 MB cleaned)
proof of `OAI.LittleFinitistic.Main.exists_counterexample` into 9 reductions
and 10 leaf proofs (0 open siblings), each <= 400 KB and <= 250 local
definitions per reduction, bridging `K = ℂ` to `OMA.S_mo_438166.main`.
Modifications: Lean 4.33.1 compatibility adjustments (including
`_oai_tp_inductionOn`, `dif_pos`/`dif_neg`, `abbrev` for reducible/instance-
reducible defs, explicit `*_assoc` lemmas, and `erw`/`eqToHom` proofs), and
replacement of all `set_option`, `attribute`, `notation`, and disallowed
`@[...]` directives with plain Lean 4.33.1 declarations.
-/

-- === MOD: OAI.Algebra.Finitistic.Selection.MatrixModel ===
section
namespace OAI
open scoped commutatorElement

namespace LittleFinitistic

public def internalIndex (i : Fin 3) : Fin 5 := ⟨i.val+1,by omega⟩

@[simp] theorem internalIndex_ne_zero (i : Fin 3) : internalIndex i ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change i.val+1=0 at hv
  omega
@[simp] theorem internalIndex_ne_four (i : Fin 3) : internalIndex i ≠ 4 := by
  intro h
  have hv := congrArg Fin.val h
  change i.val+1=4 at hv
  omega
@[simp] theorem internalIndex_inj (i j : Fin 3) : internalIndex i = internalIndex j ↔ i=j := by
  constructor
  · intro h
    apply Fin.ext
    have hv := congrArg Fin.val h
    change i.val+1=j.val+1 at hv
    omega
  · rintro rfl
    rfl

section MatrixRepresentation

variable {R : Type*} [CommRing R]


public def matrixU (r : Rˣ) (i : Fin 3) (a : ℤ) : (Matrix (Fin 5) (Fin 5) R)ˣ :=
  transvectionUnit 0 (internalIndex i) (Ne.symm (internalIndex_ne_zero i)) (↑(r^a) : R)

public def matrixV (r : Rˣ) (i : Fin 3) (a : ℤ) : (Matrix (Fin 5) (Fin 5) R)ˣ :=
  transvectionUnit (internalIndex i) 4 (internalIndex_ne_four i) (↑(r^a) : R)

public def matrixW (r : Rˣ) (i j : Fin 3) (a : ℤ) : (Matrix (Fin 5) (Fin 5) R)ˣ :=
  if h : i=j then 1 else
    transvectionUnit (internalIndex i) (internalIndex j) (by simpa using h) (↑(r^a) : R)

public def matrixT (r : Rˣ) (i : Fin 3) : (Matrix (Fin 5) (Fin 5) R)ˣ :=
  diagonalUnit (fun j => if j=internalIndex i then r else 1)

theorem matrixU_square [CharP R 2] (r : Rˣ) (i : Fin 3) (a : ℤ) : matrixU r i a * matrixU r i a = 1 := by
  apply Units.ext
  change transvection 0 (internalIndex i) (↑(r^a) : R) *
      transvection 0 (internalIndex i) (↑(r^a) : R) = 1
  rw [transvection_same 0 (internalIndex i) (Ne.symm (internalIndex_ne_zero i))]
  simp [CharTwo.add_self_eq_zero,transvection]

theorem matrix_UU_commute (r : Rˣ) (i j : Fin 3) (a b : ℤ) :
    Commute (matrixU r i a) (matrixU r j b) := by
  exact transvectionUnit_commute _ _ _ _ _ _
    (internalIndex_ne_zero i) (internalIndex_ne_zero j) _ _

theorem matrix_VV_commute (r : Rˣ) (i j : Fin 3) (a b : ℤ) :
    Commute (matrixV r i a) (matrixV r j b) := by
  exact transvectionUnit_commute _ _ _ _ _ _
    (Ne.symm (internalIndex_ne_four j)) (Ne.symm (internalIndex_ne_four i)) _ _

theorem matrix_UV_commute (r : Rˣ) (i j : Fin 3) (a b : ℤ) (hij : i≠j) :
    Commute (matrixU r i a) (matrixV r j b) := by
  exact transvectionUnit_commute _ _ _ _ _ _ (by simpa using hij) (by decide) _ _

theorem matrix_WU_commute (r : Rˣ) (i j h : Fin 3) (a b : ℤ) (hhi : h≠i) :
    Commute (matrixW r i j a) (matrixU r h b) := by
  unfold matrixW
  split_ifs with hij
  · exact Commute.one_left _
  · exact transvectionUnit_commute _ _ _ _ _ _
      (internalIndex_ne_zero j) (by simpa using hhi) _ _

theorem matrix_WV_commute (r : Rˣ) (i j h : Fin 3) (a b : ℤ) (hhj : h≠j) :
    Commute (matrixW r i j a) (matrixV r h b) := by
  unfold matrixW
  split_ifs with hij
  · exact Commute.one_left _
  · exact transvectionUnit_commute _ _ _ _ _ _
      (by simpa using hhj.symm) (Ne.symm (internalIndex_ne_four i)) _ _

theorem matrix_UW_commutator (r : Rˣ) (i j : Fin 3) (a b : ℤ) (hij : i≠j) :
    ⁅matrixU r i a,matrixW r i j b⁆ = matrixU r j (a+b) := by
  unfold matrixW matrixU
  rw [dif_neg hij]
  simpa only [zpow_add,Units.val_mul] using
    transvectionUnit_commutator (R := R) 0 (internalIndex i) (internalIndex j)
      (Ne.symm (internalIndex_ne_zero i)) (by simpa using hij)
      (Ne.symm (internalIndex_ne_zero j)) (↑(r^a) : R) (↑(r^b) : R)

theorem matrix_WV_commutator (r : Rˣ) (i j : Fin 3) (a b : ℤ) (hij : i≠j) :
    ⁅matrixW r i j a,matrixV r j b⁆ = matrixV r i (a+b) := by
  unfold matrixW matrixV
  rw [dif_neg hij]
  simpa only [zpow_add,Units.val_mul] using
    transvectionUnit_commutator (R := R) (internalIndex i) (internalIndex j) 4
      (by simpa using hij) (internalIndex_ne_four j)
      (internalIndex_ne_four i) (↑(r^a) : R) (↑(r^b) : R)

theorem matrix_TT_commute (r : Rˣ) (i j : Fin 3) : Commute (matrixT r i) (matrixT r j) :=
  diagonalUnit_commute _ _

theorem matrix_W_diagonal (r : Rˣ) (i : Fin 3) (a : ℤ) : matrixW r i i a = 1 := by
  simp [matrixW]

theorem matrix_TU_conjugation (r : Rˣ) (l i : Fin 3) (a : ℤ) :
    matrixT r l * matrixU r i a * (matrixT r l)⁻¹ =
      matrixU r i (a-if l=i then 1 else 0) := by
  unfold matrixT matrixU
  rw [transvectionUnit_conjugation]
  have h0 : (0 : Fin 5) ≠ internalIndex l := (internalIndex_ne_zero l).symm
  by_cases h : l=i
  · subst l
    simp [h0,zpow_sub]
  · have hi : internalIndex i ≠ internalIndex l := by simpa using Ne.symm h
    simp [h0,hi,h]

theorem matrix_TV_conjugation (r : Rˣ) (l i : Fin 3) (a : ℤ) :
    matrixT r l * matrixV r i a * (matrixT r l)⁻¹ =
      matrixV r i (a+if l=i then 1 else 0) := by
  unfold matrixT matrixV
  rw [transvectionUnit_conjugation]
  have h4 : (4 : Fin 5) ≠ internalIndex l := (internalIndex_ne_four l).symm
  by_cases h : l=i
  · subst l
    simp [h4,zpow_add,mul_comm]
  · have hi : internalIndex i ≠ internalIndex l := by simpa using Ne.symm h
    simp [h4,hi,h]

theorem matrix_TW_conjugation (r : Rˣ) (l i j : Fin 3) (a : ℤ) :
    matrixT r l * matrixW r i j a * (matrixT r l)⁻¹ =
      matrixW r i j (a+(if l=i then 1 else 0)-if l=j then 1 else 0) := by
  by_cases hij : i=j
  · subst j
    simp [matrix_W_diagonal]
  · simp only [matrixW,dif_neg hij,matrixT]
    rw [transvectionUnit_conjugation]
    by_cases hli : l=i <;> by_cases hlj : l=j
    · exact False.elim (hij (hli.symm.trans hlj))
    · subst l
      have hji : internalIndex j ≠ internalIndex i := by simpa using Ne.symm hij
      simp [hji,hlj,zpow_add,mul_comm]
    · subst l
      have hij' : internalIndex i ≠ internalIndex j := by simpa using hij
      simp [hij',hli,zpow_sub]
    · have hi : internalIndex i ≠ internalIndex l := by simpa using Ne.symm hli
      have hj : internalIndex j ≠ internalIndex l := by simpa using Ne.symm hlj
      simp [hi,hj,hli,hlj]

public def matrixData [CharP R 2] (r : Rˣ) : SelectionGroupData (Matrix (Fin 5) (Fin 5) R)ˣ where
  T := matrixT r
  U := matrixU r
  V := matrixV r
  W := matrixW r
  square_U := matrixU_square r
  commute_UU i j a b _ := matrix_UU_commute r i j a b
  commute_VV i j a b _ := matrix_VV_commute r i j a b
  commute_UV := matrix_UV_commute r
  commute_WU := matrix_WU_commute r
  commute_WV := matrix_WV_commute r
  commutator_UW := matrix_UW_commutator r
  commutator_WV := matrix_WV_commutator r
  commute_TT := matrix_TT_commute r
  conj_TU := matrix_TU_conjugation r
  conj_TV := matrix_TV_conjugation r
  conj_TW := matrix_TW_conjugation r
  diagonal_W := matrix_W_diagonal r

public def matrixRepresentation [CharP R 2] (r : Rˣ) : Presentation.AuxiliaryGroup →*
    (Matrix (Fin 5) (Fin 5) R)ˣ := Presentation.ofData (matrixData r)

theorem matrixRepresentation_z [CharP R 2] (r : Rˣ) (N : ℤ) :
    matrixRepresentation r (Presentation.z N) = transvectionUnit 0 4 (by decide) (↑(r^N) : R) := by
  change Presentation.ofData (matrixData r)
    ⁅PresentedGroup.of (Presentation.Generator.U 0 0),PresentedGroup.of (Presentation.Generator.V 0 N)⁆ = _
  rw [map_commutatorElement,Presentation.ofData_of,Presentation.ofData_of]
  change ⁅matrixU r 0 0,matrixV r 0 N⁆ = _
  unfold matrixU matrixV
  rw [transvectionUnit_commutator 0 (internalIndex 0) 4 _ _ (by decide)]
  simp only [zpow_zero,Units.val_one,one_mul]


end MatrixRepresentation

public instance cyclicRing_nontrivial (m : ℕ) [NeZero m] : Nontrivial (CyclicRing m) := by
  let i : Fin m := ⟨0,Nat.pos_of_ne_zero (NeZero.ne m)⟩
  exact ⟨⟨cyclicBasis m (NeZero.ne m) i,0,(cyclicBasis m (NeZero.ne m)).ne_zero i⟩⟩

public instance cyclicRing_finiteInst (m : ℕ) [NeZero m] : Finite (CyclicRing m) :=
  cyclicRing_finite m (NeZero.ne m)

public instance cyclicRing_charTwo (m : ℕ) [NeZero m] : CharP (CyclicRing m) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (CyclicRing m)).injective 2

public noncomputable def cyclicUnit (m : ℕ) [NeZero m] : (CyclicRing m)ˣ :=
  (cyclic_root_isUnit m (Nat.pos_of_ne_zero (NeZero.ne m))).unit

@[simp] theorem cyclicUnit_val (m : ℕ) [NeZero m] :
    (cyclicUnit m : CyclicRing m) = AdjoinRoot.root (cyclicPolynomial m) :=
  IsUnit.unit_spec _

public noncomputable def cyclicRepresentation (m : ℕ) [NeZero m] : Presentation.AuxiliaryGroup →*
    (Matrix (Fin 5) (Fin 5) (CyclicRing m))ˣ := matrixRepresentation (cyclicUnit m)

theorem cyclicRepresentation_z (m : ℕ) [NeZero m] (i : ℕ) :
    cyclicRepresentation m (Presentation.z i) = transvectionUnit 0 4 (by decide)
      (AdjoinRoot.root (cyclicPolynomial m)^i) := by
  unfold cyclicRepresentation
  rw [matrixRepresentation_z]
  simp only [zpow_natCast,Units.val_pow_eq_pow_val,cyclicUnit_val]

theorem centralEmbedding_basis (m : ℕ) [NeZero m] (i : Fin m) :
    centralEmbedding m (Multiplicative.ofAdd (Pi.single i 1)) =
      cyclicRepresentation m (Presentation.z i.val) := by
  rw [cyclicRepresentation_z]
  apply Units.ext
  change transvection (R := CyclicRing m) (0 : Fin 5) 4 (∑ j : Fin m, (Pi.single i (1 : ZMod 2) : Fin m → ZMod 2) j •
      AdjoinRoot.root (cyclicPolynomial m) ^ (j : ℕ)) = _
  simp [Pi.single_apply, transvectionUnit]

public noncomputable abbrev FiniteQuotientGroup (m : ℕ) [NeZero m] := (cyclicRepresentation m).range

public instance finiteQuotientGroup_finite (m : ℕ) [NeZero m] : Finite (FiniteQuotientGroup m) :=
  inferInstance

public noncomputable def finiteQuotientMap (m : ℕ) [NeZero m] :
    Presentation.AuxiliaryGroup →* FiniteQuotientGroup m := (cyclicRepresentation m).rangeRestrict

theorem finiteQuotientMap_surjective (m : ℕ) [NeZero m] :
    Function.Surjective (finiteQuotientMap m) := (cyclicRepresentation m).rangeRestrict_surjective

theorem centralEmbedding_mem_center_map (m : ℕ) [NeZero m]
    (c : Fin m → ZMod 2) : centralEmbedding m (Multiplicative.ofAdd c) ∈
      (Subgroup.center Presentation.AuxiliaryGroup).map (cyclicRepresentation m) := by
  classical
  let S := (Subgroup.center Presentation.AuxiliaryGroup).map (cyclicRepresentation m)
  apply Pi.single_induction (fun c => centralEmbedding m (Multiplicative.ofAdd c) ∈ S) c
  · simp
  · intro f g hf hg
    change centralEmbedding m (Multiplicative.ofAdd f * Multiplicative.ofAdd g) ∈ S
    rw [map_mul]
    exact S.mul_mem hf hg
  · intro i a
    fin_cases a
    · change centralEmbedding m (Multiplicative.ofAdd (Pi.single i (0 : ZMod 2))) ∈ S
      simpa only [Pi.single_zero,ofAdd_zero,map_one] using S.one_mem
    · change centralEmbedding m (Multiplicative.ofAdd (Pi.single i (1 : ZMod 2))) ∈ S
      rw [centralEmbedding_basis]
      apply Subgroup.mem_map_of_mem
      exact Subgroup.mem_center_iff.mpr (fun g => (Presentation.z_central i.val g).eq.symm)

theorem centralEmbedding_mem_range (m : ℕ) [NeZero m]
    (c : Multiplicative (Fin m → ZMod 2)) :
    centralEmbedding m c ∈ (cyclicRepresentation m).range := by
  obtain ⟨g, _, hg⟩ := centralEmbedding_mem_center_map m c.toAdd
  exact ⟨g,hg⟩

public noncomputable def quotientCentralEmbedding (m : ℕ) [NeZero m] :
    Multiplicative (Fin m → ZMod 2) →* FiniteQuotientGroup m where
  toFun c := ⟨centralEmbedding m c, centralEmbedding_mem_range m c⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)

theorem quotientCentralEmbedding_injective (m : ℕ) [NeZero m] :
    Function.Injective (quotientCentralEmbedding m) := by
  intro a b h
  exact centralEmbedding_injective m (NeZero.ne m) (congrArg Subtype.val h)

theorem quotientCentralEmbedding_basis (m : ℕ) [NeZero m] (i : Fin m) :
    quotientCentralEmbedding m (Multiplicative.ofAdd (Pi.single i 1)) =
      finiteQuotientMap m (Presentation.z i.val) :=
  Subtype.ext (centralEmbedding_basis m i)

theorem quotientCentralEmbedding_central (m : ℕ) [NeZero m]
    (c : Multiplicative (Fin m → ZMod 2)) (g : FiniteQuotientGroup m) :
    Commute (quotientCentralEmbedding m c) g := by
  obtain ⟨x, hx, hxval⟩ := centralEmbedding_mem_center_map m c.toAdd
  obtain ⟨y, hy⟩ := finiteQuotientMap_surjective m g
  subst g
  apply Subtype.ext
  change centralEmbedding m c * cyclicRepresentation m y =
    cyclicRepresentation m y * centralEmbedding m c
  change cyclicRepresentation m x = centralEmbedding m c at hxval
  rw [← hxval, ← map_mul, ← map_mul]
  exact congrArg (cyclicRepresentation m) (Subgroup.mem_center_iff.mp hx y).symm

/-- The actual finite quotient in the manuscript, including the embedded elementary
abelian central subgroup and the prescribed images of all its basis elements. -/
theorem finite_central_quotient (m : ℕ) [NeZero m] :
    Function.Surjective (finiteQuotientMap m) ∧
    Function.Injective (quotientCentralEmbedding m) ∧
    (∀ c g, Commute (quotientCentralEmbedding m c) g) ∧
    (∀ i : Fin m, quotientCentralEmbedding m (Multiplicative.ofAdd (Pi.single i 1)) =
      finiteQuotientMap m (Presentation.z i.val)) :=
  ⟨finiteQuotientMap_surjective m,quotientCentralEmbedding_injective m,
    quotientCentralEmbedding_central m,quotientCentralEmbedding_basis m⟩

end LittleFinitistic

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.CharacterModule ===
section
namespace OAI
open scoped BigOperators

namespace LittleFinitistic
namespace CharacterModule

open MonoidAlgebra

variable {H F : Type*} [Group H] [Group F] [Fintype H]
variable (ψ : H →* F) (χ : H →* ℂˣ)

/-- The unnormalized character projector. Its identity coefficient is one,
so normalization is unnecessary for constructing the nonzero test module. -/
public noncomputable def projector : MonoidAlgebra ℂ F :=
  ∑ h : H, single (ψ h) ((χ h : ℂ)⁻¹)

theorem projector_coeff_one (hψ : Function.Injective ψ) :
    (projector ψ χ).coeff 1 = 1 := by
  classical
  have hp (h : H) : ψ h = 1 ↔ h = 1 := by
    rw [← map_one ψ]
    exact hψ.eq_iff
  simp [projector, coeff_sum, coeff_single, Finsupp.single_apply, hp]

theorem projector_ne_zero (hψ : Function.Injective ψ) : projector ψ χ ≠ 0 := by
  intro h
  have := projector_coeff_one ψ χ hψ
  rw [h] at this
  simp at this

theorem projector_eigen (h : H) :
    single (ψ h) (1 : ℂ) * projector ψ χ = (χ h : ℂ) • projector ψ χ := by
  classical
  unfold projector
  rw [Finset.mul_sum, Finset.smul_sum]
  have he := Equiv.sum_comp (Equiv.mulLeft h) (fun k : H =>
    (χ h : ℂ) • single (ψ k) ((χ k : ℂ)⁻¹))
  rw [← he]
  apply Finset.sum_congr rfl
  intro k _
  change single (ψ h) (1 : ℂ) * single (ψ k) ((χ k : ℂ)⁻¹) =
    (χ h : ℂ) • single (ψ (h*k)) ((χ (h*k) : ℂ)⁻¹)
  simp only [map_mul,Units.val_mul,single_mul_single,one_mul,
    smul_single,smul_eq_mul]
  congr 1
  field_simp

variable (hc : ∀ h g, Commute (ψ h) g)

/-- All vectors on which the central subgroup acts by the selected character. -/
public noncomputable def eigenspace : Submodule (MonoidAlgebra ℂ F) (MonoidAlgebra ℂ F) where
  carrier := {x | ∀ h, single (ψ h) (1 : ℂ) * x = (χ h : ℂ) • x}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb h
    simp [mul_add,ha h,hb h,smul_add]
  smul_mem' := by
    intro a x hx h
    change single (ψ h) (1 : ℂ) * (a*x) = (χ h : ℂ) • (a*x)
    rw [← mul_assoc, (MonoidAlgebra.single_commute (hc h) Commute.one_left a).eq,
      mul_assoc,hx h,mul_smul_comm]

theorem projector_mem : projector ψ χ ∈ eigenspace ψ χ hc :=
  projector_eigen ψ χ

theorem eigenspace_nontrivial (hψ : Function.Injective ψ) :
    Nontrivial (eigenspace ψ χ hc) := by
  refine ⟨⟨⟨projector ψ χ,projector_mem ψ χ hc⟩,0,?_⟩⟩
  intro h
  exact projector_ne_zero ψ χ hψ (congrArg Subtype.val h)

omit [Fintype H] in
theorem eigenspace_finiteDimensional [Finite F] :
    FiniteDimensional ℂ (eigenspace ψ χ hc) := by
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ F) :=
    Module.Finite.equiv (MonoidAlgebra.coeffLinearEquiv ℂ : MonoidAlgebra ℂ F ≃ₗ[ℂ] (F →₀ ℂ)).symm
  exact FiniteDimensional.of_injective ((eigenspace ψ χ hc).restrictScalars ℂ).subtype
    Subtype.val_injective

end CharacterModule
end LittleFinitistic

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.SelectionCharacter ===
section
namespace OAI
namespace LittleFinitistic

public noncomputable def parityValue (a : ZMod 2) : ℂˣ := if a = 0 then 1 else -1

@[simp] theorem parityValue_zero : parityValue 0 = 1 := by simp [parityValue]
@[simp] theorem parityValue_one : parityValue 1 = -1 := by norm_num [parityValue]

theorem parityValue_add (a b : ZMod 2) : parityValue (a+b) = parityValue a * parityValue b := by
  have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 : ZMod 2) + 1 = 0 from rfl,parityValue_zero,parityValue_one]
    simp

public def lastIndex (m : ℕ) [NeZero m] : Fin m := ⟨m-1,by have := NeZero.ne m; omega⟩

public noncomputable def selectionCharacter (m : ℕ) [NeZero m] :
    Multiplicative (Fin m → ZMod 2) →* ℂˣ where
  toFun c := parityValue (c.toAdd (lastIndex m))
  map_one' := parityValue_zero
  map_mul' first second := parityValue_add (first.toAdd (lastIndex m))
    (second.toAdd (lastIndex m))

@[simp] theorem selectionCharacter_basis (m : ℕ) [NeZero m] (i : Fin m) :
    selectionCharacter m (Multiplicative.ofAdd (Pi.single i 1)) =
      if i = lastIndex m then -1 else 1 := by
  classical
  change parityValue ((Pi.single i (1 : ZMod 2) : Fin m → ZMod 2) (lastIndex m)) = _
  by_cases h : i = lastIndex m
  · subst i
    simp
  · simp [h,Ne.symm h]

end LittleFinitistic

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.TestModules ===
section
namespace OAI
namespace LittleFinitistic
open MonoidAlgebra

public noncomputable abbrev TestModule (m : ℕ) [NeZero m] :=
  CharacterModule.eigenspace (quotientCentralEmbedding m) (selectionCharacter m)
    (quotientCentralEmbedding_central m)

public noncomputable instance testModule_nontrivial (m : ℕ) [NeZero m] : Nontrivial (TestModule m) :=
  CharacterModule.eigenspace_nontrivial _ _ _ (quotientCentralEmbedding_injective m)

public noncomputable instance testModule_finiteDimensional (m : ℕ) [NeZero m] :
    FiniteDimensional ℂ (TestModule m) :=
  CharacterModule.eigenspace_finiteDimensional _ _ _

public noncomputable def testRingMap (m : ℕ) [NeZero m] :
    SelectionRing →ₐ[ℂ] MonoidAlgebra ℂ (FiniteQuotientGroup m) :=
  MonoidAlgebra.mapDomainAlgHom ℂ ℂ (finiteQuotientMap m)

public noncomputable instance testModule_module (m : ℕ) [NeZero m] :
    Module SelectionRing (TestModule m) :=
  Module.compHom (TestModule m) (testRingMap m).toRingHom

@[simp] theorem testModule_smul_val (m : ℕ) [NeZero m]
    (r : SelectionRing) (x : TestModule m) :
    ((r • x : TestModule m) : MonoidAlgebra ℂ (FiniteQuotientGroup m)) = testRingMap m r * x := rfl

public instance testModule_scalarTower (m : ℕ) [NeZero m] : IsScalarTower ℂ SelectionRing (TestModule m) where
  smul_assoc c r x := by
    apply Subtype.ext
    change testRingMap m (c • r) * x.val = c • (testRingMap m r * x.val)
    rw [map_smul,smul_mul_assoc]

@[simp] theorem testRingMap_algebraZ (m : ℕ) [NeZero m] (q : ℤ) :
    testRingMap m (algebraZ q) = single (finiteQuotientMap m (Presentation.z q)) 1 := by
  simp [testRingMap,algebraZ]

theorem testModule_basis_action (m : ℕ) [NeZero m] (i : Fin m) (x : TestModule m) :
    algebraZ i.val • x = (if i = lastIndex m then (-1 : ℂ) else 1) • x := by
  apply Subtype.ext
  change testRingMap m (algebraZ i.val) * x.val = _
  rw [testRingMap_algebraZ,← quotientCentralEmbedding_basis]
  have hx := x.property (Multiplicative.ofAdd (Pi.single i 1))
  rw [selectionCharacter_basis] at hx
  by_cases h : i = lastIndex m
  · simp only [h,ite_true,Units.val_neg,Units.val_one] at hx ⊢
    exact hx
  · simp only [h,ite_false,Units.val_one] at hx ⊢
    exact hx

/-- The first m−1 selecting idempotents act as identity; the next acts as zero. -/
theorem testModule_idempotent_action (m : ℕ) [NeZero m] (i : Fin m) (x : TestModule m) :
    selectionIdempotent i.val • x = if i = lastIndex m then 0 else x := by
  classical
  unfold selectionIdempotent
  rw [smul_assoc,add_smul,one_smul,testModule_basis_action]
  split_ifs
  · rw [show (-1 : ℂ) • x = -x from neg_one_smul ℂ x,add_neg_cancel,smul_zero]
  · rw [one_smul,← two_smul ℂ x,smul_smul]
    norm_num
end LittleFinitistic

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selection.SelectionIteration ===
section
namespace OAI
namespace LittleFinitistic
open CategoryTheory

/-- The image of the central idempotent, expressed by its fixed vectors. -/
public noncomputable def selectedSubmodule (M : ModuleCat SelectionRing) : Submodule SelectionRing M where
  carrier := {x | selectionIdempotent 0 • x = x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change selectionIdempotent 0 • x = x at hx
    change selectionIdempotent 0 • y = y at hy
    change selectionIdempotent 0 • (x+y) = x+y
    rw [smul_add,hx,hy]
  smul_mem' := by
    intro r x hx
    change selectionIdempotent 0 • (r • x) = r • x
    rw [← mul_smul,(selectionIdempotent_central 0 r).eq,mul_smul,hx]

theorem selectedSubmodule_eq_image (M : ModuleCat SelectionRing) (x : M) :
    x ∈ selectedSubmodule M ↔ ∃ y : M, selectionIdempotent 0 • y = x := by
  constructor
  · intro hx; exact ⟨x,hx⟩
  · rintro ⟨y,rfl⟩
    change selectionIdempotent 0 • (selectionIdempotent 0 • y) = _
    rw [← mul_smul,selectionIdempotent_square]

/-- Exactly H(Y) = restriction along alpha of eY from the manuscript. -/
public noncomputable def selectionStep (M : ModuleCat SelectionRing) : ModuleCat SelectionRing :=
  (ModuleCat.restrictScalars (selectionAutomorphism 1).toRingHom).obj
    (ModuleCat.of SelectionRing (selectedSubmodule M))

public noncomputable def selectionIterate (M : ModuleCat SelectionRing) : ℕ → ModuleCat SelectionRing
  | 0 => M
  | n+1 => selectionStep (selectionIterate M n)

public def IdentityAt (M : ModuleCat SelectionRing) (q : ℕ) : Prop :=
  ∀ x : M, selectionIdempotent q • x = x

public def ZeroAt (M : ModuleCat SelectionRing) (q : ℕ) : Prop :=
  ∀ x : M, selectionIdempotent q • x = 0

theorem identityAt_step (M : ModuleCat SelectionRing) (q : ℕ)
    (h : IdentityAt M (q+1)) : IdentityAt (selectionStep M) q := by
  intro x
  apply Subtype.ext
  change selectionAutomorphism 1 (selectionIdempotent q) • x.val = x.val
  rw [selectionAutomorphism_idempotent]
  exact_mod_cast h x.val

theorem zeroAt_step (M : ModuleCat SelectionRing) (q : ℕ)
    (h : ZeroAt M (q+1)) : ZeroAt (selectionStep M) q := by
  intro x
  apply Subtype.ext
  change selectionAutomorphism 1 (selectionIdempotent q) • x.val = 0
  rw [selectionAutomorphism_idempotent]
  exact_mod_cast h x.val

theorem selectionStep_nontrivial (M : ModuleCat SelectionRing) [Nontrivial M]
    (h : IdentityAt M 0) : Nontrivial (selectionStep M) := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne M
  exact ⟨⟨⟨x,h x⟩,⟨y,h y⟩,fun he => hxy (congrArg Subtype.val he)⟩⟩

theorem selectionStep_subsingleton (M : ModuleCat SelectionRing)
    (h : ZeroAt M 0) : Subsingleton (selectionStep M) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  have hx : x.val = 0 := (x.property).symm.trans (h x.val)
  have hy : y.val = 0 := (y.property).symm.trans (h y.val)
  exact hx.trans hy.symm

theorem identityAt_iterate (M : ModuleCat SelectionRing) (n q : ℕ)
    (h : IdentityAt M (q+n)) : IdentityAt (selectionIterate M n) q := by
  induction n generalizing q with
  | zero => simpa [selectionIterate] using h
  | succ n ih =>
    apply identityAt_step
    apply ih
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem zeroAt_iterate (M : ModuleCat SelectionRing) (n q : ℕ)
    (h : ZeroAt M (q+n)) : ZeroAt (selectionIterate M n) q := by
  induction n generalizing q with
  | zero => simpa [selectionIterate] using h
  | succ n ih =>
    apply zeroAt_step
    apply ih
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

public noncomputable def testObject (m : ℕ) [NeZero m] : ModuleCat SelectionRing :=
  ModuleCat.of SelectionRing (TestModule m)

theorem testObject_identityAt (m : ℕ) [NeZero m] (q : ℕ) (hq : q < m-1) :
    IdentityAt (testObject m) q := by
  intro x
  let i : Fin m := ⟨q,by omega⟩
  have hi : i ≠ lastIndex m := by
    intro h
    have hv := congrArg Fin.val h
    change q = m-1 at hv
    omega
  exact (testModule_idempotent_action m i x).trans (if_neg hi)

theorem testObject_zeroAt (m : ℕ) [NeZero m] : ZeroAt (testObject m) (m-1) := by
  intro x
  exact (testModule_idempotent_action m (lastIndex m) x).trans (if_pos rfl)

theorem selectionIterate_test_nontrivial (m : ℕ) [NeZero m] (n : ℕ) (hn : n < m) :
    Nontrivial (selectionIterate (testObject m) n) := by
  induction n with
  | zero => exact testModule_nontrivial m
  | succ n ih =>
    have := ih (by omega)
    apply selectionStep_nontrivial
    apply identityAt_iterate
    simpa only [Nat.zero_add] using testObject_identityAt m n (by omega)

theorem selectionIterate_test_subsingleton (m : ℕ) [NeZero m] :
    Subsingleton (selectionIterate (testObject m) m) := by
  have hm : m = (m-1)+1 := by have := NeZero.ne m; omega
  have hzero : ZeroAt (selectionIterate (testObject m) (m-1)) 0 :=
    zeroAt_iterate (testObject m) (m-1) 0 (by simpa using testObject_zeroAt m)
  have h := selectionStep_subsingleton _ hzero
  change Subsingleton (selectionIterate (testObject m) ((m-1)+1)) at h
  rwa [← hm] at h

/-- Exact extinction under the manuscript's actual selection operation H:
every earlier iterate is nonzero and the m-th iterate is zero. -/
theorem selection_extinction (m : ℕ) [NeZero m] :
    (∀ n < m, Nontrivial (selectionIterate (testObject m) n)) ∧
    Subsingleton (selectionIterate (testObject m) m) :=
  ⟨selectionIterate_test_nontrivial m,selectionIterate_test_subsingleton m⟩

public noncomputable def complexObject (M : ModuleCat SelectionRing) : ModuleCat ℂ :=
  (ModuleCat.restrictScalars (algebraMap ℂ SelectionRing)).obj M

public noncomputable def selectionStep_inclusion (M : ModuleCat SelectionRing) :
    complexObject (selectionStep M) →ₗ[ℂ] complexObject M where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' c x := by
    change selectionAutomorphism 1 (algebraMap ℂ SelectionRing c) • x.val =
      algebraMap ℂ SelectionRing c • x.val
    rw [AlgEquiv.commutes]

theorem selectionStep_finiteDimensional (M : ModuleCat SelectionRing)
    [FiniteDimensional ℂ (complexObject M)] :
    FiniteDimensional ℂ (complexObject (selectionStep M)) :=
  FiniteDimensional.of_injective (selectionStep_inclusion M) Subtype.val_injective

theorem testObject_finiteDimensional (m : ℕ) [NeZero m] :
    FiniteDimensional ℂ (complexObject (testObject m)) := by
  let f : complexObject (testObject m) →ₗ[ℂ] TestModule m :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        have h : ∀ y : TestModule m, algebraMap ℂ SelectionRing c • y = c • y :=
          fun y => algebraMap_smul SelectionRing c y
        exact h x }
  exact FiniteDimensional.of_injective f (fun _ _ h => h)

theorem selectionIterate_test_finiteDimensional (m : ℕ) [NeZero m] (n : ℕ) :
    FiniteDimensional ℂ (complexObject (selectionIterate (testObject m) n)) := by
  induction n with
  | zero => exact testObject_finiteDimensional m
  | succ n ih =>
    have := ih
    exact selectionStep_finiteDimensional _
end LittleFinitistic

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedImageComparison ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SelectedImageComparison
open QuadraticEncoding SourceImageEvaluation
universe v
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y]
  [Module SelectionRing Y] [IsScalarTower ℂ SelectionRing Y]

/-- The evaluator's range is canonically the primary's actual H(Y), as a complex vector space. -/
public def equiv : imageSpace (k := ℂ) (Y := Y) (selectionIdempotent 0) ≃ₗ[ℂ]
    complexObject (selectionStep (ModuleCat.of SelectionRing Y)) where
  toFun x := ⟨x.val.down, by
    obtain ⟨z,hz⟩ := x.property
    have hz' : selectionIdempotent 0 • z.down = x.val.down := congrArg ULift.down hz
    change selectionIdempotent 0 • x.val.down = x.val.down
    rw [← hz',← mul_smul,selectionIdempotent_square]⟩
  invFun x := ⟨ULift.up x.val, ⟨ULift.up x.val, by
    change ULift.up (selectionIdempotent 0 • x.val) = ULift.up x.val
    exact congrArg ULift.up x.property⟩⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv x := by rfl
  map_add' x y := rfl
  map_smul' c x := by
    apply Subtype.ext
    change c • x.val.down = selectionAutomorphism 1 (algebraMap ℂ SelectionRing c) • x.val.down
    rw [AlgEquiv.commutes,algebraMap_smul]

public abbrev moduleAction (r : SelectionRing) (x : selectionStep (ModuleCat.of SelectionRing Y)) :
    selectionStep (ModuleCat.of SelectionRing Y) := r • x

/-- The evaluator's compressed alpha action is precisely the action on the primary's H(Y). -/
theorem equiv_action (r : SelectionRing)
    (x : imageSpace (k := ℂ) (Y := Y) (selectionIdempotent 0)) :
    equiv (Y := Y) ((imageCornerEnd (action (k := ℂ) (Y := Y) (selectionIdempotent 0)).hom
      (action (k := ℂ) (Y := Y) (selectionAutomorphism 1 r)).hom) x) =
    moduleAction (Y := Y) r (equiv (Y := Y) x) := by
  apply Subtype.ext
  have h := imageCorner_restriction (k := ℂ) (Y := Y) (selectionIdempotent 0)
    (selectionAutomorphism 1 r) (selectionIdempotent_square 0)
    (selectionIdempotent_central 0 (selectionAutomorphism 1 r)).eq x
  exact congrArg ULift.down h

theorem image_nontrivial_of (h : Nontrivial (selectionStep (ModuleCat.of SelectionRing Y))) :
    Nontrivial (imageSpace (k := ℂ) (Y := Y) (selectionIdempotent 0)) := by
  let i := equiv (Y := Y)
  obtain ⟨x,y,hxy⟩ := h.exists_pair_ne
  exact ⟨⟨i.symm x,i.symm y,fun h => hxy (i.symm.injective h)⟩⟩

theorem image_subsingleton_of (h : Subsingleton (selectionStep (ModuleCat.of SelectionRing Y))) :
    Subsingleton (imageSpace (k := ℂ) (Y := Y) (selectionIdempotent 0)) :=
  ⟨fun first second => (equiv (Y := Y)).injective
    (h.elim (equiv (Y := Y) first) (equiv (Y := Y) second))⟩
end LittleFinitistic.SelectedImageComparison

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedNativeEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SelectedNativeEvaluation
open QuadraticEncoding SourceImageEvaluation FiniteProjectiveHomotopy SelectedFixedDiagram
universe v
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  [Module SelectionRing Y] [IsScalarTower ℂ SelectionRing Y]

public abbrev H := complexObject (selectionStep (ModuleCat.of SelectionRing Y))
public instance : FiniteDimensional ℂ (H (Y := Y)) :=
  Module.Finite.of_surjective (SelectedImageComparison.equiv (Y := Y)).toLinearMap
    (SelectedImageComparison.equiv (Y := Y)).surjective

public def HK : K.{0,v} ℂ := ⟨(vectorStalk (k := ℂ)).obj (H (Y := Y)), single_property _ 0⟩
public def HDerived : FiniteVectorDerived.{0,v} (k := ℂ) :=
  (derivedEmbedding ℂ).toEssImage.obj (HK (Y := Y))
public def imageIsoK : imageK (k := ℂ) (Y := Y) e ≅ HK (Y := Y) :=
  (inclusion ℂ).preimageIso ((vectorStalk (k := ℂ)).mapIso
    (SelectedImageComparison.equiv (Y := Y)).toModuleIso)
public def imageIso : imageDerived (k := ℂ) (Y := Y) e ≅ HDerived (Y := Y) :=
  (derivedEmbedding ℂ).toEssImage.mapIso (imageIsoK (Y := Y))

/-- The actual primary H(Y), concentrated in degree zero, and its shift by three. -/
public abbrev target := HDerived (Y := Y) ⊞ (HDerived (Y := Y))⟦(3 : ℤ)⟧
public def targetIso : SelectedDiagramEvaluation.target (Y := Y) ≅ target (Y := Y) :=
  biprod.mapIso (imageIso (Y := Y))
    ((shiftFunctor (FiniteVectorDerived.{0,v} (k := ℂ)) (3 : ℤ)).mapIso (imageIso (Y := Y)))

public def V0Iso : (SelectedDiagramEvaluation.F (Y := Y)).obj fixed.V0 ≅ target (Y := Y) :=
  SelectedDiagramEvaluation.V0Iso ≪≫ targetIso

public def D0Iso : (SelectedDiagramEvaluation.sourceEvaluation (Y := Y)).obj fixed.D0 ≅ target (Y := Y) :=
  SelectedDiagramEvaluation.D0Iso ≪≫ targetIso
public def D1Iso : (SelectedDiagramEvaluation.sourceEvaluation (Y := Y)).obj fixed.D1 ≅ target (Y := Y) :=
  SelectedDiagramEvaluation.D1Iso ≪≫ targetIso
public def D2Iso : (SelectedDiagramEvaluation.sourceEvaluation (Y := Y)).obj fixed.D2 ≅ target (Y := Y) :=
  SelectedDiagramEvaluation.D2Iso ≪≫ targetIso
end LittleFinitistic.SelectedNativeEvaluation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedNativeAction ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
local instance {C} [CategoryTheory.Category C] [CategoryTheory.Abelian C] : HasDerivedCategory C := HasDerivedCategory.standard C
namespace LittleFinitistic.SelectedNativeEvaluation
open QuadraticEncoding SourceImageEvaluation FiniteProjectiveHomotopy SelectedFixedDiagram
universe v
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y]
  [Module SelectionRing Y] [IsScalarTower ℂ SelectionRing Y]

public abbrev imageEnd (r : SelectionRing) := imageCornerEnd
  (action (k := ℂ) (Y := Y) e).hom (action (k := ℂ) (Y := Y) (alpha r)).hom
public abbrev moduleIso := (SelectedImageComparison.equiv (Y := Y)).toModuleIso

public def HAction (r : SelectionRing) : End (H (Y := Y)) :=
  (moduleIso (Y := Y)).inv ≫ imageEnd (Y := Y) r ≫ (moduleIso (Y := Y)).hom

/-- The conjugated map is the primary selectionStep module action, on every vector. -/
theorem HAction_apply (r : SelectionRing) (x : H (Y := Y)) :
    (HAction (Y := Y) r).hom x = SelectedImageComparison.moduleAction (Y := Y) r x := by
  have h := SelectedImageComparison.equiv_action (Y := Y) r
    ((SelectedImageComparison.equiv (Y := Y)).symm x)
  dsimp only [HAction,moduleIso,LinearEquiv.toModuleIso] at *
  simp only [LinearEquiv.apply_symm_apply] at h
  exact h

lemma module_square (r : SelectionRing) :
    imageEnd (Y := Y) r ≫ (moduleIso (Y := Y)).hom =
      (moduleIso (Y := Y)).hom ≫ HAction (Y := Y) r := by
  simp only [HAction,Iso.hom_inv_id_assoc]

variable [FiniteDimensional ℂ Y]

public def HKAction (r : SelectionRing) : End (HK (Y := Y)) :=
  (inclusion ℂ).preimage ((vectorStalk (k := ℂ)).map (HAction (Y := Y) r))
public def HDerivedAction (r : SelectionRing) : End (HDerived (Y := Y)) :=
  (derivedEmbedding ℂ).toEssImage.map (HKAction (Y := Y) r)

lemma imageIsoK_hom : (inclusion ℂ).map (imageIsoK (Y := Y)).hom =
    (vectorStalk (k := ℂ)).map (moduleIso (Y := Y)).hom := by
  simp only [imageIsoK,Functor.preimageIso,Functor.mapIso_hom]
  erw [Functor.map_preimage]

lemma image_square (r : SelectionRing) :
    imageCorner (k := ℂ) (Y := Y) e (alpha r) ≫ (imageIso (Y := Y)).hom =
      (imageIso (Y := Y)).hom ≫ HDerivedAction (Y := Y) r := by
  apply (derivedTargetInclusion (k := ℂ)).map_injective
  rw [Functor.map_comp,Functor.map_comp]
  dsimp only [imageCorner]
  erw [Functor.map_preimage]
  change DerivedCategory.Qh.map ((vectorStalk (k := ℂ)).map (imageEnd (Y := Y) r)) ≫
    DerivedCategory.Qh.map ((inclusion ℂ).map (imageIsoK (Y := Y)).hom) =
    DerivedCategory.Qh.map ((inclusion ℂ).map (imageIsoK (Y := Y)).hom) ≫
    DerivedCategory.Qh.map ((inclusion ℂ).map (HKAction (Y := Y) r))
  rw [imageIsoK_hom]
  dsimp only [HKAction]
  erw [Functor.map_preimage]
  erw [← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,module_square]
  rfl

public abbrev targetAction (r : SelectionRing) : End (target (Y := Y)) :=
  biprod.map (HDerivedAction (Y := Y) r) ((HDerivedAction (Y := Y) r)⟦(3 : ℤ)⟧')

lemma target_square (r : SelectionRing) :
    SelectedDiagramEvaluation.targetAction (Y := Y) r ≫ (targetIso (Y := Y)).hom =
      (targetIso (Y := Y)).hom ≫ targetAction (Y := Y) r := by
  have h := image_square (Y := Y) r
  have hs := congrArg (shiftFunctor (FiniteVectorDerived.{0,v} (k := ℂ)) (3 : ℤ)).map h
  simp only [Functor.map_comp] at hs
  dsimp only [SelectedDiagramEvaluation.targetAction,targetIso,targetAction,biprod.mapIso]
  apply biprod.hom_ext
  · simp only [Category.assoc,biprod.map_fst,biprod.map_fst_assoc,h]
  · simp only [Category.assoc,biprod.map_snd,biprod.map_snd_assoc,Functor.mapIso_hom,hs]

/-- The fixed V0 evaluates equivariantly to the primary H(Y) plus H(Y)[3]. -/
theorem V0_action (r : SelectionRing) :
    (SelectedDiagramEvaluation.F (Y := Y)).map (fixed.rho r) ≫ (V0Iso (Y := Y)).hom =
      (V0Iso (Y := Y)).hom ≫ targetAction (Y := Y) r :=
  DiagramEvaluationSquares.compose _ _ _ SelectedDiagramEvaluation.V0Iso
    SelectedDiagramEvaluation.V0Iso targetIso targetIso
    (SelectedDiagramEvaluation.V0_action r) (target_square r)

theorem D_arrow01 (a : Fin (encoding.generators+1)) :
    (SelectedDiagramEvaluation.sourceEvaluation (Y := Y)).map (fixed.f a) ≫ (D1Iso (Y := Y)).hom =
      (D0Iso (Y := Y)).hom ≫ targetAction (Y := Y)
        (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) :=
  DiagramEvaluationSquares.compose _ _ _ SelectedDiagramEvaluation.D0Iso
    SelectedDiagramEvaluation.D1Iso targetIso targetIso
    (SelectedDiagramEvaluation.D_arrow01 a) (target_square _)

theorem D_arrow12 (a : Fin (encoding.generators+1)) :
    (SelectedDiagramEvaluation.sourceEvaluation (Y := Y)).map (fixed.g a) ≫ (D2Iso (Y := Y)).hom =
      (D1Iso (Y := Y)).hom ≫ targetAction (Y := Y)
        (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) :=
  DiagramEvaluationSquares.compose _ _ _ SelectedDiagramEvaluation.D1Iso
    SelectedDiagramEvaluation.D2Iso targetIso targetIso
    (SelectedDiagramEvaluation.D_arrow12 a) (target_square _)
end LittleFinitistic.SelectedNativeEvaluation

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedChainDiagram ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.SelectedChainDiagram
open SelectedFixedDiagram RelationBasisCoefficients ConcreteChainRepresentatives

public abbrev D0 := representative P fixed.D0
public abbrev D1 := representative P fixed.D1
public abbrev D2 := representative P fixed.D2

/-- Chain representatives and all specified relation homotopies for the one fixed diagram. -/
public structure Data where
  f : Fin (encoding.generators+1) → (D0 ⟶ D1)
  g : Fin (encoding.generators+1) → (D1 ⟶ D2)
  f_quotient : ∀ a, (HomotopyCategory.quotient (SourceVerdier.Proj P) (.up ℤ)).map (f a) = (fixed.f a).hom
  g_quotient : ∀ b, (HomotopyCategory.quotient (SourceVerdier.Proj P) (.up ℤ)).map (g b) = (fixed.g b).hom
  homotopy : ∀ r : RelationIndex P,
    Homotopy (∑ a, ∑ b, basisCoefficient P r a b • (f a ≫ g b)) 0

/-- These choices, too, are made once before any evaluation module Y. -/
public def fixedChain : Data := Classical.choice (by
  obtain ⟨f,g,hf,hg,⟨h⟩⟩ := quadratic_representatives P _ _ _
    fixed.D0 fixed.D1 fixed.D2 fixed.f fixed.g (basisCoefficient P) fixed.relations
  exact ⟨⟨f,g,hf,hg,h⟩⟩)

theorem bounded : BoundedHomotopy.boundedComplex (SourceVerdier.Proj P) D0 ∧
    BoundedHomotopy.boundedComplex (SourceVerdier.Proj P) D1 ∧
    BoundedHomotopy.boundedComplex (SourceVerdier.Proj P) D2 :=
  ⟨representative_bounded P fixed.D0,representative_bounded P fixed.D1,representative_bounded P fixed.D2⟩

public def fK (a : Fin (encoding.generators+1)) : fixed.D0 ⟶ fixed.D1 :=
  ObjectProperty.homMk ((HomotopyCategory.quotient (SourceVerdier.Proj P) (.up ℤ)).map (fixedChain.f a))
public def gK (b : Fin (encoding.generators+1)) : fixed.D1 ⟶ fixed.D2 :=
  ObjectProperty.homMk ((HomotopyCategory.quotient (SourceVerdier.Proj P) (.up ℤ)).map (fixedChain.g b))

theorem fK_eq (a : Fin (encoding.generators+1)) : fK a = fixed.f a := by
  apply ObjectProperty.hom_ext
  exact fixedChain.f_quotient a

theorem gK_eq (b : Fin (encoding.generators+1)) : gK b = fixed.g b := by
  apply ObjectProperty.hom_ext
  exact fixedChain.g_quotient b

universe v
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  [Module SelectionRing Y] [IsScalarTower ℂ SelectionRing Y]

theorem evaluated_f (a : Fin (encoding.generators+1)) :
    (SelectedDiagramEvaluation.sourceEvaluation (Y := Y)).map (fK a) ≫
      (SelectedNativeEvaluation.D1Iso (Y := Y)).hom =
    (SelectedNativeEvaluation.D0Iso (Y := Y)).hom ≫ SelectedNativeEvaluation.targetAction (Y := Y)
      (RelationBasisAction.arrow (SelectionEncoding.generator encoding) a) := by
  rw [fK_eq]
  exact SelectedNativeEvaluation.D_arrow01 a

theorem evaluated_g (b : Fin (encoding.generators+1)) :
    (SelectedDiagramEvaluation.sourceEvaluation (Y := Y)).map (gK b) ≫
      (SelectedNativeEvaluation.D2Iso (Y := Y)).hom =
    (SelectedNativeEvaluation.D1Iso (Y := Y)).hom ≫ SelectedNativeEvaluation.targetAction (Y := Y)
      (RelationBasisAction.arrow (SelectionEncoding.generator encoding) b) := by
  rw [gK_eq]
  exact SelectedNativeEvaluation.D_arrow12 b
end LittleFinitistic.SelectedChainDiagram

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.ArrowVertex ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct ModuleCat.Algebra
noncomputable section
namespace ExternalTensor.Section4.ArrowVertex
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

/-- Left multiplication on a bimodule, regarded as a right-linear map. -/
public def left (a : B) (N : ModuleCat.{u} (Enveloping k B)) :
    (forgetRight k B).obj N →ₗ[Bᵐᵒᵖ] (forgetRight k B).obj N where
  toFun x := (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (show N from x)
  map_add' x y := smul_add (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) (show N from x) (show N from y)
  map_smul' c x := by
    change (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • ((1 ⊗ₜ[k] c : Enveloping k B) • (show N from x)) =
      (1 ⊗ₜ[k] c : Enveloping k B) • ((a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (show N from x))
    erw [← mul_smul, ← mul_smul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

@[simp] theorem left_mul (a b : B) (N : ModuleCat.{u} (Enveloping k B))
    (x : (forgetRight k B).obj N) : left k B (a * b) N x = left k B a N (left k B b N x) := by
  change ((a * b) ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (show N from x) =
    (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • ((b ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (show N from x))
  erw [← mul_smul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

@[simp] theorem map_left {N N' : ModuleCat.{u} (Enveloping k B)}
    (f : N ⟶ N') (a : B) (x : (forgetRight k B).obj N) :
    (forgetRight k B).map f (left k B a N x) =
      left k B a N' ((forgetRight k B).map f x) := f.hom.map_smul _ _

/-- The actual fixed submodule eN, for an idempotent e. -/
public def space (e : B) (N : ModuleCat.{u} (Enveloping k B)) :
    Submodule Bᵐᵒᵖ ((forgetRight k B).obj N) :=
  LinearMap.ker (left k B e N - LinearMap.id)

@[simp] theorem mem_space (e : B) (N : ModuleCat.{u} (Enveloping k B))
    (x : (forgetRight k B).obj N) : x ∈ space k B e N ↔ left k B e N x = x := by
  simp [space, LinearMap.mem_ker, sub_eq_zero]

/-- For idempotents the fixed submodule is exactly the image eN. -/
theorem space_eq_range (e : B) (he : e * e = e)
    (N : ModuleCat.{u} (Enveloping k B)) :
    space k B e N = (left k B e N).range := by
  ext x
  rw [mem_space, LinearMap.mem_range]
  constructor
  · intro hx
    exact ⟨x, hx⟩
  · rintro ⟨y, rfl⟩
    rw [← left_mul, he]

/-- Vertex restriction retains the original elements, rather than chosen coordinates. -/
public def vertex (e : B) : ModuleCat.{u} (Enveloping k B) ⥤ ModuleCat.{u} Bᵐᵒᵖ where
  obj N := ModuleCat.of _ (space k B e N)
  map f := ModuleCat.ofHom
    { toFun x := ⟨(forgetRight k B).map f x.val, by
        rw [mem_space, ← map_left, (mem_space k B e _ _).1 x.property]⟩
      map_add' x y := Subtype.ext (map_add _ _ _)
      map_smul' c x := Subtype.ext (map_smul _ _ _) }
  map_id N := by ext x; rfl
  map_comp f g := by ext x; rfl
public instance vertex_additive (e : B) : (vertex k B e).Additive where
  map_add := by intros; ext x; rfl

public abbrev vertexComplex (e : B) : BiComplex k B ⥤ RightComplex B :=
  (vertex k B e).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The intervertex map is precisely left multiplication by a. -/
public def arrow (ei ej a : B) (hja : ej * a = a) : vertex k B ei ⟶ vertex k B ej where
  app N := ModuleCat.ofHom
    { toFun x := ⟨left k B a N x.val, by
        rw [mem_space, ← left_mul, hja]⟩
      map_add' x y := Subtype.ext (map_add _ _ _)
      map_smul' c x := Subtype.ext (map_smul _ _ _) }
  naturality {N N'} f := by ext x; apply Subtype.ext; exact (map_left k B f a x.val).symm

public abbrev arrowComplex (ei ej a : B) (hja : ej * a = a) (P : BiComplex k B) :
    (vertexComplex k B ei).obj P ⟶ (vertexComplex k B ej).obj P :=
  ((arrow k B ei ej a hja).mapHomologicalComplex (ComplexShape.up ℤ)).app P

@[simp] theorem arrow_original (ei ej a : B) (hja : ej * a = a)
    (P : BiComplex k B) (n : ℤ) (x : ((vertexComplex k B ei).obj P).X n) :
    (((arrowComplex k B ei ej a hja P).f n) x).val =
      (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • (show P.X n from x.val) := rfl

/-- Composition uses multiplication in B in the original arrow order. -/
theorem arrow_comp (ei ej el a b : B) (hja : ej * a = a)
    (hlb : el * b = b) (hlba : el * (b * a) = b * a) (P : BiComplex k B) :
    arrowComplex k B ei ej a hja P ≫ arrowComplex k B ej el b hlb P =
      arrowComplex k B ei el (b * a) hlba P := by
  ext n x
  apply Subtype.ext
  exact (left_mul k B b a (P.X n) x.val).symm

/-- The trivial path acts as the identity on its vertex. -/
@[simp] theorem arrow_id (e : B) (he : e * e = e) (P : BiComplex k B) :
    arrowComplex k B e e e he P = 𝟙 ((vertexComplex k B e).obj P) := by
  ext n x
  apply Subtype.ext
  exact (mem_space k B e (P.X n) x.val).1 x.property

/-- The original diagonal tensor e tensor n in its actual fixed submodule. -/
public def diagonal (e : B) (he : e * e = e) :
    𝟭 (ModuleCat.{u} Bᵐᵒᵖ) ⟶ columnFunctor k B e ⋙ vertex k B e where
  app N := ModuleCat.ofHom
    { toFun n := ⟨generator B e ⊗ₜ[k] n, by
        erw [mem_space]
        change (e • generator B e) ⊗ₜ[k] ((1 : Bᵐᵒᵖ) • n) = generator B e ⊗ₜ[k] n
        rw [one_smul]
        congr 1
        exact Subtype.ext he⟩
      map_add' x y := Subtype.ext (TensorProduct.tmul_add _ _ _)
      map_smul' c x := by
        apply Subtype.ext
        change generator B e ⊗ₜ[k] (c • x) =
          (1 ⊗ₜ[k] c : Enveloping k B) • (generator B e ⊗ₜ[k] x)
        rw [ExternalTensor.smul_tmul, one_smul] }
  naturality {N N'} f := by ext x; rfl

/-- Original insertion into a single induced column, degree by degree. -/
public def diagonalComplex (e : B) (he : e * e = e) (D : RightComplex B) :
    D ⟶ (vertexComplex k B e).obj ((columnComplex k B e).obj D) where
  f n := (diagonal k B e he).app (D.X n)
  comm' i j _hij := (diagonal k B e he).naturality (D.d i j)

theorem diagonal_naturality (e : B) (he : e * e = e)
    {D E : RightComplex B} (f : D ⟶ E) :
    f ≫ diagonalComplex k B e he E = diagonalComplex k B e he D ≫
      (vertexComplex k B e).map ((columnComplex k B e).map f) := by
  ext n x
  rfl

/-- Right multiplication in p at e_j agrees with left arrow action at e_i. -/
theorem diagonal_path (ei ej a : B) (hei : ei * ei = ei)
    (hej : ej * ej = ej) (hai : a * ei = a) (hja : ej * a = a)
    (D : RightComplex B) :
    diagonalComplex k B ej hej D ≫ (vertexComplex k B ej).map (path k B ei ej a hai D) =
      diagonalComplex k B ei hei D ≫
        arrowComplex k B ei ej a hja ((columnComplex k B ei).obj D) := by
  ext n x
  apply Subtype.ext
  change (pathMap ei ej a hai (generator B ej)) ⊗ₜ[k] x =
    (a • generator B ei) ⊗ₜ[k] ((1 : Bᵐᵒᵖ) • x)
  rw [one_smul]
  congr 1
  apply Subtype.ext
  exact hja.trans hai.symm

theorem arrow_naturality (ei ej a : B) (hja : ej * a = a)
    {P Q : BiComplex k B} (f : P ⟶ Q) :
    (vertexComplex k B ei).map f ≫ arrowComplex k B ei ej a hja Q =
      arrowComplex k B ei ej a hja P ≫ (vertexComplex k B ej).map f :=
  ((arrow k B ei ej a hja).mapHomologicalComplex (ComplexShape.up ℤ)).naturality f
end ExternalTensor.Section4.ArrowVertex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.ArrowCompatibility ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct ModuleCat.Algebra
noncomputable section
namespace ExternalTensor.Section4.ArrowVertex
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- Original insertion through the zero-column inclusion of the actual total. -/
public def iota {L₀ L₁ L₂ : BiComplex k B} (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁)
    (h : Homotopy (q ≫ p) 0) (e : B) (he : e * e = e)
    (D : RightComplex B) (t : (columnComplex k B e).obj D ⟶ L₀) :
    D ⟶ (vertexComplex k B e).obj (LittleFinitistic.RectificationTotal.total p q h) :=
  diagonalComplex k B e he D ≫ (vertexComplex k B e).map
    (t ≫ LittleFinitistic.RectificationTotal.inclusion p q h)

/-- The insertion has exactly the manuscript's diagonal tensor, before any coordinates. -/
@[simp] theorem iota_original {L₀ L₁ L₂ : BiComplex k B}
    (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁) (h : Homotopy (q ≫ p) 0)
    (e : B) (he : e * e = e) (D : RightComplex B)
    (t : (columnComplex k B e).obj D ⟶ L₀) (n : ℤ) (x : D.X n) :
    (((iota p q h e he D t).f n) x).val =
      ((t ≫ LittleFinitistic.RectificationTotal.inclusion p q h).f n)
        (generator B e ⊗ₜ[k] x) := rfl

/-- The original p-boundary produces compatibility in the actual target vertex. -/
public def compatibility {L₀ L₁ L₂ : BiComplex k B} (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁)
    (h : Homotopy (q ≫ p) 0) (ei ej a : B) (hei : ei * ei = ei)
    (hej : ej * ej = ej) (hai : a * ei = a) (hja : ej * a = a)
    {D E : RightComplex B} (f : D ⟶ E)
    (t : (columnComplex k B ei).obj D ⟶ L₀)
    (u : (columnComplex k B ej).obj E ⟶ L₀)
    (w : (columnComplex k B ej).obj D ⟶ L₁)
    (hw : w ≫ p = path k B ei ej a hai D ≫ t - (columnComplex k B ej).map f ≫ u) :
    Homotopy
      (iota p q h ei hei D t ≫ arrowComplex k B ei ej a hja
        (LittleFinitistic.RectificationTotal.total p q h))
      (f ≫ iota p q h ej hej E u) := by
  let inc := LittleFinitistic.RectificationTotal.inclusion p q h
  let F := vertexComplex k B ej
  have hb := (LittleFinitistic.RectificationTotal.boundaryHomotopy p q h).compLeft w
  have hh := ((vertex k B ej).mapHomotopy hb).compLeft (diagonalComplex k B ej hej D)
  have heq : diagonalComplex k B ej hej D ≫ F.map (w ≫ p ≫ inc) =
      iota p q h ei hei D t ≫ arrowComplex k B ei ej a hja
        (LittleFinitistic.RectificationTotal.total p q h) -
        f ≫ iota p q h ej hej E u := by
    rw [← Category.assoc w p inc, hw, Preadditive.sub_comp, Functor.map_sub,
      Preadditive.comp_sub]
    apply congrArg₂ (fun x y => x - y)
    · change diagonalComplex k B ej hej D ≫
          (vertexComplex k B ej).map ((path k B ei ej a hai D ≫ t) ≫ inc) = _
      rw [Category.assoc, Functor.map_comp, ← Category.assoc,
        diagonal_path k B ei ej a hei hej hai hja D, Category.assoc,
        ← arrow_naturality]
      rfl
    · change diagonalComplex k B ej hej D ≫
          (vertexComplex k B ej).map (((columnComplex k B ej).map f ≫ u) ≫ inc) = _
      rw [Category.assoc, Functor.map_comp, ← Category.assoc, ← diagonal_naturality]
      rfl
  refine Homotopy.equivSubZero.symm ?_
  change Homotopy (diagonalComplex k B ej hej D ≫ F.map (w ≫ p ≫ inc))
    (diagonalComplex k B ej hej D ≫ F.map (w ≫ 0)) at hh
  rw [comp_zero, Functor.map_zero, comp_zero, heq] at hh
  exact hh

variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)

public abbrev actualP : BiComplex k B := LittleFinitistic.RectificationTotal.total
  (p s D₀ D₁ D₂ f g) (q s D₀ D₁ D₂ f g) (nullHomotopy s D₀ D₁ D₂ f g H)

public abbrev iota0 (he : s.e₀ * s.e₀ = s.e₀) :=
  iota (p s D₀ D₁ D₂ f g) (q s D₀ D₁ D₂ f g) (nullHomotopy s D₀ D₁ D₂ f g H)
    s.e₀ he D₀ (inducedData s D₀ D₁ D₂ f g).in₀
public abbrev iota1 (he : s.e₁ * s.e₁ = s.e₁) :=
  iota (p s D₀ D₁ D₂ f g) (q s D₀ D₁ D₂ f g) (nullHomotopy s D₀ D₁ D₂ f g H)
    s.e₁ he D₁ (inducedData s D₀ D₁ D₂ f g).in₁
public abbrev iota2 (he : s.e₂ * s.e₂ = s.e₂) :=
  iota (p s D₀ D₁ D₂ f g) (q s D₀ D₁ D₂ f g) (nullHomotopy s D₀ D₁ D₂ f g H)
    s.e₂ he D₂ (inducedData s D₀ D₁ D₂ f g).in₂

/-- Compatibility of the actual original vertex-zero insertion with every 0-to-1 arrow. -/
public def compatibility01 (h₀ : s.e₀ * s.e₀ = s.e₀) (h₁ : s.e₁ * s.e₁ = s.e₁)
    (a : A) (ha : s.e₁ * s.a a = s.a a) :
    Homotopy (iota0 s D₀ D₁ D₂ f g H h₀ ≫
      arrowComplex k B s.e₀ s.e₁ (s.a a) ha (actualP s D₀ D₁ D₂ f g H))
      (f a ≫ iota1 s D₀ D₁ D₂ f g H h₁) :=
  compatibility _ _ _ _ _ _ h₀ h₁ (s.ha a) ha (f a) _ _
    (biproduct.ι (inducedData s D₀ D₁ D₂ f g).U a ≫ biprod.inl)
    (p_arrow01 s D₀ D₁ D₂ f g a)

/-- Compatibility of the actual original vertex-one insertion with every 1-to-2 arrow. -/
public def compatibility12 (h₁ : s.e₁ * s.e₁ = s.e₁) (h₂ : s.e₂ * s.e₂ = s.e₂)
    (b : J) (hb : s.e₂ * s.b b = s.b b) :
    Homotopy (iota1 s D₀ D₁ D₂ f g H h₁ ≫
      arrowComplex k B s.e₁ s.e₂ (s.b b) hb (actualP s D₀ D₁ D₂ f g H))
      (g b ≫ iota2 s D₀ D₁ D₂ f g H h₂) :=
  compatibility _ _ _ _ _ _ h₁ h₂ (s.hb b) hb (g b) _ _
    (biproduct.ι (inducedData s D₀ D₁ D₂ f g).V b ≫ biprod.inr)
    (p_arrow12 s D₀ D₁ D₂ f g b)
end ExternalTensor.Section4.ArrowVertex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.NativeArrowBridge ===
section
namespace OAI
open CategoryTheory HomologicalComplex
open scoped TensorProduct
noncomputable section
namespace ExternalTensor.Section4.ArrowVertex.NativeBridge
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

/-- The native and generic functors retain definitionally the same original fixed submodule. -/
theorem vertex_eq (e : B) : vertex k B e = LittleFinitistic.BimoduleVertex.functor k B e := rfl

variable {k B}
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)

/-- The native P is exactly the total already used for actual arrow compatibility. -/
theorem total_eq : actualP s D₀ D₁ D₂ f g H =
    LittleFinitistic.InducedRectification.total s D₀ D₁ D₂ f g H := rfl

/-- The native zero-column inclusion is exactly the one in the proved endpoints. -/
theorem inclusion_eq : LittleFinitistic.RectificationTotal.inclusion
    (p s D₀ D₁ D₂ f g) (q s D₀ D₁ D₂ f g) (nullHomotopy s D₀ D₁ D₂ f g H) =
      LittleFinitistic.InducedRectification.inclusion s D₀ D₁ D₂ f g H := rfl

public abbrev nativeVertex (e : B) :=
  (LittleFinitistic.BimoduleVertex.functor k B e).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The direct original insertion in the native P and native fixed-submodule functor. -/
public def originalIota (e : B) (he : e * e = e) (D : RightComplex B)
    (t : (columnComplex k B e).obj D ⟶ L0Prime s D₀ D₁ D₂ f g) :
    D ⟶ (nativeVertex e).obj (LittleFinitistic.InducedRectification.total s D₀ D₁ D₂ f g H) :=
  diagonalComplex k B e he D ≫ (nativeVertex e).map t ≫
    (nativeVertex e).map (LittleFinitistic.InducedRectification.inclusion s D₀ D₁ D₂ f g H)

/-- No comparison hypothesis is needed to identify the proved insertion with native maps. -/
theorem iota_eq_original (e : B) (he : e * e = e) (D : RightComplex B)
    (t : (columnComplex k B e).obj D ⟶ L0Prime s D₀ D₁ D₂ f g) :
    iota (p s D₀ D₁ D₂ f g) (q s D₀ D₁ D₂ f g)
      (nullHomotopy s D₀ D₁ D₂ f g H) e he D t =
      originalIota s D₀ D₁ D₂ f g H e he D t := by
  simp only [iota, originalIota, Functor.map_comp]
  rfl

/-- The native original diagonal map is determined by its tensor formula. -/
theorem diagonal_eq_of_original (e : B) (he : e * e = e) (D : RightComplex B)
    (j : D ⟶ (nativeVertex e).obj ((columnComplex k B e).obj D))
    (hj : ∀ n x, ((j.f n) x).val = generator B e ⊗ₜ[k] x) :
    j = diagonalComplex k B e he D := by
  ext n x
  apply Subtype.ext
  exact hj n x

/-- Actual arrow-01 compatibility with the native P, vertex functors and inclusions. -/
public def nativeCompatibility01 (h₀ : s.e₀ * s.e₀ = s.e₀) (h₁ : s.e₁ * s.e₁ = s.e₁)
    (a : A) (ha : s.e₁ * s.a a = s.a a) :
    Homotopy
      (originalIota s D₀ D₁ D₂ f g H s.e₀ h₀ D₀ (inducedData s D₀ D₁ D₂ f g).in₀ ≫
        arrowComplex k B s.e₀ s.e₁ (s.a a) ha
          (LittleFinitistic.InducedRectification.total s D₀ D₁ D₂ f g H))
      (f a ≫ originalIota s D₀ D₁ D₂ f g H s.e₁ h₁ D₁
        (inducedData s D₀ D₁ D₂ f g).in₁) := by
  have ht := compatibility01 s D₀ D₁ D₂ f g H h₀ h₁ a ha
  dsimp only [iota0, iota1] at ht
  erw [iota_eq_original s D₀ D₁ D₂ f g H,
    iota_eq_original s D₀ D₁ D₂ f g H] at ht
  exact ht

/-- Actual arrow-12 compatibility with the native P, vertex functors and inclusions. -/
public def nativeCompatibility12 (h₁ : s.e₁ * s.e₁ = s.e₁) (h₂ : s.e₂ * s.e₂ = s.e₂)
    (b : J) (hb : s.e₂ * s.b b = s.b b) :
    Homotopy
      (originalIota s D₀ D₁ D₂ f g H s.e₁ h₁ D₁ (inducedData s D₀ D₁ D₂ f g).in₁ ≫
        arrowComplex k B s.e₁ s.e₂ (s.b b) hb
          (LittleFinitistic.InducedRectification.total s D₀ D₁ D₂ f g H))
      (g b ≫ originalIota s D₀ D₁ D₂ f g H s.e₂ h₂ D₂
        (inducedData s D₀ D₁ D₂ f g).in₂) := by
  have ht := compatibility12 s D₀ D₁ D₂ f g H h₁ h₂ b hb
  dsimp only [iota1, iota2] at ht
  erw [iota_eq_original s D₀ D₁ D₂ f g H,
    iota_eq_original s D₀ D₁ D₂ f g H] at ht
  exact ht
end ExternalTensor.Section4.ArrowVertex.NativeBridge

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.TotalFunctorial ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CochainComplex.HomComplex
noncomputable section
namespace LittleFinitistic.RectificationTotal
variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
theorem biprodMap_comp {U V W X Y Z : C} (f : U ⟶ W) (g : V ⟶ X)
    (f' : W ⟶ Y) (g' : X ⟶ Z) :
    biprod.map f g ≫ biprod.map f' g' = biprod.map (f ≫ f') (g ≫ g') := by
  apply biprod.hom_ext <;> simp

variable {A B A' B' A'' B'' : CochainComplex C ℤ}

/-- A strictly commuting square induces the ordinary diagonal map of cones. -/
public def coneMap (q : A ⟶ B) (q' : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B')
    (w : u ≫ q' = q ≫ v) : mappingCone q ⟶ mappingCone q' :=
  homotopyCofiber.mapArrowHom q q' (fun j => ⟨j-1, by simp⟩)
    (Arrow.homMk u v w)

@[simp]
theorem coneMap_inl (q : A ⟶ B) (q' : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B')
    (w : u ≫ q' = q ≫ v) (i j : ℤ) (hij : i + (-1) = j) :
    (mappingCone.inl q).v i j hij ≫ (coneMap q q' u v w).f j =
      u.f i ≫ (mappingCone.inl q').v i j hij := by
  dsimp [coneMap, homotopyCofiber.mapArrowHom, mappingCone.inl]
  erw [homotopyCofiber.inlX_desc_f]
  simp
  congr 1
  exact homotopyCofiber.inrCompHomotopy_hom q' _ i j (by change j+1=i; omega)

theorem coneMap_inl_assoc (q : A ⟶ B) (q' : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B')
    (w : u ≫ q' = q ≫ v) (i j : ℤ) (hij : i + (-1) = j) {Z : C}
    (g : (mappingCone q').X j ⟶ Z) :
    (mappingCone.inl q).v i j hij ≫ (coneMap q q' u v w).f j ≫ g =
      u.f i ≫ (mappingCone.inl q').v i j hij ≫ g := by
  rw [← Category.assoc, coneMap_inl, Category.assoc]

@[simp]
theorem coneMap_inr (q : A ⟶ B) (q' : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B')
    (w : u ≫ q' = q ≫ v) (i : ℤ) :
    (mappingCone.inr q).f i ≫ (coneMap q q' u v w).f i =
      v.f i ≫ (mappingCone.inr q').f i := by
  dsimp [coneMap, homotopyCofiber.mapArrowHom, mappingCone.inr]
  exact homotopyCofiber.inrX_desc_f _ _ _ _

theorem coneMap_inr_assoc (q : A ⟶ B) (q' : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B')
    (w : u ≫ q' = q ≫ v) (i : ℤ) {Z : C} (g : (mappingCone q').X i ⟶ Z) :
    (mappingCone.inr q).f i ≫ (coneMap q q' u v w).f i ≫ g =
      v.f i ≫ (mappingCone.inr q').f i ≫ g := by
  rw [← Category.assoc, coneMap_inr, Category.assoc]

@[simp]
theorem cone_inl_termIso (q : A ⟶ B) (i j : ℤ) (hij : i+1=j) :
    (mappingCone.inl q).v j i (by omega) ≫ (homotopyCofiber.XIsoBiprod q i j hij).hom =
      biprod.inl :=
  homotopyCofiber.inlX_XIsoBiprod_hom _ _ _ _

@[simp]
theorem cone_inr_termIso (q : A ⟶ B) (i j : ℤ) (hij : i+1=j) :
    (mappingCone.inr q).f i ≫ (homotopyCofiber.XIsoBiprod q i j hij).hom =
      biprod.inr :=
  homotopyCofiber.inrX_XIsoBiprod_hom _ _ _ _

/-- On terms the cone map is exactly the sum of the two supplied maps. -/
theorem coneMap_term (q : A ⟶ B) (q' : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B')
    (w : u ≫ q' = q ≫ v) (i j : ℤ) (hij : i+1=j) :
    (coneMap q q' u v w).f i ≫ (homotopyCofiber.XIsoBiprod q' i j hij).hom =
      (homotopyCofiber.XIsoBiprod q i j hij).hom ≫ biprod.map (u.f j) (v.f i) := by
  apply mappingCone.ext_from q j i hij
  · erw [coneMap_inl_assoc, cone_inl_termIso, ← Category.assoc, cone_inl_termIso,
      biprod.inl_map]
  · erw [coneMap_inr_assoc, cone_inr_termIso, ← Category.assoc, cone_inr_termIso,
      biprod.inr_map]

@[simp]
theorem coneMap_id (q : A ⟶ B) : coneMap q q (𝟙 A) (𝟙 B) (by simp) = 𝟙 _ := by
  change homotopyCofiber.mapArrowHom q q _ (𝟙 _) = 𝟙 _
  exact homotopyCofiber.mapArrowHom_id _ _

theorem coneMap_comp (q : A ⟶ B) (q' : A' ⟶ B') (q'' : A'' ⟶ B'')
    (u : A ⟶ A') (v : B ⟶ B') (w : u ≫ q' = q ≫ v)
    (u' : A' ⟶ A'') (v' : B' ⟶ B'') (w' : u' ≫ q'' = q' ≫ v') :
    coneMap q q'' (u ≫ u') (v ≫ v') (by rw [Category.assoc, w', ← Category.assoc, w, Category.assoc]) =
      coneMap q q' u v w ≫ coneMap q' q'' u' v' w' := by
  exact homotopyCofiber.mapArrowHom_comp _ _ _ _ (Arrow.homMk u v w) (Arrow.homMk u' v' w')

variable {L₀ L₁ L₂ M₀ M₁ M₂ N₀ N₁ N₂ : CochainComplex C ℤ}
variable {p : L₁ ⟶ L₀} {q : L₂ ⟶ L₁} {h : Homotopy (q ≫ p) 0}
variable {p' : M₁ ⟶ M₀} {q' : M₂ ⟶ M₁} {h' : Homotopy (q' ≫ p') 0}

/-- Morphisms preserve both degree-zero maps and the specified relation
homotopy, which is part of the three-column input data. -/
public structure MapData (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁) (h : Homotopy (q ≫ p) 0)
    (p' : M₁ ⟶ M₀) (q' : M₂ ⟶ M₁) (h' : Homotopy (q' ≫ p') 0) where
  f₀ : L₀ ⟶ M₀
  f₁ : L₁ ⟶ M₁
  f₂ : L₂ ⟶ M₂
  commP : f₁ ≫ p' = p ≫ f₀
  commQ : f₂ ≫ q' = q ≫ f₁
  commH : ∀ i j, f₂.f i ≫ h'.hom i j = h.hom i j ≫ f₀.f j

namespace MapData
variable (a : MapData p q h p' q' h')

public def inner : mappingCone q ⟶ mappingCone q' := coneMap q q' a.f₂ a.f₁ a.commQ

theorem rectifyingMap_naturality : a.inner ≫ rectifyingMap p' q' h' =
    rectifyingMap p q h ≫ a.f₀ := by
  ext n
  apply mappingCone.ext_from q (n+1) n rfl
  · simp only [comp_f, inner, coneMap_inl_assoc, rectifyingMap, mappingCone.inl_v_desc_f_assoc,
      mappingCone.inl_v_desc_f]
    exact a.commH (n+1) n
  · simp only [comp_f, inner, coneMap_inr_assoc, rectifyingMap,
      mappingCone.inr_f_desc_f_assoc, mappingCone.inr_f_desc_f]
    exact congrArg (fun f => f.f n) a.commP

/-- The induced chain map of the native primary's actual iterated-cone total. -/
public def totalMap : total p q h ⟶ total p' q' h' :=
  coneMap (rectifyingMap p q h) (rectifyingMap p' q' h') a.inner a.f₀
    a.rectifyingMap_naturality

/-- The zero-column inclusion is preserved by the actual induced total map. -/
theorem inclusion_totalMap : inclusion p q h ≫ a.totalMap =
    a.f₀ ≫ inclusion p' q' h' := by
  ext n
  exact coneMap_inr _ _ _ _ _ n

/-- The induced total map is the actual diagonal triple under the native
term decomposition, including both cohomological shifts. -/
theorem totalMap_term (n : ℤ) :
    a.totalMap.f n ≫ (termIso p' q' h' n).hom =
      (termIso p q h n).hom ≫
        biprod.map (biprod.map (a.f₂.f (n+2)) (a.f₁.f (n+1))) (a.f₀.f n) := by
  unfold totalMap termIso
  erw [Iso.trans_hom, Iso.trans_hom, biprod.mapIso_hom, biprod.mapIso_hom, Iso.refl_hom, Iso.refl_hom]
  erw [← Category.assoc, coneMap_term]
  erw [Category.assoc, Category.assoc, biprodMap_comp, biprodMap_comp,
    Category.comp_id, Category.id_comp]
  congr 2
  exact coneMap_term q q' a.f₂ a.f₁ a.commQ (n+1) (n+2) (by omega)

public def id (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁) (h : Homotopy (q ≫ p) 0) :
    MapData p q h p q h where
  f₀ := 𝟙 _
  f₁ := 𝟙 _
  f₂ := 𝟙 _
  commP := by simp
  commQ := by simp
  commH := by intros; simp

variable {p'' : N₁ ⟶ N₀} {q'' : N₂ ⟶ N₁} {h'' : Homotopy (q'' ≫ p'') 0}
public def comp (b : MapData p' q' h' p'' q'' h'') : MapData p q h p'' q'' h'' where
  f₀ := a.f₀ ≫ b.f₀
  f₁ := a.f₁ ≫ b.f₁
  f₂ := a.f₂ ≫ b.f₂
  commP := by rw [Category.assoc, b.commP, ← Category.assoc, a.commP, Category.assoc]
  commQ := by rw [Category.assoc, b.commQ, ← Category.assoc, a.commQ, Category.assoc]
  commH i j := by
    simp only [comp_f]
    rw [Category.assoc, b.commH, ← Category.assoc, a.commH, Category.assoc]

@[simp] theorem totalMap_id : (id p q h).totalMap = 𝟙 _ := by
  simp [totalMap, inner, id, coneMap_id, total]

theorem totalMap_comp (b : MapData p' q' h' p'' q'' h'') :
    (a.comp b).totalMap = a.totalMap ≫ b.totalMap := by
  have hi : (a.comp b).inner = a.inner ≫ b.inner := coneMap_comp _ _ _ _ _ _ _ _ _
  refine Eq.trans ?_ (coneMap_comp _ _ _ a.inner a.f₀ a.rectifyingMap_naturality
    b.inner b.f₀ b.rectifyingMap_naturality)
  change coneMap _ _ (a.comp b).inner (a.f₀ ≫ b.f₀) _ = _
  congr 1

end MapData
end LittleFinitistic.RectificationTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.SourceFiltration ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open LittleFinitistic.RectificationTotal
open scoped TensorProduct ModuleCat.Algebra
noncomputable section
namespace ExternalTensor.Section4.SourceFiltration
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (t : AssemblyData (C := BiComplex k B) (A := A) (J := J) (R := R))

/-- Source at least one: the actual D1 and D2 vertex terms and D1 arrow terms. -/
public abbrev F1₀ := t.V₁ ⊞ t.V₂
public abbrev F1₁ := ⨁ t.V
public def Z : BiComplex k B where
  X _ := ModuleCat.of _ PUnit
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

public def p1 : F1₁ t ⟶ F1₀ t :=
  biproduct.desc fun b => t.pb₁ b ≫ biprod.inl - t.pb₂ b ≫ biprod.inr

public def h1 : Homotopy ((0 : Z ⟶ F1₁ t) ≫ p1 t) 0 where
  hom _ _ := 0
  zero _ _ _ := rfl
  comm _ := by simp [dNext, prevD]

/-- Source zero quotient: retain precisely the path-multiplication terms. -/
public def p0 : (⨁ t.U) ⟶ t.V₀ := biproduct.desc t.pa₀

public def q0 : t.L₂ ⟶ (⨁ t.U) :=
  biproduct.desc fun r => ∑ a, ∑ b, t.qa r a b ≫ biproduct.ι t.U a

theorem q0_p0 : q0 t ≫ p0 t = 0 := by
  apply biproduct.hom_ext'
  intro r
  simpa [q0, p0, Preadditive.sum_comp] using t.first r

public def h0 : Homotopy (q0 t ≫ p0 t) 0 where
  hom _ _ := 0
  zero _ _ _ := rfl
  comm n := by rw [q0_p0]; simp [dNext, prevD]

omit [Fintype R] in
theorem in_p : (biprod.inr : F1₁ t ⟶ t.L₁) ≫ t.p =
    p1 t ≫ (biprod.inr : F1₀ t ⟶ t.L₀) := by
  apply biproduct.hom_ext'
  intro b
  simp [AssemblyData.p, p1, AssemblyData.in₁, AssemblyData.in₂,
    Preadditive.sub_comp]

omit [Fintype R] in
theorem p_out : t.p ≫ (biprod.fst : t.L₀ ⟶ t.V₀) =
    (biprod.fst : t.L₁ ⟶ ⨁ t.U) ≫ p0 t := by
  apply biprod.hom_ext' <;> apply biproduct.hom_ext' <;> intro a <;>
    simp [AssemblyData.p, p0, AssemblyData.in₀, AssemblyData.in₁,
      AssemblyData.in₂, Preadditive.sub_comp]

theorem q_out : t.q ≫ (biprod.fst : t.L₁ ⟶ ⨁ t.U) = q0 t := by
  apply biproduct.hom_ext'
  intro r
  simp [AssemblyData.q, q0, Preadditive.sum_comp, Preadditive.add_comp]

variable (h : Homotopy (t.q ≫ t.p) 0)
/-- The original summand inclusion, as a triple preserving the specified homotopy. -/
public def include1 : MapData (p1 t) 0 (h1 t) t.p t.q h where
  f₀ := biprod.inr
  f₁ := biprod.inr
  f₂ := 0
  commP := in_p t
  commQ := by simp
  commH i j := by simp [h1]

/-- Projection onto the actual source-zero quotient. The condition only records
that the supplied homotopy increases source index; it is proved for Section4 inputs below. -/
public def quotient0 (hh : ∀ i j, h.hom i j ≫ (biprod.fst : t.L₀ ⟶ t.V₀).f j = 0) :
    MapData t.p t.q h (p0 t) (q0 t) (h0 t) where
  f₀ := biprod.fst
  f₁ := biprod.fst
  f₂ := 𝟙 _
  commP := (p_out t).symm
  commQ := by simpa using (q_out t).symm
  commH i j := by simpa [h0] using (hh i j).symm

/-- The second filtration step and its source-one quotient. -/
public def p2 : Z (k := k) (B := B) ⟶ t.V₂ := 0

public def h2 : Homotopy ((0 : Z ⟶ Z) ≫ p2 t) 0 where
  hom _ _ := 0
  zero _ _ _ := rfl
  comm _ := by simp [p2, dNext, prevD]

public def pGrade1 : F1₁ t ⟶ t.V₁ := biproduct.desc t.pb₁

public def hGrade1 : Homotopy ((0 : Z ⟶ F1₁ t) ≫ pGrade1 t) 0 where
  hom _ _ := 0
  zero _ _ _ := rfl
  comm _ := by simp [dNext, prevD]

public def include2 : MapData (p2 t) 0 (h2 t) (p1 t) 0 (h1 t) where
  f₀ := biprod.inr
  f₁ := 0
  f₂ := 𝟙 _
  commP := by simp [p2]
  commQ := by simp
  commH i j := by simp [h1, h2]

public def quotient1 : MapData (p1 t) 0 (h1 t) (pGrade1 t) 0 (hGrade1 t) where
  f₀ := biprod.fst
  f₁ := 𝟙 _
  f₂ := 𝟙 _
  commP := by
    rw [Category.id_comp]
    apply biproduct.hom_ext'
    intro b
    simp [p1, pGrade1, Preadditive.sub_comp]
  commQ := by simp
  commH i j := by simp [h1, hGrade1]

/-- Changing the endpoint proofs does not change a homotopy's components. -/
theorem cast_hom {X Y : BiComplex k B} {a b a' b' : X ⟶ Y}
    (ha : a = a') (hb : b = b') (e : Homotopy a b = Homotopy a' b')
    (v : Homotopy a b) : (cast e v).hom = v.hom := by
  subst a'
  subst b'
  rfl

variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)

theorem induced_h_out (i j : ℤ) :
    (nullHomotopy s D₀ D₁ D₂ f g H).hom i j ≫
      (biprod.fst : L0Prime s D₀ D₁ D₂ f g ⟶
        (inducedData s D₀ D₁ D₂ f g).V₀).f j = 0 := by
  classical
  unfold nullHomotopy
  simp only [eq_mpr_eq_cast, eq_mp_eq_cast]
  rw [cast_hom (by simp [AssemblyData.composite]) (by simp)]
  rw [cast_hom (ha := ?_) (hb := ?_)]
  rotate_left
  · simp
  · simp
  change ((-1 : k) • h s D₀ D₁ D₂ f g H i j) ≫ _ = 0
  rw [Linear.smul_comp]
  suffices h s D₀ D₁ D₂ f g H i j ≫
      (biprod.fst : L0Prime s D₀ D₁ D₂ f g ⟶
        (inducedData s D₀ D₁ D₂ f g).V₀).f j = 0 by rw [this, smul_zero]
  rw [h_formula, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro r _
  dsimp only [AssemblyData.in₂]
  erw [Category.assoc, Category.assoc, ← comp_f, Category.assoc, biprod.inr_fst,
    CategoryTheory.Limits.comp_zero]

/-- Actual Section 4 source filtration inclusion; no decomposition is assumed. -/
public abbrev inducedInclude1 := include1 (inducedData s D₀ D₁ D₂ f g)
  (nullHomotopy s D₀ D₁ D₂ f g H)
/-- Actual Section 4 source quotient; homotopy compatibility is proved above. -/
public abbrev inducedQuotient0 := quotient0 (inducedData s D₀ D₁ D₂ f g)
  (nullHomotopy s D₀ D₁ D₂ f g H) (induced_h_out s D₀ D₁ D₂ f g H)
end ExternalTensor.Section4.SourceFiltration

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.ExactProducts ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.RectificationTotal
variable {A B C A' B' C' : Type*} [Zero C] [Zero C']
variable {f : A → B} {g : B → C} {f' : A' → B'} {g' : B' → C'}

/-- Exact pairs remain exact under the concrete binary product of maps. -/
theorem exact_prod (h : Function.Exact f g) (h' : Function.Exact f' g') :
    Function.Exact (Prod.map f f') (Prod.map g g') := by
  rintro ⟨x, x'⟩
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h x).mp (congrArg Prod.fst hx)
    obtain ⟨y', hy'⟩ := (h' x').mp (congrArg Prod.snd hx)
    exact ⟨(y,y'), Prod.ext hy hy'⟩
  · rintro ⟨⟨y,y'⟩, hy⟩
    rw [← hy]
    exact Prod.ext (h.apply_apply_eq_zero y) (h'.apply_apply_eq_zero y')

/-- Short exactness is also preserved by the concrete binary product. -/
theorem shortExact_prod (h : Function.Exact f g) (h' : Function.Exact f' g')
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (hg : Function.Surjective g) (hg' : Function.Surjective g') :
    Function.Injective (Prod.map f f') ∧
      Function.Exact (Prod.map f f') (Prod.map g g') ∧
      Function.Surjective (Prod.map g g') := by
  refine ⟨?_, exact_prod h h', ?_⟩
  · intro x y hxy
    exact Prod.ext (hf (congrArg Prod.fst hxy)) (hf' (congrArg Prod.snd hxy))
  · rintro ⟨z,z'⟩
    obtain ⟨x,hx⟩ := hg z
    obtain ⟨x',hx'⟩ := hg' z'
    exact ⟨(x,x'),Prod.ext hx hx'⟩

variable {X Y Z X' Y' Z' : Type*} [Zero Z] [Zero Z']
variable (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z') (eZzero : eZ 0 = 0)
variable {f : X → Y} {g : Y → Z} {f' : X' → Y'} {g' : Y' → Z'}
variable (commF : ∀ x, eY (f x) = f' (eX x))
variable (commG : ∀ y, eZ (g y) = g' (eY y))

include eX eY eZ eZzero commF commG

theorem exact_transport (h : Function.Exact f' g') : Function.Exact f g := by
  intro y
  constructor
  · intro hy
    obtain ⟨x',hx'⟩ := (h (eY y)).mp (by rw [← commG, hy, eZzero])
    refine ⟨eX.symm x', eY.injective ?_⟩
    rw [commF, eX.apply_symm_apply, hx']
  · rintro ⟨x,rfl⟩
    apply eZ.injective
    rw [commG, commF, h.apply_apply_eq_zero, eZzero]

theorem shortExact_transport (hf : Function.Injective f') (h : Function.Exact f' g')
    (hg : Function.Surjective g') :
    Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  refine ⟨?_, exact_transport eX eY eZ eZzero commF commG h, ?_⟩
  · intro x y hxy
    apply eX.injective
    apply hf
    rw [← commF, ← commF, hxy]
  · intro z
    obtain ⟨y',hy'⟩ := hg (eZ z)
    refine ⟨eY.symm y',eZ.injective ?_⟩
    rw [commG, eY.apply_symm_apply, hy']
end LittleFinitistic.RectificationTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.TotalExact ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
noncomputable section
namespace LittleFinitistic.RectificationTotal
universe u
variable {S : Type u} [Ring S]

/-- The canonical binary sum/product identification respects the supplied maps. -/
theorem prodIso_naturality {X Y X' Y' : ModuleCat.{u} S} (f : X ⟶ X') (g : Y ⟶ Y') :
    biprod.map f g ≫ (ModuleCat.biprodIsoProd X' Y').hom =
      (ModuleCat.biprodIsoProd X Y).hom ≫ ModuleCat.ofHom (f.hom.prodMap g.hom) := by
  apply (cancel_epi (ModuleCat.biprodIsoProd X Y).inv).1
  apply (cancel_mono (ModuleCat.biprodIsoProd X' Y').inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
  apply biprod.hom_ext
  · simp only [Category.assoc, biprod.map_fst, ModuleCat.biprodIsoProd_inv_comp_fst]
    rw [← Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst]
    rfl
  · simp only [Category.assoc, biprod.map_snd, ModuleCat.biprodIsoProd_inv_comp_snd]
    rw [← Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd]
    rfl

variable {L₀ L₁ L₂ M₀ M₁ M₂ N₀ N₁ N₂ : CochainComplex (ModuleCat.{u} S) ℤ}
variable {p : L₁ ⟶ L₀} {q : L₂ ⟶ L₁} {h : Homotopy (q ≫ p) 0}
variable {p' : M₁ ⟶ M₀} {q' : M₂ ⟶ M₁} {h' : Homotopy (q' ≫ p') 0}
variable {p'' : N₁ ⟶ N₀} {q'' : N₂ ⟶ N₁} {h'' : Homotopy (q'' ≫ p'') 0}

/-- The native total's term as the actual product of the three input modules. -/
public def totalTermIso (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁) (h : Homotopy (q ≫ p) 0) (n : ℤ) :
    (total p q h).X n ≅ ModuleCat.of S ((L₂.X (n+2) × L₁.X (n+1)) × L₀.X n) :=
  termIso p q h n ≪≫
    biprod.mapIso (ModuleCat.biprodIsoProd _ _) (Iso.refl _) ≪≫
    ModuleCat.biprodIsoProd _ _

namespace MapData
variable (a : MapData p q h p' q' h')

/-- The explicit total map acts componentwise in the concrete term product. -/
theorem totalMap_product (n : ℤ) :
    a.totalMap.f n ≫ (totalTermIso p' q' h' n).hom =
      (totalTermIso p q h n).hom ≫ ModuleCat.ofHom
        (((a.f₂.f (n+2)).hom.prodMap (a.f₁.f (n+1)).hom).prodMap (a.f₀.f n).hom) := by
  have hb :
      biprod.map (biprod.map (a.f₂.f (n+2)) (a.f₁.f (n+1))) (a.f₀.f n) ≫
        biprod.map (ModuleCat.biprodIsoProd (M₂.X (n+2)) (M₁.X (n+1))).hom (𝟙 (M₀.X n)) =
      biprod.map (ModuleCat.biprodIsoProd (L₂.X (n+2)) (L₁.X (n+1))).hom (𝟙 (L₀.X n)) ≫
        biprod.map (ModuleCat.ofHom ((a.f₂.f (n+2)).hom.prodMap (a.f₁.f (n+1)).hom)) (a.f₀.f n) := by
    rw [biprodMap_comp, biprodMap_comp, Category.comp_id, Category.id_comp,
      prodIso_naturality]
  dsimp only [totalTermIso, Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom]
  rw [← Category.assoc, a.totalMap_term]
  simp only [Category.assoc]
  erw [biprod.mapIso_hom, biprod.mapIso_hom, Iso.refl_hom, Iso.refl_hom]
  rw [reassoc_of% hb]
  rw [prodIso_naturality]

/-- A short exact triple of column maps induces short exactness of the actual
supplied total maps, retaining the inclusion and quotient maps themselves. -/
theorem totalMap_shortExact (b : MapData p' q' h' p'' q'' h'')
    (ex₀ : ∀ n, Function.Exact (a.f₀.f n) (b.f₀.f n))
    (ex₁ : ∀ n, Function.Exact (a.f₁.f n) (b.f₁.f n))
    (ex₂ : ∀ n, Function.Exact (a.f₂.f n) (b.f₂.f n))
    (inj₀ : ∀ n, Function.Injective (a.f₀.f n))
    (inj₁ : ∀ n, Function.Injective (a.f₁.f n))
    (inj₂ : ∀ n, Function.Injective (a.f₂.f n))
    (surj₀ : ∀ n, Function.Surjective (b.f₀.f n))
    (surj₁ : ∀ n, Function.Surjective (b.f₁.f n))
    (surj₂ : ∀ n, Function.Surjective (b.f₂.f n)) (n : ℤ) :
    Function.Injective (a.totalMap.f n) ∧
      Function.Exact (a.totalMap.f n) (b.totalMap.f n) ∧
      Function.Surjective (b.totalMap.f n) := by
  let inner := shortExact_prod (ex₂ (n+2)) (ex₁ (n+1))
    (inj₂ (n+2)) (inj₁ (n+1)) (surj₂ (n+2)) (surj₁ (n+1))
  let all := shortExact_prod inner.2.1 (ex₀ n) inner.1 (inj₀ n) inner.2.2 (surj₀ n)
  apply shortExact_transport (totalTermIso p q h n).toLinearEquiv.toEquiv
    (totalTermIso p' q' h' n).toLinearEquiv.toEquiv
    (totalTermIso p'' q'' h'' n).toLinearEquiv.toEquiv (by simp)
    (fun x => congrArg (fun f => f x) (a.totalMap_product n))
    (fun x => congrArg (fun f => f x) (b.totalMap_product n)) all.1 all.2.1 all.2.2
end MapData
end LittleFinitistic.RectificationTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SplitComponentExact ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
namespace ExternalTensor.Section4.SourceFiltration
universe u
variable {S : Type u} [Ring S]
variable {X Y Z : CochainComplex (ModuleCat.{u} S) ℤ}

/-- A specified degreewise splitting proves exactness for its original maps. -/
theorem component_shortExact (i : X ⟶ Y) (q : Y ⟶ Z)
    (r : Y ⟶ X) (s : Z ⟶ Y)
    (hi : i ≫ r = 𝟙 _) (hq : s ≫ q = 𝟙 _)
    (hz : i ≫ q = 0) (hs : r ≫ i + q ≫ s = 𝟙 _) (n : ℤ) :
    Function.Injective (i.f n) ∧ Function.Exact (i.f n) (q.f n) ∧
      Function.Surjective (q.f n) := by
  have hi' (x : X.X n) : r.f n (i.f n x) = x :=
    congrArg (fun a : X ⟶ X => a.f n x) hi
  have hq' (z : Z.X n) : q.f n (s.f n z) = z :=
    congrArg (fun a : Z ⟶ Z => a.f n z) hq
  have hz' (x : X.X n) : q.f n (i.f n x) = 0 :=
    congrArg (fun a : X ⟶ Z => a.f n x) hz
  have hs' (y : Y.X n) : i.f n (r.f n y) + s.f n (q.f n y) = y :=
    congrArg (fun a : Y ⟶ Y => a.f n y) hs
  refine ⟨?_, ?_, ?_⟩
  · intro x y he
    simpa only [hi'] using congrArg (r.f n) he
  · intro y
    constructor
    · intro hy
      exact ⟨r.f n y, by simpa [hy] using hs' y⟩
    · rintro ⟨x, rfl⟩
      exact hz' x
  · intro z
    exact ⟨s.f n z, hq' z⟩

variable (X Y : CochainComplex (ModuleCat.{u} S) ℤ)
theorem inr_fst_shortExact (n : ℤ) :
    Function.Injective ((biprod.inr : Y ⟶ X ⊞ Y).f n) ∧
    Function.Exact ((biprod.inr : Y ⟶ X ⊞ Y).f n)
      ((biprod.fst : X ⊞ Y ⟶ X).f n) ∧
    Function.Surjective ((biprod.fst : X ⊞ Y ⟶ X).f n) := by
  apply component_shortExact _ _ biprod.snd biprod.inl (by simp) (by simp) (by simp)
  simp [add_comm]

theorem zero_id_shortExact (Z : CochainComplex (ModuleCat.{u} S) ℤ)
    (hZ : ∀ n, Subsingleton (Z.X n)) (n : ℤ) :
    Function.Injective ((0 : Z ⟶ X).f n) ∧
    Function.Exact ((0 : Z ⟶ X).f n) ((𝟙 X : X ⟶ X).f n) ∧
      Function.Surjective ((𝟙 X : X ⟶ X).f n) := by
  let := hZ n
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_, fun x => ⟨x, rfl⟩⟩
  intro x
  constructor
  · intro hx
    exact ⟨0, hx.symm⟩
  · rintro ⟨z, rfl⟩
    rfl
end ExternalTensor.Section4.SourceFiltration

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.SourceFiltrationExact ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open LittleFinitistic.RectificationTotal
noncomputable section
namespace ExternalTensor.Section4.SourceFiltration
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
public instance zeroTermSubsingleton (n : ℤ) : Subsingleton ((Z (k := k) (B := B)).X n) := by
  change Subsingleton PUnit
  infer_instance

variable (t : AssemblyData (C := BiComplex k B) (A := A) (J := J) (R := R))
variable (h : Homotopy (t.q ≫ t.p) 0)
variable (hh : ∀ i j, h.hom i j ≫ (biprod.fst : t.L₀ ⟶ t.V₀).f j = 0)

theorem source0_component0 (n : ℤ) :
    Function.Injective ((include1 t h).f₀.f n) ∧
    Function.Exact ((include1 t h).f₀.f n) ((quotient0 t h hh).f₀.f n) ∧
    Function.Surjective ((quotient0 t h hh).f₀.f n) :=
  inr_fst_shortExact t.V₀ (t.V₁ ⊞ t.V₂) n

theorem source0_component1 (n : ℤ) :
    Function.Injective ((include1 t h).f₁.f n) ∧
    Function.Exact ((include1 t h).f₁.f n) ((quotient0 t h hh).f₁.f n) ∧
    Function.Surjective ((quotient0 t h hh).f₁.f n) :=
  inr_fst_shortExact (⨁ t.U) (⨁ t.V) n

theorem source0_component2 (n : ℤ) :
    Function.Injective ((include1 t h).f₂.f n) ∧
    Function.Exact ((include1 t h).f₂.f n) ((quotient0 t h hh).f₂.f n) ∧
    Function.Surjective ((quotient0 t h hh).f₂.f n) :=
  zero_id_shortExact t.L₂ Z (fun _ => inferInstance) n

/-- The actual F>=1 inclusion and source-zero quotient are termwise short exact. -/
theorem source0_shortExact (n : ℤ) :
    Function.Injective ((include1 t h).totalMap.f n) ∧
    Function.Exact ((include1 t h).totalMap.f n) ((quotient0 t h hh).totalMap.f n) ∧
    Function.Surjective ((quotient0 t h hh).totalMap.f n) := by
  exact (include1 t h).totalMap_shortExact (quotient0 t h hh)
    (fun n => (source0_component0 t h hh n).2.1)
    (fun n => (source0_component1 t h hh n).2.1)
    (fun n => (source0_component2 t h hh n).2.1)
    (fun n => (source0_component0 t h hh n).1)
    (fun n => (source0_component1 t h hh n).1)
    (fun n => (source0_component2 t h hh n).1)
    (fun n => (source0_component0 t h hh n).2.2)
    (fun n => (source0_component1 t h hh n).2.2)
    (fun n => (source0_component2 t h hh n).2.2) n

omit [Fintype R] in
theorem source1_component0 (n : ℤ) :
    Function.Injective ((include2 t).f₀.f n) ∧
    Function.Exact ((include2 t).f₀.f n) ((quotient1 t).f₀.f n) ∧
    Function.Surjective ((quotient1 t).f₀.f n) :=
  inr_fst_shortExact t.V₁ t.V₂ n

omit [Fintype R] in
theorem source1_component1 (n : ℤ) :
    Function.Injective ((include2 t).f₁.f n) ∧
    Function.Exact ((include2 t).f₁.f n) ((quotient1 t).f₁.f n) ∧
    Function.Surjective ((quotient1 t).f₁.f n) :=
  zero_id_shortExact (⨁ t.V) Z (fun _ => inferInstance) n

omit [Fintype R] in
theorem source1_component2 (n : ℤ) :
    Function.Injective ((include2 t).f₂.f n) ∧
    Function.Exact ((include2 t).f₂.f n) ((quotient1 t).f₂.f n) ∧
    Function.Surjective ((quotient1 t).f₂.f n) := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_, fun x => ⟨x, rfl⟩⟩
  intro x
  exact ⟨fun _ => ⟨x, rfl⟩, fun _ => Subsingleton.elim _ _⟩

omit [Fintype R] in
/-- The actual F>=2 inclusion and source-one quotient are termwise short exact. -/
theorem source1_shortExact (n : ℤ) :
    Function.Injective ((include2 t).totalMap.f n) ∧
    Function.Exact ((include2 t).totalMap.f n) ((quotient1 t).totalMap.f n) ∧
    Function.Surjective ((quotient1 t).totalMap.f n) := by
  exact (include2 t).totalMap_shortExact (quotient1 t)
    (fun n => (source1_component0 t n).2.1)
    (fun n => (source1_component1 t n).2.1)
    (fun n => (source1_component2 t n).2.1)
    (fun n => (source1_component0 t n).1)
    (fun n => (source1_component1 t n).1)
    (fun n => (source1_component2 t n).1)
    (fun n => (source1_component0 t n).2.2)
    (fun n => (source1_component1 t n).2.2)
    (fun n => (source1_component2 t n).2.2) n

variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)

/-- No short-exactness or filtration assumption: all component properties are
proved from the actual induced Section 4 sources. -/
theorem induced_source0_shortExact (n : ℤ) :
    Function.Injective ((inducedInclude1 s D₀ D₁ D₂ f g H).totalMap.f n) ∧
    Function.Exact ((inducedInclude1 s D₀ D₁ D₂ f g H).totalMap.f n)
      ((inducedQuotient0 s D₀ D₁ D₂ f g H).totalMap.f n) ∧
    Function.Surjective ((inducedQuotient0 s D₀ D₁ D₂ f g H).totalMap.f n) :=
  source0_shortExact _ _ _ n
end ExternalTensor.Section4.SourceFiltration

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.SourceFiltrationReal ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open LittleFinitistic.RectificationTotal
noncomputable section
namespace ExternalTensor.Section4.SourceFiltration
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (t : AssemblyData (C := BiComplex k B) (A := A) (J := J) (R := R))

@[simp]
theorem inr_prod {S : Type u} [Ring S] (X Y : ModuleCat.{u} S) :
    (biprod.inr : Y ⟶ X ⊞ Y) ≫ (ModuleCat.biprodIsoProd X Y).hom =
      ModuleCat.ofHom (LinearMap.inr S X Y) := by
  apply (cancel_mono (ModuleCat.biprodIsoProd X Y).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply biprod.hom_ext
  · simp only [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst, biprod.inr_fst]
    rfl
  · simp only [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd, biprod.inr_snd]
    rfl

omit [Fintype R] in
/-- The canonical zero-column inclusion has exactly its original term coordinate. -/
theorem inclusion_product (n : ℤ) :
    (inclusion (p2 t) 0 (h2 t)).f n ≫ (totalTermIso (p2 t) 0 (h2 t) n).hom =
      ModuleCat.ofHom (LinearMap.inr (Enveloping k B)
        (Z.X (n+2) × Z.X (n+1)) (t.V₂.X n)) := by
  dsimp only [totalTermIso, termIso, LittleFinitistic.RectificationTotal.inclusion]
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    biprod.mapIso_hom, Iso.refl_hom, biprod.mapIso_hom, Iso.refl_hom]
  erw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    cone_inr_termIso, biprod.inr_map, Category.id_comp, biprod.inr_map, Category.id_comp]
  exact inr_prod _ _

omit [Fintype R] in
/-- Removing the two zero columns preserves the actual V2 inclusion. -/
theorem inclusion2_bijective (n : ℤ) :
    Function.Bijective ((inclusion (p2 t) 0 (h2 t)).f n) := by
  let e := (totalTermIso (p2 t) 0 (h2 t) n).toLinearEquiv
  have he (x : t.V₂.X n) : e ((inclusion (p2 t) 0 (h2 t)).f n x) = ((0,0),x) :=
    congrArg (fun a => a x) (inclusion_product t n)
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have := congrArg e hxy
    simpa only [he] using congrArg Prod.snd this
  · intro y
    refine ⟨(e y).2, e.injective ?_⟩
    rw [he]
    exact Prod.ext (Subsingleton.elim _ _) rfl

public instance inclusion2_isIso : IsIso (inclusion (p2 t) 0 (h2 t)) := by
  have (n : ℤ) : IsIso ((inclusion (p2 t) 0 (h2 t)).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (inclusion2_bijective t n)
  exact HomologicalComplex.Hom.isIso_of_components _

public def v2Iso : t.V₂ ≅ total (p2 t) 0 (h2 t) := asIso (inclusion (p2 t) 0 (h2 t))

/-- F>=2 really is V2, embedded by its original vertex summand inclusion. -/
public def v2Inclusion : t.V₂ ⟶ total (p1 t) 0 (h1 t) :=
  biprod.inr ≫ inclusion (p1 t) 0 (h1 t)

omit [Fintype R] in
theorem v2Inclusion_eq : v2Inclusion t = (v2Iso t).hom ≫ (include2 t).totalMap := by
  symm
  exact (include2 t).inclusion_totalMap

omit [Fintype R] in
/-- The source-one sequence with V2 itself as its first term. -/
theorem v2_shortExact (n : ℤ) :
    Function.Injective ((v2Inclusion t).f n) ∧
    Function.Exact ((v2Inclusion t).f n) ((quotient1 t).totalMap.f n) ∧
    Function.Surjective ((quotient1 t).totalMap.f n) := by
  have E := source1_shortExact t n
  have I := inclusion2_bijective t n
  rw [v2Inclusion_eq]
  refine ⟨E.1.comp I.1, ?_, E.2.2⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (E.2.1 y).mp hy
    obtain ⟨z, rfl⟩ := I.2 x
    exact ⟨z, hx⟩
  · rintro ⟨x, rfl⟩
    exact E.2.1.apply_apply_eq_zero _

variable (h : Homotopy (t.q ≫ t.p) 0)
/-- The composite filtration inclusion is the original V2-to-total map. -/
theorem v2_nested : v2Inclusion t ≫ (include1 t h).totalMap =
    t.in₂ ≫ inclusion t.p t.q h := by
  dsimp only [v2Inclusion]
  rw [Category.assoc, (include1 t h).inclusion_totalMap]
  rfl
end ExternalTensor.Section4.SourceFiltration

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.SourceFiltrationCone ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open LittleFinitistic.RectificationTotal
noncomputable section
namespace ExternalTensor.Section4.SourceFiltration
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- An isomorphism of the two input columns gives an isomorphism of actual cones. -/
public def coneIso {X Y X' Y' : BiComplex k B} (p : X ⟶ Y) (p' : X' ⟶ Y')
    (a : X ≅ X') (b : Y ≅ Y') (w : a.hom ≫ p' = p ≫ b.hom) :
    mappingCone p ≅ mappingCone p' where
  hom := coneMap p p' a.hom b.hom w
  inv := coneMap p' p a.inv b.inv (by
    apply (cancel_epi a.hom).1
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rw [w, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by rw [← coneMap_comp]; simp
  inv_hom_id := by rw [← coneMap_comp]; simp

variable (X : BiComplex k B)

theorem zeroCone_inclusion_product (n : ℤ) :
    (mappingCone.inr (0 : Z ⟶ X)).f n ≫
      ((homotopyCofiber.XIsoBiprod (0 : Z ⟶ X) n (n+1) rfl) ≪≫
        ModuleCat.biprodIsoProd _ _).hom =
      ModuleCat.ofHom (LinearMap.inr (Enveloping k B) (Z.X (n+1)) (X.X n)) := by
  erw [Iso.trans_hom, ← Category.assoc, cone_inr_termIso]
  exact inr_prod _ _

theorem zeroCone_inclusion_bijective (n : ℤ) :
    Function.Bijective ((mappingCone.inr (0 : Z ⟶ X)).f n) := by
  let e := ((homotopyCofiber.XIsoBiprod (0 : Z ⟶ X) n (n+1) rfl) ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv
  have he (x : X.X n) : e ((mappingCone.inr (0 : Z ⟶ X)).f n x) = (0,x) :=
    congrArg (fun a => a x) (zeroCone_inclusion_product X n)
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have := congrArg e hxy
    simpa only [he] using congrArg Prod.snd this
  · intro y
    refine ⟨(e y).2, e.injective ?_⟩
    rw [he]
    exact Prod.ext (Subsingleton.elim _ _) rfl

public instance zeroCone_inclusion_isIso : IsIso (mappingCone.inr (0 : Z ⟶ X)) := by
  have (n : ℤ) : IsIso ((mappingCone.inr (0 : Z ⟶ X)).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (zeroCone_inclusion_bijective X n)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The ordinary two-column total identifies with the three-column API having
zero relation column; its zero-column inclusion is unchanged. -/
public def twoColumnIso {Y : BiComplex k B} (p : X ⟶ Y)
    (h : Homotopy ((0 : Z ⟶ X) ≫ p) 0) : mappingCone p ≅ total p 0 h :=
  coneIso p (rectifyingMap p 0 h) (asIso (mappingCone.inr (0 : Z ⟶ X)))
    (Iso.refl _) (by simp [rectifyingMap])

theorem twoColumnIso_inclusion {Y : BiComplex k B} (p : X ⟶ Y)
    (h : Homotopy ((0 : Z ⟶ X) ≫ p) 0) :
    mappingCone.inr p ≫ (twoColumnIso X p h).hom = inclusion p 0 h := by
  apply HomologicalComplex.hom_ext
  intro n
  change (mappingCone.inr p).f n ≫
    (coneMap p (rectifyingMap p 0 h) (mappingCone.inr (0 : Z ⟶ X)) (𝟙 Y) _).f n =
      (mappingCone.inr (rectifyingMap p 0 h)).f n
  erw [coneMap_inr, id_f, Category.id_comp]

variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (t : AssemblyData (C := BiComplex k B) (A := A) (J := J) (R := R))

public def f1ConeIso : mappingCone (p1 t) ≅ total (p1 t) 0 (h1 t) :=
  twoColumnIso _ _ _
public def grade1ConeIso : mappingCone (pGrade1 t) ≅ total (pGrade1 t) 0 (hGrade1 t) :=
  twoColumnIso _ _ _
end ExternalTensor.Section4.SourceFiltration

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.FiltrationExactness ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open LittleFinitistic.RectificationTotal
open scoped TensorProduct ModuleCat.Algebra
noncomputable section
namespace ExternalTensor.Section4.SourceFiltration.Exactness
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)

public abbrev data := inducedData s D₀ D₁ D₂ f g
public abbrev P := total (p s D₀ D₁ D₂ f g) (q s D₀ D₁ D₂ f g)
  (nullHomotopy s D₀ D₁ D₂ f g H)
public abbrev F1 := total (p1 (data s D₀ D₁ D₂ f g)) 0 (h1 (data s D₀ D₁ D₂ f g))
public abbrev G0 := total (p0 (data s D₀ D₁ D₂ f g)) (q0 (data s D₀ D₁ D₂ f g))
  (h0 (data s D₀ D₁ D₂ f g))
public abbrev G1 := total (pGrade1 (data s D₀ D₁ D₂ f g)) 0
  (hGrade1 (data s D₀ D₁ D₂ f g))

public abbrev i1 : F1 s D₀ D₁ D₂ f g ⟶ P s D₀ D₁ D₂ f g H :=
  (inducedInclude1 s D₀ D₁ D₂ f g H).totalMap
public abbrev pi0 : P s D₀ D₁ D₂ f g H ⟶ G0 s D₀ D₁ D₂ f g :=
  (inducedQuotient0 s D₀ D₁ D₂ f g H).totalMap
public abbrev i2 : (columnComplex k B s.e₂).obj D₂ ⟶ F1 s D₀ D₁ D₂ f g :=
  v2Inclusion (data s D₀ D₁ D₂ f g)
public abbrev pi1 : F1 s D₀ D₁ D₂ f g ⟶ G1 s D₀ D₁ D₂ f g :=
  (quotient1 (data s D₀ D₁ D₂ f g)).totalMap

/-- Section 4's actual two nontrivial source-filtration steps. No decomposition,
exactness, extra coherence, vertex equivalence, or main theorem is an input. -/
theorem exact_source_filtration (n : ℤ) :
    (Function.Injective ((i1 s D₀ D₁ D₂ f g H).f n) ∧
     Function.Exact ((i1 s D₀ D₁ D₂ f g H).f n) ((pi0 s D₀ D₁ D₂ f g H).f n) ∧
     Function.Surjective ((pi0 s D₀ D₁ D₂ f g H).f n)) ∧
    (Function.Injective ((i2 s D₀ D₁ D₂ f g).f n) ∧
     Function.Exact ((i2 s D₀ D₁ D₂ f g).f n) ((pi1 s D₀ D₁ D₂ f g).f n) ∧
     Function.Surjective ((pi1 s D₀ D₁ D₂ f g).f n)) ∧
    i2 s D₀ D₁ D₂ f g ≫ i1 s D₀ D₁ D₂ f g H =
      (data s D₀ D₁ D₂ f g).in₂ ≫
        inclusion (p s D₀ D₁ D₂ f g) (q s D₀ D₁ D₂ f g)
          (nullHomotopy s D₀ D₁ D₂ f g H) :=
  ⟨induced_source0_shortExact s D₀ D₁ D₂ f g H n,
   v2_shortExact (data s D₀ D₁ D₂ f g) n,
   v2_nested (data s D₀ D₁ D₂ f g) (nullHomotopy s D₀ D₁ D₂ f g H)⟩

theorem categorical_source0 (n : ℤ) :
    let E := (exact_source_filtration s D₀ D₁ D₂ f g H n).1
    (ModuleCat.shortComplexOfCompEqZero ((i1 s D₀ D₁ D₂ f g H).f n).hom
      ((pi0 s D₀ D₁ D₂ f g H).f n).hom E.2.1.linearMap_comp_eq_zero).ShortExact := by
  let E := (exact_source_filtration s D₀ D₁ D₂ f g H n).1
  exact ModuleCat.shortComplex_shortExact _ E.2.1 E.1 E.2.2

omit [Fintype R] in
theorem categorical_source1 (n : ℤ) :
    let E := v2_shortExact (data s D₀ D₁ D₂ f g) n
    (ModuleCat.shortComplexOfCompEqZero ((i2 s D₀ D₁ D₂ f g).f n).hom
      ((pi1 s D₀ D₁ D₂ f g).f n).hom E.2.1.linearMap_comp_eq_zero).ShortExact := by
  let E := v2_shortExact (data s D₀ D₁ D₂ f g) n
  exact ModuleCat.shortComplex_shortExact _ E.2.1 E.1 E.2.2
end ExternalTensor.Section4.SourceFiltration.Exactness

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.SourceFiltrationComplex ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.ModuleComplexExact
universe u
variable {S : Type u} [Ring S]
variable {X Y Z : CochainComplex (ModuleCat.{u} S) ℤ} (f : X ⟶ Y) (g : Y ⟶ Z)

theorem comp_zero (h : ∀ n, Function.Exact (f.f n) (g.f n)) : f ≫ g = 0 := by
  ext n x
  exact (h n).apply_apply_eq_zero x

public def sequence (h : ∀ n, Function.Exact (f.f n) (g.f n)) :
    ShortComplex (CochainComplex (ModuleCat.{u} S) ℤ) := .mk f g (comp_zero f g h)

theorem shortExact (h : ∀ n, Function.Injective (f.f n) ∧
    Function.Exact (f.f n) (g.f n) ∧ Function.Surjective (g.f n)) :
    (sequence f g (fun n => (h n).2.1)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ModuleCat.shortComplex_shortExact _ (h n).2.1 (h n).1 (h n).2.2
end LittleFinitistic.ModuleComplexExact

namespace ExternalTensor.Section4.SourceFiltration.Complex
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)
open Exactness LittleFinitistic

public def source0 := ModuleComplexExact.sequence (i1 s D₀ D₁ D₂ f g H)
  (pi0 s D₀ D₁ D₂ f g H)
  (fun n => (exact_source_filtration s D₀ D₁ D₂ f g H n).1.2.1)

public def source1 := ModuleComplexExact.sequence (i2 s D₀ D₁ D₂ f g)
  (pi1 s D₀ D₁ D₂ f g)
  (fun n => (v2_shortExact (data s D₀ D₁ D₂ f g) n).2.1)

theorem source0_shortExact : (source0 s D₀ D₁ D₂ f g H).ShortExact :=
  ModuleComplexExact.shortExact _ _
    (fun n => (exact_source_filtration s D₀ D₁ D₂ f g H n).1)

omit [Fintype R] in
theorem source1_shortExact : (source1 s D₀ D₁ D₂ f g).ShortExact :=
  ModuleComplexExact.shortExact _ _ (v2_shortExact (data s D₀ D₁ D₂ f g))

/-- Every original source filtration remains short exact after taking a left vertex. -/
theorem vertex_shortExact (e : B) (he : e*e=e)
    (S : ShortComplex (BiComplex k B)) (hS : S.ShortExact) :
    (S.map ((BimoduleVertex.functor k B e).mapHomologicalComplex (.up ℤ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact BimoduleVertex.map_shortExact k B e he
    (S.map (HomologicalComplex.eval _ _ n))
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS n)
end ExternalTensor.Section4.SourceFiltration.Complex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.ConcreteAdjacentGraded ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.ConcreteAdjacentGraded
open ExternalTensor.Section4 QuadraticEncoding
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable (D : RightComplex (QuadraticEncoding.B P))

public def arrow01Sum : (⨁ fun _ : Fin (d+1) => (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁).obj D) ⟶
    (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₀).obj D :=
  biproduct.desc (fun a => path k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₀ ((ConcreteQuadraticDiagram.quadratic P)).e₁ (arrow01 P a) (((ConcreteQuadraticDiagram.quadratic P)).ha a) D)

public def arrow12Sum : (⨁ fun _ : Fin (d+1) => (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₂).obj D) ⟶
    (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁).obj D :=
  biproduct.desc (fun b => path k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁ ((ConcreteQuadraticDiagram.quadratic P)).e₂ (arrow12 P b) (((ConcreteQuadraticDiagram.quadratic P)).hb b) D)

theorem vertex1_arrow01_isIso :
    IsIso ((AdjacentArrowSum.vertexComplex (composition P) 1).map (arrow01Sum P D)) := by
  let F := AdjacentArrowSum.vertexComplex (composition P) 1
  have hdesc := AdjacentArrowSum.desc_isIso (composition P) D 1 0 d
    (CornerSpaces.corner10Equiv (composition P)) (arrow01 P) (((ConcreteQuadraticDiagram.quadratic P)).ha)
    (CornerArrowCoordinates.arrow01_coordinate P)
  let : IsIso (biproduct.desc (fun a => F.map
    (path k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₀ ((ConcreteQuadraticDiagram.quadratic P)).e₁ (arrow01 P a) (((ConcreteQuadraticDiagram.quadratic P)).ha a) D))) := hdesc
  change IsIso (F.map (biproduct.desc _))
  rw [← biproduct.mapBiproduct_hom_desc,isIso_comp_left_iff]
  exact hdesc

theorem vertex2_arrow12_isIso :
    IsIso ((AdjacentArrowSum.vertexComplex (composition P) 2).map (arrow12Sum P D)) := by
  let F := AdjacentArrowSum.vertexComplex (composition P) 2
  have hdesc := AdjacentArrowSum.desc_isIso (composition P) D 2 1 d
    (CornerSpaces.corner21Equiv (composition P)) (arrow12 P) (((ConcreteQuadraticDiagram.quadratic P)).hb)
    (CornerArrowCoordinates.arrow12_coordinate P)
  let : IsIso (biproduct.desc (fun b => F.map
    (path k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁ ((ConcreteQuadraticDiagram.quadratic P)).e₂ (arrow12 P b) (((ConcreteQuadraticDiagram.quadratic P)).hb b) D))) := hdesc
  change IsIso (F.map (biproduct.desc _))
  rw [← biproduct.mapBiproduct_hom_desc,isIso_comp_left_iff]
  exact hdesc

/-- The first adjacent graded cone is acyclic for the actual arrow map. -/
theorem vertex1_cone_acyclic :
    (CochainComplex.mappingCone
      ((AdjacentArrowSum.vertexComplex (composition P) 1).map (arrow01Sum P D))).Acyclic := by
  let := vertex1_arrow01_isIso P D
  exact RectificationAcyclic.cone_acyclic _

/-- The second adjacent graded cone is acyclic for the actual arrow map. -/
theorem vertex2_cone_acyclic :
    (CochainComplex.mappingCone
      ((AdjacentArrowSum.vertexComplex (composition P) 2).map (arrow12Sum P D))).Acyclic := by
  let := vertex2_arrow12_isIso P D
  exact RectificationAcyclic.cone_acyclic _
end LittleFinitistic.ConcreteAdjacentGraded

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.ZeroColumnTotal ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex
namespace LittleFinitistic.ZeroColumnTotal
variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D]

public def biprodInrIso {X Y : D} (hX : IsZero X) : Y ≅ X ⊞ Y where
  hom := biprod.inr
  inv := biprod.snd
  hom_inv_id := by simp
  inv_hom_id := by
    apply biprod.hom_ext
    · exact hX.eq_of_tgt _ _
    · simp

omit [HasBinaryBiproducts D] in
theorem complex_zero {X : CochainComplex D ℤ} (hX : ∀ i, IsZero (X.X i)) : IsZero X := by
  apply (IsZero.iff_id_eq_zero _).2
  apply HomologicalComplex.Hom.ext
  funext i
  exact (hX i).eq_of_src _ _

/-- If the cone source is zero, its original inclusion is an isomorphism. -/
theorem cone_inr_isIso {X Y : CochainComplex D ℤ} (f : X ⟶ Y) (hX : IsZero X) :
    IsIso (mappingCone.inr f) := by
  have hi : ∀ i, IsIso ((mappingCone.inr f).f i) := by
    intro i
    let e : (mappingCone f).X i ≅ X.X (i+1) ⊞ Y.X i :=
      homotopyCofiber.XIsoBiprod f i (i+1) (by simp)
    rw [← isIso_comp_right_iff ((mappingCone.inr f).f i) e.hom]
    have he : (mappingCone.inr f).f i ≫ e.hom = biprod.inr :=
      homotopyCofiber.inrX_XIsoBiprod_hom f (i+1) i (by simp)
    rw [he]
    exact (biprodInrIso ((HomologicalComplex.eval D (.up ℤ) (i+1)).map_isZero hX)).isIso_hom
  let := hi
  exact HomologicalComplex.Hom.isIso_of_components _

/-- A mapped cone whose two columns vanish is actually zero. -/
theorem mappedCone_zero {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    (F : C ⥤ D) [F.Additive]
    (hX : ∀ i, IsZero (F.obj (X.X i))) (hY : ∀ i, IsZero (F.obj (Y.X i))) :
    IsZero ((F.mapHomologicalComplex (.up ℤ)).obj (mappingCone f)) := by
  apply (mappingCone.mapHomologicalComplexIso f F).isZero_iff.mpr
  apply complex_zero
  intro i
  rw [mappingCone.isZero_X_iff]
  exact ⟨hX (i+1),hY i⟩

/-- Vanishing higher columns make the original zero-column inclusion an isomorphism. -/
theorem mapped_inclusion_isIso {L₀ L₁ L₂ : CochainComplex C ℤ}
    (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁) (h : Homotopy (q ≫ p) 0)
    (F : C ⥤ D) [F.Additive]
    (h₁ : ∀ i, IsZero (F.obj (L₁.X i))) (h₂ : ∀ i, IsZero (F.obj (L₂.X i))) :
    IsIso ((F.mapHomologicalComplex (.up ℤ)).map (RectificationTotal.inclusion p q h)) := by
  let t := RectificationTotal.rectifyingMap p q h
  change IsIso ((F.mapHomologicalComplex (.up ℤ)).map (mappingCone.inr t))
  rw [← isIso_comp_right_iff _ (mappingCone.mapHomologicalComplexIso t F).hom,
    mappingCone.map_inr]
  exact cone_inr_isIso _ (mappedCone_zero q F h₂ h₁)
end LittleFinitistic.ZeroColumnTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.ZeroLastColumn ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
namespace LittleFinitistic.ZeroLastColumn
open RectificationTotal
variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D]

public def coneIso {X Y X' Y' : CochainComplex D ℤ} (p : X ⟶ Y) (p' : X' ⟶ Y')
    (a : X ≅ X') (b : Y ≅ Y') (w : a.hom ≫ p' = p ≫ b.hom) :
    mappingCone p ≅ mappingCone p' where
  hom := coneMap p p' a.hom b.hom w
  inv := coneMap p' p a.inv b.inv (by
    apply (cancel_epi a.hom).1
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rw [w, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  hom_inv_id := by rw [← coneMap_comp]; simp
  inv_hom_id := by rw [← coneMap_comp]; simp

variable {L₀ L₁ L₂ : CochainComplex C ℤ}
variable (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁) (h : Homotopy (q ≫ p) 0)
variable (F : C ⥤ D) [F.Additive]

/-- Taking an additive image that kills the relation column leaves precisely the ordinary cone. -/
public def mappedTotalIso (h₂ : IsZero ((F.mapHomologicalComplex (.up ℤ)).obj L₂)) :
    (F.mapHomologicalComplex (.up ℤ)).obj (total p q h) ≅
      mappingCone ((F.mapHomologicalComplex (.up ℤ)).map p) := by
  let G := F.mapHomologicalComplex (.up ℤ)
  have hi : IsIso (G.map (mappingCone.inr q)) := by
    rw [← isIso_comp_right_iff _ (mappingCone.mapHomologicalComplexIso q F).hom,
      mappingCone.map_inr]
    exact ZeroColumnTotal.cone_inr_isIso _ h₂
  letI := hi
  refine mappingCone.mapHomologicalComplexIso (rectifyingMap p q h) F ≪≫
    (coneIso (G.map p) (G.map (rectifyingMap p q h))
      (asIso (G.map (mappingCone.inr q))) (Iso.refl _) ?_).symm
  simp only [asIso_hom,Iso.refl_hom,Category.comp_id,← Functor.map_comp]
  congr 1
  simp [rectifyingMap]
end LittleFinitistic.ZeroLastColumn

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.GradedVertexAcyclic ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
namespace LittleFinitistic.GradedVertexAcyclic

theorem acyclic_of_iso {C : Type*} [Category C] [Abelian C]
    {X Y : CochainComplex C ℤ} (e : X ≅ Y) (hY : Y.Acyclic) : X.Acyclic := by
  intro n
  rw [exactAt_iff_isZero_homology]
  exact ((homologyFunctor C (.up ℤ) n).mapIso e).isZero_iff.mpr (hY n).isZero_homology

open ExternalTensor.Section4 ExternalTensor.Section4.SourceFiltration
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)
variable (D₀ D₁ D₂ : RightComplex (QuadraticEncoding.B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))

/-- The actual source-one quotient is the adjacent-arrow cone after taking vertex two. -/
public def grade1VertexIso :
    (AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) 2).obj
      (Exactness.G1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g) ≅
    mappingCone ((AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) 2).map
      (ConcreteAdjacentGraded.arrow12Sum P D₁)) :=
  (AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) 2).mapIso
    (grade1ConeIso (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)).symm ≪≫
  mappingCone.mapHomologicalComplexIso (pGrade1 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g))
    (BimoduleVertex.functor k (QuadraticEncoding.B P) (ThreeVertexAlgebra.vertex (QuadraticEncoding.composition P) 2))

theorem grade1_vertex2_acyclic :
    ((AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) 2).obj
      (Exactness.G1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)).Acyclic :=
  acyclic_of_iso (grade1VertexIso P D₀ D₁ D₂ f g)
    (ConcreteAdjacentGraded.vertex2_cone_acyclic P D₁)

/-- The relation column of the actual source-zero quotient vanishes at vertex one. -/
theorem relationColumn_vertex1_zero :
    IsZero ((AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) 1).obj
      (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g).L₂) := by
  let F := AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) 1
  change IsZero (F.obj (⨁ fun _ : RelationBasisCoefficients.RelationIndex P =>
    (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₂).obj D₀))
  apply (F.mapBiproduct _).isZero_iff.mpr
  exact sum_isZero _ (fun _ =>
    VertexColumnComplex.reverse_isZero (QuadraticEncoding.composition P) 1 2 (by decide) D₀)

/-- The actual source-zero quotient at vertex one is the first adjacent-arrow cone. -/
public def grade0Vertex1Iso :
    (AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) 1).obj
      (Exactness.G0 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g) ≅
    mappingCone ((AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) 1).map
      (ConcreteAdjacentGraded.arrow01Sum P D₀)) :=
  ZeroLastColumn.mappedTotalIso (p0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g))
    (q0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) (h0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g))
    (BimoduleVertex.functor k (QuadraticEncoding.B P) (ThreeVertexAlgebra.vertex (QuadraticEncoding.composition P) 1))
    (relationColumn_vertex1_zero P D₀ D₁ D₂ f g)

theorem grade0_vertex1_acyclic :
    ((AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) 1).obj
      (Exactness.G0 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)).Acyclic :=
  acyclic_of_iso (grade0Vertex1Iso P D₀ D₁ D₂ f g)
    (ConcreteAdjacentGraded.vertex1_cone_acyclic P D₀)
end LittleFinitistic.GradedVertexAcyclic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.ThirdVertexFiltration ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.ThirdVertexFiltration
open ExternalTensor.Section4 ExternalTensor.Section4.SourceFiltration
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)
variable (D₀ D₁ D₂ : RightComplex (QuadraticEncoding.B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))
public abbrev vertexComplex := AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) 2

/-- The original deepest source-filtration inclusion is a quasi-isomorphism at vertex two. -/
theorem inclusion_quasiIso :
    QuasiIso ((vertexComplex P).map (Exactness.i2 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) := by
  let S := Complex.source1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g
  exact RectificationAcyclic.quasiIso_of_acyclic_quotient (S.map (vertexComplex P))
    (Complex.vertex_shortExact (((ConcreteQuadraticDiagram.quadratic P)).e₂)
      ((ThreeVertexAlgebra.directedSystem (QuadraticEncoding.composition P)).idem 2) S
      (Complex.source1_shortExact (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g))
    (GradedVertexAcyclic.grade1_vertex2_acyclic P D₀ D₁ D₂ f g)
end LittleFinitistic.ThirdVertexFiltration

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.RelationVertexCoordinates ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.RelationVertexCoordinates
open QuadraticEncoding RelationBasisCoefficients ExternalTensor.Section4
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable (D : RightComplex (QuadraticEncoding.B P))
public abbrev vertex := AdjacentArrowSum.vertexComplex (composition P) 2
public abbrev tensor := TensorComplex.tensorFunctor (k := k) D

public def zeroIso := CornerPathTransport.coordinateIso (composition P) D 2 0
  (CornerSpaces.corner20Equiv (composition P))
public def oneIso := CornerPathTransport.coordinateIso (composition P) D 2 1
  (CornerSpaces.corner21Equiv (composition P))
public def twoIso := CornerPathTransport.coordinateIso (composition P) D 2 2
  (CornerSpaces.diagonalEquiv (composition P) 2)

public def quotientEntry (a : Fin (d+1)) :=
  biproduct.ι (PathBasisIso.family k d) a ≫ RelationMatrixSequence.quotient P

public def relationEntry (r : RelationIndex P) (a : Fin (d+1)) :=
  biproduct.ι (FiniteBasisIso.family (k := k) : RelationIndex P → _) r ≫
    RelationMatrixSequence.inclusion P ≫ biproduct.π (PathBasisIso.family k d) a

theorem relationEntry_eq (r : RelationIndex P) (a : Fin (d+1)) :
    relationEntry P r a = ∑ b, basisCoefficient P r a b • TensorArrowSum.insertion k d b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change (biproduct.ι _ r ≫ RelationMatrixSequence.inclusion P ≫ biproduct.π _ a).hom c = _
  rw [RelationMatrixSequence.inclusion_coordinate]
  simp only [Finset.smul_sum,ModuleCat.hom_sum,ModuleCat.hom_smul,
    LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro b hb
  rw [TensorArrowSum.insertion_apply]
  simp only [smul_smul,mul_comm]

/-- The source-zero p entry becomes the actual length-two path quotient. -/
theorem p_square (a : Fin (d+1)) :
    (oneIso P D).hom ≫ (tensor P D).map (quotientEntry P a) =
      (vertex P).map (path k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₀ ((ConcreteQuadraticDiagram.quadratic P)).e₁ (arrow01 P a) (((ConcreteQuadraticDiagram.quadratic P)).ha a) D) ≫
        (zeroIso P D).hom := by
  apply CornerPathTransport.path_square
  intro x
  change (CornerSpaces.corner20Equiv (composition P))
    (CornerColumnPaths.cornerMap (composition P) 2 0 1 (arrow01 P a) (((ConcreteQuadraticDiagram.quadratic P)).ha a) x) =
    (quotientEntry P a).hom ((CornerSpaces.corner21Equiv (composition P)) x)
  rw [show (quotientEntry P a).hom ((CornerSpaces.corner21Equiv (composition P)) x) =
    (relationSpace P).mkQ (((CornerSpaces.corner21Equiv (composition P)) x) ⊗ₜ[k] basis a)
      from RelationMatrixSequence.quotient_injection P a _]
  simpa only [LinearEquiv.symm_apply_apply] using
    CornerArrowCoordinates.lengthTwo_coordinate P a ((CornerSpaces.corner21Equiv (composition P)) x)

/-- The source-zero q entry uses the original coefficients and actual b-arrow maps. -/
theorem q_square (r : RelationIndex P) (a : Fin (d+1)) :
    (twoIso P D).hom ≫ (tensor P D).map (relationEntry P r a) =
      (vertex P).map (∑ b, basisCoefficient P r a b •
        path k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁ ((ConcreteQuadraticDiagram.quadratic P)).e₂ (arrow12 P b) (((ConcreteQuadraticDiagram.quadratic P)).hb b) D) ≫ (oneIso P D).hom := by
  have hb (b : Fin (d+1)) :
      (twoIso P D).hom ≫ (tensor P D).map (TensorArrowSum.insertion k d b) =
      (vertex P).map (path k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁ ((ConcreteQuadraticDiagram.quadratic P)).e₂ (arrow12 P b) (((ConcreteQuadraticDiagram.quadratic P)).hb b) D) ≫
        (oneIso P D).hom := by
    refine CornerPathTransport.path_square (composition P) D 2 1 2
      (CornerSpaces.diagonalEquiv (composition P) 2) (CornerSpaces.corner21Equiv (composition P))
      (arrow12 P b) (((ConcreteQuadraticDiagram.quadratic P)).hb b) (TensorArrowSum.insertion k d b).hom ?_
    intro x
    change (CornerSpaces.corner21Equiv (composition P))
      (CornerColumnPaths.cornerMap (composition P) 2 1 2 (arrow12 P b) (((ConcreteQuadraticDiagram.quadratic P)).hb b) x) =
        (TensorArrowSum.insertion k d b).hom ((CornerSpaces.diagonalEquiv (composition P) 2) x)
    rw [TensorArrowSum.insertion_apply]
    simpa only [LinearEquiv.symm_apply_apply] using
      CornerArrowCoordinates.arrow12_coordinate P b ((CornerSpaces.diagonalEquiv (composition P) 2) x)
  rw [relationEntry_eq]
  simp only [Functor.map_sum,Functor.map_smul,Preadditive.comp_sum,Linear.comp_smul]
  refine (Finset.sum_congr rfl
    (fun b _ => congrArg (basisCoefficient P r a b • ·) (hb b))).trans ?_
  refine (Finset.sum_congr rfl (fun b _ =>
    (Linear.smul_comp _ _ _ (basisCoefficient P r a b)
      ((vertex P).map (path k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁ ((ConcreteQuadraticDiagram.quadratic P)).e₂ (arrow12 P b) (((ConcreteQuadraticDiagram.quadratic P)).hb b) D))
      (oneIso P D).hom).symm)).trans ?_
  exact (Preadditive.sum_comp Finset.univ
      (fun b => basisCoefficient P r a b •
        (vertex P).map (path k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁ ((ConcreteQuadraticDiagram.quadratic P)).e₂ (arrow12 P b) (((ConcreteQuadraticDiagram.quadratic P)).hb b) D))
      (oneIso P D).hom).symm
end LittleFinitistic.RelationVertexCoordinates

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.FiniteSumTransport ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.FiniteSumTransport
variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable (F : C ⥤ E) (G : D ⥤ E) [F.Additive] [G.Additive]
variable {I : Type} [Finite I] (X : I → C) (Y : I → D)
variable (α : ∀ i, F.obj (X i) ≅ G.obj (Y i))

public def iso : F.obj (⨁ X) ≅ G.obj (⨁ Y) :=
  F.mapBiproduct X ≪≫ biproduct.mapIso α ≪≫ (G.mapBiproduct Y).symm

@[simp]
theorem injection (i : I) :
    F.map (biproduct.ι X i) ≫ (iso F G X Y α).hom =
      (α i).hom ≫ G.map (biproduct.ι Y i) := by
  have hi : F.map (biproduct.ι X i) ≫ (F.mapBiproduct X).hom =
      biproduct.ι (fun j => F.obj (X j)) i := by
    apply (cancel_mono (F.mapBiproduct X).inv).1
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
    simp only [Functor.mapBiproduct_inv,biproduct.ι_desc]
  simp only [iso,Iso.trans_hom,Iso.symm_hom,← Category.assoc,hi]
  simp [biproduct.mapIso_hom]
  erw [Category.assoc, biproduct.ι_desc]
  rfl

/-- Coordinate isomorphisms commute with the supplied map from a finite sum. -/
theorem desc_square {U : C} {V : D} (β : F.obj U ≅ G.obj V)
    (f : ∀ i, X i ⟶ U) (g : ∀ i, Y i ⟶ V)
    (h : ∀ i, (α i).hom ≫ G.map (g i) = F.map (f i) ≫ β.hom) :
    (iso F G X Y α).hom ≫ G.map (biproduct.desc g) =
      F.map (biproduct.desc f) ≫ β.hom := by
  apply (cancel_epi (F.mapBiproduct X).inv).1
  apply biproduct.hom_ext'
  intro i
  simp only [Functor.mapBiproduct_inv,biproduct.ι_desc_assoc]
  rw [← Category.assoc,injection,Category.assoc,← Functor.map_comp,
    biproduct.ι_desc,h]
  rw [← Category.assoc,← Functor.map_comp,biproduct.ι_desc]

@[simp]
theorem projection (i : I) :
    (iso F G X Y α).hom ≫ G.map (biproduct.π Y i) =
      F.map (biproduct.π X i) ≫ (α i).hom := by
  apply (cancel_epi (F.mapBiproduct X).inv).1
  apply biproduct.hom_ext'
  intro j
  simp only [Functor.mapBiproduct_inv,biproduct.ι_desc_assoc]
  rw [← Category.assoc,injection,Category.assoc,← Functor.map_comp,
    ← Category.assoc (F.map (biproduct.ι X j)),← Functor.map_comp]
  classical
  by_cases hji : j=i
  · subst j; simp
  · simp [hji]

/-- Entrywise coordinate squares identify the entire supplied finite matrix map. -/
theorem matrix_square {J : Type} [Finite J] (X' : J → C) (Y' : J → D)
    (β : ∀ j, F.obj (X' j) ≅ G.obj (Y' j))
    (f : (⨁ X) ⟶ (⨁ X')) (g : (⨁ Y) ⟶ (⨁ Y'))
    (h : ∀ i j, (α i).hom ≫ G.map (biproduct.ι Y i ≫ g ≫ biproduct.π Y' j) =
      F.map (biproduct.ι X i ≫ f ≫ biproduct.π X' j) ≫ (β j).hom) :
    (iso F G X Y α).hom ≫ G.map g = F.map f ≫ (iso F G X' Y' β).hom := by
  apply (cancel_epi (F.mapBiproduct X).inv).1
  apply biproduct.hom_ext'
  intro i
  simp only [Functor.mapBiproduct_inv,biproduct.ι_desc_assoc]
  apply (cancel_mono (G.mapBiproduct Y').hom).1
  apply biproduct.hom_ext
  intro j
  have hp : (G.mapBiproduct Y').hom ≫ biproduct.π (G.obj ∘ Y') j =
      G.map (biproduct.π Y' j) := by
    change (biproduct.lift (fun j => G.map (biproduct.π Y' j))) ≫
      biproduct.π (fun j => G.obj (Y' j)) j = _
    exact biproduct.lift_π _ j
  simp only [Category.assoc,hp]
  rw [← Category.assoc (F.map (biproduct.ι X i)) (iso F G X Y α).hom, injection, projection]
  simpa only [Functor.map_comp,Category.assoc] using h i j
end LittleFinitistic.FiniteSumTransport

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Encoding.RelationVertexSequence ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.RelationVertexSequence
open QuadraticEncoding RelationBasisCoefficients ExternalTensor.Section4
open ExternalTensor.Section4.SourceFiltration RelationVertexCoordinates
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable (D₀ D₁ D₂ : RightComplex (QuadraticEncoding.B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))
local instance : HasFiniteBiproducts (RightComplex (QuadraticEncoding.B P)) := HasFiniteBiproducts.of_hasFiniteProducts
local instance : HasFiniteBiproducts (BiComplex k (QuadraticEncoding.B P)) := HasFiniteBiproducts.of_hasFiniteProducts

public abbrev arrowFamily : Fin (d+1) → BiComplex k (QuadraticEncoding.B P) := fun _ => (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁).obj D₀
public abbrev relationFamily : RelationIndex P → BiComplex k (QuadraticEncoding.B P) := fun _ => (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₂).obj D₀

public def oneSumIso := FiniteSumTransport.iso (vertex P) (tensor P D₀)
  (arrowFamily P D₀) (PathBasisIso.family k d) (fun _ => oneIso P D₀)
public def twoSumIso := FiniteSumTransport.iso (vertex P) (tensor P D₀)
  (relationFamily P D₀) (FiniteBasisIso.family (k := k) : RelationIndex P → _) (fun _ => twoIso P D₀)

theorem p_square : (oneSumIso P D₀).hom ≫ (tensor P D₀).map (RelationMatrixSequence.quotient P) =
    (vertex P).map (p0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) ≫ (zeroIso P D₀).hom := by
  have hg : biproduct.desc (quotientEntry P) = RelationMatrixSequence.quotient P := by
    apply biproduct.hom_ext'
    intro a
    simp [quotientEntry]
  rw [← hg]
  exact FiniteSumTransport.desc_square (vertex P) (tensor P D₀)
    (arrowFamily P D₀) (PathBasisIso.family k d) (fun _ => oneIso P D₀)
    (zeroIso P D₀) ((Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)).pa₀ (quotientEntry P) (RelationVertexCoordinates.p_square P D₀)

theorem q_entry (r : RelationIndex P) (a : Fin (d+1)) :
    biproduct.ι (relationFamily P D₀) r ≫ q0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g) ≫ biproduct.π (arrowFamily P D₀) a =
      ∑ b, basisCoefficient P r a b •
        path k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁ ((ConcreteQuadraticDiagram.quadratic P)).e₂ (arrow12 P b) (((ConcreteQuadraticDiagram.quadratic P)).hb b) D₀ := by
  classical
  change biproduct.ι ((Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)).W r ≫ q0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g) ≫ biproduct.π ((Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)).U a = _
  simp only [q0,biproduct.ι_desc_assoc,Preadditive.sum_comp,Category.assoc]
  simp only [biproduct.ι_π]
  rw [Finset.sum_eq_single a]
  · simp [Exactness.data,inducedData,ConcreteQuadraticDiagram.quadratic]
    rfl
  · intro b hb hba
    simp [hba]
  · simp

theorem q_square : (twoSumIso P D₀).hom ≫ (tensor P D₀).map (RelationMatrixSequence.inclusion P) =
    (vertex P).map (q0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) ≫ (oneSumIso P D₀).hom := by
  apply FiniteSumTransport.matrix_square
  intro r a
  have he := q_entry P D₀ D₁ D₂ f g r a
  change (twoIso P D₀).hom ≫ (tensor P D₀).map (relationEntry P r a) =
    (vertex P).map (biproduct.ι (relationFamily P D₀) r ≫ q0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g) ≫
      biproduct.π (arrowFamily P D₀) a) ≫ (oneIso P D₀).hom
  rw [he]
  exact RelationVertexCoordinates.q_square P D₀ r a

public def originalSequence : ShortComplex (BiComplex k (QuadraticEncoding.B P)) := .mk (q0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) (p0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) (q0_p0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g))

public def sequenceIso : (originalSequence P D₀ D₁ D₂ f g).map (vertex P) ≅
    (RelationMatrixSequence.sequence P).map (tensor P D₀) :=
  ShortComplex.isoMk (twoSumIso P D₀) (oneSumIso P D₀) (zeroIso P D₀)
    (q_square P D₀ D₁ D₂ f g) (p_square P D₀ D₁ D₂ f g)

/-- The original source-zero p/q maps are a short exact relation sequence at the final vertex. -/
theorem shortExact : ((originalSequence P D₀ D₁ D₂ f g).map (vertex P)).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (sequenceIso P D₀ D₁ D₂ f g)).2
    (((RelationMatrixSequence.splitting P).map (tensor P D₀)).shortExact)
end LittleFinitistic.RelationVertexSequence

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.TotalInterchange ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CochainComplex.HomComplex
noncomputable section
namespace LittleFinitistic.RectificationTotal
variable {C D : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
  [Category D] [Preadditive D] [HasBinaryBiproducts D]
variable (F : C ⥤ D) [F.Additive]

public abbrev mapComplex := F.mapHomologicalComplex (ComplexShape.up ℤ)

variable {A B A' B' : CochainComplex C ℤ}

/-- The canonical additive comparison for one cone. -/
public def coneInterchange (q : A ⟶ B) :
    (mapComplex F).obj (mappingCone q) ≅ mappingCone ((mapComplex F).map q) :=
  homotopyCofiber.mapHomologicalComplexObjIso q F

@[simp]
theorem coneInterchange_inv_inl (q : A ⟶ B) (i j : ℤ) (hij : i + (-1) = j) :
    (mappingCone.inl ((mapComplex F).map q)).v i j hij ≫
      (coneInterchange F q).inv.f j = F.map ((mappingCone.inl q).v i j hij) := by
  exact homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv q F i j (by change j+1=i; omega)

theorem coneInterchange_inv_inl_assoc (q : A ⟶ B) (i j : ℤ) (hij : i + (-1) = j) {Z : D}
    (g : ((mapComplex F).obj (mappingCone q)).X j ⟶ Z) :
    (mappingCone.inl ((mapComplex F).map q)).v i j hij ≫
      (coneInterchange F q).inv.f j ≫ g = F.map ((mappingCone.inl q).v i j hij) ≫ g := by
  erw [← Category.assoc, coneInterchange_inv_inl]; rfl

@[simp]
theorem coneInterchange_inv_inr (q : A ⟶ B) (i : ℤ) :
    (mappingCone.inr ((mapComplex F).map q)).f i ≫
      (coneInterchange F q).inv.f i = F.map ((mappingCone.inr q).f i) := by
  exact homotopyCofiber.inrX_mapHomologicalComplexObjXIso_inv q F i

theorem coneInterchange_inv_inr_assoc (q : A ⟶ B) (i : ℤ) {Z : D}
    (g : ((mapComplex F).obj (mappingCone q)).X i ⟶ Z) :
    (mappingCone.inr ((mapComplex F).map q)).f i ≫
      (coneInterchange F q).inv.f i ≫ g = F.map ((mappingCone.inr q).f i) ≫ g := by
  erw [← Category.assoc, coneInterchange_inv_inr]; rfl

@[simp]
theorem coneInterchange_hom_inl (q : A ⟶ B) (i j : ℤ) (hij : i + (-1) = j) :
    F.map ((mappingCone.inl q).v i j hij) ≫ (coneInterchange F q).hom.f j =
      (mappingCone.inl ((mapComplex F).map q)).v i j hij := by
  erw [← coneInterchange_inv_inl F q i j hij, Category.assoc, ← comp_f, Iso.inv_hom_id, id_f, Category.comp_id]

@[simp]
theorem coneInterchange_hom_inr (q : A ⟶ B) (i : ℤ) :
    F.map ((mappingCone.inr q).f i) ≫ (coneInterchange F q).hom.f i =
      (mappingCone.inr ((mapComplex F).map q)).f i := by
  erw [← coneInterchange_inv_inr F q i, Category.assoc, ← comp_f, Iso.inv_hom_id, id_f, Category.comp_id]

theorem coneInterchange_hom_inr_assoc (q : A ⟶ B) (i : ℤ) {Z : D}
    (g : (mappingCone ((mapComplex F).map q)).X i ⟶ Z) :
    F.map ((mappingCone.inr q).f i) ≫ (coneInterchange F q).hom.f i ≫ g =
      (mappingCone.inr ((mapComplex F).map q)).f i ≫ g := by
  erw [← Category.assoc, coneInterchange_hom_inr]; rfl

variable {L₀ L₁ L₂ : CochainComplex C ℤ}
variable (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁) (h : Homotopy (q ≫ p) 0)

/-- Apply the functor to the supplied null-homotopy, transporting only
functorial composition and zero equalities. -/
public def mapNullHomotopy : Homotopy ((mapComplex F).map q ≫ (mapComplex F).map p) 0 :=
  (Homotopy.ofEq (by simp)).trans ((F.mapHomotopy h).trans (Homotopy.ofEq (by simp)))

omit [HasBinaryBiproducts C] [HasBinaryBiproducts D] in
@[simp] theorem mapNullHomotopy_hom (i j : ℤ) :
    (mapNullHomotopy F p q h).hom i j = F.map (h.hom i j) := by
  simp [mapNullHomotopy, Homotopy.trans, Homotopy.ofEq]; try rfl
  try congr 1

/-- Mapping the rectifying map agrees with rectifying the mapped data. -/
theorem rectifyingMap_interchange_inv :
    (coneInterchange F q).inv ≫ (mapComplex F).map (rectifyingMap p q h) =
      rectifyingMap ((mapComplex F).map p) ((mapComplex F).map q)
        (mapNullHomotopy F p q h) := by
  ext n
  apply mappingCone.ext_from ((mapComplex F).map q) (n+1) n rfl
  · simp only [comp_f, coneInterchange_inv_inl_assoc]
    dsimp only [mapComplex, Functor.mapHomologicalComplex_map_f]
    erw [← F.map_comp]
    simp [rectifyingMap, Cochain.ofHomotopy]; rfl
  · simp only [comp_f, coneInterchange_inv_inr_assoc]
    dsimp only [mapComplex, Functor.mapHomologicalComplex_map_f]
    erw [← F.map_comp]
    simp [rectifyingMap]; rfl

theorem rectifyingMap_interchange :
    (coneInterchange F q).hom ≫
      rectifyingMap ((mapComplex F).map p) ((mapComplex F).map q)
        (mapNullHomotopy F p q h) = (mapComplex F).map (rectifyingMap p q h) := by
  rw [← rectifyingMap_interchange_inv F p q h, ← Category.assoc]
  simp

/-- Arbitrary additive functors commute with the actual iterated-cone total. -/
public def totalInterchange : (mapComplex F).obj (total p q h) ≅
    total ((mapComplex F).map p) ((mapComplex F).map q) (mapNullHomotopy F p q h) :=
  coneInterchange F (rectifyingMap p q h) ≪≫
    homotopyCofiber.mapArrowIso _ _ (fun j => ⟨j-1, by simp⟩)
      (Arrow.isoMk (coneInterchange F q) (Iso.refl _)
        (by simpa using rectifyingMap_interchange F p q h))

/-- The original zero-column inclusion is carried to the original inclusion. -/
theorem inclusion_totalInterchange :
    (mapComplex F).map (inclusion p q h) ≫ (totalInterchange F p q h).hom =
      inclusion ((mapComplex F).map p) ((mapComplex F).map q) (mapNullHomotopy F p q h) := by
  ext n
  change F.map ((mappingCone.inr (rectifyingMap p q h)).f n) ≫
    ((coneInterchange F (rectifyingMap p q h)).hom.f n ≫ _) = _
  rw [coneInterchange_hom_inr_assoc]
  change (mappingCone.inr _).f n ≫ (coneMap _ _ _ _ _).f n = _
  rw [coneMap_inr]
  simp [inclusion]
end LittleFinitistic.RectificationTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.FinalGradedAcyclic ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
namespace LittleFinitistic.FinalGradedAcyclic
open QuadraticEncoding ExternalTensor.Section4 ExternalTensor.Section4.SourceFiltration
open RectificationTotal
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable (D₀ D₁ D₂ : RightComplex (QuadraticEncoding.B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))

/-- The original source-zero quotient at vertex two is acyclic, with every relation column retained. -/
theorem grade0_vertex2_acyclic :
    ((RelationVertexCoordinates.vertex P).obj (Exactness.G0 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)).Acyclic := by
  let F := BimoduleVertex.functor k (QuadraticEncoding.B P) (ThreeVertexAlgebra.vertex (composition P) 2)
  let S := (RelationVertexSequence.originalSequence P D₀ D₁ D₂ f g).map
    (RelationVertexCoordinates.vertex P)
  have he : mapNullHomotopy F (p0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) (q0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) (h0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) = Homotopy.ofEq S.zero := by
    ext i j
    simp [mapNullHomotopy_hom,h0,Homotopy.ofEq]
    rfl
  apply GradedVertexAcyclic.acyclic_of_iso
    (totalInterchange F (p0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) (q0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) (h0 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)))
  rw [he]
  exact RectificationAcyclic.short_exact_total_acyclic S
    (RelationVertexSequence.shortExact P D₀ D₁ D₂ f g)
end LittleFinitistic.FinalGradedAcyclic

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.ThirdVertex ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.ThirdVertex
open ExternalTensor.Section4 ExternalTensor.Section4.SourceFiltration
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)
variable (D₀ D₁ D₂ : RightComplex (QuadraticEncoding.B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g r) 0)
public abbrev vertexComplex := AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) 2

theorem filtration_inclusion_quasiIso :
    QuasiIso ((vertexComplex P).map (Exactness.i1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)) := by
  let S := Complex.source0 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H
  exact RectificationAcyclic.quasiIso_of_acyclic_quotient (S.map (vertexComplex P))
    (Complex.vertex_shortExact (((ConcreteQuadraticDiagram.quadratic P)).e₂)
      ((ThreeVertexAlgebra.directedSystem (QuadraticEncoding.composition P)).idem 2) S
      (Complex.source0_shortExact (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H))
    (FinalGradedAcyclic.grade0_vertex2_acyclic P D₀ D₁ D₂ f g)

public def iota : D₂ ⟶ (vertexComplex P).obj (Exactness.P (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H) :=
  (VertexColumnComplex.diagonalComplexIso (QuadraticEncoding.composition P) 2 D₂).hom ≫
    (vertexComplex P).map (Exactness.i2 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g) ≫
    (vertexComplex P).map (Exactness.i1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)

theorem iota_quasiIso : QuasiIso (iota P D₀ D₁ D₂ f g H) := by
  let := ThirdVertexFiltration.inclusion_quasiIso P D₀ D₁ D₂ f g
  let := filtration_inclusion_quasiIso P D₀ D₁ D₂ f g H
  let e : D₂ ≅ (vertexComplex P).obj ((columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₂).obj D₂) :=
    VertexColumnComplex.diagonalComplexIso (QuadraticEncoding.composition P) 2 D₂
  change QuasiIso (e.hom ≫ (vertexComplex P).map (Exactness.i2 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g) ≫
    (vertexComplex P).map (Exactness.i1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H))
  infer_instance

/-- The final-vertex map is the original e2 tensor insertion followed by the original total inclusion. -/
theorem iota_original : iota P D₀ D₁ D₂ f g H =
    (VertexColumnComplex.diagonalComplexIso (QuadraticEncoding.composition P) 2 D₂).hom ≫
      (vertexComplex P).map ((Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g).in₂) ≫
      (vertexComplex P).map (InducedRectification.inclusion (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H) := by
  dsimp only [iota]
  erw [← (vertexComplex P).map_comp (Exactness.i2 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)
    (Exactness.i1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H),
    (Exactness.exact_source_filtration (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H 0).2.2, Functor.map_comp]
  rfl
end LittleFinitistic.ThirdVertex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexZeroTotal ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.VertexZeroTotal
open ExternalTensor.Section4
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)
public abbrev vertexFunctor := BimoduleVertex.functor k (QuadraticEncoding.B P)
  (ThreeVertexAlgebra.vertex (QuadraticEncoding.composition P) 0)

/-- Actual column terms vanish at vertex zero when their supporting vertex is positive. -/
theorem column_zero (j : Fin 3) (hj : 0 < j) (D : RightComplex (QuadraticEncoding.B P)) (n : ℤ) :
    IsZero ((vertexFunctor P).obj
      (((columnComplex k (QuadraticEncoding.B P) (ThreeVertexAlgebra.vertex (QuadraticEncoding.composition P) j)).obj D).X n)) := by
  exact (HomologicalComplex.eval _ _ n).map_isZero
    (VertexColumnComplex.reverse_isZero (QuadraticEncoding.composition P) 0 j hj D)

variable (D₀ D₁ D₂ : RightComplex (QuadraticEncoding.B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))

/-- Both higher columns of the constructed total vanish at the first vertex. -/
theorem higher_zero (n : ℤ) :
    IsZero ((vertexFunctor P).obj ((L1Prime (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g).X n)) ∧
    IsZero ((vertexFunctor P).obj ((L2Prime (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g).X n)) := by
  let G := HomologicalComplex.eval (ModuleCat.{u} (Enveloping k (QuadraticEncoding.B P))) (.up ℤ) n ⋙ vertexFunctor P
  let := preservesBinaryBiproducts_of_preservesBiproducts G
  constructor
  · change IsZero (G.obj ((⨁ fun _ : Fin (d+1) =>
      (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁).obj D₀) ⊞ (⨁ fun _ : Fin (d+1) =>
      (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₂).obj D₁)))
    apply (G.mapBiprod _ _).isZero_iff.mpr
    rw [biprod_isZero_iff]
    constructor
    · apply (G.mapBiproduct _).isZero_iff.mpr
      exact sum_isZero _ (fun _ => column_zero P 1 (by decide) D₀ n)
    · apply (G.mapBiproduct _).isZero_iff.mpr
      exact sum_isZero _ (fun _ => column_zero P 2 (by decide) D₁ n)
  · change IsZero (G.obj (⨁ fun _ : RelationBasisCoefficients.RelationIndex P =>
      (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₂).obj D₀))
    apply (G.mapBiproduct _).isZero_iff.mpr
    exact sum_isZero _ (fun _ => column_zero P 2 (by decide) D₀ n)

/-- At vertex zero, the original zero-column inclusion in the actual total is an isomorphism. -/
theorem inclusion_isIso (H : ∀ r, Homotopy (relationMap (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g r) 0) :
    IsIso (((vertexFunctor P).mapHomologicalComplex (.up ℤ)).map
      (InducedRectification.inclusion (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)) :=
  ZeroColumnTotal.mapped_inclusion_isIso _ _ _ (vertexFunctor P)
    (fun n => (higher_zero P D₀ D₁ D₂ f g n).1)
    (fun n => (higher_zero P D₀ D₁ D₂ f g n).2)
end LittleFinitistic.VertexZeroTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.FirstVertex ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct ModuleCat.Algebra
namespace LittleFinitistic.FirstVertex
open ExternalTensor.Section4
section General
variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D]
public def biprodInlIso {X Y : D} (hY : IsZero Y) : X ≅ X ⊞ Y where
  hom := biprod.inl
  inv := biprod.fst
  hom_inv_id := by simp
  inv_hom_id := by
    apply biprod.hom_ext
    · simp
    · exact hY.eq_of_tgt _ _

theorem mapped_inl_isIso (F : C ⥤ D) [F.Additive] (X Y : C) (hY : IsZero (F.obj Y)) :
    IsIso (F.map (biprod.inl : X ⟶ X ⊞ Y)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  rw [← isIso_comp_right_iff _ (F.mapBiprod X Y).hom]
  have he : F.map (biprod.inl : X ⟶ X ⊞ Y) ≫ (F.mapBiprod X Y).hom = biprod.inl := by
    apply biprod.hom_ext
    · erw [Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst,
        ← Functor.map_comp, biprod.inl_fst, F.map_id, biprod.inl_fst]
    · erw [Functor.mapBiprod_hom, Category.assoc, biprod.lift_snd,
        ← Functor.map_comp, biprod.inl_snd, F.map_zero, biprod.inl_snd]
  rw [he]
  exact (biprodInlIso hY).isIso_hom
end General

universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)
public abbrev vertexComplex := (VertexZeroTotal.vertexFunctor P).mapHomologicalComplex (.up ℤ)
variable (D₀ D₁ D₂ : RightComplex (QuadraticEncoding.B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g r) 0)

/-- The original first induced column includes into the actual zero column. -/
public def columnInclusion : (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₀).obj D₀ ⟶ L0Prime (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g := biprod.inl

theorem columnInclusion_isIso :
    IsIso ((vertexComplex P).map (columnInclusion P D₀ D₁ D₂ f g)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (vertexComplex P)
  apply mapped_inl_isIso
  apply ((vertexComplex P).mapBiprod _ _).isZero_iff.mpr
  rw [biprod_isZero_iff]
  exact ⟨VertexColumnComplex.reverse_isZero (QuadraticEncoding.composition P) 0 1 (by decide) D₁,
    VertexColumnComplex.reverse_isZero (QuadraticEncoding.composition P) 0 2 (by decide) D₂⟩

/-- The manuscript's original first-vertex insertion into the constructed total. -/
public def iota : D₀ ⟶ (vertexComplex P).obj (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H) :=
  (VertexColumnComplex.diagonalComplexIso (QuadraticEncoding.composition P) 0 D₀).hom ≫
    (vertexComplex P).map (columnInclusion P D₀ D₁ D₂ f g) ≫
    (vertexComplex P).map (InducedRectification.inclusion (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)

/-- At the first vertex the original insertion is already a chain isomorphism. -/
theorem iota_isIso : IsIso (iota P D₀ D₁ D₂ f g H) := by
  have := columnInclusion_isIso P D₀ D₁ D₂ f g
  have := VertexZeroTotal.inclusion_isIso P D₀ D₁ D₂ f g H
  let e : D₀ ≅ (vertexComplex P).obj ((columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₀).obj D₀) :=
    VertexColumnComplex.diagonalComplexIso (QuadraticEncoding.composition P) 0 D₀
  change IsIso (e.hom ≫ (vertexComplex P).map (columnInclusion P D₀ D₁ D₂ f g) ≫
    (vertexComplex P).map (InducedRectification.inclusion (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H))
  infer_instance
end LittleFinitistic.FirstVertex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.SecondVertex ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.SecondVertex
open ExternalTensor.Section4 ExternalTensor.Section4.SourceFiltration
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)
variable (D₀ D₁ D₂ : RightComplex (QuadraticEncoding.B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))
public abbrev vertex := BimoduleVertex.functor k (QuadraticEncoding.B P)
  (ThreeVertexAlgebra.vertex (QuadraticEncoding.composition P) 1)
public abbrev vertexComplex := (vertex P).mapHomologicalComplex (.up ℤ)

public def intoF1 : (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁).obj D₁ ⟶ Exactness.F1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g :=
  biprod.inl ≫ RectificationTotal.inclusion (p1 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) 0
    (h1 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g))

theorem intoF1_isIso : IsIso ((vertexComplex P).map (intoF1 P D₀ D₁ D₂ f g)) := by
  let F := vertex P
  let G := vertexComplex P
  have hz : IsZero (G.obj (Z (k := k) (B := (QuadraticEncoding.B P)))) := by
    apply G.map_isZero
    apply ZeroColumnTotal.complex_zero
    intro n
    exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  have hv : IsZero (G.obj ((columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₂).obj D₂)) :=
    VertexColumnComplex.reverse_isZero (QuadraticEncoding.composition P) 1 2 (by decide) D₂
  have hs : IsZero (G.obj (F1₁ (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g))) := by
    apply (G.mapBiproduct _).isZero_iff.mpr
    exact sum_isZero _ (fun _ =>
      VertexColumnComplex.reverse_isZero (QuadraticEncoding.composition P) 1 2 (by decide) D₁)
  have hi := ZeroColumnTotal.mapped_inclusion_isIso
    (p1 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) 0 (h1 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) F
    (fun n => (HomologicalComplex.eval _ _ n).map_isZero hs)
    (fun n => (HomologicalComplex.eval _ _ n).map_isZero hz)
  have hj := FirstVertex.mapped_inl_isIso G
    ((columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁).obj D₁) ((columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₂).obj D₂) hv
  let := hi
  let := hj
  dsimp [intoF1]
  erw [Functor.map_comp]
  exact (show IsIso (G.map (biprod.inl :
    (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁).obj D₁ ⟶ F1₀ (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) ≫
      G.map (RectificationTotal.inclusion (p1 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) 0
        (h1 (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)))) from by
    have : IsIso (G.map (biprod.inl :
      (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁).obj D₁ ⟶ F1₀ (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g))) := hj
    rw [isIso_comp_left_iff]
    exact hi)

variable (H : ∀ r, Homotopy (relationMap (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g r) 0)

theorem filtration_inclusion_quasiIso :
    QuasiIso ((vertexComplex P).map (Exactness.i1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)) := by
  let S := Complex.source0 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H
  exact RectificationAcyclic.quasiIso_of_acyclic_quotient (S.map (vertexComplex P))
    (Complex.vertex_shortExact (((ConcreteQuadraticDiagram.quadratic P)).e₁) ((ThreeVertexAlgebra.directedSystem (QuadraticEncoding.composition P)).idem 1) S
      (Complex.source0_shortExact (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H))
    (GradedVertexAcyclic.grade0_vertex1_acyclic P D₀ D₁ D₂ f g)

public def iota : D₁ ⟶ (vertexComplex P).obj (Exactness.P (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H) :=
  (VertexColumnComplex.diagonalComplexIso (QuadraticEncoding.composition P) 1 D₁).hom ≫
    (vertexComplex P).map (intoF1 P D₀ D₁ D₂ f g) ≫
    (vertexComplex P).map (Exactness.i1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)

theorem iota_quasiIso : QuasiIso (iota P D₀ D₁ D₂ f g H) := by
  let := intoF1_isIso P D₀ D₁ D₂ f g
  let := filtration_inclusion_quasiIso P D₀ D₁ D₂ f g H
  let e : D₁ ≅ (vertexComplex P).obj ((columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁).obj D₁) :=
    VertexColumnComplex.diagonalComplexIso (QuadraticEncoding.composition P) 1 D₁
  change QuasiIso (e.hom ≫ (vertexComplex P).map (intoF1 P D₀ D₁ D₂ f g) ≫
    (vertexComplex P).map (Exactness.i1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H))
  infer_instance

/-- The filtration route retains the original vertex-one summand insertion. -/
theorem intoF1_nested : intoF1 P D₀ D₁ D₂ f g ≫ Exactness.i1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H =
    (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g).in₁ ≫
      InducedRectification.inclusion (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H := by
  exact (Category.assoc _ _ _).trans (congrArg
    (fun h => (biprod.inl : (columnComplex k (QuadraticEncoding.B P) ((ConcreteQuadraticDiagram.quadratic P)).e₁).obj D₁ ⟶
      F1₀ (Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g)) ≫ h)
    ((include1 (inducedData (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g) (nullHomotopy (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)).inclusion_totalMap))

theorem iota_original : iota P D₀ D₁ D₂ f g H =
    (VertexColumnComplex.diagonalComplexIso (QuadraticEncoding.composition P) 1 D₁).hom ≫
      (vertexComplex P).map ((Exactness.data (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g).in₁) ≫
      (vertexComplex P).map (InducedRectification.inclusion (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H) := by
  dsimp only [iota]
  erw [← (vertexComplex P).map_comp (intoF1 P D₀ D₁ D₂ f g)
    (Exactness.i1 (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H), intoF1_nested, Functor.map_comp]
  rfl
end LittleFinitistic.SecondVertex

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexTotalProperties ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.VertexTotalProperties
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- The actual vertex of a right-projective bimodule remains right-projective. -/
theorem projective (e : B) (he : e*e=e) (M : ModuleCat.{u} (Enveloping k B))
    (hM : Projective ((forgetRight k B).obj M)) :
    Projective ((BimoduleVertex.functor k B e).obj M) := by
  let := hM
  have : Module.Projective Bᵐᵒᵖ (VertexFunctor.restricted (BimoduleVertex.restriction k B) M) :=
    inferInstanceAs (Module.Projective Bᵐᵒᵖ ((forgetRight k B).obj M))
  have := VertexFunctor.projective (BimoduleVertex.restriction k B) (BimoduleVertex.vertex k B e)
      (BimoduleVertex.vertex_idempotent k B e he) (BimoduleVertex.vertex_commute k B e) M
  change Projective (ModuleCat.of Bᵐᵒᵖ
    (VertexFunctor.fixed (BimoduleVertex.restriction k B) (BimoduleVertex.vertex k B e)
      (BimoduleVertex.vertex_commute k B e) M))
  exact ModuleCat.projective_of_categoryTheory_projective (R := Bᵐᵒᵖ) _

variable {d t : ℕ} (P : QuadraticEncoding.Relations k d t)
variable (D₀ D₁ D₂ : RightComplex (QuadraticEncoding.B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy
  (relationMap (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g r) 0)

/-- Every actual vertex of the constructed total has projective right-module terms. -/
theorem total_projective (v : Fin 3)
    (h₀ : ∀ n, Module.Projective (QuadraticEncoding.B P)ᵐᵒᵖ (D₀.X n))
    (h₁ : ∀ n, Module.Projective (QuadraticEncoding.B P)ᵐᵒᵖ (D₁.X n))
    (h₂ : ∀ n, Module.Projective (QuadraticEncoding.B P)ᵐᵒᵖ (D₂.X n)) (n : ℤ) :
    Projective (((AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) v).obj
      (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)).X n) :=
  projective (ThreeVertexAlgebra.vertex (QuadraticEncoding.composition P) v)
    ((ThreeVertexAlgebra.directedSystem (QuadraticEncoding.composition P)).idem v) _
    (InducedRectification.rightTotal_projective (ConcreteQuadraticDiagram.quadratic P)
      D₀ D₁ D₂ f g H h₀ h₁ h₂ n)

theorem total_bounded (v : Fin 3) (lo hi : ℤ)
    (h₀ : ∀ n, n < lo ∨ hi < n → IsZero (D₀.X n))
    (h₁ : ∀ n, n < lo ∨ hi < n → IsZero (D₁.X n))
    (h₂ : ∀ n, n < lo ∨ hi < n → IsZero (D₂.X n)) :
    ∀ n, n < lo-2 ∨ hi < n → IsZero
      (((AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) v).obj
        (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)).X n) := by
  intro n hn
  exact (BimoduleVertex.functor k (QuadraticEncoding.B P)
    (ThreeVertexAlgebra.vertex (QuadraticEncoding.composition P) v)).map_isZero
    (InducedRectification.total_bounded (ConcreteQuadraticDiagram.quadratic P)
      D₀ D₁ D₂ f g H lo hi h₀ h₁ h₂ n hn)
end LittleFinitistic.VertexTotalProperties

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexHomotopyEquivalence ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.VertexHomotopyEquivalence
open ExternalTensor.Section4
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)
variable (D₀ D₁ D₂ : RightComplex (QuadraticEncoding.B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g r) 0)

public abbrev source (v : Fin 3) : RightComplex (QuadraticEncoding.B P) :=
  Fin.cases D₀ (Fin.cases D₁ (fun _ => D₂)) v
public abbrev target (v : Fin 3) : RightComplex (QuadraticEncoding.B P) :=
  (AdjacentArrowSum.vertexComplex (QuadraticEncoding.composition P) v).obj
    (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)

public def iota (v : Fin 3) : source P D₀ D₁ D₂ v ⟶ target P D₀ D₁ D₂ f g H v := by
  refine Fin.cases (FirstVertex.iota P D₀ D₁ D₂ f g H)
    (Fin.cases (SecondVertex.iota P D₀ D₁ D₂ f g H) ?_) v
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact ThirdVertex.iota P D₀ D₁ D₂ f g H

/-- All three original vertex insertions are quasi-isomorphisms. -/
theorem iota_quasiIso (v : Fin 3) : QuasiIso (iota P D₀ D₁ D₂ f g H v) := by
  fin_cases v
  · let := FirstVertex.iota_isIso P D₀ D₁ D₂ f g H
    change QuasiIso (FirstVertex.iota P D₀ D₁ D₂ f g H)
    infer_instance
  · exact SecondVertex.iota_quasiIso P D₀ D₁ D₂ f g H
  · exact ThirdVertex.iota_quasiIso P D₀ D₁ D₂ f g H

/-- The actual vertex insertions have chain-map inverses and both homotopies.
Only the boundedness and projectivity of the chosen chain representatives are inputs. -/
theorem homotopy_inverse (v : Fin 3) (lo hi : ℤ)
    (b₀ : ∀ n, n < lo ∨ hi < n → IsZero (D₀.X n))
    (b₁ : ∀ n, n < lo ∨ hi < n → IsZero (D₁.X n))
    (b₂ : ∀ n, n < lo ∨ hi < n → IsZero (D₂.X n))
    (p₀ : ∀ n, Module.Projective (QuadraticEncoding.B P)ᵐᵒᵖ (D₀.X n))
    (p₁ : ∀ n, Module.Projective (QuadraticEncoding.B P)ᵐᵒᵖ (D₁.X n))
    (p₂ : ∀ n, Module.Projective (QuadraticEncoding.B P)ᵐᵒᵖ (D₂.X n)) :
    ∃ j : target P D₀ D₁ D₂ f g H v ⟶ source P D₀ D₁ D₂ v,
      Nonempty (Homotopy (iota P D₀ D₁ D₂ f g H v ≫ j) (𝟙 _)) ∧
      Nonempty (Homotopy (j ≫ iota P D₀ D₁ D₂ f g H v) (𝟙 _)) := by
  have : (source P D₀ D₁ D₂ v).IsStrictlyLE hi := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro n hn
    fin_cases v
    · exact b₀ n (Or.inr hn)
    · exact b₁ n (Or.inr hn)
    · exact b₂ n (Or.inr hn)
  have : (target P D₀ D₁ D₂ f g H v).IsStrictlyLE hi := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro n hn
    exact VertexTotalProperties.total_bounded P D₀ D₁ D₂ f g H v lo hi b₀ b₁ b₂ n (Or.inr hn)
  have (n : ℤ) : Projective ((source P D₀ D₁ D₂ v).X n) := by
    fin_cases v
    · change Projective (D₀.X n)
      let := p₀ n
      exact ModuleCat.projective_of_categoryTheory_projective (D₀.X n)
    · change Projective (D₁.X n)
      let := p₁ n
      exact ModuleCat.projective_of_categoryTheory_projective (D₁.X n)
    · change Projective (D₂.X n)
      let := p₂ n
      exact ModuleCat.projective_of_categoryTheory_projective (D₂.X n)
  have (n : ℤ) : Projective ((target P D₀ D₁ D₂ f g H v).X n) :=
    VertexTotalProperties.total_projective P D₀ D₁ D₂ f g H v p₀ p₁ p₂ n
  let := iota_quasiIso P D₀ D₁ D₂ f g H v
  exact RectificationAcyclic.bounded_projective_homotopy_inverse
    (iota P D₀ D₁ D₂ f g H v) hi
end LittleFinitistic.VertexHomotopyEquivalence

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.CanonicalArrowCompatibility ===
section
namespace OAI
noncomputable section
open CategoryTheory HomologicalComplex
open scoped TensorProduct
namespace LittleFinitistic.CanonicalArrowCompatibility
open ExternalTensor.Section4 ExternalTensor.Section4.ArrowVertex
open QuadraticEncoding
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)

lemma diagonal_original (i : Fin 3) (D : RightComplex (B P)) :
    (VertexColumnComplex.diagonalComplexIso (composition P) i D).hom =
      diagonalComplex k (B P) (ThreeVertexAlgebra.vertex (composition P) i)
        ((ThreeVertexAlgebra.directedSystem (composition P)).idem i) D := by
  apply NativeBridge.diagonal_eq_of_original
  intro n x
  exact VertexColumnModels.diagonal_symm_val (composition P) (D.X n) i x

variable (D₀ D₁ D₂ : RightComplex (B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g r) 0)

lemma arrow01_target (a : Fin (d+1)) :
    ThreeVertexAlgebra.vertex (composition P) 1 * arrow01 P a = arrow01 P a := by
  change ThreeVertexAlgebra.mul (composition P) (0,1,0,0,0,0) (0,0,0,basis a,0,0) = _
  simp [ThreeVertexAlgebra.mul, arrow01]

lemma arrow12_target (b : Fin (d+1)) :
    ThreeVertexAlgebra.vertex (composition P) 2 * arrow12 P b = arrow12 P b := by
  change ThreeVertexAlgebra.mul (composition P) (0,0,1,0,0,0) (0,0,0,0,basis b,0) = _
  simp [ThreeVertexAlgebra.mul, arrow12]

/-- Left multiplication by the original first arrow on the actual vertex complexes. -/
public def arrow01Map (a : Fin (d+1)) :=
  arrowComplex k (B P) (ThreeVertexAlgebra.vertex (composition P) 0)
    (ThreeVertexAlgebra.vertex (composition P) 1) (arrow01 P a) (arrow01_target P a)
    (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)

/-- Left multiplication by the original second arrow on the actual vertex complexes. -/
public def arrow12Map (b : Fin (d+1)) :=
  arrowComplex k (B P) (ThreeVertexAlgebra.vertex (composition P) 1)
    (ThreeVertexAlgebra.vertex (composition P) 2) (arrow12 P b) (arrow12_target P b)
    (InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H)

/-- The homotopy uses exactly the original first and second vertex equivalences. -/
public def compatibility01 (a : Fin (d+1)) : Homotopy
    (FirstVertex.iota P D₀ D₁ D₂ f g H ≫ arrow01Map P D₀ D₁ D₂ f g H a)
    (f a ≫ SecondVertex.iota P D₀ D₁ D₂ f g H) := by
  rw [FirstVertex.iota, SecondVertex.iota_original,
    diagonal_original, diagonal_original]
  exact NativeBridge.nativeCompatibility01 (ConcreteQuadraticDiagram.quadratic P)
    D₀ D₁ D₂ f g H ((ThreeVertexAlgebra.directedSystem (composition P)).idem 0)
    ((ThreeVertexAlgebra.directedSystem (composition P)).idem 1) a (arrow01_target P a)

/-- The homotopy uses exactly the original second and third vertex equivalences. -/
public def compatibility12 (b : Fin (d+1)) : Homotopy
    (SecondVertex.iota P D₀ D₁ D₂ f g H ≫ arrow12Map P D₀ D₁ D₂ f g H b)
    (g b ≫ ThirdVertex.iota P D₀ D₁ D₂ f g H) := by
  rw [SecondVertex.iota_original, ThirdVertex.iota_original,
    diagonal_original, diagonal_original]
  exact NativeBridge.nativeCompatibility12 (ConcreteQuadraticDiagram.quadratic P)
    D₀ D₁ D₂ f g H ((ThreeVertexAlgebra.directedSystem (composition P)).idem 1)
    ((ThreeVertexAlgebra.directedSystem (composition P)).idem 2) b (arrow12_target P b)
end LittleFinitistic.CanonicalArrowCompatibility

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.ColumnFinite ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct ModuleCat.Algebra
noncomputable section
namespace ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module (TensorProduct k B Bᵐᵒᵖ) (TensorProduct k M N) := OAI.ExternalTensor.bimodule k B M N
local instance {k B M N} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module Bᵐᵒᵖ N] [IsScalarTower k Bᵐᵒᵖ N] : Module Bᵐᵒᵖ (TensorProduct k M N) := Module.compHom (TensorProduct k M N) (OAI.ExternalTensor.rightAction k B M N).toRingHom

public def forgetK : ModuleCat.{u} (Enveloping k B) ⥤ ModuleCat.{u} k :=
  ModuleCat.restrictScalars (algebraMap k (Enveloping k B))
public instance forgetK_additive : (forgetK k B).Additive := by
  dsimp [forgetK]
  infer_instance

public def columnKIso (e : B) (N : ModuleCat.{u} Bᵐᵒᵖ) :
    (forgetK k B).obj ((columnFunctor k B e).obj N) ≅
      ModuleCat.of k (Column k B N e) :=
  (show ((forgetK k B).obj ((columnFunctor k B e).obj N)) ≃ₗ[k]
      (ModuleCat.of k (Column k B N e)) from
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => by
        change (algebraMap k (Enveloping k B) c) •
          (show Column k B N e from x) = c • (show Column k B N e from x)
        exact IsScalarTower.algebraMap_smul (Enveloping k B) c (show Column k B N e from x) }).toModuleIso

theorem finite_of_iso {X Y : ModuleCat.{u} k} (e : X ≅ Y)
    (hY : FiniteDimensional k Y) : FiniteDimensional k X := by
  let := hY
  exact FiniteDimensional.of_injective e.hom.hom e.toLinearEquiv.injective

theorem column_finite [FiniteDimensional k B] (e : B)
    (N : ModuleCat.{u} Bᵐᵒᵖ) [Module.Finite Bᵐᵒᵖ N] :
    FiniteDimensional k ((forgetK k B).obj ((columnFunctor k B e).obj N)) :=
  finite_of_iso k (columnKIso k B e N) (column_finiteDimensional k B N e)

public abbrev termK (n : ℤ) : BiComplex k B ⥤ ModuleCat.{u} k :=
  eval _ _ n ⋙ forgetK k B

theorem sum_finite {I : Type} [Fintype I] (K : I → BiComplex k B)
    (n : ℤ) (hK : ∀ i, FiniteDimensional k ((termK k B n).obj (K i))) :
    FiniteDimensional k ((termK k B n).obj (⨁ K)) := by
  let (i : I) : FiniteDimensional k ((termK k B n).obj (K i)) := hK i
  apply finite_of_iso k ((termK k B n).mapBiproduct K ≪≫ ModuleCat.biproductIsoPi _)
  change Module.Finite k (∀ i, ((termK k B n).obj (K i)))
  infer_instance

theorem biprod_finite {X Y : ModuleCat.{u} k}
    (hX : FiniteDimensional k X) (hY : FiniteDimensional k Y) :
    FiniteDimensional k (X ⊞ Y : ModuleCat.{u} k) := by
  let := hX
  let := hY
  apply finite_of_iso k (ModuleCat.biprodIsoProd X Y)
  change Module.Finite k (X × Y)
  infer_instance

theorem biprod_term_finite (K L : BiComplex k B) (n : ℤ)
    (hK : FiniteDimensional k ((termK k B n).obj K))
    (hL : FiniteDimensional k ((termK k B n).obj L)) :
    FiniteDimensional k ((termK k B n).obj (K ⊞ L)) := by
  let := preservesBinaryBiproducts_of_preservesBiproducts (termK k B n)
  exact finite_of_iso k ((termK k B n).mapBiprod K L) (biprod_finite k hK hL)

variable {k B}
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))

/-- Finite-dimensionality of the actual three induced columns, from exactly
finite-dimensional B and finite generation of the right-module input terms. -/
theorem columns_finite [FiniteDimensional k B]
    (h₀ : ∀ n, Module.Finite Bᵐᵒᵖ (D₀.X n))
    (h₁ : ∀ n, Module.Finite Bᵐᵒᵖ (D₁.X n))
    (h₂ : ∀ n, Module.Finite Bᵐᵒᵖ (D₂.X n)) (n : ℤ) :
    FiniteDimensional k ((forgetK k B).obj ((L0Prime s D₀ D₁ D₂ f g).X n)) ∧
    FiniteDimensional k ((forgetK k B).obj ((L1Prime s D₀ D₁ D₂ f g).X n)) ∧
    FiniteDimensional k ((forgetK k B).obj ((L2Prime s D₀ D₁ D₂ f g).X n)) := by
  let := h₀ n
  let := h₁ n
  let := h₂ n
  refine ⟨?_, ?_, ?_⟩
  · apply biprod_term_finite
    · exact column_finite k B s.e₀ (D₀.X n)
    · apply biprod_term_finite
      · exact column_finite k B s.e₁ (D₁.X n)
      · exact column_finite k B s.e₂ (D₂.X n)
  · apply biprod_term_finite
    · apply sum_finite
      intro a
      exact column_finite k B s.e₁ (D₀.X n)
    · apply sum_finite
      intro b
      exact column_finite k B s.e₂ (D₁.X n)
  · apply sum_finite
    intro r
    exact column_finite k B s.e₂ (D₀.X n)
end ExternalTensor.Section4

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.TotalFinite ===
section
namespace OAI
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
noncomputable section
namespace ExternalTensor.Section4
universe u
variable {k : Type u} [Field k]
section General
variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
variable {L₀ L₁ L₂ : CochainComplex C ℤ} (p : L₁ ⟶ L₀) (q : L₂ ⟶ L₁)
    (h : Homotopy (q ≫ p) 0)

/-- The rectification total has finite-dimensional terms whenever
an additive scalar restriction makes all three columns finite-dimensional. -/
theorem total_finite_after (F : C ⥤ ModuleCat.{u} k) [F.Additive]
    (h₀ : ∀ i, FiniteDimensional k (F.obj (L₀.X i)))
    (h₁ : ∀ i, FiniteDimensional k (F.obj (L₁.X i)))
    (h₂ : ∀ i, FiniteDimensional k (F.obj (L₂.X i))) (i : ℤ) :
    FiniteDimensional k (F.obj ((LittleFinitistic.RectificationTotal.total p q h).X i)) := by
  let := preservesBinaryBiproducts_of_preservesBiproducts F
  apply finite_of_iso k (F.mapIso (LittleFinitistic.RectificationTotal.termIso p q h i) ≪≫
    F.mapBiprod _ _ ≪≫ biprod.mapIso (F.mapBiprod _ _) (Iso.refl _))
  exact biprod_finite k (biprod_finite k (h₂ (i+2)) (h₁ (i+1))) (h₀ i)

end General

variable {B : Type u} [Ring B] [Algebra k B]
variable {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
variable (s : Quadratic k B (A := A) (J := J) (R := R))
variable (D₀ D₁ D₂ : RightComplex B)
variable (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)

/-- The finite-dimensionality conclusion for the manuscript's constructed P,
with no projectivity or finite-dimensionality assumption on P or its columns. -/
theorem induced_total_finite [FiniteDimensional k B]
    (h₀ : ∀ i, Module.Finite Bᵐᵒᵖ (D₀.X i))
    (h₁ : ∀ i, Module.Finite Bᵐᵒᵖ (D₁.X i))
    (h₂ : ∀ i, Module.Finite Bᵐᵒᵖ (D₂.X i)) (i : ℤ) :
    FiniteDimensional k ((forgetK k B).obj
      ((LittleFinitistic.RectificationTotal.total (p s D₀ D₁ D₂ f g)
        (q s D₀ D₁ D₂ f g) (nullHomotopy s D₀ D₁ D₂ f g H)).X i)) := by
  exact total_finite_after _ _ _ (forgetK k B)
    (fun n => (columns_finite s D₀ D₁ D₂ f g h₀ h₁ h₂ n).1)
    (fun n => (columns_finite s D₀ D₁ D₂ f g h₀ h₁ h₂ n).2.1)
    (fun n => (columns_finite s D₀ D₁ D₂ f g h₀ h₁ h₂ n).2.2) i
end ExternalTensor.Section4

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.RectificationLemma ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.RectificationLemma
open ExternalTensor.Section4 QuadraticEncoding CanonicalArrowCompatibility
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : Relations k d t)
variable (D₀ D₁ D₂ : RightComplex (B P))
variable (f : Fin (d+1) → (D₀ ⟶ D₁)) (g : Fin (d+1) → (D₁ ⟶ D₂))
variable (H : ∀ r, Homotopy (relationMap (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g r) 0)

/-- The conclusions of the paper's rectification lemma for the explicitly constructed
bimodule complex and original vertex insertion maps. -/
public structure Verified (lo hi : ℤ) : Prop where
  bounded : ∀ n, n < lo-2 ∨ hi < n → IsZero
    ((InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H).X n)
  projective : ∀ n, Projective
    ((InducedRectification.rightTotal (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H).X n)
  finite : ∀ n, FiniteDimensional k ((forgetK k (B P)).obj
    ((InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D₀ D₁ D₂ f g H).X n))
  vertices : ∀ v : Fin 3, ∃ j :
    VertexHomotopyEquivalence.target P D₀ D₁ D₂ f g H v ⟶
    VertexHomotopyEquivalence.source P D₀ D₁ D₂ v,
    Nonempty (Homotopy (VertexHomotopyEquivalence.iota P D₀ D₁ D₂ f g H v ≫ j) (𝟙 _)) ∧
    Nonempty (Homotopy (j ≫ VertexHomotopyEquivalence.iota P D₀ D₁ D₂ f g H v) (𝟙 _))
  arrows01 : ∀ a, Nonempty (Homotopy
    (FirstVertex.iota P D₀ D₁ D₂ f g H ≫ arrow01Map P D₀ D₁ D₂ f g H a)
    (f a ≫ SecondVertex.iota P D₀ D₁ D₂ f g H))
  arrows12 : ∀ b, Nonempty (Homotopy
    (SecondVertex.iota P D₀ D₁ D₂ f g H ≫ arrow12Map P D₀ D₁ D₂ f g H b)
    (g b ≫ ThirdVertex.iota P D₀ D₁ D₂ f g H))

/-- Full rectification for arbitrary bounded finite projective input complexes,
using only the assigned relation homotopies. No conclusion about the constructed
P, its vertices, or its arrow homotopies is assumed. -/
theorem rectification (lo hi : ℤ)
    (b₀ : ∀ n, n < lo ∨ hi < n → IsZero (D₀.X n))
    (b₁ : ∀ n, n < lo ∨ hi < n → IsZero (D₁.X n))
    (b₂ : ∀ n, n < lo ∨ hi < n → IsZero (D₂.X n))
    (p₀ : ∀ n, Module.Projective (B P)ᵐᵒᵖ (D₀.X n))
    (p₁ : ∀ n, Module.Projective (B P)ᵐᵒᵖ (D₁.X n))
    (p₂ : ∀ n, Module.Projective (B P)ᵐᵒᵖ (D₂.X n))
    (f₀ : ∀ n, Module.Finite (B P)ᵐᵒᵖ (D₀.X n))
    (f₁ : ∀ n, Module.Finite (B P)ᵐᵒᵖ (D₁.X n))
    (f₂ : ∀ n, Module.Finite (B P)ᵐᵒᵖ (D₂.X n)) :
    Verified P D₀ D₁ D₂ f g H lo hi := by
  have := QuadraticEncoding.finiteDimensional P
  exact {
    bounded := InducedRectification.total_bounded _ _ _ _ _ _ _ lo hi b₀ b₁ b₂
    projective := InducedRectification.rightTotal_projective _ _ _ _ _ _ _ p₀ p₁ p₂
    finite := induced_total_finite _ _ _ _ _ _ _ f₀ f₁ f₂
    vertices := fun v => VertexHomotopyEquivalence.homotopy_inverse P D₀ D₁ D₂ f g H
      v lo hi b₀ b₁ b₂ p₀ p₁ p₂
    arrows01 := fun a => ⟨CanonicalArrowCompatibility.compatibility01 P D₀ D₁ D₂ f g H a⟩
    arrows12 := fun b => ⟨CanonicalArrowCompatibility.compatibility12 P D₀ D₁ D₂ f g H b⟩ }
end LittleFinitistic.RectificationLemma

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.UnderlyingRepresentatives ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.UnderlyingRepresentatives
open SourceVerdier ConcreteChainRepresentatives
universe u
variable {k : Type u} [Field k] {d t : ℕ} (P : QuadraticEncoding.Relations k d t)

public abbrev forget : Proj P ⥤ ModuleCat.{u} (QuadraticEncoding.B P)ᵐᵒᵖ :=
  (ProjectiveComplexes.finiteProjective (QuadraticEncoding.B P)).ι

public abbrev complex (X : K P) : CochainComplex (ModuleCat.{u} (QuadraticEncoding.B P)ᵐᵒᵖ) ℤ :=
  ((forget P).mapHomologicalComplex (.up ℤ)).obj (representative P X)

theorem projective (X : K P) (n : ℤ) :
    Module.Projective (QuadraticEncoding.B P)ᵐᵒᵖ ((complex P X).X n) :=
  ((representative P X).X n).property.2

theorem finite (X : K P) (n : ℤ) :
    Module.Finite (QuadraticEncoding.B P)ᵐᵒᵖ ((complex P X).X n) :=
  ((representative P X).X n).property.1

local instance {k B} [Field k] [Ring B] [Algebra k B] (N : ModuleCat Bᵐᵒᵖ) : Module k N := OAI.ExternalTensor.Section4.rightModuleK k B N

theorem finiteDimensional (X : K P) (n : ℤ) :
    FiniteDimensional k ((complex P X).X n) := by
  let := QuadraticEncoding.finiteDimensional P
  let := finite P X n
  exact Module.Finite.trans (QuadraticEncoding.B P)ᵐᵒᵖ ((complex P X).X n)

/-- Genuine boundedness after forgetting the projective subcategory. -/
theorem bounded (X : K P) :
    ∃ lo hi : ℤ, ∀ n, n < lo ∨ hi < n → IsZero ((complex P X).X n) := by
  obtain ⟨lo,hi,hlo,hhi⟩ := representative_bounded P X
  let := hlo
  let := hhi
  refine ⟨lo,hi,fun n hn => ?_⟩
  apply (forget P).map_isZero
  rcases hn with hn | hn
  · exact (representative P X).isZero_of_isStrictlyGE lo n hn
  · exact (representative P X).isZero_of_isStrictlyLE hi n hn

/-- The actual chain-representative relation homotopies survive the forgetful functor. -/
public def relationHomotopy (na nb nr : ℕ) (X₀ X₁ X₂ : K P)
    (f : Fin na → (representative P X₀ ⟶ representative P X₁))
    (g : Fin nb → (representative P X₁ ⟶ representative P X₂))
    (c : Fin nr → Fin na → Fin nb → k)
    (H : ∀ r, Homotopy (∑ i, ∑ j, c r i j • (f i ≫ g j)) 0) (r : Fin nr) :
    Homotopy
      (∑ i, ∑ j, c r i j •
        (((forget P).mapHomologicalComplex (.up ℤ)).map (f i) ≫
          ((forget P).mapHomologicalComplex (.up ℤ)).map (g j))) 0 := by
  simpa only [Functor.map_sum,Functor.map_smul,Functor.map_comp,Functor.map_zero]
    using (forget P).mapHomotopy (H r)
end LittleFinitistic.UnderlyingRepresentatives

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedRectification ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace LittleFinitistic.SelectedRectification
open SelectedFixedDiagram ExternalTensor.Section4 RelationBasisCoefficients

public abbrev D0 := UnderlyingRepresentatives.complex P fixed.D0
public abbrev D1 := UnderlyingRepresentatives.complex P fixed.D1
public abbrev D2 := UnderlyingRepresentatives.complex P fixed.D2
public abbrev F := (UnderlyingRepresentatives.forget P).mapHomologicalComplex (.up ℤ)
public def f (a : Fin (encoding.generators+1)) : D0 ⟶ D1 := F.map (SelectedChainDiagram.fixedChain.f a)
public def g (b : Fin (encoding.generators+1)) : D1 ⟶ D2 := F.map (SelectedChainDiagram.fixedChain.g b)
public def relations (r : RelationIndex P) :
    Homotopy (relationMap (ConcreteQuadraticDiagram.quadratic P) D0 D1 D2 f g r) 0 :=
  UnderlyingRepresentatives.relationHomotopy P (encoding.generators+1) (encoding.generators+1)
    (Module.finrank ℂ (QuadraticEncoding.relationSpace P)) fixed.D0 fixed.D1 fixed.D2
    SelectedChainDiagram.fixedChain.f SelectedChainDiagram.fixedChain.g (basisCoefficient P)
    SelectedChainDiagram.fixedChain.homotopy r

/-- One explicit bimodule complex chosen before any evaluation module. -/
public def bimodule : BiComplex ℂ (QuadraticEncoding.B P) :=
  InducedRectification.total (ConcreteQuadraticDiagram.quadratic P) D0 D1 D2 f g relations

/-- The single fixed selecting complex satisfies the full rectification lemma,
including all original vertex and arrow maps, independently of Y. -/
theorem verified : ∃ lo hi : ℤ, RectificationLemma.Verified P D0 D1 D2 f g relations lo hi := by
  obtain ⟨l₀,h₀,b₀⟩ := UnderlyingRepresentatives.bounded P fixed.D0
  obtain ⟨l₁,h₁,b₁⟩ := UnderlyingRepresentatives.bounded P fixed.D1
  obtain ⟨l₂,h₂,b₂⟩ := UnderlyingRepresentatives.bounded P fixed.D2
  let lo := min l₀ (min l₁ l₂)
  let hi := max h₀ (max h₁ h₂)
  refine ⟨lo,hi,RectificationLemma.rectification P D0 D1 D2 f g relations lo hi
    (fun n hn => b₀ n ?_) (fun n hn => b₁ n ?_) (fun n hn => b₂ n ?_)
    (UnderlyingRepresentatives.projective P fixed.D0)
    (UnderlyingRepresentatives.projective P fixed.D1)
    (UnderlyingRepresentatives.projective P fixed.D2)
    (UnderlyingRepresentatives.finite P fixed.D0)
    (UnderlyingRepresentatives.finite P fixed.D1)
    (UnderlyingRepresentatives.finite P fixed.D2)⟩
  all_goals dsimp [lo,hi] at hn; omega
end LittleFinitistic.SelectedRectification

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedWindow ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedWindow
open SelectedFixedDiagram SelectedRectification

/-- A common finite support window chosen from the fixed representatives alone. -/
public structure Window where
  lo : ℤ
  hi : ℤ
  bound0 : ∀ n, n < lo ∨ hi < n → IsZero (D0.X n)
  bound1 : ∀ n, n < lo ∨ hi < n → IsZero (D1.X n)
  bound2 : ∀ n, n < lo ∨ hi < n → IsZero (D2.X n)

public instance : Nonempty Window := by
  obtain ⟨l₀,h₀,b₀⟩ := UnderlyingRepresentatives.bounded P fixed.D0
  obtain ⟨l₁,h₁,b₁⟩ := UnderlyingRepresentatives.bounded P fixed.D1
  obtain ⟨l₂,h₂,b₂⟩ := UnderlyingRepresentatives.bounded P fixed.D2
  refine ⟨⟨min l₀ (min l₁ l₂), max h₀ (max h₁ h₂), ?_, ?_, ?_⟩⟩
  · intro n hn; apply b₀ n; omega
  · intro n hn; apply b₁ n; omega
  · intro n hn; apply b₂ n; omega

public def window : Window := Classical.choice inferInstance
public abbrev lo := window.lo
public abbrev hi := window.hi

/-- Every term outside the fixed total's resulting support window is zero. -/
theorem bounded (n : ℤ) (hn : n < lo - 2 ∨ hi < n) : IsZero (bimodule.X n) :=
  InducedRectification.total_bounded (ConcreteQuadraticDiagram.quadratic P)
    D0 D1 D2 f g relations lo hi window.bound0 window.bound1 window.bound2 n hn

/-- The support choices retain the complete proved rectification certificate. -/
theorem verified : RectificationLemma.Verified P D0 D1 D2 f g relations lo hi :=
  RectificationLemma.rectification P D0 D1 D2 f g relations lo hi
    window.bound0 window.bound1 window.bound2
    (UnderlyingRepresentatives.projective P fixed.D0)
    (UnderlyingRepresentatives.projective P fixed.D1)
    (UnderlyingRepresentatives.projective P fixed.D2)
    (UnderlyingRepresentatives.finite P fixed.D0)
    (UnderlyingRepresentatives.finite P fixed.D1)
    (UnderlyingRepresentatives.finite P fixed.D2)
end LittleFinitistic.SelectedWindow

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Selected.SelectedOrdinaryAlgebra ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.SelectedOrdinaryAlgebra
open SelectedFixedDiagram QuadraticEncoding
open OrdinarySimulation

/-- A fixed support interval containing degree zero, chosen before any test module. -/
public def a : ℤ := min (SelectedWindow.lo-2) 0
public def b : ℤ := max SelectedWindow.hi 0
public def length : ℕ := (b-a).toNat

theorem a_le_zero : a ≤ 0 := min_le_right _ _
theorem b_nonneg : 0 ≤ b := le_max_right _ _
theorem endpoints : a + (length : ℤ) = b := by
  have ha := a_le_zero
  have hb := b_nonneg
  dsimp [length]
  omega

theorem support (n : ℤ) (hn : n < a ∨ b < n) :
    IsZero (SelectedRectification.bimodule.X n) := by
  apply SelectedWindow.bounded n
  dsimp [a,b] at hn
  omega

public instance term_finite (n : ℤ) :
    FiniteDimensional ℂ ((underlyingComplex (k := ℂ) SelectedRectification.bimodule).X n) :=
  SelectedWindow.verified.finite n
public instance term_projective (n : ℤ) :
    Module.Projective (B P)ᵐᵒᵖ ((underlyingRightComplex SelectedRectification.bimodule).X n) := by
  let : Projective ((underlyingRightComplex SelectedRectification.bimodule).X n) :=
    SelectedWindow.verified.projective n
  exact ModuleCat.projective_of_module_projective _

/-- The actual finite-dimensional ordinary algebra and off-diagonal bimodule. -/
public abbrev D := AlgebraD ℂ length (B P)
public abbrev O := BimoduleO SelectedRectification.bimodule a length
public abbrev X := BimoduleX SelectedRectification.bimodule a length
public instance base_finite : FiniteDimensional ℂ (B P) := QuadraticEncoding.finiteDimensional P
public instance D_finite : FiniteDimensional ℂ D := inferInstance
public instance O_finite : FiniteDimensional ℂ O := inferInstance
public instance X_finite : FiniteDimensional ℂ X := ordinary_finite _ _ _
public instance O_right_projective : Module.Projective (B P)ᵐᵒᵖ O :=
  ordinaryO_right_projective _ _ _

/-- The manuscript's one fixed square-zero algebra. No projective-dimension
conclusion is asserted here. -/
public abbrev A := TrivSqZeroExt D X
public abbrev augmentation : A →ₐ[ℂ] D := TrivSqZeroExt.fstHom ℂ D X

public instance A_finite : FiniteDimensional ℂ A :=
  inferInstanceAs (FiniteDimensional ℂ (D × X))
end LittleFinitistic.SelectedOrdinaryAlgebra

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleScalarEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (N : Type u) [AddCommGroup N] [Module k N] [Module B N] [hN : IsScalarTower k B N]
public abbrev CanonicalInput := BalancedTensor.ScalarLeftModule k B (ModuleCat.of B N)

variable (M : ModuleCat.{u} (Enveloping k B))

public def toNativeScalar : BimoduleBalancedTensor.Tensor k B M (CanonicalInput k B N) →ₗ[B]
    BimoduleBalancedTensor.Tensor k B M N where
  __ := (@BalancedTensor.mapRightTo k B (BimoduleBalancedTensor.Input k B M)
    (CanonicalInput k B N) N _ _ _ _ _ _
    _ _ _ (BalancedTensor.scalarLeftTower k B (ModuleCat.of B N)) _ _ _ hN (LinearMap.id : CanonicalInput k B N →ₗ[B] N)).toAddMonoidHom
  map_smul' b x := by
    induction x using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => rfl
    | ha x y hx hy => simp_all [smul_add]

public def fromNativeScalar : BimoduleBalancedTensor.Tensor k B M N →ₗ[B]
    BimoduleBalancedTensor.Tensor k B M (CanonicalInput k B N) where
  __ := (@BalancedTensor.mapRightTo k B (BimoduleBalancedTensor.Input k B M)
    N (CanonicalInput k B N) _ _ _ _ _ _
    _ _ _ hN _ _ _ (BalancedTensor.scalarLeftTower k B (ModuleCat.of B N)) (LinearMap.id : N →ₗ[B] CanonicalInput k B N)).toAddMonoidHom
  map_smul' b x := by
    induction x using BalancedTensor.induction_on with
    | hz => simp
    | ht m n => rfl
    | ha x y hx hy => simp_all [smul_add]

/-- Canonical restriction and the native compatible k action give the same B-valued tensor. -/
public def scalarTensorIso :
    (BimoduleBalancedTensor.functor k B (CanonicalInput k B N)).obj M ≅
      (BimoduleBalancedTensor.functor k B N).obj M where
  hom := ModuleCat.ofHom (toNativeScalar k B N M)
  inv := ModuleCat.ofHom (fromNativeScalar k B N M)
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using BalancedTensor.induction_on with
    | hz => exact (map_zero _).trans (map_zero _).symm
    | ht m n => rfl
    | ha x y hx hy =>
      exact (map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using BalancedTensor.induction_on with
    | hz => exact (map_zero _).trans (map_zero _).symm
    | ht m n => rfl
    | ha x y hx hy =>
      exact (map_add _ _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

variable {M} {M' : ModuleCat.{u} (Enveloping k B)}
theorem scalarTensor_natural (f : M ⟶ M') :
    (BimoduleBalancedTensor.functor k B (CanonicalInput k B N)).map f ≫ (scalarTensorIso k B N M').hom =
      (scalarTensorIso k B N M).hom ≫ (BimoduleBalancedTensor.functor k B N).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using BalancedTensor.induction_on with
  | hz => exact (map_zero _).trans (map_zero _).symm
  | ht m n => rfl
  | ha x y hx hy =>
    exact (map_add _ _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

/-- Exact comparison to native module evaluation with its original compatible scalar structure. -/
public def scalarEvaluationIso (P : BiComplex k B) :
    moduleEvaluation k B P (ModuleCat.of B N) ≅
      ((BimoduleBalancedTensor.functor k B N).mapHomologicalComplex (.up ℤ)).obj P :=
  HomologicalComplex.Hom.isoOfComponents (fun n => scalarTensorIso k B N (P.X n))
    (fun n m _ => (scalarTensor_natural k B N (P.d n m)).symm)
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.NativeBoundedDerived ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- Build the complete derived-tensor model from the actual native rectification, with no tensor-comparison assumption. -/
public def inducedBoundedProjective
    {A J R : Type} [Fintype A] [Fintype J] [Fintype R]
    (s : Quadratic k B (A := A) (J := J) (R := R))
    (D₀ D₁ D₂ : RightComplex B) (f : A → (D₀ ⟶ D₁)) (g : J → (D₁ ⟶ D₂))
    (H : ∀ r, Homotopy (relationMap s D₀ D₁ D₂ f g r) 0)
    (lo hi : ℤ)
    (b₀ : ∀ n, n < lo ∨ hi < n → IsZero (D₀.X n))
    (b₁ : ∀ n, n < lo ∨ hi < n → IsZero (D₁.X n))
    (b₂ : ∀ n, n < lo ∨ hi < n → IsZero (D₂.X n))
    (h₀ : ∀ n, Module.Projective Bᵐᵒᵖ (D₀.X n))
    (h₁ : ∀ n, Module.Projective Bᵐᵒᵖ (D₁.X n))
    (h₂ : ∀ n, Module.Projective Bᵐᵒᵖ (D₂.X n)) :
    BoundedProjective k B (InducedRectification.total s D₀ D₁ D₂ f g H) where
  lower := lo-2
  upper := hi
  bounded := InducedRectification.total_bounded s D₀ D₁ D₂ f g H lo hi b₀ b₁ b₂
  projective := induced_term_projective s D₀ D₁ D₂ f g H h₀ h₁ h₂

namespace BoundedProjective
variable {P : BiComplex k B} (data : BoundedProjective k B P)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]

/-- The exact native module-valued degree-zero evaluation, using the module's original compatible k action. -/
public def nativeEvaluation (N : Type u) [AddCommGroup N] [Module k N] [Module B N] [IsScalarTower k B N] :
    data.derived.obj (DerivedCategory.Q.obj (singleInput B (ModuleCat.of B N))) ≅
      DerivedCategory.Q.obj (((BimoduleBalancedTensor.functor k B N).mapHomologicalComplex (.up ℤ)).obj P) :=
  data.singleEvaluation (ModuleCat.of B N) ≪≫ DerivedCategory.Q.mapIso (scalarEvaluationIso k B N P)
end BoundedProjective
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.NativeProjectiveModel ===
section
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]

/-- Direct adapter for the boundedness and right-projectivity fields of the native fixed rectification. -/
public def nativeProjectiveModel (P : BiComplex k B) (lo hi : ℤ)
    (bounded : ∀ n, n < lo ∨ hi < n → IsZero (P.X n))
    (projective : ∀ n, CategoryTheory.Projective ((right k B P).X n)) :
    BoundedProjective k B P where
  lower := lo
  upper := hi
  bounded := bounded
  projective n := by
    let := projective n
    exact inferInstanceAs (Module.Projective Bᵐᵒᵖ ((right k B P).X n))
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleShiftColumns ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) (Z : CochainComplex (ModuleCat.{u} B) ℤ)

/-- The B-valued column has exactly the frozen signed differential on underlying elements. -/
theorem fullColumn_d (p n m : ℤ) (x : Term k B P Z p (n + -p)) :
    (((columnFunctor k B P p).obj Z).d n m).hom x =
      ((ComplexTensor.column k B (right k B P) Z p).d n m).hom x := by
  induction x using BalancedTensor.induction_on with
  | hz => exact (map_zero _).trans (map_zero _).symm
  | ht a b => rfl
  | ha a b ha hb =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ _ _).symm)

/-- The tensor shift has the Koszul sign (-1)^(s*p) on its pth column. -/
public def shiftColumnIso (s p : ℤ) :
    (columnFunctor k B P p).obj (Z⟦s⟧) ≅ ((columnFunctor k B P p).obj Z)⟦s⟧ :=
  OrdinarySimulation.integerUnitIso _ (s*p).negOnePow ≪≫
    (shiftFunctor _ (-p)).mapIso
      (((inputFunctor k B (P.X p)).mapHomologicalComplex (.up ℤ)).commShiftIso s |>.app Z) ≪≫
    (shiftFunctorComm (CochainComplex (ModuleCat.{u} B) ℤ) s (-p)).app
      (((inputFunctor k B (P.X p)).mapHomologicalComplex (.up ℤ)).obj Z)

public def shiftReindex (s a n : ℤ) :
    ((columnFunctor k B P a).obj (Z⟦s⟧)).X n ≅
      (((columnFunctor k B P a).obj Z)⟦s⟧).X n :=
  eqToIso (congrArg (fun q => ModuleCat.of B (Term k B P Z a q))
    (show n + -a + s = n + s + -a by omega))

theorem shiftColumn_hom_f (s a n : ℤ) :
    ((shiftColumnIso k B P Z s a).hom).f n =
      (s*a).negOnePow • (shiftReindex k B P Z s a n).hom := by
  simp only [shiftColumnIso, Iso.trans_hom, HomologicalComplex.comp_f]
  change ((s*a).negOnePow • 𝟙 (((columnFunctor k B P a).obj (Z⟦s⟧)).X n)) ≫ _ = _
  rw [Linear.units_smul_comp, Category.id_comp]
  congr 1
  simp only [Functor.mapIso_hom, Iso.app_hom, CochainComplex.shiftFunctor_map_f',
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    CochainComplex.shiftFunctorComm_hom_app_f]
  rfl
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleShiftHorizontal ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {P : BiComplex k B} {Z : CochainComplex (ModuleCat.{u} B) ℤ}

/-- Reindexing the unchanged input degree commutes with the original bimodule map. -/
theorem termMap_transport {a b q₁ q₂ q₃ q₄ : ℤ} (f : P.X a ⟶ P.X b)
    (h₁₂ : q₁=q₂) (h₃₄ : q₃=q₄) (h₁₃ : q₁=q₃) (h₂₄ : q₂=q₄) :
    ModuleCat.ofHom (termMap (Z := Z) (Z' := Z) f (eqToHom (congrArg Z.X h₁₂))) ≫
      eqToHom (congrArg (fun q => ModuleCat.of B (Term k B P Z b q)) h₂₄) =
    eqToHom (congrArg (fun q => ModuleCat.of B (Term k B P Z a q)) h₁₃) ≫
      ModuleCat.ofHom (termMap (Z := Z) (Z' := Z) f (eqToHom (congrArg Z.X h₃₄))) := by
  subst q₂ q₃ q₄
  simp

variable (k B P Z)

theorem horizontal_shift_reindex (s n m a b : ℤ) (h : n+1=m) (hab : a+1=b) :
    ModuleCat.ofHom (horizontalBetween k B P (Z⟦s⟧) n m a b h hab) ≫
      (shiftReindex k B P Z s b m).hom =
    (shiftReindex k B P Z s a n).hom ≫
      ModuleCat.ofHom (horizontalBetween k B P Z (n+s) (m+s) a b (by omega) hab) :=
  termMap_transport (k := k) (B := B) (P := P) (Z := Z)
    (q₁ := n + -a + s) (q₂ := m + -b + s)
    (q₃ := n+s + -a) (q₄ := m+s + -b)
    (P.d a b) (by omega) (by omega) (by omega) (by omega)

/-- The Koszul sign compensates exactly for the sign on the shifted horizontal differential. -/
theorem entry_shift (s n m a b : ℤ) (h : n+1=m) :
    ModuleCat.ofHom (entryBetween k B P (Z⟦s⟧) n m a b h) ≫
      ((shiftColumnIso k B P Z s b).hom).f m =
    ((shiftColumnIso k B P Z s a).hom).f n ≫
      (s.negOnePow • ModuleCat.ofHom (entryBetween k B P Z (n+s) (m+s) a b (by omega))) := by
  rw [shiftColumn_hom_f,shiftColumn_hom_f]
  unfold entryBetween
  split_ifs with hab
  · erw [Linear.comp_units_smul,Linear.units_smul_comp,Linear.comp_units_smul,
      smul_smul,horizontal_shift_reindex]
    congr 1
    rw [← Int.negOnePow_add]
    congr 1
    rw [← hab]
    simp [mul_add,add_comm]
  · erw [CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]
    rfl
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleShiftTotal ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
variable (P : BiComplex k B) {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable (Z : CochainComplex (ModuleCat.{u} B) ℤ)

public def shiftTermIso (s n : ℤ) :
    (total k B P p hp (Z⟦s⟧)).X n ≅ ((total k B P p hp Z)⟦s⟧).X n :=
  (LinearEquiv.piCongrRight (fun i : Fin l =>
    (HomologicalComplex.Hom.isoApp (shiftColumnIso k B P Z s (p i)) n).toLinearEquiv)).toModuleIso

@[simp] theorem shiftTerm_hom_apply (s n : ℤ)
    (x : TotalTerm k B P p (Z⟦s⟧) n) (i : Fin l) :
    (shiftTermIso k B P p hp Z s n).hom.hom x i =
      (((shiftColumnIso k B P Z s (p i)).hom).f n).hom (x i) := rfl

/-- The complete signed total commutes with every integer shift, with the actual horizontal maps. -/
public def shiftTotalIso (s : ℤ) : total k B P p hp (Z⟦s⟧) ≅ (total k B P p hp Z)⟦s⟧ :=
  HomologicalComplex.Hom.isoOfComponents (shiftTermIso k B P p hp Z s) (by
    intro n m h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j
    have hv := congrArg (fun f => f.hom (x j)) ((shiftColumnIso k B P Z s (p j)).hom.comm n m)
    have hh (i : Fin l) := congrArg (fun f => f.hom (x i))
      (entry_shift k B P Z s n m (p i) (p j) h)
    change s.negOnePow • (((total k B P p hp Z).d (n+s) (m+s)).hom
      ((shiftTermIso k B P p hp Z s n).hom.hom x) j) =
      (((shiftColumnIso k B P Z s (p j)).hom).f m).hom
        (((total k B P p hp (Z⟦s⟧)).d n m).hom x j)
    erw [total_d_apply k B P Z p hp (n+s) (m+s) (by change n+1=m at h; omega),
      total_d_apply k B P (Z⟦s⟧) p hp n m h]
    erw [map_add, map_sum, smul_add, Finset.smul_sum]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · change s.negOnePow • ((((columnFunctor k B P (p j)).obj Z).d (n+s) (m+s)).hom
          (((shiftColumnIso k B P Z s (p j)).hom.f n).hom (x j))) =
        ((shiftColumnIso k B P Z s (p j)).hom.f m).hom
          ((((columnFunctor k B P (p j)).obj (Z⟦s⟧)).d n m).hom (x j)) at hv
      exact (congrArg (s.negOnePow • ·)
        (fullColumn_d k B P Z (p j) (n+s) (m+s)
          (((shiftColumnIso k B P Z s (p j)).hom.f n).hom (x j)))).symm.trans
        (hv.trans (congrArg (((shiftColumnIso k B P Z s (p j)).hom.f m).hom)
          (fullColumn_d k B P (Z⟦s⟧) (p j) n m (x j))))
    · apply Finset.sum_congr rfl
      intro i _
      exact hh i |>.symm)
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.SignedCochainShift ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
universe u v
variable (C : Type u) [Category.{v} C] [Preadditive C]

public def signedShiftIso (a s : ℤ) :
    shiftFunctor (CochainComplex C ℤ) s ⋙ shiftFunctor _ a ≅
      shiftFunctor (CochainComplex C ℤ) a ⋙ shiftFunctor _ s :=
  OrdinarySimulation.integerUnitIso _ (a*s).negOnePow ≪≫ shiftFunctorComm _ s a

theorem signedShiftIso_hom_f (a s n : ℤ) (K : CochainComplex C ℤ) :
    ((signedShiftIso C a s).hom.app K).f n =
      (a*s).negOnePow • (K.XIsoOfEq (show n+a+s=n+s+a by omega)).hom := by
  simp [signedShiftIso,OrdinarySimulation.integerUnitIso,
    CochainComplex.shiftFunctorComm_hom_app_f, HomologicalComplex.XIsoOfEq]
  congr 1

/-- The standard signed commutation structure for a cochain shift. -/
public abbrev signedShiftComm (a : ℤ) : (shiftFunctor (CochainComplex C ℤ) a).CommShift ℤ where
  commShiftIso s := signedShiftIso C a s
  commShiftIso_zero := by
    ext K n
    simp [signedShiftIso_hom_f,Functor.CommShift.isoZero,
      CochainComplex.shiftFunctorZero_hom_app_f,CochainComplex.shiftFunctorZero_inv_app_f,
      HomologicalComplex.XIsoOfEq]
    dsimp [eqToIso]
    exact (eqToHom_trans _ _).symm
  commShiftIso_add s t := by
    ext K n
    simp only [signedShiftIso_hom_f, Functor.CommShift.isoAdd_hom_app,
      CochainComplex.shiftFunctorAdd_hom_app_f, CochainComplex.shiftFunctorAdd_inv_app_f,
      CochainComplex.shiftFunctor_map_f', HomologicalComplex.XIsoOfEq, mul_add,
      HomologicalComplex.comp_f, Functor.comp_obj]
    refine (?_ :
      (a * s + a * t).negOnePow • eqToHom (show K.X (n + a + (s + t)) = K.X (n + (s + t) + a) by congr 1; omega) =
      eqToHom (show K.X (n + a + (s + t)) = K.X (n + a + t + s) by congr 1; omega) ≫
      ((a * t).negOnePow • eqToHom (show K.X (n + a + t + s) = K.X (n + t + a + s) by congr 1; omega)) ≫
      ((a * s).negOnePow • eqToHom (show K.X (n + t + a + s) = K.X (n + t + s + a) by congr 1; omega)) ≫
      eqToHom (show K.X (n + t + s + a) = K.X (n + (s + t) + a) by congr 1; omega))
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, ← Int.negOnePow_add, eqToHom_trans]
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleShiftCoherence ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
local instance signedShift (a : ℤ) :
    (shiftFunctor (CochainComplex (ModuleCat.{u} B) ℤ) a).CommShift ℤ :=
  signedShiftComm (ModuleCat.{u} B) a

public instance columnCommShift (P : BiComplex k B) (a : ℤ) :
    (columnFunctor k B P a).CommShift ℤ := by unfold columnFunctor; infer_instance

variable (P : BiComplex k B)

theorem column_commShiftIso_eq (Z : CochainComplex (ModuleCat.{u} B) ℤ) (s a : ℤ) :
    ((columnFunctor k B P a).commShiftIso s).app Z = shiftColumnIso k B P Z s a := by
  apply Iso.ext
  apply HomologicalComplex.Hom.ext
  funext n
  rw [shiftColumn_hom_f]
  simp only [Iso.app_hom,columnFunctor,Functor.commShiftIso_comp_hom_app,
    HomologicalComplex.comp_f,CochainComplex.shiftFunctor_map_f',
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
  change ((signedShiftIso (ModuleCat.{u} B) (-a) s).hom.app
    (((inputFunctor k B (P.X a)).mapHomologicalComplex (.up ℤ)).obj Z)).f n = _
  rw [signedShiftIso_hom_f]
  simp [shiftReindex,HomologicalComplex.XIsoOfEq,mul_comm]
  rfl

variable {Z Z' : CochainComplex (ModuleCat.{u} B) ℤ}

theorem fullColumn_map (f : Z ⟶ Z') (a n : ℤ) (x : Term k B P Z a (n + -a)) :
    (((columnFunctor k B P a).map f).f n).hom x =
      ComplexTensor.inputMap k B (right k B P) f a (n + -a) x := by
  induction x using BalancedTensor.induction_on with
  | hz => exact (map_zero _).trans (map_zero _).symm
  | ht m y => rfl
  | ha x y hx hy =>
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ _ _).symm)

variable {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)

theorem functor_map_component (f : Z ⟶ Z') (n : ℤ)
    (x : TotalTerm k B P p Z n) (i : Fin l) :
    (((functor k B P p hp).map f).f n).hom x i =
      (((columnFunctor k B P (p i)).map f).f n).hom (x i) := by
  change ((ComplexTensor.finiteTotalMap k B (right k B P) p hp f).f n).hom x i = _
  erw [ComplexTensor.finiteTotalMap_apply]
  exact (fullColumn_map k B P f (p i) n (x i)).symm

@[simp] theorem shiftTotal_hom_apply (Z : CochainComplex (ModuleCat.{u} B) ℤ) (s n : ℤ)
    (x : TotalTerm k B P p (Z⟦s⟧) n) (i : Fin l) :
    (((shiftTotalIso k B P p hp Z s).hom).f n).hom x i =
      (((shiftColumnIso k B P Z s (p i)).hom).f n).hom (x i) := rfl

/-- Naturality of the full tensor shift, in every input complex and chain map. -/
public def shiftIso (s : ℤ) : shiftFunctor _ s ⋙ functor k B P p hp ≅
    functor k B P p hp ⋙ shiftFunctor _ s :=
  NatIso.ofComponents (fun Z => shiftTotalIso k B P p hp Z s) (by
    intro Z Z' f
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    have h := congrArg (fun g => (g.f n).hom (x i))
      (((columnFunctor k B P (p i)).commShiftIso s).hom.naturality f)
    simp only [← Iso.app_hom,column_commShiftIso_eq] at h
    change (((shiftColumnIso k B P Z' s (p i)).hom).f n).hom
        ((((functor k B P p hp).map ((shiftFunctor _ s).map f)).f n).hom x i) =
      (((functor k B P p hp).map f).f (n+s)).hom
        (((shiftTotalIso k B P p hp Z s).hom.f n).hom x) i
    erw [functor_map_component,functor_map_component,shiftTotal_hom_apply]
    simp only [Functor.comp_map,Functor.comp_obj,HomologicalComplex.comp_f,ModuleCat.hom_comp,
      CochainComplex.shiftFunctor_map_f'] at h
    convert h using 1 <;> rfl)

theorem total_transport_apply (Z : CochainComplex (ModuleCat.{u} B) ℤ)
    (n m : ℤ) (h : n = m) (x : TotalTerm k B P p Z n) (i : Fin l) :
    ((eqToHom (congrArg (fun q => (total k B P p hp Z).X q) h)).hom x) i =
      (eqToHom (congrArg (fun q => ((columnFunctor k B P (p i)).obj Z).X q) h)).hom (x i) := by
  subst m
  rfl

@[simp] theorem shiftIso_apply (Z : CochainComplex (ModuleCat.{u} B) ℤ) (s n : ℤ)
    (x : TotalTerm k B P p (Z⟦s⟧) n) (i : Fin l) :
    (((shiftIso k B P p hp s).hom.app Z).f n).hom x i =
      (((shiftColumnIso k B P Z s (p i)).hom).f n).hom (x i) := rfl

theorem shiftZero_inv_component (Z : CochainComplex (ModuleCat.{u} B) ℤ)
    (n : ℤ) (x : TotalTerm k B P p Z n) (i : Fin l) :
    (((shiftFunctorZero (CochainComplex (ModuleCat.{u} B) ℤ) ℤ).inv.app
      ((functor k B P p hp).obj Z)).f n).hom x i =
    (((shiftFunctorZero (CochainComplex (ModuleCat.{u} B) ℤ) ℤ).inv.app
      ((columnFunctor k B P (p i)).obj Z)).f n).hom (x i) := by
  convert total_transport_apply k B P p hp Z n (n+0) (by omega) x i using 1
  rfl

theorem shiftAdd_inv_component (Z : CochainComplex (ModuleCat.{u} B) ℤ)
    (s t n : ℤ) (x : TotalTerm k B P p Z (n+t+s)) (i : Fin l) :
    (((shiftFunctorAdd (CochainComplex (ModuleCat.{u} B) ℤ) s t).inv.app
      ((functor k B P p hp).obj Z)).f n).hom x i =
    (((shiftFunctorAdd (CochainComplex (ModuleCat.{u} B) ℤ) s t).inv.app
      ((columnFunctor k B P (p i)).obj Z)).f n).hom (x i) := by
  convert total_transport_apply k B P p hp Z (n+t+s) (n+(s+t)) (by omega) x i using 1
  rfl

/-- All integer shifts satisfy zero and addition coherence for the actual tensor endofunctor. -/
public instance commShift : (functor k B P p hp).CommShift ℤ where
  commShiftIso := shiftIso k B P p hp
  commShiftIso_zero := by
    ext Z n x
    funext i
    have h := congrArg (fun e => ((e.hom.app Z).f n).hom (x i))
      ((columnFunctor k B P (p i)).commShiftIso_zero ℤ)
    simp only [← Iso.app_hom,column_commShiftIso_eq] at h
    simp only [Iso.app_hom,Functor.CommShift.isoZero_hom_app, HomologicalComplex.comp_f,
      ModuleCat.hom_comp, LinearMap.comp_apply] at h ⊢
    have hc := shiftZero_inv_component k B P p hp Z n
      ((((functor k B P p hp).map ((shiftFunctorZero _ ℤ).hom.app Z)).f n).hom x) i
    have hf := functor_map_component k B P p hp ((shiftFunctorZero _ ℤ).hom.app Z) n x i
    have he := hc.trans (congrArg (fun y =>
      (((shiftFunctorZero (CochainComplex (ModuleCat.{u} B) ℤ) ℤ).inv.app
        ((columnFunctor k B P (p i)).obj Z)).f n).hom y) hf)
    exact h.trans he.symm
  commShiftIso_add s t := by
    ext Z n x
    funext i
    have h := congrArg (fun e => ((e.hom.app Z).f n).hom (x i))
      ((columnFunctor k B P (p i)).commShiftIso_add s t)
    simp only [← Iso.app_hom,column_commShiftIso_eq] at h
    simp only [Iso.app_hom,Functor.CommShift.isoAdd_hom_app, HomologicalComplex.comp_f,
      ModuleCat.hom_comp, LinearMap.comp_apply,CochainComplex.shiftFunctor_map_f'] at h ⊢
    simp only [← Iso.app_hom,column_commShiftIso_eq] at h
    let y := ((((functor k B P p hp).map ((shiftFunctorAdd _ s t).hom.app Z)).f n).hom x)
    let z := (((shiftIso k B P p hp t).hom.app (Z⟦s⟧)).f n).hom y
    have hf := functor_map_component k B P p hp ((shiftFunctorAdd _ s t).hom.app Z) n x i
    have ht := shiftIso_apply k B P p hp (Z⟦s⟧) t n y i
    have hs := shiftIso_apply k B P p hp Z s (n+t) z i
    have ht' := ht.trans (congrArg (fun w => ((shiftColumnIso k B P (Z⟦s⟧) t (p i)).hom.f n).hom w) hf)
    have hs' := hs.trans (congrArg (fun w => ((shiftColumnIso k B P Z s (p i)).hom.f (n+t)).hom w) ht')
    have hc := shiftAdd_inv_component k B P p hp Z s t n
      ((((shiftIso k B P p hp s).hom.app Z).f (n+t)).hom z) i
    have he := hc.trans (congrArg (fun w =>
      (((shiftFunctorAdd (CochainComplex (ModuleCat.{u} B) ℤ) s t).inv.app
        ((columnFunctor k B P (p i)).obj Z)).f n).hom w) hs')
    exact h.trans he.symm
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Bimodule.BimoduleDerivedShift ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal
open ExternalTensor.Section4
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]
section Finite
variable (P : BiComplex k B) {l : ℕ} (p : Fin l → ℤ) (hp : StrictMono p)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]
variable [∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) (p i))]

/-- The proved total-complex shift structure descends through the native derived localization. -/
public instance derived_commShift : (derived k B P p hp).CommShift ℤ := by
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} B) (.up ℤ))
      (functor k B P p hp ⋙ DerivedCategory.Q) (derived k B P p hp) :=
    ⟨derivedComparison k B P p hp⟩
  exact Functor.commShiftOfLocalization DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} B) (.up ℤ)) ℤ
    (functor k B P p hp ⋙ DerivedCategory.Q) (derived k B P p hp)
end Finite

namespace BoundedProjective
variable {k B} {P : BiComplex k B} (data : BoundedProjective k B P)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]

public instance commShift : data.derived.CommShift ℤ := by
  letI : ∀ i, Module.Projective Bᵐᵒᵖ (ComplexTensor.rightTerm k B (right k B P) (data.degrees i)) :=
    fun i => data.projective (data.degrees i)
  exact BimoduleTotal.derived_commShift k B P data.degrees
    (intervalDegrees_strictMono data.lower data.upper)

/-- Full left B-valued derived tensor commutes with every integer shift. -/
public def shiftComparison (s : ℤ) : shiftFunctor _ s ⋙ data.derived ≅ data.derived ⋙ shiftFunctor _ s :=
  data.derived.commShiftIso s
end BoundedProjective
end LittleFinitistic.BimoduleTotal

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Localization.NativeSingleEvaluation ===
section
namespace OAI
noncomputable section
open CategoryTheory
namespace LittleFinitistic.BimoduleTotal.BoundedProjective
open ExternalTensor.Section4
universe u
variable {k B : Type u} [Field k] [Ring B] [Algebra k B]
variable {P : BiComplex k B} (data : BoundedProjective k B P)
variable [HasDerivedCategory.{u+1} (ModuleCat.{u} B)]

/-- Native degree-zero module embedding, with the module's original compatible scalar action. -/
public def nativeSingleEvaluation (N : Type u) [AddCommGroup N] [Module k N] [Module B N]
    [IsScalarTower k B N] :
    data.derived.obj ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B N)) ≅
      DerivedCategory.Q.obj (((BimoduleBalancedTensor.functor k B N).mapHomologicalComplex (.up ℤ)).obj P) :=
  data.nativeEvaluation N
end LittleFinitistic.BimoduleTotal.BoundedProjective

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexHomology ===
section
namespace OAI
noncomputable section
open CategoryTheory HomologicalComplex
namespace LittleFinitistic.VertexHomology
universe u
variable {A B : Type u} [Ring A] [Ring B]
variable (β : B →+* A) (e : A) (he : e*e=e) (hc : ∀ b, e*β b=β b*e)

include he

/-- Actual vertex projection preserves homology, because it preserves the
short exact sequences already proved in VertexFunctor. -/
theorem preservesHomology : (VertexFunctor.functor β e hc).PreservesHomology :=
  ((Functor.exact_tfae (VertexFunctor.functor β e hc)).out 0 2).1
    (VertexFunctor.map_shortExact β e he hc)

/-- Homology of the actual vertex complex is the actual vertex of module homology. -/
public def iso (X : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    (((VertexFunctor.functor β e hc).mapHomologicalComplex (.up ℤ)).obj X).homology n ≅
      (VertexFunctor.functor β e hc).obj (X.homology n) := by
  letI := preservesHomology β e he hc
  exact (X.sc n).mapHomologyIso (VertexFunctor.functor β e hc)

/-- This comparison respects every natural transformation of the vertex functors,
so it retains the algebra arrow actions as well as the vertex vector spaces. -/
theorem natural (e' : A) (he' : e'*e'=e') (hc' : ∀ b, e'*β b=β b*e')
    (τ : VertexFunctor.functor β e hc ⟶ VertexFunctor.functor β e' hc')
    (X : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app X) n ≫
      (iso β e' he' hc' X n).hom =
    (iso β e he hc X n).hom ≫ τ.app (X.homology n) := by
  let := preservesHomology β e he hc
  let := preservesHomology β e' he' hc'
  have h := ShortComplex.homologyMap_mapNatTrans (X.sc n) τ
  change homologyMap ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app X) n =
    (iso β e he hc X n).hom ≫ τ.app (X.homology n) ≫
      (iso β e' he' hc' X n).inv at h
  rw [h]
  simp
end LittleFinitistic.VertexHomology

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.VertexDecomposition ===
section
namespace OAI
noncomputable section
namespace LittleFinitistic.VertexDecomposition
universe u v
variable {k A : Type u} [Field k] [Ring A] [Algebra k A] {n : ℕ}
variable (D : DirectedBound.DirectedSystem k A n)
variable (M : Type v) [AddCommGroup M] [Module k M] [Module A M]
  [IsScalarTower k A M]

public abbrev Space (i : Fin n) := IdempotentTensor.leftSpace (k := k) (D.e i) M

/-- Projection onto an actual vertex subspace. -/
public def project (i : Fin n) : M →ₗ[k] Space D M i where
  toFun x := ⟨D.e i • x, by
    change D.e i • (D.e i • x) = D.e i • x
    rw [← mul_smul, D.idem]⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' c x := Subtype.ext (smul_comm _ _ _)

/-- A module decomposes into its actual vertex subspaces. This is a vector-space
isomorphism; off-diagonal arrows act between its factors. -/
public def equiv : M ≃ₗ[k] ((i : Fin n) → Space D M i) where
  toFun x i := project D M i x
  invFun x := ∑ i, (x i).val
  map_add' x y := by funext i; exact (project D M i).map_add x y
  map_smul' c x := by funext i; exact (project D M i).map_smul c x
  left_inv x := by
    change ∑ i, D.e i • x = x
    rw [← Finset.sum_smul, D.complete, one_smul]
  right_inv x := by
    funext i
    apply Subtype.ext
    change D.e i • (∑ j, (x j).val) = (x i).val
    rw [Finset.smul_sum]
    rw [Finset.sum_eq_single i]
    · exact (x i).property
    · intro j _ hji
      rw [← (x j).property, ← mul_smul, D.orthogonal i j (Ne.symm hji), zero_smul]
    · simp

@[simp] theorem equiv_apply (x : M) (i : Fin n) :
    equiv D M x i = project D M i x := rfl

@[simp] theorem equiv_symm_apply (x : (i : Fin n) → Space D M i) :
    (equiv D M).symm x = ∑ i, (x i).val := rfl

lemma project_self (i : Fin n) (x : Space D M i) : project D M i x.val = x :=
  Subtype.ext x.property

lemma project_other (i j : Fin n) (hij : i ≠ j) (x : Space D M j) :
    project D M i x.val = 0 := by
  apply Subtype.ext
  change D.e i • x.val = 0
  rw [← x.property, ← mul_smul, D.orthogonal i j hij, zero_smul]
end LittleFinitistic.VertexDecomposition

end

end OAI
end

-- === MOD: OAI.Algebra.Finitistic.Rectification.LeftVertexHomology ===
section
namespace OAI
noncomputable section
open CategoryTheory HomologicalComplex
namespace LittleFinitistic.LeftVertexHomology
universe u
variable (k B : Type u) [Field k] [Ring B] [Algebra k B]

lemma scalar_commute (e : B) (c : k) : e * algebraMap k B c = algebraMap k B c * e :=
  (Algebra.commutes c e).symm

/-- The actual left vertex functor from B-modules to k-vector spaces. -/
public abbrev vertex (e : B) : ModuleCat.{u} B ⥤ ModuleCat.{u} k :=
  VertexFunctor.functor (algebraMap k B) e (scalar_commute k B e)

/-- Arrow action is a natural transformation between the actual vertex functors. -/
public def arrow (ei ej a : B) (ha : ej*a=a) : vertex k B ei ⟶ vertex k B ej where
  app M := ModuleCat.ofHom {
    toFun := fun x => ⟨a • (x.val : M), by
      rw [VertexFunctor.mem_fixed]
      rw [← mul_smul, ha]⟩
    map_add' := fun x y => Subtype.ext (smul_add _ _ _)
    map_smul' := fun c x => by
      apply Subtype.ext
      change a • (algebraMap k B c • (x.val : M)) =
        algebraMap k B c • (a • (x.val : M))
      rw [← mul_smul, ← mul_smul, scalar_commute] }
  naturality M M' f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (f.hom.map_smul a x.val).symm

public instance scalarTower (M : ModuleCat.{u} B) :
    IsScalarTower k B ((ModuleCat.restrictScalars (algebraMap k B)).obj M) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

/-- Identify the vertex functor with the actual fixed subspace of scalar restriction. -/
public def spaceEquiv (e : B) (M : ModuleCat.{u} B) :
    (vertex k B e).obj M ≃ₗ[k]
      IdempotentTensor.leftSpace (k := k) e ((ModuleCat.restrictScalars (algebraMap k B)).obj M) where
  toFun x := ⟨x.val, (VertexFunctor.mem_fixed _ _ _ M x.val).1 x.property⟩
  invFun x := ⟨x.val, (VertexFunctor.mem_fixed _ _ _ M x.val).2 x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Actual vertex homology, identified with the actual subspace of module homology. -/
public def homologyEquiv (e : B) (he : e*e=e)
    (X : CochainComplex (ModuleCat.{u} B) ℤ) (n : ℤ) :
    (((vertex k B e).mapHomologicalComplex (.up ℤ)).obj X).homology n ≃ₗ[k]
      IdempotentTensor.leftSpace (k := k) e
        ((ModuleCat.restrictScalars (algebraMap k B)).obj (X.homology n)) :=
  (VertexHomology.iso (algebraMap k B) e he (scalar_commute k B e) X n).toLinearEquiv.trans
    (spaceEquiv k B e (X.homology n))

/-- Cohomology comparison retains the original arrow action, not only dimensions. -/
theorem arrow_homology (ei ej a : B) (hi : ei*ei=ei) (hj : ej*ej=ej) (ha : ej*a=a)
    (X : CochainComplex (ModuleCat.{u} B) ℤ) (n : ℤ) :
    homologyMap ((NatTrans.mapHomologicalComplex (arrow k B ei ej a ha) (.up ℤ)).app X) n ≫
      (VertexHomology.iso (algebraMap k B) ej hj (scalar_commute k B ej) X n).hom =
    (VertexHomology.iso (algebraMap k B) ei hi (scalar_commute k B ei) X n).hom ≫
      (arrow k B ei ej a ha).app (X.homology n) :=
  VertexHomology.natural (algebraMap k B) ei hi (scalar_commute k B ei)
    ej hj (scalar_commute k B ej) _ X n
end LittleFinitistic.LeftVertexHomology

end

end OAI
end

namespace OAI.Finitistic
noncomputable section
open scoped TensorProduct
open CategoryTheory
public def _milestoneProp_6 : Prop := ∀ {A B : Type} [Ring A] [Ring B] (β : B →+* A) (e : A) (_ : e * e = e) (hc : ∀ b, e * β b = β b * e), (OAI.LittleFinitistic.VertexFunctor.functor β e hc).PreservesHomology
end
end OAI.Finitistic

namespace OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.Finitistic._milestoneProp_6
def H2 : Prop := OAI.Finitistic._milestoneProp_1 → OAI.Finitistic._milestoneProp_2 → OAI.Finitistic._milestoneProp_3 → OAI.Finitistic._milestoneProp_4 → OAI.Finitistic._milestoneProp_5 → OAI.Finitistic._milestoneProp_6 → ∃ (K : Type) (_ : CommRing K) (A : Type) (_ : Ring A) (_ : Algebra K A), IsNoetherianRing K ∧ ringKrullDim K < ⊤ ∧ Module.Finite K A ∧ OMA.S_mo_438166.littleFinitisticDimension A = ⊤
theorem main : H1 → H2 → OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h hm1 hm2 hm3 hm4 hm5 => h hm1 hm2 hm3 hm4 hm5 hk
end OMA.R_mo_438166_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
