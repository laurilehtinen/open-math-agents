import OMAReductions.R_RiemannZetaValues_irrational_odd_R3_H2_R1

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

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.Matrices ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Function Matrix
variable {R S α β γ : Type*} {b : Bound} {m n k : ℕ}
namespace Series
variable [CommRing R]
section
variable [Finite α] [Finite β] [Finite γ] [DecidableEq α]
public abbrev toMatrix :
    (TWords R α n →ₗ[R] TWords R β m) ≃ₗ[R] Matrix (Word β m) (Word α n) R :=
  LinearMap.toMatrix (basis R α n) (basis R β m)
variable (f : TWords R α n →ₗ[R] TWords R β m)
theorem toMatrix_apply (v : Word β m) (w : Word α n) :
    toMatrix f v w = f (W w) v := by
  simp [toMatrix, LinearMap.toMatrix_apply]
theorem toMatrix_mulVec (x : TWords R α n) :
    toMatrix f *ᵥ x.coeff = (f x).coeff := by
  simpa using LinearMap.toMatrix_mulVec_equivFun (basis R α n) (basis R β m) f x
theorem toMatrix_ofFn (x : Word α n → R) :
    toMatrix f *ᵥ x = (f (ofFn x)).coeff :=
  toMatrix_mulVec _ _
theorem toMatrix_comp [DecidableEq β] (g : TWords R β m →ₗ[R] TWords R γ k) :
    toMatrix (g.comp f) = toMatrix g * toMatrix f :=
  LinearMap.toMatrix_comp ..
theorem toMatrix_id :
    toMatrix (LinearMap.id : TWords R α n →ₗ[R] TWords R α n) = 1 := LinearMap.toMatrix_id _
theorem isUnit_toMatrix (g : TWords R α n →ₗ[R] TWords R α n) :
    IsUnit (toMatrix g) ↔ Bijective g :=
  (LinearMap.isUnit_toMatrix_iff _).trans (Module.End.isUnit_iff _)
theorem toMatrix_symm_apply (A : Matrix (Word β m) (Word α n) R) (x : TWords R α n) :
    toMatrix.symm A x = ofFn (A *ᵥ x.coeff) := by
  apply coeff_injective
  rw [← toMatrix_mulVec, LinearEquiv.apply_symm_apply]
theorem toMatrix_map_iff [CommRing S] (g : TWords S α n →ₗ[S] TWords S β m)
    (φ : R →+* S) :
    (toMatrix f).map φ = toMatrix g ↔
      ∀ x, map φ (f x) = g (map φ x) := by
  constructor
  · intro h x
    induction x using Series.induction with
    | zero => simp
    | add _ _ i j => simp [i, j]
    | smul _ _ i => simp only [map_smul_coeff, map_smul, i]
    | word l hl =>
      apply Series.ext; intro q hq
      rw [map_W, map_apply]
      simpa [toMatrix_apply] using Matrix.ext_iff.mpr h ⟨q, hq⟩ ⟨l, hl⟩
  · intro h
    ext v w
    rw [Matrix.map_apply, toMatrix_apply, toMatrix_apply, ← map_apply, h, map_W]
public abbrev toGL (e : TWords R α n ≃ₗ[R] TWords R α n) : GL (Word α n) R :=
  LinearEquiv.toGL (basis R α n) (basis R α n) e
variable (e d : TWords R α n ≃ₗ[R] TWords R α n)
theorem toGL_val : (toGL e).val = toMatrix e.toLinearMap := rfl
theorem toGL_symm : toGL e.symm = (toGL e)⁻¹ := LinearEquiv.toGL_symm ..
theorem toGL_refl :
    toGL (.refl R (TWords R α n)) = 1 := LinearEquiv.toGL_refl _
theorem toGL_trans : toGL (e.trans d) = toGL d * toGL e :=
  LinearEquiv.toGL_trans _ _ _ e d
theorem toGL_map_iff [CommRing S] (e' : TWords S α n ≃ₗ[S] TWords S α n)
    (φ : R →+* S) :
    GeneralLinearGroup.map φ (toGL e) = toGL e' ↔
      ∀ x, map φ (e x) = e' (map φ x) :=
  Units.ext_iff.trans (toMatrix_map_iff e.toLinearMap e'.toLinearMap φ)
theorem toMatrix_triangular_iff :
    (∀ v w, v.val.length < w.val.length → toMatrix f v w = 0) ↔
      (∀ x i, x.OrderGE i → (f x).OrderGE i) := by
  constructor
  · intro h x i hx v hv
    rw [← sum_W x, map_sum, sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [map_smul, smul_apply]
    by_cases hw : w.val.length < i
    · rw [hx _ hw, zero_smul]
    by_cases hm : v.length ≤ m
    · rw [← toMatrix_apply f ⟨v, hm⟩ w, h _ _ (hv.trans_le (not_lt.mp hw)), smul_zero]
    · rw [apply_of_length_gt _ (not_le.mp hm), smul_zero]
  · intro h v w hvw
    rw [toMatrix_apply]
    exact h _ _ (orderGE_W _) _ hvw
end
theorem OrderGE.mul_append {f g : Series R α b} {l q : List α}
    (hf : f.OrderGE l.length) (hg : g.OrderGE q.length)
    (h : b.Allows (l ++ q).length) :
    (f * g) (l ++ q) = f l * g q := by
  rw [mul_apply _ _ h, sum_splits]
  rw [Finset.sum_eq_single_of_mem l.length (by simp)]
  · simp
  · intro i hi hne
    simp only [Finset.mem_range, List.length_append] at hi
    rcases lt_or_gt_of_ne hne with hi' | hi'
    · rw [hf _ (by rw [List.length_take]; omega), zero_mul]
    · rw [hg _ (by rw [List.length_drop, List.length_append]; omega), mul_zero]
theorem OrderGE.leading_mul_left {f : Series R α b} {l : List α}
    (hf : f.OrderGE l.length) (g : Series R α b) :
    (g * f) l = aug g * f l := by
  by_cases h : b.Allows l.length
  · exact OrderGE.mul_append (l := []) (orderGE_zero _) hf h
  · rw [apply_long _ h, apply_long _ h, mul_zero]
theorem OrderGE.leading_mul_right {f : Series R α b} {l : List α}
    (hf : f.OrderGE l.length) (g : Series R α b) :
    (f * g) l = f l * aug g := by
  by_cases h : b.Allows l.length
  · simpa [aug_apply] using hf.mul_append (q := []) (orderGE_zero g) (by simpa)
  · rw [apply_long _ h, apply_long _ h, zero_mul]
theorem mul_single_letter (f g : Series R α b) (i : α) :
    (f * g) [i] = aug f * g [i] + f [i] * aug g := by
  by_cases h : b.Allows [i].length
  · simp [mul_apply _ _ h, sum_splits_cons, aug_apply]
  · simp [apply_long _ h]
theorem prod_leading {x : α → Series R β b} (hx : ∀ i, aug (x i) = 0)
    {l : List α} {q : List β} (he : q.length = l.length)
    (hq : b.Allows q.length) :
    (l.map x).prod q = (List.zipWith (fun j i => x i [j]) q l).prod := by
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    simp only [List.map_cons, List.prod_cons, List.zipWith_cons_cons]
    rw [← ih he (hq.mono (by simp))]
    exact OrderGE.mul_append (l := [j]) (orderGE_one.mpr (hx _))
      (he.symm ▸ orderGE_prod hx l) hq
section
variable [Finite α] (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
theorem subst_leading {l : List α} {q : List β} (he : q.length = l.length)
    (hq : b.Allows q.length) :
    subst x hx (W l) q = (List.zipWith (fun j i => x i [j]) q l).prod := by
  rw [subst_W, prod_leading hx he hq]
end
theorem prod_triangle [DecidableEq α]
    {x : α → Series R α b} (hx : ∀ i, aug (x i) = 0)
    {r : R} (hd : b.Allows 1 → ∀ j i, x i [j] = if j = i then r else 0)
    {l q : List α} (he : q.length ≤ l.length) (hq : b.Allows q.length) :
    (l.map x).prod q = if q = l then r ^ l.length else 0 := by
  rcases he.lt_or_eq with he | he
  · rw [orderGE_prod hx l q he, if_neg (by rintro rfl; exact lt_irrefl _ he)]
  rw [prod_leading hx he hq]
  induction l generalizing q with
  | nil => cases q <;> simp_all
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    rw [List.zipWith_cons_cons, List.prod_cons, hd (hq.mono (by simp))]
    rw [ih he.le (hq.mono (by simp)) he]
    by_cases h : j = i <;> simp [h, pow_succ']
theorem subst_single [Fintype α]
    (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (j : β) :
    subst x hx f [j] = ∑ i, x i [j] * f [i] := by
  have ht (i : α) : aug (tail i f) = f [i] := tail_apply i f []
  conv_lhs => rw [← split_tail f]
  simp [mul_single_letter, hx, ht]
theorem bijective_subst_id_linear [DecidableEq α] [Finite α]
    (x : α → TWords R α n) (hx : ∀ i, aug (x i) = 0)
    (hd : 1 ≤ n → ∀ j i, x i [j] = if j = i then 1 else 0) :
    Bijective (subst x hx) := by
  apply (isUnit_toMatrix (subst x hx).toLinearMap).mp
  apply BlockUnitriangular.isUnit (b := fun w => OrderDual.toDual w.val.length)
  intro v w hvw
  rw [toMatrix_apply, AlgHom.toLinearMap_apply, subst_W, Matrix.one_apply]
  rw [prod_triangle hx hd (le_of_not_gt hvw) v.isLe]
  simp [BWord.ext_iff]
section
variable [Fintype α] [Finite β] [DecidableEq β]
private theorem bijective_subst_comp
    (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (y : β → TWords R α n) (hy : ∀ i, aug (y i) = 0)
    (h : 1 ≤ n →
      Matrix.of (fun j i => x i [j]) * Matrix.of (fun j i => y i [j]) = 1) :
    Bijective (subst x hx ∘ subst y hy) := by
  simp only [Function.comp_def, subst_subst]
  apply bijective_subst_id_linear
  intro hn j i
  rw [subst_single, ← Matrix.one_apply, ← h hn]
  rfl
end
theorem bijective_subst [Fintype α] [Finite β]
    (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (h : 1 ≤ n → Bijective (Matrix.of (fun j i => x i [j])).mulVec) :
    Bijective (subst x hx) := by
  classical
  let := Fintype.ofFinite β
  let M := Matrix.of (fun j i => x i [j])
  obtain ⟨N, hN⟩ : ∃ N : Matrix α β R, 1 ≤ n → M * N = 1 ∧ N * M = 1 := by
    by_cases hn : 1 ≤ n
    · have hM : Bijective M.mulVec := h hn
      obtain ⟨N,hN⟩ := mulVec_surjective_iff_exists_right_inverse.mp hM.2
      refine ⟨N, fun _ => ⟨hN, Matrix.ext_of_mulVec_single fun i => hM.1 ?_⟩⟩
      rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hN, Matrix.one_mul, Matrix.mul_one]
    · exact ⟨0, fun h => (hn h).elim⟩
  let y (j : β) : TWords R α n := ∑ i, N i j • X i
  have hy : ∀ j, aug (y j) = 0 := by simp [y]
  have hy' (hn : 1 ≤ n) : Matrix.of (fun i j => y j [i]) = N := by
    ext; simp [y, hn]
  constructor
  · exact (bijective_subst_comp y hy x hx (fun hn => by rw [hy' hn]; exact (hN hn).2)).1.of_comp
  · exact (bijective_subst_comp x hx y hy (fun hn => by rw [hy' hn]; exact (hN hn).1)).2.of_comp
section
variable [Finite α] [DecidableEq α]
public abbrev leftMatrix : TWords R α n →ₐ[R] Matrix (Word α n) (Word α n) R :=
  Algebra.leftMulMatrix (basis R α n)
variable (f : TWords R α n)
theorem leftMatrix_eq : leftMatrix f = toMatrix (LinearMap.mulLeft R f) := rfl
theorem leftMatrix_apply (v w : Word α n) :
    leftMatrix f v w = (f * W w : TWords R α n) v :=
  toMatrix_apply (LinearMap.mulLeft R f) _ _
theorem leftMatrix_mulVec (g : TWords R α n) :
    leftMatrix f *ᵥ g.coeff = (f * g).coeff :=
  toMatrix_mulVec (LinearMap.mulLeft R f) _
theorem map_leftMatrix [CommRing S] (φ : R →+* S) :
    (leftMatrix f).map φ = leftMatrix (map φ f) := by
  ext; simp [leftMatrix_apply, ← map_apply]
theorem blockUnitriangular_leftMatrix (hf : aug f = 1) :
    (leftMatrix f).BlockUnitriangular (fun w => OrderDual.toDual w.val.length) := by
  intro v w h
  rw [leftMatrix_apply,
      ((orderGE_W (R := R) w.val).mono (le_of_not_gt h)).leading_mul_left]
  simp [hf, Matrix.one_apply, BWord.ext_iff, eq_comm]
end
end Series
open Series
variable {C : Type*} [TopologicalSpace C] [CommRing R]
theorem PathSeries.app_trans_single (s : PathSeries C R β n)
    {x y z : C} (p : πpath x y) (q : πpath y z) (j : β) :
    s.app (p.trans q) [j] = s.app p [j] + s.app q [j] := by
  simp [mul_single_letter]
namespace PathBasis
section
variable (b : PathBasis C α) (s : PathSeries C R β n)
public def firstMatrix (x : C) : Matrix β α R :=
  Matrix.of (fun j i => s.app (b.gen x i) [j])
theorem firstMatrix_change_point (x y : C) :
    b.firstMatrix s x = b.firstMatrix s y := by
  ext j i
  simp only [firstMatrix, Matrix.of_apply]
  have h := s.app_trans_single (b.refPath x y) (b.refPath y x) j
  rw [b.refPath_trans, b.refPath_self, s.app_refl, Series.one_apply, if_neg (by simp)] at h
  rw [b.gen_change_point y x, s.app_trans_single, s.app_trans_single,
      add_left_comm, ← h, add_zero]
private theorem single_gen_sub (x : C) (j : β) (i : α) :
    (s.app (b.gen x i) - 1) [j] = b.firstMatrix s x j i := by
  simp [firstMatrix]
theorem liftLoop_single [Fintype α] (x : C) (f : TWords R α n) (j : β) :
    b.liftLoop s x f [j] = ∑ i, b.firstMatrix s x j i * f [i] := by
  simp only [liftLoop, subst_single, single_gen_sub]
theorem lift_single [Fintype α] (x y : C) (f : TWords R α n) (j : β) :
    b.lift s x y f [j] =
      (∑ i, b.firstMatrix s x j i * f [i]) + s.app (b.refPath x y) [j] * aug f := by
  simp [lift_apply, mul_single_letter, liftLoop_single]
theorem bijective_liftLoop [Fintype α] [Finite β] (x : C)
    (h : 1 ≤ n → Bijective (b.firstMatrix s x).mulVec) :
    Bijective (b.liftLoop s x) := by
  apply bijective_subst
  simp only [single_gen_sub]
  exact h
theorem bijective_lift [Fintype α] [Finite β] (x y : C)
    (h : 1 ≤ n → Bijective (b.firstMatrix s x).mulVec) :
    Bijective (b.lift s x y) :=
  (IsUnit.isUnit_iff_mulLeft_bijective.mp (s.isUnit_app (b.refPath x y))).comp
    (b.bijective_liftLoop s x h)
theorem lift_leading [Finite α] (x y : C)
    {l : List α} {q : List β} (he : q.length = l.length) (hq : q.length ≤ n) :
    b.lift s x y (W l) q = (List.zipWith (b.firstMatrix s x) q l).prod := by
  rw [lift_apply, liftLoop, ((orderGE_W l).subst _ _ |>.mono he.le).leading_mul_left,
      s.aug_app, one_mul, subst_leading _ _ he (Bound.fin_allows.mpr hq)]
  simp only [single_gen_sub]
variable [Finite α] [Finite β] [DecidableEq α]
theorem toMatrix_lift_leading (x y : C) (v : Word β n) (w : Word α n)
    (he : v.val.length = w.val.length) :
    toMatrix (b.lift s x y) v w = (List.zipWith (b.firstMatrix s x) v.val w.val).prod := by
  rw [toMatrix_apply, lift_leading _ _ _ _ he v.isLe]
theorem toMatrix_lift_triangular (x y : C) (v : Word β n) (w : Word α n)
    (h : v.val.length < w.val.length) :
    toMatrix (b.lift s x y) v w = 0 :=
  (toMatrix_triangular_iff _).mpr (fun _ _ => b.orderGE_lift s x y) v w h
theorem tri_lift (s : PathSeries C R α n) (x y : C) {r : R}
    (hd : 1 ≤ n → ∀ j i, b.firstMatrix s x j i = if j = i then r else 0)
    (v w : Word α n) (he : v.val.length ≤ w.val.length) :
    toMatrix (b.lift s x y) v w = if v = w then r ^ w.val.length else 0 := by
  rw [toMatrix_apply, lift_apply, liftLoop,
      ((orderGE_W _).subst _ _ |>.mono he).leading_mul_left, s.aug_app, one_mul,
      subst_W, prod_triangle (r := r) (by simp) _ he v.isLe]
  · simp only [BWord.ext_iff]
  · simpa only [single_gen_sub, Bound.fin_allows] using hd
variable [DecidableEq β]
theorem toMatrix_lift_mul_leftMatrix (x y z : C) (u : TWords R α n) :
    toMatrix (b.lift s x z) * leftMatrix u =
      leftMatrix (b.lift s y z u) * toMatrix (b.lift s x y) := by
  rw [leftMatrix_eq, leftMatrix_eq, ← toMatrix_comp, ← toMatrix_comp]
  exact congrArg _ (LinearMap.ext fun v => b.lift_mul s x y z u v)
end
section
variable (b : PathBasis C α) [Finite α] [DecidableEq α]
public def transportGL (R : Type*) [CommRing R] (n : ℕ) (b' : PathBasis C α)
    (a : C) {x y : C} (p : πpath x y) : GL (Word α n) R :=
  toGL (b.transport R n b' a p)
variable (b' : PathBasis C α) (a : C) {x y z : C}
theorem transportGL_val (p : πpath x y) :
    (b.transportGL R n b' a p).val = toMatrix (b.transport R n b' a p).toLinearMap := rfl
@[simp] theorem transportGL_refl (x : C) :
    b.transportGL R n b a (Path.Homotopic.Quotient.refl x) = 1 := by
  rw [transportGL, transport_refl, changeBasis_self, toGL_refl]
theorem transportGL_mul (b'' : PathBasis C α) (p : πpath x y) (q : πpath y z) :
    b'.transportGL R n b'' a q * b.transportGL R n b' a p =
      b.transportGL R n b'' a (p.trans q) := by
  rw [transportGL, transportGL, transportGL, ← toGL_trans]
  exact congrArg _ (LinearEquiv.ext fun v => b.transport_transport b' b'' a p q v)
theorem transportGL_symm (p : πpath x y) :
    b.transportGL R n b' a p.symm = (b'.transportGL R n b a p)⁻¹ := by
  rw [transportGL, transportGL, ← toGL_symm, transport_symm]
@[simp] theorem map_transportGL [CommRing S] (φ : R →+* S) (p : πpath x y) :
    GeneralLinearGroup.map φ (b.transportGL R n b' a p) =
      b.transportGL S n b' a p :=
  (toGL_map_iff ..).mpr (b.map_transport b' φ a p)
theorem transportGL_same (p : πpath x y) :
    (b.transportGL R n b a p).val = leftMatrix (b.betti R n p) := by
  rw [transportGL_val, leftMatrix_eq]
  exact congrArg _ (LinearMap.ext fun v => b.transport_same a p v)
theorem toMatrix_lift_mul_transportGL [Finite β] [DecidableEq β]
    (s : PathSeries C R β n) (p : πpath x y) :
    toMatrix (b'.lift s a y) * (b.transportGL R n b' a p).val =
      leftMatrix (s.app p) * toMatrix (b.lift s a x) := by
  rw [transportGL_val, leftMatrix_eq, ← toMatrix_comp, ← toMatrix_comp]
  apply congrArg
  exact b.betti_ext a x (by simp [-betti_trans])
end
section
variable (b : PathBasis C α)
public def wordPath (x y : C) (l : List α) : πpath x y :=
  b.equiv.symm ((l.map FreeGroup.of).prod)
@[simp] theorem equiv_wordPath (x y : C) (l : List α) :
    b.equiv (b.wordPath x y l) = (l.map FreeGroup.of).prod :=
  b.equiv.apply_symm_apply _
@[simp] theorem wordPath_nil (x y : C) :
    b.wordPath x y [] = b.refPath x y := rfl
theorem wordPath_append (x y z : C) (l t : List α) :
    b.wordPath x z (l ++ t) = (b.wordPath x y t).trans (b.wordPath y z l) :=
  b.equiv.injective (by simp)
theorem wordPath_cons (x y : C) (i : α) (l : List α) :
    b.wordPath x y (i :: l) = (b.wordPath x y l).trans (b.gen y i) :=
  b.equiv.injective (by simp)
theorem betti_wordPath (x y : C) (l : List α) :
    b.betti R n (b.wordPath x y l) =
      (l.map (fun i => 1 + X i)).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [wordPath_cons, betti_trans, betti_gen, ih, List.map_cons, List.prod_cons]
end
end PathBasis
namespace Series
theorem positiveWord_tri [DecidableEq α]
    (l q : List α) (he : l.length ≤ q.length) (hq : q.length ≤ n) :
    ((l.map (fun i => 1 + X i)).prod : TWords R α n) q = if q = l then 1 else 0 := by
  induction l generalizing q with
  | nil => simp
  | cons i l ih =>
    obtain _ | ⟨j,q⟩ := q
    · simp at he
    simp at he
    have hne : j :: q ≠ l := by rintro rfl; simp at he
    rw [List.map_cons, List.prod_cons, add_mul, one_mul, Series.add_apply,
        ih _ (by simp; omega) hq, if_neg hne, zero_add,
        X_mul_apply_cons _ _ _ (Bound.fin_allows.mpr hq), ih _ he (le_trans (by simp) hq)]
    by_cases h : i = j <;> simp [h, Ne.symm]
variable [Finite α]
theorem bijective_positiveWord :
    Bijective (constr (R := R) (n := n)
      (fun w : Word α n => ((w.val.map (fun i => 1 + X i)).prod : TWords R α n))) := by
  classical
  apply (isUnit_toMatrix _).mp
  apply BlockUnitriangular.isUnit (b := fun w => w.val.length)
  intro v w h
  rw [toMatrix_apply, constr_W _ w.isLe,
      positiveWord_tri _ _ (le_of_not_gt h) v.isLe, Matrix.one_apply]
  simp [BWord.ext_iff]
public def positiveWordBasis (R α : Type*) [CommRing R] [Finite α] (n : ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  (basis R α n).map (.ofBijective _ bijective_positiveWord)
theorem positiveWordBasis_apply (w : Word α n) :
    positiveWordBasis R α n w = (w.val.map (fun i => 1 + X i)).prod := by
  rw [positiveWordBasis, Module.Basis.map_apply, LinearEquiv.ofBijective_apply,
      basis_apply, constr_W _ w.isLe]
end Series
namespace PathBasis
variable (b : PathBasis C α) [Finite α]
theorem betti_wordPath_basis (x y : C) (w : Word α n) :
    b.betti R n (b.wordPath x y w) = positiveWordBasis R α n w := by
  rw [positiveWordBasis_apply, betti_wordPath]
theorem span_betti_coeff (x y : C) :
    Submodule.span R (Set.range fun p : πpath x y => (b.betti R n p).coeff) = ⊤ := by
  refine top_unique fun v hv => ?_
  clear hv
  obtain ⟨v, rfl⟩ := (coeffEquivₗ R).surjective v
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add]; exact Submodule.add_mem _ i j
  | smul r _ i => rw [map_smul]; exact Submodule.smul_mem _ r i
  | path p => exact Submodule.subset_span ⟨p,rfl⟩
theorem matrix_ext (x y : C) {A B : Matrix β (Word α n) R}
    (h : ∀ p : πpath x y, A *ᵥ (b.betti R n p).coeff = B *ᵥ (b.betti R n p).coeff) :
    A = B := by
  classical
  refine Matrix.ext_of_mulVec_single fun i => ?_
  obtain ⟨v,hv⟩ := (coeffEquivₗ R).surjective (Pi.single i (1 : R))
  rw [← hv]
  clear hv
  induction v using b.betti_induction x y with
  | add _ _ i j => rw [map_add, mulVec_add, mulVec_add, i, j]
  | smul _ _ i => rw [map_smul, mulVec_smul, mulVec_smul, i]
  | path p => exact h p
end PathBasis
namespace Series
variable [CommRing S] [Algebra S R]
public abbrev extendScalars (S R : Type*) [CommRing S] [CommRing R] [Algebra S R] :
    Series S α b →ₐ[S] Series R α b :=
  mapₐ (Algebra.ofId S R)
theorem extendScalars_apply (f : Series S α b) :
    extendScalars S R f = map (algebraMap S R) f := rfl
end Series
namespace PathBasis
variable (b : PathBasis C α) [Finite α]
theorem span_apply [CommRing S] [Algebra S R] {M : Type*} [AddCommMonoid M] [Module S M]
    (x y : C) (f : TWords R α n →ₗ[S] M) :
    Submodule.span S (Set.range (fun p : πpath x y => f (b.betti R n p))) =
      Submodule.span S (Set.range (fun w : Word α n => f (W w))) := by
  let g := f.comp (extendScalars S R).toLinearMap
  have hp : Set.range (fun p : πpath x y => f (b.betti R n p)) =
      g '' Set.range (b.betti S n : πpath x y → _) := by
    rw [← Set.range_comp]
    simp [g, Function.comp_def]
  have hw : Set.range (fun w : Word α n => f (W w)) =
      g '' Set.range (basis S α n) := by
    rw [← Set.range_comp]
    simp [g, Function.comp_def]
  rw [hp, hw, ← Submodule.map_span, ← Submodule.map_span, span_betti, Module.Basis.span_eq]
theorem span_app [CommRing S] [Algebra S R]
    (s : PathSeries C R β n) (x y : C) :
    Submodule.span S (Set.range (s.app : πpath x y → _)) =
      Submodule.span S (Set.range (fun w : Word α n => b.lift s x y (W w))) := by
  simpa using b.span_apply x y ((b.lift s x y).restrictScalars S)
end PathBasis
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Cover.Defs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Polynomial
public structure Line (k : Type) [Field k] where
  d : k[X]
  ne : d ≠ 0
variable {k : Type} [Field k]
namespace Line
variable (L : Line k)
public def R : Type := Localization.Away L.d
public instance : CommRing L.R := inferInstanceAs (CommRing (Localization.Away L.d))
public instance : Algebra k L.R := inferInstanceAs (Algebra k (Localization.Away L.d))
public instance : Algebra k[X] L.R := inferInstanceAs (Algebra k[X] (Localization.Away L.d))
public instance : IsScalarTower k k[X] L.R := inferInstanceAs (IsScalarTower k k[X] (Localization.Away L.d))
public instance : IsLocalization.Away L.d L.R :=
  inferInstanceAs (IsLocalization.Away L.d (Localization.Away L.d))
public instance : IsDomain L.R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem injective : Function.Injective (algebraMap k[X] L.R) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors L.ne)
theorem d_unit : IsUnit (algebraMap k[X] L.R L.d) :=
  IsLocalization.Away.algebraMap_isUnit L.d
public instance : IsPrincipalIdealRing L.R := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers L.d) L.R I]
  infer_instance
public def t : L.R := algebraMap k[X] L.R X
variable {M : Type*} [CommRing M] (ι : k →+* M)
public def eval (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : Sol ι L.R :=
  ⟨IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz, fun r => by
    erw [IsScalarTower.algebraMap_apply k k[X] L.R, IsLocalization.Away.lift_eq]
    simp⟩
@[simp] theorem eval_t (z : M) (hz) : L.eval ι z hz L.t = z := by
  change (IsLocalization.Away.lift L.d (g := eval₂RingHom ι z) hz : L.R →+* M) (algebraMap _ _ X) = z
  erw [IsLocalization.Away.lift_eq]
  simp
variable {ι}
theorem sol_poly (p : Sol ι L.R) (f : k[X]) :
    p (algebraMap _ _ f) = f.eval₂ ι (p L.t) := by
  have h : p.toRingHom.comp (algebraMap k[X] L.R) = eval₂RingHom ι (p L.t) := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      simp
    · simp [t]
  exact DFunLike.congr_fun h f
theorem sol_ext {p q : Sol ι L.R} (h : p L.t = q L.t) : p = q := by
  have H : p.toRingHom = q.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers L.d)
    apply DFunLike.ext
    intro f
    simp only [RingHom.coe_comp, Function.comp_apply, Sol.coe_toRingHom]
    rw [L.sol_poly, L.sol_poly, h]
  have := DFunLike.congr_fun H
  exact Sol.ext this
theorem eval_isUnit (p : Sol ι L.R) : IsUnit (L.d.eval₂ ι (p L.t)) := by
  rw [← L.sol_poly]
  exact L.d_unit.map p
public def poles (ι : k →+* ℂ) : Finset ℂ :=
  (L.d.map ι).roots.toFinset
theorem mem_poles (ι : k →+* ℂ) (z : ℂ) : z ∈ L.poles ι ↔ L.d.eval₂ ι z = 0 := by
  simp [poles, mem_roots (Polynomial.map_ne_zero L.ne), IsRoot, eval_map]
public def map {K : Type} [Field K] (ι : k →+* K) : Line K :=
  ⟨L.d.map ι, Polynomial.map_ne_zero L.ne⟩
public def punctured (S : Finset k) : Line k :=
  ⟨∏ a ∈ S, (X - C a), Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _⟩
end Line
public structure Cover (L : Line k) where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra L.R carrier]
  [poly : Algebra k[X] carrier]
  [base : Algebra k carrier]
  [towerPoly : IsScalarTower k[X] L.R carrier]
  [tower : IsScalarTower k L.R carrier]
  [finite : Module.Finite L.R carrier]
  [etale : Algebra.Etale L.R carrier]
namespace Cover
variable {L : Line k}
public instance _mtInst_15 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → CommRing.{0} self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.ring
public instance _mtInst_16 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → Algebra.{0, 0} L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.alg
public instance _mtInst_17 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → Algebra.{0, 0} (Polynomial.{0} k) self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.poly
public instance _mtInst_18 : {k : Type} → [inst : Field.{0} k] → {L : OAI.NumberTheory.Transcendence.Curves.Line k} → (self : OAI.NumberTheory.Transcendence.Curves.Cover L) → Algebra.{0, 0} k self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.base
public instance _mtInst_19 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), IsScalarTower.{0, 0, 0} (Polynomial.{0} k) L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.towerPoly
public instance _mtInst_20 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), IsScalarTower.{0, 0, 0} k L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.tower
public instance _mtInst_21 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), Module.Finite.{0, 0} L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.finite
public instance _mtInst_22 : ∀ {k : Type} [inst : Field.{0} k] {L : OAI.NumberTheory.Transcendence.Curves.Line k} (self : OAI.NumberTheory.Transcendence.Curves.Cover L), Algebra.Etale.{0, 0} L.R self.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Cover.etale
public instance : CoeSort (Cover L) Type := ⟨carrier⟩
variable (A : Cover L)
public instance : IsScalarTower k k[X] A :=
  .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k L.R A,
      IsScalarTower.algebraMap_apply k k[X] L.R,
      ← IsScalarTower.algebraMap_apply]
public instance : Module.Free L.R A := by infer_instance
public def deg : ℕ := Module.finrank L.R A
public def basis : Module.Basis (Fin A.deg) L.R A := Module.finBasis _ _
public def t : A := algebraMap L.R A L.t
theorem t_eq : A.t = algebraMap k[X] A X :=
  (IsScalarTower.algebraMap_apply k[X] L.R A X).symm
variable {M : Type*} [CommRing M]
public abbrev Pt (ι : k →+* M) := Sol ι A
public def z {ι : k →+* M} (p : A.Pt ι) : M := p A.t
public abbrev Fiber (ι : k →+* M) (z₀ : M) := {p : A.Pt ι // A.z p = z₀}
public def res {ι : k →+* M} (p : A.Pt ι) : Sol ι L.R :=
  p.comp (IsScalarTower.toAlgHom k L.R A)
theorem eval_isUnit {ι : k →+* M} (p : A.Pt ι) :
    IsUnit (L.d.eval₂ ι (A.z p)) := L.eval_isUnit (A.res p)
theorem z_notMem_poles {ι : k →+* ℂ} (p : A.Pt ι) :
    A.z p ∉ L.poles ι :=
  mt (L.mem_poles ..).mp (A.eval_isUnit p).ne_zero
theorem continuous_z [TopologicalSpace M] (ι : k →+* M) :
    Continuous (A.z (ι := ι)) := Sol.continuous_apply _
variable {A} {B : Cover L}
public def pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) : A.Pt ι :=
  p.comp (f.restrictScalars k)
@[simp] theorem pull_apply (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) (a : A) :
    pull f p a = p (f a) := rfl
@[simp] theorem z_pull (f : A →ₐ[L.R] B) {ι : k →+* M} (p : B.Pt ι) :
    A.z (pull f p) = B.z p := by simp [z, t]
theorem continuous_pull [TopologicalSpace M] (f : A →ₐ[L.R] B) (ι : k →+* M) :
    Continuous (pull f (ι := ι)) := Sol.continuous_comp _
public def unit (L : Line k) : Cover L where carrier := L.R
public def unitPt {ι : k →+* M} (z : M) (hz : IsUnit (L.d.eval₂ ι z)) : (unit L).Pt ι :=
  L.eval ι z hz
public def ofRing (L : Line k) (A : Type) [CommRing A] [Algebra L.R A]
    [Module.Finite L.R A] [Algebra.Etale L.R A] : Cover L := by
  letI := Algebra.compHom A (algebraMap k L.R)
  letI := Algebra.compHom A (algebraMap k[X] L.R)
  exact {
    carrier := A
    tower := .of_algebraMap_eq fun _ => rfl
    towerPoly := .of_algebraMap_eq fun _ => rfl }
variable (A) {ι : k →+* M}
public def fiberEquiv (z : M) (hz : IsUnit (L.d.eval₂ ι z)) :
    A.Fiber ι z ≃ Sol (L.eval ι z hz).toRingHom A where
  toFun p := ⟨p.val.toRingHom, fun r => by
    have e : A.res p.val = L.eval ι z hz := L.sol_ext (p.2.trans (L.eval_t ..).symm)
    have := DFunLike.congr_fun e r
    exact this⟩
  invFun p :=
    ⟨⟨p.toRingHom, fun a => by
      rw [IsScalarTower.algebraMap_apply k L.R A, p.commutes']
      exact (L.eval ι z hz).commutes a⟩, by
      change p (algebraMap L.R A _) = _
      rw [p.commutes]
      exact L.eval_t ..⟩
  left_inv _ := rfl
  right_inv _ := rfl
end Cover
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Algebra ===
section
section
noncomputable section
open KaehlerDifferential TensorProduct
namespace OAI.NumberTheory.Transcendence.Curves
section Omega
variable {k A B C : Type*} [CommRing k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
lemma omega_induction {P : Ω[A⁄k] → Prop} (w : Ω[A⁄k])
    (term : ∀ a b : A, P (a • D k A b)) (add : ∀ w v, P w → P v → P (w+v)) : P w := by
  obtain ⟨w,rfl⟩ := tensorProductTo_surjective k A w
  induction w with
  | zero => rw [map_zero]; simpa using term 0 0
  | tmul a b => rw [Derivation.tensorProductTo_tmul]; exact term a b
  | add w v hw hv => rw [map_add]; exact add _ _ hw hv
local instance _mtInst_11.{_w0,_w1,_w2} : ∀ (A : Type _w0) (B : Type _w1) (G : Type _w2) [inst : CommMonoid.{_w2} G] [inst_1 : SMul.{_w0, _w2} A G] [inst_2 : SMul.{_w1, _w2} B G] [IsScalarTower.{_w0, _w2, _w2} A G G] [IsScalarTower.{_w1, _w2, _w2} B G G], SMulCommClass.{_w0, _w1, _w2} A B G := @_root_.SMulCommClass.of_commMonoid.{_w0,_w1,_w2}
section
variable (K : Type*) [CommRing K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]
public def omegaMapTo (f : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄K] :=
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  (KaehlerDifferential.map k K A B).restrictScalars k
@[simp]
lemma omegaMapTo_D (f : A →ₐ[k] B) (a : A) :
    omegaMapTo K f (D k A a) = D K B (f a) :=
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  map_D k K A B a
@[simp]
lemma omegaMapTo_smul (f : A →ₐ[k] B) (a : A) (w : Ω[A⁄k]) :
    omegaMapTo K f (a • w) = f a • omegaMapTo K f w := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  change _ = algebraMap A B a • _
  rw [algebraMap_smul]
  exact LinearMap.map_smul (KaehlerDifferential.map k K A B) a w
lemma omegaMapTo_toAlgHom [Algebra A B] [IsScalarTower k A B] :
    omegaMapTo K (IsScalarTower.toAlgHom k A B) =
      (KaehlerDifferential.map k K A B).restrictScalars k := by
  refine LinearMap.ext ?_
  intro w
  change _ = KaehlerDifferential.map k K A B w
  induction w using omega_induction with
  | term a b => rw [omegaMapTo_smul, omegaMapTo_D,
      LinearMap.map_smul, map_D, IsScalarTower.toAlgHom_apply, algebraMap_smul]; rfl
  | add w v hw hv => rw [map_add, map_add, hw, hv]
end
public def omegaMap (f : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄k] := omegaMapTo k f
@[simp]
lemma omegaMap_D (f : A →ₐ[k] B) (a : A) :
    omegaMap f (D k A a) = D k B (f a) :=
  omegaMapTo_D _ f a
@[simp]
lemma omegaMap_smul (f : A →ₐ[k] B) (a : A) (w : Ω[A⁄k]) :
    omegaMap f (a • w) = f a • omegaMap f w :=
  omegaMapTo_smul _ f a w
@[simp]
lemma omegaMap_id (w : Ω[A⁄k]) : omegaMap (AlgHom.id k A) w = w := by
  induction w using omega_induction <;> simp [*]
lemma omegaMap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    omegaMap (g.comp f) w = omegaMap g (omegaMap f w) := by
  induction w using omega_induction <;> simp [*]
public def omegaExpr (k : Type*) [CommRing k] [Algebra k A] (l : List (A × A)) : Ω[A⁄k] :=
  (l.map fun p => p.1 • D k A p.2).sum
lemma exists_omegaExpr (w : Ω[A⁄k]) : ∃ l, omegaExpr k l = w := by
  induction w using omega_induction with
  | term a b => exact ⟨[(a,b)], by simp [omegaExpr]⟩
  | add w v hw hv =>
    obtain ⟨l,rfl⟩ := hw
    obtain ⟨m,rfl⟩ := hv
    exact ⟨l++m, by simp [omegaExpr]⟩
end Omega
variable {k A B C : Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
lemma classOf_eq_zero (w : Ω[A⁄k]) :
    classOf k A w = 0 ↔ ∃ a, D k A a = w :=
  Submodule.Quotient.mk_eq_zero _
@[simp]
lemma classOf_D (a : A) : classOf k A (D k A a) = 0 :=
  (classOf_eq_zero _).mpr ⟨a,rfl⟩
variable (k A) in
lemma classOf_surjective : Function.Surjective (classOf k A) :=
  Submodule.mkQ_surjective _
namespace HdR
section
variable (K : Type*) [Field K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]
public def mapTo (f : A →ₐ[k] B) : HdR k A →ₗ[k] HdR K B :=
  Submodule.liftQ _ (((classOf K B).restrictScalars k).comp (omegaMapTo K f)) <| by
    rintro _ ⟨x,rfl⟩
    change classOf K B (omegaMapTo K f (D k A x)) = 0
    rw [omegaMapTo_D, classOf_D]
@[simp]
lemma mapTo_classOf (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    mapTo K f (classOf k A w) = classOf K B (omegaMapTo K f w) := rfl
end
public def map (f : A →ₐ[k] B) : HdR k A →ₗ[k] HdR k B := mapTo k f
@[simp]
lemma map_classOf (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    map f (classOf k A w) = classOf k B (omegaMap f w) := rfl
@[simp]
lemma map_id (x : HdR k A) : map (AlgHom.id k A) x = x := by
  obtain ⟨w,rfl⟩ := classOf_surjective k A x
  rw [map_classOf, omegaMap_id]
lemma map_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (x : HdR k A) :
    map (g.comp f) x = map g (map f x) := by
  obtain ⟨w,rfl⟩ := classOf_surjective k A x
  rw [map_classOf, map_classOf, map_classOf, omegaMap_comp]
end HdR
section Pushout
variable (k K A B : Type*) [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B] [Algebra K B] [Algebra A B]
  [IsScalarTower k K B] [IsScalarTower k A B]
local instance _mtInst_12.{_w0,_w1,_w2} : ∀ (A : Type _w0) (B : Type _w1) (G : Type _w2) [inst : CommMonoid.{_w2} G] [inst_1 : SMul.{_w0, _w2} A G] [inst_2 : SMul.{_w1, _w2} B G] [IsScalarTower.{_w0, _w2, _w2} A G G] [IsScalarTower.{_w1, _w2, _w2} B G G], SMulCommClass.{_w0, _w1, _w2} A B G := @_root_.SMulCommClass.of_commMonoid.{_w0,_w1,_w2}
namespace HdR
public def mapBase : HdR k A →ₗ[k] HdR K B :=
  mapTo K (IsScalarTower.toAlgHom k A B)
@[simp]
lemma mapBase_classOf (w : Ω[A⁄k]) :
    mapBase k K A B (classOf k A w) = classOf K B (KaehlerDifferential.map k K A B w) := by
  rw [mapBase, mapTo_classOf, omegaMapTo_toAlgHom]; rfl
lemma isBaseChange [h : Algebra.IsPushout k K A B] :
    IsBaseChange K (mapBase k K A B) := by
  refine IsBaseChange.of_right_exact K _ _ _ (f := (D k A).toLinearMap)
    (g := classOf k A) (f' := (D K B).toLinearMap) (g' := classOf K B)
    ?_ ?_ h.out (KaehlerDifferential.isBaseChange k K A B)
    classOf_eq_zero (classOf_surjective k A) classOf_eq_zero (classOf_surjective K B)
  · exact LinearMap.ext fun a => map_D k K A B a
  · exact LinearMap.ext fun w => mapBase_classOf k K A B w
end HdR
lemma SmoothCurve.of_isPushout [Algebra.IsPushout k K A B] [SmoothCurve k A] :
    SmoothCurve K B := by
  let := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv k K A B)
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquiv k K A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl
end Pushout
section
local instance _mtInst_13.{_w0,_w1,_w2} : {R : Type _w0} → {A : Type _w1} → {B : Type _w2} → [inst : CommSemiring.{_w0} R] → [inst_1 : Semiring.{_w1} A] → [inst_2 : Algebra.{_w0, _w1} R A] → [inst_3 : CommSemiring.{_w2} B] → [inst_4 : Algebra.{_w0, _w2} R B] → Algebra.{_w2, max _w2 _w1} B (TensorProduct.{_w0, _w1, _w2} R A B) := @_root_.Algebra.TensorProduct.rightAlgebra.{_w0,_w1,_w2}
public instance (K : Type*) [Field K] [Algebra k K] [SmoothCurve k A] :
    SmoothCurve K (K ⊗[k] A) :=
  SmoothCurve.of_isPushout k K A _
end
section
local instance _mtInst_14.{_w0,_w1,_w2} : {R : Type _w0} → {A : Type _w1} → {B : Type _w2} → [inst : CommSemiring.{_w0} R] → [inst_1 : Semiring.{_w1} A] → [inst_2 : Algebra.{_w0, _w1} R A] → [inst_3 : CommSemiring.{_w2} B] → [inst_4 : Algebra.{_w0, _w2} R B] → Algebra.{_w2, max _w2 _w1} B (TensorProduct.{_w0, _w1, _w2} R A B) := @_root_.Algebra.TensorProduct.rightAlgebra.{_w0,_w1,_w2}
lemma HdR.isBaseChange_tensor (k K A : Type*) [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] :
    IsBaseChange K (HdR.mapTo K (Algebra.TensorProduct.includeRight :
      A →ₐ[k] (K ⊗[k] A))) :=
  HdR.isBaseChange k K A _
end
variable (k A B) in
lemma SmoothCurve.of_etale [SmoothCurve k A] [Algebra A B] [IsScalarTower k A B]
    [Algebra.Etale A B] : SmoothCurve k B := by
  let := Algebra.Smooth.comp k A B
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquivOfFormallyEtale k A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl
public instance [SmoothCurve k A] (a : A) : SmoothCurve k (Localization.Away a) :=
  SmoothCurve.of_etale k A _
public instance (k : Type*) [Field k] : SmoothCurve k (Polynomial k) where
  rankAtStalk := by
    rw [Module.rankAtStalk_eq_of_equiv (polynomialEquiv k),
      Module.rankAtStalk_self]
section Line
variable {k : Type} [Field k]
public instance (L : Line k) : SmoothCurve k L.R := by
  let : Algebra.Etale (Polynomial k) L.R :=
    Algebra.Etale.of_isLocalizationAway L.d
  exact SmoothCurve.of_etale k (Polynomial k) _
public instance {L : Line k} (A : Cover L) : SmoothCurve k A :=
  SmoothCurve.of_etale k L.R A
end Line
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.SolMaps ===
section
section
noncomputable section
open Topology Filter
namespace OAI.NumberTheory.Transcendence.Sol
variable {R A B L : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing L]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
section Restrict
variable {ι : R →+* L}
variable (A) in
public def restrict (q : Sol ι B) : Sol ι A := q.comp (IsScalarTower.toAlgHom R A B)
@[simp] theorem restrict_apply (q : Sol ι B) (a : A) :
    q.restrict A a = q (algebraMap _ _ a) := rfl
variable (A) in
theorem continuous_restrict [TopologicalSpace L] : Continuous (restrict A (ι := ι) (B := B)) :=
  continuous_comp _
variable (A) in
public def restrictC [TopologicalSpace L] : C(Sol ι B, Sol ι A) :=
  ⟨_, continuous_restrict A⟩
@[simp] theorem coe_restrictC [TopologicalSpace L] :
    ⇑(restrictC A (ι := ι) (B := B)) = (restrict A : _ → Sol ι A) := rfl
theorem restrict_injective (S : Submonoid A) [IsLocalization S B] :
    Function.Injective (restrict A (ι := ι) (B := B)) := by
  intro q r h
  apply Sol.ext
  apply DFunLike.congr_fun (f := q.toRingHom) (g := r.toRingHom)
  apply IsLocalization.ringHom_ext S
  exact congrArg toRingHom h
end Restrict
section Away
variable (B) {ι : R →+* L} (s : A) [IsLocalization.Away s B]
public def liftAway (q : Sol ι A) (h : IsUnit (q s)) : Sol ι B :=
  ⟨IsLocalization.Away.lift s (g := q.toRingHom) h, fun a => by
    rw [IsScalarTower.algebraMap_apply R A B, IsLocalization.Away.lift_eq]
    exact q.commutes a⟩
@[simp] theorem liftAway_apply (q : Sol ι A) (h) (a : A) :
    q.liftAway B s h (algebraMap A B a) = q a :=
  IsLocalization.Away.lift_eq s (g := q.toRingHom) h a
@[simp] theorem restrict_liftAway (q : Sol ι A) (h) :
    (q.liftAway B s h).restrict A = q :=
  Sol.ext (liftAway_apply B s q h)
variable {B}
theorem restrict_isUnit (q : Sol ι B) : IsUnit (q.restrict A s) :=
  (IsLocalization.Away.algebraMap_isUnit (S := B) s).map q
theorem range_restrict_away :
    Set.range (restrict A (ι := ι) (B := B)) = {x | IsUnit (x s)} :=
  Set.ext fun x => ⟨by rintro ⟨q,rfl⟩; exact q.restrict_isUnit s,
    fun h => ⟨x.liftAway B s h, restrict_liftAway ..⟩⟩
end Away
open Analytic
variable (A) in
theorem regAt_restrict {k : Reg} {ι : R →+* ℂ} (q : Sol ι B) :
    RegAt k (restrict A) q :=
  q.regAt_comp _
theorem regAt_restrict_iff (S : Submonoid A) [IsLocalization S B] {ι : R →+* ℂ}
    {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {f : X → Sol ι B} {k : Reg} :
    RegAt k (restrict A ∘ f) x ↔ RegAt k f x := by
  refine ⟨fun h => ?_, fun h => (regAt_restrict _ _).comp h⟩
  rw [regAt_iff] at h ⊢
  filter_upwards [h] with y hy b
  obtain ⟨⟨a,s⟩,hb⟩ := IsLocalization.surj S b
  have hn (z : X) : (restrict A ∘ f) z s ≠ 0 :=
    ((IsLocalization.map_units B s).map (f z)).ne_zero
  have eq : (fun z => f z b) =
      (fun z => (restrict A ∘ f) z a / (restrict A ∘ f) z s) := by
    funext z
    rw [eq_div_iff (hn z)]
    change _ * f z _ = f z _
    rw [← map_mul]
    exact congrArg (f z) hb
  rw [eq]
  exact (hy a).div (hy s) (hn y)
section AwayComplex
variable (B) {ι : R →+* ℂ} (s : A) [IsLocalization.Away s B]
public def awayHomeo : Sol ι B ≃ₜ {x : Sol ι A | x s ≠ 0} where
  toFun q := ⟨q.restrict A, (q.restrict_isUnit s).ne_zero⟩
  invFun x := x.val.liftAway B s (isUnit_iff_ne_zero.mpr x.property)
  left_inv _ := restrict_injective (Submonoid.powers s) (restrict_liftAway ..)
  right_inv _ := Subtype.ext (restrict_liftAway ..)
  continuous_toFun := (continuous_restrict _).subtype_mk _
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro x
    apply RegAt.continuousAt (k := .hol)
    rw [← regAt_restrict_iff (Submonoid.powers s)]
    simpa only [Function.comp_def, restrict_liftAway] using
      (regAt_subtype_val (k := .hol) (x := x))
@[simp]
theorem val_awayHomeo (q : Sol ι B) : (awayHomeo B s q).val = q.restrict A := rfl
@[simp]
theorem restrict_awayHomeo_symm (x : {x : Sol ι A | x s ≠ 0}) :
    ((awayHomeo B s).symm x).restrict A = x.val := restrict_liftAway ..
theorem regAt_awayHomeo {k : Reg} (q : Sol ι B) :
    RegAt k (awayHomeo B s) q :=
  regAt_subtype.mpr (regAt_restrict ..)
theorem regAt_awayHomeo_symm {k : Reg} (x : {x : Sol ι A | x s ≠ 0}) :
    RegAt k (awayHomeo B s).symm x := by
  rw [← regAt_restrict_iff (Submonoid.powers s)]
  simpa only [Function.comp_def, restrict_awayHomeo_symm] using
    (regAt_subtype_val (k := k) (x := x))
theorem isOpen_away : IsOpen {x : Sol ι A | x s ≠ 0} :=
  isOpen_ne_fun (continuous_apply _) continuous_const
include s in
theorem isOpenEmbedding_restrict_away :
    IsOpenEmbedding (restrict A (ι := ι) (B := B)) :=
  (isOpen_away _).isOpenEmbedding_subtypeVal.comp (awayHomeo (ι := ι) B s).isOpenEmbedding
theorem exists_chart_away (hne : Nonempty (Sol ι B)) :
    ∃ e : Chart (Sol ι B) (Sol ι A),
      ⇑e = restrict A ∧ e.source = Set.univ ∧ e.target = {x | x s ≠ 0} := by
  let e := RegChart.ofHomeomorph (k := .hol) (awayHomeo (ι := ι) B s)
    (regAt_awayHomeo B s) (regAt_awayHomeo_symm B s)
  obtain ⟨q⟩ := hne
  refine ⟨e.trans (Chart.subtype _ ⟨_,(e q).property⟩), rfl, ?_, ?_⟩
  · erw [RegChart.trans_source, Chart.subtype_source, (isOpen_away _).interior_eq,
      Subtype.coe_preimage_self, Set.preimage_univ, Set.inter_univ]
    rfl
  · erw [RegChart.trans_target, Chart.subtype_target, (isOpen_away _).interior_eq,
      show e.target = Set.univ from rfl, Set.preimage_univ, Set.inter_univ]
end AwayComplex
section Proper
variable {ι : R →+* L}
open Polynomial
theorem isRoot_restrict {b : B} {p : A[X]} (h : aeval b p = 0) (q : Sol ι B) :
    (p.map (q.restrict A).toRingHom).IsRoot (q b) := by
  change (p.map (q.toRingHom.comp (algebraMap A B))).IsRoot (q.toRingHom b)
  rw [IsRoot, ← Polynomial.map_map, eval_map, eval₂_at_apply, eval_map,
    ← aeval_def, h, map_zero]
open scoped NNReal
private theorem continuous_cb {A R : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : R →+* ℂ} {p : A[X]} (hp : p.Monic) :
    Continuous (fun q : Sol ι A => (p.map q.toRingHom).cauchyBound) := by
  simp only [cauchyBound, (hp.map _).leadingCoeff, nnnorm_one, div_one, hp.natDegree_map,
    coeff_map, coe_toRingHom]
  exact Continuous.add (Continuous.finset_sup_apply (fun i _ =>
    (continuous_apply (p.coeff i)).nnnorm)) continuous_const
variable (A) in
theorem isProperMap_restrict [Algebra.IsIntegral A B] {σ : R →+* ℂ} :
    IsProperMap (restrict A (ι := σ) (B := B)) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_restrict _, ?_⟩
  intro 𝒰 x hx
  have hcoord (b : B) : ∃ z : ℂ, Tendsto (fun q => q b) (𝒰 : Filter (Sol σ B)) (𝓝 z) := by
    obtain ⟨p, hp, hb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    obtain ⟨d,hd⟩ := exists_gt (p.map x.toRingHom).cauchyBound
    have hd' : ∀ᶠ q in (𝒰 : Filter (Sol σ B)), (p.map (q.restrict A).toRingHom).cauchyBound < d :=
      ((continuous_cb hp).continuousAt.tendsto.comp hx).eventually (gt_mem_nhds hd)
    have hlim : ↑(𝒰.map fun q => q b) ≤ 𝓟 (Metric.closedBall (0 : ℂ) d) := by
      apply le_principal_iff.mpr
      change ∀ᶠ q in (𝒰 : Filter (Sol σ B)), dist (q b) 0 ≤ d
      filter_upwards [hd'] with q hq
      rw [dist_zero_right]
      exact NNReal.coe_le_coe.mpr
        (((isRoot_restrict hb q).norm_lt_cauchyBound (hp.map _).ne_zero).trans hq).le
    obtain ⟨z,-,hz⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds _ hlim
    exact ⟨z,hz⟩
  choose z hz using hcoord
  let q : Sol σ B :=
    { toFun := z
      map_add' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).add (hz b))
        (.of_forall fun q => map_add q _ _)
      map_mul' := fun a b => tendsto_nhds_unique_of_eventuallyEq (hz _) ((hz a).mul (hz b))
        (.of_forall fun q => map_mul q _ _)
      map_zero' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => map_zero q)
      map_one' := tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => map_one q)
      commutes' := fun _ => tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds
        (.of_forall fun q => q.commutes _) }
  refine ⟨q, Sol.ext fun a => tendsto_nhds_unique (hz (algebraMap A B a))
    ((continuous_apply a).continuousAt.tendsto.comp hx), ?_⟩
  exact tendsto_id'.mp (isEmbedding.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hz))
end Proper
section Fiber
variable (B) {ι : R →+* L}
public def restrictFiberEquiv (p : Sol ι A) :
    {q : Sol ι B // q.restrict A = p} ≃ Sol p.toRingHom B where
  toFun q := ⟨q.val.toRingHom, fun a => DFunLike.congr_fun q.property a⟩
  invFun q := ⟨⟨q.toRingHom, fun r => by
    rw [IsScalarTower.algebraMap_apply R A B, q.commutes']
    exact p.commutes r⟩, Sol.ext fun a => q.commutes a⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem finite_restrictFiber [Module.Finite A B] {K : Type*} [Field K]
    {σ : R →+* K} (p : Sol σ A) :
    {q : Sol σ B | q.restrict A = p}.Finite := by
  let := p.toRingHom.toAlgebra
  exact Set.finite_coe_iff.mp (Finite.of_equiv (B →ₐ[A] K)
    ((restrictFiberEquiv B p).trans equivAlgHom).symm)
end Fiber
section Poly
open Polynomial
public def polynomialEquiv (ι : R →+* L) : Sol ι R[X] ≃ L where
  toFun p := p X
  invFun z := ⟨eval₂RingHom ι z, fun a => by rw [Polynomial.algebraMap_eq]; simp⟩
  right_inv z := eval₂_X ..
  left_inv p := by
    apply Sol.ext
    change ∀ a, (eval₂RingHom ι (p X)) a = p.toRingHom a
    apply DFunLike.congr_fun
    apply Polynomial.ringHom_ext
    · intro a; simpa [Polynomial.algebraMap_eq] using (p.commutes a).symm
    · simp
@[simp] theorem polynomialEquiv_apply (ι : R →+* L) (p) : polynomialEquiv ι p = p X := rfl
@[simp] theorem polynomialEquiv_symm_apply (ι : R →+* L) (z) (a : R[X]) :
    (polynomialEquiv ι).symm z a = a.eval₂ ι z := rfl
theorem regAt_polynomialEquiv_symm {k : Reg} (ι : R →+* ℂ) (z) :
    RegAt k (polynomialEquiv ι).symm z := by
  refine regAt_iff.mpr <| .of_forall fun w a => ?_
  induction a using Polynomial.induction_on' with
  | monomial =>
    simp only [polynomialEquiv_symm_apply, eval₂_monomial]
    exact regAt_const.mul (regAt_id.pow _)
  | add a b ha hb => simp only [map_add]; exact ha.add hb
public def polynomialHomeo (ι : R →+* ℂ) : Sol ι R[X] ≃ₜ ℂ where
  toEquiv := polynomialEquiv ι
  continuous_toFun := continuous_apply _
  continuous_invFun := continuous_iff_continuousAt.mpr fun z =>
    (regAt_polynomialEquiv_symm (k := .hol) ι z).continuousAt
@[simp] theorem polynomialHomeo_apply (ι : R →+* ℂ) (p) : polynomialHomeo ι p = p X := rfl
@[simp] theorem polynomialHomeo_symm_apply (ι : R →+* ℂ) (z) (a : R[X]) :
    (polynomialHomeo ι).symm z a = a.eval₂ ι z := rfl
end Poly
end OAI.NumberTheory.Transcendence.Sol
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.ShrinkSpec ===
section
section
noncomputable section
open Polynomial TensorProduct
namespace OAI.NumberTheory.Transcendence.Curves
public def GeoConn (k A : Type) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K], ConnectedSpace (PrimeSpectrum (K ⊗[k] A))
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
public structure Projection (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  t : A
  finite : (aeval (R := k) t).Finite
  L : Line k
  B : Cover L
  [alg : Algebra A B]
  [tower : IsScalarTower k A B]
  t_map : algebraMap A B t = B.t
  away : IsLocalization.Away (aeval t L.d) B
  good : L.d.eval 0 ≠ 0
  one : L.d.eval 1 = 0
  neg_one : L.d.eval (-1) = 0
public instance _mtInst_56 : {k A : Type} → [inst : Field.{0} k] → [inst_1 : CommRing.{0} A] → [inst_2 : Algebra.{0, 0} k A] → (self : OAI.NumberTheory.Transcendence.Curves.Projection k A) → Algebra.{0, 0} A self.B.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.alg
public instance _mtInst_57 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] (self : OAI.NumberTheory.Transcendence.Curves.Projection k A), IsScalarTower.{0, 0, 0} k A self.B.carrier := @_root_.OAI.NumberTheory.Transcendence.Curves.Projection.tower
namespace Projection
variable (P : Projection k A)
public def s : A := aeval P.t P.L.d
public instance : IsLocalization.Away P.s P.B := P.away
variable {K : Type} [Field K] {ι : k →+* K}
public def z (x : Sol ι A) := x P.t
@[simp]
lemma z_restrict (y : Sol ι P.B) :
    P.z (y.restrict A) = P.B.z y := by
  rw [z, Sol.restrict_apply, P.t_map]; rfl
lemma apply_s (x : Sol ι A) :
    x P.s = P.L.d.eval₂ ι (P.z x) := by
  let := ι.toAlgebra
  change Sol.equivAlgHom x (aeval _ _) = aeval (P.z x) _
  rw [← aeval_algHom_apply]; rfl
lemma ne_zero_of_z {x : Sol ι A} (h : P.z x = 0) : x P.s ≠ 0 := by
  rw [P.apply_s, h, ← map_zero ι, eval₂_at_apply]
  exact ι.injective.ne P.good
section
variable [Algebra k[X] A] [IsScalarTower k k[X] A]
private lemma z_eq (h : algebraMap k[X] A X = P.t) :
    P.z (ι := ι) = Sol.polynomialEquiv ι ∘ Sol.restrict k[X] := by
  funext x
  simp only [z, Function.comp_apply, Sol.polynomialEquiv_apply, Sol.restrict_apply, h]
end
lemma finite_fiber (a : K) : {x : Sol ι A | P.z x = a}.Finite := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  simp_rw [P.z_eq (aeval_X ..), Function.comp_apply, ← Equiv.eq_symm_apply]
  exact Sol.finite_restrictFiber ..
variable (σ : k →+* ℂ)
lemma isProperMap : IsProperMap (P.z (ι := σ)) := by
  let := (aeval (R := k) P.t).toRingHom.toAlgebra
  let : IsScalarTower k k[X] A := .of_algebraMap_eq (fun a => (aeval P.t |>.commutes a).symm)
  let : Module.Finite k[X] A := P.finite
  rw [P.z_eq (aeval_X ..)]
  exact (Sol.polynomialHomeo σ).isProperMap.comp (Sol.isProperMap_restrict _)
lemma mem_poles (x : Sol σ A) : P.z x ∈ P.L.poles σ ↔ x P.s = 0 := by
  rw [P.apply_s, P.L.mem_poles]
lemma range_restrict :
    Set.range (Sol.restrict A (ι := σ) (B := P.B)) = P.z ⁻¹' U (P.L.poles σ) := by
  rw [Sol.range_restrict_away P.s]
  ext; simp [P.mem_poles]
lemma finite_compl :
    (Set.range (Sol.restrict A (ι := σ) (B := P.B)))ᶜ.Finite := by
  rw [P.range_restrict, ← Set.preimage_compl, U, compl_compl]
  exact (P.L.poles σ).finite_toSet.preimage' fun z _ => P.finite_fiber z
lemma one_mem_poles : 1 ∈ P.L.poles σ := by
  rw [P.L.mem_poles, ← map_one σ, eval₂_at_apply, P.one, map_zero]
lemma neg_one_mem_poles : -1 ∈ P.L.poles σ := by
  rw [P.L.mem_poles, ← map_one σ, ← map_neg, eval₂_at_apply, P.neg_one, map_zero]
lemma two_le_poles : 2 ≤ (P.L.poles σ).card :=
  Finset.one_lt_card.mpr ⟨_,P.one_mem_poles σ,_,P.neg_one_mem_poles σ,by norm_num⟩
end Projection
public class Shrinking : Prop where
  projection (k A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (S : Finset (MaximalSpectrum A)) :
    ∃ P : Projection k A, ∀ m ∈ S, P.t ∈ m.asIdeal
  inside (k : Type) {A : Type} [Field k] [CharZero k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (p : Ideal A) [p.IsPrime] (x : A) (hx : x ∉ p) :
    ∃ (L : Line k) (B : Cover L) (_ : Algebra A B) (s : A),
      IsScalarTower k A B ∧ IsLocalization.Away s B ∧ x ∣ s ∧ s ∉ p
lemma Shrinking.rational [Shrinking] [CharZero k] [SmoothCurve k A]
    (S : Finset (Sol (RingHom.id k) A)) :
    ∃ P : Projection k A, ∀ x ∈ S, P.z x = 0 := by
  classical
  let m (x : Sol (RingHom.id k) A) : MaximalSpectrum A :=
    ⟨RingHom.ker x, RingHom.ker_isMaximal_of_surjective x fun a => ⟨_, x.commutes a⟩⟩
  obtain ⟨P,h⟩ := Shrinking.projection k A (S.image m)
  exact ⟨P,fun x hx => h (m x) (Finset.mem_image_of_mem m hx)⟩
open Analytic Topology
public class CurveTopo : Prop where
  chart {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ : k →+* ℂ} (x : Sol σ A) :
    ∃ e : Chart (Sol σ A) ℂ, x ∈ e.source
  loc {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ : k →+* ℂ) :
    LocallyPathConnectedSpace (Sol σ A)
  finite {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {σ : k →+* ℂ} {X : Type} [TopologicalSpace X]
      (f : C(X, Sol σ A)) (hf : IsOpenEmbedding f) (hfin : (Set.range f)ᶜ.Finite) :
    DenseRange f ∧ (ConnectedSpace X ↔ ConnectedSpace (Sol σ A)) ∧
    ∀ x y : X, Function.Surjective (fun p : πpath x y => p.map f)
public class CurveConn : Prop where
  iff_connected {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (σ : k →+* ℂ) :
    GeoConn k A ↔ ConnectedSpace (Sol σ A)
variable [SmoothCurve k A]
lemma GeoConn.connected [CurveConn] (h : GeoConn k A) (σ : k →+* ℂ) :
    ConnectedSpace (Sol σ A) :=
  (CurveConn.iff_connected A σ).mp h
lemma GeoConn.pathConnected [CurveConn] [CurveTopo] (h : GeoConn k A) (σ : k →+* ℂ) :
    PathConnectedSpace (Sol σ A) := by
  have := CurveTopo.loc A σ
  exact pathConnectedSpace_iff_connectedSpace.mpr (h.connected σ)
namespace Projection
variable [CurveTopo] (P : Projection k A) (σ : k →+* ℂ)
lemma denseRange : DenseRange (Sol.restrict A (B := P.B) (ι := σ)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).1
lemma connected_iff : ConnectedSpace (Sol σ P.B) ↔ ConnectedSpace (Sol σ A) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.1
lemma surjective_path (x y : Sol σ P.B) :
    Function.Surjective (fun p : πpath x y => p.map (Sol.restrictC A)) :=
  (CurveTopo.finite (Sol.restrictC A) (Sol.isOpenEmbedding_restrict_away P.B P.s)
    (P.finite_compl σ)).2.2 x y
include σ in
lemma geoConn_iff [CurveConn] : GeoConn k P.B ↔ GeoConn k A := by
  rw [CurveConn.iff_connected _ σ, CurveConn.iff_connected A σ, P.connected_iff]
end Projection
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.ComparisonSpec ===
section
section
noncomputable section
open KaehlerDifferential TensorProduct
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}
public def regularWord (γ : πpath x y) (w : List Ω[A⁄k]) : ℂ :=
  iteratedIntegral γ (w.map (oneForm ι))
lemma analyticCurve [CurveTopo] [SmoothCurve k A] : IsAnalyticCurve (Sol ι A) :=
  ⟨CurveTopo.chart⟩
namespace regularWord
variable [IsAnalyticCurve (Sol ι A)]
@[simp]
lemma nil (γ : πpath x y) : regularWord γ [] = 1 :=
  iteratedIntegral_nil γ
lemma single_trans {z : Sol ι A} (γ : πpath x y) (δ : πpath y z) (w) :
    regularWord (γ.trans δ) [w] = regularWord γ [w] + regularWord δ [w] :=
  Curves.single_trans γ δ _
@[simp]
lemma single_d (γ : πpath x y) (a : A) :
    regularWord γ [D k A a] = y a - x a := by
  rw [regularWord, List.map_cons, List.map_nil, oneForm_D, Curves.single_d]
public def slot (γ : πpath x y) (u v : List Ω[A⁄k]) :
    Ω[A⁄k] →ₛₗ[ι] ℂ :=
  (iteratedSlot γ (u.map (oneForm ι)) (v.map (oneForm ι))).comp (oneForm ι)
@[simp]
lemma slot_apply (γ : πpath x y) (u v : List Ω[A⁄k]) (w) :
    slot γ u v w = regularWord γ (u ++ w :: v) := by
  rw [regularWord, List.map_append]
  rfl
lemma add (γ : πpath x y) (u : List Ω[A⁄k]) (s t : Ω[A⁄k]) (v : List Ω[A⁄k]) :
    regularWord γ (u ++ (s+t) :: v) =
    regularWord γ (u ++ s :: v) + regularWord γ (u ++ t :: v) := by
  simp only [← slot_apply, map_add]
lemma smul (γ : πpath x y) (u : List Ω[A⁄k]) (a : k) (s : Ω[A⁄k]) (v : List Ω[A⁄k]) :
    regularWord γ (u ++ (a • s) :: v) =
    ι a * regularWord γ (u ++ s :: v) := by
  simp only [← slot_apply, map_smulₛₗ, smul_eq_mul]
section
variable {K B : Type} [Field K] [CommRing B] [Algebra k K]
  [Algebra k B] [Algebra K B] [IsScalarTower k K B]
  {σ : K →+* ℂ} [IsAnalyticCurve (Sol σ B)] {y z : Sol σ B}
lemma mapTo (γ : πpath y z) (f : A →ₐ[k] B) (g : C(Sol σ B, Sol ι A))
    (h : ∀ p a, g p a = p (f a)) (w : List Ω[A⁄k]) :
    regularWord (γ.map g) w = regularWord γ (w.map (omegaMapTo K f)) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq (fun a => (f.commutes a).symm)
  have : SMulCommClass K A B := .of_commMonoid ..
  have hg (p) : HolAt g p := by
    refine Sol.regAt_iff.mpr (.of_forall fun q a => ?_)
    simp_rw [h]
    exact Sol.regAt_apply ..
  rw [regularWord, regularWord, iteratedIntegral_map γ g hg,
    List.map_map, List.map_map]
  congr 2
  funext v
  exact (oneForm_map ι σ g hg h v).symm
end
section
variable {B : Type} [CommRing B] [Algebra k B]
  [IsAnalyticCurve (Sol ι B)] {y z : Sol ι B}
lemma comp (γ : πpath y z) (f : A →ₐ[k] B) (w : List Ω[A⁄k]) :
    regularWord (γ.map ⟨_, Sol.continuous_comp f⟩) w =
    regularWord γ (w.map (omegaMap f)) :=
  mapTo γ f _ (fun _ _ => rfl) w
lemma restrict [Algebra A B] [IsScalarTower k A B] (γ : πpath y z) (w : List Ω[A⁄k]) :
    regularWord (γ.map (Sol.restrictC A)) w =
    regularWord γ (w.map (omegaMap (IsScalarTower.toAlgHom k A B))) :=
  comp γ _ w
end
omit [IsAnalyticCurve (Sol ι A)] in
@[simp] lemma cast (γ : πpath x y) {x' y'} (hx : x' = x) (hy : y' = y) (w) :
    regularWord (γ.cast hx hy) w = regularWord γ w := by subst_vars; simp
end regularWord
section LoopChar
variable {X : Type*} [TopologicalSpace X]
public def loopChars (x : X) : Submodule ℂ (πpath x x → ℂ) where
  carrier := {f | ∀ p q, f (p.trans q) = f p + f q}
  zero_mem' := by simp
  add_mem' := fun hf hg p q => by simp only [Pi.add_apply, hf p q, hg p q]; abel
  smul_mem' := fun a f hf p q => by simp only [Pi.smul_apply, hf p q, smul_add]
public def LoopChar (x : X) : Type _ := loopChars x
deriving AddCommGroup, Module ℂ
namespace LoopChar
variable {x : X}
public instance : FunLike (LoopChar x) (πpath x x) ℂ where
  coe := Subtype.val
  coe_injective := Subtype.val_injective
public def mk (f : πpath x x → ℂ) (h : ∀ p q, f (p.trans q) = f p + f q) : LoopChar x := ⟨f,h⟩
lemma ext {f g : LoopChar x} (h : ∀ p, f p = g p) : f = g := DFunLike.ext _ _ h
@[simp] lemma mk_apply (f : πpath x x → ℂ) (h) (p) : mk f h p = f p := rfl
@[simp] lemma trans (f : LoopChar x) (p q) : f (p.trans q) = f p + f q := f.2 p q
@[simp] lemma refl (f : LoopChar x) : f (.refl x) = 0 := by
  simpa only [Path.Homotopic.Quotient.refl_trans, left_eq_add] using f.trans (.refl x) (.refl x)
@[simp] lemma zero_apply (p) : (0 : LoopChar x) p = 0 := rfl
@[simp] lemma add_apply (f g : LoopChar x) (p) : (f+g) p = f p + g p := rfl
@[simp] lemma sub_apply (f g : LoopChar x) (p) : (f-g) p = f p - g p := rfl
@[simp] lemma smul_apply (a : ℂ) (f : LoopChar x) (p) : (a • f) p = a * f p := rfl
public def eval (p : πpath x x) : LoopChar x →ₗ[ℂ] ℂ where
  toFun f := f p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] lemma eval_apply (p : πpath x x) (f) : eval p f = f p := rfl
variable {Y : Type*} [TopologicalSpace Y]
public def pull (g : C(X,Y)) (f : LoopChar (g x)) : LoopChar x :=
  mk (fun p => f (p.map g)) <| by
    rintro ⟨p⟩ ⟨q⟩
    rw [← f.trans]
    exact congrArg (fun r => f (.mk r)) (p.map_trans q g.continuous)
@[simp] lemma pull_apply (g : C(X,Y)) (f : LoopChar (g x)) (p) : pull g f p = f (p.map g) := rfl
end LoopChar
end LoopChar
namespace HdR
variable [IsAnalyticCurve (Sol ι A)]
public def formIntegral (x : Sol ι A) : Ω[A⁄k] →ₛₗ[ι] LoopChar x where
  toFun w := .mk (fun γ => regularWord γ [w]) (fun p q => regularWord.single_trans p q w)
  map_add' s t := LoopChar.ext fun γ => regularWord.add γ [] s t []
  map_smul' a s := LoopChar.ext fun γ => regularWord.smul γ [] a s []
@[simp] lemma formIntegral_apply (x : Sol ι A) (w γ) :
    formIntegral x w γ = regularWord γ [w] := rfl
public def integral (x : Sol ι A) : HdR k A →ₛₗ[ι] LoopChar x :=
  Submodule.liftQ _ (formIntegral x) <| by
    rintro _ ⟨a,rfl⟩
    change formIntegral x (D k A a) = 0
    apply LoopChar.ext; intro p; simp
@[simp] lemma integral_classOf (x : Sol ι A) (w γ) :
    integral x (classOf k A w) γ = regularWord γ [w] := rfl
end HdR
public class Perfect : Prop where
  equiv_exists {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      [Algebra k ℂ] [ConnectedSpace (Sol (algebraMap k ℂ) A)] (x : Sol (algebraMap k ℂ) A) :
    ∃ e : ℂ ⊗[k] HdR k A ≃ₗ[ℂ] LoopChar x,
      ∀ w γ, e (1 ⊗ₜ[k] classOf k A w) γ = regularWord γ [w]
public class PerfectCover : Prop where
  bijective {L : Line ℂ} (B : Cover L)
      [IsAnalyticCurve (Sol (RingHom.id ℂ) B)]
      [ConnectedSpace (Sol (RingHom.id ℂ) B)]
      (x : Sol (RingHom.id ℂ) B) :
    Function.Bijective (HdR.integral x)
theorem classOf_inj [Perfect] [SmoothCurve k A] [ConnectedSpace (Sol ι A)]
    (x : Sol ι A) (s t : Ω[A⁄k])
    (h : ∀ γ : πpath x x, regularWord γ [s] = regularWord γ [t]) :
    classOf k A s = classOf k A t := by
  let := ι.toAlgebra
  obtain ⟨e,he⟩ := Perfect.equiv_exists x
  apply Module.Flat.tensorProduct_mk_injective k _ ℂ
  change 1 ⊗ₜ[k] _ = 1 ⊗ₜ[k] _
  apply e.injective
  exact LoopChar.ext fun γ => (he s γ).trans ((h γ).trans (he t γ).symm)
theorem Projection.injective_dR [CurveTopo] [Perfect] [SmoothCurve k A]
    (P : Projection k A) (ι : k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    Function.Injective (HdR.map (IsScalarTower.toAlgHom k A P.B)) := by
  intro s t h
  obtain ⟨s,rfl⟩ := classOf_surjective _ _ s
  obtain ⟨t,rfl⟩ := classOf_surjective _ _ t
  rw [HdR.map_classOf, HdR.map_classOf] at h
  have : IsAnalyticCurve (Sol ι A) := analyticCurve
  have : IsAnalyticCurve (Sol ι P.B) := analyticCurve
  have := (P.connected_iff ι).mpr inferInstance
  obtain ⟨y⟩ := (inferInstance : Nonempty (Sol ι P.B))
  refine classOf_inj ((Sol.restrictC A) y) s t fun γ => ?_
  obtain ⟨γ,rfl⟩ := P.surjective_path ι y y γ
  rw [regularWord.restrict, regularWord.restrict]
  exact congrArg (fun w => HdR.integral y w γ) h
lemma cast_map_map_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Y ≃ₜ X) {x y : X} (γ : πpath x y) :
    ((γ.map ⟨_,e.symm.continuous⟩).map ⟨_,e.continuous⟩).cast
      (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm = γ := by
  obtain ⟨p⟩ := γ
  exact congrArg (fun q => Path.Homotopic.Quotient.mk q) (Path.ext <| funext fun t =>
    e.apply_symm_apply (p t))
lemma regularWord.homeo {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    {σ : K →+* ℂ} [IsAnalyticCurve (Sol ι A)] [IsAnalyticCurve (Sol σ B)]
    (γ : πpath x y) (f : A →ₐ[k] B) (e : Sol σ B ≃ₜ Sol ι A)
    (h : ∀ p a, e p a = p (f a)) (w : List Ω[A⁄k]) :
    regularWord (γ.map ⟨_, e.symm.continuous⟩) (w.map (omegaMapTo K f)) =
      regularWord γ w := by
  rw [← regularWord.mapTo _ f ⟨_,e.continuous⟩ h, ← regularWord.cast _
    (show x = _ from (e.apply_symm_apply x).symm)
    (show y = _ from (e.apply_symm_apply y).symm), cast_map_map_symm]
end OAI.NumberTheory.Transcendence.Curves
theorem _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.ext_iff.{_w0} : ∀ {X : Type _w0} [inst : TopologicalSpace.{_w0} X] {x : X} {f g : OAI.NumberTheory.Transcendence.Curves.LoopChar.{_w0} x}, Eq.{_w0 + 1} f g ↔ ∀ (p : OAI.NumberTheory.Transcendence.Curves.πpath.{_w0} x x), Eq.{1} (f p) (g p) := by intros; refine ⟨by rintro rfl; simp, by intro _h; apply _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.ext; exact _h⟩
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
public class FreeCurve : Prop where
  exists_basis {k : Type} (A : Type) [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] (ι : k →+* ℂ) [ConnectedSpace (Sol ι A)] :
    ∃ α : Type, Finite α ∧ Nonempty (PathBasis (Sol ι A) α)
section
variable {C : Type*} [TopologicalSpace C]
public def LoopChar.hom {x : C} (f : LoopChar x) :
    FundamentalGroup C x →* Multiplicative ℂ where
  toFun p := Multiplicative.ofAdd (f p)
  map_one' := congrArg Multiplicative.ofAdd f.refl
  map_mul' p q := congrArg Multiplicative.ofAdd ((f.trans q p).trans (add_comm ..))
namespace PathBasis
variable {α : Type*} (b : PathBasis C α)
theorem char_ext {x : C} {f g : LoopChar x}
    (h : ∀ i, f (b.gen x i) = g (b.gen x i)) : f = g := by
  have he : f.hom = g.hom := b.hom_ext (fun i => congrArg Multiplicative.ofAdd (h i))
  exact LoopChar.ext fun p => congrArg Multiplicative.toAdd (DFunLike.congr_fun he p)
public def equivLoopChar (x : C) : LoopChar x ≃ₗ[ℂ] (α → ℂ) where
  toFun f i := f (b.gen x i)
  invFun u :=
    LoopChar.mk
      (fun p => (FreeGroup.lift (fun i => Multiplicative.ofAdd (u i))
        (b.equiv p)).toAdd)
      (by simp [add_comm])
  left_inv f := b.char_ext (by simp)
  right_inv u := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem equivLoopChar_apply (x : C) (f : LoopChar x) (i : α) :
    b.equivLoopChar x f i = f (b.gen x i) := rfl
@[simp] theorem equivLoopChar_symm_gen (x : C) (u : α → ℂ) (i : α) :
    (b.equivLoopChar x).symm u (b.gen x i) = u i :=
  congrFun ((b.equivLoopChar x).apply_symm_apply u) i
include b in
theorem finite_loopChar [Finite α] (x : C) : Module.Finite ℂ (LoopChar x) :=
  Module.Finite.equiv (b.equivLoopChar x).symm
include b in
theorem finrank_loopChar [Finite α] (x : C) :
    Module.finrank ℂ (LoopChar x) = Nat.card α := by
  let := Fintype.ofFinite α
  rw [(b.equivLoopChar x).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
public def indexEquiv {β : Type*} [Nonempty C] (b' : PathBasis C β) : α ≃ β :=
  let x := Classical.ofNonempty (α := C)
  Equiv.ofFreeGroupEquiv ((b.loops x).symm.trans (b'.loops x))
end PathBasis
end
public class FreeCover : Prop where
  basis_card {k : Type} [Field k] {L : Line k} (A : Cover L) (ι : k →+* ℂ)
      [ConnectedSpace (A.Pt ι)] :
    ∃ β : Type, Finite β ∧ Nonempty (PathBasis (A.Pt ι) β) ∧
      0 < A.deg ∧ Nat.card β + A.deg = 1 + A.deg * (L.poles ι).card
namespace PathBasis
section
variable {k : Type} [Field k] {L : Line k} {A : Cover L} {ι : k →+* ℂ}
  [ConnectedSpace (A.Pt ι)] [FreeCover] {α : Type*} (b : PathBasis (A.Pt ι) α)
include b
theorem card_cover :
    Nat.card α + A.deg = 1 + A.deg * (L.poles ι).card := by
  obtain ⟨β, _, ⟨b'⟩, _, he⟩ := FreeCover.basis_card A ι
  rwa [Nat.card_congr (b.indexEquiv b')]
theorem card_poles_le : (L.poles ι).card ≤ Nat.card α := by
  obtain ⟨β,_,_,hd,_⟩ := FreeCover.basis_card A ι
  have he := b.card_cover
  cases hc : (L.poles ι).card with
  | zero => exact Nat.zero_le _
  | succ c =>
    rw [hc, Nat.mul_succ] at he
    have : c ≤ A.deg * c := Nat.le_mul_of_pos_left _ hd
    omega
end
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} [ConnectedSpace (Sol ι A)] {α β : Type*}
    (b : PathBasis (Sol ι A) α)
include b in
theorem finite_index [FreeCurve] : Finite α := by
  obtain ⟨β, _, ⟨b'⟩⟩ := FreeCurve.exists_basis A ι
  exact Finite.of_equiv β (b.indexEquiv b').symm
variable [Perfect]
include b in
theorem finrank_hdR [Finite α] :
    Module.finrank k (HdR k A) = Nat.card α := by
  let := ι.toAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sol ι A))
  obtain ⟨e,_⟩ := Perfect.equiv_exists x
  calc
    _ = Module.finrank ℂ (LoopChar x) :=
      (Module.finrank_baseChange (R := ℂ)).symm.trans e.finrank_eq
    _ = _ := b.finrank_loopChar x
include b in
theorem indices_equiv [Finite α] (c : Module.Basis β k (HdR k A)) : Nonempty (α ≃ β) := by
  let := ι.toAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty (Sol ι A))
  obtain ⟨e,_⟩ := Perfect.equiv_exists x
  exact ⟨(Module.Basis.ofEquivFun (b.equivLoopChar x)).indexEquiv ((c.baseChange ℂ).map e)⟩
variable [FreeCurve]
variable (ι)
theorem nonempty_of_basis (c : Module.Basis α k (HdR k A)) :
    Nonempty (PathBasis (Sol ι A) α) := by
  obtain ⟨β, _, ⟨b'⟩⟩ := FreeCurve.exists_basis A ι
  obtain ⟨e⟩ := b'.indices_equiv c
  exact ⟨b'.reindex e⟩
include ι in
theorem finite_hdR : Module.Finite k (HdR k A) := by
  let c := Module.Free.chooseBasis k (HdR k A)
  obtain ⟨b'⟩ := nonempty_of_basis ι c
  have := b'.finite_index
  exact Module.Finite.of_basis c
theorem nonempty_finrank :
    Nonempty (PathBasis (Sol ι A) (Fin (Module.finrank k (HdR k A)))) := by
  have := finite_hdR (A := A) ι
  exact nonempty_of_basis ι (Module.finBasis ..)
end PathBasis
theorem FreeCover.loopChar [FreeCover] {k : Type} [Field k] {L : Line k}
    (A : Cover L) (ι : k →+* ℂ) [ConnectedSpace (A.Pt ι)] (x : A.Pt ι) :
    Module.Finite ℂ (LoopChar x) ∧
      Module.finrank ℂ (LoopChar x) + A.deg = 1 + A.deg * (L.poles ι).card := by
  obtain ⟨α, _, ⟨b⟩, _, he⟩ := FreeCover.basis_card A ι
  exact ⟨b.finite_loopChar x, by rwa [b.finrank_loopChar x]⟩
public def PositiveAround {s : Set ℂ} (a : ℂ) {x : s} (γ : πpath x x) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (u : ℂ) (y : s) (p : πpath x y) (q : Path y y),
    u ≠ 0 ∧ ‖u‖ < ε ∧
    (∀ t, (q t : ℂ) = a + u * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) ∧
    γ = (p.trans (.mk q)).trans p.symm
public class FreeLine : Prop where
  positive {α : Type} [Finite α] (s : Set ℂ) (p : α ↪ ℂ)
    (hs : s = (Set.range p)ᶜ) :
    ∃ b : PathBasis s α, ∀ (x : s) (i : α), PositiveAround (p i) (b.gen x i)
theorem FreeLine.basis_U [FreeLine] (S : Finset ℂ) :
    Nonempty (PathBasis (U S) S) := by
  obtain ⟨b,_⟩ := FreeLine.positive (U S) (Function.Embedding.subtype fun x => x ∈ S)
    (by simp [U])
  exact ⟨b⟩
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.PeriodDefs ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {ι : k →+* ℂ}
public def PiecewiseSmooth (c : ℝ → Sol ι A) : Prop :=
  ContinuousOn c (Set.Icc 0 1) ∧
    ∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧
      ∀ i, i < n → t i < t (i+1) ∧
        ∀ f : A, ContDiffOn ℝ 1 (fun s => c s f) (Set.Icc (t i) (t (i+1)))
public def pullCoeff (c : ℝ → Sol ι A) (e : List (A × A)) (t : ℝ) : ℂ :=
  (e.map fun p => c t p.1 * deriv (fun s => c s p.2) t).sum
public def wordIntegral {ι' : Type*} (w : ι' → ℝ → ℂ) : List ι' → ℝ → ℂ
  | [], _ => 1
  | a :: l, t => ∫ s in (0:ℝ)..t, w a s * wordIntegral w l s
public def periods : Set ℂ :=
  {z | ∃ (A : Type) (_ : CommRing A) (_ : Algebra qbar A) (_ : SmoothCurve qbar A)
    (c : ℝ → Sol (algebraMap qbar ℂ) A),
    PiecewiseSmooth c ∧ (∀ f, c 0 f ∈ qbar) ∧ (∀ f, c 1 f ∈ qbar) ∧
      ∃ l, z = wordIntegral (pullCoeff c) l 1}
public def periodField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar periods
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.PeriodSpec ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic KaehlerDifferential
public class IteratedComparison : Prop where
  word {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      {ι : k →+* ℂ} {x y : Sol ι A}
      (p : Path x y) {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c)
      (h : ∀ t : unitInterval, p t = c t) (l : List (List (A × A))) :
    regularWord (.mk p) (l.map (omegaExpr k)) = wordIntegral (pullCoeff c) l 1
  smooth {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
      {ι : k →+* ℂ} {x y : Sol ι A} (γ : πpath x y) :
    ∃ p : Path x y, (Path.Homotopic.Quotient.mk p = γ) ∧
      (∀ t, SmoothAt p.extend t) ∧ PiecewiseSmooth p.extend
namespace IteratedComparison
variable [IteratedComparison]
theorem mem_periods {A : Type} [CommRing A] [Algebra qbar A] [SmoothCurve qbar A]
    {x y : Sol (algebraMap qbar ℂ) A} (hx : ∀ f, x f ∈ qbar) (hy : ∀ f, y f ∈ qbar)
    (γ : πpath x y) (w : List Ω[A⁄qbar]) :
    regularWord γ w ∈ periods := by
  obtain ⟨p,rfl,-,hc⟩ := smooth γ
  obtain ⟨l,rfl⟩ : ∃ l, List.map (omegaExpr qbar) l = w :=
    by
      induction w with
      | nil => exact ⟨[],rfl⟩
      | cons a w ih =>
        obtain ⟨a,rfl⟩ := exists_omegaExpr a
        obtain ⟨w,rfl⟩ := ih
        exact ⟨a::w,rfl⟩
  exact ⟨A, inferInstance, inferInstance, inferInstance, p.extend, hc,
    by simpa using hx, by simpa using hy, l, word p hc (by simp) l⟩
theorem mem_periods_iff (z : ℂ) :
    z ∈ periods ↔
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra qbar A) (_ : SmoothCurve qbar A)
        (x y : Sol (algebraMap qbar ℂ) A),
        (∀ f, x f ∈ qbar) ∧ (∀ f, y f ∈ qbar) ∧
        ∃ (γ : πpath x y) (w : List Ω[A⁄qbar]), z = regularWord γ w := by
  constructor
  · rintro ⟨A,_,_,_,c,hc,hx,hy,l,rfl⟩
    let p : Path (c 0) (c 1) := ⟨⟨_,hc.1.domRestrict⟩,rfl,rfl⟩
    exact ⟨A,_,_,inferInstance,_,_,hx,hy,.mk p,_,(word p hc (fun _ => rfl) l).symm⟩
  · rintro ⟨_,_,_,_,_,_,hx,hy,γ,w,rfl⟩
    exact mem_periods hx hy γ w
end IteratedComparison
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
open TensorProduct
theorem regularWord.mem_periods [CurveTopo] [IteratedComparison] {ι : k →+* ℂ}
    {x y : Sol ι A} (γ : πpath x y) (w)
    (hx : ∀ f, x f ∈ qbar) (hy : ∀ f, y f ∈ qbar) :
    regularWord γ w ∈ periods := by
  have hi : ∀ r, ι r ∈ qbar := fun r => x.commutes r ▸ hx _
  let := (ι.codRestrict qbar hi).toAlgebra
  let e : Sol (algebraMap qbar ℂ) (qbar ⊗[k] A) ≃ₜ Sol ι A :=
    Sol.tensorHomeomorph
  have h (p : Sol ι A) (hp : ∀ f, p f ∈ qbar) (f : qbar ⊗[k] A) : e.symm p f ∈ qbar := by
    induction f with
    | zero => rw [map_zero]; exact qbar.zero_mem
    | add a b ha hb => rw [map_add]; exact qbar.add_mem ha hb
    | tmul a b =>
      change Sol.extendTensor (σ := algebraMap qbar ℂ) p (a ⊗ₜ[k] b) ∈ _
      erw [Sol.extendTensor_tmul]
      exact qbar.mul_mem a.property (hp _)
  have : IsAnalyticCurve (Sol ι A) := analyticCurve
  have : IsAnalyticCurve (Sol (algebraMap qbar ℂ) (qbar ⊗[k] A)) := analyticCurve
  rw [← regularWord.homeo γ Algebra.TensorProduct.includeRight e (fun _ _ => rfl)]
  exact IteratedComparison.mem_periods (h x hx) (h y hy) _ _
theorem regularWord.mem_periodField [CurveTopo] [IteratedComparison] {ι : k →+* ℂ}
    {x y : Sol ι A} (γ : πpath x y) (w)
    (hx : ∀ f, x f ∈ qbar) (hy : ∀ f, y f ∈ qbar) :
    regularWord γ w ∈ periodField :=
  IntermediateField.subset_adjoin _ _ (regularWord.mem_periods γ w hx hy)
public class OrdinaryLoopField : Prop where
  upper {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι : k →+* ℂ} {x y : Sol ι A} (γ : πpath x y) (w : List Ω[A⁄k])
    (hx : ∀ f, x f ∈ qbar) (hy : ∀ f, y f ∈ qbar) :
    regularWord γ w ∈ periodField
  lower (F : IntermediateField qbar ℂ)
    (h : ∀ (L : Line qbar), 2 ≤ (L.poles (algebraMap qbar ℂ)).card →
      ∀ (B : Cover L), GeoConn qbar B →
      ∀ x : Sol (algebraMap qbar ℂ) B, (∀ f, x f ∈ qbar) →
      ∀ n : ℕ, ∃ (α : Type) (_ : Fintype α) (ω : α → Ω[B⁄qbar]),
        Submodule.span qbar (Set.range (fun i => classOf qbar B (ω i))) = ⊤ ∧
        ∀ (γ : πpath x x) (w : List α), w.length ≤ n →
          regularWord γ (w.map ω) ∈ F) :
    periodField ≤ F
end OAI.NumberTheory.Transcendence.Curves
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
local instance _mtInst_24 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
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
local instance _mtInst_25 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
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

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Pole ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Topology Filter unitInterval
variable {C : Type*} [TopologicalSpace C] [Plots C] {x y : C}
namespace HasPathDerivAt
variable {F : PathFn x ℂ} {ω : (ℂ → C) → ℂ → ℂ}
theorem chain {γ : πpath x y} (h : HasPathDerivAt F γ ω)
    {f : ℂ → ℂ} {d} (hf : HasDerivAt f d (F γ)) :
    HasPathDerivAt (fun _ δ => f (F δ)) γ (fun p z => d * ω p z) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨_, hg.comp f, ?_⟩
  rintro p t rfl hp
  exact (hg.self.symm ▸ hf : HasDerivAt f d (g (p t))).comp t (h rfl hp)
theorem branch_continuousAt [IsAnalyticCurve C] {T : Type*} [TopologicalSpace T]
    {p : T → C} {q : ∀ t, πpath x (p t)} {t : T}
    (h : HasPathDerivAt F (q t) ω) (hp : ContinuousAt p t) (hq : BranchAt p q t) :
    ContinuousAt (fun u => F (q u)) t := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨e, he⟩ := IsAnalyticCurve.charts (p t)
  have : ContinuousAt g (p t) := by
    refine ((h (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
      (e.continuousAt he)).congr ?_
    filter_upwards [e.eventually_left_inv he] with _ h
    exact congrArg g h
  exact (this.comp hp).congr (EventuallyEq.symm (hg.branch hq))
end HasPathDerivAt
@[simp] theorem iteratedIntegral_cast (γ : πpath x y)
    {x' y' : C} (hx : x' = x) (hy : y' = y) (l) :
    iteratedIntegral (γ.cast hx hy) l = iteratedIntegral γ l := by
  subst_vars
  simp
namespace OneForm
public def dlog (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0) : OneForm C :=
  mul _ (fun z => (hf z).inv (hne z)) (d f hf)
variable (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0)
theorem dlog_eval {p : ℂ → C} {t} (hp : HolAt p t) :
    (dlog f hf hne).eval p t = deriv (f ∘ p) t / f (p t) := by
  rw [dlog, mul_eval, d_eval _ _ hp, div_eq_inv_mul]
variable [IsAnalyticCurve C]
theorem exp_dlog (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [dlog f hf hne]) = f y / f x := by
  have : Complex.exp (-iteratedIntegral γ [dlog f hf hne]) * f y = f x := by
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, .const ..⟩
    refine (((single_deriv ..).chain ((hasDerivAt_id' _).neg.cexp)).mul
      (pathDeriv_of_hol f hf _)).congr ?_
    rintro p t rfl hp
    rw [dlog, mul_eval]
    field_simp [hne]
    simp
  rw [eq_div_iff (hne x), ← this, Complex.exp_neg]
  simp
theorem integral_dlog (p : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) = f (p t) / f (p 0)) :
    iteratedIntegral (.mk p) [dlog f hf hne] = l 1 - l 0 := by
  let g (t) := iteratedIntegral (.mk (p.subpath 0 t)) [dlog f hf hne] - (l t - l 0)
  have hg : Continuous g :=
    Continuous.sub (continuous_iff_continuousAt.mpr (fun t => (single_deriv ..).branch_continuousAt
      (p.continuous.continuousAt) (branchAt_subpath p 0 t))) (hl.sub continuous_const)
  have h : Set.range g ⊆ Set.range (fun n : ℤ => n * tatePeriod) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (g t) = 1 from
      Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (by rw [exp_dlog, he]))
    exact ⟨n, hn.symm⟩
  have eq : g 1 = g 0 :=
    Set.Countable.isTotallyDisconnected (Set.countable_range _) _ h (isPreconnected_range hg)
      (Set.mem_range_self _) (Set.mem_range_self _)
  simpa [g, sub_eq_zero] using eq
end OneForm
theorem single_conjugate [IsAnalyticCurve C] (γ : πpath x y) (δ : πpath y y) (ω) :
    iteratedIntegral ((γ.trans δ).trans γ.symm) [ω] = iteratedIntegral δ [ω] := by
  rw [single_trans, single_trans, add_comm (iteratedIntegral γ _),
    add_assoc, ← single_trans]
  simp
section
variable {α : Type} (p : α ↪ ℂ)
theorem poleForm_eq_dlog (i : α) :
    poleForm p i =
      OneForm.dlog (fun z : poleDomain p => (z : ℂ) - p i)
        (fun _ => regAt_subtype_val.sub regAt_const)
        (fun z => sub_ne_zero.mpr (ne_pole p z i)) := by
  apply OneForm.ext; intro f t hf
  rw [OneForm.dlog_eval _ _ _ hf, poleForm_eval _ _ hf]
  simp only [Function.comp_def, deriv_sub_const]
variable [Finite α] {x y : poleDomain p}
theorem exp_single_pole (i) (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [poleForm p i]) =
      ((y : ℂ) - p i) / ((x : ℂ) - p i) := by
  rw [poleForm_eq_dlog, OneForm.exp_dlog]
theorem single_pole_log (i) (γ : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) =
      ((γ t : ℂ) - p i) / ((γ 0 : ℂ) - p i)) :
    iteratedIntegral (.mk γ) [poleForm p i] = l 1 - l 0 := by
  rw [poleForm_eq_dlog]
  exact OneForm.integral_dlog _ _ _ _ _ hl he
theorem single_pole_small (i) (γ : Path x x) (a : ℂ)
    (h : ∀ t, ‖(γ t : ℂ) - a‖ < ‖a - p i‖) :
    iteratedIntegral (.mk γ) [poleForm p i] = 0 := by
  have ha : 0 < ‖a - p i‖ := lt_of_le_of_lt (norm_nonneg _) (h 0)
  have h' := norm_pos_iff.mp ha
  let f (z : poleDomain p) := ((z : ℂ) - p i)/(a - p i)
  have hf (z) : f z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (ne_pole p z i)) h'
  rw [single_pole_log p i γ (fun t => Complex.log (f (γ t)))]
  · simp
  · refine (show Continuous (f ∘ γ) by unfold f; fun_prop).clog (fun t => ?_)
    have : ‖f (γ t) - 1‖ < 1 := by
      rw [show f (γ t) - 1 = ((γ t : ℂ) - a)/(a - p i) by unfold f; field_simp; ring]
      rw [norm_div]
      exact (div_lt_one ha).mpr (h t)
    exact Complex.ball_one_subset_slitPlane (by rw [Metric.mem_ball, dist_eq_norm]; exact this)
  · intro t
    rw [Complex.exp_sub, Complex.exp_log (hf _), Complex.exp_log (hf _)]
    exact div_div_div_cancel_right₀ h' _ _
variable [DecidableEq α]
theorem PositiveAround.single_pole (i j : α) (γ : πpath x x)
    (h : PositiveAround (p j) γ) :
    iteratedIntegral γ [poleForm p i] = if i = j then tatePeriod else 0 := by
  split
  · subst j
    obtain ⟨u, y, a, q, hu, -, hq, rfl⟩ := h 1 one_pos
    rw [single_conjugate, single_pole_log p _ _ (fun t => tatePeriod * (t : ℝ)) (by fun_prop)]
    · simp
    intro t
    rw [hq, hq]
    simp [tatePeriod, mul_div_cancel_left₀ _ hu]
  · rename_i ne
    obtain ⟨u, y, a, q, -, hu, hq, rfl⟩ :=
      h ‖p j - p i‖ (norm_pos_iff.mpr (sub_ne_zero.mpr (p.injective.ne (Ne.symm ne))))
    rw [single_conjugate]
    apply single_pole_small _ _ _ (p j)
    intro t
    simpa [hq, Complex.norm_exp] using hu
theorem exists_normal_pole_basis [FreeLine] :
    ∃ b : PathBasis (poleDomain p) α, ∀ (x) (i j : α),
      iteratedIntegral (b.gen x j) [poleForm p i] = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := FreeLine.positive (poleDomain p) p rfl
  exact ⟨b, fun x i j => PositiveAround.single_pole p _ _ _ (h x j)⟩
open MixedTate Matrix Series
theorem exists_adjusted_matrix [FreeLine] (x y : poleDomain p)
    {n : ℕ} (L R : TWords ℂ α n) (hL : aug L = 1) (hR : aug R = 1) :
    ∃ P : TMatrix (Word α n), IsWordMatrix (Submodule.span ℚ
      (Set.range (fun γ : πpath x y => L * poleHolonomy p (.fin n) γ * R))) P := by
  obtain ⟨b, hb⟩ := exists_normal_pole_basis p
  let B := b.comparison n (poleForm p) x y
  let F : TWords ℂ α n →ₗ[ℂ] TWords ℂ α n := (LinearMap.mulRight _ R).comp
    ((LinearMap.mulLeft _ L).comp B)
  have ht : TriDeg (fun w : Word α n => (w.val.length : ℤ)) tatePeriod (Series.toMatrix F) := by
    intro v w h
    dsimp only at h ⊢
    have hw : (B (W w.val)).OrderGE v.val.length :=
      b.orderGE_lift _ _ _ ((orderGE_W _).mono (by omega))
    rw [Series.toMatrix_apply]
    change (L * B (W w.val) * R) v.val = _
    rw [(hw.mul_left L).leading_mul_right, hw.leading_mul_left, hL, hR, one_mul, mul_one,
      ← Series.toMatrix_apply B v w]
    unfold B PathBasis.comparison
    rw [b.tri_lift (r := tatePeriod) _ _ _ _ _ _ (by omega), zpow_natCast]
    · split
      · subst v; rfl
      · rfl
    · intro hn i j
      change holonomy _ _ _ _ = _
      rw [holonomy_apply _ _ (show (Bound.fin n).Allows [i].length from hn)]
      exact hb x i j
  let P := TMatrix.ofMatrix _ _ ht
  refine ⟨P, fun _ => rfl, ?_⟩
  have hcol : wordColumn P = (fun w => F (W w.val)) := by
    funext w
    apply Series.coeff_injective
    funext v
    rw [coeff_eq, coeff_eq, wordColumn_coeff]
    exact Series.toMatrix_apply _ _ _
  have hpath (γ : πpath x y) :
      L * poleHolonomy p (.fin n) γ * R = F (b.betti ℂ n γ) := by
    unfold poleHolonomy
    rw [← b.comparison_betti]
    rfl
  simp_rw [hcol, hpath]
  exact (b.span_apply x y (F.restrictScalars ℚ)).symm
theorem exists_path_matrix [FreeLine] (x y : poleDomain p) (n : ℕ) :
    ∃ P, IsPathMatrix p x y n P := by
  simpa only [one_mul, mul_one] using! exists_adjusted_matrix p x y (n := n) 1 1 (map_one _) (map_one _)
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Line ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Analytic KaehlerDifferential Polynomial
variable {α k : Type} [Field k] (p : α ↪ k)
public def poleMap {K : Type} [Field K] (ι : k →+* K) : α ↪ K :=
  p.trans ⟨ι, ι.injective⟩
@[simp] theorem poleMap_apply {K : Type} [Field K] (ι : k →+* K) (i) :
    poleMap p ι i = ι (p i) := rfl
variable [Finite α]
public def poleLine : Line k := .punctured (Set.finite_range p).toFinset
theorem poleLine_eval {M : Type*} [CommRing M] (ι : k →+* M) (z : M) :
    IsUnit ((poleLine p).d.eval₂ ι z) ↔ ∀ i, IsUnit (z - ι (p i)) := by
  simp [poleLine, Line.punctured, eval₂_finsetProd]
public def polePt {M : Type*} [CommRing M] (ι : k →+* M) (z : M)
    (hz : ∀ i, IsUnit (z - ι (p i))) : Sol ι (poleLine p).R :=
  (poleLine p).eval ι z ((poleLine_eval ..).mpr hz)
@[simp] theorem polePt_t {M : Type*} [CommRing M] (ι : k →+* M) (z : M) (hz) :
    polePt p ι z hz (poleLine p).t = z :=
  Line.eval_t ..
theorem isUnit_t_sub {M : Type*} [CommRing M] {ι : k →+* M}
    (x : Sol ι (poleLine p).R) (i : α) : IsUnit (x (poleLine p).t - ι (p i)) :=
  (poleLine_eval ..).mp (Line.eval_isUnit _ x) i
public def poleUnit (i : α) : (poleLine p).Rˣ :=
  (isUnit_t_sub p (ι := algebraMap k (poleLine p).R)
    ⟨RingHom.id _, fun _ => rfl⟩ i).unit
theorem poleUnit_val (i : α) :
    (poleUnit p i : (poleLine p).R) = (poleLine p).t - algebraMap _ _ (p i) := rfl
public def poleDlog (i : α) : Ω[(poleLine p).R⁄k] :=
  (poleUnit p i)⁻¹.val • D k _ (poleLine p).t
theorem poleDlog_eq (i : α) :
    poleDlog p i = ((poleUnit p i)⁻¹).val • D k _ (poleUnit p i).val := by
  simp [poleUnit_val, poleDlog]
variable (ι : k →+* ℂ)
theorem U_poleLine :
    U ((poleLine p).poles ι) = poleDomain (poleMap p ι) := by
  ext
  simp only [U, Set.mem_compl_iff, Finset.mem_coe, Line.mem_poles,
    mem_poleDomain, poleMap_apply]
  simpa only [isUnit_iff_ne_zero, sub_ne_zero] using poleLine_eval p ι _
public def poleEquiv : Sol ι (poleLine p).R ≃ₜ poleDomain (poleMap p ι) where
  toFun x := ⟨x (poleLine p).t, (mem_poleDomain ..).mpr fun i =>
    sub_ne_zero.mp (isUnit_t_sub p x i).ne_zero⟩
  invFun z := polePt p ι z (fun i => (sub_ne_zero.mpr (ne_pole _ z i)).isUnit)
  left_inv _ := Line.sol_ext _ (polePt_t ..)
  right_inv _ := Subtype.ext (polePt_t ..)
  continuous_toFun := (Sol.continuous_apply _).subtype_mk _
  continuous_invFun := by
    have : Topology.IsOpenEmbedding (fun x : Sol ι (poleLine p).R => x (poleLine p).t) :=
      (Sol.polynomialHomeo ι).isOpenEmbedding.comp
        (Sol.isOpenEmbedding_restrict_away _ (poleLine p).d)
    rw [this.isInducing.continuous_iff]
    exact (continuous_subtype_val : Continuous (Subtype.val : poleDomain (poleMap p ι) → ℂ)).congr
      (fun z => (polePt_t p ι z.val _).symm)
theorem poleEquiv_apply (x) :
    (poleEquiv p ι x : ℂ) = x (poleLine p).t := rfl
@[simp] theorem poleEquiv_symm_t (z) :
    (poleEquiv p ι).symm z (poleLine p).t = z :=
  congrArg Subtype.val ((poleEquiv p ι).apply_symm_apply _)
theorem hol_poleEquiv (x) : HolAt (poleEquiv p ι) x :=
  (Sol.regAt_apply _ _).subtype_mk _
theorem pathConnected_poleLine : PathConnectedSpace (Sol ι (poleLine p).R) :=
  (poleEquiv p ι).symm.surjective.pathConnectedSpace (poleEquiv p ι).symm.continuous
variable {ι}
theorem oneForm_poleDlog (i) :
    oneForm ι (poleDlog p i) =
      OneForm.pull _ (hol_poleEquiv p ι) (poleForm (poleMap p ι) i) := by
  apply OneForm.ext; intro f z hf
  have := (hol_poleEquiv p ι _).comp hf
  have hi : f z ((poleUnit p i)⁻¹).val = (f z (poleLine p).t - ι (p i))⁻¹ := by
    rw [← show f z (poleUnit p i).val = f z (poleLine p).t - ι (p i) from by simp [poleUnit_val]]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [OneForm.pull_eval _ _ _ hf, poleForm_eval _ _ this, div_eq_inv_mul, poleDlog,
    oneForm_eval_smul, oneForm_eval_D _ hf, hi]
  rfl
section
variable [CurveTopo]
local instance _mtInst_26 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
theorem poleHolonomy_map {x y : Sol ι (poleLine p).R} (γ : πpath x y) (b : Bound) :
    poleHolonomy (poleMap p ι) b (γ.map (poleEquiv p ι)) =
      regularHolonomy (poleDlog p) b γ := by
  rw [poleHolonomy, holonomy_map _ _ _ _ (hol_poleEquiv p ι)]
  unfold regularHolonomy
  congr 1
  exact funext fun _ => (oneForm_poleDlog p _).symm
theorem ordinaryRat_poleEquiv (x y : Sol ι (poleLine p).R) (n : ℕ) :
    ordinaryRat (poleMap p ι) (poleEquiv p ι x) (poleEquiv p ι y) n =
      Submodule.span ℚ (Set.range (fun γ : πpath x y =>
        regularHolonomy (poleDlog p) (.fin n) γ)) := by
  rw [ordinaryRat, ← (PathBasis.viaHomeo (poleEquiv p ι) x y).surjective.range_comp]
  simp_rw [← poleHolonomy_map]
  rfl
variable [DecidableEq α] [FreeLine] (ι)
theorem poleLine_normal :
    ∃ b : PathBasis (Sol ι (poleLine p).R) α, ∀ x i j,
      b.firstPeriod (poleDlog p) x i j = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := exists_normal_pole_basis (poleMap p ι)
  refine ⟨b.comapHomeo (poleEquiv p ι), fun x i j => ?_⟩
  have := poleHolonomy_map p ((b.comapHomeo (poleEquiv p ι)).gen x j) .top
  rw [b.map_comapHomeo_gen] at this
  rw [← h (poleEquiv p ι x)]
  replace this := congrArg (fun s => s [i]) this.symm
  have t : Bound.top.Allows [i].length := trivial
  rw [regularHolonomy_apply _ _ t, poleHolonomy, holonomy_apply _ _ t] at this
  exact this
omit [DecidableEq α] in
include ι in
theorem poleDlog_basis [Perfect] : IsFormBasis (poleDlog p) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨b, h⟩ := poleLine_normal p ι
  have := pathConnected_poleLine p ι
  obtain ⟨_, hh⟩ := b.exists_isFormBasis
  have := Module.Finite.of_basis hh.basis
  let x : Sol ι (poleLine p).R := Classical.ofNonempty
  have hi : LinearIndependent k (fun i => classOf k _ (poleDlog p i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf j
    let g := (LoopChar.eval (b.gen x j)).comp (HdR.integral x)
    have hg (i) : g (classOf k _ (poleDlog p i)) = if i = j then tatePeriod else 0 :=
      h x i j
    replace hf := congrArg g hf
    simp only [map_sum, map_smulₛₗ, hg, map_zero, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hf
    exact (map_eq_zero _).mp ((mul_eq_zero.mp hf).resolve_right tatePeriod_ne_zero)
  exact ⟨hi, hi.span_eq_top_of_card_eq_finrank' (by rw [b.finrank_hdR, Nat.card_eq_fintype_card])⟩
end
theorem exists_polePt {z : poleDomain (poleMap p ι)} (hz : (z : ℂ) ∈ Set.range ι) :
    ∃ x : Sol (RingHom.id k) (poleLine p).R, poleEquiv p ι (x.map ι) = z := by
  obtain ⟨a, ha⟩ := hz
  have h (i) : IsUnit (a - p i) := by
    refine (sub_ne_zero.mpr ?_).isUnit
    rintro rfl
    exact ne_pole _ z i ha.symm
  refine ⟨polePt p (RingHom.id k) a h, Subtype.ext ?_⟩
  exact (congrArg ι (polePt_t ..)).trans ha
section
variable {p : α ↪ ℂ} {x y : poleDomain p} [CurveTopo] [IteratedComparison]
theorem ordinaryRat_period (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar)
    {n : ℕ} {v : TWords ℂ α n} (hv : v ∈ ordinaryRat p x y n)
    (w : Word α n) :
    v w ∈ periodField := by
  obtain ⟨p, rfl⟩ : ∃ q : α ↪ qbar, poleMap q (algebraMap qbar ℂ) = p :=
    ⟨⟨fun i => ⟨_, hp i⟩, fun _ _ e => p.injective (congrArg Subtype.val e)⟩, rfl⟩
  obtain ⟨x, rfl⟩ := exists_polePt p (z := x) ⟨⟨_, hx⟩, rfl⟩
  obtain ⟨y, rfl⟩ := exists_polePt p (z := y) ⟨⟨_, hy⟩, rfl⟩
  rw [ordinaryRat_poleEquiv] at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨γ, rfl⟩ := h
    rw [regularHolonomy_apply _ _ w.2]
    exact regularWord.mem_periodField γ _ (fun a => (x a).property) (fun a => (y a).property)
  | zero => simp
  | add _ _ _ _ hv hu => rw [Series.add_apply]; exact periodField.add_mem hv hu
  | smul a _ _ hv =>
    rw [Series.smul_apply, Rat.smul_def]
    exact periodField.mul_mem (by simp) hv
theorem IsPathMatrix.period [DecidableEq α] {n P} (h : IsPathMatrix p x y n P)
    (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar) (i j) :
    P.P i j ∈ periodField := by
  rw [← wordColumn_coeff]
  exact ordinaryRat_period hp hx hy (h.column_mem j) i
theorem poleHolonomy_period (hp : ∀ i, p i ∈ qbar)
    (hx : (x : ℂ) ∈ qbar) (hy : (y : ℂ) ∈ qbar)
    (γ : πpath x y) (l) :
    poleHolonomy p .top γ l ∈ periodField := by
  have := ordinaryRat_period hp hx hy (poleHolonomy_mem p l.length γ) ⟨l, le_rfl⟩
  simpa [poleHolonomy, holonomy_apply] using this
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PolylogCoeff ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
variable {s : List ℕ}
@[simp] theorem code_nil : code [] = [] := rfl
theorem code_append (s t : List ℕ) : code (s ++ t) = code t ++ code s := by
  simp [code]
theorem code_singleton (k : ℕ) :
    code [k] = List.replicate (k-1) false ++ [true] := by
  simp [code]
@[simp] theorem code_count_true (s : List ℕ) : (code s).count true = s.length := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih => simp [code_append, code_singleton, ih, List.count_replicate]
theorem code_length (hs : ∀ k ∈ s, 0 < k) : (code s).length = s.sum := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih =>
    rw [code_append, code_singleton]
    simp [or_imp, forall_and] at hs
    simp
    rw [ih hs.1]
    omega
theorem code_end (s : List ℕ) : (code s).getLast? ≠ some false := by
  cases s with
  | nil => simp
  | cons k s =>
    rw [show k :: s = [k] ++ s from rfl, code_append, code_singleton, ← List.append_assoc]
    simp
theorem Admissible.code_head (hs : Admissible s) :
    (code s).head? ≠ some true := by
  cases s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k =>
    have := hs.2 k (by simp)
    rw [code_append, code_singleton, show k-1 = (k-2)+1 by omega, List.replicate_succ]
    simp
namespace Confluence
public inductive Letter
  | X
  | Y
  | Z (i : ℕ)
deriving DecidableEq
open Letter
public abbrev W := List Letter
public def merge : Letter → Bool
  | X => false
  | _ => true
public def pureLetter : Bool → Letter
  | false => X
  | true => Y
public def aux : Bool → Letter
  | false => X
  | true => Z 0
@[simp] theorem merge_aux (b : Bool) : merge (aux b) = b := by cases b <;> rfl
@[simp] theorem merge_false (a : Letter) : merge a = false ↔ a = X := by
  cases a <;> simp [merge]
public def EndOK (w : W) : Prop := w.getLast? ≠ some X
public structure Legal (w : W) : Prop where
  ok : EndOK w
  first : w.head? ≠ some Y
public def Safe : W → Prop
  | [] => True
  | X :: _ => True
  | Y :: _ => False
  | Z _ :: w => Safe w
public def IsPure (w : W) : Prop := ∀ i, Z i ∉ w
variable {w : W} {a : Letter} {v : List Bool}
@[simp] theorem legal_nil : Legal [] := ⟨by simp [EndOK], by simp⟩
theorem endOK_cons :
    EndOK (a :: w) ↔ EndOK w ∧ (w = [] → a ≠ X) := by
  cases w <;> simp [EndOK]
theorem legal_cons :
    Legal (a :: w) ↔ EndOK (a :: w) ∧ a ≠ Y := by
  exact ⟨fun h => ⟨h.ok, by simpa using h.first⟩,
    fun h => ⟨h.1, by simpa using h.2⟩⟩
theorem legal_aux (hv : v.getLast? ≠ some false) : Legal (v.map aux) := by
  constructor
  · rw [EndOK, List.getLast?_map]
    rcases h : v.getLast? with _|(_|_) <;> simp_all [aux]
  · rw [List.head?_map]
    simp [Option.map_eq_some_iff, aux]
theorem endOK_merge : (w.map merge).getLast? ≠ some false ↔ EndOK w := by
  simp [EndOK, Option.map_eq_some_iff]
theorem merge_head :
    (w.map merge).head? ≠ some true ↔ w.head?.getD X = X := by
  rw [List.head?_map]
  cases w.head? <;> simp
open Finset
public def r (a : Letter) (t : ℝ) : ℝ := if a = Y then 1 else t
public def f (t : ℝ) : W → ℕ → ℝ
  | [] => fun n => if n = 0 then 1 else 0
  | a :: w => fun n =>
      if a = X then f t w n / n
      else -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) / n
@[simp] theorem f_nil (t : ℝ) (n : ℕ) : f t [] n = if n = 0 then 1 else 0 := rfl
@[simp] theorem f_X (t : ℝ) (w : W) (n : ℕ) :
    f t (X :: w) n = f t w n / n := rfl
theorem f_cons {a : Letter} (ha : a ≠ X) (t : ℝ) (w : W) (n : ℕ) :
    f t (a :: w) n =
      -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) / n := by
  exact if_neg ha
@[simp] theorem f_zero (t : ℝ) (w : W) : f t w 0 = if w = [] then 1 else 0 := by
  cases w <;> rw [f] <;> simp
theorem differentiable_f (w : W) (n : ℕ) :
    Differentiable ℝ (fun t => f t w n) := by
  induction w generalizing n with
  | nil => exact differentiable_const _
  | cons a w ih =>
    by_cases ha : a = X
    · subst a; exact (ih n).div_const _
    simp_rw [f_cons ha]
    refine .div_const (.neg (.fun_sum (fun m _ => .mul (.pow ?_ _) (ih m)))) _
    unfold r
    by_cases a = Y <;> simp [*]
variable {t : ℝ} {n : ℕ}
public def major (d n : ℕ) : ℝ := (4:ℝ)^d / Real.sqrt (n + 1)
theorem major_pos (d n : ℕ) : 0 < major d n := by unfold major; positivity
theorem major_succ (d n : ℕ) : major d n ≤ major (d+1) n := by
  unfold major; gcongr <;> simp
theorem summable_major (d : ℕ) : Summable (fun n => major d n / n) := by
  refine ((Real.summable_one_div_nat_rpow.mpr
    (show 1 < (1:ℝ)/2 + 1 by norm_num)).mul_left ((4:ℝ)^d)).of_nonneg_of_le
      (fun n => div_nonneg (major_pos d n).le (by positivity)) ?_
  intro n
  rcases n.eq_zero_or_pos with rfl|hn
  · simp; positivity
  unfold major
  rw [Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, mul_one_div,
    div_div]
  gcongr
  simp
open Real (sqrt) in
theorem avg_major (d n : ℕ) :
    (∑ m ∈ range n, major d m) / n ≤ major (d+1) n := by
  have hsum (k : ℕ) : (∑ m ∈ range k, major d m) ≤ (4:ℝ)^d * (2 * sqrt k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      apply (add_le_add_left ih _).trans
      rw [major, div_eq_mul_inv, ← mul_add, Nat.cast_succ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← le_sub_iff_add_le', inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity),
        Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)]
  rcases n.eq_zero_or_pos with rfl|hn
  · simpa using (major_pos (d+1) 0).le
  rw [div_le_iff₀ (by positivity)]
  apply (hsum n).trans
  rw [major, pow_succ, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),
    Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),
    show (1:ℝ) ≤ n by exact_mod_cast hn]
theorem div_nat_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x / n ≤ x := by
  cases n with
  | zero => simpa
  | succ n => exact div_le_self hx (by simp)
private theorem avg_bound {g : ℕ → ℝ} {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m < n, |g m| ≤ major d m * c) :
    |-(∑ m ∈ range n, g m) / n| ≤ major (d+1) n * c := by
  rw [abs_div, abs_neg, Nat.abs_cast]
  apply le_trans _ (mul_le_mul_of_nonneg_right (avg_major d n) hc)
  rw [div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => h m (mem_range.mp hm))
theorem r_mem (ht : t ∈ Set.Icc 0 1) (a : Letter) :
    t ≤ r a t ∧ r a t ≤ 1 := by unfold r; split <;> simp [ht.2]
theorem abs_f_le (ht : t ∈ Set.Icc 0 1) (w : W) (n : ℕ) :
    |f t w n| ≤ major w.length n := by
  induction w generalizing n with
  | nil => cases n <;> simp [major]
  | cons a w ih =>
    by_cases h : a = X
    · subst a
      rw [f_X, abs_div, Nat.abs_cast]
      exact (div_nat_le (abs_nonneg _) n).trans ((ih n).trans (major_succ ..))
    rw [f_cons h, ← mul_one (major _ _)]
    refine avg_bound zero_le_one fun m _ => ?_
    obtain ⟨h₁,h₂⟩ := r_mem ht a
    rw [abs_mul, abs_pow, abs_of_nonneg (ht.1.trans h₁), mul_one]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀
      (ht.1.trans h₁) h₂)) (ih _)
open Filter Topology
theorem tendsto_major (d : ℕ) : Tendsto (major d) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
open Real (sqrt) in
private theorem major_backward (d m k : ℕ) :
    major d m ≤ major d (m+k) * (k+1) := by
  unfold major
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Nat.cast_add, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring_nf
  nlinarith [show 0 ≤ (m:ℝ) * k^2 by positivity]
public def Usable (w : W) (A : ℝ) : Prop :=
  A ∈ Set.Ico (0:ℝ) 1 ∨ (A = 1 ∧ w.head?.getD X = X)
theorem Legal.bound (hw : Legal w) {A : ℝ} (hA : Usable w A) :
    ∃ C : ℝ, ∀ t ∈ Set.Icc 0 A, ∀ n, n * |f t w n| ≤ major w.length n * C := by
  have ha : A ≤ 1 := hA.elim (fun h => h.2.le) fun h => h.1.le
  cases w with
  | nil => exact ⟨0, fun t _ n => by cases n <;> simp⟩
  | cons x w =>
    cases x with
    | Y => exact False.elim (hw.first rfl)
    | X =>
      refine ⟨1, fun t ht n => ?_⟩
      rw [f_X, abs_div, Nat.abs_cast, mul_one]
      rcases n.eq_zero_or_pos with rfl|hn
      · simpa using (major_pos _ _).le
      rw [mul_div_cancel₀ _ (by positivity)]
      exact (abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)
    | Z i =>
      have ⟨ha₀,ha₁⟩ : A ∈ Set.Ico (0:ℝ) 1 := by
        simpa [Usable] using hA
      let g (k : ℕ) : ℝ := (k+1) * A^k
      have gs : Summable g := by
        have hz : ‖A‖ < 1 := by rwa [Real.norm_of_nonneg ha₀]
        simpa [g, add_mul] using (summable_pow_mul_geometric_of_norm_lt_one 1 hz).add
          (summable_geometric_of_norm_lt_one hz)
      refine ⟨∑' k, g k, fun t ht n => ?_⟩
      rw [f_cons (by simp), abs_div, abs_neg, Nat.abs_cast,
        show r (Z i) t = t from rfl]
      have s : (∑ m ∈ range n, g (n-m)) ≤ ∑' k, g k := by
        rw [← sum_image]
        · exact gs.sum_le_tsum _ (fun k _ => by unfold g; positivity)
        · intro k hk m hm h
          simp only [mem_coe, mem_range] at hk hm
          omega
      apply le_trans _ (mul_le_mul_of_nonneg_left s (major_pos ..).le)
      rcases n.eq_zero_or_pos with rfl|hn
      · simp
      rw [mul_div_cancel₀ _ (by positivity), mul_sum]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => ?_)
      rw [abs_mul, abs_pow, abs_of_nonneg ht.1, mul_comm]
      unfold g
      rw [← mul_assoc]
      have hmaj := major_backward (Z i :: w).length m (n-m)
      rw [Nat.add_sub_of_le (mem_range.mp hm).le] at hmaj
      exact mul_le_mul (((abs_f_le ⟨ht.1,ht.2.trans ha⟩ _ _).trans (major_succ ..)).trans hmaj)
        (pow_le_pow_left₀ ht.1 ht.2 _) (pow_nonneg ht.1 _) (le_trans (major_pos ..).le hmaj)
public def G (w : W) (t : ℝ) : ℝ := ∑' n, f t w n
@[simp] theorem G_nil (t : ℝ) : G [] t = 1 := by simp [G]
variable {A : ℝ}
theorem Legal.majorized (hw : Legal w) (hA : Usable w A) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ t ∈ Set.Icc 0 A, ‖f t w n‖ ≤ u n := by
  obtain ⟨C, h⟩ := hw.bound hA
  refine ⟨fun n => if n = 0 then 1 else major w.length n / n * C, ?_, ?_⟩
  · refine (summable_congr_atTop ?_).mpr ((summable_major w.length).mul_right C)
    filter_upwards [eventually_ne_atTop 0] with n hn using if_neg hn
  intro n t ht
  rcases n.eq_zero_or_pos with rfl|hn
  · simp; split <;> simp
  dsimp only
  rw [if_neg hn.ne', div_mul_eq_mul_div, le_div_iff₀' (by positivity), Real.norm_eq_abs]
  exact h t ht n
theorem Legal.summable (hw : Legal w) (ht : Usable w t) :
    Summable (f t w) := by
  obtain ⟨_, hu, h⟩ := hw.majorized ht
  have h0 : 0 ≤ t := ht.elim (fun x => x.1) (fun x => by simp [x.1])
  exact hu.of_norm_bounded (fun n => h n t ⟨h0, le_rfl⟩)
theorem Legal.uniform (hw : Legal w) (hA : Usable w A) :
    TendstoUniformlyOn (fun k t => ∑ n ∈ range k, f t w n) (G w)
      atTop (Set.Icc 0 A) := by
  obtain ⟨_, hu, h⟩ := hw.majorized hA
  exact tendstoUniformlyOn_tsum_nat hu h
theorem Legal.decay (hw : Legal w) (hA : Usable w A) :
    TendstoUniformlyOn (fun n t => n * f t w n) (fun _ => 0)
      atTop (Set.Icc 0 A) := by
  obtain ⟨C, h⟩ := hw.bound hA
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [((tendsto_major w.length).mul_const C).eventually
    (gt_mem_nhds (by simpa using hε))] with n hn t ht
  rw [dist_zero_left, norm_mul, Real.norm_natCast, Real.norm_eq_abs]
  exact (h t ht n).trans_lt hn
theorem Legal.continuousOn (hw : Legal w) (hA : Usable w A) :
    ContinuousOn (G w) (Set.Icc 0 A) := by
  refine (hw.uniform hA).continuousOn (Eventually.frequently
    (Eventually.of_forall fun k => Continuous.continuousOn ?_))
  exact continuous_finsetSum _ (fun n _ => (differentiable_f w n).continuous)
theorem Legal.at_zero (hw : Legal w) :
    Tendsto (G w) (𝓝[>] 0) (𝓝 (G w 0)) := by
  exact (hw.continuousOn (A := 1/2) (.inl (by constructor <;> norm_num))
    0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num))
theorem Legal.at_one (hw : Legal w) (h : w.head?.getD X = X) :
    Tendsto (G w) (𝓝[<] 1) (𝓝 (G w 1)) := by
  exact (hw.continuousOn (.inr ⟨rfl, h⟩) 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)
public def merged (w : W) : W := (w.map merge).map aux
@[simp] theorem merged_nil : merged [] = [] := rfl
theorem merged_X (w : W) : merged (X :: w) = X :: merged w := rfl
theorem merged_cons (ha : a ≠ X) (w : W) :
    merged (a :: w) = Z 0 :: merged w := by cases a <;> first | rfl | contradiction
theorem Legal.merged (hw : Legal w) : Legal (merged w) :=
  legal_aux (endOK_merge.mpr hw.ok)
theorem f_diff_le (ht : t ∈ Set.Icc 0 1) (w : W) (n : ℕ) :
    |f t w n - f t (merged w) n| ≤ major w.length n * (1 - t^n) := by
  have h (k : ℕ) : 0 ≤ 1 - t^k := sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)
  induction w generalizing n with
  | nil =>
    rw [merged_nil, sub_self, abs_zero]
    exact mul_nonneg (major_pos ..).le (h n)
  | cons a w ih =>
    by_cases ha : a = X
    · subst a
      rw [merged_X, f_X, f_X, ← sub_div, abs_div, Nat.abs_cast]
      exact le_trans (div_nat_le (abs_nonneg _) n) <| (ih n).trans
        (mul_le_mul_of_nonneg_right (major_succ ..) (h n))
    rw [merged_cons ha, f_cons ha, f_cons (by simp), ← sub_div, neg_sub_neg, ← neg_sub,
        ← sum_sub_distrib, show r (Z 0) t = t by rfl]
    refine avg_bound (h n) fun m hm => ?_
    have ⟨h₁,h₂⟩ := r_mem ht a
    calc
      _ ≤ |r a t ^ (n-m) * f t w m - t ^ (n-m) * f t w m| +
          |t ^ (n-m) * f t w m - t ^ (n-m) * f t (merged w) m| := abs_sub_le ..
      _ ≤ (1 - t ^ (n-m)) * major w.length m + t ^ (n-m) * (major w.length m * (1-t^m)) := by
        have hpow := pow_nonneg ht.1 (n-m)
        rw [← sub_mul, ← mul_sub, abs_mul, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 h₁ _)), abs_of_nonneg hpow]
        gcongr
        · exact h _
        · exact pow_le_one₀ (ht.1.trans h₁) h₂
        · exact abs_f_le ht w m
        · exact ih m
      _ = _ := by
        have : t^(n-m) * t^m = t^n := by rw [← pow_add, Nat.sub_add_cancel hm.le]
        rw [← this]; ring
private theorem geom_aux (ht : t ∈ Set.Icc 0 1) {m : ℕ} (hm : m ≤ n) :
    t^(n-m) * ((1-t^m)/m) ≤ (1-t^n)/n := by
  rcases m.eq_zero_or_pos with rfl|h
  · simp
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) (by positivity)
  have bound (k : ℕ) : 1 - t^k ≤ k*(1-t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [pow_succ]
      nlinarith [ht.2, sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := k))]
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n hm ih =>
    have hn := lt_of_lt_of_le h hm
    rw [Nat.succ_sub hm, pow_succ', mul_assoc]
    apply (mul_le_mul_of_nonneg_left ih ht.1).trans
    rw [← mul_div_assoc, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [bound n, ht.2, sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2 (n := n))]
theorem Safe.f_diff_le_div (hw : Safe w) (ht : t ∈ Set.Icc 0 1) (n : ℕ) :
    |f t w n - f t (merged w) n| ≤ major w.length n * ((1 - t^n) / n) := by
  have h (m : ℕ) : 0 ≤ (1-t^m) / m :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) (by positivity)
  induction w generalizing n with
  | nil =>
    rw [merged_nil, sub_self, abs_zero]
    exact mul_nonneg (major_pos ..).le (h n)
  | cons a w ih =>
    cases a with
    | Y => exact False.elim hw
    | X =>
      rw [merged_X, f_X, f_X, ← sub_div, abs_div, Nat.abs_cast]
      apply le_trans _ (mul_le_mul_of_nonneg_right (major_succ ..) (h n))
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (f_diff_le ht w n) (by positivity)
    | Z i =>
      rw [merged_cons (by simp), f_cons (by simp), f_cons (by simp), ← sub_div,
          neg_sub_neg, ← neg_sub, ← sum_sub_distrib]
      refine avg_bound (h n) fun m hm => ?_
      simp only [r, reduceCtorEq, ↓reduceIte]
      rw [← mul_sub, abs_mul, abs_pow, abs_of_nonneg ht.1]
      apply (mul_le_mul_of_nonneg_left (ih hw m) (pow_nonneg ht.1 _)).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (geom_aux ht hm.le) (major_pos ..).le
theorem f_one_merged (w : W) (n : ℕ) : f 1 (merged w) n = f 1 w n := by
  symm; simpa [sub_eq_zero] using f_diff_le (t := 1) ⟨zero_le_one, le_rfl⟩ w n
theorem Safe.merger (h : Safe w) (hw : Legal w) :
    Tendsto (fun t => G w t - G (merged w) t) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousOn (fun t => ∑' n, (f t w n - f t (merged w) n)) (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun n => ((differentiable_f w n).continuous.sub
      (differentiable_f (merged w) n).continuous).continuousOn)
      (summable_major w.length) ?_
    intro n t ht
    exact (h.f_diff_le_div ht n).trans (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (major_pos ..).le
        (sub_le_self _ (pow_nonneg ht.1 _))) (by positivity))
  have hlim := (hc 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT zero_lt_one)
  simp only [ContinuousWithinAt, f_one_merged, sub_self, tsum_zero] at hlim
  apply hlim.congr'
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  exact (hw.summable (.inl ht)).tsum_sub (hw.merged.summable (.inl ht))
theorem IsPure.f_invariant (hp : IsPure w) (t : ℝ) (n : ℕ) : f t w n = f 1 w n := by
  induction w generalizing n with
  | nil => simp
  | cons a w ih =>
    have hp' : IsPure w := fun i hi => hp i (by simp [hi])
    cases a with
    | X => simp [ih hp']
    | Y => simp [f_cons, r, ih hp']
    | Z i => exact (hp i (by simp)).elim
theorem f_at_zero (hp : ¬ IsPure w) (n : ℕ) : f 0 w n = 0 := by
  unfold IsPure at hp
  obtain ⟨i,hi⟩ := not_forall_not.mp hp
  clear hp
  induction w generalizing n with
  | nil => simp at hi
  | cons a w ih =>
    cases a with
    | X => simp at hi; simp [ih _ hi]
    | Y => simp at hi; simp [f_cons, ih _ hi]
    | Z j =>
      rw [f_cons (by simp), sum_eq_zero]
      · simp
      · intro m hm
        have h := mem_range.mp hm
        simp [r, zero_pow (show n-m ≠ 0 by omega)]
theorem G_at_zero (hp : ¬ IsPure w) : G w 0 = 0 := by simp [G, f_at_zero hp]
end Confluence
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Deletion ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Confluence
open Letter
public abbrev Poly := W →₀ ℤ
public def word (w : W) : Poly := Finsupp.single w 1
@[simp] theorem word_apply (v w : W) : word v w = if v = w then 1 else 0 :=
  Finsupp.single_apply
variable {P Q : Poly} {w : W} {a b l : Letter}
section
variable {M : Type*} [AddCommGroup M]
public def extend (f : W → M) : Poly →+ M := (Finsupp.linearCombination ℤ f).toAddMonoidHom
@[simp] theorem extend_word (f : W → M) (w : W) : extend f (word w) = f w := by
  simp [extend, word]
end
public def On (p : W → Prop) (P : Poly) : Prop := ∀ ⦃w⦄, P w ≠ 0 → p w
namespace On
variable {p q : W → Prop}
theorem mono (hp : On p P) (h : ∀ w, p w → q w) : On q P :=
  fun _ hw => h _ (hp hw)
theorem and (hp : On p P) (hq : On q P) : On (fun w => p w ∧ q w) P :=
  fun _ hw => ⟨hp hw, hq hw⟩
theorem zero : On p 0 := fun _ hw => (hw rfl).elim
theorem single (hw : p w) : On p (word w) := by
  intro v hv
  simp at hv
  exact hv ▸ hw
theorem add (hp : On p P) (hq : On p Q) : On p (P + Q) := by
  intro w hw
  by_cases h : P w = 0
  · exact hq (by simpa [h] using hw)
  · exact hp h
theorem neg (hp : On p P) : On p (-P) :=
  fun _ hw => hp (by simpa using hw)
theorem sub (hp : On p P) (hq : On p Q) : On p (P - Q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg
theorem smul (hp : On p P) (k : ℤ) : On p (k • P) :=
  fun _ hw => hp (fun h => hw (by simp [h]))
theorem sum {ι : Type*} {s : Finset ι} {f : ι → Poly} (h : ∀ i ∈ s, On p (f i)) :
    On p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h
theorem induct (h : On p P)
    {motive : Poly → Prop}
    (zero : motive 0)
    (word : ∀ w, p w → motive (word w))
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (neg : ∀ P, motive P → motive (-P)) : motive P := by
  let H : AddSubgroup Poly :=
    ⟨⟨⟨{P | motive P}, add _ _⟩, zero⟩, neg _⟩
  change P ∈ H
  rw [← P.sum_single, Finsupp.sum]
  refine H.sum_mem fun w hw => ?_
  replace hw := word w (h (Finsupp.mem_support_iff.mp hw))
  simpa [Confluence.word] using H.zsmul_mem (show Confluence.word w ∈ H from hw) (P w)
theorem map (h : On p P) {f : Poly →+ Poly} (hf : ∀ w, p w → On q (f (word w))) :
    On q (f P) := by
  refine h.induct (motive := fun P => On q (f P)) ?_ hf ?_ ?_
  · rw [map_zero]; exact zero
  · exact fun _ _ hp hq => by rw [map_add]; exact hp.add hq
  · exact fun _ hp => by rw [map_neg]; exact hp.neg
end On
theorem poly_induction {motive : Poly → Prop}
    (zero : motive 0) (word : ∀ w, motive (word w))
    (add : ∀ P Q, motive P → motive Q → motive (P+Q))
    (neg : ∀ P, motive P → motive (-P))
    (P : Poly) : motive P :=
  (show On (fun _ => True) P from fun _ _ => trivial).induct zero (fun w _ => word w) add neg
public def cons (a : Letter) := extend (fun w => word (a :: w))
@[simp] theorem cons_word (a : Letter) (w : W) : cons a (word w) = word (a :: w) :=
  extend_word ..
public abbrev Weight := Letter → Letter → ℤ
public def head (w : W) : Letter := w.head?.getD X
@[simp] theorem head_nil : head [] = X := rfl
@[simp] theorem head_cons (a : Letter) (w : W) : head (a :: w) = a := rfl
public def delAux (p : Weight) : W → Letter → Poly
  | [] => fun _ => 0
  | a :: w => fun l =>
      cons a (delAux p w a) + (p a l - p a (head w)) • word w
public def del (p : Weight) (l : Letter) : Poly →+ Poly :=
  extend fun w => delAux p w l
variable {p q : Weight}
@[simp] theorem del_nil (p : Weight) (l : Letter) : del p l (word []) = 0 := by
  rw [del, extend_word]; rfl
theorem del_cons (p : Weight) (l a : Letter) (w : W) :
    del p l (word (a :: w)) =
      cons a (del p a (word w)) + (p a l - p a (head w)) • word w := by
  simp only [del, extend_word]
  rfl
theorem del_add (p q : Weight) (l : Letter) (P : Poly) :
    del (p + q) l P = del p l P + del q l P := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ hp hq => rw [map_add, map_add, map_add, hp, hq, add_add_add_comm]
  | neg _ hp => rw [map_neg, map_neg, map_neg, hp, neg_add]
  | word w =>
    induction w generalizing l with
    | nil => simp
    | cons a w ih =>
      rw [del_cons, del_cons, del_cons, ih, map_add]
      simp only [Pi.add_apply]
      rw [add_sub_add_comm, add_smul, add_add_add_comm]
public def prev (l : Letter) (u : W) : Letter := u.getLast?.getD l
@[simp] theorem prev_nil : prev l [] = l := rfl
@[simp] theorem prev_cons : prev l (a :: w) = prev a w := by
  cases w <;> simp [prev]
  rw [List.getLast?_eq_some_getLast (by simp)]
  rfl
public def Cut (p : Weight) (l : Letter) (w w' : W) : Prop :=
  ∃ u a v, w = u ++ a :: v ∧ w' = u ++ v ∧ p a (prev l u) ≠ p a (head v)
theorem on_del (p : Weight) (l : Letter) (w : W) :
    On (Cut p l w) (del p l (word w)) := by
  induction w generalizing l with
  | nil => rw [del_nil]; exact .zero
  | cons a w ih =>
    rw [del_cons]
    refine On.add ((ih a).map ?_) ?_
    · rintro _ ⟨u,b,v,rfl,rfl,h⟩
      rw [cons_word]
      exact .single ⟨a :: u, b, v, rfl, rfl, by simpa⟩
    · by_cases h : p a l = p a (head w)
      · rw [h, sub_self, zero_smul]; exact .zero
      · exact On.smul (.single ⟨[], a, w, rfl, rfl, h⟩) _
namespace Cut
variable {w' : W}
theorem sublist (h : Cut p l w w') : List.Sublist w' w := by
  obtain ⟨u,a,v,rfl,rfl,_⟩ := h
  exact (List.Sublist.refl u).append (List.sublist_cons_of_sublist a (List.Sublist.refl v))
theorem length (h : Cut p l w w') : w.length = w'.length + 1 := by
  obtain ⟨u,a,v,rfl,rfl,_⟩ := h
  simp; omega
theorem head_ok (h : Cut p l w w') (hw : w.head? ≠ some l) :
    w'.head? ≠ some l := by
  obtain ⟨u,a,v,rfl,rfl,h⟩ := h
  cases u with
  | nil =>
    simp at h ⊢
    intro hv
    simp [head,hv] at h
  | cons => simpa using hw
theorem end_ok (h : Cut p l w w') (hw : EndOK w) :
    EndOK w' := by
  obtain ⟨u,a,v,rfl,rfl,h⟩ := h
  cases v with
  | nil =>
    rw [List.append_nil]
    intro hu
    simp [prev,hu] at h
  | cons => simpa [EndOK] using hw
theorem cons_end_ok (h : Cut p l w w') (hw : EndOK w) :
    EndOK (l :: w') := by
  refine endOK_cons.mpr ⟨h.end_ok hw, ?_⟩
  rintro rfl rfl
  obtain ⟨u,a,v,_,he,h⟩ := h
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
  simp at h
theorem legal (h : Cut p Y w w') (hw : Legal w) :
    Legal w' := ⟨h.end_ok hw.ok, h.head_ok hw.first⟩
end Cut
open scoped Classical in
public def proj : Poly →+ Poly :=
  extend fun w => if IsPure w then word w else 0
theorem IsPure.proj_eq (hp : IsPure w) : proj (word w) = word w := by
  rw [proj, extend_word, if_pos hp]
theorem proj_eq_zero (hp : ¬ IsPure w) : proj (word w) = 0 := by
  rw [proj, extend_word, if_neg hp]
theorem On.proj_zero (h : On (fun w => ¬ IsPure w) P) : proj P = 0 := by
  refine h.induct (motive := fun P => proj P = 0) (map_zero _) (fun w hw => proj_eq_zero hw) ?_ ?_
  · intro _ _ hp hq; rw [map_add,hp,hq,zero_add]
  · intro _ hp; rw [map_neg,hp,neg_zero]
public def Base (a : Letter) : Prop := a = X ∨ a = Y
theorem IsPure.base (hp : IsPure w) (ha : a ∈ w) : Base a := by
  cases a
  · left; rfl
  · right; rfl
  · exact False.elim (hp _ ha)
theorem proj_del_zero (hp : ∀ a, p a X = p a Y) (P : Poly) :
    proj (del p Y P) = 0 := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,h,g,zero_add]
  | neg _ h => rw [map_neg,map_neg,h,neg_zero]
  | word w =>
    refine ((on_del p Y w).mono ?_).proj_zero
    rintro _ ⟨u, a, v, -, rfl, h⟩ hpure
    have hb : Base (prev Y u) := by
      rw [prev]
      cases h : u.getLast? with
      | none => right; rfl
      | some => exact hpure.base (List.mem_append_left v (List.mem_of_getLast? h))
    have hb' : Base (head v) := by
      cases v
      · left; rfl
      · exact hpure.base (by simp)
    apply h
    rcases hb with e|e <;> rcases hb' with e'|e' <;> simp [e, e', hp]
private theorem diag_aux (hp : ∀ a b, a ≠ b → p a b = 0)
    (hw : EndOK (a :: w)) (l : Letter) :
    del p l (word (a :: w)) = (p a l) • word w := by
  induction w generalizing a l with
  | nil =>
    have h := (endOK_cons.mp hw).2 rfl
    simp [del_cons, hp a X h]
  | cons b w ih =>
    rw [del_cons, ih (endOK_cons.mp hw).1, map_zsmul, cons_word, head_cons]
    by_cases h : a = b
    · subst b
      rw [← add_smul]
      congr 1
      abel
    · rw [hp _ _ h, hp _ _ (Ne.symm h), zero_smul, zero_add, sub_zero]
theorem On.del_congr (h : On Legal P) (hp : ∀ a b, a ≠ b → p a b = q a b) :
    del p Y P = del q Y P := by
  refine h.induct (motive := fun P => del p Y P = del q Y P) (by simp) ?_ ?_ ?_
  · intro w hw
    cases w with
    | nil => simp
    | cons a w =>
      have hdiag : ∀ a b, a ≠ b → (p - q) a b = 0 :=
        fun a b hab => sub_eq_zero.mpr (hp a b hab)
      conv_lhs => rw [← sub_add_cancel p q, del_add]
      rw [diag_aux hdiag hw.ok, hdiag a Y (legal_cons.mp hw).2, zero_smul, zero_add]
  · intro _ _ h g; rw [map_add,map_add,h,g]
  · intro _ h; rw [map_neg,map_neg,h]
public def pair (a b : Letter) : Weight :=
  fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0
theorem pair_comm (a b : Letter) : pair a b = pair b a := by
  funext i j
  simp [pair, or_comm]
public abbrev D (a b : Letter) : Poly →+ Poly := del (pair a b) Y
theorem D_comm (a b : Letter) : D a b = D b a := by unfold D; rw [pair_comm]
theorem On.proj_YX (h : On Legal P) : proj (D Y X P) = 0 := by
  let p : Weight := fun a b => if (a = X ∨ a = Y) ∧ (b = X ∨ b = Y) then 1 else 0
  rw [D, h.del_congr (q := p)]
  · exact proj_del_zero (by simp [p]) P
  · intro a b ne
    cases a <;> cases b <;> first | rfl | contradiction
theorem On.del_legal (h : On Legal P) (p : Weight) : On Legal (del p Y P) :=
  h.map fun w hw => (on_del p Y w).mono (fun _ hc => hc.legal hw)
public def corner (p q : Weight) (l a b : Letter) : ℤ :=
  (q a l - q a b) * (p b l - p b a)
theorem del_cons_cons (p : Weight) (l a b : Letter) (P : Poly) :
    del p l (cons a (cons b P)) =
      cons a (del p a (cons b P)) + (p a l - p a b) • cons b P := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ h g => simp only [map_add, h, g, smul_add]; rw [add_add_add_comm]
  | neg _ h => simp only [map_neg, h, smul_neg, neg_add]
  | word w => rw [cons_word, cons_word, del_cons, head_cons]
theorem del_del_cons (p q : Weight) (l a b : Letter) (w : W) :
    del p l (del q l (word (a :: b :: w))) =
      cons a (del p a (del q a (word (b :: w)))) +
        (p a l - p a b) • del q a (word (b :: w)) +
        (q a l - q a b) • del p a (word (b :: w)) +
        (corner p q l a b + corner q p (head w) a b) • word w := by
  rw [del_cons, del_cons, map_add, map_add, map_zsmul]
  simp only [map_add, map_zsmul, cons_word, del_cons_cons, head_cons, del_cons, corner]
  module
theorem del_commute (h : ∀ l a b, corner p q l a b = corner q p l a b)
    (l : Letter) (P : Poly) :
    del p l (del q l P) = del q l (del p l P) := by
  induction P using poly_induction with
  | zero => simp
  | add _ _ hp hq => simp only [map_add, hp, hq]
  | neg _ hp => simp only [map_neg, hp]
  | word w =>
    induction w generalizing l with
    | nil => simp
    | cons a w ih =>
      cases w with
      | nil => simp [del_cons]
      | cons b w =>
        rw [del_del_cons, del_del_cons, ih, h l, h (head w)]
        abel
theorem pair_symm (a b i j : Letter) : pair a b i j = pair a b j i := by
  simp [pair, and_comm, or_comm]
private theorem pair_corner_aux {i j : Letter}
    (hs : ∀ x y, q x y = q y x)
    (h : ∀ k, k ≠ i → k ≠ j → q k i = q k j)
    (l a b : Letter) :
    corner (pair i j) q l a b = corner q (pair i j) l a b := by
  unfold corner
  by_cases e : a = b
  · subst b; exact mul_comm ..
  by_cases e' : a = l
  · subst l; simp
  by_cases e'' : b = l
  · subst l; simp
  rw [hs b a, pair_symm _ _ b a]
  have kill (k x y : Letter) (kx : k ≠ x) (ky : k ≠ y) :
      pair i j x y * (q k y - q k x) = 0 := by
    unfold pair
    split
    · next he =>
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · rw [h _ kx ky, sub_self, mul_zero]
        · rw [h _ ky kx, sub_self, mul_zero]
    · rw [zero_mul]
  have h₁ := kill a b l e e'
  have h₂ := kill b a l (Ne.symm e) e''
  have h₃ := kill l a b (Ne.symm e') (Ne.symm e'')
  rw [hs b a] at h₂
  rw [hs l b, hs l a] at h₃
  linear_combination h₁ - h₂ + h₃
theorem D_triangle (i j k : Letter) (P : Poly) :
    D i j (D k i P + D k j P) = D k i (D i j P) + D k j (D i j P) := by
  unfold D
  rw [← del_add, ← del_add]
  apply del_commute
  refine pair_corner_aux (fun a b => ?_) (fun l h₁ h₂ => ?_)
  · simp only [Pi.add_apply]
    rw [pair_symm _ _ a b, pair_symm _ _ a b]
  · by_cases i = j
    · subst j; rfl
    · rename_i h
      simp [pair, h, Ne.symm h, h₁, h₂]
theorem D_disjoint {i j k l : Letter} (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (P : Poly) :
    D i j (D k l P) = D k l (D i j P) := by
  apply del_commute
  refine pair_corner_aux (pair_symm _ _) ?_
  simp [pair, ik, il, jk, jl]
public def level (a : Letter) : ℕ → AddSubgroup Poly
  | 0 => ⊤
  | n+1 =>
    let G := level a n
    { carrier := {P | Even (proj P) ∧ ∀ b, b ≠ a → D a b P ∈ G}
      zero_mem' := ⟨by simp, fun b _ => by rw [map_zero]; exact G.zero_mem⟩
      add_mem' := by
        rintro _ _ ⟨hp,h⟩ ⟨hq,g⟩
        exact ⟨by rw [map_add]; exact hp.add hq,
          fun b ne => by rw [map_add]; exact G.add_mem (h b ne) (g b ne)⟩
      neg_mem' := by
        rintro _ ⟨hp,h⟩
        exact ⟨by rw [map_neg]; exact hp.neg,
          fun b ne => by rw [map_neg]; exact G.neg_mem (h b ne)⟩ }
public def kernel (a : Letter) : AddSubgroup Poly := ⨅ n, level a n
variable {n : ℕ}
theorem level_succ :
    P ∈ level a (n+1) ↔ Even (proj P) ∧ ∀ b, b ≠ a → D a b P ∈ level a n := by
  rw [level]; rfl
theorem level_zero : P ∈ level a 0 := by rw [level]; trivial
theorem mem_kernel : P ∈ kernel a ↔ ∀ n, P ∈ level a n :=
  AddSubgroup.mem_iInf
theorem kernel_proj (h : P ∈ kernel a) : Even (proj P) :=
  (level_succ.mp (mem_kernel.mp h 1)).1
theorem kernel_D (h : P ∈ kernel a) (hne : b ≠ a) : D a b P ∈ kernel a :=
  mem_kernel.mpr fun n => (level_succ.mp (mem_kernel.mp h (n+1))).2 b hne
theorem kernel_intro (hp : Even (proj P)) (h : ∀ b, b ≠ a → D a b P ∈ kernel a) :
    P ∈ kernel a := by
  refine mem_kernel.mpr ?_
  rintro (_|n)
  · exact level_zero
  · exact level_succ.mpr ⟨hp, fun b ne => mem_kernel.mp (h b ne) n⟩
theorem level_of_even (hp : Even P) : P ∈ level a n := by
  induction n generalizing P with
  | zero => exact level_zero
  | succ n ih => exact level_succ.mpr ⟨hp.map _, fun b _ => ih (hp.map _)⟩
private theorem kernel_overlap {i j : Letter} (hi : i ≠ a) (hj : j ≠ a)
    (h : P ∈ kernel a) (ih : D i j (D a i P) ∈ level a n) :
    D a i (D i j P) ∈ level a n := by
  have he := D_triangle a i j P
  rw [D_comm j a, D_comm j i, map_add] at he
  rw [eq_sub_of_add_eq' he]
  exact (level a n).sub_mem ((level a n).add_mem
    (mem_kernel.mp (kernel_D (kernel_D h hi) hj) n) ih)
    (mem_kernel.mp (kernel_D (kernel_D h hj) hi) n)
private theorem kernel_other {i j : Letter} (hi : i ≠ a) (hj : j ≠ a)
    (hp : ∀ P, P ∈ kernel a → Even (proj (D i j P))) (h : P ∈ kernel a) :
    D i j P ∈ kernel a := by
  refine mem_kernel.mpr fun m => ?_
  induction m generalizing P with
  | zero => exact level_zero
  | succ n ih =>
    refine level_succ.mpr ⟨hp P h, fun k hk => ?_⟩
    have hind := ih (kernel_D h hk)
    by_cases hki : k = i
    · subst k; exact kernel_overlap hi hj h hind
    by_cases hkj : k = j
    · subst k
      rw [D_comm i j] at hind ⊢
      exact kernel_overlap hj hi h hind
    rw [D_disjoint hi.symm hj.symm hki hkj]
    exact hind
private theorem kernel_exchange (hab : a = X ∧ b = Y ∨ a = Y ∧ b = X) :
    kernel a ≤ kernel b := by
  have hb : b ≠ a := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have aux (i : ℕ) (P) (h : P ∈ kernel a) : D b (Z i) P ∈ kernel a := by
    have hi : Z i ≠ a := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    refine kernel_other hb hi ?_ h
    intro Q hQ
    have e : proj (D b (Z i) Q) + proj (D a (Z i) Q) = 0 := by
      rw [← map_add, D, D, ← del_add]
      exact proj_del_zero (fun c => by
        rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [pair]) Q
    rw [eq_neg_of_add_eq_zero_left e]
    exact (kernel_proj (kernel_D hQ hi)).neg
  intro P h
  refine mem_kernel.mpr fun m => ?_
  induction m generalizing P with
  | zero => exact level_zero
  | succ n ih =>
    refine level_succ.mpr ⟨kernel_proj h, fun k hk => ih ?_⟩
    by_cases e : k = a
    · rw [e, D_comm]
      exact kernel_D h hb
    have : ∃ i, k = Z i := by
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      cases k <;> first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨i,rfl⟩ := this
    exact aux i P h
theorem kernel_eq : kernel X = kernel Y :=
  le_antisymm (kernel_exchange (.inl ⟨rfl,rfl⟩)) (kernel_exchange (.inr ⟨rfl,rfl⟩))
public def twice : W → W
  | [] => []
  | a :: w => X :: a :: twice w
@[simp] theorem length_twice (w : W) : (twice w).length = 2 * w.length := by
  induction w <;> simp [twice, *, Nat.mul_add]
@[simp] theorem head_twice (w : W) : head (twice w) = X := by cases w <;> rfl
@[simp] theorem twice_nil : twice w = [] ↔ w = [] := by cases w <;> simp [twice]
@[simp] theorem twice_pure (w : W) : IsPure (twice w) ↔ IsPure w := by
  have pure (a : Letter) (v : W) : IsPure (a :: v) ↔ (∀ i, Z i ≠ a) ∧ IsPure v := by
    simp [IsPure, forall_and]
  induction w with
  | nil => rfl
  | cons => simp [twice, *]
theorem Legal.twice_legal (h : Legal w) : Legal (twice w) := by
  refine ⟨?_, by cases w <;> simp [twice]⟩
  suffices EndOK (twice w) ↔ EndOK w from this.mpr h.ok
  clear h
  induction w with
  | nil => rfl
  | cons => simp [twice, endOK_cons, *]
public def doubleOp : Poly →+ Poly := extend fun w => word (twice w)
@[simp] theorem double_word (w : W) : doubleOp (word w) = word (twice w) :=
  extend_word ..
theorem On.double_legal (h : On Legal P) : On Legal (doubleOp P) :=
  h.map fun w hw => by rw [double_word]; exact .single hw.twice_legal
theorem double_cons (a : Letter) (P : Poly) :
    doubleOp (cons a P) = cons X (cons a (doubleOp P)) := by
  induction P using poly_induction <;> simp [*, twice]
theorem double_proj (P : Poly) :
    proj (doubleOp P) = doubleOp (proj P) := by
  induction P using poly_induction with
  | word w =>
    by_cases h : IsPure w
    · rw [double_word, h.proj_eq, double_word]; exact ((twice_pure w).mpr h).proj_eq
    · rw [double_word, proj_eq_zero h, map_zero]
      exact proj_eq_zero (by simpa using h)
  | _ => simp [*]
private theorem del_twice_zero (i : ℕ) (l : Letter) (w : W) :
    del (pair Y (Z i)) l (word (twice w)) = 0 := by
  induction w generalizing l with
  | nil => exact del_nil ..
  | cons a w ih =>
    rw [twice, del_cons, del_cons, ih, head_twice, sub_self]
    simp [pair]
theorem D_double_zero (i : ℕ) (P : Poly) :
    D Y (Z i) (doubleOp P) = 0 := by
  induction P using poly_induction with
  | word w => rw [double_word]; exact del_twice_zero ..
  | _ => simp [*]
private theorem cons_inner (p q : Weight) (a : Letter) (w : W) :
    cons X (del p X (del q X (word (a :: twice w)))) =
      cons X (cons a (del p a (del q a (word (twice w))))) +
        corner p q (head w) X a • word (twice w) := by
  cases w with
  | nil =>
    simp [twice, del_cons, corner]
  | cons b w =>
    rw [twice, del_del_cons]
    simp [corner, mul_comm]
private def adjusted (i : Letter) : Weight :=
  fun a b => pair Y i a (if a = Y ∧ b = Y then X else b)
private theorem corner_adjusted (i : Letter) (l a : Letter) :
    corner (pair Y i) (pair Y X) l X a =
      (if a = Y then adjusted i a X - adjusted i a l
        else adjusted i a l - adjusted i a X) := by
  by_cases ha : a = Y <;> by_cases hl : l = Y <;>
    simp [corner, ha, hl, adjusted, pair]
private theorem even_cross {i : Letter} (hi : i ≠ Y) (l a : Letter) (w : W) :
    Even ((pair Y i X l - pair Y i X a) • del (pair Y X) X (word (a :: twice w)) +
      (pair Y X X l - pair Y X X a) • del (pair Y i) X (word (a :: twice w))) := by
  cases i with
  | Y => contradiction
  | X => exact ⟨_, rfl⟩
  | Z i =>
    rw [del_cons (pair Y (Z i)), del_twice_zero, head_twice, sub_self]
    simp [pair]
private theorem even_corner (i l a b : Letter) :
    Even (corner (pair Y i) (pair Y X) l X a +
      corner (pair Y i) (pair Y X) b X a -
      (adjusted i a l - adjusted i a b)) := by
  rw [corner_adjusted, corner_adjusted]
  split
  · exact ⟨adjusted i a X - adjusted i a l, by ring⟩
  · exact ⟨adjusted i a b - adjusted i a X, by ring⟩
private theorem double_seq {i : Letter} (hi : i ≠ Y) (l : Letter) (w : W) :
    Even (del (pair Y i) l (del (pair Y X) l (word (twice w))) -
      doubleOp (del (adjusted i) l (word w))) := by
  induction w generalizing l with
  | nil => simp [twice]
  | cons a w ih =>
    rw [twice, del_del_cons, cons_inner, head_twice]
    rw [del_cons (adjusted i), map_add, double_cons, map_zsmul, double_word,
      show corner (pair Y X) (pair Y i) X X a = 0 by simp [corner], add_zero]
    have hsmul {k : ℤ} (hk : Even k) : Even (k • word (twice w)) := by
      obtain ⟨_, rfl⟩ := hk
      exact ⟨_, add_smul ..⟩
    have even_of {A B : Poly} (h : Even B) (he : A = B) : Even A := he.symm ▸ h
    refine even_of (((((ih a).map (cons a)).map (cons X)).add (even_cross hi l a w)).add
      (hsmul (even_corner i l a (head w)))) ?_
    simp only [map_sub, sub_smul, add_smul]
    abel
theorem On.double_twice {i : Letter} (hi : i ≠ Y) (h : On Legal P) :
    Even (D Y i (D Y X (doubleOp P)) - doubleOp (D Y i P)) := by
  have hc : D Y i P = del (adjusted i) Y P :=
    h.del_congr (by
      intro a b hab
      have h' : ¬ (a = Y ∧ b = Y) := fun he => hab (he.1.trans he.2.symm)
      rw [adjusted, if_neg h'])
  rw [hc]
  clear hc h
  induction P using poly_induction with
  | zero => simp
  | word w => rw [double_word]; exact double_seq hi Y w
  | add _ _ h g =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact h.add g
  | neg _ h =>
    simp only [map_neg, neg_sub_neg]
    simpa only [neg_sub] using h.neg
theorem kernel_double (h : On Legal P) (hk : P ∈ kernel Y) :
    doubleOp P ∈ kernel Y := by
  refine mem_kernel.mpr fun n => ?_
  suffices doubleOp P ∈ level Y n ∧ D Y X (doubleOp P) ∈ level Y n from this.1
  induction n generalizing P with
  | zero => exact ⟨level_zero, level_zero⟩
  | succ n ih =>
    constructor
    · refine level_succ.mpr ⟨?_, fun i hi => ?_⟩
      · rw [double_proj]; exact (kernel_proj hk).map _
      · cases i with
        | Y => contradiction
        | X => exact (ih h hk).2
        | Z i => rw [D_double_zero]; exact (level Y n).zero_mem
    · refine level_succ.mpr ⟨?_, fun i hi => ?_⟩
      · rw [h.double_legal.proj_YX]; exact Even.zero
      · rw [← sub_add_cancel (D Y i (D Y X (doubleOp P))) (doubleOp (D Y i P))]
        exact (level Y n).add_mem (level_of_even (h.double_twice hi))
          (ih (h.del_legal _) (kernel_D hk hi)).1
end Confluence
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Reduction ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Confluence
open Letter
variable {w : W} {a b : Letter} {P Q : Poly} {n : ℕ}
public def Uses (s : Finset Letter) (w : W) : Prop := ∀ a ∈ w, a ∈ s
theorem finite_alphabet (P : Poly) :
    ∃ s, X ∈ s ∧ Y ∈ s ∧ On (Uses s) P := by
  refine ⟨insert X (insert Y (P.support.biUnion List.toFinset)), by simp, by simp, ?_⟩
  intro w hw a ha
  simp only [Finset.mem_insert, Finset.mem_biUnion]
  exact .inr (.inr ⟨w,Finsupp.mem_support_iff.mpr hw, List.mem_toFinset.mpr ha⟩)
theorem del_congr_word {S : Letter → Prop} {p q : Weight} (hx : S X)
    (hp : ∀ a b, S a → S b → p a b = q a b)
    {l : Letter} (hl : S l) (hw : ∀ a ∈ w, S a) :
    del p l (word w) = del q l (word w) := by
  induction w generalizing l with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (by simp)
    rw [del_cons, del_cons, ih ha (fun _ hb => hw _ (List.mem_cons_of_mem a hb)),
      hp _ _ ha hl, hp _ _ ha]
    cases w
    · exact hx
    · exact hw _ (by simp)
theorem On.del_congr_alphabet {s : Finset Letter} {p q : Weight}
    (h : On (Uses s) P) (hx : X ∈ s) (hy : Y ∈ s)
    (hp : ∀ a b, a ∈ s → b ∈ s → p a b = q a b) :
    del p Y P = del q Y P :=
  h.induct (motive := fun P => del p Y P = del q Y P) (by simp) (fun _ => del_congr_word hx hp hy)
    (fun _ _ h g => by rw [map_add,map_add,h,g])
    (fun _ h => by rw [map_neg,map_neg,h])
theorem del_zero (l : Letter) (P : Poly) : del 0 l P = 0 := by
  simpa using del_add 0 0 l P
theorem On.D_zero {s : Finset Letter} (h : On (Uses s) P)
    (hx : X ∈ s) (hy : Y ∈ s) (hb : b ∉ s) (a : Letter) :
    D a b P = 0 := by
  rw [D, h.del_congr_alphabet hx hy (q := 0), del_zero]
  intro i j hi hj
  simp [pair, show i ≠ b from fun e => hb (e ▸ hi), show j ≠ b from fun e => hb (e ▸ hj)]
theorem del_missing {p : Weight} (hp : ∀ i j, i ≠ b → j ≠ b → p i j = 0)
    (hx : X ≠ b) (hw : b ∉ a :: w) (l : Letter) :
    del p l (word (a :: w)) = p a l • word w := by
  simp only [List.mem_cons, not_or] at hw
  rw [del_cons, del_congr_word (q := 0) hx hp (Ne.symm hw.1)
    (fun _ hi e => hw.2 (e ▸ hi)), del_zero, hp _ (head w) (Ne.symm hw.1)]
  · simp
  · cases w
    · exact hx
    · exact fun e => hw.2 (List.mem_cons.mpr (.inl e.symm))
public structure Face (a : Letter) (n : ℕ) (w : W) : Prop where
  legal : Legal w
  len : w.length = n
  avoid : a ∉ w
theorem Cut.face {p : Weight} {v : W} (h : Cut p Y w v) (hw : Face a (n+1) w) :
    Face a n v :=
  ⟨h.legal hw.legal, Nat.succ.inj (h.length.symm.trans hw.len),
    fun hm => hw.avoid (h.sublist.subset hm)⟩
theorem On.face_X_proj (h : On (Face X (n+1)) P) : proj P = 0 := by
  refine (h.mono ?_).proj_zero
  rintro (_ | ⟨a,w⟩) hw hp
  · simpa using hw.len
  · rcases hp.base (List.mem_cons_self (a := a)) with rfl|rfl
    · exact hw.avoid (by simp)
    · exact hw.legal.first rfl
theorem On.face_Y_proj (h : On (Face Y (n+1)) P) : proj P = 0 := by
  refine (h.mono ?_).proj_zero
  intro w hw hp
  cases w using List.reverseRecOn with
  | nil => simpa using hw.len
  | append_singleton w a =>
    rcases hp.base (a := a) (by simp) with rfl|rfl
    · exact hw.legal.ok (by simp)
    · exact hw.avoid (by simp)
public def antid (a : Letter) : Poly →+ Poly := extend fun w => - word (w ++ [a])
@[simp] theorem antid_word (a : Letter) (w : W) :
    antid a (word w) = -word (w ++ [a]) := extend_word ..
theorem On.antid_face (h : On (Face X (n+1)) P) (ha : a ≠ X) :
    On (Face X (n+2)) (antid a P) := by
  refine h.map fun w hw => ?_
  rw [antid_word]
  refine On.neg (.single ⟨⟨by simpa [EndOK], ?_⟩, by simp [hw.len],
    by simp [hw.avoid, ha.symm]⟩)
  rw [List.head?_append_of_ne_nil]
  swap; · exact fun e => by simpa [e] using hw.len
  exact hw.legal.first
private theorem del_end (hw : X ∉ w) (ha : a ≠ X) {l : Letter} (hl : l ≠ X)
    (b : Letter) :
    del (pair X b) l (word (w ++ [a])) = if a = b then -word w else 0 := by
  induction w generalizing l with
  | nil =>
    rw [List.nil_append, del_cons]
    by_cases h : a = b
    · subst b; simp [pair, hl, ha]
    · simp [pair, ha, h]
  | cons c w ih =>
    simp at hw
    have hc : c ≠ X := Ne.symm hw.1
    have hn : head (w ++ [a]) ≠ X := by
      cases w
      · exact ha
      · exact fun e => hw.2 (List.mem_cons.mpr (.inl e.symm))
    rw [List.cons_append, del_cons, ih hw.2 hc]
    split <;> simp [pair, hc, hl, hn]
theorem On.D_antid (h : On (Face X n) P) (ha : a ≠ X) (b : Letter) :
    D X b (antid a P) = if a = b then P else 0 := by
  refine h.induct (motive := fun P => D X b (antid a P) = if a = b then P else 0) (by simp) ?_ ?_ ?_
  · intro w hw
    rw [antid_word,map_neg,D,del_end hw.avoid ha (by simp)]
    split <;> simp
  · intro _ _ h g; rw [map_add,map_add,h,g]; split <;> simp
  · intro _ h; rw [map_neg,map_neg,h]; split <;> simp
theorem On.replace (h : On (Face Y n) P) :
    ∃ Q, On (Face X n) Q ∧ P - Q ∈ kernel X := by
  induction n generalizing P with
  | zero =>
    refine ⟨P, h.mono fun w hw => ⟨hw.legal, hw.len, ?_⟩, by simp⟩
    simp [List.length_eq_zero_iff.mp hw.len]
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨P, h.mono fun w hw => ⟨hw.legal, hw.len, ?_⟩, by simp⟩
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw.len
      simpa [EndOK,eq_comm] using hw.legal.ok
    | succ n =>
      choose Q hQ hK using fun a =>
        ih (P := D X a P) (h.map fun w hw => (on_del _ _ w).mono fun _ hc => hc.face hw)
      obtain ⟨s,hx,hy,hs⟩ := finite_alphabet P
      have hout := On.sum fun a (ha : a ∈ s.erase X) => (hQ a).antid_face (Finset.mem_erase.mp ha).1
      refine ⟨_, hout, kernel_intro ?_ ?_⟩
      · rw [map_sub,h.face_Y_proj,hout.face_X_proj,sub_zero]
        exact Even.zero
      intro b hb
      rw [map_sub,map_sum,Finset.sum_congr rfl
        (fun a ha => (hQ a).D_antid (Finset.mem_erase.mp ha).1 b), Finset.sum_ite_eq']
      by_cases hbs : b ∈ s
      · rw [if_pos (Finset.mem_erase.mpr ⟨hb,hbs⟩)]
        exact hK b
      · simp [hbs, hs.D_zero hx hy hbs]
end Confluence
public abbrev Gap {α : Type*} (a : α) := List.IsChain (fun i j => i = a → j ≠ a)
namespace Confluence
open Letter
variable {a : Letter} {v w : W} {i j n : ℕ} {P Q : Poly}
public def live (i : ℕ) : Letter → Bool
  | Z j => decide (i ≤ j)
  | _ => false
public def Guard (i : ℕ) (w : W) : Prop :=
  ∀ u v : W, w = u ++ Y :: v → u.countP (live i) < u.count X
theorem Guard.mono (h : Guard i w) (hij : i ≤ j) : Guard j w := by
  intro u v e
  refine lt_of_le_of_lt (List.countP_mono_left ?_) (h u v e)
  rintro (_|_|k) _ <;> simp [live]
  omega
theorem Guard.safe (h : Guard i w) : Safe w := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    cases a with
    | X => trivial
    | Y => simpa using h [] w rfl
    | Z j =>
      apply ih
      rintro u v rfl
      have hh := h (Z j :: u) v rfl
      rw [List.countP_cons, List.count_cons_of_ne (by simp)] at hh
      omega
private theorem live_drop (i : ℕ) (w : W) :
    w.countP (live i) = w.countP (live (i+1)) + w.count (Z i) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    cases a <;> simp [live]
    split_ifs <;> omega
theorem Cut.guard (hc : Cut (pair X (Z i)) Y w v) (hw : Guard i w) :
    Guard (i+1) v := by
  obtain ⟨x,a,y,rfl,rfl,h⟩ := hc
  intro u z he
  by_cases hin : ∃ t : W, u = x ++ t
  · obtain ⟨t,rfl⟩ := hin
    rw [List.append_assoc,List.append_cancel_left_eq] at he
    subst y
    have hb := hw (x ++ a :: t) z (by simp)
    rw [live_drop] at hb
    have zm : Z i ∈ x ++ a :: t := by
      by_contra hn
      simp at hn
      have hl : prev Y x ≠ Z i := by
        unfold prev
        cases e : x.getLast? with
        | none => simp
        | some => exact fun ee => hn.1 (ee ▸ List.mem_of_getLast? e)
      have hr : head (t ++ Y :: z) ≠ Z i := by
        cases t <;> simp at hn ⊢
        exact Ne.symm hn.2.2.1
      simp [pair,Ne.symm hn.2.1,hl,hr] at h
    have zp := List.count_pos_iff.mpr zm
    simp only [List.countP_append, List.count_append, List.countP_cons, List.count_cons] at hb zp ⊢
    have : (if a == X then 1 else 0) ≤ 1 := by split <;> decide
    omega
  · obtain ⟨t,rfl,he'⟩ := (List.append_eq_append_iff.mp he).resolve_left (by
      rintro ⟨t,ht,-⟩; exact hin ⟨t,ht⟩)
    cases t with
    | nil => exact (hin ⟨[], by simp⟩).elim
    | cons b t =>
      cases he'
      exact hw.mono (Nat.le_succ i) u (t ++ a :: y) (by simp)
theorem guard_twice (w : W) (i : ℕ) : Guard i (twice w) := by
  induction w with
  | nil =>
    intro u v h
    simp [twice] at h
  | cons a w ih =>
    rintro (_|⟨b,(_|⟨c,u⟩)⟩) v h
    · cases h
    · cases h; simp [live]
    obtain ⟨rfl,rfl,e⟩ : X = b ∧ a = c ∧ twice w = u ++ Y :: v := by simpa [twice] using h
    have := ih _ _ e
    rw [List.countP_cons,List.countP_cons,List.count_cons_self,List.count_cons]
    rw [show live i X = false from rfl, if_neg (by decide : ¬false = true)]
    split <;> omega
public structure Good (i n k : ℕ) (w : W) : Prop where
  len : w.length = n
  excess : n ≤ 2 * w.count X + k
  legal : Legal w
  gap : Gap X w
  guard : Guard i w
theorem Cut.gap {p : Weight} (h : Cut p Y w v) (hw : Gap X w) :
    Gap X v := by
  obtain ⟨u,a,t,rfl,rfl,h⟩ := h
  obtain ⟨hu,ht,-⟩ := List.isChain_append.mp hw
  refine hu.append (List.isChain_cons.mp ht).2 ?_
  rintro _ hx _ hy rfl rfl
  simp [prev,head,show _ = _ from hx,show _ = _ from hy] at h
variable {k : ℕ}
theorem Cut.good (hc : Cut (pair X (Z i)) Y w v) (hw : Good i (n+1) k w) :
    Good (i+1) n (k+1) v := by
  refine ⟨Nat.succ.inj (hc.length.symm.trans hw.len), ?_, hc.legal hw.legal,
    hc.gap hw.gap, hc.guard hw.guard⟩
  obtain ⟨u,a,t,rfl,rfl,-⟩ := hc
  have := hw.excess
  simp only [List.count_append,List.count_cons] at this ⊢
  split at this <;> omega
theorem Face.good_twice (h : Face X n w) (i : ℕ) :
    Good i (2*n) 0 (twice w) := by
  refine ⟨by simp [h.len], ?_, h.legal.twice_legal, ?_, guard_twice w i⟩
  · rw [← h.len, add_zero]
    clear h
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [twice,List.count_cons_self,List.count_cons,List.length_cons]
      omega
  · have ha := h.avoid
    clear h
    induction w with
    | nil => exact List.isChain_nil
    | cons a w ih =>
      simp at ha
      rw [twice, Gap, List.isChain_cons, List.isChain_cons]
      exact ⟨by simpa using Ne.symm ha.1, fun _ _ h => (ha.1 h.symm).elim, ih ha.2⟩
public def Red (i n k : ℕ) (P : Poly) : Prop :=
  ∃ Q, On (Good i n k) Q ∧ P - Q ∈ kernel X
namespace Red
theorem zero : Red i n k 0 := ⟨0,.zero,by simp⟩
theorem sub (h : Red i n k P) (g : Red i n k Q) : Red i n k (P - Q) := by
  obtain ⟨P',hp,h⟩ := h
  obtain ⟨Q',hq,g⟩ := g
  refine ⟨_,hp.sub hq,?_⟩
  rw [sub_sub_sub_comm]
  exact (kernel X).sub_mem h g
theorem mono {m k' : ℕ} (h : Red i n k P) (hi : i ≤ j) (hn : n = m) (hk : k ≤ k') :
    Red j m k' P := by
  obtain ⟨P',hp,h⟩ := h
  subst m
  exact ⟨P', hp.mono (fun w hw =>
    ⟨hw.len, hw.excess.trans (Nat.add_le_add_left hk _), hw.legal, hw.gap, hw.guard.mono hi⟩), h⟩
theorem cut (h : Red i (n+1) k P) : Red (i+1) n (k+1) (D X (Z i) P) := by
  obtain ⟨P',hp,h⟩ := h
  exact ⟨D X (Z i) P', hp.map (fun w hw => (on_del _ _ w).mono fun _ hc => hc.good hw),
    by rw [← map_sub]; exact kernel_D h (by simp)⟩
end Red
theorem Face.red_twice (h : Face Y n w) (i : ℕ) :
    Red i (2*n) 0 (word (twice w)) := by
  obtain ⟨P,hP,hK⟩ := (On.single h).replace
  refine ⟨doubleOp P,hP.map ?_,?_⟩
  · intro v hv; rw [double_word]; exact .single (hv.good_twice i)
  · rw [kernel_eq, ← double_word, ← map_sub]
    rw [kernel_eq] at hK
    exact kernel_double ((On.single h.legal).sub (hP.mono fun _ hv => hv.legal)) hK
public def correction (i : ℕ) (u : W) : W → Poly
  | [] => 0
  | a :: v => word (u ++ X :: (if a = X then Z i else a) :: v)
private theorem cut_local (hw : Z i ∉ w) :
    cons X (del (pair X (Z i)) X (word (Z i :: w))) = correction i [] w := by
  rw [del_cons]
  cases w with
  | nil => simp [correction]
  | cons a w =>
    rw [del_missing (b := Z i) _ (by simp) hw]
    · by_cases ha : a = X
      · subst a; simp [pair,correction]
      · simp [pair,ha,correction]
    · intro j k hj hk; simp [pair,hj,hk]
private theorem cut_raise {u : W} (hu : Z i ∉ u) (hw : Z i ∉ w)
    {l : Letter} (hl : l ≠ Z i) :
    del (pair X (Z i)) l (word (u ++ X :: Z i :: w)) =
      correction i u w - word (u ++ Z i :: w) := by
  induction u generalizing l with
  | nil =>
    rw [List.nil_append, del_cons, cut_local hw]
    simp [pair, hl, sub_eq_add_neg]
  | cons a u ih =>
    simp at hu
    have ha : a ≠ Z i := Ne.symm hu.1
    rw [List.cons_append, del_cons, ih hu.2 ha]
    have hh : head (u ++ X :: Z i :: w) ≠ Z i := by
      cases u
      · simp
      · simp at hu
        exact Ne.symm hu.2.1
    simp [pair,hl,ha,hh]
    cases w <;> simp [correction]
theorem red_raise {u : W} (hu : Z i ∉ u) (hw : Z i ∉ w)
    (h : Red i (n+1) k (word (u ++ X :: Z i :: w)))
    (hc : Red (i+1) n (k+1) (correction i u w)) :
    Red (i+1) n (k+1) (word (u ++ Z i :: w)) := by
  have cut := h.cut
  rw [D,cut_raise hu hw (by simp)] at cut
  simpa using hc.sub cut
public def block (i k : ℕ) : W := List.replicate k X ++ [Z i]
@[simp] theorem len_block (i k : ℕ) : (block i k).length = k+1 := by simp [block]
public def colored : List ℕ → W
  | [] => []
  | k :: s => block s.length (k-1) ++ colored s
public def odds (s : List ℕ) : ℕ := (s.map (·%2)).sum
@[simp] theorem odds_nil : odds [] = 0 := rfl
theorem odds_cons (k : ℕ) (s : List ℕ) :
    odds (k :: s) = k % 2 + odds s := rfl
@[simp] theorem odds_reverse (s : List ℕ) : odds s.reverse = odds s := by simp [odds]
variable {s : List ℕ}
theorem map_colored (s : List ℕ) : (colored s).map merge = code s.reverse := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    simp [colored, block, ih, code_append, code_singleton, merge]
theorem colored_legal (s : List ℕ) : Legal (colored s) ∧ Safe (colored s) := by
  have hy : Y ∉ colored s := by induction s <;> simp [colored,block, *]
  have hg : Guard 0 (colored s) := by
    intro u v he
    simp [he] at hy
  refine ⟨⟨endOK_merge.mp ?_, fun h => hy (List.mem_of_mem_head? h)⟩, hg.safe⟩
  rw [map_colored]
  exact code_end _
theorem colored_avoid (hi : s.length ≤ i) : Z i ∉ colored s := by
  induction s with
  | nil => simp [colored]
  | cons k s ih =>
    have ht : s.length < i := hi
    simp [colored,block,ht.ne',ih ht.le]
theorem twice_append (v w : W) : twice (v ++ w) = twice v ++ twice w := by
  induction v <;> simp [twice, *]
theorem twice_block (i k : ℕ) : twice (block i k) = block i (2*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show block i (k+1) = X :: block i k from rfl, twice, ih,
      show 2*(k+1)+1 = 2*k+1+1+1 by omega]
    rfl
public structure Start (i : ℕ) (w : W) : Prop where
  base : ∃ v, w = twice v ∧ Face Y v.length v
  avoid : ∀ j < i, Z j ∉ w
theorem Start.nil (i : ℕ) : Start i [] :=
  ⟨⟨[],rfl,legal_nil,rfl,by simp⟩, by simp⟩
theorem Start.more (h : Start i w) (hj : j ≤ i) (hk : (k+1)%2 = 0) :
    Start j (w ++ block j k) := by
  constructor
  · obtain ⟨v,rfl,hv⟩ := h.base
    have hy : Y ∉ v ++ block j (k/2) := by simp [block,hv.avoid]
    exact ⟨_,by rw [twice_append,twice_block,show 2*(k/2)+1 = k by omega],
      ⟨by simp [EndOK,block],fun e => hy (List.mem_of_mem_head? e)⟩,rfl,hy⟩
  · intro l hl; simp [h.avoid l (hl.trans_le hj),block,hl.ne]
theorem Start.reduce (h : Start s.length w) (hs : ∀ k ∈ s, 0 < k) :
    Red s.length (w.length + s.sum) (odds s) (word (w ++ colored s)) := by
  induction s using (measure List.length).wf.induction generalizing w with
  | h s ih =>
    cases s with
    | nil =>
      obtain ⟨v,rfl,hv⟩ := h.base
      simpa [colored] using hv.red_twice 0
    | cons k s =>
      simp +contextual at hs
      obtain ⟨hk,hs⟩ := hs
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [List.length_cons] at h ⊢
      rw [odds_cons,List.sum_cons,colored,Nat.succ_sub_one]
      have absorb (l : ℕ) (hl : (l+1)%2=0)
          (t : List ℕ) (lt : t.length ≤ s.length) (ht : ∀ k ∈ t, 0 < k) :
          Red t.length (w.length + (l+1+t.sum)) (odds t)
            (word ((w ++ List.replicate l X) ++ Z t.length :: colored t)) := by
        simpa [block,Nat.add_assoc] using ih t (Nat.lt_succ_of_le lt)
          (h.more (lt.trans (Nat.le_succ _)) hl) ht
      rw [block,List.append_assoc, ← List.append_assoc w]
      by_cases he : (k+1)%2=0
      · exact (absorb k he s le_rfl hs).mono (by omega) rfl (by omega)
      have he' : (k+1+1)%2=0 := by omega
      specialize absorb _ he'
      simp only [List.replicate_succ',List.append_assoc,List.cons_append,List.nil_append] at absorb
      rw [show _ % 2 + odds s = odds s + 1 by omega]
      refine red_raise ?_ (colored_avoid le_rfl) ?_ ?_
      · simp [h.avoid s.length (by omega)]
      · rw [List.append_assoc]
        exact (absorb s le_rfl hs).mono le_rfl (by omega) le_rfl
      cases s with
      | nil => exact Red.zero
      | cons l s =>
        simp at hs
        rw [List.sum_cons,List.length_cons,odds_cons]
        match l with
        | 0 => omega
        | 1 =>
          simp [colored,block,correction]
          exact (absorb s (by simp) hs.2).mono (by omega) (by omega) (by omega)
        | m+2 =>
          rw [colored,show block s.length (m+2-1) = X :: block s.length m by rfl]
          simp [correction]
          exact (absorb ((m+1) :: s) le_rfl (by simpa using hs.2)).mono (by simp)
            (by rw [List.sum_cons]; omega) (by rw [odds_cons]; omega)
theorem reduction (hs : ∀ k ∈ s, 0 < k) :
    ∃ w : W, w.map merge = code s ∧ w.length = s.sum ∧ Legal w ∧ Safe w ∧
      ∃ P, On (Good s.length s.sum (odds s)) P ∧ word w - P ∈ kernel Y := by
  have hm : (colored s.reverse).map merge = code s := by simp [map_colored]
  refine ⟨_, hm, ?_, (colored_legal _).1, (colored_legal _).2, ?_⟩
  · simpa [code_length hs] using congrArg List.length hm
  rw [← kernel_eq]
  simpa [Red] using (Start.nil _).reduce (s := s.reverse) (by simpa using hs)
end Confluence
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PolylogDeriv ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Confluence
open Letter Filter Topology Finset
variable {a : Letter} {w : W} {t : ℝ} {P : Poly}
public def pole (t : ℝ) : Letter → ℝ
  | X => 0
  | Y => 1
  | Z _ => t⁻¹
public def vel (t : ℝ) : Letter → ℝ
  | X => 0
  | Y => 0
  | Z _ => -(t^2)⁻¹
theorem pole_deriv (ht : t ≠ 0) (a : Letter) :
    HasDerivAt (fun s => pole s a) (vel t a) t := by
  cases a
  · exact hasDerivAt_const ..
  · exact hasDerivAt_const ..
  · simpa [pole,vel] using hasDerivAt_inv ht
theorem pole_r (ht : t ≠ 0) (ha : a ≠ X) :
    pole t a * r a t = 1 := by cases a <;> simp_all [pole,r]
public abbrev wx := pair Y X
public def wy : Weight
  | Y, Z _ => 1
  | Z _, Y => 1
  | _, _ => 0
public def ld (t : ℝ) (a b : Letter) : ℝ :=
  t⁻¹ * wx a b + (t-1)⁻¹ * wy a b - t⁻¹
theorem ld_symm (t : ℝ) (a b : Letter) : ld t a b = ld t b a := by
  cases a <;> cases b <;> rfl
theorem ld_mul (ht : t ∈ Set.Ioo 0 1) (a b : Letter) :
    ld t a b * (pole t a - pole t b) = vel t a - vel t b := by
  have hn := ht.1.ne'
  have hn' := sub_ne_zero.mpr ht.2.ne
  cases a <;> cases b <;> simp [ld,wx,pair,wy,pole,vel] <;> field_simp <;> ring
theorem ld_continuous (a b : Letter) :
    ContinuousOn (fun t => ld t a b) (Set.Ioo 0 1) := by
  have hinv := continuousOn_id.inv₀ (fun (_ : ℝ) (ht : _ ∈ Set.Ioo 0 1) => ht.1.ne')
  exact ((hinv.mul continuousOn_const).add
    (((continuousOn_id.sub continuousOn_const).inv₀
      (fun _ ht => sub_ne_zero.mpr ht.2.ne)).mul continuousOn_const)).sub hinv
public def dz (g : ℕ → ℝ) (n : ℕ) : ℝ := (n+1) * g (n+1)
public def step (p : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun g n := n * g n - p * dz g n
  map_add' := by intros; ext; simp [dz]; ring
  map_smul' := by intros; ext; simp [dz]; ring
theorem step_apply (p : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    step p g n = n * g n - p * dz g n := rfl
theorem step_eq_zero {p : ℝ} {g : ℕ → ℝ} (hz : g 0 = 0) (h : step p g = 0) :
    g = 0 := by
  ext n
  change g n = 0
  induction n with
  | zero => exact hz
  | succ n ih =>
    by_cases hp : p = 0
    · simpa [hp,step_apply,show (n:ℝ)+1 ≠ 0 by positivity] using congrFun h (n+1)
    · simpa [step_apply,ih,hp,dz,show (n:ℝ)+1 ≠ 0 by positivity] using congrFun h n
theorem step_dz (p : ℝ) (g : ℕ → ℝ) :
    step p (dz g) = dz (step p g) - dz g := by
  ext; simp [step_apply,dz]; ring
theorem step_swap (p q : ℝ) (g : ℕ → ℝ) :
    step p g = step q g + (q-p) • dz g := by
  ext; simp [step_apply]; ring
theorem dz_nil (t : ℝ) : dz (f t []) = 0 := by ext; simp [dz]
theorem step_nil (p t : ℝ) : step p (f t []) = 0 := by
  ext n; cases n <;> simp [step_apply,dz_nil]
theorem f_mul (ha : a ≠ X) (t : ℝ) (w : W) (n : ℕ) :
    n * f t (a :: w) n = -(∑ m ∈ range n, r a t ^ (n-m) * f t w m) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  rw [f_cons ha,mul_div_cancel₀ _ (by positivity)]
theorem step_f (ht : t ≠ 0) (hw : EndOK (a :: w)) :
    step (pole t a) (f t (a :: w)) = f t w := by
  ext n
  rw [step_apply]
  by_cases ha : a = X
  · subst a
    have hw' : w ≠ [] := fun e => (endOK_cons.mp hw).2 e rfl
    rw [pole,zero_mul,sub_zero,f_X]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hw']
    · rw [mul_div_cancel₀ _ (by positivity)]
  rw [f_mul ha, dz, ← Nat.cast_succ, f_mul ha, mul_neg, mul_sum, sum_range_succ,
    show n.succ-n = 1 by omega, pow_one, ← mul_assoc, pole_r ht ha, one_mul]
  have hm (m : ℕ) (hm : m ∈ range n) :
      pole t a * (r a t ^ (n.succ-m) * f t w m) = r a t ^ (n-m) * f t w m := by
    rw [Nat.succ_sub (mem_range.mp hm).le,pow_succ',mul_assoc,← mul_assoc (pole t a),
      pole_r ht ha, one_mul]
  rw [sum_congr rfl hm]
  abel
public def ft (t : ℝ) (w : W) (n : ℕ) : ℝ := deriv (fun s => f s w n) t
theorem ft_has (t : ℝ) (w : W) (n : ℕ) :
    HasDerivAt (fun s => f s w n) (ft t w n) t :=
  ((differentiable_f w n) t).hasDerivAt
theorem ft_nil (t : ℝ) : ft t [] = 0 := by ext; simp [ft]
theorem ft_zero (t : ℝ) (w : W) : ft t w 0 = 0 := by simp [ft]
theorem step_ft (ht : t ≠ 0) (hw : EndOK (a :: w)) :
    step (pole t a) (ft t (a :: w)) =
      ft t w + vel t a • dz (f t (a :: w)) := by
  ext n
  have h := ((ft_has t (a :: w) n).const_mul (n : ℝ)).sub
    ((pole_deriv ht a).mul ((ft_has t (a :: w) (n+1)).const_mul (n+1 : ℝ)))
  have e := (ft_has t w n).unique (h.congr_of_eventuallyEq (by
    filter_upwards [eventually_ne_nhds ht] with s hs using congrFun (step_f hs hw).symm n))
  simp [step_apply,e,dz]
  ring
theorem step_extended (ht : t ≠ 0) (h : On (fun v => EndOK (a :: v)) P) :
    step (pole t a) (extend (f t) (cons a P)) = extend (f t) P := by
  refine h.induct (motive := fun P => step (pole t a) (extend (f t) (cons a P)) = extend (f t) P) (by simp) ?_ ?_ ?_
  · intro w hw; rw [cons_word,extend_word,extend_word,step_f ht hw]
  · intro _ _ h g; simp only [map_add,h,g]
  · intro _ h; simp only [map_neg,h]
theorem step_del (ht : t ≠ 0) (hw : EndOK w) (a : Letter) (p : Weight) :
    step (pole t a) (extend (f t) (cons a (del p a (word w)))) =
      extend (f t) (del p a (word w)) :=
  step_extended ht ((on_del p a w).mono fun _ hc => hc.cons_end_ok hw)
theorem del_X_zero (p : Weight) (t : ℝ) (w : W) :
    extend (f t) (del p X (word w)) 0 = 0 := by
  refine (on_del p X w).induct (motive := fun P => extend (f t) P 0 = 0) (by simp) ?_ ?_ ?_
  · rintro _ ⟨u,a,v,-,rfl,h⟩
    rw [extend_word,f_zero,if_neg]
    intro e; obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e; exact h rfl
  · intro _ _ h g; simp [h,g]
  · intro _ h; simp [h]
public def err (t : ℝ) (l : Letter) (w : W) :=
  ft t w + ld t l (head w) • step (pole t l) (f t w) + vel t l • dz (f t w)
    - t⁻¹ • extend (f t) (del wx l (word w))
    - (t-1)⁻¹ • extend (f t) (del wy l (word w))
theorem err_cons (ht : t ∈ Set.Ioo 0 1) (hw : EndOK (a :: w)) (l : Letter) :
    err t l (a :: w) =
      ft t (a :: w) + ld t a (head w) • f t w + vel t a • dz (f t (a :: w))
      - t⁻¹ • extend (f t) (cons a (del wx a (word w)))
      - (t-1)⁻¹ • extend (f t) (cons a (del wy a (word w))) := by
  rw [err,step_swap _ (pole t a),step_f ht.1.ne' hw,head_cons,ld_symm t l,
    smul_add,smul_smul,ld_mul ht,del_cons,del_cons]
  simp only [map_add,map_zsmul,extend_word]
  rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  unfold ld
  simp only [Int.cast_sub]
  module
theorem err_zero (ht : t ∈ Set.Ioo 0 1) (hw : EndOK w) (l : Letter) :
    err t l w = 0 := by
  induction w generalizing l with
  | nil => simp [err,ft_nil,step_nil,dz_nil]
  | cons a w ih =>
    refine step_eq_zero (p := pole t a) ?_ ?_
    · rw [err_cons ht hw,← err_cons ht hw X]
      simp [err,vel,pole,step_apply,ft_zero,del_X_zero]
    · have hw' := (endOK_cons.mp hw).1
      have hn := ht.1.ne'
      rw [err_cons ht hw]
      simp only [map_add,map_sub,map_smul,step_ft hn hw,step_dz,step_f hn hw,
        step_del hn hw']
      rw [← ih hw' a,err,smul_sub]
      abel
public def ps (k : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∑ n ∈ range k, g n
  map_add' := fun _ _ => sum_add_distrib
  map_smul' := fun _ _ => by rw [smul_sum]; rfl
theorem ps_step (g : ℕ → ℝ) (k : ℕ) :
    ps k (step 1 g) = -(k * g k) := by
  change (∑ n ∈ range k, step 1 g n) = _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,step_apply,dz,Nat.cast_succ]
    ring
theorem ps_has (hw : EndOK w) (ht : t ∈ Set.Ioo 0 1) (k : ℕ) :
    HasDerivAt (fun s => ps k (f s w))
      (t⁻¹ * ps k (extend (f t) (del wx Y (word w)))
       + (t-1)⁻¹ * ps k (extend (f t) (del wy Y (word w)))
       + ld t Y (head w) * (k * f t w k)) t := by
  have h : HasDerivAt (fun s => ps k (f s w)) (ps k (ft t w)) t :=
    HasDerivAt.fun_sum (fun n (_ : n ∈ range k) => ft_has t w n)
  have e := congrArg (ps k) (err_zero ht hw Y)
  simp [err,vel,pole,ps_step] at e
  convert h using 1
  linear_combination -e
private theorem joint {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {s : Set ℝ}
    (h : TendstoUniformlyOn F g atTop s)
    (hc : ContinuousOn g s) (hs : s ∈ 𝓝 t) :
    Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (g t)) := by
  refine ((hc.continuousAt hs).tendsto.comp tendsto_snd).congr_uniformity ?_
  intro U hU
  exact prod_mono le_rfl (le_principal_iff.mpr hs) (h.tendstoUniformlyOnFilter U hU)
theorem On.ps_joint (h : On Legal P) (ht : t ∈ Set.Ioo 0 1) :
    Tendsto (fun p : ℕ × ℝ => ps p.1 (extend (f p.2) P))
      (atTop ×ˢ 𝓝 t) (𝓝 (extend G P t)) := by
  refine h.induct (motive := fun P => Tendsto (fun p : ℕ × ℝ => ps p.1 (extend (f p.2) P)) (atTop ×ˢ 𝓝 t) (𝓝 (extend G P t))) (by simp) ?_ ?_ ?_
  · intro w hw
    simp only [extend_word]
    obtain ⟨A,lt,hA⟩ := exists_between ht.2
    have hu : Usable w A := .inl ⟨(ht.1.trans lt).le,hA⟩
    exact joint (hw.uniform hu) (hw.continuousOn hu) (Icc_mem_nhds ht.1 lt)
  · intro _ _ h g; simp only [map_add,Pi.add_apply]; exact h.add g
  · intro _ h; simp only [map_neg,Pi.neg_apply]; exact h.neg
private theorem joint_deriv {F F' : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {d : ℝ}
    (h : ∀ᶠ s in 𝓝 t, ∀ k, HasDerivAt (F k) (F' k s) s)
    (hg : ∀ᶠ s in 𝓝 t, Tendsto (fun k => F k s) atTop (𝓝 (g s)))
    (hd : Tendsto (fun p : ℕ × ℝ => F' p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 d)) :
    HasDerivAt g d t := by
  refine hasDerivAt_of_tendstoUniformlyOnFilter (f' := F') (g' := fun _ => d) ?_ ?_ hg
  · have hh : Tendsto (fun p : ℕ × ℝ => (d,F' p.1 p.2)) (atTop ×ˢ 𝓝 t)
        (uniformity ℝ) := tendsto_uniformity_iff_dist_tendsto_zero.mpr (by
          simpa using (tendsto_const_nhds (x := d)).dist hd)
    exact fun _ hU => hh hU
  · filter_upwards [tendsto_snd.eventually h] with p hp using hp p.1
theorem Legal.deriv (hw : Legal w) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (G w)
      (t⁻¹ * extend G (del wx Y (word w)) t +
       (t-1)⁻¹ * extend G (del wy Y (word w)) t) t := by
  refine joint_deriv ((isOpen_Ioo.eventually_mem ht).mono (fun s hs => ps_has hw.ok hs)) ?_ ?_
  · filter_upwards [isOpen_Ioo.eventually_mem ht] with s hs using
      (hw.summable (.inl ⟨hs.1.le,hs.2⟩)).hasSum.tendsto_sum_nat
  · obtain ⟨A,lt,hA⟩ := exists_between ht.2
    have hu : Usable w A := .inl ⟨(ht.1.trans lt).le,hA⟩
    have hd := joint (hw.decay hu) continuousOn_const (Icc_mem_nhds ht.1 lt)
    have hc := (ld_continuous Y (head w)).continuousAt (isOpen_Ioo.mem_nhds ht)
    have sx := ((On.single hw).del_legal wx).ps_joint ht
    have sy := ((On.single hw).del_legal wy).ps_joint ht
    simpa only [Function.comp_apply,mul_zero,add_zero] using
      (((tendsto_snd.inv₀ ht.1.ne').mul sx).add
        (((tendsto_snd.sub_const 1).inv₀ (sub_ne_zero.mpr ht.2.ne)).mul sy)).add
        ((hc.tendsto.comp tendsto_snd).mul hd)
theorem On.deriv (h : On Legal P) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (extend G P)
      (t⁻¹ * extend G (del wx Y P) t + (t-1)⁻¹ * extend G (del wy Y P) t) t := by
  refine h.induct (motive := fun P => HasDerivAt (extend G P) (t⁻¹ * extend G (del wx Y P) t + (t-1)⁻¹ * extend G (del wy Y P) t) t) ?_ ?_ ?_ ?_
  · simp
  · intro w hw; rw [extend_word]; exact hw.deriv ht
  · intro _ _ h g; simp only [map_add,Pi.add_apply,mul_add]
    rw [add_add_add_comm]; exact h.add g
  · intro _ h; simp only [map_neg,Pi.neg_apply,mul_neg,← neg_add]; exact h.neg
theorem del_sum {ι : Type*} (s : Finset ι) (p : ι → Weight) (l : Letter) (P : Poly) :
    del (∑ i ∈ s, p i) l P = ∑ i ∈ s, del (p i) l P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [del_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,del_add,ih]
private theorem wy_eq (s : Finset Letter) (a b : Letter) (ha : a ∈ s) (hb : b ∈ s) :
    wy a b = (∑ i ∈ (s.erase X).erase Y, pair Y i) a b := by
  simp only [Finset.sum_apply]
  cases a <;> cases b <;> simp [wy,pair,ha,hb]
theorem kernel_wx (h : P ∈ kernel Y) : del wx Y P ∈ kernel Y :=
  kernel_D h (by simp)
theorem kernel_wy (h : P ∈ kernel Y) : del wy Y P ∈ kernel Y := by
  obtain ⟨s,hx,hy,hs⟩ := finite_alphabet P
  rw [hs.del_congr_alphabet hx hy (wy_eq s),del_sum]
  exact (kernel Y).sum_mem fun _ hi => kernel_D h (mem_erase.mp hi).1
end Confluence
open OAI.NumberTheory.Transcendence.Curves Filter Topology
namespace RegAt
open Polynomial
variable {f g : ℝ → ℂ} {x y : ℂ}
theorem add (h : RegAt f x) (h' : RegAt g y) :
    RegAt (f + g) (x + y) := by
  obtain ⟨p,hx,h⟩ := h
  obtain ⟨q,hy,h'⟩ := h'
  exact ⟨p+q,by simp [hx,hy],by simpa only [Pi.add_apply,eval_add,add_sub_add_comm,add_zero]
    using (h.add h')⟩
theorem const_mul (h : RegAt f x) (c : ℂ) :
    RegAt (fun t => c * f t) (c*x) := by
  obtain ⟨p,hx,h⟩ := h
  exact ⟨C c * p,by simp [hx], by simpa [mul_sub] using h.const_mul c⟩
theorem neg (h : RegAt f x) : RegAt (-f) (-x) := by
  simpa [Pi.neg_def] using h.const_mul (-1)
theorem of_tendsto (h : Tendsto f (𝓝[<] 1) (𝓝 x)) : RegAt f x :=
  ⟨C x,by simp,by simpa using h.sub_const x⟩
theorem add_error (h : RegAt f x) (he : Tendsto (g - f) (𝓝[<] 1) (𝓝 0)) :
    RegAt g x := by simpa using (of_tendsto he).add h
theorem congr (h : RegAt f x) (he : Set.EqOn f g (Set.Ioo 0 1)) : RegAt g x := by
  apply h.add_error
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  simp [he ht]
private theorem reg_zero_unique (h : RegAt 0 x) : x = 0 := by
  obtain ⟨p,hx,h⟩ := h
  let L (t : ℝ) : ℂ := Real.log (1-t)
  have hlim : Tendsto (fun t => p.eval (L t)) (𝓝[<] 1) (𝓝 0) := by simpa [L] using h.neg
  rcases le_or_gt p.degree 0 with hdeg|hdeg
  · rw [eq_C_of_degree_le_zero hdeg] at hx hlim
    simp at hx
    simp only [eval_C] at hlim
    exact hx.symm.trans (tendsto_nhds_unique tendsto_const_nhds hlim)
  · have sub : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← sub_self (1:ℝ)]
        exact (tendsto_id'.mpr nhdsWithin_le_nhds).const_sub 1
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < 1 from ht)
    have norm_top : Tendsto (fun t => ‖L t‖) (𝓝[<] 1) atTop := by
      simp only [L,Complex.norm_real,Real.norm_eq_abs]
      exact tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp sub)
    exact False.elim (hlim.norm.not_tendsto (disjoint_nhds_atTop _)
      (p.tendsto_norm_atTop hdeg norm_top))
theorem unique (h : RegAt f x) (h' : RegAt f y) : x = y :=
  sub_eq_zero.mp (reg_zero_unique (by simpa [sub_eq_add_neg] using h.add h'.neg))
end RegAt
theorem eq_path {f g : ℝ → ℂ} {x : ℂ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 x)) (hg : Tendsto g (𝓝[>] 0) (𝓝 x))
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ d : ℂ, HasDerivAt f d t ∧ HasDerivAt g d t) :
    Set.EqOn f g (Set.Ioo 0 1) := by
  have hd (t) (ht : t ∈ Set.Ioo (0:ℝ) 1) : HasDerivAt (f-g) 0 t := by
    obtain ⟨d,hf,hg⟩ := h t ht
    simpa using hf.sub hg
  intro t ht
  suffices (f-g) t = x - x by simpa [sub_eq_zero] using this
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (hf.sub hg) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) ht hs
open Confluence Letter
private theorem aux_deriv (b : Bool) (v : List Bool)
    (hv : (b :: v).getLast? ≠ some false) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t => (G ((b :: v).map aux) t : ℂ))
      ((G (v.map aux) t : ℂ) / (t - if b then 1 else 0)) t := by
  have hm : Y ∉ aux b :: v.map aux := by
    change Y ∉ (b :: v).map aux
    intro h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    cases a <;> cases e
  have hx : ∀ i j, i ≠ Y → j ≠ Y → wx i j = 0 :=
    fun i j hi hj => by simp [wx,pair,hi,hj]
  have hy : ∀ i j, i ≠ Y → j ≠ Y → wy i j = 0 := by
    intro i j hi hj
    cases i <;> cases j <;> first | rfl | contradiction
  have hd := (legal_aux hv).deriv ht
  rw [List.map_cons,del_missing hx (by simp) hm,del_missing hy (by simp) hm] at hd
  cases b <;> simpa [wx,pair,wy,aux,div_eq_mul_inv,mul_comm] using hd.ofReal_comp
variable {A : Words ℂ Bool} {F : List Bool → ℝ → ℂ} {v : List Bool}
theorem IsKZPath.aux_eq (h : IsKZPath A F) (hv : v.getLast? ≠ some false) :
    Set.EqOn (F v) (fun t => (G (v.map aux) t : ℂ)) (Set.Ioo 0 1) := by
  induction v with
  | nil => exact fun t ht => by simp [h.nil ht]
  | cons b v ih =>
    have he : (b :: v).getLast? = some true := by simpa [List.getLast?_cons] using hv
    have hp : ¬IsPure ((b :: v).map aux) :=
      fun hp => hp 0 (List.mem_map.mpr ⟨true,List.mem_of_getLast? he,rfl⟩)
    apply eq_path (h.at_zero _ he)
    · simpa only [Complex.ofReal_zero,G_at_zero hp] using (legal_aux hv).at_zero.ofReal
    intro t ht
    have hv' : v.getLast? ≠ some false :=
      fun e => hv (by simp [List.getLast?_cons,e])
    exact ⟨_,h.deriv _ _ ht,by rw [ih hv' ht]; exact aux_deriv b v hv ht⟩
theorem IsKZ.reg_aux (h : IsKZ A) (hv : v.getLast? ≠ some false) :
    RegAt (fun t => (G (v.map aux) t : ℂ)) (A v) := by
  obtain ⟨F,hF⟩ := h.path
  exact (hF.regularize v).congr (hF.aux_eq hv)
theorem IsKZ.reg_safe (h : IsKZ A) {w : W} (hw : Legal w) (hs : Safe w) :
    RegAt (fun t => (G w t : ℂ)) (A (w.map merge)) := by
  apply (h.reg_aux (endOK_merge.mpr hw.ok)).add_error
  simpa [Pi.sub_def,merged] using (hs.merger hw).ofReal
theorem IsKZ.aux_value (h : IsKZ A) (hv : v.getLast? ≠ some false)
    (hh : v.head? ≠ some true) :
    A v = (G (v.map aux) 1 : ℂ) := by
  apply (h.reg_aux hv).unique
  exact RegAt.of_tendsto ((legal_aux hv).at_one (by
    rw [List.head?_map]
    cases e : v.head? with
    | none => rfl
    | some b =>
      cases b
      · rfl
      · exact (hh e).elim)).ofReal
theorem IsKZ.pure_value (h : IsKZ A) {w : W} (hw : Legal w) (hp : IsPure w) :
    A (w.map merge) = (G w 0 : ℂ) := by
  have hs : Safe w := by
    cases w with
    | nil => trivial
    | cons a w =>
      rcases hp.base (List.mem_cons_self (a := a)) with rfl|rfl
      · trivial
      · exact (hw.first rfl).elim
  apply (h.reg_safe hw hs).unique
  have e (t : ℝ) : G w t = G w 0 := by
    exact tsum_congr fun n => (hp.f_invariant t n).trans (hp.f_invariant 0 n).symm
  exact RegAt.of_tendsto (tendsto_const_nhds.congr fun t => congrArg _ (e t).symm)
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Series ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace SeriesProof
open Finset Filter Topology
open Confluence Letter
public abbrev Tuple (d : ℕ) := {m : Fin d → ℕ // StrictMono m}
variable {d : ℕ}
public def Below (n : ℕ) (m : Tuple d) : Prop := ∀ i, m.val i < n
theorem finite_below (d n : ℕ) : Set.Finite {m : Tuple d | Below n m} := by
  exact ((Set.Finite.pi fun _ : Fin d => Set.finite_Iio n).preimage
    (Subtype.val_injective (p := StrictMono)).injOn).subset (fun m hm i _ => hm i)
public def box (d n : ℕ) : Finset (Tuple d) := (finite_below d n).toFinset
theorem mem_box {m : Tuple d} {n : ℕ} : m ∈ box d n ↔ Below n m :=
  Set.Finite.mem_toFinset _
theorem mono_box (d : ℕ) : Monotone (box d) :=
  fun _ _ h _ hm => mem_box.mpr fun i => (mem_box.mp hm i).trans_le h
theorem tendsto_box (d : ℕ) : Tendsto (box d) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  change ∀ᶠ n in atTop, ∀ ⦃m⦄, m ∈ s → m ∈ box d n
  rw [eventually_all_finset]
  intro m _
  simp only [mem_box, Below]
  exact eventually_all.mpr fun _ => eventually_gt_atTop _
theorem mem_box_succ {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) n ↔ m.val (Fin.last d) < n :=
  mem_box.trans ⟨fun h => h _, fun h _ => (m.2.monotone (Fin.le_last _)).trans_lt h⟩
theorem box_zero (d : ℕ) : box (d+1) 0 = ∅ := by ext; simp [mem_box_succ]
theorem mem_box_diff {m : Tuple (d+1)} {n : ℕ} :
    m ∈ box (d+1) (n+1) \ box (d+1) n ↔ m.val (Fin.last d) = n := by
  rw [Finset.mem_sdiff, mem_box_succ, mem_box_succ]; omega
public def init (m : Tuple (d+1)) : Tuple d :=
  ⟨fun i => m.val i.castSucc, fun _ _ h => m.2 h⟩
public def snoc {n : ℕ} (m : Tuple d) (hm : m ∈ box d n) : Tuple (d+1) :=
  ⟨Fin.snoc m.val n, by
    intro i j h
    cases i using Fin.lastCases with
    | last => exact ((Fin.le_last j).not_gt h).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa using mem_box.mp hm i
      | cast j => simpa using m.2 (show i < j from h)⟩
public def partialValue (s : Fin d → ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ box d n, ∏ i : Fin d, 1 / ((m.val i : ℝ) + 1) ^ s i
theorem partialValue_diff (s : Fin (d+1) → ℕ) (n : ℕ) :
    partialValue s (n+1) - partialValue s n =
      partialValue (fun i => s i.castSucc) n / (n+1) ^ s (Fin.last d) := by
  unfold partialValue
  rw [← sum_sdiff_eq_sub (mono_box _ (Nat.le_succ n)), sum_div]
  refine sum_bij' (fun x _ => init x) snoc ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_box.mpr fun i => (x.2 (Fin.castSucc_lt_last i)).trans_eq (mem_box_diff.mp hx)
  · intro y hy
    rw [mem_box_diff]
    simp [snoc]
  · intro x hx
    apply Subtype.ext; funext i
    cases i using Fin.lastCases <;> simp [snoc, init, mem_box_diff.mp hx]
  · intro y hy
    apply Subtype.ext; funext i
    simp [init, snoc]
  · intro x hx
    rw [Fin.prod_univ_castSucc, mem_box_diff.mp hx, mul_one_div]
    rfl
theorem partialValue_empty (s : Fin 0 → ℕ) (n : ℕ) : partialValue s n = 1 := by
  let x : Tuple 0 := ⟨Fin.elim0, fun {i} => Fin.elim0 i⟩
  have : box 0 n = {x} := by
    ext y
    rw [mem_box, mem_singleton]
    exact iff_of_true (fun i => Fin.elim0 i) (Subsingleton.elim ..)
  simp [partialValue, this]
theorem partialValue_zero (s : Fin (d+1) → ℕ) : partialValue s 0 = 0 := by
  simp [partialValue, box_zero]
theorem partialValue_cast {e : ℕ} (h : d = e) (s : Fin d → ℕ) :
    partialValue s = partialValue (fun i => s (Fin.cast h.symm i)) := by subst e; rfl
theorem partial_append_diff (s : List ℕ) (k n : ℕ) :
    partialValue (s ++ [k]).get (n+1) - partialValue (s ++ [k]).get n =
      partialValue s.get n / (n+1) ^ k := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_diff]
  have h' : (fun i => (s ++ [k]).get (Fin.cast h.symm i.castSucc)) = s.get := by
    funext i; simp
  rw [h']
  simp
theorem partial_append_zero (s : List ℕ) (k : ℕ) :
    partialValue (s ++ [k]).get 0 = 0 := by
  have h : (s ++ [k]).length = s.length + 1 := by simp
  rw [partialValue_cast h, partialValue_zero]
theorem f_block (w : W) {k : ℕ} (hk : k > 0) (n : ℕ) :
    f 1 ((code [k]).map aux ++ w) (n+1) =
      -(∑ i ∈ range (n+1), f 1 w i) / (n+1)^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [code_singleton]
    simp [aux, f_cons, r]
  | succ k hk ih =>
    rw [show code [k+1] = false :: code [k] by
      rw [code_singleton, code_singleton, show k+1-1 = k-1+1 by omega,
        List.replicate_succ, List.cons_append]]
    rw [List.map_cons, aux, List.cons_append, f_X, ih, div_div, pow_succ, Nat.cast_add_one]
theorem partial_identity (s : List ℕ) (hs : ∀ k ∈ s, 0 < k) (n : ℕ) :
    ∑ i ∈ range (n+1), f 1 ((code s).map aux) i = (-1)^s.length * partialValue s.get n := by
  induction s using List.reverseRecOn generalizing n with
  | nil =>
    rw [show partialValue ([] : List ℕ).get n = 1 from partialValue_empty _ _]
    simp
  | append_singleton s k ih =>
    simp [or_imp, forall_and] at hs
    induction n with
    | zero =>
      rw [partial_append_zero]
      simp [code_append, code_singleton]
    | succ n hn =>
      rw [sum_range_succ, hn, code_append, List.map_append, f_block _ hs.2, ih hs.1]
      rw [show (-1 : ℝ) ^ (s ++ [k]).length = (-1)^s.length * (-1) by simp [pow_succ],
        sub_eq_iff_eq_add.mp (partial_append_diff s k n)]
      ring
end SeriesProof
open SeriesProof Filter Topology Confluence
variable {s : List ℕ}
theorem Admissible.usable (hs : Admissible s) : Usable ((code s).map aux) 1 := by
  refine .inr ⟨rfl, ?_⟩
  rw [List.head?_map]
  have := hs.code_head
  rcases h : (code s).head? with _|(_|_) <;> simp_all [aux]
theorem mzvTerm_pos (s : List ℕ) (m) : 0 < mzvTerm s m :=
  Finset.prod_pos fun _ _ => by positivity
theorem Admissible.hasSum (hs : Admissible s) :
    HasSum (mzvTerm s) ((-1)^s.length * G ((code s).map aux) 1) := by
  let S (T : Finset (Tuple s.length)) := ∑ m ∈ T, mzvTerm s m
  have hmono : Monotone S := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg h (fun m _ _ => (mzvTerm_pos s m).le)
  let w := (code s).map aux
  have hf : HasSum (f 1 w) (G w 1) := ((legal_aux (code_end s)).summable hs.usable).hasSum
  have hp : Tendsto (fun n => S (box _ n)) atTop (𝓝 ((-1)^s.length * G w 1)) := by
    refine (((hf.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).const_mul _).congr
      (fun n => ?_)
    dsimp only [Function.comp_apply, w]
    rw [partial_identity s hs.1, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
      one_pow, one_mul]
    rfl
  change Tendsto S atTop (𝓝 _)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨n, hn⟩ := (hp.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (box s.length n)] with T hT
    exact hn.trans_le (hmono hT)
  · refine Eventually.of_forall fun T => lt_of_le_of_lt ?_ ha
    refine ge_of_tendsto hp ?_
    filter_upwards [(tendsto_box s.length).eventually (eventually_ge_atTop T)]
      with n hn using hmono hn
theorem Admissible.G_eq (hs : Admissible s) :
    G ((code s).map aux) 1 = (-1)^s.length * mzv s := by
  rw [mzv, hs.hasSum.tsum_eq, ← mul_assoc, ← mul_pow]; simp
@[simp] theorem admissible_nil : Admissible [] := by simp [Admissible]
@[simp] theorem mzv_nil : mzv [] = 1 := by
  simpa using admissible_nil.G_eq.symm
theorem Admissible.mzv_pos (hs : Admissible s) : 0 < mzv s :=
  hs.hasSum.summable.tsum_pos (fun m => (mzvTerm_pos _ m).le)
    ⟨fun i => i.val, fun _ _ h => h⟩ (mzvTerm_pos ..)
@[simp] theorem admissible_singleton {k : ℕ} : Admissible [k] ↔ 2 ≤ k := by
  simp [Admissible]; omega
theorem mzv_singleton {k : ℕ} (hk : 2 ≤ k) :
    (mzv [k] : ℂ) = riemannZeta k := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by
    rw [Complex.natCast_re]; exact_mod_cast hk), mzv, Complex.ofReal_tsum]
  let e : Tuple 1 ≃ ℕ :=
    { toFun := fun m => m.val 0
      invFun := fun n => ⟨fun _ => n, fun _ _ h => False.elim (h.ne (Subsingleton.elim ..))⟩
      left_inv := fun m => Subtype.ext (funext fun i => congrArg m.val (Subsingleton.elim ..))
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  apply tsum_congr
  intro m
  simp [mzvTerm, e]
theorem MZVSeries.assemblyStep : MZVSeries :=
  ⟨fun _ h => h.hasSum.summable, mzv_nil, fun _ h => mzv_singleton h⟩
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.Curves
variable {A : Words ℂ Bool}
theorem IsKZ.mzv (h : IsKZ A) {s : List ℕ} (hs : Admissible s) :
    A (code s) = (-1) ^ s.length * (mzv s : ℂ) := by
  rw [h.aux_value (code_end s) hs.code_head, hs.G_eq]
  push_cast
  rfl
theorem Realization.assemblyStep : Realization := fun _ h _ => h.mzv
public def coeffSpace (R : Type*) [CommRing R] [Algebra R ℂ] (A : Words ℂ Bool) (n : ℕ) :=
  Submodule.span R (A '' {w | w.length = n})
variable {x y : ℂ} {m n : ℕ}
section
variable {R : Type*} [CommRing R] [Algebra R ℂ]
theorem coeff_mem {w : List Bool} (hw : w.length = n) :
    A w ∈ coeffSpace R A n := Submodule.subset_span ⟨w,hw,rfl⟩
theorem IsKZ.one_mem (h : IsKZ A) : 1 ∈ coeffSpace R A 0 := by
  rw [← h.nil]; exact coeff_mem rfl
theorem shuffleSum_mem (S : Submodule R ℂ) {f : List Bool → ℂ} {u v : List Bool}
    (hf : ∀ w ∈ shuffles u v, f w ∈ S) :
    shuffleSum f u v ∈ S := by
  apply list_sum_mem
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact hf w hw
theorem IsKZ.mul_mem (h : IsKZ A) (hx : x ∈ coeffSpace R A m)
    (hy : y ∈ coeffSpace R A n) :
    x * y ∈ coeffSpace R A (m+n) := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ coeffSpace R A (m+n))
    ?_ (by simp) (by simp) ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    rw [← h.shuffle]
    exact shuffleSum_mem _ fun _ hw =>
      coeff_mem ((length_of_mem_shuffles hw).trans (congrArg₂ _ hu hv))
  · intros; rw [add_mul]; exact add_mem ‹_› ‹_›
  · intros; rw [mul_add]; exact add_mem ‹_› ‹_›
  · intros; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ‹_›
  · intros; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ‹_›
end
namespace Confluence
open Filter Topology Letter
public def evenSpace (A : Words ℂ Bool) (n : ℕ) : Submodule ℤ ℂ :=
  Ideal.span {(2:ℤ)} • coeffSpace ℤ A n
theorem even_of_double (hx : x ∈ coeffSpace ℤ A n) : x + x ∈ evenSpace A n := by
  rw [← two_smul ℤ]
  exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) hx
theorem even_mul (h : IsKZ A) (hx : x ∈ evenSpace A m) (hy : y ∈ coeffSpace ℤ A n) :
    x*y ∈ evenSpace A (m+n) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr z hz; rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (h.mul_mem hz hy)
  · intro _ _ hf hg; rw [add_mul]; exact add_mem hf hg
public def mergedValue (A : Words ℂ Bool) := extend (fun w => A (w.map merge))
@[simp] theorem merged_word (A : Words ℂ Bool) (w : W) :
    mergedValue A (word w) = A (w.map merge) := extend_word ..
variable {P : Poly} {p : W → Prop}
theorem On.merged_mem (h : On p P) (S : Submodule ℤ ℂ)
    (hw : ∀ w, p w → A (w.map merge) ∈ S) :
    mergedValue A P ∈ S :=
  h.induct (motive := fun P => mergedValue A P ∈ S) (by simp) (fun w hp => by rw [merged_word]; exact hw w hp)
    (fun _ _ hf hg => by rw [map_add]; exact add_mem hf hg)
    (fun _ hf => by rw [map_neg]; exact neg_mem hf)
theorem On.proj_on (h : On p P) : On p (proj P) :=
  h.map fun w hw => by
    by_cases hp : IsPure w
    · rw [hp.proj_eq]; exact .single hw
    · rw [proj_eq_zero hp]; exact .zero
theorem On.halve (h : On p (P + P)) : On p P := by
  intro w hw
  apply h
  rw [Finsupp.add_apply]
  omega
public def polylog (P : Poly) (t : ℝ) : ℂ := extend G P t
public def initial (A : Words ℂ Bool) (P : Poly) : ℂ := mergedValue A (proj P)
theorem On.initial_even (h : On (fun w => w.length = n) P)
    (hk : P ∈ kernel Y) : initial A P ∈ evenSpace A n := by
  obtain ⟨Q,hQ⟩ := kernel_proj hk
  have hs := h.proj_on
  rw [hQ] at hs
  rw [initial,hQ,map_add]
  exact even_of_double (hs.halve.merged_mem _ fun w hw =>
    coeff_mem ((List.length_map ..).trans hw))
theorem On.initial_tendsto (h : On Legal P) (ha : IsKZ A) :
    Tendsto (polylog P) (𝓝[>] 0) (𝓝 (initial A P)) := by
  unfold initial polylog
  refine h.induct (motive := fun P => Tendsto (fun t => (extend G P t : ℂ)) (𝓝[>] 0) (𝓝 (mergedValue A (proj P)))) (by simp) ?_ ?_ ?_
  · intro w hw
    by_cases hp : IsPure w
    · rw [hp.proj_eq,merged_word,ha.pure_value hw hp]
      simpa using hw.at_zero.ofReal
    · rw [proj_eq_zero hp]
      simpa [G_at_zero hp] using hw.at_zero.ofReal
  · intro _ _ hf hg; simpa using hf.add hg
  · intro _ hf; simpa using hf.neg
theorem On.initial_wx (h : On Legal P) : initial A (del wx Y P) = 0 := by
  change mergedValue A (proj (D Y X P)) = 0
  rw [h.proj_YX,map_zero]
theorem On.polylog_deriv (h : On Legal P) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (polylog P)
      (polylog (del wx Y P) t / t + polylog (del wy Y P) t / (t-1)) t := by
  unfold polylog
  simpa [div_eq_mul_inv,mul_comm] using (h.deriv ht).ofReal_comp
public inductive Expansion (A : Words ℂ Bool) (F : List Bool → ℝ → ℂ) (n : ℕ) :
    (ℝ → ℂ) → Prop
  | zero : Expansion A F n 0
  | term {c : ℂ} {m : ℕ} {w : List Bool}
      (hc : c ∈ evenSpace A m) (hw : w.getLast? = some true) (hn : m + w.length = n) :
      Expansion A F n (fun t => c * F w t)
  | add {f g} : Expansion A F n f → Expansion A F n g → Expansion A F n (f+g)
  | congr {f g} : Expansion A F n f → Set.EqOn f g (Set.Ioo 0 1) → Expansion A F n g
variable {F : List Bool → ℝ → ℂ}
namespace Expansion
variable {g : ℝ → ℂ}
theorem at_zero (h : Expansion A F n g) (hf : IsKZPath A F) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  induction h with
  | zero => exact tendsto_const_nhds
  | @term c m w _ hw => simpa using (hf.at_zero w hw).const_mul c
  | add _ _ i j => simpa [Pi.add_def] using i.add j
  | congr _ he i => exact i.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) he)
theorem reg (h : Expansion A F n g) (ha : IsKZ A) (hf : IsKZPath A F) :
    ∃ x ∈ evenSpace A n, RegAt g x := by
  induction h with
  | zero => exact ⟨0,zero_mem _,RegAt.of_tendsto tendsto_const_nhds⟩
  | @term c m w hc _ hn =>
    exact ⟨_,hn ▸ even_mul ha hc (coeff_mem rfl), (hf.regularize w).const_mul c⟩
  | add _ _ i j =>
    obtain ⟨_,hx,rx⟩ := i
    obtain ⟨_,hy,ry⟩ := j
    exact ⟨_,add_mem hx hy,rx.add ry⟩
  | congr _ he i =>
    obtain ⟨_,hx,rx⟩ := i
    exact ⟨_,hx,rx.congr he⟩
theorem integrate (h : Expansion A F n g) (hf : IsKZPath A F) (b : Bool) :
    ∃ f, Expansion A F (n+1) f ∧
      ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (g t / (t - if b then 1 else 0)) t := by
  induction h with
  | zero => exact ⟨0,.zero,fun _ _ => by simp⟩
  | @term c m w hc hw hn =>
    refine ⟨_, .term (w := b :: w) hc (by simp [List.getLast?_cons,hw])
      (by simp [← hn,Nat.add_assoc]), fun t ht => ?_⟩
    rw [mul_div_assoc]; exact (hf.deriv b w ht).const_mul c
  | add _ _ i j =>
    obtain ⟨_,hx,dx⟩ := i
    obtain ⟨_,hy,dy⟩ := j
    exact ⟨_,hx.add hy,fun t ht => by rw [Pi.add_apply,add_div]; exact (dx t ht).add (dy t ht)⟩
  | congr _ he i =>
    obtain ⟨_,hx,dx⟩ := i
    exact ⟨_,hx,fun t ht => by rw [← he ht]; exact dx t ht⟩
end Expansion
theorem On.del_len {p : Weight} (h : On (fun w => w.length = n+1) P) :
    On (fun w => w.length = n) (del p Y P) :=
  h.map (fun w hw => (on_del _ _ w).mono fun _ hc => Nat.succ.inj (hc.length.symm.trans hw))
theorem polylog_expansion (ha : IsKZ A) (hf : IsKZPath A F)
    (hl : On Legal P) (hs : On (fun w => w.length = n) P)
    (hk : P ∈ kernel Y) :
    Expansion A F n (fun t => polylog P t - initial A P) := by
  induction n generalizing P with
  | zero =>
    refine Expansion.zero.congr fun t _ => ?_
    simp only [Pi.zero_apply,eq_comm (a := (0:ℂ)),sub_eq_zero]
    unfold polylog initial
    refine hs.induct (motive := fun P => extend G P t = mergedValue A (proj P)) (by simp) ?_ ?_ ?_
    · intro w hw; obtain rfl := List.length_eq_zero_iff.mp hw
      rw [(show IsPure [] from fun _ => by simp).proj_eq]
      simp [ha.nil]
    · intro _ _ h g; simp [h,g]
    · intro _ h; simp [h]
  | succ n ih =>
    have hx := ih (hl.del_legal wx) hs.del_len (kernel_wx hk)
    have hy := ih (hl.del_legal wy) hs.del_len (kernel_wy hk)
    have hc : initial A (del wy Y P) ∈ evenSpace A n :=
      hs.del_len.initial_even (kernel_wy hk)
    obtain ⟨f,hf',df⟩ := hx.integrate hf false
    obtain ⟨g,hg,dg⟩ := hy.integrate hf true
    have he := (hf'.add hg).add (Expansion.term (w := [true]) hc rfl rfl)
    refine he.congr (eq_path (he.at_zero hf) ?_ ?_)
    · simpa using (hl.initial_tendsto ha).sub_const (initial A P)
    · intro t ht
      refine ⟨_, ?_, (hl.polylog_deriv t ht).sub_const _⟩
      have hder := ((df t ht).add (dg t ht)).add
        ((hf.deriv true [] ht).const_mul (initial A (del wy Y P)))
      have heq : (polylog (del wx Y P) t - initial A (del wx Y P)) / (↑t - if false = true then 1 else 0) +
          (polylog (del wy Y P) t - initial A (del wy Y P)) / (↑t - if true = true then 1 else 0) +
          initial A (del wy Y P) * (F [] t / (↑t - if true = true then 1 else 0)) =
          polylog (del wx Y P) t / ↑t + polylog (del wy Y P) t / (↑t - 1) := by
        rw [hl.initial_wx, hf.nil ht]
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one, ← mul_div_assoc]
        ring
      exact heq ▸ hder
theorem polylog_reg (ha : IsKZ A) (hl : On Legal P) (hs : On Safe P) :
    RegAt (polylog P) (mergedValue A P) := by
  unfold polylog
  refine (hl.and hs).induct (motive := fun P => RegAt (fun t => (extend G P t : ℂ)) (mergedValue A P)) ?_ ?_ ?_ ?_
  · apply RegAt.of_tendsto; simp
  · intro w hw; simpa using ha.reg_safe hw.1 hw.2
  · intro _ _ h g; simpa [Pi.add_def] using h.add g
  · intro _ h; simpa [Pi.neg_def] using h.neg
theorem confluence (ha : IsKZ A) (hl : On Legal P) (hsafe : On Safe P)
    (hs : On (fun w => w.length = n) P) (hk : P ∈ kernel Y) :
    mergedValue A P ∈ evenSpace A n := by
  obtain ⟨F,hf⟩ := ha.path
  obtain ⟨x,hx,rx⟩ := (polylog_expansion ha hf hl hs hk).reg ha hf
  have hr : RegAt (polylog P) (x + initial A P) := by
    simpa [Pi.add_def] using rx.add (RegAt.of_tendsto (tendsto_const_nhds (x := initial A P)))
  rw [(polylog_reg ha hl hsafe).unique hr]
  exact add_mem hx (hs.initial_even hk)
theorem code_reduction (ha : IsKZ A) {s : List ℕ} (hs : ∀ k ∈ s, 0 < k)
    (S : Submodule ℤ ℂ) (he : evenSpace A s.sum ≤ S)
    (hg : ∀ w, Good s.length s.sum (odds s) w → A (w.map merge) ∈ S) :
    A (code s) ∈ S := by
  obtain ⟨w,hw,hn,hl,hsafe,P,hP,hk⟩ := reduction hs
  have h := he (confluence ha
    ((On.single hl).sub (hP.mono fun _ g => g.legal))
    ((On.single hsafe).sub (hP.mono fun _ g => g.guard.safe))
    ((On.single hn).sub (hP.mono fun _ g => g.len)) hk)
  rw [map_sub,merged_word,hw] at h
  exact (S.sub_mem_iff_left (hP.merged_mem S hg)).mp h
end Confluence
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Lyndon ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
variable {u v w : List Bool}
@[simp] theorem digit_false : digit false = 3 := rfl
@[simp] theorem digit_true : digit true = 2 := rfl
theorem digit_ge (b : Bool) : 2 ≤ digit b := by cases b <;> simp
@[simp] theorem digits_nil : digits [] = [] := rfl
@[simp] theorem digits_cons (b : Bool) (w : List Bool) :
    digits (b :: w) = digit b :: digits w := rfl
@[simp] theorem digits_append (u v : List Bool) :
    digits (u ++ v) = digits u ++ digits v := List.map_append
@[simp] theorem digits_length (w : List Bool) : (digits w).length = w.length :=
  by simp [digits]
theorem admissible_digits (w : List Bool) : Admissible (digits w) := by
  have ge : ∀ n ∈ digits w, 2 ≤ n := by
    intro n h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact digit_ge _
  exact ⟨fun n hn => lt_of_lt_of_le (by decide) (ge n hn),
    fun n hn => ge n (List.mem_of_getLast? hn)⟩
@[simp] theorem weight_nil : weight [] = 0 := rfl
@[simp] theorem weight_cons (b : Bool) (w : List Bool) :
    weight (b :: w) = digit b + weight w := by simp [weight]
@[simp] theorem weight_append (u v : List Bool) : weight (u ++ v) = weight u + weight v := by
  simp [weight]
theorem weight_formula (w : List Bool) :
    weight w = 2 * w.length + w.count false := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [ih] <;> omega
theorem length_le_weight (w : List Bool) : w.length ≤ weight w := by
  rw [weight_formula]; omega
theorem weight_ge_two (h : w ≠ []) : 2 ≤ weight w := by
  have := List.length_pos_iff.mpr h
  rw [weight_formula]; omega
theorem not_prefix_of_wt (hw : weight u = weight v) (hne : u ≠ v) :
    ¬ u <+: v := by
  rintro ⟨s,rfl⟩
  have : s = [] := by
    by_contra hn
    rw [weight_append] at hw
    exact absurd (weight_ge_two hn) (by omega)
  subst s; simp at hne
theorem lt_after_prefix (u : List Bool) :
    u ++ v < u ++ w ↔ v < w := by
  induction u with
  | nil => simp
  | cons _ _ ih => simp [ih]
theorem lt_append_left_of_not_prefix (h : u < v) (hp : ¬ u <+: v) (w : List Bool) :
    u ++ w < v := by
  induction u generalizing v with
  | nil => simp at hp
  | cons a u ih =>
    cases v with
    | nil => exact (asymm (List.nil_lt_cons a u) h).elim
    | cons b v =>
      rw [List.cons_append, List.cons_lt_cons_iff]
      rcases List.cons_lt_cons_iff.mp h with h | ⟨rfl,h'⟩
      · left; exact h
      · right
        refine ⟨rfl, ih h' ?_⟩
        simpa using hp
theorem Lyndon.append_lt (hv : Lyndon v) (hu : u ≠ []) (h : u < v) :
    u ++ v < v := by
  by_cases hp : u <+: v
  · obtain ⟨s,rfl⟩ := hp
    have hs : s ≠ [] := by rintro rfl; simp at h
    rw [lt_after_prefix]
    refine hv.2 s hs ?_ (List.suffix_append _ _)
    simpa using hu
  exact lt_append_left_of_not_prefix h hp v
private theorem least_suffix (base : List Bool) (hb : base ≠ []) :
    ∃ v, v <:+ base ∧ Lyndon v ∧ ∀ u, u <:+ base → u ≠ [] → v ≤ u := by
  let S := base.tails.toFinset.erase []
  have mem (v) : v ∈ S ↔ v ≠ [] ∧ v <:+ base := by simp [S]
  let v := S.min' (by exact ⟨base, (mem _).mpr ⟨hb, List.suffix_refl _⟩⟩)
  have hv := (mem v).mp (Finset.min'_mem _ _)
  have least (u) (hs : u <:+ base) (hu : u ≠ []) : v ≤ u :=
    Finset.min'_le _ _ ((mem u).mpr ⟨hu, hs⟩)
  exact ⟨v, hv.2, ⟨hv.1, fun u hn hne hs =>
    lt_of_le_of_ne (least u (hs.trans hv.2) hn) hne.symm⟩, least⟩
theorem le_append (u v : List Bool) : u ≤ u ++ v := by
  cases v with
  | nil => simp
  | cons a v =>
    have := (lt_after_prefix u).mpr (List.nil_lt_cons a v)
    simpa using this.le
public abbrev Ly := {w : List Bool // Lyndon w}
private theorem exists_desc_aux (w : List Bool) (t : List Bool)
    (ht : ∀ v, v <:+ w → v ≠ [] → t ≤ v) :
    ∃ ws : List Ly, ws.Pairwise (· ≥ ·) ∧ (∀ x ∈ ws, t ≤ x.1) ∧
      ws.flatMap Subtype.val = w := by
  by_cases hw : w = []
  · exact ⟨[], by simp [hw]⟩
  obtain ⟨v, hsv, hv, least⟩ := least_suffix w hw
  have tv := ht v hsv hv.1
  obtain ⟨p,hp⟩ := hsv
  have hleast (u) (hs : u <:+ p) (hu : u ≠ []) : v ≤ u := by
    by_contra! hl
    exact not_lt_of_ge
      (least (u ++ v) (by rw [← hp]; obtain ⟨a,rfl⟩ := hs; exact ⟨a,(List.append_assoc ..).symm⟩)
        (List.append_ne_nil_of_right_ne_nil _ hv.1))
      (hv.append_lt hu hl)
  have dec : p.length < w.length := by
    rw [← hp]
    simpa using List.length_pos_iff.mpr hv.1
  obtain ⟨ws, hsorted, lower, rfl⟩ := exists_desc_aux p v hleast
  refine ⟨ws ++ [⟨v,hv⟩], ?_, ?_, by simpa using hp⟩
  · refine List.pairwise_append.mpr ⟨hsorted, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact lower a ha
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact tv.trans (lower x hx)
    obtain rfl := List.mem_singleton.mp hx
    exact tv
termination_by w.length
theorem exists_desc (w : List Bool) :
    ∃ ws : List Ly, ws.Pairwise (· ≥ ·) ∧ ws.flatMap Subtype.val = w := by
  obtain ⟨ws, hws, -, hflat⟩ := exists_desc_aux w [] (fun v _ _ => le_append [] v)
  exact ⟨ws, hws, hflat⟩
theorem Lyndon_singleton (b : Bool) : Lyndon [b] := by
  refine ⟨by simp, ?_⟩
  intro v hn hne hs
  exact False.elim (hne (hs.eq_of_length_le (List.length_pos_iff.mpr hn)))
theorem Lyndon.starts_three (hw : Lyndon w) (hn : w ≠ [true]) :
    ∃ u, w = false :: u := by
  rcases w with _ | ⟨(_|_),u⟩
  · exact (hw.1 rfl).elim
  · exact ⟨_,rfl⟩
  have hu : u ≠ [] := by rintro rfl; exact hn rfl
  obtain ⟨v,b,rfl⟩ : ∃ (v : List Bool) (b : Bool), u = v ++ [b] := by
    exact ⟨u.dropLast, u.getLast hu, (List.dropLast_append_getLast hu).symm⟩
  have h := hw.2 [b] (by simp) (by simp)
    (by exact ⟨true :: v,rfl⟩)
  rw [List.cons_lt_cons_iff] at h
  rcases h with h | ⟨_,h⟩
  · cases b <;> contradiction
  exact (not_lt_of_ge (le_append [] _) h).elim
theorem Lyndon.has_three (hw : Lyndon w) (hn : w ≠ [true]) :
    0 < w.count false := by
  obtain ⟨u,rfl⟩ := hw.starts_three hn
  simp
theorem Lyndon.split (hw : Lyndon w) (h : 2 ≤ w.count false) :
    ∃ u v, w = u ++ v ∧ Lyndon u ∧ Lyndon v ∧ u ≠ [true] ∧ v ≠ [true] ∧
      u ++ v < v ++ u := by
  obtain ⟨s,rfl⟩ := hw.starts_three (by rintro rfl; simp at h)
  have fm : false ∈ s := List.count_pos_iff.mp (by simpa using h)
  obtain ⟨v,hvs,hv,least⟩ := least_suffix s (List.ne_nil_of_mem fm)
  have nev : v ≠ false :: s := fun he => by
    have := hvs.length_le
    simp [he] at this
  have hlt := hw.2 v hv.1 nev (hvs.trans (List.suffix_cons ..))
  have vt : v ≠ [true] := by
    rintro rfl
    obtain ⟨p,t,e⟩ := List.append_of_mem fm
    exact not_lt_of_ge (least (false :: t) ⟨p,e.symm⟩ (by simp))
      (List.cons_lt_cons_iff.mpr (.inl (by decide)))
  obtain ⟨r,rfl⟩ := hvs
  let u := false :: r
  refine ⟨u,v,rfl,?_,hv,by simp [u],vt,hlt.trans_le (le_append v u)⟩
  refine ⟨by simp [u], ?_⟩
  intro b bn bne hbs
  by_contra! bu
  have bv : b < v := lt_of_le_of_lt (bu.trans (le_append u v)) hlt
  have hbs' : b <:+ r := by
    rcases hbs with ⟨(_ | ⟨a,p⟩),hbs⟩
    · exact (bne hbs).elim
    exact ⟨p,(List.cons.inj hbs).2⟩
  have sf : b ++ v <:+ r ++ v := by
    obtain ⟨p,e⟩ := hbs'
    rw [← e]
    exact ⟨p,(List.append_assoc ..).symm⟩
  exact not_lt_of_ge (least _ sf (List.append_ne_nil_of_right_ne_nil _ hv.1))
    (hv.append_lt bn bv)
public def singleThree (k : ℕ) : List Bool :=
  false :: List.replicate k true
theorem singleThree_succ (k : ℕ) :
    singleThree (k+1) = singleThree k ++ [true] := by
  rw [singleThree, List.replicate_succ']
  rfl
@[simp] theorem singleThree_count (k : ℕ) :
    (singleThree k).count false = 1 := by
  simp [singleThree, List.count_replicate]
@[simp] theorem singleThree_weight (k : ℕ) :
    weight (singleThree k) = 2 * k + 3 := by
  rw [weight_formula, singleThree_count, singleThree, List.length_cons, List.length_replicate]
  omega
theorem singleThree_injective : Function.Injective singleThree := by
  intro k l h
  simpa using congrArg weight h
theorem singleThree_lyndon (k : ℕ) : Lyndon (singleThree k) := by
  refine ⟨by simp [singleThree], ?_⟩
  rintro (_|⟨b,v⟩) hn hne h
  · exact (hn rfl).elim
  have sf : b :: v <:+ List.replicate k true := by
    rcases h with ⟨(_ | ⟨a,p⟩),he⟩
    · exact (hne he).elim
    exact ⟨p,(List.cons.inj he).2⟩
  have bt : b = true := (List.mem_replicate.mp (sf.subset (by simp : b ∈ b :: v))).2
  rw [bt, singleThree]
  exact List.cons_lt_cons_iff.mpr (.inl (by decide))
theorem Lyndon.cases (hw : Lyndon w) :
    w = [true] ∨ (∃ k, w = singleThree k) ∨ 2 ≤ w.count false := by
  by_cases he : w = [true]
  · left; exact he
  right
  obtain ⟨t,rfl⟩ := hw.starts_three he
  by_cases fm : false ∈ t
  · right; simpa using List.count_pos_iff.mpr fm
  left
  refine ⟨t.length, ?_⟩
  rw [singleThree, List.cons.injEq]
  refine ⟨rfl, List.eq_replicate_length.mpr ?_⟩
  rintro (_|_) h
  · exact (fm h).elim
  · rfl
public def twoLetter : Ly := ⟨[true], Lyndon_singleton true⟩
public def oneThree (k : ℕ) : Ly := ⟨singleThree k, singleThree_lyndon k⟩
public def Multi.ly (w : Multi) : Ly := ⟨w.1, w.2.1⟩
public def generatorLy : Option (ℕ ⊕ Multi) → Ly
  | none => twoLetter
  | some (.inl k) => oneThree k
  | some (.inr w) => w.ly
theorem weight_generatorLy (g : Option (ℕ ⊕ Multi)) :
    weight (generatorLy g).1 = generatorsWeight g := by
  rcases g with _ | (k | w)
  · rfl
  · exact singleThree_weight _
  · rfl
theorem oneThree_ne_two (k : ℕ) : oneThree k ≠ twoLetter := by
  simp [oneThree, singleThree, twoLetter]
theorem Multi.ne_two (w : Multi) : w.ly ≠ twoLetter := by
  intro h
  have ge : 2 ≤ w.ly.1.count false := w.2.2
  simp [h, twoLetter] at ge
theorem Multi.ne_oneThree (w : Multi) (k : ℕ) : w.ly ≠ oneThree k := by
  intro h
  have ge : 2 ≤ w.ly.1.count false := w.2.2
  simp [h, oneThree] at ge
theorem generatorLy_bijective : Function.Bijective generatorLy := by
  constructor
  · rintro (_ | (k | w)) (_ | (l | v)) h
    · rfl
    · exact (oneThree_ne_two l h.symm).elim
    · exact (v.ne_two h.symm).elim
    · exact (oneThree_ne_two k h).elim
    · have h' : singleThree k = singleThree l := congrArg Subtype.val h
      rw [singleThree_injective h']
    · exact (v.ne_oneThree k h.symm).elim
    · exact (w.ne_two h).elim
    · exact (w.ne_oneThree l h).elim
    · have h' : w.val = v.val := congrArg (fun l : Ly => l.val) h
      rw [Subtype.ext h']
  · rintro ⟨w,hw⟩
    rcases hw.cases with rfl | ⟨k,rfl⟩ | h
    · exact ⟨none, rfl⟩
    · exact ⟨some (.inl k), rfl⟩
    · exact ⟨some (.inr ⟨w,hw,h⟩), rfl⟩
public def lyEquiv : Option (ℕ ⊕ Multi) ≃ Ly :=
  Equiv.ofBijective generatorLy generatorLy_bijective
theorem length_eq_finite (α : Type*) [Finite α] (n : ℕ) :
    {l : List α | l.length = n}.Finite := by
  let := Fintype.ofFinite α
  rw [Set.finite_coe_iff.symm]
  exact (inferInstance : Finite (List.Vector α n))
theorem length_le_finite (α : Type*) [Finite α] (n : ℕ) :
    {l : List α | l.length ≤ n}.Finite :=
  ((Set.finite_le_nat n).biUnion (fun i _ => length_eq_finite α i)).subset
    (fun l h => Set.mem_iUnion₂_of_mem (i := l.length) (j := h) rfl)
theorem weight_le_finite (n : ℕ) : {w | weight w ≤ n}.Finite :=
  (length_le_finite Bool n).subset (fun w h => (length_le_weight w).trans h)
public abbrev HWords (n : ℕ) := {w : List Bool // weight w = n}
public instance (n : ℕ) : Finite (HWords n) :=
  Set.finite_coe_iff.mpr ((weight_le_finite n).subset
    (show {w | weight w = n} ⊆ _ from fun _ h => Eq.le h))
open PowerSeries in
theorem card_hwords (n : ℕ) :
    (Nat.card (HWords n) : ℚ) = coeff n ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹) := by
  let S (n : ℕ) := {w | weight w = n}
  rw [show Nat.card (HWords n) = (S n).ncard from Nat.card_coe_set_eq ..]
  let P := ((1 - X ^ 2 - X ^ 3 : PowerSeries ℚ)⁻¹)
  change _ = coeff n P
  induction n using Nat.strong_induction_on with
  | h n ih =>
  have hp : (1 - X^2 - X^3) * P = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  replace hp := congrArg (coeff n) hp
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_X_pow_mul',
      coeff_X_pow_mul', coeff_one] at hp
  by_cases hn : n = 0
  · subst n
    have : S 0 = {[]} := by
      ext w; cases w with
      | nil => simp [S]
      | cons a w =>
        have := weight_ge_two (by simp : a :: w ≠ [])
        simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact iff_of_false (by omega) (by simp)
    rw [this, Set.ncard_singleton]
    simpa using hp.symm
  rw [if_neg hn] at hp
  let T (b : Bool) := List.cons b '' {w | digit b + weight w = n}
  have tfin (b) : (T b).Finite :=
    (((weight_le_finite n).subset (show {w | digit b + weight w = n} ⊆ _ by
      simp only [Set.subset_def, Set.mem_ofPred_eq]
      omega))).image _
  have card (b) : ((T b).ncard : ℚ) =
      if digit b ≤ n then coeff (n - digit b) P else 0 := by
    rw [show (T b).ncard = {w | digit b + weight w = n}.ncard from
      Set.InjOn.ncard_image (fun _ _ _ _ h => (List.cons.inj h).2)]
    split
    · rw [show {w | digit b + weight w = n} = S (n - digit b) from
        Set.ext (by simp only [S,Set.mem_ofPred_eq]; omega)]
      exact ih _ (by have := digit_ge b; omega)
    rw [show {w | digit b + weight w = n} = ∅ from Set.ext (by intro; simp; omega)]
    simp
  have union : S n = T true ∪ T false := by
    ext w
    rcases w with (_ | ⟨(_|_),w⟩) <;> simp [T, S, Ne.symm hn]
  have disj : Disjoint (T true) (T false) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w,_,rfl⟩ ⟨w',_,h⟩
    cases h
  rw [union, Set.ncard_union_eq disj (tfin _) (tfin _), Nat.cast_add, card, card,
      digit_true, digit_false]
  linear_combination -hp
section count
variable {I : Type*} {n : ℕ}
public abbrev Exponents (d : I → ℕ) (n : ℕ) :=
  {a : I →₀ ℕ // Finsupp.weight d a = n}
private theorem liftWords
    (π : I → Ly) (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x)
    (ws : List Ly) (hn : weight (ws.flatMap Subtype.val) ≤ n) :
    ∃ is : List I, is.map π = ws := by
  induction ws with
  | nil => exact ⟨[], rfl⟩
  | cons w ws ih =>
    rw [List.flatMap_cons, weight_append] at hn
    obtain ⟨i, rfl⟩ := hsurj w (by omega)
    obtain ⟨is,rfl⟩ := ih (by omega)
    exact ⟨i :: is, rfl⟩
theorem count_lower (d : I → ℕ)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x) :
    Nonempty (HWords n ↪ Exponents d n) := by
  classical
  have decomp (w : HWords n) : ∃ is : List I,
      (is.map π).Pairwise (· ≥ ·) ∧ (is.map π).flatMap Subtype.val = w.1 := by
    obtain ⟨ws, sorted, e⟩ := exists_desc w.1
    obtain ⟨is,rfl⟩ := liftWords π hsurj ws (by rw [e, w.2])
    exact ⟨is, sorted, e⟩
  choose dec sorted flat using decomp
  have degree (is : List I) :
      Finsupp.weight d (Multiset.toFinsupp is) =
        weight ((is.map π).flatMap Subtype.val) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [show (↑(i :: is) : Multiset I) = {i} + (is : Multiset I) by rfl,
        map_add, map_add, ih, List.map_cons, List.flatMap_cons, weight_append, hw]
      simp [Finsupp.weight_single]
  refine ⟨⟨fun w => ⟨Multiset.toFinsupp (dec w), by rw [degree, flat, w.2]⟩, ?_⟩⟩
  intro u v h
  have e : (dec u : Multiset I) = ↑(dec v) :=
    Multiset.toFinsupp.injective (congrArg Subtype.val h)
  have perm := (Multiset.coe_eq_coe.mp e).map π
  have map_eq := perm.eq_of_pairwise' (sorted u) (sorted v)
  exact Subtype.ext (by rw [← flat u, ← flat v, map_eq])
end count
section hilbert
variable {I : Type*} {E : Type*} [Field E] [Algebra E ℂ]
public def monomial (g : I → ℂ) (a : I →₀ ℕ) : ℂ :=
  a.prod (fun i k => g i ^ k)
theorem monomials_independent {g : I → ℂ} (hai : AlgebraicIndependent E g) :
    LinearIndependent E (monomial g) := by
  rw [show monomial g =
      (MvPolynomial.aeval (R:=E) g).toLinearMap ∘ (MvPolynomial.basisMonomials I E)
    by funext a; simp [monomial, MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial]]
  exact (MvPolynomial.basisMonomials I E).linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr hai)
public def hoffSpan (E : Type*) [Field E] [Algebra E ℂ] (n : ℕ) :=
  Submodule.span E (Set.range (fun w : HWords n => hoffman w.val))
theorem mem_hoffSpan (w : List Bool) :
    hoffman w ∈ hoffSpan E (weight w) :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨w,rfl⟩,rfl⟩)
public structure HoffMul (E : Type*) [Field E] [Algebra E ℂ] : Prop where
  one : 1 ∈ hoffSpan E 0
  mul {m n : ℕ} {x y : ℂ} : x ∈ hoffSpan E m → y ∈ hoffSpan E n →
    x*y ∈ hoffSpan E (m+n)
variable {d : I → ℕ} {g : I → ℂ}
theorem HoffMul.monomial_mem (hm : HoffMul E)
    (hg : ∀ i, g i ∈ hoffSpan E (d i)) (a : I →₀ ℕ) :
    monomial g a ∈ hoffSpan E (Finsupp.weight d a) := by
  induction a using Finsupp.induction_linear with
  | zero => simpa [monomial] using hm.one
  | add x y hx hy =>
      rw [map_add, monomial, Finsupp.prod_add_index' (by simp) (by simp [pow_add])]
      exact hm.mul hx hy
  | single i n =>
      have he : g i ^ n ∈ hoffSpan E (n * d i) := by
        induction n with
        | zero => simpa using hm.one
        | succ n ih => simpa [pow_succ, Nat.succ_mul] using hm.mul ih (hg i)
      simpa [monomial, Finsupp.weight_single] using he
private theorem same_count {J : Type*} [Finite J] (x y : J → ℂ)
    (hle : Submodule.span E (Set.range x) ≤ Submodule.span E (Set.range y))
    (hli : LinearIndependent E x) :
    LinearIndependent E y ∧ Submodule.span E (Set.range x) = Submodule.span E (Set.range y) := by
  let := Fintype.ofFinite J
  let := Module.Finite.span_of_finite E (Set.finite_range y)
  have hj := linearIndependent_iff_card_eq_finrank_span.mp hli
  have hy : LinearIndependent E y := linearIndependent_iff_card_le_finrank_span.mpr
    (hj.trans_le (Submodule.finrank_mono hle))
  have hy' := linearIndependent_iff_card_eq_finrank_span.mp hy
  exact ⟨hy, Submodule.eq_of_le_of_finrank_le hle (hy'.symm.trans hj).le⟩
theorem span_monomials (hm : HoffMul E) (n : ℕ)
    (hg : ∀ i, g i ∈ hoffSpan E (d i))
    (hai : AlgebraicIndependent E g)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : ∀ x : Ly, weight x.1 ≤ n → ∃ i, π i = x) :
    hoffSpan E n = Submodule.span E
      (Set.range (fun a : Exponents d n => monomial g a.1)) := by
  obtain ⟨e⟩ := count_lower d π hw hsurj
  have mem (a : Exponents d n) : monomial g a.1 ∈ hoffSpan E n := by
    simpa only [a.2] using hm.monomial_mem hg a.1
  apply le_antisymm
  · have h := same_count (E := E)
      (fun w : HWords n => monomial g (e w).1)
      (fun w => hoffman w.1)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun w => mem (e w))))
      ((monomials_independent hai).comp _ (Subtype.val_injective.comp e.injective))
    rw [hoffSpan, ← h.2]
    exact Submodule.span_mono (Set.range_subset_iff.mpr (fun w => ⟨e w,rfl⟩))
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr mem)
theorem hoffman_independent (hm : HoffMul E)
    (hg : ∀ i, g i ∈ hoffSpan E (d i))
    (hai : AlgebraicIndependent E g)
    (π : I → Ly) (hw : ∀ i, weight (π i).1 = d i)
    (hsurj : Function.Surjective π) :
    LinearIndependent E hoffman := by
  let e (m) := Classical.choice (count_lower (n:=m) d π hw (fun x _ => hsurj x))
  let k (w) := (e (weight w) ⟨w, rfl⟩).1
  have kw (w) : Finsupp.weight d (k w) = weight w := (e _ ⟨w,rfl⟩).2
  have ke (w) (n) (h : weight w = n) : k w = (e n ⟨w,h⟩).1 := by subst n; rfl
  have kinj : Function.Injective k := by
    intro u v h
    have huv : weight u = weight v := by rw [← kw u, ← kw v, h]
    rw [ke u _ huv, ke v _ rfl] at h
    have : (⟨u,huv⟩ : HWords _) = ⟨v,rfl⟩ :=
      (e _).injective (Subtype.ext h)
    exact congrArg Subtype.val this
  let S (n) := {w | weight w ≤ n}
  have hs : Monotone S := fun _ _ h _ hx => le_trans hx h
  rw [← linearIndepOn_univ_iff, show Set.univ = ⋃ n, S n by
    ext; simp [S]; exact ⟨_,le_rfl⟩]
  apply linearIndepOn_iUnion_of_directed hs.directed_le
  intro n
  let : Finite (S n) := Set.finite_coe_iff.mpr (weight_le_finite n)
  have mem (w : S n) : monomial g (k w.1) ∈
      Submodule.span E (Set.range (fun v : S n => hoffman v.1)) := by
    have := hm.monomial_mem hg (k w.1)
    rw [kw] at this
    refine Submodule.span_mono (Set.range_subset_iff.mpr ?_) this
    intro v
    exact ⟨⟨v.1, v.2.trans_le w.2⟩, rfl⟩
  exact (same_count _ _
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr mem))
    ((monomials_independent hai).comp _ (kinj.comp Subtype.val_injective))).1
theorem prod_span_mem {S T : Set ℂ} {U : Submodule E ℂ}
    (h : ∀ x ∈ S, ∀ y ∈ T, x*y ∈ U)
    {x y : ℂ} (hx : x ∈ Submodule.span E S) (hy : y ∈ Submodule.span E T) :
    x*y ∈ U := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem => exact h _ ‹_› _ ‹_›
  | zero_left | zero_right => simp
  | add_left => rw [add_mul]; exact U.add_mem ‹_› ‹_›
  | add_right => rw [mul_add]; exact U.add_mem ‹_› ‹_›
  | smul_left => rw [smul_mul_assoc]; exact U.smul_mem _ ‹_›
  | smul_right => rw [mul_smul_comm]; exact U.smul_mem _ ‹_›
theorem hoffman_mem_alg (w : List Bool) : hoffman w ∈ mzvAlgebra E :=
  Algebra.subset_adjoin (show hoffman w ∈
    {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z} from
    ⟨digits w, admissible_digits _, rfl⟩)
theorem mzv_mem_space (s : List ℕ) (hs : Admissible s) :
    (mzv s : ℂ) ∈ mzvSpace E s.sum :=
  Submodule.subset_span (by exact ⟨s,hs,rfl,rfl⟩)
public structure HoffSpans (E : Type*) [Field E] [Algebra E ℂ] : Prop extends HoffMul E where
  space (n : ℕ) : mzvSpace E n = hoffSpan E n
  gen (i) : generators i ∈ hoffSpan E (generatorsWeight i)
theorem HoffSpans.algebra (hs : HoffSpans E) :
    (mzvAlgebra E).toSubmodule = Submodule.span E (Set.range hoffman) := by
  let B := Submodule.span E (Set.range hoffman)
  have sub (n : ℕ) : hoffSpan E n ≤ B :=
    Submodule.span_mono (Set.range_subset_iff.mpr (fun _ => Set.mem_range_self _))
  apply le_antisymm
  · intro z hz
    change z ∈ Algebra.adjoin E _ at hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨s,had,rfl⟩ := hz
      exact sub s.sum ((hs.space _).le (mzv_mem_space _ had))
    | algebraMap c =>
      simpa [Algebra.smul_def] using B.smul_mem c (sub 0 hs.one)
    | add _ _ _ _ h k => exact B.add_mem h k
    | mul _ _ _ _ h k =>
      apply prod_span_mem _ h k
      rintro _ ⟨w,rfl⟩ _ ⟨v,rfl⟩
      exact sub _ (hs.mul (mem_hoffSpan w) (mem_hoffSpan v))
  · refine Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_)
    intro w
    exact hoffman_mem_alg w
theorem HoffSpans.basis (hs : HoffSpans E) (hai : AlgebraicIndependent E generators) :
    HoffmanBasisOver E := by
  have li := hoffman_independent hs.toHoffMul hs.gen hai generatorLy weight_generatorLy
    generatorLy_bijective.surjective
  refine ⟨li, hs.algebra, fun n => ?_⟩
  rw [hs.space]
  constructor
  · unfold hoffSpan
    congr 1
    ext z
    constructor
    · rintro ⟨⟨w,h⟩, rfl⟩
      exact ⟨w,h,rfl⟩
    rintro ⟨w,h,rfl⟩
    exact ⟨⟨w,h⟩,rfl⟩
  · let := Fintype.ofFinite (HWords n)
    have lin : LinearIndependent E (fun w : HWords n => hoffman w.1) :=
      li.comp _ Subtype.val_injective
    have dim : Module.finrank E (hoffSpan E n) = Fintype.card (HWords n) :=
      (linearIndependent_iff_card_eq_finrank_span.mp lin).symm
    rw [dim, ← Nat.card_eq_fintype_card]
    exact card_hwords n
theorem HoffSpans.free (hs : HoffSpans E) (hai : AlgebraicIndependent E generators) :
    FreeGeneratorsOver E := by
  have sp (n) := span_monomials hs.toHoffMul n hs.gen hai generatorLy weight_generatorLy
    (fun x _ => generatorLy_bijective.surjective x)
  refine ⟨hai, ?_, fun n => ?_⟩
  · apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨s,had,rfl⟩
      let B := Algebra.adjoin E (Set.range generators)
      have sub : mzvSpace E s.sum ≤ B.toSubmodule := by
        rw [hs.space, sp]
        refine Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_)
        intro a
        exact B.prod_mem (fun i _ => B.pow_mem (Algebra.subset_adjoin (Set.mem_range_self _)) _)
      exact sub (mzv_mem_space s had)
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      intro i
      have sub : hoffSpan E (generatorsWeight i) ≤ (mzvAlgebra E).toSubmodule :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr (fun w => hoffman_mem_alg w.1))
      exact sub (hs.gen i)
  · rw [hs.space, sp]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨a,h⟩,rfl⟩
      refine ⟨a, ?_, rfl⟩
      simpa [Finsupp.weight_apply, mul_comm] using h
    · rintro ⟨a,h,rfl⟩
      refine ⟨⟨a,?_⟩,rfl⟩
      simpa [Finsupp.weight_apply, mul_comm] using h
end hilbert
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Spanning ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open OAI.NumberTheory.Transcendence.Curves
variable {A : Words ℂ Bool}
theorem IsKZ.replicate (h : IsKZ A) (b : Bool) {k : ℕ} (hk : k ≠ 0) :
    A (List.replicate k b) = 0 := by
  have hf := h.factorial_mul_replicate b k
  rw [h.letter, zero_pow hk] at hf
  exact (mul_eq_zero.mp hf).resolve_left (by exact_mod_cast k.factorial_ne_zero)
theorem sign_mem {R : Type*} [CommRing R] [Algebra R ℂ]
    {S : Submodule R ℂ} {z : ℂ} (n : ℕ) :
    (-1)^n * z ∈ S ↔ z ∈ S := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih
namespace Gap
variable {α : Type*} {a b : α} {u v : List α}
@[simp] theorem cons_iff :
    Gap a (b :: v) ↔ Gap a v ∧ (b = a → v.head? ≠ some a) := by
  rw [Gap,List.isChain_cons]
  simp only [Option.mem_def]
  grind
theorem append_iff :
    Gap a (u ++ v) ↔ Gap a u ∧ Gap a v ∧ (u.getLast? = some a → v.head? ≠ some a) := by
  unfold Gap
  rw [List.isChain_append]
  simp only [Option.mem_def]
  grind
theorem left (h : Gap a (u ++ v)) : Gap a u := (append_iff.mp h).1
theorem right (h : Gap a (u ++ v)) : Gap a v := (append_iff.mp h).2.1
@[simp] theorem singleton : Gap a [b] := List.isChain_singleton _
@[simp] theorem reverse_iff : Gap a v.reverse ↔ Gap a v := by
  unfold Gap
  rw [List.isChain_reverse]
  exact ⟨List.IsChain.imp (fun _ _ h x y => h y x), List.IsChain.imp (fun _ _ h x y => h y x)⟩
theorem map_iff {β : Type*} {c : β} {f : α → β} (hf : ∀ x, f x = c ↔ x = a) :
    Gap c (v.map f) ↔ Gap a v := by
  simp [Gap,List.isChain_map,hf]
end Gap
variable {w v : List Bool}
public def Spaced (w : List Bool) : Prop := Gap true (true :: w)
@[simp] theorem spaced_nil : Spaced [] := Gap.singleton
theorem spaced_block (k : ℕ) (w : List Bool) :
    Spaced (List.replicate k false ++ true :: w) ↔ k ≠ 0 ∧ Spaced w := by
  have gap (k : ℕ) : Gap true (List.replicate k false ++ true :: w) ↔ Spaced w := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.cons_append,Gap.cons_iff,ih]; simp
  rw [Spaced,Gap.cons_iff,gap]
  cases k <;> simp [List.replicate_succ]
theorem spaced_code (s : List ℕ) :
    Spaced (code s) ↔ ∀ k ∈ s, 2 ≤ k := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih =>
    rw [code_append,code_singleton,List.append_assoc,List.singleton_append,spaced_block,ih]
    rw [show k - 1 ≠ 0 ↔ 2 ≤ k by omega]
    simp [and_comm, or_imp, forall_and]
public def EndGap (w : List Bool) : Prop := Gap false (w ++ [false])
@[simp] theorem endGap_true : EndGap (true :: w) ↔ EndGap w := by
  simp [EndGap]
theorem EndGap.dual_spaced (h : EndGap w) : Spaced (dual w) := by
  change Gap false _ at h
  replace h := (Gap.map_iff (f := Bool.not) (c := true) (by simp)).mpr
    (Gap.reverse_iff.mpr h)
  simpa [Spaced,dual] using h
@[simp] theorem dual_length (w : List Bool) : (dual w).length = w.length := by simp [dual]
theorem dual_end (h : w.head? ≠ some true) : (dual w).getLast? ≠ some false := by
  simpa [dual,Option.map_eq_some_iff]
theorem count_target {α : Type*} [DecidableEq α] (w : List α)
    {a : α} {f : α → Bool} {b : Bool} (hf : ∀ x, f x = b ↔ x = a) :
    (w.map f).count b = w.count a := by
  induction w <;> simp [List.count_cons, *]
@[simp] theorem dual_depth (w : List Bool) : (dual w).count true = w.count false := by
  rw [dual,count_target _ (a := false) (by simp),List.count_reverse]
private theorem run (b : Bool) (w : List Bool) :
    ∃ k v, w = List.replicate k b ++ v ∧ v.head? ≠ some b := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons a w ih =>
    by_cases h : a = b
    · subst a
      obtain ⟨k,v,rfl,hv⟩ := ih
      exact ⟨k+1,v,rfl,hv⟩
    · exact ⟨0,_,rfl,by simpa⟩
theorem exists_code (h : w.getLast? ≠ some false) :
    ∃ s, (∀ k ∈ s, 0 < k) ∧ code s = w := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    obtain ⟨k,v,rfl,hv⟩ := run false w
    cases v with
    | nil =>
      cases k with
      | zero => exact ⟨[],by simp,rfl⟩
      | succ k => simp [List.replicate_succ'] at h
    | cons b v =>
      simp at hv
      subst b
      have lt : v.length < (List.replicate k false ++ true :: v).length := by simp; omega
      obtain ⟨s,hs,rfl⟩ := ih v lt (fun e => h (by simp [List.getLast?_cons,e]))
      exact ⟨s ++ [k+1],by simpa [or_imp,forall_and],by simp [code_append,code_singleton]⟩
theorem EndGap.insert_true {p : List Bool} (h : EndGap (p ++ v)) :
    EndGap (p ++ true :: v) := by
  rw [EndGap,List.append_assoc,Gap.append_iff] at h ⊢
  exact ⟨h.1, by simpa using h.2.1, by simp⟩
private theorem endGap_shuffle {v w p : List Bool} {k : ℕ}
    (hw : w ∈ shuffles (List.replicate k true) v) (h : EndGap (p ++ v)) :
    EndGap (p ++ w) := by
  induction k generalizing v w p with
  | zero => simp at hw; rwa [hw]
  | succ k ih =>
    rw [List.replicate_succ] at hw
    induction v generalizing w p with
    | nil =>
      simp at hw; subst w
      exact (ih (by simp) h).insert_true
    | cons a v ih' =>
      rw [shuffles_cons_cons] at hw
      rcases List.mem_append.mp hw with h'|h'
      · obtain ⟨_,hz,rfl⟩ := List.mem_map.mp h'
        exact (ih hz h).insert_true
      · obtain ⟨_,hz,rfl⟩ := List.mem_map.mp h'
        simpa using ih' (p := p ++ [a]) hz (by simpa)
theorem endGap_prepend (k : ℕ) : EndGap (List.replicate k true ++ w) ↔ EndGap w := by
  induction k <;> simp [List.replicate_succ, *]
theorem regularize (ha : IsKZ A) (S : Submodule ℤ ℂ) (w : List Bool)
    (hs : ∀ v : List Bool, v.head? ≠ some true →
      v.length = w.length → v.count false = w.count false →
      (EndGap w → EndGap v) → A v ∈ S) :
    A w ∈ S := by
  let r := fun k => List.replicate k true
  let P (v : List Bool) :=
    v.length = w.length ∧ v.count false = w.count false ∧ (EndGap w → EndGap v)
  suffices ∀ (k : ℕ) (v : List Bool), v.head? ≠ some true → P (r k ++ v) → A (r k ++ v) ∈ S by
    obtain ⟨k,v,e,hv⟩ := run true w
    rw [e]; exact this k v hv (by rw [← e]; exact ⟨rfl,rfl,id⟩)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hv hp
    by_cases hk : k = 0
    · subst k; exact hs v hv hp.1 hp.2.1 hp.2.2
    cases v with
    | nil => simp [r, ha.replicate true hk]
    | cons a v =>
      have aux (i : ℕ) (hi : i ≤ k) :
          shuffleSum (fun t => A (r i ++ t)) (r (k-i)) (a :: v) ∈ S := by
        induction i with
        | zero =>
          simp [r,ha.shuffle,ha.replicate true hk]
        | succ i hi' =>
          have hh := hi' (by omega)
          have hside : shuffleSum (fun t => A (r i ++ a :: t)) (r (k-i)) v ∈ S := by
            apply shuffleSum_mem
            intro t ht
            refine ih i hi (a :: t) hv ?_
            have hl := length_of_mem_shuffles ht
            have hc := (perm_of_mem_shuffles ht).count_eq false
            simp [P,r,List.count_cons,List.count_replicate,endGap_prepend] at hl hc hp ⊢
            exact ⟨by omega, by omega, fun h => endGap_shuffle (p := [a]) ht (hp.2.2 h)⟩
          have er : r (k-i) = true :: r (k-(i+1)) := by
            rw [show k-i=k-(i+1)+1 by omega]; rfl
          rw [er,shuffleSum_cons_cons] at hh
          rw [er] at hside
          rw [show r (i+1) = r i ++ [true] from List.replicate_succ']
          simp only [List.append_assoc,List.singleton_append]
          exact (S.add_mem_iff_left hside).mp hh
      simpa [r] using aux k le_rfl
theorem mem_of_codes (ha : IsKZ A) (S : Submodule ℤ ℂ) (w : List Bool)
    (hs : ∀ s : List ℕ, (∀ k ∈ s, 0 < k) →
      s.sum = w.length → s.length = w.count false →
      (EndGap w → ∀ k ∈ s, 2 ≤ k) → A (code s) ∈ S) :
    A w ∈ S := by
  refine regularize ha S w fun v hv hl hc hg => ?_
  obtain ⟨s,pos,e⟩ := exists_code (dual_end hv)
  rw [ha.duality,sign_mem,← e]
  apply hs s pos
  · rw [← code_length pos,e,dual_length,hl]
  · rw [← code_count_true,e,dual_depth,hc]
  · intro hw; rw [← spaced_code,e]; exact (hg hw).dual_spaced
public def symbol (w : List Bool) := code (digits w)
@[simp] theorem symbol_nil : symbol [] = [] := rfl
@[simp] theorem symbol_length (w : List Bool) : (symbol w).length = weight w :=
  code_length (admissible_digits w).1
theorem symbol_append (w v : List Bool) : symbol (w ++ v) = symbol v ++ symbol w := by
  simp [symbol,code_append]
theorem symbol_spaced (w : List Bool) : Spaced (symbol w) := by
  rw [symbol,spaced_code]
  intro k hk
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hk
  exact digit_ge b
theorem symbol_end (w : List Bool) : (symbol w).getLast? ≠ some false := code_end _
theorem IsKZ.symbol_value (ha : IsKZ A) (w : List Bool) :
    A (symbol w) = (-1)^w.length * hoffman w := by
  simpa [symbol,hoffman] using ha.mzv (admissible_digits w)
open Confluence
private theorem excess_test {s : List ℕ} (hs : ∀ k ∈ s, 2 ≤ k) :
    2 * s.length + odds s ≤ s.sum ∧
    (s.sum = 2 * s.length + odds s → ∃ w, digits w = s) := by
  induction s with
  | nil => exact ⟨le_rfl,fun _ => ⟨[],rfl⟩⟩
  | cons k s ih =>
    simp at hs
    obtain ⟨hb,he⟩ := ih hs.2
    rw [List.length_cons,List.sum_cons,odds_cons]
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨w,rfl⟩ := he (by omega)
    rcases show k = 2 ∨ k = 3 by omega with rfl|rfl
    · exact ⟨true :: w,rfl⟩
    · exact ⟨false :: w,rfl⟩
private theorem good_gap {w : W} {i n k : ℕ} (h : Good i n k w) :
    EndGap (w.map merge) := by
  rw [EndGap,Gap.append_iff,Gap.map_iff merge_false]
  exact ⟨h.gap,Gap.singleton,fun e => (endOK_merge.mpr h.legal.ok e).elim⟩
theorem span_mod_two (ha : IsKZ A) (n : ℕ) (S : Submodule ℤ ℂ)
    (he : evenSpace A n ≤ S)
    (hsym : ∀ w, weight w = n → A (symbol w) ∈ S) :
    coeffSpace ℤ A n ≤ S := by
  suffices ∀ s : List ℕ, (∀ k ∈ s, 0 < k) → s.sum = n → A (code s) ∈ S by
    rw [coeffSpace,Submodule.span_le]
    rintro _ ⟨w,hw,rfl⟩
    exact mem_of_codes ha S w fun s hs hn _ _ => this s hs (hn.trans hw)
  intro s
  induction s using (measure odds).wf.induction with
  | h s ih =>
    rintro hs rfl
    refine code_reduction ha hs S he fun w hw =>
      mem_of_codes ha S _ fun t ht htn htl hg => ?_
    rw [List.length_map,hw.len] at htn
    rw [count_target w merge_false] at htl
    by_cases lt : odds t < odds s
    · exact ih t lt ht htn
    have hx := hw.excess
    obtain ⟨hb,heq⟩ := excess_test (hg (good_gap hw))
    obtain ⟨v,rfl⟩ := heq (by omega)
    exact hsym v htn
variable (E : Type*) [Field E] [Algebra E ℂ]
theorem IsKZ.hoffman_mem (ha : IsKZ A) (w : List Bool) :
    hoffman w ∈ coeffSpace E A (weight w) := by
  rw [← sign_mem w.length, ← ha.symbol_value]
  exact coeff_mem (symbol_length _)
open scoped Pointwise in
theorem IsKZ.spanning (ha : IsKZ A) (n : ℕ) :
    coeffSpace E A n = hoffSpan E n := by
  apply le_antisymm
  · have fg : (coeffSpace ℤ A n).FG := Submodule.fg_span ((length_eq_finite Bool n).image _)
    let S := (hoffSpan E n).restrictScalars ℤ
    have h : coeffSpace ℤ A n ≤ S ⊔ evenSpace A n := by
      refine span_mod_two ha n _ le_sup_right (fun w hw => ?_)
      apply Submodule.mem_sup_left
      change A (symbol w) ∈ hoffSpan E n
      rw [ha.symbol_value,sign_mem,←hw]
      exact mem_hoffSpan _
    obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg le_rfl h
    have hr0 : (r:E) ≠ 0 := by
      rw [Ideal.mem_span_singleton] at hr
      intro e
      apply_fun algebraMap E ℂ at e
      simp at e
      omega
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    apply ((hoffSpan E n).smul_mem_iff hr0).mp
    rw [Int.cast_smul_eq_zsmul]
    exact hr' ((Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨_,coeff_mem hw,rfl⟩)
  · rw [hoffSpan,Submodule.span_le]
    rintro _ ⟨⟨w,rfl⟩,rfl⟩
    exact ha.hoffman_mem E w
theorem IsKZ.space (ha : IsKZ A) (n : ℕ) :
    mzvSpace E n = hoffSpan E n := by
  apply le_antisymm
  · rw [mzvSpace, ← ha.spanning E, Submodule.span_le]
    rintro _ ⟨s,hs,rfl,rfl⟩
    exact (sign_mem s.length).mp (by
      rw [← ha.mzv hs]
      exact coeff_mem (code_length hs.1))
  · rw [hoffSpan, Submodule.span_le]
    rintro _ ⟨⟨w,rfl⟩,rfl⟩
    exact mzv_mem_space _ (admissible_digits w)
public def degLy (l : Ly) : ℕ := weight l.1
theorem degLy_ge (l : Ly) : 2 ≤ degLy l := weight_ge_two l.2.1
public def Several (l : Ly) : Prop := 2 ≤ l.1.count false
open scoped Classical in
public def modified (l : Ly) : List Bool :=
  if Several l then symbol l.1 else code [degLy l]
theorem modified_single {l : Ly} (h : ¬Several l) : modified l = code [degLy l] := if_neg h
theorem modified_several {l : Ly} (h : Several l) : modified l = symbol l.1 := if_pos h
theorem modified_length (l : Ly) : (modified l).length = degLy l := by
  have := degLy_ge l
  unfold modified
  split
  · exact symbol_length _
  · simp [code_singleton]; omega
@[simp] theorem degLy_two : degLy twoLetter = 2 := rfl
@[simp] theorem not_several_two : ¬Several twoLetter := by simp [Several,twoLetter]
theorem modified_two : modified twoLetter = [false,true] := by
  rw [modified_single not_several_two]; rfl
@[simp] theorem degLy_oneThree (k : ℕ) : degLy (oneThree k) = 2*k+3 := singleThree_weight k
@[simp] theorem not_several_oneThree (k : ℕ) : ¬Several (oneThree k) := by
  simp [Several,oneThree]
theorem IsKZ.zeta_single (ha : IsKZ A) {k : ℕ} (hk : 2 ≤ k) :
    A (code [k]) = -riemannZeta k := by
  rw [ha.mzv (admissible_singleton.mpr hk), mzv_singleton hk]; simp
theorem IsKZ.digit_two (ha : IsKZ A) :
    A [false,true] = -((Real.pi : ℂ)^2 / 6) := by
  change A (code [2]) = _
  rw [ha.zeta_single le_rfl,Nat.cast_ofNat,riemannZeta_two]
theorem IsKZ.generator_eq (ha : IsKZ A) (i : Option (ℕ ⊕ Multi)) :
    ∃ c : ℤ, c ≠ 0 ∧ generators i = c • A (modified (generatorLy i)) := by
  match i with
  | none =>
    refine ⟨-6,by decide,?_⟩
    rw [generators,generatorLy,modified_two,ha.digit_two,zsmul_eq_mul]
    push_cast; ring
  | some (.inl k) =>
    refine ⟨-1,by decide,?_⟩
    rw [generators,genS,generatorLy,modified_single (not_several_oneThree k),
      ha.zeta_single (degLy_ge _),degLy_oneThree]
    push_cast
    simp
  | some (.inr w) =>
    have hs : Several w.ly := w.2.2
    refine ⟨(-1)^w.1.length, by simp, ?_⟩
    rw [generators,genS,generatorLy,modified_several hs,ha.symbol_value,
      zsmul_eq_mul,Multi.ly]
    push_cast
    rw [← mul_assoc,← mul_pow]; simp
theorem IsKZ.hoffSpans (ha : IsKZ A) : HoffSpans E where
  one := by rw [← ha.spanning E]; exact ha.one_mem
  mul := by
    intros
    rw [← ha.spanning E] at *
    exact ha.mul_mem ‹_› ‹_›
  space := ha.space E
  gen i := by
    obtain ⟨_,_,he⟩ := ha.generator_eq i
    rw [he, ← ha.spanning E]
    exact Submodule.smul_of_tower_mem _ _
      (coeff_mem ((modified_length _).trans (weight_generatorLy _)))
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Words ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
variable {α β γ R S : Type*} {b c : Bound}
namespace Series
section Relabel
variable [CommSemiring R] (i : β → α)
private theorem relabel_apply_aux (f : Series R α b) (l : List β) :
    (of (fun w => f (w.map i)) : Series R β b) l = f (l.map i) := by
  by_cases h : b.Allows l.length
  · rw [of_apply _ h]
  · rw [apply_long _ h, apply_long _ (by simpa)]
public def relabel : Series R α b →ₐ[R] Series R β b where
  toFun f := of (fun w => f (w.map i))
  map_one' := by apply Series.ext; intro l h; simp [one_apply, h]
  map_zero' := by apply Series.ext; intro l h; simp [h]
  map_add' := by intros; apply Series.ext; intro l h; simp [h]
  map_mul' f g := by
    refine ext fun l hl => ?_
    rw [of_apply _ hl, mul_apply _ _ hl, mul_apply _ _ (by simpa)]
    simp only [sum_splits, List.length_map, relabel_apply_aux, List.map_take, List.map_drop]
  commutes' := by intro; apply Series.ext; intro l h; simp [h]
@[simp] theorem relabel_apply (f : Series R α b) (l : List β) :
    relabel i f l = f (l.map i) :=
  relabel_apply_aux ..
@[simp] theorem aug_relabel (f : Series R α b) :
    aug (relabel i f) = aug f :=
  relabel_apply _ _ []
@[simp] theorem relabel_id (f : Series R α b) :
    relabel id f = f := ext fun _ _ => by simp
theorem relabel_relabel (j : γ → β) (f : Series R α b) :
    relabel j (relabel i f) = relabel (i ∘ j) f :=
  ext fun _ _ => by simp
@[simp] theorem trunc_relabel (h : c ≤ b) (f : Series R α b) :
    trunc h (relabel i f) = relabel i (trunc h f) :=
  ext fun _ hl => by simp [hl]
@[simp] theorem map_relabel [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (relabel i f) = relabel i (map φ f) :=
  ext fun _ _ => by simp
@[simp] theorem relabel_const (r : R) :
    relabel i (const r) = (const r : Series R β b) :=
  ext fun _ _ => by simp [const_apply]
end Relabel
section
variable [CommRing R] (i : β → α) (f : Series R α b)
@[simp] theorem relabel_antipode :
    relabel i (antipode f) = antipode (relabel i f) :=
  ext fun _ _ => by simp
@[simp] theorem relabel_pos :
    relabel i (pos f) = pos (relabel i f) := by simp [pos_eq]
@[simp] theorem relabel_univariate (a : ℕ → R) :
    relabel i (univariate a f) = univariate a (relabel i f) := by
  refine ext fun l hl => ?_
  rw [relabel_apply, univariate_apply, univariate_apply, ← relabel_apply]
  simp
@[simp] theorem relabel_exp [Algebra ℚ R] :
    relabel i (exp f) = exp (relabel i f) :=
  relabel_univariate ..
@[simp] theorem relabel_log [Algebra ℚ R] :
    relabel i (log f) = log (relabel i f) :=
  relabel_univariate ..
end
section
variable [CommSemiring R]
public def letters (a : α → R) : Series R α b :=
  of fun
  | [j] => a j
  | _ => 0
variable (a : α → R)
@[simp] theorem letters_nil :
    (letters a : Series R α b) [] = 0 := by simp [letters]
@[simp] theorem aug_letters :
    aug (letters a : Series R α b) = 0 := letters_nil a
@[simp] theorem letters_singleton (j : α) (h : b.Allows 1) :
    (letters a : Series R α b) [j] = a j :=
  of_apply _ h
theorem letters_eq_zero {l : List α} (hl : l.length ≠ 1) :
    (letters a : Series R α b) l = 0 := by
  by_cases h : b.Allows l.length
  · rw [letters, of_apply _ h]
    split
    · exact (hl rfl).elim
    · rfl
  · exact apply_long _ h
@[simp] theorem letters_cons_cons (i j : α) (l : List α) :
    (letters a : Series R α b) (i :: j :: l) = 0 :=
  letters_eq_zero a (by simp)
@[simp] theorem relabel_letters (i : β → α) :
    relabel i (letters a) = (letters (a ∘ i) : Series R β b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all
@[simp] theorem trunc_letters (h : c ≤ b) :
    trunc h (letters a) = (letters a : Series R α c) := trunc_of ..
@[simp] theorem map_letters [CommSemiring S] (φ : R →+* S) :
    map φ (letters a) = (letters (φ ∘ a) : Series S α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all
theorem letters_mul (f : Series R α b) (j : α) (l : List α)
    (hl : b.Allows (l.length+1)) :
    (letters a * f : Series R α b) (j :: l) = a j * f l := by
  have : b.Allows 1 := hl.mono (by omega)
  rw [mul_apply _ _ hl, sum_splits_cons]
  dsimp
  cases l with
  | nil => simp [this]
  | cons => rw [sum_splits_cons]; simp [this]
theorem mul_letters (f : Series R α b) (l : List α) (j : α)
    (hl : b.Allows (l.length+1)) :
    (f * letters a : Series R α b) (l ++ [j]) = f l * a j := by
  rw [mul_apply _ _ (by simpa)]
  have : b.Allows 1 := hl.mono (by omega)
  rw [Finset.sum_eq_single_of_mem (l, [j]) (by simp)]
  · rw [letters_singleton _ _ this]
  · rintro ⟨m, n⟩ h hne
    dsimp
    rw [letters_eq_zero, mul_zero]
    rintro hn
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp hn
    simp at h
    exact hne (by simp [h])
@[simp] theorem letters_zero :
    letters (fun _ => 0) = (0 : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all
theorem letters_smul (r : R) :
    letters (fun i => r * a i) = r • (letters a : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all
@[simp] theorem letters_pi_single [DecidableEq α] (j : α) :
    letters (Pi.single j 1) = (X j : Series R α b) := by
  refine ext fun l h => ?_
  rcases l with _|⟨_, _|_⟩ <;> simp_all [Pi.single_apply, X_apply, eq_comm]
theorem mul_singleton (f g : Series R α b) (j : α) :
    (f * g) [j] = aug f * g [j] + f [j] * aug g := by
  by_cases h : b.Allows [j].length
  · rw [mul_apply _ _ h, sum_splits_cons]; simp [aug_apply]
  · simp [apply_long _ h]
end
end Series
section
open Series
variable [CommRing R]
private def shuffleAlternating (f : List α → R) (u l : List α) : R :=
  ∑ p ∈ splits l, (-1) ^ p.1.length * shuffleSum f (p.1.reverse ++ u) p.2
private theorem alt_cons (f : List α → R) (u : List α) (b : α) (l : List α) :
    shuffleAlternating f u (b :: l) =
      shuffleSum f u (b :: l) - shuffleAlternating f (b :: u) l := by
  rw [shuffleAlternating, sum_splits_cons, shuffleAlternating]
  simp [pow_succ, sub_eq_add_neg]
private theorem alt_left (f : List α → R) (a : α) (u l : List α) :
    shuffleAlternating f (a :: u) l = shuffleSum (fun v => f (a :: v)) u l := by
  induction l generalizing a u with
  | nil => simp [shuffleAlternating]
  | cons _ _ ih => rw [alt_cons, ih, shuffleSum_cons_cons, add_sub_cancel_right]
private theorem alt_nil (f : List α → R) (a : α) (l : List α) :
    shuffleAlternating f [] (a :: l) = 0 := by
  rw [alt_cons, alt_left]
  simp
namespace IsShuffle
variable {f : Words R α} (h : IsShuffle f)
include h
theorem aug : Series.aug f = 1 := h.nil
theorem isUnit : IsUnit f := Series.isUnit_iff.mpr (by rw [h.aug]; exact isUnit_one)
theorem antipode_mul : antipode f * f = 1 := by
  refine ext fun l hl => ?_
  cases l with
  | nil => simp [h.nil]
  | cons a l =>
    rw [mul_apply _ _ hl]
    simpa [one_apply, shuffleAlternating, h.shuffle, mul_assoc] using alt_nil f a l
theorem inverse_eq_antipode : Ring.inverse f = antipode f :=
  h.isUnit.mul_right_cancel (by rw [h.antipode_mul, Ring.inverse_mul_cancel _ h.isUnit])
theorem mul_antipode : f * antipode f = 1 := by
  rw [← h.inverse_eq_antipode, Ring.mul_inverse_cancel _ h.isUnit]
end IsShuffle
end
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves.Series
variable {α R : Type*} {b : Bound} [CommRing R] [Algebra ℚ R]
public def expPoly (f : Series R α b) : Series (Polynomial R) α b :=
  exp ((Polynomial.X : Polynomial R) • map Polynomial.C f)
omit [Algebra ℚ R] in
theorem eval_map_C (f : Series R α b) (t : R) :
    map (Polynomial.evalRingHom t) (map Polynomial.C f) = f :=
  ext fun _ _ => by simp
@[simp] theorem eval_expPoly (f : Series R α b) (t : R) :
    map (Polynomial.evalRingHom t) (expPoly f) = exp (t • f) := by
  rw [expPoly, map_exp, map_smul_coeff, eval_map_C]
  simp
theorem eval_expPoly_apply (f : Series R α b) (l : List α) (t : R) :
    (expPoly f l).eval t = exp (t • f) l := by
  rw [← eval_expPoly f t, map_apply]
  rfl
end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Paths.TWordsTopology ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Series
variable {α β R S : Type*} {b c : Bound} {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y]
section
variable [TopologicalSpace R]
public instance : TopologicalSpace (Series R α b) := .induced coeff inferInstance
public def coeffHomeomorph : Series R α b ≃ₜ (BWord α b → R) where
  __ := coeffEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
theorem continuous_coeff : Continuous (coeff : Series R α b → _) :=
  continuous_induced_dom
theorem continuous_get [Zero R] (l : List α) :
    Continuous (fun f : Series R α b => f l) := by
  by_cases h : b.Allows l.length
  · simp only [get, dif_pos h]
    exact (continuous_apply _).comp continuous_coeff
  · simp only [apply_long _ h]; exact continuous_const
theorem continuous_iff [Zero R] {f : Y → Series R α b} :
    Continuous f ↔ ∀ l : List α, b.Allows l.length → Continuous (fun y => f y l) := by
  refine ⟨fun h l _ => (continuous_get l).comp h,
    fun h => continuous_induced_rng.mpr (continuous_pi fun w => ?_)⟩
  simpa [Function.comp_def] using h w w.isLe
public instance [T2Space R] : T2Space (Series R α b) :=
  coeffHomeomorph.symm.t2Space
public instance [CompactSpace R] : CompactSpace (Series R α b) :=
  coeffHomeomorph.symm.compactSpace
public instance [TotallyDisconnectedSpace R] : TotallyDisconnectedSpace (Series R α b) :=
  coeffHomeomorph.symm.totallyDisconnectedSpace
public instance [DiscreteTopology R] [Finite α] : DiscreteTopology (TWords R α n) :=
  coeffHomeomorph.symm.discreteTopology
public instance [Add R] [ContinuousAdd R] : ContinuousAdd (Series R α b) where
  continuous_add := continuous_induced_rng.mpr
    ((continuous_coeff.comp continuous_fst).add (continuous_coeff.comp continuous_snd))
public instance [Neg R] [ContinuousNeg R] : ContinuousNeg (Series R α b) where
  continuous_neg := continuous_induced_rng.mpr continuous_coeff.neg
public instance [AddCommGroup R] [IsTopologicalAddGroup R] :
    IsTopologicalAddGroup (Series R α b) := ⟨⟩
public instance [TopologicalSpace S] [SMul S R] [ContinuousSMul S R] :
    ContinuousSMul S (Series R α b) where
  continuous_smul := continuous_induced_rng.mpr
    (continuous_fst.smul (continuous_coeff.comp continuous_snd))
public instance [SMul S R] [ContinuousConstSMul S R] :
    ContinuousConstSMul S (Series R α b) where
  continuous_const_smul s := continuous_induced_rng.mpr (continuous_coeff.const_smul s)
public instance [Semiring R] [IsTopologicalSemiring R] :
    IsTopologicalSemiring (Series R α b) where
  continuous_mul := by
    refine continuous_iff.mpr fun l h => ?_
    simp only [mul_apply _ _ h]
    exact continuous_finset_sum _ fun p _ => ((continuous_get p.1).comp continuous_fst).mul ((continuous_get p.2).comp continuous_snd)
public instance [Ring R] [IsTopologicalRing R] :
    IsTopologicalRing (Series R α b) := ⟨⟩
theorem continuous_of :
    Continuous (of : (List α → R) → Series R α b) :=
  continuous_induced_rng.mpr (continuous_pi fun w => continuous_apply w.val)
theorem continuous_aug [CommSemiring R] :
    Continuous (aug : Series R α b → R) := continuous_get []
theorem continuous_trunc [CommSemiring R] (h : b ≤ c) :
    Continuous (trunc h : Series R α c → _) := continuous_iff.mpr fun l hl => by
  simp only [trunc_apply _ _ hl]
  exact continuous_get _
theorem continuous_map [Semiring R] [Semiring S] [TopologicalSpace S]
    {φ : R →+* S} (h : Continuous φ) : Continuous (map φ : Series R α b → _) := by
  rw [continuous_iff]; intro l _
  simp only [map_apply]
  exact h.comp (continuous_get _)
theorem continuous_iff_trunc [CommSemiring R] {f : Y → Series R α b} :
    Continuous f ↔ ∀ n (h : Bound.fin n ≤ b), Continuous (fun y => trunc h (f y)) := by
  refine ⟨fun hf _ h => (continuous_trunc h).comp hf, fun hf =>
    continuous_iff.mpr fun l hl => ?_⟩
  simpa [Function.comp_def] using
    (continuous_get l).comp (hf _ (Bound.fin_le.mpr hl))
theorem continuous_linear_family [Semiring R] [Finite α]
    {M : Type*} [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M]
    {f : Y → TWords R α n} (hf : Continuous f)
    (g : Y → TWords R α n →ₗ[R] M)
    (hg : ∀ l : List α, l.length ≤ n → Continuous (fun y => g y (W l))) :
    Continuous (fun y => g y (f y)) := by
  have he y : g y (f y) = ∑ w : Word α n, f y w • g y (W w) := by
    conv_lhs => rw [← sum_W (f y)]
    simp only [map_sum, map_smul]
  simp only [he]
  exact continuous_finsetSum _ fun w _ => ((continuous_get _).comp hf).smul (hg _ w.isLe)
theorem continuous_linear [Semiring R] [Finite α]
    {M : Type*} [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [ContinuousAdd M] [ContinuousSMul R M] (g : TWords R α n →ₗ[R] M) :
    Continuous g := continuous_linear_family continuous_id (fun _ => g) (by intros; fun_prop)
theorem continuous_eval_family [CommSemiring R] [Finite α]
    [Semiring S] [Algebra R S] [TopologicalSpace S] [IsTopologicalSemiring S]
    [ContinuousSMul R S]
    {f : Y → TWords R α n} (hf : Continuous f)
    {x : Y → α → S} (hx : Continuous x)
    (hz : ∀ y (l : List α), n < l.length → (l.map (x y)).prod = 0) :
    Continuous (fun y => eval (x y) (hz y) (f y)) := by
  refine continuous_linear_family hf (fun y => (eval (x y) (hz y)).toLinearMap) ?_
  intro l _
  simp only [AlgHom.toLinearMap_apply, eval_W]
  have hc : Continuous (fun y => (l.map (x y)).prod) := by
    clear ‹_›
    induction l with
    | nil => exact continuous_const
    | cons a l ih => exact ((continuous_apply a).comp hx).mul ih
  exact hc
theorem continuous_subst [CommSemiring R] [IsTopologicalSemiring R] [Finite α]
    {f : Y → Series R α b} (hf : Continuous f)
    {x : Y → α → Series R β b} (hx : Continuous x)
    (hz : ∀ y i, aug (x y i) = 0) :
    Continuous (fun y => subst (x y) (hz y) (f y)) := by
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp only [trunc_subst, subst_fin]
  exact continuous_eval_family ((continuous_trunc _).comp hf)
    (continuous_pi fun i => (continuous_trunc _).comp ((continuous_apply i).comp hx)) _
section
variable [CommRing R] [IsTopologicalRing R]
theorem continuous_inverse_of_aug_one {f : Y → Series R α b} (hf : Continuous f)
    (ha : ∀ y, aug (f y) = 1) : Continuous (fun y => Ring.inverse (f y)) := by
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp [inverse_eq_sum, ha]
  exact continuous_finset_sum _ fun i _ => (continuous_const.sub ((continuous_trunc h).comp hf)).pow i
public instance : IsTopologicalGroup (principal R α b) where
  continuous_inv := continuous_induced_rng.mpr
    (continuous_inverse_of_aug_one continuous_subtype_val (fun y => y.property))
end
public instance [CommRing R] [CompactSpace R] [T2Space R] : CompactSpace (principal R α b) :=
  isCompact_iff_compactSpace.mp (isClosed_eq continuous_aug continuous_const).isCompact
end
public instance [UniformSpace R] : UniformSpace (Series R α b) :=
  UniformSpace.comap coeff inferInstance
public instance [UniformSpace R] [CompleteSpace R] : CompleteSpace (Series R α b) := by
  apply IsUniformInducing.completeSpace
    (f := (coeff : Series R α b → _)) ⟨rfl⟩
  change IsComplete (Set.range (coeffEquiv : Series R α b ≃ _))
  rw [Set.range_eq_univ.mpr coeffEquiv.surjective]
  exact isClosed_univ.isComplete
end OAI.NumberTheory.Transcendence.Curves.Series
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.WordDeriv ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
namespace Series
open Topology Filter
variable {α β : Type*} {b c : Bound}
theorem tendsto_iff {R T : Type*} [Zero R] [TopologicalSpace R]
    {f : T → Series R α b} {g : Series R α b} {p : Filter T} :
    Tendsto f p (𝓝 g) ↔ ∀ l, Tendsto (fun t => f t l) p (𝓝 (g l)) := by
  refine ⟨fun h l => ((continuous_get l).tendsto g).comp h, fun h => ?_⟩
  rw [coeffHomeomorph.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro w
  change Tendsto (fun t => (f t).coeff w) _ (𝓝 (g.coeff w))
  simpa only [coeff_eq] using h (w : List α)
section
variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
public def HasCoeffDerivAt (f : K → Series ℂ α b) (f' : Series ℂ α b) (x : K) : Prop :=
  ∀ l, HasDerivAt (fun t => f t l) (f' l) x
variable {f g : K → Series ℂ α b} {f' g' : Series ℂ α b} {x : K}
namespace HasCoeffDerivAt
protected theorem mk (h : ∀ l : List α, b.Allows l.length →
    HasDerivAt (fun t => f t l) (f' l) x) :
    HasCoeffDerivAt f f' x := by
  intro l
  by_cases hl : b.Allows l.length
  · exact h _ hl
  · simp only [apply_long _ hl]
    exact hasDerivAt_const ..
theorem continuousAt (h : HasCoeffDerivAt f f' x) : ContinuousAt f x :=
  tendsto_iff.mpr (fun l => (h l).continuousAt)
theorem unique (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt f g' x) :
    f' = g' := ext fun l _ => (h l).unique (k l)
theorem congr (h : HasCoeffDerivAt f f' x) (he : g =ᶠ[𝓝 x] f) :
    HasCoeffDerivAt g f' x :=
  fun l => (h l).congr_of_eventuallyEq (he.fun_comp (fun q => q l))
theorem const (q : Series ℂ α b) (x : K) :
    HasCoeffDerivAt (fun _ => q) 0 x :=
  fun _ => by rw [zero_apply]; exact hasDerivAt_const ..
theorem add (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt g g' x) :
    HasCoeffDerivAt (fun t => f t + g t) (f' + g') x := by
  intro l
  simp only [add_apply]
  exact (h l).add (k l)
theorem mul (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt g g' x) :
    HasCoeffDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  refine .mk fun l hl => ?_
  simp only [add_apply, mul_apply _ _ hl, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun p _ => (h p.1).mul (k p.2))
theorem mul_const (h : HasCoeffDerivAt f f' x) (q : Series ℂ α b) :
    HasCoeffDerivAt (fun t => f t * q) (f' * q) x := by
  simpa using h.mul (.const q x)
theorem smul_const {a : K → ℂ} {a' : ℂ} (q : Series ℂ α b)
    (ha : HasDerivAt a a' x) :
    HasCoeffDerivAt (fun t => a t • q) (a' • q) x := by
  intro l
  simp only [smul_apply]
  exact ha.mul_const _
theorem comp {a : K → ℂ} {a' : ℂ} {F : ℂ → Series ℂ α b}
    (h : HasCoeffDerivAt F f' (a x)) (ha : HasDerivAt a a' x) :
    HasCoeffDerivAt (fun t => F (a t)) (a' • f') x := by
  intro l
  rw [smul_apply]
  exact (h l).scomp x ha
theorem relabel (i : β → α) (h : HasCoeffDerivAt f f' x) :
    HasCoeffDerivAt (fun t => Series.relabel i (f t)) (Series.relabel i f') x := by
  intro l
  simp only [relabel_apply]
  exact h _
end HasCoeffDerivAt
end
private theorem exp_deriv_zero {q : Series ℂ α b} (hq : aug q = 0) :
    HasCoeffDerivAt (fun t : ℂ => exp (t • q)) q 0 := by
  intro l
  simp only [exp, univariate_apply, map_smul, pos_of_aug_zero hq, smul_pow,
    sum_apply, smul_apply, smul_eq_mul]
  suffices H : q l = ∑ i ∈ Finset.range (l.length+1),
      algebraMap ℚ ℂ (i.factorial : ℚ)⁻¹ * ((i * (0 : ℂ) ^ (i-1)) * (q ^ i) l) by
    exact H.symm ▸ HasDerivAt.fun_sum
      (fun i _ => ((hasDerivAt_pow i (0 : ℂ)).mul_const _).const_mul _)
  cases l with
  | nil => simp [← aug_apply, hq]
  | cons a l =>
    rw [Finset.sum_eq_single_of_mem 1 (by simp)]
    · simp
    · intro i _ hi
      by_cases h : i = 0
      · simp [h]
      · simp [zero_pow (show i-1 ≠ 0 by omega)]
theorem exp_add_smul (q : Series ℂ α b) (s t : ℂ) :
    exp ((s + t) • q) = exp (s • q) * exp (t • q) := by
  rw [add_smul]
  exact exp_add (((Commute.refl q).smul_left _).smul_right _)
theorem exp_deriv {q : Series ℂ α b} (hq : aug q = 0) (z : ℂ) :
    HasCoeffDerivAt (fun t => exp (t • q)) (q * exp (z • q)) z := by
  have h : HasCoeffDerivAt (fun t => exp (t • q)) q ((fun t => t - z) z) := by
    simpa using exp_deriv_zero hq
  simpa only [one_smul, ← exp_add_smul, sub_add_cancel] using
    (h.comp (a := fun t => t-z) ((hasDerivAt_id' z).sub_const z)).mul_const (exp (z • q))
section
variable {K : Type*} [RCLike K] [NormedAlgebra K ℂ]
  {f g : K → Series ℂ α b} {s : Set K} {x : K}
theorem coeff_unique
    (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s) (he : f x = g x)
    (h : ∀ l : List α, b.Allows l.length →
      (∀ z ∈ s, ∀ w : List α, w.length < l.length → f z w = g z w) →
      ∀ z ∈ s, ∃ d, HasDerivAt (fun t => f t l) d z ∧ HasDerivAt (fun t => g t l) d z) :
    s.EqOn f g := by
  suffices ∀ l : List α, b.Allows l.length → ∀ z ∈ s, f z l = g z l from
    fun _ hz => ext fun _ hl => this _ hl _ hz
  intro l
  induction l using WellFounded.induction (measure (fun l : List α => l.length)).wf with
  | h l ih =>
    intro hl
    specialize h l hl (fun z hz w hw => ih w hw (hl.mono hw.le) z hz)
    choose d hf hg using h
    exact fun _ hz => hs.eqOn_of_deriv_eq hc
      (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hf z hz).deriv.trans (hg z hz).deriv.symm) hx (by rw [he]) hz
end
section
variable {R : Type*} [CommSemiring R] {a u v : Series R α b} {l : List α}
theorem left_mul_congr_short (ha : aug a = 0) (hl : b.Allows l.length)
    (he : ∀ w : List α, w.length < l.length → u w = v w) :
    (a * u) l = (a * v) l := by
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ h
  simp only [mem_splits] at h
  subst l
  cases p with
  | nil => simp [← aug_apply, ha]
  | cons => dsimp; rw [he _ (by simp)]
theorem right_mul_congr_short (ha : aug a = 0) (hl : b.Allows l.length)
    (he : ∀ w : List α, w.length < l.length → u w = v w) :
    (u * a) l = (v * a) l := by
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ h
  simp only [mem_splits] at h
  subst l
  cases q with
  | nil => simp [← aug_apply, ha]
  | cons => dsimp; rw [he _ (by simp)]
end
theorem ode_unique {K : Type*} [RCLike K] [NormedAlgebra K ℂ]
    {f g : K → Series ℂ α b} {s : Set K} {x : K}
    (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s) (he : f x = g x)
    (a : K → Series ℂ α b) (ha : ∀ z ∈ s, aug (a z) = 0)
    (hf : ∀ z ∈ s, HasCoeffDerivAt f (a z * f z) z)
    (hg : ∀ z ∈ s, HasCoeffDerivAt g (a z * g z) z) :
    s.EqOn f g := by
  refine coeff_unique hs hc hx he fun l hl h z hz => ⟨_, hf z hz l, ?_⟩
  rw [left_mul_congr_short (ha z hz) hl (h z hz)]
  exact hg z hz l
end Series
open Series Analytic
section
variable {C α : Type*} [TopologicalSpace C] [Plots C] [IsAnalyticCurve C]
  {b : Bound} {s : Set ℂ}
variable {p : ℂ → C} (hp : ∀ z ∈ s, HolAt p z)
public def plotMap : C(s, C) :=
  ⟨fun z => p z, continuous_iff_continuousAt.mpr fun z =>
    (hp _ z.prop).continuousAt.comp continuous_subtype_val.continuousAt⟩
theorem horizontal_transport (hs : IsOpen s)
    (ω : α → OneForm C) (F : ℂ → Series ℂ α b)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F (letters (fun i => (ω i).eval p z) * F z) z)
    {x y : s} (γ : πpath x y) :
    F y = holonomy b ω (γ.map (plotMap hp)) * F x := by
  have : IsAnalyticCurve s := .of_isOpen hs
  have hplot : ∀ z, HolAt (plotMap hp) z :=
    fun z => (hp _ z.prop).comp regAt_subtype_val
  rw [holonomy_map _ _ _ _ hplot]
  refine holonomy_unique (x := x) _ (fun z _ => F z) ?_ ?_ γ
  · exact fun {z} _ => (he _ z.prop).trans (he _ x.prop).symm
  intro z _ a l hl
  refine ⟨fun w => F w (a::l), ⟨_, Filter.univ_mem, fun _ _ _ => rfl⟩, ?_⟩
  rintro q t rfl hq
  let f (t : ℂ) : ℂ := q t
  have hf : AnalyticAt ℂ f t := (regAt_subtype_val.comp hq).analyticAt
  dsimp only
  rw [OneForm.pull_eval _ _ _ hq]
  change HasDerivAt _ ((ω a).eval (p ∘ f) _ * F (f t) l) _
  have h' := h _ (q t).prop (a::l)
  rw [letters_mul _ _ _ _ hl] at h'
  rw [OneForm.comp _ (hp _ (q t).prop) hf, mul_right_comm]
  exact h'.comp t hf.differentiableAt.hasDerivAt
include hp in
theorem exists_horizontal_transport (hs : IsOpen s) (hc : IsPathConnected s)
    (ω : α → OneForm C) (F : ℂ → Series ℂ α b)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F (letters (fun i => (ω i).eval p z) * F z) z)
    (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ γ : πpath (p x) (p y), F y = holonomy b ω γ * F x := by
  have : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp hc
  exact ⟨_, horizontal_transport hp hs ω F he h
    (.mk (PathConnectedSpace.somePath ⟨x, hx⟩ ⟨y, hy⟩))⟩
end
end OAI.NumberTheory.Transcendence.Curves
namespace OAI.NumberTheory.Transcendence.Curves
namespace Series
open Analytic Topology Filter Set
private theorem primitive {s : Set ℂ} (hs : IsOpen s) [SimplyConnectedSpace s]
    {x : ℂ} (hx : x ∈ s) (y : ℂ) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g s) :
    ∃ f : ℂ → ℂ, f x = y ∧ ∀ z ∈ s, HasDerivAt f (g z) z := by
  have := IsAnalyticCurve.of_isOpen hs
  have h : ∀ z : s, HolAt (fun w : s => g w) z :=
    fun z => (holAt_iff.mpr (hg z z.prop)).comp regAt_subtype_val
  let ω := OneForm.mul _ h (OneForm.d Subtype.val (fun _ => regAt_subtype_val))
  obtain ⟨f, hf, he⟩ := exists_primitive (⟨x, hx⟩ : s) ω (by
    intro γ; rw [Subsingleton.elim γ (.refl _)]; simp)
  classical
  let p (z : ℂ) : s := if h : z ∈ s then ⟨z, h⟩ else ⟨x, hx⟩
  refine ⟨fun z => f (p z) - f (p x) + y, by simp, fun z hz => ?_⟩
  have pe : Subtype.val ∘ p =ᶠ[𝓝 z] id := (hs.eventually_mem hz).mono (by
    intro t ht; simp [p, ht])
  have hp : HolAt p z := regAt_subtype.mpr (holAt_iff.mpr (analyticAt_id.congr pe.symm))
  have e : deriv (f ∘ p) z = g z := by
    rw [← OneForm.d_eval f hf hp, he]
    unfold ω
    rw [OneForm.mul_eval, OneForm.d_eval _ _ hp, pe.deriv_eq]
    simp [p, hz]
  rw [← e]
  exact ((((hf _).comp hp).analyticAt.differentiableAt.hasDerivAt).sub_const _).add_const _
theorem analytic_ext_except {s : Set ℂ} {x : ℂ} {f g : ℂ → ℂ}
    (hs : IsOpen s) (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (h : ∀ z ∈ s, z ≠ x → f z = g z) :
    ∀ z ∈ s, f z = g z := by
  intro z hz
  obtain rfl | hx := eq_or_ne z x
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (show f =ᶠ[𝓝[≠] z] g by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hz),
          self_mem_nhdsWithin] with w hw hne using h w hw hne)
  · exact h z hz hx
variable {α : Type*}
theorem solve_triangular {ι : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    {M : ι → Type*} (init : ∀ i, M i)
    (P : (i : ι) → (∀ j, M j) → M i → Prop)
    (step : ∀ i (f : ∀ j, M j), ∃ y, ∀ g : ∀ j, M j, (∀ j, r j i → g j = f j) → P i g y) :
    ∃ f : ∀ i, M i, ∀ i, P i f (f i) := by
  classical
  choose ψ h using step
  let step' i (F : ∀ j, r j i → M j) := ψ i (fun j => if h : r j i then F j h else init j)
  refine ⟨hr.fix step', fun i => ?_⟩
  rw [hr.fix_eq step' i]
  exact h _ _ _ (fun _ hj => by rw [dif_pos hj])
public structure IsLogGauge (s : Set ℂ) (x : ℂ) (A G : ℂ → Words ℂ α) : Prop where
  analytic (l) : AnalyticOnNhd ℂ (fun z => G z l) s
  center : G x = 1
  eqn (z : ℂ) (hz : z ∈ s) (hne : z ≠ x) :
    HasCoeffDerivAt G ((z-x)⁻¹ • (A z * G z - G z * A x)) z
theorem analytic_mul {s : Set ℂ} {f g : ℂ → Words ℂ α}
    (hf : ∀ l, AnalyticOnNhd ℂ (fun z => f z l) s)
    (hg : ∀ l, AnalyticOnNhd ℂ (fun z => g z l) s)
    (l : List α) : AnalyticOnNhd ℂ (fun z => (f z * g z) l) s := by
  simp_rw [mul_apply _ _ (show Bound.top.Allows l.length by simp)]
  exact Finset.analyticOnNhd_fun_sum _ (fun _ _ => (hf _).mul (hg _))
variable {s : Set ℂ} {x : ℂ} {A G H : ℂ → Words ℂ α}
private theorem rhs_congr {F H A R : Words ℂ α} (ha : aug A = 0) (hr : aug R = 0)
    (d : ℂ) (l : List α) (he : ∀ w : List α, w.length < l.length → F w = H w) :
    (d • (A * F - F * R)) l = (d • (A * H - H * R)) l := by
  simp only [smul_apply, sub_apply]
  rw [left_mul_congr_short ha (by simp) he, right_mul_congr_short hr (by simp) he]
theorem IsLogGauge.unique (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s)
    (ha : ∀ z ∈ s, aug (A z) = 0)
    (hG : IsLogGauge s x A G) (hH : IsLogGauge s x A H) : EqOn G H s := by
  refine coeff_unique hs hc hx (hG.center.trans hH.center.symm) ?_
  intro l _ hh z hz
  refine ⟨_, ((hG.analytic l) z hz).differentiableAt.hasDerivAt, ?_⟩
  have e := analytic_ext_except (x := x) hs (hG.analytic l).deriv (hH.analytic l).deriv
    (fun w hw hn => by
      rw [(hG.eqn w hw hn l).deriv, (hH.eqn w hw hn l).deriv]
      exact rhs_congr (ha w hw) (ha x hx) _ _ (hh w hw)) z hz
  rw [e]
  exact (hH.analytic l z hz).differentiableAt.hasDerivAt
theorem IsLogGauge.aug (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s)
    (ha : ∀ z ∈ s, Series.aug (A z) = 0)
    (hG : IsLogGauge s x A G) (z : ℂ) (hz : z ∈ s) :
    Series.aug (G z) = 1 := by
  have h : ∀ w ∈ s, deriv (fun u => G u []) w = 0 :=
    analytic_ext_except (x := x) hs (hG.analytic []).deriv analyticOnNhd_const
      (fun w hw hn => by rw [(hG.eqn w hw hn []).deriv]; simp [← aug_apply, ha w hw, ha x hx])
  simpa [hG.center, aug_apply] using hs.is_const_of_deriv_eq_zero hc
    (hG.analytic []).differentiableOn (fun _ => h _) hz hx
theorem exists_log_gauge (hs : IsOpen s) [SimplyConnectedSpace s] (hx : x ∈ s)
    (ha : ∀ z ∈ s, aug (A z) = 0)
    (hA : ∀ l, AnalyticOnNhd ℂ (fun z => A z l) s) :
    ∃ G, IsLogGauge s x A G := by
  let c (l : List α) := (1 : Words ℂ α) l
  let M l := { f : ℂ → ℂ // AnalyticOnNhd ℂ f s ∧ f x = c l }
  let G (f : ∀ l, M l) (z) : Words ℂ α := of (fun l => (f l).val z)
  have val f z l : G f z l = (f l).val z := of_apply _ (by simp)
  have center f : G f x = 1 := ext fun _ _ => (val ..).trans (f _).prop.2
  have an f l : AnalyticOnNhd ℂ (fun z => G f z l) s := by
    simp_rw [val]
    exact (f l).prop.1
  let P l (f : ∀ l, M l) (y : M l) : Prop :=
    ∀ z ∈ s, z ≠ x → HasDerivAt y.val
      (((z-x)⁻¹ • (A z * G f z - G f z * A x)) l) z
  suffices ∃ f, ∀ l, P l f (f l) by
    obtain ⟨f, hf⟩ := this
    refine ⟨G f, an f, center f, fun z hz hn l => ?_⟩
    simp_rw [val]
    exact hf l z hz hn
  refine solve_triangular (M := M) (measure List.length).wf
    (fun l => ⟨fun _ => c l, analyticOnNhd_const, rfl⟩) P ?_
  intro l f
  let N z := (A z * G f z - G f z * A x) l
  have anN : AnalyticOnNhd ℂ N s := by
    unfold N
    simp_rw [sub_apply]
    exact (analytic_mul hA (an f) l).sub
      (analytic_mul (an f) (g := fun _ => A x) (fun _ => analyticOnNhd_const) l)
  have N0 : N x = 0 := by simp [N, center]
  have anD : AnalyticOnNhd ℂ (dslope N x) s :=
    ((Complex.differentiableOn_dslope (hs.mem_nhds hx)).mpr anN.differentiableOn).analyticOnNhd hs
  obtain ⟨y, hy, dy⟩ := primitive hs hx (c l) anD
  have any : AnalyticOnNhd ℂ y s :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (dy z hz).differentiableAt.differentiableWithinAt) hs
  refine ⟨⟨y, any, hy⟩, fun g hg z hz hn => ?_⟩
  have he w (hw : w.length < l.length) : G g z w = G f z w := by
    rw [val, val, hg w hw]
  rw [rhs_congr (ha z hz) (ha x hx) _ _ he, smul_apply, smul_eq_mul]
  specialize dy z hz
  rw [dslope_of_ne _ hn, slope_def_field, N0, sub_zero, div_eq_inv_mul] at dy
  exact dy
section
variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ] {b : Bound}
theorem HasCoeffDerivAt.frame {z : K} {G : K → Series ℂ α b} {w : K → ℂ} {d : ℂ}
    {Q R : Series ℂ α b} (hR : aug R = 0)
    (hw : HasDerivAt w d z)
    (h : HasCoeffDerivAt G (Q * G z - d • (G z * R)) z) :
    HasCoeffDerivAt (fun t => G t * exp (w t • R))
      (Q * (G z * exp (w z • R))) z := by
  simpa only [sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, sub_add_cancel]
    using h.mul ((exp_deriv hR (w z)).comp (a := w) hw)
end
end Series
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.PoleGauge ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Tangent
open Set Series Topology Filter
variable {α : Type} (p : α ↪ ℂ)
public def slit (x : ℂ) : Set ℂ :=
  {z | ∀ i, x ≠ p i → (z-p i) / (x-p i) ∈ Complex.slitPlane}
variable (x : ℂ)
theorem mem_slit : x ∈ slit p x := by
  intro i hi
  simp [sub_ne_zero.mpr hi]
theorem isOpen_slit [Finite α] : IsOpen (slit p x) := by
  apply isOpen_iff_forall_mem_open.mpr
  let U (i : {i | x ≠ p i}) :=
    (fun z => (z - p i) / (x - p i)) ⁻¹' Complex.slitPlane
  intro z hz
  exact ⟨⋂ i, U i, fun w hw i hi => mem_iInter.mp hw ⟨i, hi⟩,
    isOpen_iInter_of_finite (fun i => Complex.isOpen_slitPlane.preimage (by fun_prop)),
    mem_iInter.mpr (fun i => hz i i.prop)⟩
theorem starConvex_slit : StarConvex ℝ x (slit p x) := by
  intro z hz a b ha hb he i hi
  have := Complex.starConvex_one_slitPlane (hz i hi) ha hb he
  rw [show a • x + b • z - p i = a • (x - p i) + b • (z - p i) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, he, one_smul],
    add_div, smul_div_assoc, smul_div_assoc, div_self (sub_ne_zero.mpr hi)]
  exact this
theorem connected_slit : IsPathConnected (slit p x) :=
  (starConvex_slit p x).isPathConnected (mem_slit p x)
theorem sub_ne_zero_of_slit {z} (hz : z ∈ slit p x) (i : α) (hi : x ≠ p i) :
    z - p i ≠ 0 :=
  fun h => Complex.slitPlane_ne_zero (hz i hi) (by rw [h, zero_div])
theorem ordinary_of_slit {z} (hz : z ∈ slit p x) (hne : z ≠ x) :
    z ∈ poleDomain p := by
  rintro ⟨i, rfl⟩
  exact sub_ne_zero_of_slit p x hz i hne.symm (by simp)
theorem slit_subset (hx : x ∈ poleDomain p) : slit p x ⊆ poleDomain p := by
  intro z hz
  obtain rfl | he := eq_or_ne z x
  · exact hx
  · exact ordinary_of_slit p x hz he
theorem slit_of_segment {z}
    (h : ∀ i, x ≠ p i → p i ∉ segment ℝ x z) : z ∈ slit p x := by
  intro i hi
  let r := (z - p i) / (x - p i)
  by_contra hn
  have h0 : r.re ≤ 0 := le_of_not_gt (fun hr => hn (.inl hr))
  have hr : (r.re : ℂ) = r :=
    Complex.ext (by simp) (by
      simp only [Complex.ofReal_im]
      exact (not_not.mp (fun h => hn (.inr h))).symm)
  have he : (r.re : ℂ) * (x - p i) = z - p i := by
    rw [hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hi)]
  have hd : 0 < 1-r.re := by linarith
  apply h i hi
  refine ⟨-r.re / (1-r.re), 1/(1-r.re), div_nonneg (neg_nonneg.mpr h0) hd.le, by positivity, ?_, ?_⟩
  · field_simp; ring
  · simp only [Complex.real_smul]
    push_cast
    have hn : 1 - (r.re : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    linear_combination -he
public def coeff (z : ℂ) : Words ℂ α :=
  letters (fun i => (z - p i)⁻¹)
@[simp] theorem aug_coeff (z) : aug (coeff p z) = 0 := by simp [coeff]
theorem analytic_coeff {z} (hz : z ∈ poleDomain p) (l) :
    AnalyticAt ℂ (fun t => coeff p t l) z := by
  rcases l with _|⟨i, _|_⟩ <;> simp [coeff]
  · exact analyticAt_const
  · exact (analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr (fun h => hz ⟨i, h.symm⟩))
  · exact analyticAt_const
public def scaled (z : ℂ) : Words ℂ α :=
  letters (fun i => if x = p i then 1 else (z-x)/(z-p i))
public abbrev residue : Words ℂ α := scaled p x x
@[simp] theorem aug_scaled (z) : aug (scaled p x z) = 0 := by simp [scaled]
@[simp] theorem aug_residue : aug (residue p x) = 0 := aug_scaled ..
theorem residue_singleton (i) :
    residue p x [i] = if x = p i then 1 else 0 := by simp [residue, scaled]
theorem residue_eq_zero (hx : x ∈ poleDomain p) : residue p x = 0 := by
  have h (i) : x ≠ p i := fun e => hx ⟨i, e.symm⟩
  simp [residue, scaled, h]
theorem residue_eq_X (i : α) (hx : x = p i) : residue p x = X i := by
  classical
  subst x
  rw [residue, scaled, ← letters_pi_single]
  congr 1
  funext j
  simp [Pi.single_apply, eq_comm]
theorem scaled_eq_smul {z : ℂ} (hne : z ≠ x) :
    scaled p x z = (z - x) • coeff p z := by
  rw [scaled, coeff, ← letters_smul]
  congr 1
  funext i
  split
  · next hi => rw [← hi, mul_inv_cancel₀ (sub_ne_zero.mpr hne)]
  · rw [div_eq_mul_inv]
theorem analytic_scaled (l) :
    AnalyticOnNhd ℂ (fun z => scaled p x z l) (slit p x) := by
  intro z hz
  rcases l with _|⟨i, _|_⟩ <;> simp [scaled]
  · exact analyticAt_const
  · by_cases hi : x = p i
    · simp_rw [if_pos hi]; exact analyticAt_const
    · simp_rw [if_neg hi]
      exact (analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.sub analyticAt_const) (sub_ne_zero_of_slit p x hz i hi)
  · exact analyticAt_const
variable [Finite α]
theorem exists_gauge :
    ∃ G, IsLogGauge (slit p x) x (scaled p x) G := by
  have : ContractibleSpace (slit p x) :=
    (starConvex_slit p x).contractibleSpace ⟨_, mem_slit p x⟩
  exact exists_log_gauge (isOpen_slit p x) (mem_slit p x)
    (fun _ _ => aug_scaled ..) (analytic_scaled p x)
public def gauge : ℂ → Words ℂ α := (exists_gauge p x).choose
theorem gauge_spec : IsLogGauge (slit p x) x (scaled p x) (gauge p x) :=
  (exists_gauge p x).choose_spec
theorem analytic_gauge (l) : AnalyticOnNhd ℂ (fun z => gauge p x z l) (slit p x) :=
  (gauge_spec p x).analytic l
@[simp] theorem gauge_center : gauge p x x = 1 := (gauge_spec p x).center
theorem aug_gauge {z} (hz : z ∈ slit p x) : aug (gauge p x z) = 1 :=
  (gauge_spec p x).aug (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => aug_scaled ..) z hz
theorem gauge_unique {H} (h : IsLogGauge (slit p x) x (scaled p x) H) :
    EqOn (gauge p x) H (slit p x) :=
  (gauge_spec p x).unique (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => aug_scaled ..) h
theorem deriv_gauge_ne {z} (hz : z ∈ slit p x) (hne : z ≠ x) :
    HasCoeffDerivAt (gauge p x) (coeff p z * gauge p x z -
      (z-x)⁻¹ • (gauge p x z * residue p x)) z := by
  have h := (gauge_spec p x).eqn z hz hne
  rw [scaled_eq_smul p x hne, smul_sub, smul_mul_assoc,
    inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h
  exact h
theorem deriv_gauge (hx : x ∈ poleDomain p) {z} (hz : z ∈ slit p x) :
    HasCoeffDerivAt (gauge p x) (coeff p z * gauge p x z) z := by
  intro l
  have hc : ∀ m, AnalyticOnNhd ℂ (fun z => coeff p z m) (slit p x) :=
    fun _ _ hw => analytic_coeff p (slit_subset p x hx hw) _
  have h := analytic_ext_except (x := x) (isOpen_slit p x)
    ((analytic_gauge p x l).deriv)
    (analytic_mul hc (analytic_gauge p x) l)
    (fun _ hw hn => by simpa [residue_eq_zero p x hx] using (deriv_gauge_ne p x hw hn l).deriv)
    z hz
  rw [← h]
  exact (analytic_gauge p x l z hz).differentiableAt.hasDerivAt
public def frame (z w : ℂ) : Words ℂ α :=
  gauge p x z * exp (w • residue p x)
theorem aug_frame {z} (hz : z ∈ slit p x) (w) : aug (frame p x z w) = 1 := by
  simp [frame, aug_gauge p x hz]
theorem frame_eq_gauge (hx : x ∈ poleDomain p) (z w) :
    frame p x z w = gauge p x z := by simp [frame, residue_eq_zero p x hx]
theorem frame_add (z w u) :
    frame p x z (w+u) = frame p x z w * exp (u • residue p x) := by
  simp [frame, exp_add_smul, mul_assoc]
theorem deriv_frame {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
    {z w : K → ℂ} {t : K} (hz : z t ∈ slit p x) (hne : z t ≠ x) {d : ℂ}
    (hd : HasDerivAt z d t) (hw : HasDerivAt w (d / (z t-x)) t) :
    HasCoeffDerivAt (fun u => frame p x (z u) (w u))
      ((d • coeff p (z t)) * frame p x (z t) (w t)) t := by
  apply HasCoeffDerivAt.frame (aug_residue p x) hw
  simpa only [smul_sub, smul_mul_assoc, smul_smul, div_eq_mul_inv] using
    (deriv_gauge_ne p x hz hne).comp hd
private theorem gauge_letter_deriv {z} (hz : z ∈ slit p x) (hne : z ≠ x) (i) :
    HasDerivAt (fun t => gauge p x t [i])
      (if x = p i then 0 else (z - p i)⁻¹) z := by
  have d := deriv_gauge_ne p x hz hne [i]
  rw [Series.sub_apply, Series.smul_apply, Series.mul_singleton, Series.mul_singleton,
    aug_gauge p x hz, residue_singleton] at d
  split
  · next hi => simpa [coeff, hi] using d
  · next hi => simpa [coeff, hi] using d
theorem gauge_letter {z} (hz : z ∈ slit p x) (i) :
    gauge p x z [i] = Complex.log ((z - p i)/(x - p i)) := by
  let f t := Complex.log ((t - p i)/(x - p i))
  have d (t) (ht : t ∈ slit p x) :
      HasDerivAt f (if x = p i then 0 else (t - p i)⁻¹) t := by
    unfold f
    split
    · next he => simp [he]; exact hasDerivAt_const ..
    · next he =>
        convert (((hasDerivAt_id' t).sub_const (p i)).div_const (x - p i)).clog (ht i he) using 1
        have := sub_ne_zero.mpr he
        field_simp
  have df : DifferentiableOn ℂ f (slit p x) :=
    fun t ht => (d t ht).differentiableAt.differentiableWithinAt
  have h := analytic_gauge p x [i]
  refine (isOpen_slit p x).eqOn_of_deriv_eq
    (connected_slit p x).isConnected.isPreconnected h.differentiableOn df
    (fun _ hw => analytic_ext_except (x := x) (isOpen_slit p x) h.deriv
      (df.analyticOnNhd (isOpen_slit p x)).deriv
      (fun t ht hn => (gauge_letter_deriv p x ht hn i).deriv.trans (d t ht).deriv.symm) _ hw)
    (mem_slit p x) ?_ hz
  simp [f]
theorem frame_letter {z} (hz : z ∈ slit p x) (w) (i) :
    frame p x z w [i] =
      if x = p i then w else Complex.log ((z - p i)/(x - p i)) := by
  rw [frame, Series.mul_singleton, aug_gauge p x hz, gauge_letter p x hz, aug_exp,
    exp_apply_singleton, Series.smul_apply, residue_singleton]
  by_cases h : x = p i <;> simp [h]
section
open Analytic
theorem pole_transport {s : Set ℂ} (hs : IsOpen s) (f d : ℂ → ℂ)
    (hf : ∀ z ∈ s, HasDerivAt f (d z) z)
    (F : ℂ → Words ℂ α)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F ((d z • coeff p (f z)) * F z) z)
    (φ : C(s, poleDomain p)) (hφ : ∀ z, (φ z : ℂ) = f z)
    {a b : s} (γ : πpath a b) :
    F b = poleHolonomy p .top (γ.map φ) * F a := by
  classical
  let ψ (z : ℂ) := if hz : z ∈ s then φ ⟨z, hz⟩ else φ a
  let g z := (ψ z : ℂ)
  have hg z (hz : z ∈ s) : g z = f z := by simp [g, ψ, hz, hφ]
  have dg z (hz : z ∈ s) : HasDerivAt g (d z) z :=
    (hf z hz).congr_of_eventuallyEq ((hs.eventually_mem hz).mono hg)
  have an : AnalyticOnNhd ℂ g s := DifferentiableOn.analyticOnNhd
    (fun z hz => (dg z hz).differentiableAt.differentiableWithinAt) hs
  have hp z (hz : z ∈ s) : HolAt ψ z :=
    regAt_subtype.mpr (holAt_iff.mpr (an z hz))
  have hplot : plotMap hp = φ := by
    apply ContinuousMap.ext
    rintro ⟨z, hz⟩
    exact dif_pos hz
  rw [← hplot]
  refine horizontal_transport hp hs (poleForm p) F he ?_ γ
  intro z hz
  convert h z hz using 1
  rw [coeff, ← letters_smul]
  congr 2
  funext i
  rw [poleForm_eval p i (hp z hz)]
  change deriv g z / (g z - p i) = _
  rw [(dg z hz).deriv, hg _ hz, div_eq_mul_inv]
theorem gauge_transport (hx : x ∈ poleDomain p)
    {a b : slit p x} (γ : πpath a b) :
    gauge p x b = poleHolonomy p .top (γ.map (.inclusion (slit_subset p x hx))) * gauge p x a :=
  pole_transport p (isOpen_slit p x) id (fun _ => 1)
    (fun z _ => hasDerivAt_id z)
    (gauge p x) (fun _ hz => aug_gauge p x hz)
    (fun _ hz => by rw [one_smul]; exact deriv_gauge p x hx hz)
    _ (fun _ => rfl) γ
end
end OAI.NumberTheory.Transcendence.Curves.Tangent
namespace OAI.NumberTheory.Transcendence.Curves
public abbrev Endpoint (k : Type*) [Field k] := k × kˣ
namespace Endpoint
variable {k k' : Type*} [Field k] [Field k']
open Classical in
public def gap (x : Endpoint k) (a : k) : k :=
  if x.1 = a then x.2 else x.1 - a
theorem gap_eq (x : Endpoint k) : gap x x.1 = x.2 := by simp [gap]
theorem gap_ne (x : Endpoint k) {a : k} (h : x.1 ≠ a) :
    gap x a = x.1 - a := if_neg h
theorem gap_nonzero (x : Endpoint k) (a : k) : gap x a ≠ 0 := by
  unfold gap
  split
  · exact x.2.ne_zero
  · exact sub_ne_zero.mpr ‹_›
public def map (σ : k →+* k') (x : Endpoint k) : Endpoint k' :=
  (σ x.1, Units.map σ.toMonoidHom x.2)
@[simp] theorem fst_map (σ : k →+* k') (x : Endpoint k) :
    (map σ x).1 = σ x.1 := rfl
@[simp] theorem snd_map (σ : k →+* k') (x : Endpoint k) :
    ((map σ x).2 : k') = σ x.2 := rfl
theorem gap_map (σ : k →+* k') (x : Endpoint k) (a : k) :
    gap (map σ x) (σ a) = σ (gap x a) := by
  by_cases h : x.1 = a
  · subst a; rw [gap_eq x]; simpa using gap_eq (map σ x)
  · rw [gap_ne _ (by exact σ.injective.ne h), gap_ne _ h]; simp
end Endpoint
namespace Tangent
open Set Series
variable {α : Type} (p : α ↪ ℂ) (x : Endpoint ℂ)
public structure Anchor where
  z : poleDomain p
  w : ℂ
  slit_mem : (z : ℂ) ∈ slit p x.1
  log_eq : x.1 ∈ poleDomain p ∨ (z : ℂ) - x.1 = Complex.exp w * x.2
public def Anchor.ordinary (hx : x.1 ∈ poleDomain p) : Anchor p x :=
  ⟨⟨_, hx⟩, 0, mem_slit p x.1, .inl hx⟩
public def Anchor.ofLog (z w : ℂ)
    (hz : z ∈ slit p x.1) (he : z - x.1 = Complex.exp w * x.2) :
    Anchor p x :=
  ⟨⟨z, ordinary_of_slit p x.1 hz (sub_ne_zero.mp (by rw [he]; simp))⟩, w, hz, .inr he⟩
public def ray (w : ℂ) := x.1 + Complex.exp w * x.2
theorem ray_sub (w : ℂ) : ray x w - x.1 = Complex.exp w * x.2 := by simp [ray]
theorem ray_ne (w : ℂ) : ray x w ≠ x.1 :=
  sub_ne_zero.mp (by rw [ray_sub]; simp)
theorem continuous_ray : Continuous (ray x) := by unfold ray; fun_prop
theorem deriv_ray (w) : HasDerivAt (ray x) (Complex.exp w * x.2) w :=
  ((Complex.hasDerivAt_exp w).mul_const _).const_add _
public def logDomain : Set ℂ := ray x ⁻¹' slit p x.1
public def rayMap : C(logDomain p x, poleDomain p) where
  toFun w := ⟨ray x w, ordinary_of_slit p x.1 w.prop (ray_ne x w)⟩
  continuous_toFun := Continuous.subtype_mk ((continuous_ray x).comp continuous_subtype_val) _
theorem mem_logDomain_shift {w : ℂ} (hw : w ∈ logDomain p x)
    {r : ℝ} (hr : r ≤ 0) :
    w + r ∈ logDomain p x := by
  have h1 : Real.exp r ≤ 1 := Real.exp_le_one_iff.mpr hr
  have h := starConvex_slit p x.1 (show ray x w ∈ slit p x.1 from hw)
    (sub_nonneg.mpr h1) (Real.exp_pos r).le (sub_add_cancel _ _)
  have he : (1 - Real.exp r) • x.1 + Real.exp r • ray x w = ray x (w + r) := by
    simp [ray, Complex.real_smul, Complex.exp_add]
    ring
  rwa [he] at h
variable [Finite α]
theorem isOpen_logDomain : IsOpen (logDomain p x) :=
  (isOpen_slit p x.1).preimage (continuous_ray x)
theorem connected_logDomain : IsPathConnected (logDomain p x) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_slit p x.1) _ (mem_slit p x.1)
  have hp : 0 < ‖(x.2 : ℂ)‖ := norm_pos_iff.mpr x.2.ne_zero
  let R := Real.log (ε/‖(x.2 : ℂ)‖)
  let s := {w : ℂ | w.re < R}
  have hs : s ⊆ logDomain p x := by
    intro w hw
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, ray_sub, norm_mul, Complex.norm_exp, ← lt_div_iff₀ hp]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mp hw
  have hc : Convex ℝ s := convex_halfSpace_lt Complex.reCLM.isLinear R
  have h0 : ((R : ℂ)-1) ∈ s := by simp [s]
  refine ⟨_, hs h0, fun w hw => ?_⟩
  let a := min (R-w.re-1) 0
  have ha : w+a ∈ s := by
    change (w + (a : ℂ)).re < R
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [show a ≤ R-w.re-1 from min_le_left _ _]
  refine (((hc.isPathConnected ⟨_, h0⟩).joinedIn _ h0 _ ha).mono hs).trans ?_
  have hj : JoinedIn (Iic (0 : ℝ)) a 0 :=
    ((convex_Iic 0).isPathConnected ⟨_, le_refl _⟩).joinedIn _ (min_le_right _ _) _ (le_refl (0:ℝ))
  have h := hj.map (f := fun t => w + t) (by fun_prop)
  rw [Complex.ofReal_zero, add_zero] at h
  exact h.mono (image_subset_iff.mpr (fun _ ht => mem_logDomain_shift p x hw ht))
theorem ray_transport {a b : logDomain p x} (γ : πpath a b) :
    frame p x.1 (ray x b) b =
      poleHolonomy p .top (γ.map (rayMap p x)) * frame p x.1 (ray x a) a :=
  pole_transport p (isOpen_logDomain p x) (ray x) (fun z => Complex.exp z * x.2)
    (fun z _ => deriv_ray x z) (fun w => frame p x.1 (ray x w) w)
    (fun z hz => aug_frame p x.1 hz z)
    (fun z hz => deriv_frame p x.1 (z := ray x) (t := z) (w := id)
      hz (ray_ne x z) (deriv_ray x z) (by
      rw [ray_sub, div_self (by simp)]
      exact hasDerivAt_id z))
    (rayMap p x) (fun _ => rfl) γ
public instance : Nonempty (Anchor p x) := by
  obtain ⟨w, hw⟩ := (connected_logDomain p x).nonempty
  exact ⟨Anchor.ofLog p x _ _ hw (ray_sub x w)⟩
namespace Anchor
variable {p x}
public def hol (a : Anchor p x) : Words ℂ α := frame p x.1 a.z a.w
@[simp] theorem aug_hol (a : Anchor p x) : aug a.hol = 1 :=
  aug_frame p x.1 a.slit_mem _
theorem unit (a : Anchor p x) : IsUnit a.hol :=
  Series.isUnit_iff.mpr (by simp)
@[simp] theorem hol_ordinary (hx : x.1 ∈ poleDomain p) :
    (ordinary p x hx).hol = 1 := by
  simp [hol, frame_eq_gauge p x.1 hx, ordinary]
theorem exp_single (a : Anchor p x) (i) :
    Complex.exp (a.hol [i]) = ((a.z : ℂ) - p i) / Endpoint.gap x (p i) := by
  rw [hol, frame_letter p x.1 a.slit_mem]
  split
  · next hi =>
      have he := a.log_eq.resolve_left (fun h => h ⟨i, hi.symm⟩)
      rw [← hi, Endpoint.gap_eq, he, mul_div_cancel_right₀ _ x.2.ne_zero]
  · next hi =>
      rw [Endpoint.gap_ne x hi, Complex.exp_log (Complex.slitPlane_ne_zero (a.slit_mem i hi))]
theorem transport (a b : Anchor p x) :
    ∃ γ : πpath a.z b.z, b.hol = poleHolonomy p .top γ * a.hol := by
  by_cases hx : x.1 ∈ poleDomain p
  · have := isPathConnected_iff_pathConnectedSpace.mp (connected_slit p x.1)
    let t (a : Anchor p x) : slit p x.1 := ⟨a.z, a.slit_mem⟩
    let γ : πpath (t a) (t b) := .mk (PathConnectedSpace.somePath _ _)
    refine ⟨γ.map (.inclusion (slit_subset p x.1 hx)), ?_⟩
    simp only [hol, frame_eq_gauge p x.1 hx]
    exact gauge_transport p x.1 hx γ
  · have := isPathConnected_iff_pathConnectedSpace.mp (connected_logDomain p x)
    have he (a : Anchor p x) : (a.z : ℂ) = ray x a.w :=
      by rw [ray, ← a.log_eq.resolve_left hx, add_sub_cancel]
    let t (a : Anchor p x) : logDomain p x :=
      ⟨a.w, show ray x a.w ∈ slit p x.1 by rw [← he]; exact a.slit_mem⟩
    let γ : πpath (t a) (t b) := .mk (PathConnectedSpace.somePath _ _)
    simp only [hol]
    rw [he, he]
    have he' (a : Anchor p x) : a.z = rayMap p x (t a) := Subtype.ext (he a)
    rw [he', he']
    exact ⟨_, ray_transport p x γ⟩
end Anchor
end Tangent
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Traverse ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Set Series Topology Filter Tangent
variable {α : Type} [Finite α]
public def IsTraverse (p : α ↪ ℂ) (x y : Endpoint ℂ) (V : Words ℂ α) : Prop :=
  ∃ (a : Anchor p x) (b : Anchor p y) (γ : πpath a.z b.z),
    b.hol * V = poleHolonomy p .top γ * a.hol
namespace IsTraverse
variable {p : α ↪ ℂ} {x y z : Endpoint ℂ} {V W : Words ℂ α}
theorem at_anchors (h : IsTraverse p x y V) (a : Anchor p x) (b : Anchor p y) :
    ∃ γ : πpath a.z b.z, b.hol * V = poleHolonomy p .top γ * a.hol := by
  obtain ⟨a', b', γ, e⟩ := h
  obtain ⟨α, hα⟩ := a.transport a'
  obtain ⟨β, hβ⟩ := b'.transport b
  refine ⟨(α.trans γ).trans β, ?_⟩
  rw [hβ, mul_assoc, e, hα]
  simp [poleHolonomy, holonomy_trans, mul_assoc]
theorem aug (h : IsTraverse p x y V) : Series.aug V = 1 := by
  obtain ⟨a, b, γ, e⟩ := h
  simpa [poleHolonomy] using congrArg Series.aug e
theorem unit (h : IsTraverse p x y V) : IsUnit V :=
  Series.isUnit_iff.mpr (by simp [h.aug])
theorem mul (h : IsTraverse p y z W) (k : IsTraverse p x y V) :
    IsTraverse p x z (W * V) := by
  obtain ⟨b, c, β, e⟩ := h
  inhabit Anchor p x
  obtain ⟨α, g⟩ := k.at_anchors default b
  refine ⟨_, c, α.trans β, ?_⟩
  rw [← mul_assoc, e, mul_assoc, g]
  rw [poleHolonomy, poleHolonomy, poleHolonomy, holonomy_trans, mul_assoc]
theorem refl (p : α ↪ ℂ) (x : Endpoint ℂ) : IsTraverse p x x 1 := by
  inhabit Anchor p x
  exact ⟨default, default, .refl _, by simp [poleHolonomy]⟩
theorem inverse (h : IsTraverse p x y V) : IsTraverse p y x (Ring.inverse V) := by
  have hu := h.unit
  obtain ⟨a, b, γ, e⟩ := h
  refine ⟨b, a, γ.symm, hu.mul_right_cancel ?_⟩
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one, mul_assoc, e, ← mul_assoc]
  simp [poleHolonomy, ← holonomy_trans]
theorem anchors_iff (a : Anchor p x) (b : Anchor p y) :
    IsTraverse p x y V ↔
      ∃ γ : πpath a.z b.z, V = Ring.inverse b.hol * poleHolonomy p .top γ * a.hol := by
  constructor
  · intro h
    obtain ⟨γ, e⟩ := h.at_anchors a b
    exact ⟨γ, by rw [mul_assoc, ← e, ← mul_assoc, Ring.inverse_mul_cancel _ b.unit, one_mul]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨a, b, γ, by rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ b.unit, one_mul]⟩
theorem ordinary_iff (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p) :
    IsTraverse p x y V ↔
      ∃ γ : πpath (⟨x.1, hx⟩ : poleDomain p) ⟨y.1, hy⟩, poleHolonomy p .top γ = V := by
  rw [anchors_iff (.ordinary p x hx) (.ordinary p y hy)]
  simp only [Anchor.hol_ordinary, Ring.inverse_one, one_mul, mul_one]
  exact exists_congr (fun _ => eq_comm)
theorem exists_traverse (p : α ↪ ℂ) (x y : Endpoint ℂ) :
    ∃ V, IsTraverse p x y V := by
  inhabit Anchor p x
  inhabit Anchor p y
  exact ⟨_, (anchors_iff default default).mpr ⟨.mk (PathConnectedSpace.somePath _ _), rfl⟩⟩
theorem of_anchors (a : Anchor p x) (b : Anchor p y) (he : a.z = b.z)
    (h : b.hol * V = a.hol) : IsTraverse p x y V := by
  refine ⟨a, b, (.refl b.z : πpath b.z b.z).cast he rfl, ?_⟩
  have h1 {u v : poleDomain p} (e : u = v) :
      poleHolonomy p .top ((.refl v : πpath v v).cast e rfl) = 1 := by
    subst v; simp [poleHolonomy]
  rw [h1, one_mul, h]
theorem anchor (a : Anchor p x) (he : (a.z : ℂ) = y.1) : IsTraverse p x y a.hol :=
  of_anchors a (.ordinary p y (he ▸ a.z.property)) (Subtype.ext he) (by simp)
theorem change_direction (p : α ↪ ℂ) (x y : Endpoint ℂ) (h : x.1 = y.1)
    (d : ℂ) (he : (y.2 : ℂ) = Complex.exp d * x.2) :
    IsTraverse p x y (exp (d • residue p x.1)) := by
  inhabit Anchor p y
  let b : Anchor p y := default
  let a : Anchor p x := ⟨b.z, b.w+d, by rw [h]; exact b.slit_mem, by
    rw [h, Complex.exp_add, mul_assoc, ← he]
    exact b.log_eq⟩
  exact of_anchors a b rfl (by simp [Anchor.hol, a, h, frame_add])
theorem inertia (p : α ↪ ℂ) (x : Endpoint ℂ) (i : α) (hx : x.1 = p i) :
    IsTraverse p x x (exp (tatePeriod • X i)) := by
  rw [← residue_eq_X p x.1 i hx]
  exact change_direction _ _ _ rfl _ (by rw [tatePeriod, Complex.exp_two_pi_mul_I, one_mul])
theorem exp_single (h : IsTraverse p x y V) (i) :
    Complex.exp (V [i]) = Endpoint.gap y (p i) / Endpoint.gap x (p i) := by
  have hv := h.aug
  obtain ⟨a, b, γ, e⟩ := h
  have ee := congrArg (fun f : Words ℂ α => f [i]) e
  simp only [Series.mul_singleton, a.aug_hol, b.aug_hol, hv, poleHolonomy,
    aug_holonomy, mul_one, one_mul] at ee
  rw [holonomy_apply _ _ (by simp)] at ee
  simp only [List.map_cons, List.map_nil] at ee
  rw [eq_sub_of_add_eq ee, Complex.exp_sub, Complex.exp_add,
    exp_single_pole, a.exp_single, b.exp_single]
  have ha := sub_ne_zero.mpr (ne_pole p a.z i)
  have hb := sub_ne_zero.mpr (ne_pole p b.z i)
  have hx := Endpoint.gap_nonzero x (p i)
  have hy := Endpoint.gap_nonzero y (p i)
  field_simp
end IsTraverse
namespace IsShuffle
section
variable {β : Type*}
theorem of_poly {P : Words (Polynomial ℂ) β}
    (h : {z | IsShuffle (Series.map (Polynomial.evalRingHom z) P)}.Infinite)
    (z : ℂ) :
    IsShuffle (Series.map (Polynomial.evalRingHom z) P) := by
  have hP : IsShuffle P := by
    constructor
    · refine Polynomial.eq_of_infinite_eval_eq _ _ (h.mono ?_)
      intro t ht
      change IsShuffle _ at ht
      simpa using ht.nil
    · intro u v
      refine Polynomial.eq_of_infinite_eval_eq _ _ (h.mono ?_)
      intro t ht
      change IsShuffle _ at ht
      let φ := Polynomial.evalRingHom t
      change φ _ = φ _
      rw [map_shuffleSum, map_mul]
      simp_rw [← map_apply]
      exact ht.shuffle u v
  have e : (Series.map (Polynomial.evalRingHom z) P).get =
      fun l => (Polynomial.evalRingHom z) (P l) :=
    funext (map_apply _ P)
  rw [e]
  exact hP.map _
theorem of_tendsto {T : Type*} {p : Filter T} [p.NeBot] {f : T → Words ℂ β} {g}
    (hf : Tendsto f p (𝓝 g)) (h : ∀ᶠ t in p, IsShuffle (f t)) :
    IsShuffle g := by
  have he := Series.tendsto_iff.mp hf
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (he []) tendsto_const_nhds
    (h.mono (fun _ ht => ht.nil)), fun u v => ?_⟩
  have hs : Tendsto (fun t => shuffleSum (f t) u v) p (𝓝 (shuffleSum g u v)) := by
    unfold shuffleSum
    induction shuffles u v with
    | nil => exact tendsto_const_nhds
    | cons a _ ih =>
      simpa only [List.map_cons, List.sum_cons] using (he a).add ih
  exact tendsto_nhds_unique_of_eventuallyEq hs ((he u).mul (he v))
    (h.mono (fun _ ht => ht.shuffle u v))
end
end IsShuffle
namespace Series
theorem tendsto_inverse_of_aug_one {β R T : Type*} {b : Bound}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {p : Filter T} {f : T → Series R β b} {g}
    (hf : Tendsto f p (𝓝 g)) (ha : ∀ᶠ t in p, aug (f t) = 1) (hg : aug g = 1) :
    Tendsto (fun t => Ring.inverse (f t)) p (𝓝 (Ring.inverse g)) := by
  have hc : ContinuousOn (Ring.inverse : Series R β b → _) {v | aug v = 1} :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_inverse_of_aug_one continuous_subtype_val (fun v => v.prop))
  exact (hc g hg).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hf, ha⟩)
end Series
namespace IsTraverse
variable {p : α ↪ ℂ} {x y : Endpoint ℂ} {V : Words ℂ α}
private theorem trim_shuffle (h : IsTraverse p x y V) (z v : ℂ)
    (hz : z ∈ slit p x.1) (hv : v ∈ slit p y.1)
    (hi : {w | z-x.1 = Complex.exp w * x.2 ∧ v-y.1 = Complex.exp w * y.2}.Infinite) :
    IsShuffle (gauge p y.1 v * V * Ring.inverse (gauge p x.1 z) : Words ℂ α) := by
  let P : Words (Polynomial ℂ) α :=
    Series.map Polynomial.C (gauge p y.1 v) * expPoly (residue p y.1) *
      Series.map Polynomial.C V * expPoly (-residue p x.1) *
      Series.map Polynomial.C (Ring.inverse (gauge p x.1 z))
  have hi' : {w | IsShuffle (Series.map (Polynomial.evalRingHom w) P)}.Infinite := by
    apply hi.mono
    rintro w ⟨hx, hy⟩
    obtain ⟨γ, e⟩ := h.at_anchors (.ofLog p x z w hz hx) (.ofLog p y v w hv hy)
    change frame p y.1 v w * V = _ * frame p x.1 z w at e
    have he : Series.map (Polynomial.evalRingHom w) P = poleHolonomy p .top γ := by
      simp only [P, map_mul, eval_map_C, eval_expPoly, smul_neg]
      unfold frame at e
      rw [e]
      have hu : IsUnit (Tangent.gauge p x.1 z) :=
        Series.isUnit_iff.mpr (by rw [aug_gauge p x.1 hz]; exact isUnit_one)
      rw [← mul_assoc _ _ (exp _), mul_assoc _ (exp _) (exp _),
        ← exp_add (Commute.refl (w • residue p x.1)).neg_right, add_neg_cancel, exp_zero, mul_one,
        mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    rw [mem_ofPred, he]
    exact holonomy_shuffle ..
  simpa [P, eval_map_C] using IsShuffle.of_poly hi' 0
theorem shuffle (h : IsTraverse p x y V) : IsShuffle V := by
  let L := 𝓝[≠] (0 : ℂ)
  let z (x : Endpoint ℂ) (t : ℂ) := x.1 + t * x.2
  let g (x : Endpoint ℂ) (t : ℂ) := Tangent.gauge p x.1 (z x t)
  have hz (x) : Tendsto (z x) L (𝓝 x.1) := by
    have hc : Continuous (z x) := by unfold z; fun_prop
    simpa [z] using (hc.tendsto 0).mono_left (show L ≤ _ from nhdsWithin_le_nhds)
  have hs (x) : ∀ᶠ t in L, z x t ∈ slit p x.1 :=
    (hz x).eventually ((isOpen_slit p _).eventually_mem (mem_slit p _))
  have hg (x) : Tendsto (g x) L (𝓝 1) := by
    rw [← gauge_center p x.1]
    exact Series.tendsto_iff.mpr fun l =>
      (analytic_gauge p _ l _ (mem_slit p _)).continuousAt.tendsto.comp (hz x)
  have hf : Tendsto (fun t => g y t * V * Ring.inverse (g x t)) L (𝓝 V) := by
    simpa using ((hg y).mul_const V).mul (tendsto_inverse_of_aug_one (hg x)
      ((hs x).mono fun _ => aug_gauge p x.1) (by simp))
  apply IsShuffle.of_tendsto hf
  have ht : ∀ᶠ t in L, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hs x, hs y, ht] with t hx hy h0
  apply trim_shuffle h (z x t) (z y t) hx hy
  let d (n : ℕ) := Complex.log t + n * tatePeriod
  have hd : Function.Injective d := fun _ _ he =>
    Nat.cast_injective (mul_right_cancel₀ tatePeriod_ne_zero (add_left_cancel he))
  apply (Set.infinite_range_of_injective hd).mono
  rintro _ ⟨n, rfl⟩
  have he : Complex.exp (d n) = t := by
    unfold d
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_nat_mul,
      tatePeriod, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  simp [z, he]
theorem antipode (h : IsTraverse p x y V) : IsTraverse p y x (Series.antipode V) :=
  h.shuffle.inverse_eq_antipode ▸ h.inverse
end IsTraverse
public def PathRat (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) :
    Submodule ℚ (TWords ℂ α n) :=
  Submodule.span ℚ (trunc (Bound.le_top _) '' {V | IsTraverse p x y V})
theorem IsTraverse.mem {p : α ↪ ℂ} {x y : Endpoint ℂ} {V}
    (h : IsTraverse p x y V) (n : ℕ) :
    trunc (Bound.le_top _) V ∈ PathRat p x y n :=
  Submodule.subset_span ⟨V, h, rfl⟩
namespace PathRat
variable {p : α ↪ ℂ} {x y z : Endpoint ℂ} {n : ℕ} {v : TWords ℂ α n}
theorem le_iff {W : Submodule ℚ (TWords ℂ α n)} :
    PathRat p x y n ≤ W ↔
      ∀ V, IsTraverse p x y V → trunc (Bound.le_top _) V ∈ W := by
  rw [PathRat, Submodule.span_le]
  exact Set.image_subset_iff
theorem induction {P : TWords ℂ α n → Prop}
    (traverse : ∀ V, IsTraverse p x y V → P (trunc (Bound.le_top _) V))
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : ℚ) a, P a → P (r • a))
    (hv : v ∈ PathRat p x y n) : P v := by
  let W : Submodule ℚ (TWords ℂ α n) :=
    { carrier := {a | P a}, zero_mem' := zero,
      add_mem' := add _ _, smul_mem' := fun _ _ h => smul _ _ h }
  exact (le_iff (W := W)).mpr traverse hv
theorem mul_mem {w : TWords ℂ α n}
    (hw : w ∈ PathRat p y z n) (hv : v ∈ PathRat p x y n) :
    w * v ∈ PathRat p x z n := by
  refine PathRat.induction (P := fun w => w * v ∈ PathRat p x z n) ?_ ?_ ?_ ?_ hw
  · intro W hW
    refine PathRat.induction (P := fun v => trunc (Bound.le_top _) W * v ∈ PathRat p x z n) ?_ ?_ ?_ ?_ hv
    · intro V hV
      rw [← map_mul]
      exact (hW.mul hV).mem n
    · simp
    · intro _ _ ha hb; rw [mul_add]; exact add_mem ha hb
    · intro r _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  · simp
  · intro _ _ ha hb; rw [add_mul]; exact add_mem ha hb
  · intro r _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
theorem one_mem (p : α ↪ ℂ) (x : Endpoint ℂ) (n) :
    (1 : TWords ℂ α n) ∈ PathRat p x x n := by
  simpa using (IsTraverse.refl p x).mem n
theorem antipode_mem (h : v ∈ PathRat p x y n) :
    antipode v ∈ PathRat p y x n := by
  refine PathRat.induction (P := fun v => antipode v ∈ PathRat p y x n) ?_ ?_ ?_ ?_ h
  · intro V hV
    rw [← trunc_antipode]
    exact hV.antipode.mem n
  · simp
  · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro r _ ha; rw [map_rat_smul]; exact Submodule.smul_mem _ _ ha
theorem trunc_eq {m : ℕ} (h : Bound.fin n ≤ .fin m) :
    (PathRat p x y m).map ((trunc h).toLinearMap.restrictScalars ℚ) = PathRat p x y n := by
  rw [PathRat, Submodule.map_span, Set.image_image, PathRat]
  congr 2
  exact funext fun _ => trunc_trunc h (Bound.le_top _) _
theorem trunc_mem {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (hv : v ∈ PathRat p x y n) :
    trunc h v ∈ PathRat p x y m := by
  rw [← trunc_eq h]
  exact ⟨v, hv, rfl⟩
public def loops (p : α ↪ ℂ) (x : Endpoint ℂ) (n : ℕ) : Subalgebra ℚ (TWords ℂ α n) :=
  Submodule.toSubalgebra (PathRat p x x n) (one_mem p x n) (fun _ _ => mul_mem)
@[simp] theorem mem_loops : v ∈ loops p x n ↔ v ∈ PathRat p x x n := Iff.rfl
theorem log_mem (h : v ∈ PathRat p x x n) (hv : aug v = 1) :
    log v ∈ PathRat p x x n := by
  rw [Series.log, univariate_fin, pos_of_aug_one hv]
  apply Submodule.sum_mem
  intro i _
  change (algebraMap ℚ ℂ _ • _) ∈ _
  rw [algebraMap_smul]
  exact (loops p x n).toSubmodule.smul_mem _ (pow_mem (sub_mem (mem_loops.mpr h) (loops p x n).one_mem) _)
theorem exp_mem (h : v ∈ PathRat p x x n) (hv : aug v = 0) :
    exp v ∈ PathRat p x x n := by
  rw [Series.exp, univariate_fin, pos_of_aug_zero hv]
  apply Submodule.sum_mem
  intro i _
  change (algebraMap ℚ ℂ _ • _) ∈ _
  rw [algebraMap_smul]
  exact (loops p x n).toSubmodule.smul_mem _ (pow_mem (mem_loops.mpr h) _)
theorem inertia_mem (p : α ↪ ℂ) (x : Endpoint ℂ) (n : ℕ) (i) (hx : x.1 = p i) :
    (tatePeriod • X i : TWords ℂ α n) ∈ PathRat p x x n := by
  have h := (IsTraverse.inertia p x i hx).mem n
  rw [trunc_exp, map_smul, trunc_X] at h
  simpa using log_mem h (by simp)
theorem inverse_mem (h : v ∈ PathRat p x y n) (hv : aug v = 1) :
    Ring.inverse v ∈ PathRat p y x n := by
  obtain ⟨W, hW⟩ := IsTraverse.exists_traverse p y x
  let w : TWords ℂ α n := trunc (Bound.le_top _) W
  have hw : w ∈ PathRat p y x n := hW.mem n
  have e : aug (w * v) = 1 := by simp [w, hv, hW.aug]
  have hu := log_mem (mul_mem hw h) e
  have hm := mul_mem (exp_mem (neg_mem hu) (by simp)) hw
  have he : exp (-log (w * v)) * w = Ring.inverse v := by
    have h1 : IsUnit v := Series.isUnit_iff.mpr (by simp [hv])
    have h2 : IsUnit (w * v) := Series.isUnit_iff.mpr (by simp [e])
    apply h1.mul_right_cancel
    rw [mul_assoc, ← inverse_exp, exp_log e, Ring.inverse_mul_cancel _ h1,
      Ring.inverse_mul_cancel _ h2]
  rwa [he] at hm
theorem ordinary (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p) (n) :
    PathRat p x y n = ordinaryRat p ⟨x.1, hx⟩ ⟨y.1, hy⟩ n := by
  unfold PathRat ordinaryRat
  congr 1
  ext
  simp [IsTraverse.ordinary_iff hx hy, poleHolonomy]
theorem at_anchors (a : Anchor p x) (b : Anchor p y) (n) :
    PathRat p x y n = Submodule.span ℚ (range (fun γ : πpath a.z b.z =>
      trunc (Bound.le_top _) (Ring.inverse b.hol) * poleHolonomy p (.fin n) γ *
        trunc (Bound.le_top _) a.hol)) := by
  unfold PathRat
  congr 1
  ext
  simp [IsTraverse.anchors_iff a b, poleHolonomy]
end PathRat
open MixedTate
variable [DecidableEq α]
theorem exists_pathMatrix [FreeLine] (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) :
    ∃ P, IsWordMatrix (PathRat p x y n) P := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Anchor p x))
  obtain ⟨b⟩ := (inferInstance : Nonempty (Anchor p y))
  rw [PathRat.at_anchors a b n]
  exact exists_adjusted_matrix p _ _ _ _ (by simp) (by simp)
open Classical in
public def pathMatrix (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) : TMatrix (Word α n) where
  deg w := w.val.length
  P := if h : ∃ P, IsWordMatrix (PathRat p x y n) P then h.choose.P
    else gradeUnit (fun w => w.val.length) tatePeriodUnit
  triangular := by
    split
    · next h =>
        rw [← funext h.choose_spec.deg]
        exact h.choose.triangular
    · exact TriDeg.grade tatePeriodUnit
@[simp] theorem pathMatrix_deg (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) (w) :
    (pathMatrix p x y n).deg w = w.val.length := rfl
theorem pathMatrix_spec [FreeLine] (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) :
    IsWordMatrix (PathRat p x y n) (pathMatrix p x y n) := by
  have h := exists_pathMatrix p x y n
  have he : pathMatrix p x y n = h.choose := by
    exact TMatrix.ext (funext h.choose_spec.deg).symm (dif_pos h)
  rw [he]
  exact h.choose_spec
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Affine ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves
open Tangent Analytic Series
public def poleAffine {k : Type*} [Field k] (c : kˣ) (d : k) (x : Endpoint k) : Endpoint k :=
  (c * x.1 + d, c * x.2)
namespace Tangent
variable {α β : Type} {p : α ↪ ℂ} {q : β ↪ ℂ} {j : β → α} {c : ℂˣ} {d : ℂ}
  (h : ∀ i, q i = c * p (j i) + d)
include h
theorem affine_mem {z} (hz : z ∈ poleDomain p) :
    (c : ℂ) * z + d ∈ poleDomain q := by
  rw [mem_poleDomain] at hz ⊢
  intro i
  rw [h]
  exact fun he => hz _ (mul_left_cancel₀ c.ne_zero (add_right_cancel he))
public def affineMap (h : ∀ i, q i = c * p (j i) + d) :
    C(poleDomain p, poleDomain q) where
  toFun z := ⟨c * (z:ℂ) + d, affine_mem h z.prop⟩
  continuous_toFun := by fun_prop
theorem hol_affineMap (z) : HolAt (affineMap h) z :=
  regAt_subtype.mpr ((regAt_const.mul regAt_subtype_val).add regAt_const)
theorem poleForm_affine (i) :
    OneForm.pull _ (hol_affineMap h) (poleForm q i) = poleForm p (j i) := by
  apply OneForm.ext; intro f z hf
  rw [OneForm.pull_eval _ _ _ hf, poleForm_eval _ _ hf,
    poleForm_eval _ _ ((hol_affineMap h _).comp hf)]
  let g (z) := (f z : ℂ)
  change deriv (fun z => c * g z + d) z / (c * g z + d - q i) = _
  have dg : DifferentiableAt ℂ g z :=
    (regAt_subtype_val.comp hf).analyticAt.differentiableAt
  rw [h, add_sub_add_right_eq_sub, ← mul_sub, deriv_add_const, deriv_const_mul _ dg,
    mul_div_mul_left _ _ c.ne_zero]
theorem affine_slit {x z} (hz : z ∈ slit p x) :
    (c : ℂ) * z + d ∈ slit q (c * x + d) := by
  intro i hi
  have hi' : x ≠ p (j i) := fun he => hi (by rw [he, h])
  rw [h, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ c.ne_zero]
  exact hz _ hi'
theorem affine_scaled (x z) :
    scaled q (c * x + d) (c * z + d) = relabel j (scaled p x z) := by
  rw [scaled, scaled, relabel_letters]
  congr 1
  funext i
  simp [h, c.ne_zero, ← mul_sub, mul_div_mul_left _ _ c.ne_zero]
theorem affine_residue (x) :
    residue q (c * x + d) = relabel j (residue p x) := affine_scaled h x x
variable [Finite α] [Finite β]
theorem affine_poleHolonomy {x y : poleDomain p} (γ : πpath x y) (b : Bound) :
    poleHolonomy q b (γ.map (affineMap h)) = relabel j (poleHolonomy p b γ) := by
  unfold poleHolonomy
  rw [holonomy_map _ _ _ _ (hol_affineMap h)]
  simp_rw [poleForm_affine h]
  refine Series.ext fun l hl => ?_
  rw [holonomy_apply _ _ hl, relabel_apply, holonomy_apply _ _ (by simpa),
    List.map_map]
  rfl
theorem affine_gauge {x z} (hz : z ∈ slit p x) :
    gauge q (c * x + d) (c * z + d) = relabel j (gauge p x z) := by
  let A z := relabel j (scaled p x z)
  have h₁ : IsLogGauge (slit p x) x A (fun z => relabel j (gauge p x z)) :=
    { analytic l := by simp_rw [relabel_apply]; exact analytic_gauge p x _
      center := by simp
      eqn z hz hn := by
        simpa [A] using ((gauge_spec p x).eqn z hz hn).relabel j }
  have h₂ : IsLogGauge (slit p x) x A
      (fun z => gauge q (c * x + d) (c * z + d)) := by
    constructor
    · exact fun l z hz =>
        (analytic_gauge q _ l _ (affine_slit h hz)).comp
          (f := fun z => c * z + d)
          ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
    · simp
    · intro z hz hn
      have he : (c : ℂ) * z + d ≠ c * x + d := by simp [c.ne_zero, hn]
      have ds : HasDerivAt (fun z => c * z + d) (c : ℂ) z := by
        simpa using ((hasDerivAt_id' z).const_mul (c:ℂ)).add_const d
      have g := ((gauge_spec q _).eqn _ (affine_slit h hz) he).comp
        (a := fun z => c * z + d) ds
      rw [add_sub_add_right_eq_sub, ← mul_sub, mul_inv, smul_smul, mul_inv_cancel_left₀ c.ne_zero,
        affine_scaled h, affine_scaled h] at g
      exact g
  exact h₂.unique (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => by simp [A]) h₁ hz
theorem affine_frame {x z} (hz : z ∈ slit p x) (w) :
    frame q (c * x + d) (c * z + d) w = relabel j (frame p x z w) := by
  simp [frame, affine_gauge h hz, affine_residue h]
end Tangent
section
variable {α β : Type} [Finite α] [Finite β] {p : α ↪ ℂ} {q : β ↪ ℂ}
  {x y : Endpoint ℂ}
theorem IsTraverse.affine {V} (hv : IsTraverse p x y V)
    (j : β → α) (c : ℂˣ) (d : ℂ) (h : ∀ i, q i = c * p (j i) + d) :
    IsTraverse q (poleAffine c d x) (poleAffine c d y) (relabel j V) := by
  let f {x} (a : Anchor p x) : Anchor q (poleAffine c d x) :=
    ⟨affineMap h a.z, a.w, affine_slit h a.slit_mem, by
      rcases a.log_eq with hx|he
      · left; exact affine_mem h hx
      · right
        change c * (a.z:ℂ) + d - (c * x.1 + d) = Complex.exp a.w * ((c:ℂ) * x.2)
        rw [add_sub_add_right_eq_sub, ← mul_sub, he]
        ring⟩
  have hf {x} (a : Anchor p x) : (f a).hol = relabel j a.hol :=
    affine_frame h a.slit_mem _
  obtain ⟨a, b, γ, e⟩ := hv
  refine ⟨f a, f b, γ.map (affineMap h), ?_⟩
  rw [hf, hf, affine_poleHolonomy, ← map_mul, ← map_mul, e]
theorem PathRat.affine_mem {n v} (hv : v ∈ PathRat p x y n)
    (j : β → α) (c : ℂˣ) (d : ℂ) (h : ∀ i, q i = c * p (j i) + d) :
    relabel j v ∈ PathRat q (poleAffine c d x) (poleAffine c d y) n := by
  refine PathRat.induction (P := fun v => relabel j v ∈ PathRat q (poleAffine c d x) (poleAffine c d y) n) ?_ ?_ ?_ ?_ hv
  · intro V hV
    rw [← trunc_relabel]
    exact (hV.affine j c d h).mem _
  · simp
  · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro r _ ha; rw [map_rat_smul]; exact Submodule.smul_mem _ _ ha
theorem PathRat.relabel_mem {n v} (hv : v ∈ PathRat p x y n)
    (j : β → α) (h : ∀ i, q i = p (j i)) :
    relabel j v ∈ PathRat q x y n := by
  simpa [poleAffine] using PathRat.affine_mem (q := q) hv j 1 0 (by simp [h])
end
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.Integrals.Straight ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Tangent
open Set Series Topology Filter
variable {α : Type} (p : α ↪ ℂ)
public def Clear : Prop := ∀ t : ℝ, t ∈ Ioo 0 1 → (t : ℂ) ∈ poleDomain p
section
variable {p} (hp : Clear p) {t : ℝ} (ht : t ∈ Ioo 0 1)
include hp ht
theorem Clear.slit (x : ℝ) (hx : x ∈ Icc 0 1) :
    (t : ℂ) ∈ Tangent.slit p x := by
  apply slit_of_segment
  intro i hi
  rw [segment_eq_image]
  rintro ⟨u, hu, e⟩
  have hu' : 0 < u := hu.1.lt_of_ne (by rintro rfl; exact hi (by simpa using e))
  have hs : (1-u)*x+u*t ∈ Ioo 0 1 :=
    ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) hx.1) (mul_pos hu' ht.1), by
      nlinarith [hx.2, hu.2, mul_pos hu' (sub_pos.mpr ht.2)]⟩
  exact hp _ hs ⟨i, by simpa [Complex.real_smul] using e.symm⟩
theorem Clear.slit_zero : (t : ℂ) ∈ Tangent.slit p 0 := by
  simpa using hp.slit ht 0 (by simp)
theorem Clear.slit_one : (t : ℂ) ∈ Tangent.slit p 1 := by
  simpa using hp.slit ht 1 (by simp)
end
variable [Finite α]
public def forward (t : ℝ) : Words ℂ α :=
  frame p 0 t (Real.log t)
public def backward (t : ℝ) : Words ℂ α :=
  frame p 1 t (Real.log (1-t))
public def straight : Words ℂ α :=
  Ring.inverse (backward p (1/2)) * forward p (1/2)
variable {p} (hp : Clear p)
section
variable {t : ℝ} (ht : t ∈ Ioo 0 1)
include hp ht
theorem traverse_forward :
    IsTraverse p (0, 1) (t, 1) (forward p t) :=
  IsTraverse.anchor (.ofLog p (0, 1) _ (Real.log t) (hp.slit_zero ht) (by
    simp [← Complex.ofReal_exp, Real.exp_log ht.1])) rfl
theorem traverse_backward :
    IsTraverse p (1, -1) (t, 1) (backward p t) :=
  IsTraverse.anchor (.ofLog p (1, -1) _ (Real.log (1-t)) (hp.slit_one ht) (by
    simp [← Complex.ofReal_exp, Real.exp_log (sub_pos.mpr ht.2)])) rfl
theorem forward_deriv :
    HasCoeffDerivAt (forward p) (Tangent.coeff p t * forward p t) t := by
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  unfold forward
  simpa using deriv_frame p 0 (z := Complex.ofReal) (w := fun t => Real.log t)
    (hp.slit_zero ht) h0 ((hasDerivAt_id' t).ofReal_comp)
    (by simpa using (Real.hasDerivAt_log ht.1.ne').ofReal_comp)
theorem backward_deriv :
    HasCoeffDerivAt (backward p) (Tangent.coeff p t * backward p t) t := by
  have h1 : (t : ℂ) ≠ 1 := by exact_mod_cast ht.2.ne
  have hl := ((hasDerivAt_id' t).const_sub 1).log (sub_ne_zero.mpr ht.2.ne')
  unfold backward
  simpa using deriv_frame p 1 (z := Complex.ofReal) (w := fun t => Real.log (1-t))
    (hp.slit_one ht) h1 ((hasDerivAt_id' t).ofReal_comp)
    (by convert hl.ofReal_comp using 1; push_cast; rw [neg_div, ← div_neg, neg_sub])
theorem forward_deriv_cons (i l) :
    HasDerivAt (fun t => forward p t (i::l)) (forward p t l / (t - p i : ℂ)) t := by
  have h := forward_deriv hp ht (i::l)
  rw [Tangent.coeff, letters_mul _ _ _ _ (by simp)] at h
  simpa [div_eq_inv_mul] using h
theorem forward_letter (i) (h : p i = 0) :
    forward p t [i] = Real.log t := by
  rw [forward, frame_letter p 0 (hp.slit_zero ht), if_pos h.symm]
end
private theorem half_mem : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
include hp
theorem traverse_straight :
    IsTraverse p (0, 1) (1, -1) (straight p) :=
  (traverse_backward hp half_mem).inverse.mul (traverse_forward hp half_mem)
theorem shuffle_straight : IsShuffle (straight p) :=
  (traverse_straight hp).shuffle
theorem connection {t : ℝ} (ht : t ∈ Ioo 0 1) :
    forward p t = backward p t * straight p := by
  refine ode_unique (g := fun t => backward p t * straight p)
    isOpen_Ioo isPreconnected_Ioo half_mem ?_ (fun t => Tangent.coeff p t)
    (fun _ _ => by simp) (fun t ht => forward_deriv hp ht) ?_ ht
  · rw [straight, ← mul_assoc, Ring.mul_inverse_cancel _ (traverse_backward hp half_mem).unit, one_mul]
  · intro t ht
    rw [← mul_assoc]
    exact (backward_deriv hp ht).mul_const _
theorem straight_letter (i) (hi : p i = 0 ∨ p i = 1) :
    straight p [i] = 0 := by
  have eq := congrArg (fun v : Words ℂ α => v [i]) (connection hp half_mem)
  simp only [Series.mul_singleton, (traverse_straight hp).aug,
    (traverse_backward hp half_mem).aug, mul_one, one_mul] at eq
  have he : forward p (1/2) [i] = backward p (1/2) [i] := by
    rw [forward, backward, frame_letter p 0 (hp.slit_zero half_mem),
      frame_letter p 1 (hp.slit_one half_mem)]
    rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num,
      Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 1/2)]
    rcases hi with h|h <;> rw [h] <;> norm_num
  rw [he] at eq
  exact (add_eq_right.mp eq.symm)
theorem half_symm (j : α → α) (h : ∀ i, p i = 1 - p (j i)) :
    relabel j (forward p (1/2)) = backward p (1/2) ∧
    relabel j (backward p (1/2)) = forward p (1/2) := by
  have ha : ∀ i, p i = ((-1 : ℂˣ) : ℂ) * p (j i) + 1 := by
    intro i; rw [h i]; simp [sub_eq_add_neg, add_comm]
  constructor
  · rw [forward, backward, ← affine_frame ha (hp.slit_zero half_mem)]
    norm_num
  · rw [forward, backward, ← affine_frame ha (hp.slit_one half_mem)]
    norm_num
theorem straight_dual (j : α → α) (h : ∀ i, p i = 1 - p (j i)) :
    straight p = antipode (relabel j (straight p)) := by
  obtain ⟨e, f⟩ := half_symm hp j h
  rw [straight, (traverse_backward hp half_mem).shuffle.inverse_eq_antipode,
    map_mul, relabel_antipode, e, f, antipode_mul, antipode_antipode]
omit hp
theorem tendsto_poly_log (P : Polynomial ℂ) :
    Tendsto (fun t : ℝ => P.eval (Real.log t : ℂ) * t) (𝓝[>] 0) (𝓝 0) := by
  have hn (n : ℕ) : Tendsto (fun t : ℝ => (Real.log t : ℂ)^n * t) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have h' := (Complex.continuous_ofReal.tendsto _).comp (h.const_mul ((-1)^n))
    rw [mul_zero, Complex.ofReal_zero] at h'
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Real.exp_log (show 0 < t from ht), ← mul_assoc, ← mul_pow]
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  simpa using tendsto_finsetSum (Finset.range (P.natDegree+1))
    (fun n _ => (hn n).const_mul (P.coeff n))
theorem frame_asymptotic (p : α ↪ ℂ) {x : ℂ} {r : ℝ → ℂ}
    (hr : r 0 = x) (hd : DifferentiableAt ℝ r 0) :
    Tendsto (fun t => frame p x (r t) (Real.log t) -
      exp ((Real.log t : ℂ) • residue p x)) (𝓝[>] 0) (𝓝 0) := by
  let g t := gauge p x (r t)
  let e t := exp ((Real.log t : ℂ) • residue p x)
  let d : Words ℂ α := of (fun l => deriv (fun t => g t l) 0)
  have g0 : g 0 = 1 := by simp [g, hr]
  have hg : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (g t - 1)) (𝓝[>] 0) (𝓝 d) := by
    rw [← g0]
    refine Series.tendsto_iff.mpr ?_
    intro l
    have df : DifferentiableAt ℝ (fun t => g t l) 0 :=
      (((analytic_gauge p x l) _ (show r 0 ∈ slit p x by
          rw [hr]; exact mem_slit p x)).differentiableAt.restrictScalars ℝ).comp _ hd
    simpa [Complex.real_smul, d] using df.hasDerivAt.tendsto_slope_zero_right
  have he : Tendsto (fun t : ℝ => (t : ℂ) • e t) (𝓝[>] 0) (𝓝 0) := by
    refine Series.tendsto_iff.mpr (fun l => ?_)
    simpa [e, eval_expPoly_apply, mul_comm] using tendsto_poly_log (expPoly (residue p x) l)
  have hm := hg.mul he
  rw [mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : (t : ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht).ne'
  rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ h, sub_mul, one_mul]
  rfl
theorem forward_asymptotic_zero (p : α ↪ ℂ) :
    Tendsto (fun t => forward p t - exp ((Real.log t : ℂ) • residue p 0))
      (𝓝[>] 0) (𝓝 0) :=
  frame_asymptotic p Complex.ofReal_zero (by fun_prop)
include hp
theorem forward_asymptotic_one :
    Tendsto (fun t => forward p t -
      exp ((Real.log (1-t) : ℂ) • residue p 1) * straight p)
      (𝓝[<] 1) (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((show Continuous (fun t : ℝ => 1-t) by fun_prop).tendsto 1
        |>.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < 1 from ht)
  have h := ((frame_asymptotic (x := 1) (r := fun t => ((1-t:ℝ) : ℂ))
    p (by simp) (by fun_prop)).comp h₁).mul_const (straight p)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [Function.comp_apply, sub_sub_cancel, sub_mul, connection hp ht]
  rfl
theorem forward_reg (l) :
    ∃ P : Polynomial ℂ, P.eval 0 = straight p l ∧
      Tendsto (fun t => forward p t l - P.eval (Real.log (1-t) : ℂ))
        (𝓝[<] 1) (𝓝 0) := by
  let Q := expPoly (residue p 1) * Series.map Polynomial.C (straight p)
  have he (w : ℂ) : (Q l).eval w = (exp (w • residue p 1) * straight p) l := by
    change (Polynomial.evalRingHom w) (Q l) = _
    unfold Q
    rw [← map_apply, map_mul, eval_expPoly, eval_map_C]
  refine ⟨Q l, by simp [he], ?_⟩
  simpa [he] using Series.tendsto_iff.mp (forward_asymptotic_one hp) l
omit hp
omit [Finite α] in
theorem exp_residue_vanish (p : α ↪ ℂ) (x w : ℂ) (l) (i) (hi : i ∈ l) (hne : p i ≠ x) :
    exp (w • residue p x) l = 0 := by
  classical
  by_cases h : x ∈ poleDomain p
  · rw [residue_eq_zero p x h, smul_zero, exp_zero, one_apply, if_neg]
    rintro rfl
    simp at hi
  · obtain ⟨j, hj⟩ := (not_not.mp h : x ∈ Set.range p)
    rw [residue_eq_X p x j hj.symm, exp, univariate_smul_X_apply, if_neg]
    rintro ⟨he, _⟩
    rw [← he] at hi
    exact hne ((List.mem_replicate.mp hi).2 ▸ hj)
theorem forward_tendsto_zero (p : α ↪ ℂ) (l) (i) (hi : i ∈ l) (hne : p i ≠ 0) :
    Tendsto (fun t => forward p t l) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Series.sub_apply, Series.zero_apply, sub_zero, fun w => exp_residue_vanish p _ w l i hi hne] using
    Series.tendsto_iff.mp (forward_asymptotic_zero p) l
include hp
theorem forward_tendsto_one (i l) (hne : p i ≠ 1) :
    Tendsto (fun t => forward p t (i::l)) (𝓝[<] 1) (𝓝 (straight p (i::l))) := by
  have he (w : ℂ) : (exp (w • residue p 1) * straight p) (i::l) = straight p (i::l) := by
    rw [mul_apply _ _ (by simp), sum_splits_cons]
    rw [Finset.sum_eq_zero (fun _ _ => ?_)]
    · simp [← aug_apply]
    · rw [exp_residue_vanish _ _ _ _ i (by simp) hne, zero_mul]
  have h := Series.tendsto_iff.mp (forward_asymptotic_one hp) (i::l)
  simp only [Series.sub_apply, Series.zero_apply, he] at h
  simpa using h.add_const (straight p (i::l))
end OAI.NumberTheory.Transcendence.Curves.Tangent
namespace OAI.NumberTheory.Transcendence.Curves
variable {k : Type} [Field k]
public def liPole (ξ : kˣ) : Bool ↪ k where
  toFun b := if b then (ξ : k)⁻¹ else 0
  inj' := by
    intro a b
    cases a <;> cases b <;> simp
    exact ξ.ne_zero.symm
@[simp] theorem liPole_false (ξ : kˣ) : liPole ξ false = 0 := rfl
@[simp] theorem liPole_true (ξ : kˣ) : liPole ξ true = (ξ : k)⁻¹ := rfl
namespace Tangent
theorem liPole_clear (ξ : ℂˣ) (h : ‖(ξ : ℂ)‖ ≤ 1) : Clear (liPole ξ) := by
  intro t ht
  rw [mem_poleDomain]
  intro b
  cases b
  · rw [liPole_false]
    exact_mod_cast ht.1.ne'
  · rw [liPole_true]
    intro he
    have ht' : ‖(t : ℂ)‖ < 1 := by simpa [abs_of_pos ht.1] using ht.2
    rw [he, norm_inv] at ht'
    have := one_le_inv₀ (norm_pos_iff.mpr ξ.ne_zero)
    exact ht'.not_ge (this.mpr h)
end Tangent
end OAI.NumberTheory.Transcendence.Curves
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZPath ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
open Curves Curves.Tangent
public def associator : Words ℂ Bool :=
  straight (liPole 1)
theorem clear_one : Clear (liPole 1) := liPole_clear _ (by simp)
theorem associator_traverse : IsTraverse (liPole 1) (0, 1) (1, -1) associator :=
  traverse_straight clear_one
end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Curves.GM.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.GM
open Polynomial
variable (k : Type) [Field k]
public def puncture : Unit ↪ k := ⟨fun _ => 0, Function.injective_of_subsingleton _⟩
@[simp] theorem puncture_apply (i) : puncture k i = 0 := rfl
public abbrev line := poleLine (puncture k)
public abbrev R := (line k).R
public abbrev t : R k := (line k).t
@[simp] theorem d_eq : (line k).d = X := by
  have h : (Set.finite_range (puncture k)).toFinset = {0} := by ext; simp [eq_comm]
  simp only [line, poleLine, h, Line.punctured, Finset.prod_singleton, map_zero, sub_zero]
theorem isUnit_t : IsUnit (t k) := by
  have h := (line k).d_unit
  rwa [d_eq] at h
public abbrev ω : KaehlerDifferential k (R k) := poleDlog (puncture k) ()
@[simp] theorem coe_poleUnit (i) : (poleUnit (puncture k) i).val = t k := by
  simp [poleUnit_val]
theorem ω_eq : ω k = (Ring.inverse (t k)) • KaehlerDifferential.D k (R k) (t k) := by
  unfold ω
  rw [poleDlog_eq, ← coe_poleUnit k (), Ring.inverse_unit]
local instance : IsLocalization (Submonoid.powers (X : k[X])) (R k) := by
  rw [← d_eq]
  infer_instance
local instance : IsScalarTower k k[X] (LaurentPolynomial k) :=
  .of_algebraMap_eq fun x => by
    rw [Polynomial.algebraMap_eq, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]
public def laurentEquiv : R k ≃ₐ[k] LaurentPolynomial k :=
  (IsLocalization.algEquiv (Submonoid.powers (X : k[X])) _ _).restrictScalars k
@[simp] theorem laurentEquiv_t : laurentEquiv k (t k) = LaurentPolynomial.T 1 := by
  rw [laurentEquiv, AlgEquiv.restrictScalars_apply, t, Line.t, AlgEquiv.commutes,
    LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
@[simp] theorem laurentEquiv_symm_T :
    (laurentEquiv k).symm (LaurentPolynomial.T 1) = t k :=
  (laurentEquiv k).symm_apply_eq.mpr (laurentEquiv_t k).symm
variable {k}
section
variable {M : Type*} [CommRing M] (ι : k →+* M)
public def pt (z : M) (hz : IsUnit z) : Sol ι (R k) :=
  polePt (puncture k) ι z (by simpa using hz)
@[simp] theorem pt_t (z : M) (hz) : pt ι z hz (t k) = z := polePt_t ..
theorem ext {x y : Sol ι (R k)} (h : x (t k) = y (t k)) : x = y :=
  (line k).sol_ext h
end
@[simp] theorem val_ne_zero {ι : k →+* ℂ} (x : Sol ι (R k)) : x (t k) ≠ 0 :=
  ((isUnit_t k).map x).ne_zero
public def base (k : Type) [Field k] : Sol (RingHom.id k) (R k) :=
  pt (RingHom.id k) 1 isUnit_one
@[simp] theorem base_t : (base k) (t k) = 1 := pt_t ..
variable {ι : k →+* ℂ} {x y : Sol ι (R k)}
open Complex
public def expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) : Path x y where
  toFun s := pt ι (exp (ℓ * (s : ℝ)) * x (t k)) (by simp)
  continuous_toFun := by
    rw [(poleEquiv (puncture k) ι).isInducing.continuous_iff, continuous_induced_rng]
    simp only [Function.comp_def, poleEquiv_apply, pt_t]
    fun_prop
  source' := ext ι (by simp)
  target' := ext ι (by simp [h])
@[simp] theorem expPath_val (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) (s) :
    expPath ℓ h s (t k) = exp (ℓ * (s : ℝ)) * x (t k) :=
  pt_t _ _ (by simp)
theorem single_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    iteratedIntegral ((Path.Homotopic.Quotient.mk (expPath ℓ h)).map (poleEquiv (puncture k) ι))
      [poleForm (poleMap (puncture k) ι) ()] = ℓ := by
  have H := single_pole_log (poleMap (puncture k) ι) ()
    ((expPath ℓ h).map (poleEquiv (puncture k) ι).continuous)
    (fun s => ℓ * (s : ℝ)) (by fun_prop) (by simp [poleEquiv_apply])
  simpa using! H
section
variable [CurveTopo]
local instance _mtInst_23 : ∀ {k A : Type} [inst : Field.{0} k] [inst_1 : CommRing.{0} A] [inst_2 : Algebra.{0, 0} k A] {ι : RingHom.{0, 0} k ℂ} [OAI.NumberTheory.Transcendence.Curves.CurveTopo] [OAI.NumberTheory.Transcendence.Curves.SmoothCurve.{0, 0} k A], OAI.NumberTheory.Transcendence.Curves.IsAnalyticCurve.{0} (OAI.NumberTheory.Transcendence.Sol.{0, 0, 0} ι A) := @_root_.OAI.NumberTheory.Transcendence.Curves.analyticCurve
theorem regularWord_ω (γ : πpath x y) :
    regularWord γ [ω k] =
      iteratedIntegral (γ.map (poleEquiv (puncture k) ι))
        [poleForm (poleMap (puncture k) ι) ()] := by
  rw [iteratedIntegral_map _ _ (hol_poleEquiv (puncture k) ι)]
  simp only [regularWord, ω, List.map_cons, List.map_nil, oneForm_poleDlog]
  rfl
theorem regularWord_expPath (ℓ : ℂ) (h : exp ℓ = y (t k) / x (t k)) :
    regularWord (.mk (expPath ℓ h)) [ω k] = ℓ := by
  rw [regularWord_ω, single_expPath]
theorem exp_regularWord (γ : πpath x y) :
    exp (regularWord γ [ω k]) = y (t k) / x (t k) := by
  rw [regularWord_ω, exp_single_pole]
  simp [poleEquiv_apply]
end
end OAI.NumberTheory.Transcendence.Curves.GM
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Hodge.OpposedDefs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
public structure IsOpposed (W F G : ℤ → Submodule ℂ V) : Prop where
  monoW : Monotone W
  antiF : Antitone F
  antiG : Antitone G
  botW : ∃ n, W n = ⊥
  topW : ∃ n, W n = ⊤
  botF : ∃ p, F p = ⊥
  topF : ∃ p, F p = ⊤
  botG : ∃ q, G q = ⊥
  topG : ∃ q, G q = ⊤
  disjoint (n p q : ℤ) : p + q = n + 1 →
    (W (n-1) ⊔ (W n ⊓ F p)) ⊓ (W (n-1) ⊔ (W n ⊓ G q)) ≤ W (n-1)
  spanning (n p q : ℤ) : p + q = n + 1 →
    W n ≤ W (n-1) ⊔ (W n ⊓ F p) ⊔ (W n ⊓ G q)
variable (W F G : ℤ → Submodule ℂ V)
public def deligneTail (W G : ℤ → Submodule ℂ V) (n p : ℤ) : Submodule ℂ V :=
  ⨆ j ≤ n, W j ⊓ G (j - p + 1)
public def delignePiece (i : ℤ × ℤ) : Submodule ℂ V :=
  let n := i.1 + i.2
  (W n ⊓ F i.1) ⊓ ((W n ⊓ G i.2) ⊔ deligneTail W G n i.1)
public def deligneColumn (p : ℤ) : Submodule ℂ V :=
  ⨆ q : ℤ, delignePiece W F G (p,q)
lemma delignePiece_le_W (i : ℤ × ℤ) :
    delignePiece W F G i ≤ W (i.1 + i.2) :=
  le_trans inf_le_left inf_le_left
lemma delignePiece_le_F (i : ℤ × ℤ) :
    delignePiece W F G i ≤ F i.1 :=
  le_trans inf_le_left inf_le_right
lemma deligneColumn_le_F (p : ℤ) :
    deligneColumn W F G p ≤ F p :=
  iSup_le fun q => delignePiece_le_F W F G (p,q)
variable {W F G}
lemma IsOpposed.swap (h : IsOpposed W F G) : IsOpposed W G F where
  monoW := h.monoW
  antiF := h.antiG
  antiG := h.antiF
  botW := h.botW
  topW := h.topW
  botF := h.botG
  topF := h.topG
  botG := h.botF
  topG := h.topF
  disjoint n p q hpq := by
    rw [inf_comm]
    exact h.disjoint _ _ _ ((add_comm q p).trans hpq)
  spanning n p q hpq := by
    rw [sup_right_comm]
    exact h.spanning _ _ _ ((add_comm q p).trans hpq)
variable {V' : Type*} [AddCommGroup V'] [Module ℂ V']
variable {W' F' G' : ℤ → Submodule ℂ V'}
variable {σ : ℂ →+* ℂ} [RingHomSurjective σ]
variable (f : V →ₛₗ[σ] V')
lemma map_deligneTail_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hG : ∀ q, (G q).map f ≤ G' q) (n p : ℤ) :
    (deligneTail W G n p).map f ≤ deligneTail W' G' n p := by
  simp only [deligneTail, Submodule.map_iSup]
  exact iSup₂_mono fun _ _ =>
    (Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _))
lemma map_delignePiece_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (i : ℤ × ℤ) :
    (delignePiece W F G i).map f ≤ delignePiece W' F' G' i := by
  simp only [delignePiece]
  refine (Submodule.map_inf_le f).trans (inf_le_inf
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hF _))) ?_)
  rw [Submodule.map_sup]
  exact sup_le_sup
    ((Submodule.map_inf_le f).trans (inf_le_inf (hW _) (hG _)))
    (map_deligneTail_le f hW hG _ _)
lemma map_deligneColumn_le
    (hW : ∀ n, (W n).map f ≤ W' n) (hF : ∀ p, (F p).map f ≤ F' p)
    (hG : ∀ q, (G q).map f ≤ G' q) (p : ℤ) :
    (deligneColumn W F G p).map f ≤ deligneColumn W' F' G' p := by
  simp only [deligneColumn, Submodule.map_iSup]
  exact iSup_mono fun _ => map_delignePiece_le f hW hF hG _
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Affine.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set Matrix
public class Preaffine (X : Type) where
  coords (X) : Subalgebra ℂ (X → ℂ)
export Preaffine (coords)
public def point {X : Type} [Preaffine X] (x : X) : coords X →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) x).comp (coords X).val
public class Affine (X : Type) [Preaffine X] : Prop where
  fg (X) : (coords X).FG
  bijective_point (X) : Function.Bijective (@point X _)
public def Regular {X Y : Type} [Preaffine X] [Preaffine Y] (f : X → Y) : Prop :=
  ∀ ⦃g : Y → ℂ⦄, g ∈ coords Y → g ∘ f ∈ coords X
public def functionPull {X Y : Type} (f : X → Y) : (Y → ℂ) →ₐ[ℂ] (X → ℂ) :=
  AlgHom.pi (fun x => Pi.evalAlgHom ℂ (fun _ => ℂ) (f x))
public def Regular.pull {X Y : Type} [Preaffine X] [Preaffine Y]
    {f : X → Y} (hf : Regular f) : coords Y →ₐ[ℂ] coords X :=
  ((functionPull f).comp (coords Y).val).codRestrict (coords X) fun g => hf g.prop
public instance : Preaffine ℂ where
  coords := Algebra.adjoin ℂ {(id : ℂ → ℂ)}
public instance {X Y : Type} [Preaffine X] [Preaffine Y] : Preaffine (X × Y) where
  coords := (coords X).map (functionPull Prod.fst) ⊔ (coords Y).map (functionPull Prod.snd)
public instance {ι : Type} {X : ι → Type} [∀ i, Preaffine (X i)] : Preaffine (∀ i, X i) where
  coords := ⨆ i : ι, (coords (X i)).map (functionPull (fun x => x i))
public instance {m n X : Type} [Preaffine X] : Preaffine (Matrix m n X) :=
  inferInstanceAs (Preaffine (m → n → X))
public def Preaffine.induced {X Y : Type} [Preaffine Y] (f : X → Y) : Preaffine X where
  coords := (coords Y).map (functionPull f)
public instance {X : Type} [Preaffine X] {p : X → Prop} : Preaffine (Subtype p) :=
  .induced Subtype.val
public instance {X : Type} [Monoid X] [Preaffine X] : Preaffine Xˣ :=
  .induced fun (u : Xˣ) => ((u : X), (↑(u⁻¹) : X))
public def zariski (X : Type) [Preaffine X] : TopologicalSpace X :=
  TopologicalSpace.generateFrom (Set.range (fun f : coords X => {x | f.val x ≠ 0}))
section
variable {X : Type} [Preaffine X]
public def ZClosed (s : Set X) : Prop := @IsClosed X (zariski X) s
public def ZOpen (s : Set X) : Prop := @IsOpen X (zariski X) s
public def ZConstructible (s : Set X) : Prop := @Topology.IsConstructible X (zariski X) s
public def zClosure (s : Set X) : Set X := @closure X (zariski X) s
public def ZIrreducible (s : Set X) : Prop := @IsIrreducible X (zariski X) s
public def ZConnected (s : Set X) : Prop := @IsConnected X (zariski X) s
public def zdim (s : Set X) : ℕ := (Algebra.trdeg ℂ (coords s)).toNat
end
public abbrev GalC := ℂ ≃+* ℂ
public class HasSigma (X : Type) where
  twist : GalC → X → X
  twist_refl (x : X) : twist (.refl _) x = x
  twist_trans (σ τ : GalC) (x : X) : twist (σ.trans τ) x = twist τ (twist σ x)
export HasSigma (twist twist_refl twist_trans)
public instance : HasSigma ℂ where
  twist σ x := σ x
  twist_refl _ := rfl
  twist_trans _ _ _ := rfl
public instance {X Y : Type} [HasSigma X] [HasSigma Y] : HasSigma (X × Y) where
  twist σ p := (twist σ p.1, twist σ p.2)
  twist_refl _ := Prod.ext (twist_refl _) (twist_refl _)
  twist_trans _ _ _ := Prod.ext (twist_trans _ _ _) (twist_trans _ _ _)
public instance {ι : Type} {X : ι → Type} [∀ i, HasSigma (X i)] : HasSigma (∀ i, X i) where
  twist σ x i := twist σ (x i)
  twist_refl _ := funext fun _ => twist_refl _
  twist_trans _ _ _ := funext fun _ => twist_trans _ _ _
public instance {m n X : Type} [HasSigma X] : HasSigma (Matrix m n X) :=
  inferInstanceAs (HasSigma (m → n → X))
public instance : HasSigma ℂˣ where
  twist σ u := Units.map σ.toRingHom.toMonoidHom u
  twist_refl _ := Units.ext rfl
  twist_trans _ _ _ := Units.ext rfl
public instance {n : Type} [Fintype n] [DecidableEq n] : HasSigma (GL n ℂ) where
  twist σ g := GeneralLinearGroup.map σ.toRingHom g
  twist_refl _ := Units.ext rfl
  twist_trans _ _ _ := Units.ext rfl
public def Fixes (σ : GalC) (K : Type) [Field K] [Algebra K ℂ] : Prop :=
  ∀ x : K, σ (algebraMap K ℂ x) = algebraMap K ℂ x
section
variable (K : Type) [Field K] [Algebra K ℂ]
variable {X Y : Type} [HasSigma X] [HasSigma Y]
public def IsRationalPoint (x : X) : Prop :=
  ∀ σ : GalC, Fixes σ K → twist σ x = x
public def DefinedOver (s : Set X) : Prop :=
  ∀ σ : GalC, Fixes σ K → MapsTo (twist σ) s s
public def EquivariantOver (f : X → Y) : Prop :=
  ∀ σ : GalC, Fixes σ K → ∀ x, twist σ (f x) = f (twist σ x)
public def RationalOn {s : Set X} (f : s → Y) : Prop :=
  ∀ σ : GalC, Fixes σ K → ∀ (x : X) hx hx', twist σ (f ⟨x, hx⟩) = f ⟨twist σ x, hx'⟩
variable [Preaffine X]
public def zClosureOver (s : Set X) : Set X :=
  zClosure (⋃ σ : GalC, ⋃ (_ : Fixes σ K), twist σ '' s)
public def rcoords (s : Set X) : Subalgebra K (s → ℂ) where
  carrier := {f | f ∈ coords s ∧ RationalOn K f}
  add_mem' {_ _} hf hg :=
    ⟨(coords s).add_mem hf.1 hg.1, fun σ h x hx hx' =>
      (map_add σ _ _).trans (congrArg₂ _ (hf.2 σ h x hx hx') (hg.2 σ h x hx hx'))⟩
  mul_mem' {_ _} hf hg :=
    ⟨(coords s).mul_mem hf.1 hg.1, fun σ h x hx hx' =>
      (map_mul σ _ _).trans (congrArg₂ _ (hf.2 σ h x hx hx') (hg.2 σ h x hx hx'))⟩
  algebraMap_mem' k := ⟨(coords s).algebraMap_mem (algebraMap K ℂ k),
    fun _ h _ _ _ => h k⟩
end
public class RationalFrame (X : Type) [Preaffine X] [HasSigma X] : Prop where
  generated (X) : coords X ≤ Algebra.adjoin ℂ {f | f ∈ coords X ∧ EquivariantOver ℚ f}
end OAI.NumberTheory.Transcendence.Groups
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Groups.Group.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups
open Set
variable {X : Type} [Group X] [Preaffine X]
public def zSubgroupClosure (s : Set X) : Subgroup X :=
  sInf {G : Subgroup X | s ⊆ G ∧ ZClosed (G : Set X)}
public def zSubgroupClosureOver (K : Type) [Field K] [Algebra K ℂ] [HasSigma X]
    (s : Set X) : Subgroup X :=
  sInf {G : Subgroup X | s ⊆ G ∧ ZClosed (G : Set X) ∧ DefinedOver K (G : Set X)}
public def zIdentityComponent (G : Subgroup X) : Subgroup X :=
  Subgroup.closure (@connectedComponentIn X (zariski X) G 1)
lemma subset_zSubgroupClosure (s : Set X) : s ⊆ zSubgroupClosure s :=
  fun _ hx => Subgroup.mem_sInf.mpr fun _ h => h.1 hx
lemma zSubgroupClosure_minimal {s : Set X} {G : Subgroup X}
    (h : s ⊆ G) (hG : ZClosed (G : Set X)) :
    zSubgroupClosure s ≤ G := by
  apply sInf_le
  exact ⟨h, hG⟩
lemma zClosed_zSubgroupClosure (s : Set X) : ZClosed (zSubgroupClosure s : Set X) := by
  rw [zSubgroupClosure, Subgroup.coe_sInf]
  let := zariski X
  exact isClosed_biInter fun _ h => h.2
lemma zSubgroupClosure_mono {s t : Set X} (h : s ⊆ t) : zSubgroupClosure s ≤ zSubgroupClosure t :=
  zSubgroupClosure_minimal (h.trans (subset_zSubgroupClosure t)) (zClosed_zSubgroupClosure t)
lemma ZClosed.zSubgroupClosure_eq {G : Subgroup X} (h : ZClosed (G : Set X)) :
    zSubgroupClosure (G : Set X) = G :=
  le_antisymm (zSubgroupClosure_minimal (Subset.refl _) h) (subset_zSubgroupClosure _)
section
variable (K : Type) [Field K] [Algebra K ℂ] [HasSigma X]
lemma subset_zSubgroupClosureOver (s : Set X) : s ⊆ zSubgroupClosureOver K s :=
  fun _ hx => Subgroup.mem_sInf.mpr fun _ h => h.1 hx
variable {K} in
lemma zSubgroupClosureOver_minimal {s : Set X} {G : Subgroup X}
    (h : s ⊆ G) (hG : ZClosed (G : Set X)) (hK : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K s ≤ G := by
  apply sInf_le
  exact ⟨h, hG, hK⟩
lemma zClosed_zSubgroupClosureOver (s : Set X) : ZClosed (zSubgroupClosureOver K s : Set X) := by
  rw [zSubgroupClosureOver, Subgroup.coe_sInf]
  let := zariski X
  exact isClosed_biInter fun _ h => h.2.1
lemma definedOver_zSubgroupClosureOver (s : Set X) :
    DefinedOver K (zSubgroupClosureOver K s : Set X) := by
  intro σ hσ x hx
  exact Subgroup.mem_sInf.mpr fun G h => h.2.2 σ hσ (Subgroup.mem_sInf.mp hx G h)
lemma zSubgroupClosureOver_mono {s t : Set X} (h : s ⊆ t) :
    zSubgroupClosureOver K s ≤ zSubgroupClosureOver K t :=
  zSubgroupClosureOver_minimal (h.trans (subset_zSubgroupClosureOver K t))
    (zClosed_zSubgroupClosureOver K t) (definedOver_zSubgroupClosureOver K t)
variable {K} in
lemma ZClosed.zSubgroupClosureOver_eq {G : Subgroup X} (h : ZClosed (G : Set X))
    (hK : DefinedOver K (G : Set X)) :
    zSubgroupClosureOver K (G : Set X) = G :=
  le_antisymm (zSubgroupClosureOver_minimal (Subset.refl _) h hK) (subset_zSubgroupClosureOver ..)
lemma zSubgroupClosure_le_zSubgroupClosureOver (s : Set X) :
    zSubgroupClosure s ≤ zSubgroupClosureOver K s :=
  zSubgroupClosure_minimal (subset_zSubgroupClosureOver K s) (zClosed_zSubgroupClosureOver K s)
end
lemma zIdentityComponent_le (G : Subgroup X) : zIdentityComponent G ≤ G := by
  let := zariski X
  exact (Subgroup.closure_le G).mpr (connectedComponentIn_subset ..)
lemma zIdentityComponent_mono {G H : Subgroup X} (h : G ≤ H) :
    zIdentityComponent G ≤ zIdentityComponent H := by
  let := zariski X
  exact Subgroup.closure_mono (connectedComponentIn_mono _ h)
lemma ZConnected.subset_zIdentityComponent {s : Set X} (hs : ZConnected s) {G : Subgroup X}
    (h : s ⊆ G) (h1 : 1 ∈ s) : s ⊆ zIdentityComponent G := by
  let := zariski X
  exact (hs.2.subset_connectedComponentIn h1 h).trans Subgroup.subset_closure
lemma ZConnected.le_zIdentityComponent {G H : Subgroup X} (hG : ZConnected (G : Set X))
    (h : G ≤ H) : G ≤ zIdentityComponent H :=
  hG.subset_zIdentityComponent h G.one_mem
lemma ZConnected.zIdentityComponent_eq {G : Subgroup X} (hG : ZConnected (G : Set X)) :
    zIdentityComponent G = G :=
  le_antisymm (zIdentityComponent_le G) (hG.le_zIdentityComponent le_rfl)
end OAI.NumberTheory.Transcendence.Groups
end
end

namespace OAI.MT
public def M3 : Prop := OAI.NumberTheory.Transcendence.MixedTate.Hoffman.IsKZ OAI.NumberTheory.Transcendence.MixedTate.Hoffman.associator
end OAI.MT
namespace OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1
def H1 : Prop := OAI.MT.M3
def H2 : Prop := OAI.MT.M1 → OAI.MT.M2 → OAI.MT.M3 → ∀ (n : ℕ), 0 < n → ∃ x : ℝ, Irrational x ∧ riemannZeta (2 * (n : ℂ) + 1) = (x : ℂ)
theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1.H2 :=
  fun h1 h2 hm1 hm2 => h2 hm1 hm2 h1
end OMA.R_RiemannZetaValues_irrational_odd_R3_H2_R1_H2_R1
